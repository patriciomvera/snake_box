import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s31794 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342673) (lf 90117) (lf 90117)) (node (lf 2751782949) (lf 9298077842039919706156) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 7010483400919983849484) (lf 13490512069) (lf 13490512069)) (node (lf 16712016073) (lf 114361021104176) (lf 16712016073) (lf 16712016073))) (node (node (lf 9597722763) (lf 95666437472284) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349391) (lf 9150422829054728552500) (lf 26941189349391) (lf 26941189349391)) (node (lf 131406606508239) (lf 846766899428884494) (lf 131406606508239) (lf 131406606508239)) (lf 9372026984762097385646)) (node (node (lf 12013756563) (lf 1117004866700378188) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740181) (lf 9150548943038434689100) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775720983) (lf 120956211920916) (lf 52232775720983) (lf 52232775720983)) (lf 13872496543863466033208)) (node (node (lf 10478164982626875768844) (lf 98962086723612) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1135011022429913260) (lf 9372081032898448162936) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8523604055) (lf 12617728026) (lf 8523604055) (lf 8523604055)) (lf 3178773))) (node (node (node (lf 1335435) (lf 3244381) (lf 1335435) (lf 1335435)) (node (lf 15637749925) (lf 9150666019036560490540) (lf 15637749925) (lf 15637749925)) (node (lf 13893214411) (lf 12617613324) (lf 13893214411) (lf 13893214411)) (node (lf 2056429) (lf 999903583498125374) (lf 2056429) (lf 2056429))) (node (node (lf 112711552835723) (lf 918828887084204039) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015105904783) (lf 1144013269855060020) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712209) (lf 7674701296663068655630) (lf 1712209) (lf 1712209)) (lf 1085498367919587536)) (node (node (lf 14429642899) (lf 1144031962157006934) (lf 14429642899) (lf 14429642899)) (node (lf 12416508055) (lf 9150548944137946316878) (lf 12416508055) (lf 12416508055)) (node (lf 8191327264458147414166) (lf 7969714098252183502870) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2089211)) (node (node (lf 6375858203) (lf 963882476215304220) (lf 6375858203) (lf 6375858203)) (node (lf 17114325179) (lf 1130517866014703642) (lf 17114325179) (lf 17114325179)) (node (lf 14564335777) (lf 8191147090228696973344) (lf 14564335777) (lf 14564335777)) (lf 3195173))) (node (node (node (lf 188423) (lf 3408241) (lf 188423) (lf 188423)) (node (lf 11745452171) (lf 9150422825756193669166) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 7674512145478718750734) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315497005) (lf 122058542137406) (lf 7315497005) (lf 7315497005))) (node (node (lf 927837190347636870) (lf 95663551791111) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 7583703081) (lf 9371864826031473524794) (lf 7583703081) (lf 7583703081)) (node (lf 16174948557) (lf 5903633724897170210836) (lf 16174948557) (lf 16174948557)) (lf 111830139851395718072385586)) (node (node (lf 14563877015) (lf 1144046255673950320) (lf 14563877015) (lf 14563877015)) (node (lf 3825639465) (lf 1035945568885227606) (lf 3825639465) (lf 3825639465)) (node (lf 14564384921) (lf 12617695254) (lf 14564384921) (lf 14564384921)) (lf 14093884496544902398014)) (node (node (lf 1335331) (lf 1080981565829988380) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 16845946950) (lf 13356277955) (lf 13356277955)) (node (lf 15839297700) (lf 108862389141536) (lf 15839297700) (lf 15839297700)) (lf 3424565))) (node (node (node (lf 1253511) (lf 3375485) (lf 1253511) (lf 1253511)) (node (lf 97318390243469) (lf 9371909855430677545006) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 7010456380421731205134) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735143) (lf 122060286967896) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715085) (lf 1116991672695062580) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 9298194943326812946490) (lf 3959857203) (lf 3959857203)) (node (lf 14564352149) (lf 87970862596116) (lf 14564352149) (lf 14564352149)) (lf 8523800663)) (node (node (lf 12483518602) (lf 1144008871808172060) (lf 12483518602) (lf 12483518602)) (node (lf 94905178124557991190806554) (lf 1135033558256894042) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718605853) (lf 7010483408616565243930) (lf 68725718605853) (lf 68725718605853)) (lf 3547567)) (node (node (lf 6641602578041397330052) (lf 1135043453861691420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687948871) (lf 8117234002149041668108) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 120957285662756) (lf 1908841) (lf 1908841)) (lf 3547567)))) (node (node (node (node (lf 155659) (lf 3490135) (lf 155659) (lf 155659)) (node (lf 3288670245) (lf 9150512896649229615148) (lf 3288670245) (lf 3288670245)) (node (lf 14027399365) (lf 7674584201973245181964) (lf 14027399365) (lf 14027399365)) (node (lf 9150666052579047833768) (lf 122057602613296) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10403045515) (lf 117653515763717) (lf 10403045515) (lf 10403045515)) (node (lf 34637770711055) (lf 8486430114392524308532) (lf 34637770711055) (lf 34637770711055)) (node (lf 113813078204559) (lf 6789194530728616263694) (lf 113813078204559) (lf 113813078204559)) (lf 13577312605488510992432)) (node (node (lf 83417800140907063963435012) (lf 1144026464464650316) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973625493) (lf 1117004865827717196) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038389123694614) (lf 6493947550754970746902) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 136905775325369)) (node (node (lf 6375612443) (lf 1135006070465789980) (lf 6375612443) (lf 6375612443)) (node (lf 1564735) (lf 936826794463068174) (lf 1564735) (lf 1564735)) (node (lf 17114587343) (lf 107762474844186) (lf 17114587343) (lf 17114587343)) (lf 3293461))) (node (node (node (lf 1597603) (lf 3359079) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 9372062976718496792620) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 107761535320076) (lf 13893197963) (lf 13893197963)) (node (lf 1958091) (lf 999907981544636486) (lf 1958091) (lf 1958091))) (node (node (lf 7527046280383705464964) (lf 1080958477495304236) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7010555477762724118670) (lf 9298239976024551850036) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396716465226540220488) (lf 7305793436785970806798) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 1085498367650955440)) (node (node (lf 2214797335) (lf 138546787336197) (lf 2214797335) (lf 2214797335)) (node (lf 12819259543) (lf 1117005965339344974) (lf 12819259543) (lf 12819259543)) (node (lf 1777753) (lf 87970996813846) (lf 1777753) (lf 1777753)) (lf 1711436586065756268)) (node (node (lf 6375858191) (lf 1117004865827602460) (lf 6375858191) (lf 6375858191)) (node (lf 4228325425) (lf 16845635616) (lf 4228325425) (lf 4228325425)) (node (lf 122060556337312) (lf 855787294031331360) (lf 122060556337312) (lf 122060556337312)) (lf 3227943))) (node (node (node (lf 1237127) (lf 3506545) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 918829987535618094) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 5903633721598635327502) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177901) (lf 8191291225207982391364) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473615) (lf 1116988374025961518) (lf 3288473615) (lf 3288473615)) (node (lf 132503030849709) (lf 9298086856935755857978) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855378520966094717072) (lf 82473304375316) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2056403)) (node (node (lf 12416458905) (lf 1144052852743716988) (lf 12416458905) (lf 12416458905)) (node (lf 11511308765289616048152) (lf 1144031961552732246) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16711884953) (lf 8191237156723686408214) (lf 16711884953) (lf 16711884953)) (lf 140203773386943)) (node (node (lf 11208532131) (lf 126450683035676) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 5460875833932270125068) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 118757993938976) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326265))) (node (node (node (lf 1646725) (lf 3473789) (lf 1646725) (lf 1646725)) (node (lf 103915460010125) (lf 1135002771931217966) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232238784527) (lf 8117261024846317568014) (lf 52232238784527) (lf 52232238784527)) (lf 8523735087)) (node (node (lf 14027071633) (lf 102263507599418) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 9372026955618059157562) (lf 12148170899) (lf 12148170899)) (node (lf 14832836805) (lf 96766955749396) (lf 14832836805) (lf 14832836805)) (lf 16712130775)) (node (node (lf 18143888236557) (lf 927837185984806940) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399583387) (lf 1144046255204073562) (lf 103916399583387) (lf 103916399583387)) (node (lf 2072797) (lf 8117288053041151606810) (lf 2072797) (lf 2072797)) (lf 3227913)) (node (node (lf 56628003266595) (lf 7895990184446622285868) (lf 56628003266595) (lf 56628003266595)) (node (lf 8486430125394151096454) (lf 7010438364923710062604) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500754985) (lf 12617826342) (lf 66527500754985) (lf 66527500754985)) (lf 3260743)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 8855401020266358947884) (lf 7046832169) (lf 7046832169)) (node (lf 15638077641) (lf 7674638245168773726220) (lf 15638077641) (lf 15638077641)) (node (lf 893003) (lf 8191210153817619808312) (lf 893003) (lf 893003))) (node (node (lf 13624369291) (lf 131950321729564) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 963869282344288308) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405532684431) (lf 96766553096206) (lf 131405532684431) (lf 131405532684431)) (lf 13577312604388730732592)) (node (node (lf 12147925139) (lf 1135020364721520718) (lf 12147925139) (lf 12147925139)) (node (lf 828761849185206420) (lf 9298239989218691383372) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610110881943) (lf 7305604289999667413014) (lf 122610110881943) (lf 122610110881943)) (lf 136905708208312)) (node (node (lf 4228128783) (lf 963872580610506780) (lf 4228128783) (lf 4228128783)) (node (lf 516143) (lf 16845537300) (lf 516143) (lf 516143)) (node (lf 14967087313) (lf 8191291202118238208026) (lf 14967087313) (lf 14967087313)) (lf 3375389))) (node (node (node (lf 303109) (lf 3506535) (lf 303109) (lf 303109)) (node (lf 3959808043) (lf 9150395804158429397038) (lf 3959808043) (lf 3959808043)) (node (lf 42336231399437) (lf 8191345237617185357836) (lf 42336231399437) (lf 42336231399437)) (node (lf 1663147) (lf 14497054808) (lf 1663147) (lf 1663147))) (node (node (lf 3154255887) (lf 1144008871808172039) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959783715618958) (lf 9372080995515052818484) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396716465226405969936) (lf 114358739402766) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 958547)) (node (node (lf 3825410069) (lf 139646903238746) (lf 3825410069) (lf 3825410069)) (node (lf 16577257623) (lf 9150621001731984375886) (lf 16577257623) (lf 16577257623)) (node (lf 12691900403601495359512) (lf 8191147084731138834454) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 139104127525053)) (node (node (lf 10551960982613441822734) (lf 113255738097692) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1441185969377509408) (lf 936845487771353136) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 15906709701) (lf 7674701306558673305632) (lf 15906709701) (lf 15906709701)) (lf 3457325))) (node (node (node (lf 204807) (lf 3252619) (lf 204807) (lf 204807)) (node (lf 11068532857727317475340) (lf 8486430111093989425198) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306155323533) (lf 7231799294908138962958) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484301) (lf 122058944790596) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957261) (lf 927840488210939956) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833297) (lf 9150548933142830039098) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586579) (lf 8117261028144852451348) (lf 6107586579) (lf 6107586579)) (lf 8389599349)) (node (node (lf 3959660571) (lf 918828887084204060) (lf 3959660571) (lf 3959660571)) (node (lf 16711622825) (lf 9150666042126304673878) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357961290) (lf 118757322850326) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1148555359906676926)) (node (node (lf 88253503491431971867082756) (lf 139646433181724) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1459208065542299652) (lf 7674485122781442850828) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 131407277777063) (lf 122056528871456) (lf 131407277777063) (lf 131407277777063)) (lf 3473723))) (node (node (node (lf 1384601) (lf 3383707) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488486564) (lf 9298194936729743179822) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644900102929465358) (lf 846764700405596174) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16175194319)) (node (node (lf 1812111379) (lf 927853682350473292) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 927853679464792140) (lf 12550824099) (lf 12550824099)) (node (lf 120960776290500) (lf 990895282047385620) (lf 120960776290500) (lf 120960776290500)) (lf 2089207)) (node (node (lf 51129237069837) (lf 1080959575597105180) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227824150619963546) (lf 9150666050922397696102) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909938767) (lf 91269800181786) (lf 52232909938767) (lf 52232909938767)) (lf 3195149)) (node (node (lf 11745435815) (lf 9371729710346070769708) (lf 11745435815) (lf 11745435815)) (node (lf 4899528773) (lf 5903651734897633214476) (lf 4899528773) (lf 4899528773)) (node (lf 16712016103) (lf 101166881374256) (lf 16712016103) (lf 16712016103)) (lf 3408207)))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 12416524455) (lf 1116987273641672748) (lf 12416524455) (lf 12416524455)) (node (lf 6107537483) (lf 101164465455116) (lf 6107537483) (lf 6107537483)) (node (lf 811051) (lf 118759604551736) (lf 811051) (lf 811051))) (node (node (lf 42334217805837) (lf 138547391594524) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 1035926877187555380) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781587041621250719886) (lf 999902480899489806) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 132507057856721)) (node (node (lf 5838675991) (lf 1080981567239487574) (lf 5838675991) (lf 5838675991)) (node (lf 12416606359) (lf 9372081008709192351820) (lf 12416606359) (lf 12416606359)) (node (lf 122609976533143) (lf 6493974572352735019030) (lf 122609976533143) (lf 122609976533143)) (lf 1040507)) (node (node (lf 4228079639) (lf 1116994970222805020) (lf 4228079639) (lf 4228079639)) (node (lf 69823216705583) (lf 1130491477735243802) (lf 69823216705583) (lf 69823216705583)) (node (lf 14966988961) (lf 120956614574106) (lf 14966988961) (lf 14966988961)) (lf 3359007))) (node (node (node (lf 1351813) (lf 3457387) (lf 1351813) (lf 1351813)) (node (lf 12550774955) (lf 7896044228741662457902) (lf 12550774955) (lf 12550774955)) (node (lf 51132458639373) (lf 5534689832924518449166) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194637) (lf 107764890763326) (lf 7584194637) (lf 7584194637))) (node (node (lf 783705509597364358) (lf 927837189676056622) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695688749) (lf 8486421110491804434490) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948559) (lf 8560289127390813863950) (lf 16174948559) (lf 16174948559)) (lf 974899)) (node (node (lf 5973155865) (lf 1135033558861054054) (lf 5973155865) (lf 5973155865)) (node (lf 1107986675349635222) (lf 9372026966613175435342) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14564384969) (lf 855787293360242710) (lf 14564384969) (lf 14564384969)) (lf 1139548160517701820)) (node (node (lf 270365) (lf 1135020364117164060) (lf 270365) (lf 270365)) (node (lf 1441185969377509408) (lf 138003608993886) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 15839592644) (lf 7674728328156437577760) (lf 15839592644) (lf 15839592644)) (lf 3522863))) (node (node (node (lf 598041) (lf 3449251) (lf 598041) (lf 598041)) (node (lf 103915460059301) (lf 8486466139891008454702) (lf 103915460059301) (lf 103915460059301)) (node (lf 8117504253868195217548) (lf 82472901722126) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211047) (lf 118761215164496) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956877) (lf 1080962875541815348) (lf 9731956877) (lf 9731956877)) (node (lf 1080961229026328720) (lf 1116994970223067194) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134467) (lf 846764700808249364) (lf 14430134467) (lf 14430134467)) (lf 8523817079)) (node (node (lf 6107389979) (lf 1035922479140667420) (lf 6107389979) (lf 6107389979)) (node (lf 11585104751532957909034) (lf 9372062999808240975958) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825607806998102042) (lf 122055857782806) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3416479)) (node (node (lf 11611185315) (lf 1144040757645852700) (lf 11611185315) (lf 11611185315)) (node (lf 1679557) (lf 6493920523659648335884) (lf 1679557) (lf 1679557)) (node (lf 135805189808295) (lf 101166076067876) (lf 135805189808295) (lf 135805189808295)) (lf 3375425))) (node (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488437388) (lf 9298276001523035996206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858300559) (lf 8117288046444081840142) (lf 114912858300559) (lf 114912858300559)) (lf 16040911023)) (node (node (lf 14161191059) (lf 112159112249420) (lf 14161191059) (lf 14161191059)) (node (lf 64324987297813) (lf 9371873843126332932172) (lf 64324987297813) (lf 64324987297813)) (node (lf 120960776175764) (lf 104463537258516) (lf 120960776175764) (lf 120960776175764)) (lf 2039929)) (node (node (lf 51129237020685) (lf 837768490630152220) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021045) (lf 9372081023002843512934) (lf 139100906021045) (lf 139100906021045)) (node (lf 6376087631) (lf 101165404979226) (lf 6376087631) (lf 6376087631)) (lf 3326221)) (node (node (lf 15503515811) (lf 8855274919476792344620) (lf 15503515811) (lf 15503515811)) (node (lf 5973286981) (lf 8191048000041778364428) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404841) (lf 104465416306736) (lf 132506789404841) (lf 132506789404841)) (lf 3178833))))) (node (node (node (node (node (lf 90119) (lf 3408215) (lf 90119) (lf 90119)) (node (lf 3288670247) (lf 9371864818334892130348) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 7674566187574735667212) (lf 14027399367) (lf 14027399367)) (node (lf 16712016041) (lf 118759067680816) (lf 16712016041) (lf 16712016041))) (node (node (lf 10403029131) (lf 95666571690012) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994343) (lf 7896125296833490157620) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609573945487) (lf 7674584203072756809742) (lf 122609573945487) (lf 122609573945487)) (lf 1974385)) (node (node (lf 14161240211) (lf 1135019264605519877) (lf 14161240211) (lf 14161240211)) (node (lf 103915996995733) (lf 9298122895628379537484) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106488855) (lf 122055723565076) (lf 48934106488855) (lf 48934106488855)) (lf 13872496542763149099064)) (node (node (lf 2214813719) (lf 1035926877187244060) (lf 2214813719) (lf 2214813719)) (node (lf 138551150198964) (lf 16845471756) (lf 138551150198964) (lf 138551150198964)) (node (lf 8523604047) (lf 8117423161029972967450) (lf 8523604047) (lf 8523604047)) (lf 3195157))) (node (node (node (lf 1597579) (lf 3342685) (lf 1597579) (lf 1597579)) (node (lf 12416589993) (lf 9298239971626505338924) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 7674701295563557027852) (lf 13758980291) (lf 13758980291)) (node (lf 1941707) (lf 12752224318) (lf 1941707) (lf 1941707))) (node (node (lf 112711552868493) (lf 963864887183458348) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015105872015) (lf 8855473082258443518004) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434573) (lf 8117423154432903200782) (lf 62127843434573) (lf 62127843434573)) (lf 1085498367919587504)) (node (node (lf 963853893275631750) (lf 126452763508826) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16577405095) (lf 9298122896727891165262) (lf 16577405095) (lf 16577405095)) (node (lf 9076798002144061571222) (lf 8117288050842128351254) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2056379)) (node (node (lf 4228046863) (lf 112156226453532) (lf 4228046863) (lf 4228046863)) (node (lf 140200551866543) (lf 1130525562596212762) (lf 140200551866543) (lf 140200551866543)) (node (lf 122060556402896) (lf 96767761055776) (lf 122060556402896) (lf 122060556402896)) (lf 3260709))) (node (node (node (lf 319495) (lf 3441009) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 9297996778346138517550) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939107644646129676) (lf 8117234003248553295886) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1974509) (lf 127556100358206) (lf 1974509) (lf 1974509))) (node (node (lf 1187857) (lf 95666572050478) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 927843783860142138) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027432081) (lf 6789077440436839301140) (lf 14027432081) (lf 14027432081)) (lf 2056439)) (node (node (lf 10805780629) (lf 1135043454465704056) (lf 10805780629) (lf 10805780629)) (node (lf 8120639541) (lf 1080981565830021206) (lf 8120639541) (lf 8120639541)) (node (lf 1777865) (lf 8117423158830949711894) (lf 1777865) (lf 1777865)) (lf 14093884496544365527102)) (node (node (lf 2617548835) (lf 1117010363385823260) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 16846028880) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 7969930276531855818784) (lf 1892455) (lf 1892455)) (lf 3473717))) (node (node (node (lf 1187973) (lf 3391869) (lf 1187973) (lf 1187973)) (node (lf 103915728511117) (lf 1035923578652672046) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 7231817309306648477710) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 122060555403356) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456909) (lf 1135006071070359604) (lf 11879456909) (lf 11879456909)) (node (lf 1482931) (lf 9371981919621785370682) (lf 1482931) (lf 1482931)) (node (lf 14832787653) (lf 846773496901402644) (lf 14832787653) (lf 14832787653)) (lf 7986798679)) (node (node (lf 102264984453258) (lf 810743593928343580) (lf 102264984453258) (lf 102264984453258)) (node (lf 105016045559987) (lf 1144040757645852762) (lf 105016045559987) (lf 105016045559987)) (node (lf 68725718491165) (lf 7231844337501482516506) (lf 68725718491165) (lf 68725718491165)) (lf 3383707)) (node (node (lf 1368103) (lf 1144050653250650140) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 8191020978444014092300) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642343) (lf 122056797306916) (lf 66528037642343) (lf 66528037642343)) (lf 3195205)))) (node (node (node (node (lf 286731) (lf 3178841) (lf 286731) (lf 286731)) (node (lf 3825541157) (lf 9298086849239174463532) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 7674593209172499939340) (lf 14564270277) (lf 14564270277)) (node (lf 909421) (lf 127555160834096) (lf 909421) (lf 909421))) (node (node (lf 11476787339) (lf 6040027141) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 8855364995867386429492) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609439694991) (lf 7010555459613533536270) (lf 122609439694991) (lf 122609439694991)) (lf 111225344864161882050265136)) (node (node (lf 10182728842672787832836) (lf 113258623877198) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103915996881045) (lf 1135019264605634636) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110882003) (lf 846761402407534614) (lf 122610110882003) (lf 122610110882003)) (lf 136904835801273)) (node (node (lf 2214780943) (lf 1144013269854748700) (lf 2214780943) (lf 2214780943)) (node (lf 4228341807) (lf 1130525561790906382) (lf 4228341807) (lf 4228341807)) (node (lf 140202699579599) (lf 7674737332057157451802) (lf 140202699579599) (lf 140202699579599)) (lf 3326229))) (node (node (node (lf 7158066364012550996100) (lf 3408231) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 9372080991117006307372) (lf 3154485291) (lf 3154485291)) (node (lf 927853687049044106) (lf 108861046964236) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958059) (lf 13289095238) (lf 1958059) (lf 1958059))) (node (node (lf 918828891447050372) (lf 1080958476085460999) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715651750) (lf 9372026952319524274228) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396576851988690042896) (lf 7674728318260832927758) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1085497268139327664)) (node (node (lf 3825410071) (lf 138547391594586) (lf 3825410071) (lf 3825410071)) (node (lf 12013854871) (lf 1135020364117262414) (lf 12013854871) (lf 12013854871)) (node (lf 66526426882121) (lf 8191093041535610290198) (lf 66526426882121) (lf 66526426882121)) (lf 1711436586065756252)) (node (node (lf 10551816850932691550222) (lf 1135019264605519900) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 4228325409) (lf 936838889090973732) (lf 4228325409) (lf 4228325409)) (node (lf 122060287901856) (lf 990895282852692000) (lf 122060287901856) (lf 122060287901856)) (lf 3309863))) (node (node (node (lf 1368199) (lf 3539313) (lf 1368199) (lf 1368199)) (node (lf 11068262641749675245580) (lf 9298077843139431333934) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121509793849485) (lf 6493929531958414721038) (lf 121509793849485) (lf 121509793849485)) (node (lf 2072813) (lf 114362363281476) (lf 2072813) (lf 2072813))) (node (node (lf 5435957263) (lf 1116988373152940039) (lf 5435957263) (lf 5435957263)) (node (lf 132503030849705) (lf 963872580879171642) (lf 132503030849705) (lf 132503030849705)) (node (lf 1728595) (lf 5903651739295679725588) (lf 1728595) (lf 1728595)) (lf 2056371)) (node (node (lf 14563942553) (lf 783720896249823260) (lf 14563942553) (lf 14563942553)) (node (lf 12416622761) (lf 8855473100950141190230) (lf 12416622761) (lf 12416622761)) (node (lf 16711885001) (lf 8191246163922941165590) (lf 16711885001) (lf 16711885001)) (lf 1148555360443678942)) (node (node (lf 12013854883) (lf 131948912263196) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 5903597691702104670220) (lf 1613893) (lf 1613893)) (node (lf 108203214755541699262988326) (lf 8191345248612301635616) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359035))) (node (node (node (lf 1253521) (lf 3506557) (lf 1253521) (lf 1253521)) (node (lf 130304812884133) (lf 1144009971320176686) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232104501263) (lf 8191048001141289992206) (lf 52232104501263) (lf 52232104501263)) (lf 7449731119)) (node (node (lf 14027202705) (lf 1080966174076698682) (lf 14027202705) (lf 14027202705)) (node (lf 1532083) (lf 9298276008120105762874) (lf 1532083) (lf 1532083)) (node (lf 14832836757) (lf 101165002326036) (lf 14832836757) (lf 14832836757)) (lf 2040055)) (node (node (lf 51129505521691) (lf 963865983540641820) (lf 51129505521691) (lf 51129505521691)) (node (lf 105015911276699) (lf 1135043453861691482) (lf 105015911276699) (lf 105015911276699)) (node (lf 16980353229) (lf 8191075029336124031002) (lf 16980353229) (lf 16980353229)) (lf 3260681)) (node (node (lf 10846892702916925472774) (lf 783720899202629676) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8486466154191170060422) (lf 8117243009348296425484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642281) (lf 104464745218086) (lf 66528037642281) (lf 66528037642281)) (lf 3375437)))) (node (node (node (node (lf 1138821) (lf 3342681) (lf 1138821) (lf 1138821)) (node (lf 7046897705) (lf 9371909854331165917228) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 8117360102938608271372) (lf 15638143177) (lf 15638143177)) (node (lf 892971) (lf 104465953177656) (lf 892971) (lf 892971))) (node (node (lf 7453250302387237781643) (lf 131948911755271) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 8855401024664405458996) (lf 97318524510375) (lf 97318524510375)) (node (lf 131406606491791) (lf 846777894545326094) (lf 131406606491791) (lf 131406606491791)) (lf 132507192074449)) (node (node (lf 12147957909) (lf 117656670388310) (lf 12147957909) (lf 12147957909)) (node (lf 846776247694688404) (lf 9372026965513663807564) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 119311441649815) (lf 8117261029244364079126) (lf 119311441649815) (lf 119311441649815)) (lf 1121531562716496056)) (node (node (lf 6375612431) (lf 102260621656092) (lf 6375612431) (lf 6375612431)) (node (lf 8523341871) (lf 1130488178931875862) (lf 8523341871) (lf 8523341871)) (node (lf 14967087265) (lf 114359544709146) (lf 14967087265) (lf 14967087265)) (lf 3391773))) (node (node (node (lf 565253) (lf 3260777) (lf 565253) (lf 565253)) (node (lf 90067113590792198824411146) (lf 9297969756748374245422) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132727140421) (lf 120955675049996) (lf 51132727140421) (lf 51132727140421)) (node (lf 1126030764565676202) (lf 14765490268) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 5301985295) (lf 810743599364210734) (lf 5301985295) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 7600977394952135344186) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448525) (lf 118756785979406) (lf 14027448525) (lf 14027448525)) (lf 958515)) (node (node (lf 5972893717) (lf 139646433181703) (lf 5972893717) (lf 5972893717)) (node (lf 855785096216887446) (lf 9298194954321929224270) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12691900403601495359512) (lf 96767089967126) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 139105000063196)) (node (node (lf 1318945) (lf 1035941170838618140) (lf 1318945) (lf 1318945)) (node (lf 175926021652528) (lf 11811971120) (lf 175926021652528) (lf 175926021652528)) (node (lf 15906709669) (lf 8117423164328507850784) (lf 15906709669) (lf 15906709669)) (lf 3359023))) (node (node (node (lf 335879) (lf 3375481) (lf 335879) (lf 335879)) (node (lf 11068532859376786243596) (lf 8855364992568851546158) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130305886822541) (lf 8117243010447808053262) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484269) (lf 114362497499206) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288604689) (lf 963869285229969460) (lf 3288604689) (lf 3288604689)) (node (lf 797232803100295312) (lf 9298122885732774887482) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761491) (lf 8191048004439824875540) (lf 1761491) (lf 1761491)) (lf 8121131061)) (node (node (lf 6107144219) (lf 927836086473162780) (lf 6107144219) (lf 6107144219)) (node (lf 16711622809) (lf 9298239994716249522262) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357961242) (lf 8191345243114743496726) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9408965512754617893054)) (node (node (lf 10773132748219717271556) (lf 1080990361923141660) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13758931139) (lf 8117206980551277395980) (lf 13758931139) (lf 13758931139)) (node (lf 135805324288199) (lf 127554087092256) (lf 135805324288199) (lf 135805324288199)) (lf 3506491))) (node (node (node (lf 1646745) (lf 3408255) (lf 1646745) (lf 1646745)) (node (lf 8707655931444491223180) (lf 9150666020136072118318) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644899552838074382) (lf 7010483402019495477262) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16175194287)) (node (node (lf 10134659219) (lf 963882476215304197) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 8855365009061525962828) (lf 12550824083) (lf 12550824083)) (node (lf 120960776290452) (lf 999902481302142996) (lf 120960776290452) (lf 120960776290452)) (lf 16577781975)) (node (node (lf 18143888187405) (lf 1116988373152940060) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224218816401005428890) (lf 9298240003512342544486) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451415) (lf 846773497304055834) (lf 69825364451415) (lf 69825364451415)) (lf 3244301)) (node (node (lf 15503532199) (lf 8855247897879028072492) (lf 15503532199) (lf 15503532199)) (node (lf 5436416071) (lf 846761401736445964) (lf 5436416071) (lf 5436416071)) (node (lf 15638257833) (lf 990895283926433840) (lf 15638257833) (lf 15638257833)) (lf 3440975)))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 1135001672419590188) (lf 15637749927) (lf 15637749927)) (node (lf 6107553867) (lf 855787292689154060) (lf 6107553867) (lf 6107553867)) (node (lf 614443) (lf 120958627840056) (lf 614443) (lf 614443))) (node (node (lf 80999653353768227677749252) (lf 138546786828295) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015240155279) (lf 1080962874132348980) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781650092566125297806) (lf 12617629710) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507057856689)) (node (node (lf 5838659603) (lf 1117010364258517078) (lf 5838659603) (lf 5838659603)) (node (lf 12819308711) (lf 963883575995449422) (lf 12819308711) (lf 12819308711)) (node (lf 135804653068439) (lf 846764700942467094) (lf 135804653068439) (lf 135804653068439)) (lf 1007707)) (node (node (lf 6375563287) (lf 1135009369000722460) (lf 6375563287) (lf 6375563287)) (node (lf 8523341883) (lf 1130494776270176282) (lf 8523341883) (lf 8523341883)) (node (lf 14832836817) (lf 122056126218266) (lf 14832836817) (lf 14832836817)) (lf 3408159))) (node (node (node (lf 1613957) (lf 3539307) (lf 1613957) (lf 1613957)) (node (lf 11611234443) (lf 837765194242801710) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 5682263785514463297550) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194605) (lf 114361960628286) (lf 7584194605) (lf 7584194605))) (node (node (lf 927820697673220230) (lf 963865986695086126) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288719401) (lf 8855355991966666555450) (lf 3288719401) (lf 3288719401)) (node (lf 14027448465) (lf 122055320911886) (lf 14027448465) (lf 14027448465)) (lf 811091)) (node (node (lf 10268893333) (lf 1135039055815114757) (lf 10268893333) (lf 10268893333)) (node (lf 1107989974287171734) (lf 9298276019115222040654) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 16711885015) (lf 891816090379272214) (lf 16711885015) (lf 16711885015)) (lf 2089087)) (node (node (lf 270361) (lf 1144027563506122780) (lf 270361) (lf 270361)) (node (lf 175925618933792) (lf 2056380) (lf 175925618933792) (lf 175925618933792)) (node (lf 15839592612) (lf 7969876233336327274528) (lf 15839592612) (lf 15839592612)) (lf 3211569))) (node (node (node (lf 598057) (lf 3473785) (lf 598057) (lf 598057)) (node (lf 95119232770189) (lf 8855401021365870575662) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 5903651735997144842254) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523751535) (lf 120960238452816) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805715087) (lf 1116991671687872517) (lf 10805715087) (lf 10805715087)) (node (lf 1080961229026295952) (lf 1135009369000984634) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134419) (lf 7010483405318030360596) (lf 14430134419) (lf 14430134419)) (lf 8121147495)) (node (node (lf 102264984453258) (lf 1080958476085461020) (lf 102264984453258) (lf 102264984453258)) (node (lf 11585104751532957909018) (lf 9372081014206750490710) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810525) (lf 127553416003606) (lf 1810525) (lf 1810525)) (lf 3449251)) (node (node (lf 12148056227) (lf 1117024657037197340) (lf 12148056227) (lf 12148056227)) (node (lf 1630279) (lf 846758103201513484) (lf 1630279) (lf 1630279)) (node (lf 1108016365787996358) (lf 999902482375884836) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3408193))) (node (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 9372062977818008420398) (lf 1433647) (lf 1433647)) (node (lf 122609573945543) (lf 8191075022739054264334) (lf 122609573945543) (lf 122609573945543)) (lf 17114718415)) (node (node (lf 10403111059) (lf 1035940073407561804) (lf 10403111059) (lf 10403111059)) (node (lf 11363716797751741530148) (lf 963882476483821644) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1761367) (lf 107762072190996) (lf 1761367) (lf 1761367)) (lf 66527500640313)) (node (node (lf 10478164982626875818004) (lf 918833285130780700) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 139100906021037) (lf 9298276037806919712880) (lf 139100906021037) (lf 139100906021037)) (node (lf 8523604059) (lf 855787293628678170) (lf 8523604059) (lf 8523604059)) (lf 3162383)) (node (node (lf 15503581351) (lf 7896125292435443646508) (lf 15503581351) (lf 15503581351)) (node (lf 5973352521) (lf 84671790792716) (lf 5973352521) (lf 5973352521)) (node (lf 16712081641) (lf 7674728336952530599984) (lf 16712081641) (lf 16712081641)) (lf 3211601))))) (node (node (node (node (node (lf 155655) (lf 3424599) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 927836087278747692) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 8191075021639542636556) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803273) (lf 8191345257408394657840) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476770955) (lf 112159112134684) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 9150503893848021368884) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967695) (lf 7674593210272011567118) (lf 131405666967695) (lf 131405666967695)) (lf 62129454063665)) (node (node (lf 7748434236364146507923) (lf 1135019265209892940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 9371909871923351961676) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 127553281785876) (lf 52232641372183) (lf 52232641372183)) (lf 136905775456473)) (node (node (lf 2214813711) (lf 1080962874132037660) (lf 2214813711) (lf 2214813711)) (node (lf 138551150198956) (lf 1130488178395004942) (lf 138551150198956) (lf 138551150198956)) (node (lf 14967038159) (lf 8191210137324945391642) (lf 14967038159) (lf 14967038159)) (lf 3227925))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 15637815465) (lf 9372026947921477763116) (lf 15637815465) (lf 15637815465)) (node (lf 13758980235) (lf 8117423153333391573004) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 13154877508) (lf 1941675) (lf 1941675))) (node (node (lf 774698310208405636) (lf 1035922481221517356) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403384938639) (lf 9150620987438333214772) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843418185) (lf 8191210130727875624974) (lf 62127843418185) (lf 62127843418185)) (lf 8892402629997261095088)) (node (node (lf 1253401) (lf 131950321729626) (lf 1253401) (lf 1253401)) (node (lf 16577405079) (lf 9371909873022863589454) (lf 16577405079) (lf 16577405079)) (node (lf 9076770979996205891734) (lf 8191075027137100775446) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2072701)) (node (node (lf 6375530511) (lf 1035940071326973980) (lf 6375530511) (lf 6375530511)) (node (lf 17114325167) (lf 16845586458) (lf 17114325167) (lf 17114325167)) (node (lf 999920078052524192) (lf 8191183119025716002848) (lf 999920078052524192) (lf 999920078052524192)) (lf 3309861))) (node (node (node (lf 581639) (lf 3457393) (lf 581639) (lf 581639)) (node (lf 12550758539) (lf 9371783754641110941742) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114897932) (lf 81373390077966) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16980517101) (lf 7674737355146901635140) (lf 16980517101) (lf 16980517101))) (node (node (lf 1140973581) (lf 1035923580733145134) (lf 1140973581) (lf 1140973581)) (node (lf 97318524526761) (lf 8486430117691059191866) (lf 97318524526761) (lf 97318524526761)) (node (lf 16174948553) (lf 7969669061156398088212) (lf 16174948553) (lf 16174948553)) (lf 2023635)) (node (node (lf 12416393365) (lf 1144050653720461432) (lf 12416393365) (lf 12416393365)) (node (lf 8120639529) (lf 1117010363385856086) (lf 8120639529) (lf 8120639529)) (node (lf 2040025) (lf 8191210135125922136086) (lf 2040025) (lf 2040025)) (lf 115457101795695841518534718)) (node (node (lf 2886000675) (lf 1135024762163740700) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 16846127196) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 8191291205416773091360) (lf 57731273252903) (lf 57731273252903)) (lf 3522869))) (node (node (node (lf 1253509) (lf 3416479) (lf 1253509) (lf 1253509)) (node (lf 130304812916909) (lf 1080959575597465646) (lf 130304812916909) (lf 130304812916909)) (node (lf 52232238784583) (lf 7674539167076483022862) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449927727) (lf 127558113624156) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940557) (lf 1144013270325116980) (lf 14026940557) (lf 14026940557)) (node (lf 12550840499) (lf 9150666026733141884986) (lf 12550840499) (lf 12550840499)) (node (lf 14832787605) (lf 7674638249566820237332) (lf 14832787605) (lf 14832787605)) (lf 17114800375)) (node (node (lf 102264984453258) (lf 837765192095219740) (lf 102264984453258) (lf 102264984453258)) (node (lf 105016045559963) (lf 1117024657037197402) (lf 105016045559963) (lf 105016045559963)) (node (lf 1567303803656044572) (lf 7674566195271317061658) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 3178761)) (node (node (lf 25841275035683) (lf 1144052852273938460) (lf 25841275035683) (lf 25841275035683)) (node (lf 127008023109831) (lf 81373255860236) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243913) (lf 96768163708966) (lf 62129454243913) (lf 62129454243913)) (lf 3227973)))) (node (node (node (node (lf 548875) (lf 3211609) (lf 548875) (lf 548875)) (node (lf 7046766629) (lf 963864884297777196) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 6789194529629104635916) (lf 15638012101) (lf 15638012101)) (node (lf 893027) (lf 999902483718062136) (lf 893027) (lf 893027))) (node (node (lf 13624270987) (lf 8926216220) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 9150512901047276126260) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131406606491847) (lf 7674638246268285353998) (lf 131406606491847) (lf 131406606491847)) (lf 13577312605488510795824)) (node (node (lf 10182836929063844724740) (lf 1035941172919189582) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 846777897163571364) (lf 1144026463994593356) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 119311441748119) (lf 7010456384819777716246) (lf 119311441748119) (lf 119311441748119)) (lf 136905708339416)) (node (node (lf 4228128791) (lf 918836583665713180) (lf 4228128791) (lf 4228128791)) (node (lf 516155) (lf 16845488142) (lf 516155) (lf 516155)) (node (lf 139652943757518) (lf 8191246166121964421146) (lf 139652943757518) (lf 139652943757518)) (lf 3162391))) (node (node (node (lf 106501) (lf 3424615) (lf 106501) (lf 106501)) (node (lf 3959791659) (lf 6862999539014284247086) (lf 3959791659) (lf 3959791659)) (node (lf 1679437) (lf 114358605185036) (lf 1679437) (lf 1679437)) (node (lf 2056395) (lf 13960183888) (lf 2056395) (lf 2056395))) (node (node (lf 918828891648401540) (lf 1135001673023848492) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781442908838841073806) (lf 9298276004821570879540) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716465226540220432) (lf 8191237152325639897102) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 974965)) (node (node (lf 5972893719) (lf 138546787336199) (lf 5972893719) (lf 5972893719)) (node (lf 12819161239) (lf 1144027563506221134) (lf 12819161239) (lf 12819161239)) (node (lf 66526426882073) (lf 7305658333195195957270) (lf 66526426882073) (lf 66526426882073)) (lf 1711436586065690716)) (node (node (lf 10551960982613844508694) (lf 1144026463994478620) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 4228259873) (lf 936839988602601510) (lf 4228259873) (lf 4228259873)) (node (lf 120960776274080) (lf 999902482107449376) (lf 120960776274080) (lf 120960776274080)) (lf 3162411))) (node (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786292772) (lf 9371864819434403758126) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912724033677) (lf 846759202847375374) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941709) (lf 118760409858116) (lf 1941709) (lf 1941709))) (node (node (lf 2214731789) (lf 1135002772535476270) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849681) (lf 8486466146488078221370) (lf 132503030849681) (lf 132503030849681)) (node (lf 6107619411) (lf 846761402273316884) (lf 6107619411) (lf 6107619411)) (lf 1728691)) (node (node (lf 14564139161) (lf 810742494416699420) (lf 14564139161) (lf 14564139161)) (node (lf 12416622745) (lf 9298194958719975735382) (lf 12416622745) (lf 12416622745)) (node (lf 16711884953) (lf 8191291199919214952470) (lf 16711884953) (lf 16711884953)) (lf 1148555360443678910)) (node (node (lf 801734203301724323) (lf 136347495645212) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 11953832472922519257092) (lf 7010402336126691033100) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563297027211302) (lf 120957017227296) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391803))) (node (node (node (lf 1384593) (lf 3539325) (lf 1384593) (lf 1384593)) (node (lf 130304812884109) (lf 8855473078959908634670) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929465414) (lf 84671925010446) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16175194343)) (node (node (lf 1204243) (lf 1116994971095728186) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 9372080998813587701818) (lf 1466531) (lf 1466531)) (node (lf 14564237461) (lf 855787293226024980) (lf 14564237461) (lf 14564237461)) (lf 17114783975)) (node (node (lf 15944730714125) (lf 95663551791132) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029098) (lf 1144050653250650202) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353229) (lf 87971265249306) (lf 16980353229) (lf 16980353229)) (lf 3293449)) (node (node (lf 10847144907794660253702) (lf 9150368781461153497132) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8486466157489772093574) (lf 8191029985643268849676) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13282196222757367775272) (lf 7231952435987167510576) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3457357)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 11342766245) (lf 1035922479141044268) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 96766418878476) (lf 1663051) (lf 1663051)) (node (lf 909387) (lf 107764488110136) (lf 909387) (lf 909387))) (node (node (lf 1155085) (lf 136347495137285) (lf 1155085) (lf 1155085)) (node (lf 97318524510351) (lf 9150548929844295155764) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125297862) (lf 8191183109130111352846) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192074417)) (node (node (lf 810731505810817156) (lf 117656804606038) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 846777897163456660) (lf 9298276018015710412876) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122609976631447) (lf 8191048005539336503318) (lf 122609976631447) (lf 122609976631447)) (lf 136904768684216)) (node (node (lf 6375858209) (lf 1035930175722176540) (lf 6375858209) (lf 6375858209)) (node (lf 1040447) (lf 1130507970141470742) (lf 1040447) (lf 1040447)) (node (lf 14967054545) (lf 118757591285786) (lf 14967054545) (lf 14967054545)) (lf 3490077))) (node (node (node (lf 1155205) (lf 3359083) (lf 1155205) (lf 1155205)) (node (lf 11745468587) (lf 7527109347266800336942) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 122055186694156) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 14899707998) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723237347941498886) (lf 837765197128482862) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1450033) (lf 7896125300132025040954) (lf 1450033) (lf 1450033)) (node (lf 132505178595533) (lf 8191345238716696985614) (lf 132505178595533) (lf 132505178595533)) (lf 974947)) (node (node (lf 3825475609) (lf 139647037456474) (lf 3825475609) (lf 3825475609)) (node (lf 1107989974287270054) (lf 9150666037728258162766) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1549304248486395928) (lf 8191183113528157863958) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 139105000063164)) (node (node (lf 2214830105) (lf 1080977167783411740) (lf 2214830105) (lf 2214830105)) (node (lf 175926021652512) (lf 16845766704) (lf 175926021652512) (lf 175926021652512)) (node (lf 15637979301) (lf 8191210140623480274976) (lf 15637979301) (lf 15637979301)) (lf 3408175))) (node (node (node (lf 598023) (lf 3408249) (lf 598023) (lf 598023)) (node (lf 103915728511147) (lf 9298086850338686091310) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306960629901) (lf 8191029986742780477454) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906480301) (lf 120959567364166) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436088337) (lf 98964972716084) (lf 5436088337) (lf 5436088337)) (node (lf 1080961229026328744) (lf 1035930175722438714) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1728707) (lf 84672327663636) (lf 1728707) (lf 1728707)) (lf 8389566517)) (node (node (lf 50031738724379) (lf 963864884028997660) (lf 50031738724379) (lf 50031738724379)) (node (lf 1116994424494424216) (lf 9372026971011221946454) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 104576584825608357357895706) (lf 120956346138646) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162371)) (node (node (lf 10773132750418941878276) (lf 1117019159478976540) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 13758931139) (lf 8190993956846249820172) (lf 13758931139) (lf 13758931139)) (node (lf 128108608413863) (lf 7674638258362913259556) (lf 128108608413863) (lf 128108608413863)) (lf 3522875))) (node (node (node (lf 1646761) (lf 3441023) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488486540) (lf 9298239972726016966702) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858300615) (lf 7231844330904412749838) (lf 114912858300615) (lf 114912858300615)) (lf 17114718439)) (node (node (lf 10403094675) (lf 963882479369502796) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 9150512914241415659596) (lf 1482805) (lf 1482805)) (node (lf 118761350267028) (lf 12617678868) (lf 118761350267028) (lf 118761350267028)) (lf 2023655)) (node (node (lf 51129505521685) (lf 1135002771930857500) (lf 51129505521685) (lf 51129505521685)) (node (lf 9224227823600260169882) (lf 9372026979807314968678) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6376087639) (lf 8191147086930162090010) (lf 6376087639) (lf 6376087639)) (lf 3260685)) (node (node (lf 11745419427) (lf 9150395803058917769260) (lf 11745419427) (lf 11745419427)) (node (lf 5973286983) (lf 7010456379322219577356) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803303) (lf 12617908272) (lf 136905372803303) (lf 136905372803303)) (lf 3457359)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 11879653541) (lf 1144008871808548908) (lf 11879653541) (lf 11879653541)) (node (lf 6107521091) (lf 990895281510514700) (lf 6107521091) (lf 6107521091)) (node (lf 109412288176133264657432618) (lf 122058139484216) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81000833945388945089052676) (lf 139646903238684) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403519221903) (lf 1116991671688183860) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125265038) (lf 7231979438893234110478) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507057660081)) (node (node (lf 10256777027746147745798) (lf 1135024762768031830) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819308695) (lf 8486466157483194499150) (lf 12819308695) (lf 12819308695)) (node (lf 135804116066455) (lf 7010483406417541988374) (lf 135804116066455) (lf 135804116066455)) (lf 1007675)) (node (node (lf 4228079631) (lf 1144016568389681180) (lf 4228079631) (lf 4228079631)) (node (lf 8523341871) (lf 138001327013914) (lf 8523341871) (lf 8523341871)) (node (lf 14832836769) (lf 127553684439066) (lf 14832836769) (lf 14832836769)) (lf 3490079))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 11745452195) (lf 8486340039101441851438) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939109294114947140) (lf 5903624714399380570126) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501005) (lf 118760007204926) (lf 8389501005) (lf 8389501005))) (node (node (lf 7600842263877932630150) (lf 95663551791109) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583703087) (lf 9150503897146556252218) (lf 7583703087) (lf 7583703087)) (node (lf 132505178595473) (lf 127552879132686) (lf 132505178595473) (lf 132505178595473)) (lf 811059)) (node (node (lf 10805780631) (lf 1135039056419192944) (lf 10805780631) (lf 10805780631)) (node (lf 1107989973884518550) (lf 9372062995410194464846) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14564384921) (lf 972880883672088598) (lf 14564384921) (lf 14564384921)) (lf 14093884496544902529118)) (node (node (lf 270353) (lf 117653784674332) (lf 270353) (lf 270353)) (node (lf 1597507) (lf 936853182742134846) (lf 1597507) (lf 1597507)) (node (lf 129757942939812) (lf 8191237162221244547104) (lf 129757942939812) (lf 129757942939812)) (lf 3309873))) (node (node (node (lf 79791760605869320014184452) (lf 3187075) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460059277) (lf 9150548926545760272430) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898132620) (lf 6493947546356924235790) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211023) (lf 122059750096976) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879456911) (lf 1116991672560844852) (lf 11879456911) (lf 11879456911)) (node (lf 1080961228892078224) (lf 1144016568389943354) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14832836819) (lf 7969714097152671875092) (lf 14832836819) (lf 14832836819)) (lf 8121147479)) (node (node (lf 10403070090) (lf 1116987273641295900) (lf 10403070090) (lf 10403070090)) (node (lf 11585104751532957843482) (lf 1080990361923141722) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 68725718605901) (lf 6493974574551758274586) (lf 68725718605901) (lf 68725718605901)) (lf 3482023)) (node (node (lf 11611218085) (lf 1135039055815114780) (lf 11611218085) (lf 11611218085)) (node (lf 47834058006599) (lf 7010429357724455305228) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365787996326) (lf 12617809956) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3473729))) (node (node (node (lf 1812045835) (lf 126452763508743) (lf 1812045835) (lf 1812045835)) (node (lf 26941189349415) (lf 9372080992216517935150) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967751) (lf 8560009904213916385294) (lf 131405666967751) (lf 131405666967751)) (lf 17114718383)) (node (node (lf 12013723795) (lf 1080976069681348684) (lf 12013723795) (lf 12013723795)) (node (lf 11363716796102272647188) (lf 8486466156383682871372) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48934106587207) (lf 114359142055956) (lf 48934106587207) (lf 48934106587207)) (lf 13872496543863466164312)) (node (node (lf 10478164982626875817996) (lf 927840484519739420) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 139100905971885) (lf 9372063014101892137072) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364418639) (lf 990895282450038810) (lf 69825364418639) (lf 69825364418639)) (lf 3211535)) (node (node (lf 8486285992611741450374) (lf 918828888023990316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094345) (lf 6493974566855176880140) (lf 7047094345) (lf 7047094345)) (node (lf 16175145161) (lf 107763951239216) (lf 16175145161) (lf 16175145161)) (lf 3244369))))) (node (node (node (node (node (lf 548871) (lf 3473751) (lf 548871) (lf 548871)) (node (lf 7046766631) (lf 8855364991469339918380) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 87970325725196) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803241) (lf 120958090969136) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624254603) (lf 113258623778844) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994319) (lf 9298077846437966217268) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609439695047) (lf 91268994875406) (lf 122609439695047) (lf 122609439695047)) (lf 13577312605488510992464)) (node (node (lf 1220629) (lf 1135019264605519879) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 1080976068271882316) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 5903651740395191353366) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 136905775456441)) (node (node (lf 4228128795) (lf 1116991671687872540) (lf 4228128795) (lf 4228128795)) (node (lf 138551150149804) (lf 1130507969604599822) (lf 138551150149804) (lf 138551150149804)) (node (lf 17114587351) (lf 104463939911706) (lf 17114587351) (lf 17114587351)) (lf 3277077))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 15637881001) (lf 9298276000423524368428) (lf 15637881001) (lf 15637881001)) (node (lf 13893198019) (lf 104463000387596) (lf 13893198019) (lf 13893198019)) (node (lf 2056431) (lf 972886383780364358) (lf 2056431) (lf 2056431))) (node (node (lf 918813498284261508) (lf 1035922479140667399) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131404458745999) (lf 9150666023434607001652) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843418129) (lf 104463134605326) (lf 62127843418129) (lf 62127843418129)) (lf 1085498367919390896)) (node (node (lf 1677910037) (lf 136348368306266) (lf 1677910037) (lf 1677910037)) (node (lf 12819259559) (lf 1080977167783510094) (lf 12819259559) (lf 12819259559)) (node (lf 9076798002144061472918) (lf 8560009908611962896406) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14020088513050675347548)) (node (node (lf 6375858199) (lf 1080976068271767580) (lf 6375858199) (lf 6375858199)) (node (lf 139650796044462) (lf 1130507970812559392) (lf 139650796044462) (lf 139650796044462)) (node (lf 122060556402848) (lf 101165807632416) (lf 122060556402848) (lf 122060556402848)) (lf 3162407))) (node (node (node (lf 1171591) (lf 3482023) (lf 1171591) (lf 1171591)) (node (lf 1417261) (lf 7896125293534955274286) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 5682272792713718054926) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177933) (lf 8191246189211708604484) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731791) (lf 1080959577006932014) (lf 2214731791) (lf 2214731791)) (node (lf 97318524526737) (lf 8855364999165921312826) (lf 97318524526737) (lf 97318524526737)) (node (lf 16174948497) (lf 8117243013746342936596) (lf 16174948497) (lf 16174948497)) (lf 2023603)) (node (node (lf 14563877013) (lf 1144050653250650119) (lf 14563877013) (lf 14563877013)) (node (lf 8120639513) (lf 1135024762163773526) (lf 8120639513) (lf 8120639513)) (node (lf 1777817) (lf 104463671476246) (lf 1777817) (lf 1777817)) (lf 140204310257855)) (node (node (lf 3422871587) (lf 1144031961552699420) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 16846143582) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 114359947362336) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277113))) (node (node (node (lf 1384581) (lf 3441021) (lf 1384581) (lf 1384581)) (node (lf 130304007577741) (lf 1116988373153300526) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523106831) (lf 7969687072256372719630) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735119) (lf 127558247841886) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879587985) (lf 963872583764852794) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 9298239979323086733370) (lf 12148170915) (lf 12148170915)) (node (lf 14161584277) (lf 8117360107336654782484) (lf 14161584277) (lf 14161584277)) (lf 16712130791)) (node (node (lf 18143888236565) (lf 918829986595848220) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399648923) (lf 1135039055815114842) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810637) (lf 7969714100451206758426) (lf 1810637) (lf 1810637)) (lf 3211529)) (node (node (lf 56628003282983) (lf 6862972516317008347180) (lf 56628003282983) (lf 56628003282983)) (node (lf 7896134315035445444742) (lf 5903633720499123699724) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243881) (lf 101166210285606) (lf 62129454243881) (lf 62129454243881)) (lf 3342661)))) (node (node (node (node (lf 548883) (lf 3227993) (lf 548883) (lf 548883)) (node (lf 3825606697) (lf 8486466138791496826924) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 846773496364531724) (lf 14564335817) (lf 14564335817)) (node (lf 1007725) (lf 12617973816) (lf 1007725) (lf 1007725))) (node (node (lf 11476885643) (lf 6040027143) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122137102) (lf 9371873829932193398836) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609439662223) (lf 8191147080333092323342) (lf 122609439662223) (lf 122609439662223)) (lf 13577312605488242360368)) (node (node (lf 10182836931263069331460) (lf 1080977169192976462) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 846777897163571348) (lf 9298194953222417596492) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 122610110881991) (lf 7231817313704694988822) (lf 122610110881991) (lf 122610110881991)) (lf 136905708339384)) (node (node (lf 6375612439) (lf 927843783054671900) (lf 6375612439) (lf 6375612439)) (node (lf 8523341883) (lf 936830092997951508) (lf 8523341883) (lf 8523341883)) (node (lf 14967087321) (lf 108861986488346) (lf 14967087321) (lf 14967087321)) (lf 3211543))) (node (node (node (lf 172037) (lf 3457383) (lf 172037) (lf 172037)) (node (lf 3154468899) (lf 810743596478529582) (lf 3154468899) (lf 3154468899)) (node (lf 44535388921869) (lf 118756651761676) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056363) (lf 999917877149286488) (lf 2056363) (lf 2056363))) (node (node (lf 1171471) (lf 1144008872278605868) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651726) (lf 9372062981116543303732) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396716465226540187664) (lf 108861181181966) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 958563)) (node (node (lf 2214797333) (lf 139646433181701) (lf 2214797333) (lf 2214797333)) (node (lf 16577454231) (lf 8855473096552094679118) (lf 16577454231) (lf 16577454231)) (node (lf 1549287205854838808) (lf 8191102048734865047574) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 14020088513050675347548)) (node (node (lf 10551960982613844508686) (lf 963883575726948380) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 3825606689) (lf 936845486160740400) (lf 3825606689) (lf 3825606689)) (node (lf 843875) (lf 12617777184) (lf 843875) (lf 843875)) (lf 3375405))) (node (node (node (lf 139271) (lf 3424627) (lf 139271) (lf 139271)) (node (lf 11068532859376786292748) (lf 927837186790375470) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121510062301325) (lf 7010438366023221690382) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941677) (lf 120959433146436) (lf 1941677) (lf 1941677))) (node (node (lf 3288473613) (lf 1144009971790233646) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833321) (lf 8855401027962940342330) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107586627) (lf 7010456383720266088468) (lf 6107586627) (lf 6107586627)) (lf 137455463973042)) (node (node (lf 1269787) (lf 837764092583575580) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 9371981935014948159574) (lf 16711622837) (lf 16711622837)) (node (lf 52233044189211) (lf 114359276273686) (lf 52233044189211) (lf 52233044189211)) (lf 1148555360443547838)) (node (node (lf 1351717) (lf 138546787336220) (lf 1351717) (lf 1351717)) (node (lf 1459205866317692932) (lf 7305550241306580729868) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 131407277777095) (lf 8560289137286418513952) (lf 131407277777095) (lf 131407277777095)) (lf 3440955))) (node (node (node (lf 1646737) (lf 3359103) (lf 1646737) (lf 1646737)) (node (lf 6936768500368374268044) (lf 9150620984139798331438) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364581849158054887438) (lf 6493974567954688507918) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 17114734831)) (node (node (lf 1543675923) (lf 1135009369605242938) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 7896134317226884448332) (lf 1466515) (lf 1466515)) (node (lf 14832672917) (lf 972880883537870868) (lf 14832672917) (lf 14832672917)) (lf 17114783959)) (node (node (lf 51129237069845) (lf 1035923578652311580) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224227824150620029082) (lf 1144052852273938522) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 90170288537626) (lf 1826911) (lf 1826911)) (lf 3326217)) (node (node (lf 10847144907794593103878) (lf 9297942734051098345516) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466157489704943750) (lf 82472767504396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145191) (lf 8191183127821809025072) (lf 16175145191) (lf 16175145191)) (lf 3359055)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 11879653543) (lf 1080958476085837868) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 7674674273965792755724) (lf 5302231115) (lf 5302231115)) (node (lf 909355) (lf 114361557975096) (lf 909355) (lf 909355))) (node (node (lf 42333143932939) (lf 136347495137287) (lf 42333143932939) (lf 42333143932939)) (node (lf 105015240155303) (lf 9371909858729212428340) (lf 105015240155303) (lf 105015240155303)) (node (lf 8191291231262545068174) (lf 101164599672846) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507191877809)) (node (node (lf 1237015) (lf 1035945570965700694) (lf 1237015) (lf 1237015)) (node (lf 12819308723) (lf 9372062994310682837068) (lf 12819308723) (lf 12819308723)) (node (lf 118211661586583) (lf 84672461881366) (lf 118211661586583) (lf 118211661586583)) (lf 1024123)) (node (node (lf 1812127759) (lf 1080966172666970140) (lf 1812127759) (lf 1812127759)) (node (lf 4228341807) (lf 1130525562327777302) (lf 4228341807) (lf 4228341807)) (node (lf 14967054497) (lf 8191345245313766752282) (lf 14967054497) (lf 14967054497)) (lf 3522845))) (node (node (node (lf 1220741) (lf 3391851) (lf 1220741) (lf 1220741)) (node (lf 11611234467) (lf 7600896323561772761134) (lf 11611234467) (lf 11611234467)) (node (lf 51132727140365) (lf 127552744914956) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389533805) (lf 15570796648) (lf 8389533805) (lf 8389533805))) (node (node (lf 113811198713999) (lf 918829990421299246) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288719405) (lf 918836584605384762) (lf 3288719405) (lf 3288719405)) (node (lf 14027448521) (lf 120955809267726) (lf 14027448521) (lf 14027448521)) (lf 974931)) (node (node (lf 5972959257) (lf 1080990363332509798) (lf 5972959257) (lf 5972959257)) (node (lf 1107989974287270038) (lf 9298239990318203011150) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1777879) (lf 101165136543766) (lf 1777879) (lf 1777879)) (lf 139104999932092)) (node (node (lf 2214830097) (lf 1117005965339246620) (lf 2214830097) (lf 2214830097)) (node (lf 175926021586976) (lf 936849884207251512) (lf 175926021586976) (lf 175926021586976)) (node (lf 15906414757) (lf 104464342564896) (lf 15906414757) (lf 15906414757)) (lf 3457327))) (node (node (node (lf 598033) (lf 3424633) (lf 598033) (lf 598033)) (node (lf 97318390292621) (lf 963865983809404974) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 8559964868217642598414) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 122059079008326) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 1035926879268028468) (lf 5436219409) (lf 5436219409)) (node (lf 8855234388183685070992) (lf 1080966172667232314) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1728659) (lf 6493974571253223391252) (lf 1728659) (lf 1728659)) (lf 2023543)) (node (node (lf 6107127819) (lf 94564040146972) (lf 6107127819) (lf 6107127819)) (node (lf 1531963) (lf 9298276023513268551766) (lf 1531963) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 8560289131788860375062) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3219847)) (node (node (lf 99517413499043) (lf 1135033558256893980) (lf 99517413499043) (lf 99517413499043)) (node (lf 1614019) (lf 78074720927756) (lf 1614019) (lf 1614019)) (node (lf 131407143297191) (lf 96768029491236) (lf 131407143297191) (lf 131407143297191)) (lf 3350935))) (node (node (node (lf 7379454317793767374980) (lf 3473791) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709974640019669132) (lf 9372026949020989390894) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609573945547) (lf 7674566188674247294990) (lf 122609573945547) (lf 122609573945547)) (lf 16040911055)) (node (node (lf 12013707411) (lf 963882479503720524) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 9298086866831360507980) (lf 31339638464533) (lf 31339638464533)) (node (lf 120960373522580) (lf 8117423157731438084116) (lf 120960373522580) (lf 120960373522580)) (lf 2023639)) (node (node (lf 51129505521677) (lf 1144009971319816220) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916399665325) (lf 9298276032309361573990) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364451407) (lf 96767358402586) (lf 69825364451407) (lf 69825364451407)) (lf 3293453)) (node (node (lf 127005338427555) (lf 837764094731173932) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416069) (lf 8117261023746805940236) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404873) (lf 8191210149419573297200) (lf 132506789404873) (lf 132506789404873)) (lf 3490127)))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 1204363) (lf 1204363)) (node (lf 12416524453) (lf 8855473077860397006892) (lf 12416524453) (lf 12416524453)) (node (lf 6107521035) (lf 999902480765272076) (lf 6107521035) (lf 6107521035)) (node (lf 1958125) (lf 127555697705016) (lf 1958125) (lf 1958125))) (node (node (lf 81000834017446539126980612) (lf 783720902088310828) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 1135006070466101300) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092016033906830) (lf 7305766415188206534670) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132506789224625)) (node (node (lf 14429659287) (lf 1144031962022789206) (lf 14429659287) (lf 14429659287)) (node (lf 16577454265) (lf 8855401038958056620110) (lf 16577454265) (lf 16577454265)) (node (lf 9076798002144061571270) (lf 7231844335302459260950) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2072827)) (node (node (lf 6375563279) (lf 927853678659469340) (lf 6375563279) (lf 6375563279)) (node (lf 12819325103) (lf 1130507970409906202) (lf 12819325103) (lf 12819325103)) (node (lf 14832771233) (lf 8117360113933724549152) (lf 14832771233) (lf 14832771233)) (lf 3522847))) (node (node (node (lf 122887) (lf 3375473) (lf 122887) (lf 122887)) (node (lf 12550791339) (lf 8855274920576303972398) (lf 12550791339) (lf 12550791339)) (node (lf 100344237589254090412032012) (lf 846758103335731214) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389500973) (lf 120959030493246) (lf 8389500973) (lf 8389500973))) (node (node (lf 927837190414786694) (lf 95666437832750) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 7583703085) (lf 9298077849736501100602) (lf 7583703085) (lf 7583703085)) (node (lf 14027432137) (lf 5682272796012252938260) (lf 14027432137) (lf 14027432137)) (lf 679987)) (node (node (lf 12416393367) (lf 1135039055815114759) (lf 12416393367) (lf 12416393367)) (node (lf 1515577) (lf 9372081009808703979598) (lf 1515577) (lf 1515577)) (node (lf 16711885015) (lf 999902481436360726) (lf 16711885015) (lf 16711885015)) (lf 14093884496544902529086)) (node (node (lf 10805772432) (lf 1035945568885194780) (lf 10805772432) (lf 10805772432)) (node (lf 4765294659) (lf 1130525565012131902) (lf 4765294659) (lf 4765294659)) (node (lf 15570862244) (lf 107762877497376) (lf 15570862244) (lf 15570862244)) (lf 3391797))) (node (node (node (lf 1187975) (lf 3219847) (lf 1187975) (lf 1187975)) (node (lf 103915728511141) (lf 9298122879135705120814) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 846761401870663694) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210991) (lf 120960775323736) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940559) (lf 1116991671687872519) (lf 14026940559) (lf 14026940559)) (node (lf 1466419) (lf 8855473085556978401338) (lf 1466419) (lf 1466419)) (node (lf 14564352197) (lf 8191075026037589147668) (lf 14564352197) (lf 14564352197)) (lf 8523800679)) (node (node (lf 12483518610) (lf 1135001672419213340) (lf 12483518610) (lf 12483518610)) (node (lf 11585104749883086422042) (lf 1117019159478976602) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 51133398229021) (lf 846764701210902554) (lf 51133398229021) (lf 51133398229021)) (lf 3514795)) (node (node (lf 12148121765) (lf 1144046255204073500) (lf 12148121765) (lf 12148121765)) (node (lf 56630687899719) (lf 7674512144379207122956) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720617126) (lf 104464611000356) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3522881))) (node (node (node (lf 1812062219) (lf 139646903238663) (lf 1812062219) (lf 1812062219)) (node (lf 34637904994347) (lf 8855274923874838855732) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912858267791) (lf 87970459942926) (lf 114912858267791) (lf 114912858267791)) (lf 16040714415)) (node (node (lf 14161207443) (lf 1080976068271767559) (lf 14161207443) (lf 14161207443)) (node (lf 11363716797751741415444) (lf 8855401037858544992332) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 52232775721031) (lf 8191345242015231868948) (lf 52232775721031) (lf 52232775721031)) (lf 13872496543863466164280)) (node (node (lf 10478164980977407000588) (lf 963869282075574300) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 103916332548268) (lf 9372081028500401651824) (lf 103916332548268) (lf 103916332548268)) (node (lf 6376054863) (lf 999902481704796186) (lf 6376054863) (lf 6376054863)) (lf 3244303)) (node (node (lf 1384489) (lf 9150503889449974857772) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 846764700271378444) (lf 7047159881) (lf 7047159881)) (node (lf 16175145129) (lf 108863462883376) (lf 16175145129) (lf 16175145129)) (lf 3260753))))))
set_option maxRecDepth 524288 in
private def p31794 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x261a3f6c22f1e1a1fb2796c2bf0d111fb63f689869bbf053c07a81030ab21554266855b152a14dc27948df9dfa21d246dc6b70e791fb632d82bf0f420e540dc8ea68f6f1c8c17583748f431c6439e87430dbe0e4c7998aa48ebb1b842be873c8eb7211c3f647579e26110a117c75b154a3ccc7968a8d0eb62a9432d87190e4607dc0f182bd072608bc35686d70dc22a541f282eb0bb6178479d89f504720db41bd8aad0c6e1ca4344828f90c62194420422f87260af4796865b0e32078c46f88db0e7e21bc43b87630eba1f6441f87b70d020a2c1478613045e1a2434683fd0196377c10681d10f421d5c3b3805d03760eda796ca8d07121d6c552865b0e3207dc0f18f2d0dae1b8454a83e5073e176c51885e1057a3cec4fa8f1708422a1454e86390af61a243a18f3d9cea20fa79dc63b0d021a243d98871107d3ce632a8ee69e6b054c4c34f2d8e460e24798886f0ec620fc3ad8aa50cb61c6479a84150c4610845428a9d0c7215ec79685e10d123cdc55685690e720dec15f89f49e6f21cc3ac881710de1d8c430855d0e4e1ac42a84f3587123cc443b875d0f6e196c0fb81e31e2e27d43408f3383f628c2798c65b1e5f1c6439f4f2d8c4616ea795c2bf0d191d6e36f85af0cb61c640f183950e7e21bc43a87630eb6218441685c90bc23cac7938aac9e5718dc3968f29930e158454e4f278c9616ea78ecdb719f205cc6134f1b847e0aba78bc64f1dcd1ee6783886e8ec31d843dc4f0b8cfe2a320fbc1f7042a086c78b4efd90b220b2340c22b05720a2a0fbcefd03921a0451881f70ce63c72340cefd03921a047858aae906f20dc30e4f0b8cde19d478e4eb587c21732340ca9d0e363bf40f18f050d0215bc2bb8a8d0cee19c45528aa7057a0e4c2d786570c521cfc437887510ee1d8c3ad875d107e20b43db85cd05160a3c1ed8613015e125c250868c8d033bf47828a9d0e36072432b81e30d022a343388aa71e363ad430d83931e153c6e553827b0cae18ac30f8f1b07261cf443b875d0f6e0a2c11589f504e209dc78fc0e305b53c6e315861f056a0ae478d4f058dbe3c7a75ac657153a3ad44fa81e30e36195c7934681953a1c6c77e81c90cae078c3408aa70cda2a9436f8f0513ea3c9e1158393056e3c963a28f239e020a2a782c66d154a1b7c32b862b0c3e3c8c13882b5072602cc7824f238dbe106c75ac9870e7a21bc43987630eb2218440b8f21155a0dec54081551d693c8638d85610aa21ac4395468188c61cec13d8efd0d0607e43404f1f83f22a9278ec61f1e213c6e13889f49e2f187c2dd473d8e321cf2788c5bb1d0a170277ecefd152a1bdc78b832b0c4e3c3e26986ce9dfb3c3c77e8679154a19f455786df0e3216bc33f8a8d0cae078c1f08f109e2f3c3c77e867d155e19e455281e309a63c5a78cc5690e653c5e36f87190b5e195c39e88750eb620b42e683db0a6e149278ac55108823c4e40a88710fd53c462e6882d0eb621d439e4f0f9dfa19f4557867f1e1a2a3277ec8e103fa19dc33a8a8d155e3bf4786c57715393bf633a8aaf0e3219dc546866d154e28c432b81e301660e7477e8657057a0a3a785c74510ee1d743db82bd05153c2640a8f0790e22182782c7190e8a3c041474f03908e1eda780c7b7108e21da77fc0c1017e007c03581229dfb1edc3ae88770e853bee41e876a9df30bbc36780ff066d03e61e083e881ef03e407b86ce9def0b941b64ef58dee048a779c2e3066d3bc601b82e305de0452737c6f51cdd3bbe201847d09913bb601b814500ed3bae2eb86329dd3085c10a8270890f121c1e283e69cdb39b477483ed07d611ec1e084569dd3100420184569cdb121c7364ee78e4608e43194ee58cee3b8e21086329db308d476c4001801a00041e64ee18096086403b4edf81ea045276ec0f5028a045276dc149037d3b6633c82ac9daf013420380769dab374c3428dc69da7040c0ae4ed18e421bb43674ecf84d20292184c0f506120452766c36502b53b2e07081be814b00d40524ec9897e01da3e6c7cd10ca1e6a763c8610e5d3b1638b87cb0fa61d8c3af8861103a3b0e2a985550d6218443974ec1872e02cc0d74ebf8d7e155a75ec71f0c961cd275dc41100ed213643087630f9621341ac86190d81183630686130d820d6442788590f9d3aae38c839b1d563a4c3a2425184a2186c2214eb990e21f2a75bc75910e5094632082509d6b1c641cc866904621d0c749835c9d670b941894eb18dee1b3a757c1cf056a0932756c7190cce106c39e86b70aa13a060a98e809d571c641cd81511d5308b41ae4ea790f60edc3efc7610fbd3a96205870c9d4705641b04ea185d61b3a74fc72d0c260d6274ec1df1d370f642e04e998daa18fc3944e978e460bac1b64e958e323a52747c7191d1e1d8c4308e870f9a1d644398e958e821d0c356860b0e513a1e1ad86b31d0d3a4e4398e9190ca1f32747c7190f9621bc1ad86b90e81094604c82509d1b0b841ac4e8b85d608fc1b64e8986860ed2743c35d0c261ca2742c40d0c113a0e38c8815102e1d8c3ac886110e61c9c305873c9d0310642aa483790ca20da73fc6d10c7a1ca273ec6d306861c0273dc71b02b20d7273cc2b70cd20e4c1d9873f1cef1f6473ac87110dd39ce3af88789ce302640be4e6f8cf207ec2ef4e6d878a0fba735c6f10ea539a6035807105b9) (ReplayFast.packedGroup 6 0x18cc1ba842708520bc479f4e819d022a72785c3e10b8d3a060e58f68954b072c5568f29029e1c647cd8a9c91b73d6c46d41cb8396261a0fbc41508363c2c31941cb872a06e40e58aa703ee194c79d89f483ef1fb438c81cb154e196c7b288730eb2205c7ba8aa51ed5072e1ca8aa50e8628c411f87190fda19cc0e589f505923e4474088170eb221cc3a081f7073e0aaa740c55b0e321fb47404f918c8a3daa7bac55b1d033a0454e41cb872a072a552c37b13ea0e540dc8f3b154a2a9a79dc7190cb60afc7538f64954b0e541bd89f503972a74322871902a6072c4398759102e3cec7cd481d84460d520e5c743146219cc11f87191c0a1fb439181cb0b0a207425c8a950d4e1b8426682b50e8a185430b8559102a1d8c7ba87af150a026412741cb8e8628c439d87191c0a1fb4546858d0396199c3a286d70dbe2a94175839f1cde3b0e28c833c8e87261c54e81531d860e4c33487190fda06e47c88aad06f627d415b8ea70e853e462b08f989d872a7438c87ed0e463e447618aad1f2e1d6440b8e811f253e5e1c986690e321fb47cb4ec39f223b0c0a783930cd21fb47cc4f9b9c0a1fb42aa855308361334546858515293e6638c8f5b0e853e467c88f99155a15743268a849f33192c7c84f9790e61d0a7c8c55b0e463d0c39c8aac9d871c8c761855b1f2e2ab439c87230c4a3e427cbcf291d853e5615b83b69efb108422b4f35881a01da761ca9d072619a438c87ed0e8621cc3ac8f351d862ab279acf351ef93e4e32587389e6b1fb41c986690e321d0c4398759102e2a7479a8aad1d0315b45428e81130d3cd63f683930cd21c643a188730eb22a74761cf351d853e4617583729f1f3bec02e4f8d8e323d927c5c2210c113dbe79a85529dc714dc7b74e05953a1fb47718e05155a3d0c7314f178de21d2a3a8c72307461d42771ce05155a2a7438d87ed1e2e21843b188151e6a3b8a7c4c6470d413b1e32d8ec69f0f3c8439e4f858d8e0db27c1c65b0e793b8e2ad871b0aaa10647714e058ad238127c0c6730d4d381654e87ed0e463df41bd8e050e6520e641c861c9eff19bc3a54e0593ea261c46e86510c8a2a14553855f01320afc6188e0501c602b27bec7230e6d3dee377874a9ef31c5c370874090c71d644314f7789461a32790c5610e3621bc43987630eb2218440b8f210c221cb279bc71b083218f479b4f758e46195c3338669151a28c42108f73847e18ca7b8c3d908ad3b1e38d8f5b1d8e236a7b7c4d30a453db636684f29ed71c8c39c4f699e862ab2763c8150e7a1d8c3568ec69ecf21c440a48db8e3615542a9861511b53b0e38d881710c63b0a7b2c7ed072a1d0a7b1c7190e853d861f28e6e9ebf199c3a14f5d90c621943ed4f5b8e2e21bc43987630eb2218440b8ec29d171c8c7454f55815e06ba16cc4d509ae00aa16ac2d900da0b523f6cf550fda2abc2b78f598e460e847354f559eaa2a543f68aaf0cf62a342b88a9c9eab3d5454e4f538e463d4a7abcee915093d563f68aaf0dde15bc3918579151a19ec7a9c3a10ea53d4629b85208a4f19241c345218a4e1b142904f4f8ce218ca7a6c429084e00aa393c7190e4e3d1e3dc8f458e321b7c330873e8b9b16bc2e64f338cee0f9437985de9e47108479c4f178ab61cb431e8ee38ace2a120fbc72303ee3b8c0fd8aa49e0b0e8c3a64ee38dae1b7c5578ddf874a1d3241ac21b042a16ea40ec6411dc62a123d0c763106a18720e5ca9d03ee377c0e58f1713e9072e0e58aa70e4607dc78285770cce1e823afc75f10391e86114823f1462078c3d08393056e3c8a782cf33155a19143194ddf953a15dc33386231bbe3c1439e886f10e61d8c3ac8861102e3d145568f430e323c343954f3b8e463cea6efcddf150a3d1c2af89869e8f1c642bb841b1e8e3d2e79a85549e9318f42ae8f409e8f15dc3338f489bbf18c42bb866711c223742128ddf13ea3ccc5568f471e93205c3ac88730f413d1e3118f458e46261c79d857708361c640a985549e77156c3994f338c7e3d126efc2f30aee106c33387190e463cec3d0876310e621843ac88171e66377c1b94f459e823d0e2b089869e8315dc38c8f0d0e4e21843b1881510de3ab2786c5770836199c38c86ad0d621cf475b8550845f219440b41cb8e3207dc46e865b0396072410a81e11e2e08bc5568637130e3d045428421151a2a7478685611e763c1c3964f41930e08bc55686370cb61c642b1872d10c21d8c43787a10fdb15ec54e422f8396072446e821503c207dc78b823911c20dec1178f410fda2a32212c425084600aa7a0c7230852109c01582f3073e0db23f6c8dd11c2072c0e4821503c208e40fb8f1706f608bc32787230e72118c17587ec9d6f3adc40b47ed84721c8c1b68373052e024413a844b08560f26013815c845f1c8c0fe86f505d60dcc36780910792040c01541cb83c608bc0e58239047e27d4518865b0e323c341c987431e021a020e5c22f0cb61c643f689f503962a142518639082e2a742bb8f3b0ec620fc430868d056a3d045568f370aba1cf435687269e830dec32982709e7721bc3d04ee98ac6261a0e5ca9d045e106c78687ed13ea195432d86830e4607dc47088dd0c66109421187a110de21cc3b1875910c2205c799827104ee3ba40718f3b03963cfe179802a9e771c8c1b6829705b53cce1bd8aad1e42)) (q (ReplayFast.packedGroup 6 0xd621b0c71d06c10d6e38e835a86bf1c741af472f8e2e1cba396c7170e5939fe38b8e7e8e8b1c643a245558e3615522acc71b0ab1154638d85508aa71c6c2a945578e36155a80bc047202d3fbe3248fee9fd31c847f44fb78e423eda3a1c0470e853ffe25a8ffe9fe3191c7f84fdf8c8e3f7a1c0c71f07013ca611a8f289eff1c847bf47518cfa1d427bdc7211ef53bd60248ef481f3013407c475d8cce1d7277bc7231ded121e02684869dbb00dc76e4edf806e3b7a0fec04b03f90fae02683ea87df01341f743e9809a0fa21f3c04d07cd0fb602683ec8e9f1c843a7474d8e421d323a5c7210e951d4e39087529cd71c8473543758e460dd239bc71f0e6d02ae01a80aa814f00d40534115806e045205ec0470179030602380c08247012409140bf808e02fa05cc047017102ee02380ba815300d405440ad806a02b20f0c03903c10db6391836c86df1c8c1b743718e460dc21b9c72306e53a6638b8e988e731c7c39c47358e3e1cd2399c71f0e6540660239018a01f1c5c8074fa98c863ea27e3c6491f8d1d560ac8ec51cf500463aa8010a04f0fcc79f50258172022c811c08d0c6527be81182bd057e27ba811ca75056e288a810c3eb078e1b3a80fc4d909b600aa80ecdaf1c1e0ebc6fa501b804e007c2154e738cc217223fbc7190cce11c43a28e730fed406606f8479202f023405d5015847e0e7c157501383f63f5a808c5fb0e19403e38d871916dd401e803900d809a1482805c0771dae011c24e4fef85a23fba804ce1d075e37425a6c6df0dc22d326f5cca7050a37aa7fdc3531ff53a9675285b8893f1ba429d87108853008c214849ea00f1ba42908523078e0fa27ccc4d309e933de2a585ac984b309467b81731b65152e2a58f9897ef059c0b98bf6a00b050409f8710a00719c424e500189c61b3a7ffc6710842126a7fec84f004a03ec0fe833c9ff70d4403b4ff99ff205d40bb8be29ff333fc0b98c309fef300466d81791b65347e62d8bcb02da30f263acc751a3e065c6b14ff59ad2348c0cb8c789fe7006c00e815c9fe319c425a86a69fdf19c425e86a69fdb156c7f0486f8e2e21ba7f0c03700763f82394c7170e513fae11c82729fd31b947db4fe79f7e23927f2c6e50fd91ec642387b09fc7377467a82f71c1d3f862a284f89fbf00d401d84c108c13f766ae8cd702da2ff27edc6710972127273bce7707691cae38b872a9d1b08c47464fd999c205b46034fd78bea1b9c7da425584aa18ca7eac1e3056a0a2a7e9c1b919c2301c0b68d6c9fa319c425c86a69e0f13342b9855290df1ca4783886e8feb211c3fa4f47872a3d1a7e7c5730e793f367e68bff02da357a7e6c16702e62fca7e5c86d0fbe0eca7a3c7171e8e1ca27e4c2e105f53f1e01a8039059208d41394fc580763ea27e1c62b0d4d3f0678187d09f7f00dc01c8fbd85c63ef23d9c8710f653ef61a783109f7719cc11f839f05653ee6031806705a53ede337874c9f6b19b42ee4fb39d721f627d8c67109721a827d7c6e90a7e1c327d6c5450e1920b62a286eb0e191fce41688590fe53eae17583349f5317ec2dc4fa78a76147a7d2c54509e93e8e390872305360e9a7d0c6610b8d1da6428876900b93cfe2578f3f00b93e7e09f80769f3b3e147ba87109f37202c3c6c85d0f193e662a680769eeb05247ba4f9788ce2e327c9c80d0f07217c3c1449f87d6127a427c04900960cf2360c859109e1b027c8c4c700ed1efe43287be901f2144407477b90ba1dea7c6c7fb0ee3217c3b84f8582963dd607380769edf03a403b438187022eea7b5c5450e211f0e41787c29ed31b242794efb80ba3bec4084f3f9e7e1da27b2c80f1e7f21443fe476b80ba1dac41e88110a690e0631387230bf63cfc35185bb04be0e027abce7707653d2e0a6807682c314ec291415f82c2007c0af4f4384c60e1279fc6c30bf61c3c18285ba9e7716141f285410a4204f42d54f2985923c6633982ae8fab0d743ea85589e2f0cf419a80fb027e048a782c3c7078213c2702c63f0e59205617982f108491fb6390867d1e091f563ea87e1103d1f2e39086ed0cea1d323b1c71f1e31072e3e58a81153a072c3b18aac83972a747a18a9d0e361f2c54081cb155e38143f686350e5a218443888151e2e106c546858b152a13347b74f17953a1c6c3e58a810fda3d2a78acf850e99201642c88049dd3209c3fb47cb8f96192c5564ebf829a088c075807693eb1f843ea47cb8f96193c4fa48e18c42187c78b482f908e20ba3e5c7cb10e22184470864d1ead1f2e54e87cb045a188430f8e7b1d7e0e2455786f10e993afe1cd8e7a90df21bc3e5873f8e321cfc35c83589d6b3ae44304e958d120ad41554e8190c22a9e43887cb102a2a9638e838d02b21fbc1ad861b1d7d238638e86350e591fbe1c68e7a8ec7072c5578e050b0e2a542668589151a106c38d87ed0c6a19443228653150a2a9c4fa84a3130e157c04c8f148eb321c43f741f78b5e3ad20e5c1f7102e1d6443988150ec621840e58aad0fda0e5474a41f783962ab438c87ed03ee2a144708f8d0c2a3ba454e85510d6e0e543a048e183ee2a140e58aad0fda3cdc54e48dd8dbe198439e41f78c9a07da3a1c0dd017507de38c8aa51d022a743f687230e8628c411f81f70aa21adc35881cb155a238446e872b10c21d8c4378ead1f1a1d0454686570712) (ReplayFast.packedGroup 6 0x1acc869c15921a5442e1ca9122a1f7442c3f750e1a1d2436c40f89f50f2e164c2c8858f0e42162437888570ab643840af90fb037205f46b28d671abe0fec1c1838505c6091c8958f8d086a40046b14f8d81a212c47c6809ea25701e403d80c118b543ee4cb911f12e143a689585930ab6159c874815313be43b687683951e6e3d247bc89b50b0a2702874d0fb0ebe236c87450fb90d643ec1ca8b13225b18f439650fba24643ec4ef512b8b0e0bac37883a12236215c3e5862b06ea183c427807104320cdc894c0fb0245213e42781fd00420572893c3910456435a892c34f2225448e43c886b1ec61d0430586ad0e5d44860ac838d1c09447e11887eea1a70e34869511d82be35b288dc6f107421d3288cc62b06e944361c890d0a1eb1bac88650ef8db243d21b0c81f0ebe27d443c83609cf319a473c50e996263c544ef50dd8cee1bcc1f285daa1b7156c86d858521de1334567856702b2437286dc55b0ace438486d50e7a1ce2d4c2c28b37083643a288bc39d0e810d861cd8f630e82185c35c8360a22b0e743348f62a2270b8c18748578de219f442b51118db61b02887c39704622172886c34f0e21442e309872ea21308d413a5107846a0aba882c2350c65440e3728faca20319f41d18752a1f706e487d50ff883619ac23950fd86ce1b3a87cd0f91b6d43ee6db8d6d06ca36ba87cc3651ad943de75b85548ec33d34319461d8ec2187287ac72f0f721d0284ec677213943ce372874ea1e318fc39750ef8ab643842a950e78ab6439c41d50ed8ace269a875c6d50e5d43a62aa90e782a6277286dd0db0aa9439631e9030a1c7077c2dd50e182b2054c4cb4f5b9eb61d0286fc5e10bb943762aa85530832133457f50db8836106457950d98daa1caa86bc0b30cd60a3286ac41b016619ac23850d39d8a0d6a868c41b01661554867c1af219b1e7c40f48718cfa08fc43850cb8c361562864c4d309e50f4e1e984f0a18f36b46da8d6b218b0d940af426b84d618ca861c7830ecd43060ef90bf8c9e170285ec67f0c6542ee40087cea1730b9436750b7871a421a85ac3950e8142ce3af88790e8142c636c86d1212942be43990ad90c61cba855c08b018142a611c8ef6a14f090c122c24505b1429604280a4a147052403b50a18abe155284fc43510d61e540be509d87ca125284dc5f12075426637686750e95425e31f8728a12b3a0c2a886110c2a1cbc3dc873ca12739d42a886150e7942462f083db0bb5423e29486fca11b1ee4394508b8cf2176a844c3c107cd421e3948eb506b5421633a86ed080a104c2ed508389a613c2840c1831a8d41fe6e38dc108ce31fa83ec86b0e5d41ee07b8301022941e607d8ef4a0ef08bc2a85075879a1f9c02e50738c961cca838c80917ed41be4128852a0db37246e085031a513a963008ea4a0d7192c2dc5069811202e2833c86310a9419611386089063200440c4809883613344158831045e3ba4404855908e6065c28450638ad213ca830c1450229417e11f836ca0bb40c42aa505b8112030282cc0f70229415e2b385aca0ab0f642785053823a1e343b250518ace0f64269853709e1413e25984210c9a159c7b8504d8c9a3dc2328c6510e65412e0448742a093022405d50478cfa4116372874aa087151438a50418cfa3dea81fc67d1cd540f631e872ea07719341ec85b8a0733c2439550378c961d8a81ac6d1206718f42ae8ffd20633c24397502f9d6a0d72816c0df017d409e3fa881aa04b19ec7bd456d8ca215b43994ffd899a15747d0c4190aa13dd633d85890e953c9663f818d18b13c5e20d85509e2b054c20c85549e1708c41b04f07844a182277fc6e51d5b19ec3a54ea981ba02fa24bc629092d3a8e1e083ea9d3f20dc4154e8d8232046c00887649d0f011481347d58e3a1f5273cc7191e4939ce38b8e9e8eab08b43aa4e6d808e4092214c01b0851213e1778ffc8c1f213c78b460d8c1e1832702c7171d0d377e38c8e7897ef1b8c78548718e423c52432c04d1cd9217e2bb8eac90bb1c7475148598b5e39ca42bc7211bbd21460ba8bf6908f1c7474648458b5e3e8241ec2231ee920ee38c8f0690731c7475448338e2e3812340c65f0d0120a60248efe86130514184482781063b4a2e5c5af0b950d7638e835c821300bc08445c78b5e171a0e9c03103a5074601881d0879b00cc1e643cf80660f3a04fc02d013d026e016809a813b00b404e411d80820472086c02f021902d601f80b483d7010c0f541ef808607ba087c02f021d0f4601983d083ab00c40ea41ed808607b2085c02f02150f8e02283e28e831c643a045c98b5e17223c9c8650f25209643888288f3321c43cc47a3907a1e8a3bac83d0ee91ffe41e88328fd320f43ff47e5907a1fa23f0c8510fc91ea642887a88f0b21443c247c58fc21f123cfc7e10f3d1e5e3f087969013209c404479d904e1e723cac8270f29208e42388389027211c422480190b2215a3e0c8590f811f5e3eb88228fcf1f5c3f347e38fae204a3dec7d710011eb641287bc8f5720943d547a5904a1e923d3c85f0fc508ce42e823280232174008476f90ba1e9a30ec83b0c3908ce3d6823280bb1dbc02e476d8eda01723b3c76700b91d963b2805ca05721ec3a250298af60e6c0ac835b0d7e1c641ae861b0d72185c3a2881790e6219440b85589ebf1c647af43598e3a))) (q (q (ReplayFast.packedGroup 6 0x1b148da8f5312ed3b768da89771dba25bc901c675223547d681b89750c6e472c39451ed8dda47b2838d097051e3cb276ed03712ea3b744b9920912d61b744b691b512ee19642f19071242a480c2f186590b5e47d45fb5215a36a1bc44bb50718b5e15bc2c4896907c241c2909c72f2423419c37e520f92d2483633d85891ea53bfe1d083749dbb48244b5896d1dfe40dc4ba863723961ca48da89770dca133439190b90dca48342ad85450e2213cc76e9118a41b21847b38553029e4462905c6f11d4148268da89770b0e482283ec75f0c6e41f2904d1b512ee1bbc1d0874ea40f2094430520590d2204c343520392d219ec7a951b592da40dc4ba863723961ca44308e752406196c81b897510c239d47e7896b240a1b14441888109b646d44348585102618dc1f290dd0bc21a1c250909d22863d32902d1b50cb6218473a8fcf12d6161429b9201240747fc4b7520187ca1bcc28f51ff8af623727e7c6e11f9d46d681b89750c6e472c4b491b509a625ac846875ca3fb1d74758896aa3f71bac75051b5a06e25d431b896923ee196c8e5872323f625bc36f88dd10ee21d443987f510262004431872f0ab647fc27984f1236a47f42f085e312e61c4c36780f705ca41828ffd1cb0a5215144b985e30df947f68da85e312e61ba41ec896b12ce0f84251841708d946d68da8686a3f71bd475051b5894646d28fcc4a10bc21a1a8fbc57712d947d631b91cb23e220aa8f9d08d0e7947c64318728a3df020c1b851ed87421f9a8f5c4d31d6147a60ac8d989d431c8c75051e790ea200437e51e58cde446a8f1c21d05a51eee84b894a85870b0c3b887baa3c30afc1264fc986863f22796c63b1e59477e3228762a3bb17bc33686a0a3b71bc47bf51d98cde3dea8ebc7a10f5d47568a98f2e9dff15bc2b9857112ee3bfc4b451d389e213e436284d720c21c428e5d1cb23a340dc4ba51cf8be21c4a8e6c3e10eba15f443b87f508d9472e36889730a8a1b5487a8962a3931d7c435872ca38f3ecc1d951c58e421bc40e851c38bc20ad434451c187b23ea28dfc5e1207546f615f8df8848b1b348cf824506e53df62598f7c9d3b195474e51bb861613e2461c1b9072a3a9c79746018c6e46e42ad85610ac61ca436886d5145e29241ec864d0b8200e40ed88c314ce151427884f909ae044c2128600a37318dc39651b783be193c13851b587b2259a300c64d08ae117c2dc80e50c06180403b51b38dd60d3c77951b19e7a1cf28d7c3d909ed438e32790e28e131c2c38483210bb946b607f80fd0d9d46ae04080d9014a029c8b780b92353108433f9104a34f04ec77a8ef10d9d469633c82aaa347036c0df51a181de0432230c61f0c52116a22cc4610c461162225c455089618ca8cfc2f104860dca8cec3f1077e042c8c483cca337193c2dd5199800602728cbc02d01a21d9234cc6250c621172349c14901b63cd224ec6990d2618ca24bc4970939352e02280411a951f9e33a87528f5b1db43d682c28ef30f343f38778a25f01c4897519585b6088c1128714a3271bc43a75191880e0fb28c7c6c509e5463630f862908b9462e3788eaca20b195488251898fce1e2a733c6851ccd1dbe3b781eaa30f1c2c30451858c6e460e36a8728a3031bd433c81fb0bb91f7640987dc8f4b194c39c4451888e1144319433b841600c4020812b1f1d0cce19d86c706651e2626f86ce82030404367477781de042a0e8c2e30d9d016602c805700b607443d287890eee45fe084800901350c9619283190d9d45f619586cea2f744cc085517981e205b4085517788f614641f351758106029a8b9c08f02b91df63b8877ca2e30bbc01540b580f602d28b7c08101b202ea39fce751d721cfa35ac71d0d6a208c3e888770e7d1ad635a86bd22db3cbc8b5ce9306b145a607280a6a2833d348a04f3580763cd28b3c3fb01aa3cfa8b2c0810149458e2b990b0a2c30b6427a515f8c163cba256c6b906b10c1e0a2830706a912a625480570959457637a85dea2b7037414d8fa31cd9407e80f8522a2b31b7c7a288df1089455e3668522a2ab08c41464ea388023a8a8a9c80110e945462c28864a29f0a6c06e82d28f9b0e5c1188ec10f9a0d728a6c3db0a113ac639182eb1d61452e3dc872ca2570bac89551498f721caa8a3c0e10159451606d80bea28719dc0fc85dea28319dc319513f81060572868c56921a144f6044815ca273036405650d1a1a22d9c4e5913916d20e540dc913d10c239d47bc8f5f16861614593513d96ce156c86c88330b262a6c50b83771b5d44ee0cb8c72a27343444e581b90b2616241d08b272232215c82d8a65072202cc6395137874608fc3f686c706e944d6368872aa2330bac1d09119223544ce3ba8786a26310d46b1512f80d60b6a868c56921a144ae1cf823f06e93e6e20c84428a6714cc0778f9b023943a67b38790a1cf1b643a050e1829e0dca438c3a310e1436e329837b0e69434687090d121b62b9c40f815913ea439c1b08b7ea1cf215c88f8a74a1a343842ad90e916fe439c87090e90ab627743af8879103e1e7c5bf839502a606e40d6811721a216145a9910d8dc21d02868c2eb16fe163459b86f70cce43443a28a750dbe0e7c5b990fb83f60cf2874d0e10ab6162459b885713ba29d40a981b9221943862ad90e921b6207c3af89f510d643848858ae921f6) (ReplayFast.packedGroup 6 0x3dbe09e8f6ea1731c8c85c52b98c8e10847ff92b7852a47fa95ac41708794ace15f909725630a3c34652af857a1a22956c6c50e210ac61588b250af22d22158c57f0aea2cb2154c2b10c560aa2955c5af0cb21e82954c5f12301322e0598c8aa54b4a940d752a781b64122952c79d10f14a8e07092a18106029294fc6d123e51dde0938776a53b1464091529b8c8616ea080c10302014a6621b817900f64a6274dc64d1d354a66062809c8387070c0f55297880a01da94ac46309f60f9a949c6fb0a694a46201847f07cd4a3e247916ea51b113405351fd81ca47f2945c48301be02ea3bcc4350ef249ea944c47f017509e6209928684df09bc3128278a2c3007c00e8015004a4582943c14b249517462e881fd0ce61822942c14d24c14a0e0b69278a503101c1f5527f81c2029a93ec0e1014949ee0688435013949e603e809c8b171bbc2c58752a4ef089c03b52758bf6190c3515273a35a048a938c329065e1b3a937c40507cd49b604080d9014d49ae0798122a4d30c7c18b86cea4cf03d489f525f84423b5a3d3c7710f4e497a932c4e10649498e33d8e6aa4c3089c1aa525f887205dc1e6800d0139497600a801d00ed003e009801b00ed0026007800908721de404e525b8872027292cc045077e41d292bc085010e18ca92ac511249d400e10a9002a45300bc9145253805e04cc1fd9228a4a3099416a48838c92220a927c1412251493606c80a4a49700d4070807688f311e424286328ea719ec3a95225892e108424a918d0cfe4892924c38b108d491e3688728a48b0e3c116873ea04b162c81252438c863ec214ec489092218ca14ac295053a18ca920c0f105ee0422129c07100e61754304424b8496184c129523f828214440914f938266042c7c9852ea47b145407f8122a477122c80b5239891e0f9a91bc1fd004202e20e9c2010386074a91ac227043e16ea919c48f209148c6269853b09e948be0458295017948b6200848f21113aee0758ebaa45700cc1fc8f8e84e309c413b80e3014d48a67c787870215489e06c9225810202e2910c039006a09da907c07d013547f622780a6a2ff1da43b387730f0645fa8fbc0dd05360b6a8bec08101794386036806b06a94156039807506a93ece09e81be9df7050c0df4055827601525c6c6530ec5251e241916e91070b4435348819102220c03b48cb82a22b623f2c8731d220d6a3e4c2c90d451c267d983b68baf196c36c8f2e80a301040288c588a633bec29745178c3e1894157432b8fca2042028c045008632bc64385170baa175c2ec80510e1a1c243874051971a010c6438045195e145c2ec85d500a21f24659832b03e61e2429847c98086321c1908c970a2e0cb465387cb128d145e0288043190e01146578049171a0cc41958517008a32bc7518043190e2e348108075080e14c62df90030603193c2dc405581e60452028c043190e01146578b8d21c2010c6438045195e2e340288055027e050482a8c971966175437d8cbc80ab010c6438b8d065a0cc41908ef90245014602887c90086321c0228caf00922e3419683310656329c81081fb0f96232a028c7c905ea010c6438045195e00140288b8d0df20c04622810d0f161f8c8fb8045195e014402a84fb0a2614c46594301a3ee145c180849e8f93010c643917d008a32bc2038cbd080a32cc17a805100aa014c37d83490f921f8c29a51f780920cc419583210e1e1754810517d8642325a4a3c043190e011465785d503f632f437d88cb928e0e4c46545178a2e147628e86cea1c3145c28e917ca0ab01cc1f583c7066245f2805cef522f9400e0e481e09ee3038c0524edd85d61bd419b48158b8208842dc46ab828e3b7a34ec0db20d11a5e34e86970c6517de8e8920f12ee0e542fb896b0dc216043a0887310c63b744b891cb212e252c4b684cd2066425440a89670ab613043554815a39617dc4b5920f12ee160476e89712066259c26084cd0dc242542ad83950e8221cc43190971296192411c822f1102220c3948f710c22205487085589ea7053c79dc4cd0ab125a61ca87268bef3b744b891f712d212e4338903712ea415444087232442259c8fe863d1ea625bc79d90dd07ca17dc2fc900301b6402a910c6710c8e3ffc7f891ff81ba39b27a9cf5312ee25b481b89752396259c2ae872f10c239d48ff51fd8a6e16aa8fbcf5312ee40dc4ba90551dba25c426992210ab647dc29b91fd0b4613044b38f3712d948867a98977206e25d482a896d1e9215dc4b385671cc53d4e82a8edd12e219bc3778f52a42b1c8c7875055a42a25ac76e897120aa25cc37490110a163ac282ad21512d615bc81b89752442134c4b68f3712ce159c29b9054a44348844bb856f24470e548735221a42a161c4b5521f8dd60cda90ec6450e69486e2ac875f10f21d7290cc55d21c91aae76e89710c8e0f6474d826908b11aa6355861f0d51485681b897509f615bc76e8971239625b4266903312ce191c90789770b1a1b8484a855b07b23df2907cedd23ca25c28fac6471f6146d632384c10d412fde2d78bf69dbb3b744b64eff827a048a76ed1f51dfe3b748da89770cf625a42b89214a4133c242ab51f59dfe15bc9044eff9dba1b148da8977241e47d44308f671dba1b3426591b512ee2204441841b0ab2053c8538efea42f1cbc7848f16a42b134c4b552099dba)) (q (ReplayFast.packedGroup 6 0x5641c685790fa94f161bd92f6a0bf0e8c82f45db8cea176a745c2bd1d154f0e1c58841107e212c74887b30fbe45529e0c2bd27814bae1a192eaa783197c34653bf807600e42e053bd8dde147a127c63f212e0adc115824f10d14eee2d786630836208a9dcc12109b60412888c5af22213abe32186a51d5e16ea3e2c7c510d94ede9178498a76b1e143fe535584560adc9aa53b382a206e40be53b19d721af29d7c239070d4eb653581fb16c54eae33b85da8d7b186435e8358a75305640a889d0a74f1bac1a7871286e30dd41b882e5070d4e9637385daa74739ac53253a1882e208a9cfc19719694e763358822a737012c02685dea2ab0af432f937522aa06141db5399868e1dbe0e3876f25b14cf632c933c80eb01d40fe5397942e0adc5324441883211029cac14f22554e4e1c890d6a72306e40a9817aa71f39ac4b9538d839207f29c5c6590bc61b6c2e45389857a4d5a9c3c3a121514e1632785bca70703c408453818bc61b6c37f537f946e28e486e8a3ca6fb053c99c537b87223f2a99cc2eb26714de62f192aea6ef128c95a5375871608c41ae53738dea075a9b8c82f17ed4dbe36d85c6a6db16bc3318822a6bf08c41c5935e87ab00a41ea930ea6d7155c9b4c61b06b9437e32e90de82c7020c0b152fd8dea07ec19c424f8f62093a86fc4a30d0d0b9e781881305161a240f190de846f0b9c11b480987c220245fb4dcf8dda349e2c4875298fb373c63e81a51a4d08de11b92fc84ef188c3188276a677108499d536782b2106c3ea5365807200d41374e6b8cfa0e94735535f82a24d7c9ab536382a205644e75361885e1a329afc7db1d220d729aec42108b94d6e1bb87bc8f271e4c0be5359a1c23b6a9abc39103720eda9aac0990c82093a9a9c07100d60b4a9a8c1b9016615e40d7534f99e230740b98daaa69b36846ae819b1a314d2e3208822885705e46d543c3878610aa9a4cc791a4606946e54c99993234fc0c98c4c9933063c0c58c98a68f330466f81a518794d166028bcb034a2f9a9a1c23905ca0ddc1b950a986ee42a29a0c41b0ab13dde32e8f76a67f064c625533d8bc61a2299dc4b309354ce61d083750c563d62229c44908a618ca99bd12f264d4cd620c85568efb1df405a5333a4ae029a138c271010609da998c0e301593fde30f862908ad3a2e32f86888f7b0e7c74543c980460f2202ec05d0f7a12aa612c06f00e606fa53bcc251fee05d40bb8bdc93e329dc4f88a24a65f08640fe532d81ca4a82412c825107d4cae0a08122a65339a4993c0e7037d46960fd91a494ef0afc15b8a76a1f71bd487d532581d60b724f8c2bd13e14c8e59c8b690ae22d523a1c2ab0e860aca990c02301754c7e17891ef06e94c7630485baa63707d41545319902a18242dc5317a61e01d420681e10b754c5631d824ea627198c1f088090b993c4641a8f109e0f193c12f85bb0b821034783531181ba0b72987c5c1102a07827bcc3950b023de2986c3950af61d02985c4210c8e3ffc917845ca6130e542bd8f62a0ef3f3c266857320ee21ca983c08301553f5632486a683af19b43528fd51f69073617181d703994c1609f8122a60707ec37a9181066a4c062f0833f0dfd4bfe2f086888c3b19ac15b822b0c3941062c39040839b08f40fa81cca2bf1b6436887db0fb2218c73a915f0e514abe32f92aea5fb075c0e64ec989863b227adc57b02b215747ad48db8af615840a988da8c3b106c30e90d6a5f747bc8cf52f98dca1d3274ac679230207ec2f08e94a5cb218430b92e4a5ef08e474b52f5846a192431952f38af605647b187410c2e185435b87d4a5e339bc8c092ef880e0f9a952c6690b0602cc9528744a3df0084012815ca0bb10642ae905c810b02ac04291eea5db1c542d086a8a11b42347974f91898a3e42968d1831d6a211a746c0411d1949661f89258a2cf04dc8b348098af22022810c04d20414ace31b92b2a55f18dc957529f8db24a7a3d3c0cd0f4d469e07991a6a39b199c8e643cd87fe0f327b7c0491edd490609892408ba3086c2e84693844e1a4a8c3c227230d43462b790d0a4d7120c816447d880e11f28b0c11122c104ee09d926a97ef198c5fb51dd8c8647728bbc40322ed450e37a9142816b031405a48598dbe2162422c6df10890c2601b830892cb17dc4b2524d81b24b42917c081249945f606e922e80a300fc028508981b245f23f3c6ed0fcd18862009088870318841c040f9880203e2975c2bd238d3f2e15e8fcb23093f263698fc8a38f0e2c8e39248a1ab15e486a52e993ea21b439552e78dca3dfa972ceb906b14b8e0dc83b486fb0df439a4fe987423fa2970c5770aa94b7e378874ca5bb3adc3a252db8c16184c8b64ec39cde07ec7614f4b84463d2a96cc3fb01ae1d9296bc0e501594b56201847b07d94b4e27386cea5a302048b7867f01710f8e824867f20d10cae27f83e3065614ba1f1c4ff08ca0f8a967c07500de0b6a966c67105b5408e06e80bd245e408a120c241054a408a965c0df09064122964c62309354b1e29f8520a58b03c4099816f02154a4e32486a4879b04e4949400780661f843b4800707994b0e07192a0a5830374834444f81ca113c8ba52bf8f0e043275dc2251d75023e048808f0c65173e048842a88fb173c23e83e8a51b039494652bd8ce210843238632a57718f420c855d0879) (q (ReplayFast.packedGroup 6 0x21849d894a2888b05647628aa4887f1114308843ea2d70e3c437c86f297e1acc8b554bf9e5e1ab443754bd8f9607f2a5dc6370e5112b63af8879103e27d41c784ac878b177c2ee83c525dd1f3e17088470daa1f3a738c4191ce143a66a0818b193539c62af855521d239c20fbc66303ed4b8620d92e0a7a70af49e9886ca973158c31e90eaa36f204c8db50b3a1661552a11c39b0b061d12972c6bf0d6e1ac496dc38f25b6508c9728728a96f00e401b8310a96b1f741db54b38f963edc5b94ec18e3a3b0230ec3910c393e263378f88a21f13340ac85589d8315e40ac841b29461f4440d8ec1221d3c2e2c48e6a9d831afc2ac479b82b2106c760879b045e3a442ac86bf1e153d7684b8f5d1f29505e38e9416a96346044ca508d871e4232a57c65b0db221a443388611026200473a86890dfe0ea42eb50939ece424aa56c39f14d152ae0f1860ea9531b844e154a78f723d8aa52c39b06b912b67b187410c2e12b2a51c231273939e63708e78a94315dc7af508782a2423435c9086a93f054c4ed549d8cb63d8aa4dc4cd242d20263718808a8ef51dc81e5499a59e525e07584c8a92b15d47fe5371a6e2206a9bac1f716a13ad69ba8eb5248d1a6e34d8632a927011402193fea923191c7b9548f9eba4b8a909c6db0c6e178c909548d8c6e4e2c903872ea917036c05c54898cce15dc39e52dd8ae64b7441d5471883651c29a8c39126a1521e4348813255d52162fd86a89d4b19bc3728ea4a907064465b54818cf61252a3fc65b261108f620283ea83eb07d411e82aaa8fb0af47bb514ba2963de293ac6e90e253afe1a1947a9d4b190c2fd927520223a943508ebf0e1d51ee1ca8e7721cd51e607382dca26744cc3bb5477851e4f02a10c0fb01120592571c65b057e230a570c3950b063d7a56ac1b902a635aa4cac99515a928f631e85630e59265651e942115c22ae44ca4adf87b2116440a8ec8959b140c6c74ac58982116255cc1530ac2057c6cc4a3d947a15bca108ae10ab6159c56a89951572054c31e84192392155251ed47715c62b3437888571efe3ab451e8adf158a02cc15e8cbb1d52382293bc41124ed2b365668ac50af22b52566d025159a15d456a547795aa26540af857b02a6366aa3accbb03163562a10c56d0ad22ae44ca8ad502be157ca10547386861b4c37f54718cce41daa37c6e11f0551b63758712a8d71584a2b54698ae640caa33c6d90e79519615e83b6a8c7218c396416189a605820adc02102b5518624d84272501454e8a98fcea59b0e544ce51ff81ba47fc96680be8f4b0dec3d24edf82863b7aa2fc3ad1c25043609980f102191a9632384c10d49517621084b508ad516e00f806b02290cae1fa832aa8b315d481950bd847e42f2a2bc4cd0ae23c5a7cdc55f1f3546ee74d83d9237551562b890328d83191c36048238832208aa29c75b25754c7e3098728a5e70e6c9794f738e463dca215c17308550f5632683d48487090c98f54518b0a50c29ffc6df27fd4f2e32393ca8d27011c34951878826461aa27c5ef20753fe6097922899bf3fe46e58cdf02f230127bdc5871ef5176e37685daa89747745b146c189821a9a30cc819103e1b044fa861906bd4f5e039944a852f0a5c9eb544d8c964efa2dec5ef0b79512e03584c8a0d70f2c2f0906aa3b3161c8ec544984620d627bbc6391eed511e16492928f93192433987c8a88b19c424c544389424132a20c65b0d0d470e81d83d90bc2423c27847618ce21d828dbd0e3238646da9d0c63d2741507e314845e8f9f507c3e7543f845e1552a1ec5370b0a168a1bec65306f950ee33f9106a5e740a474992f2a87316045a3543793ea21ec3e9875f099a15cc3a286150ab150d629186f301f1430e07c84f4821b430c08654338bc62fdaa18c4d3285f14dc900542d82aa4cd62af9334a857199c2bb8744a84f19a4a135429846a0ab2a13c66714a9509605990fea8474b6c846542182a6366295cc6712571507e3e082faa83b18dc397541b84463bb2a0cc03b006a117a0adc02502b5424620b8687212211b2a0bc2310f414d2e20b934aa82b178c2e354138db23e0aa08c83b281f3adc7e7540d8cb63f3a9d5c6f5275549fe041927ea2db0e64334823122d91f960a8839b0fca3cbaa05c0af05651e8633584170f414e7620d939ca8131bc47db54078c8616e2a02c64904e5500e33385830e7950063248274a7ff19842e6531d832a2372817d02f0e554c5e0f09317263945c606d80ba85db0bb48b853fd871e3a3a9fdc15126e91bee7188e370df6383a9fcd2d726621a9a9fbc6ef0d9d1ebe92287ae8c8b191439953f586861b646ef53f38d7a20da9f8c6d927d94fbe01c803706254fb61c993e4a24f0adc89353eb8bde43729f4c63b1e554f9e2b990b310754f963348f2e9f6b1bd47da53b7896a4edc9ae53e38686457c9714d519b9235440c18d94a7c3196c31b908ca7bf06e40a88d60a5d34ba442351498db219a41c991491e5d3dce3398f72a7bb01ec062809ea5eb19cc97a53db880e14829ecc5230a4213641f453d7842e0b4a95cd2b91fe14f56390867d1ee54f4e3ef9356a7a33734680817318653f2e1a18fca8f9b05443e653cf9c6a326c0d28d40a75f4ebc1ba530b896a4c2a9e6c38d06b94d7632384b526b936ce6518d43031636ca9e5c4b52793108422d53c78836) (ReplayFast.packedGroup 6 0x3f842ad85670ad224c448489490c7a52543af886b21d63f9a474c5e10b7d235631a93be9163056436888ab8c7a4172453c19f032e3492450cc7b03363122449c58f0e9521fe36684f690fb1b1427b47039ac244ec68e449197b633640b48ccc85870e1404f429f85c652da054c8f50ae623e203ad0670e05013e84784f4801f013c03b8037007615bc735800f24ba01d40548165048314dc7cc41f1806e00ec29b84f882cb15ec2ba891e815315bc735893101520d5c1cd8165111a06fc9ef40a991d205748954075809e01dc01d856f1cd60e2403a89310b02160c489890b1ec2248c36f8661015224ac797887310c607c44938fbf1f5223548c2892483e31b4473f872b297623e42ad8fdf124902a601b9062813f0b8c9f7407580ea013c03b857b006e00ec2b78e6b0aea247c29b84f480eb013c03b856f1cd601d42bd858109a6244a03ac9310aea134c48f404f8ade39ac024804d009e24d42ba8f511241013e02680490ade3d442c0857b122900f603a864d00ea190c01f8c551a9600f46a680df2a3900f601e8d57053e02a201ec09f009e2fb401e8075007e31540218d2f043616c42d98d491a5610d445082491a62037416b40a9813e013c5f688ab11fe0264449409f8c9e01d2027c0750c9e00fc9178c54807b00fc62a803d17da0364027403d807a091c69f803f18aa010c69782a31a8a0a6469882491a56400c18283a91a69013e01e8247007e459462a403d9a7e01d401f8c55007a2fb406c808104da0904054403d808634bc0f881fb1cd600fc62a82a31a8a0a64698827b1a96000c0278053007a0eb41d48d251a6a036c0a4887d00ee3b5c20184911aae353404f829f058521f6021804510fe4ffc43e4491880610046a684351a9109060218d2f03f639ac03a80450caa22c49ff88a680eb00fc62a807501b6349406e8d31008634bc120831b075e34d2120c03f18aa01d406d8d2501ba34c41d68d4480eb00fc62a80431a5e352c5cb824100ea1244736429faa3e1a146984075817a008c010808b011a3bac03a83e8848300fc62a80431a5e352c5cb829f04820a7405d551f8d06010c697803f18aa3b1614c82171d895476201847f0991546e1ca838d1489392638f87230705391e27086ce9c8b095c852446b88d639242338e4688d711ac2348e44aa030a6c05c527981ba54023b3c7670ee205a493c4f35844e3cd27b2c3fb09563d942975519871e2652a8bc775013554560a1951381d206faa88cb8d1371543e2ae89b0aa1b04b42818530aa1719848f95509aa122bdc2b08af0aa13157c2b18b2aaa0f052c7655505827a44a2a73c14329cd540e1398386aa030a6c83454ff81c23b6aa7ec0db1db553ee7538f44a9f31a24147c28f297553de03881bea9eb036c77d54f384464c92a78c343238d53be0a49326a9db086c0fe50f19e1243c2a75c13d264d53a615683a6a9cf01bc0df50d78836435a2e4c6e30b9153960708efaa9c71bdc1d094e0a0c7134c29b90628d47189431586a2a9c3161c3a754df93b2278c2f189dea9bb18248c384110b55536e3399014a9b353646b68171180d53660b5817717f5535ea6b8ce102ee2f92a6bc17529ad5336a6688729bc7378c704824918694ffe46e88df27fd535e0bc8c06a75f18fc923436fa75e0dba964c61f2591534615b82bf118d458e2669162a99318f436885e3240a40f2303c6050c0e01daa5accb108d6394a909c6d1242552be72e8e5708ce32ea8e6c4172399527e6168d9302da33f2a33c66728cd506633a86ed27354e9631b86d1295e491a92fc2bd296a4f02611c5f52749305e01c925e9817302c611831b182d502e04c8b12a6eb0d0c9714f7d8caa3df2952c6f11ee94a5e20e85589d870e749524b7b89fe140c6ac4b71814e02b4324925696cb0eb47114b5188063bbc26484750c652cd6026929695cb18c4312941894e7078ca054a2185d607ec89590fb1d860cd44edc13f2251195e4ed865716f62d445b288db0ebe534232bcb5116ca195c9798ae48caf15a44ed949f16ca2d442bd87a514420e5432b887b2991195e3ef879f05d62d945a8857b072a06e4a6481ad035e0edc1da8877022e02bc15a82b7067e20bc53992fd073e40545b88333066e195c33f86df03c61bdc9ba8b34a9a32d945a8857b10f20e54a6450a18d6e15625bec41921412d465be94d115ca0e845a854d196fa2d941c686f116a20e945398f75166a15e4a68879aa9ab08c49e354d3845a0e64437c66910dd50de3709436a98f0adc6fc51018aba40f2747c39b02a23a3a5a8c73b0de2440440d87f5298e2d446938b3510ae1d3c3a687cb14e615bc32b8b7116ca0f84059841b08e5531e378873b0b0e531aa68c1b913b5533e20d9457204e11caa66c22f25c1306e0b98c1aa997061465254c99ec61d047a28f5f0cd21b845b88b3514e63d845a854c58c2e1d1299ac8611ece4cd2880d10115ca53140ac8b64a98f1d3c5be54c596fa53143a7510196fa349c88094c7029e53145398b35072202cc82d8ca50af22d92a63d339298a527ea4f8b64a20344049ca94c58ade161c6938b5116ca2cd49a0c4cd2681530e3568f2ea9831b842c0874483ef1b8c0fb54bf8dbe1d129d8c1f922b94da61c785730dc213340aa8559286e4da286bc5790aa93f0611890d71f8239ea762c0dd05b52a9638e872910d2))))) (q (q (q (ReplayFast.packedGroup 6 0xc6c17b8bb6918b02a448f88c491c71b7437e48c98daa507245ac0a9123e22d4462c941289a252400788cf11660af48c2886d0fbe4d5c44e48b5918a239c45a88d9001e0af446448b591661be447388c5056a247ca26800f00ca019c15e88bb06860d54466918510c221b475c87df11c622d4170800f00c6004c05c838d076a0d6c0c481850b123252471c64f11c5239e46282b51166247ca26800f127a236432b88e729a20d0c45488ed11d621bc47e8891291e39fa476c8b3123e513449e86d5001e231c01a803925a24ba431a863d0ab609cc57288fc91cf247c0078391118d23963788d26918b247ca2688c5127a003c466806300ce0b6c33d88b300ca00d4009803b01720e442c488d926760d544a18905068618e46f78ded181a322421a819324bd231646288d98dca3dd2462c8b3001e247c33d88c50cae231c1a191c711d616247ac48c591661b54007918510ce21b440087df11b223241a19381076623141c48dce91b322cc8c288611d7249249bd88b3068623b4468c6f1241922ce48f88d9001e22cc15e806300ce0b6c00980b911ca23440598c9091cb02a447285891d5a02a437888e491c700d401c8fea917f1bc41d08faa9177003ca6882bd113d2296399865306fd2216175833c8b7b00dc01a8fdc88d711ac6558cad08ca32a2218ced1064e177a14fc5af0b7a24e2054d44d01520a7c49e8885057a02a4218804f11591c660b68d76886302a414f893d110a19a438c800f00c600d401d8067048e08ac31d82d71bfa30545d985bf11fe21044828431106d16fe01c803b277e16fc31a92fe911b0b848b6429f911a221405488bb114a1b64a2688e3053e377a45dc885111a4fd4452c683015251344738942911b223444280a9114a4874456894326ca192415a9221013e08e447194f111dd229644680a9243a23ec456488d8152477c4568649111a3f144a1488d8c922214054803500721b6444688ef04720ddc13988e307264fb415a83431ead223636c888501520e6411893e510e63a441ae81511131221600780a9289a233222dc6550c6e00d401c803b04de09dc15a845f08b6156c25092b1283921be0078063006a00e4033865504720b6c1394165873221ba054c0391d3600ec05481651fc2245c32d803912021b444748bec815334d40b289170cb6159c44288f911ea02a43708f8682cb059448b86370cb622ec47888a5283a158c44648a58da2229449348bb9a6a244c2ae872c82cb05944308e75122e196c0078d35117e23c445d93f1123522fe4308e75001e22fc9f8892682cb218473a800f006e00ec9188fa51fc2132c2ad8165117e244c48ec6e127d905964308f67083205942a84917801e247c4638669122e34d448c88f1124919b63368c2290df08c44374917923e00e4486ce9b11f916f632185bc91f719247e248478732211a2dec039007616f22f6d4930bd9235e32d868891ab08fc1cf91a4914737f421a8c1483e3196c796404f807200ec85f400f9a92228c027803b03e200dc918891d0dc2003c43b88130072239c2df85c10cb6178431a864f0d120afc456400f80ce01940318069001e07c402788dd0e7a24e432d90131279228e01d81f1006e48c446b88d50c6e228c452cfed0e59228e033806500c601a4007804f10d221844098e7511ba229447d865b28de52744518389046a3a5247dc01925e207c4809806700ca018c034800f009e2464370874107120e3c49a88ea914b013c45289171f8e51bc49b48d783e200ec01b92311f7e019c032806300d2003c02780351a96353446e891711ae1b843ae946f0daa1cf44868937279623ec81989229a9b00ec0f88d4b1f7e013c01c887710e6204c4318e9911ae19842df8fa90bc23cb446c4d4ba55207c2491c1f1009e196c33089252026248a6a4c1f10ad23f82695c1e31fad239e01d8fa9127923560f8803900763ea42e0864f1151234e37385f50e19059639d81650b02244a256c65b0c6e47ca0f8c04f03e21b6446a8d35124212b43688d2b0aba44048b188671002239c37f833f06860baca5b88d291cf013c36886d900ca018c0338069001e239a695c1f1095a1b446958d49212d239e2ae9033212a4b9447344ad9a6a513446a804f125624742b984cd1a9623bc256942d1131352ea26892b1a6a235420c81f1123a133402785730db244ac0a785590ebe21e49864d49809e07c4032806300ce01a44308e75001e504c48f89249a6b00dc01d82409a5751340f88d2b009d34be368910110c239d49864d2b807200ec2df85c1123e178432788a9274a22b20f8c8d5009e00dc01d81f10ad2249c4a18d2b0482246a695c8f10cb6247c32b41f191aa013c0f8891b289a247c4a186570cb6249c478c4190aba41da46ac03911aa3a6c48048d5809e00e401d806700d223fca2685bf123e24142f0860911aa23f4368865b17da156c47c91631e8223d4a2888f097db1b6401b803b09f207c429488f50dfa454c47c429f867e0a7a4a2c04120a524d689582eb1ec207ec37a860e809f215c0278909921223fe01c8e9a809f513442b88ff128a25243688921126210642ae910110ce21844008f67009d248601c803b11d1013e42b88ff128a1b440328063006e00ec0338069001e154426586b7009d247e01c803b122b190c2e0490b8ebe21ac89648ff90ae00ec01b9231123e) (ReplayFast.packedGroup 6 0x8040e148cf8dde5382466c4cf252d231e17793b8807b010401e48c5872e455245dc421276d22e61cd8f5a916f1c6c9ce48b58c764782459c15326a122be0199258915b18e49bb4109801e104c1128f84802703bc0844003886a001c3b9809d0006003400948a984c24b0a451c8a31b6e37440d48c7e9147228c72081911975228e0ca8193194d227e6d783ab1c1d22764318e9105c2460c309835891330e9433e910691231ba478740a1801e0f6426b82d9084a028422f48878dc24b6a403c4cd0a1243fc3fa880691030cf419a80ff260921be87a8379224a13ac39b484986f21ef241bcef11c8d1fce6aa8197196d1fc60c28c528fbb134c29d84f28f4303bc093919c8eff158c81e47678db2479ca0147658322063462a474da9ca13e2345d1f51fe20894323867108424d740718f231ee60b4a249c493091618ca344c385070e0d9c188461d827e48f419245bf9dd221222dec2e308dd16ee007927688df1bdc78743f1805a1d9a00ac01513c22dac2af8b14802b00542b1855d13990f3e1df83f1079d11ae01680c50ec9116e94691fd09f110ee0dc8343021d0be696b80a704ce495a16dc4d30dd23e9a16bc06f00da1822161c6dd0cba0f842f185c70fe611b215cc00f0d8a1c34956822721450a7e0078ebb0d3e39a2140c699231a116413985b5252509fe36c86df16bd09f632e88130fea128c84840bd882e197423640a98bc64e2c9c086fd0d12510410183fb0272035c298409f8c7608ac15c824c80d333d40b98c2080cf019c6db83a91b4d019e1d7945e80cb1f4c4fa875f10da155c308872c80c70d9407d833c809f0e7c339803b847e0aaa01cc6430bf616ea01bc00f00923e7a01ac16d2481005e1048469050a02d43bf87a9038500564d485611611004e019843507ee41d2007c0170076003c00b944d0585003e05480131212005c01b80391d6602a4009889d006a24c42b08377115e003c46793550f6221a4896401380ce06e400b806300ca00dc01c8eb3037e027c00783771f720054009804e80cf1bc41d08d270026003c03180b9013e005c01b80391d660ddc7dc806500ce01a444088870722322a04fc3a1002e1bc401b80391d660ddc7db800f29a222ec454404f82ba16f201ad44d11fe241400b804f006e00e47598377115a226404c800f119a0adc04f806500c600d40df81b917f9013ea2688ef0e3a513400788cd0716005c17194b7067e513400788cd009e22b415b80bd127a197c2df87dd076502f6a2688ff120a013c45686410152252400788cd053e4a94495861d122100ee01d90c0813f513400788cd0152252400b82b5017a027c1bb88ef07164a944888fc1125502f60078fb8802f248448f80170072243405e80171166513401c827d1d36241213ed487230902f6007891f002e22d4459944d119a231c45c88b70daa1974838889f10de0e0c22d40198c3e1d3200bc91f001e018c01a803b00ce006400b82db1145005e45a8017123e243c00782bd1171006645a8017123e243c00788b9057a018c48f800f00ce0b6c45a891f00c601a421684c91c01005e00b800f123e231c32e88b3289a233436a84a300324acc44f4019801e247c00b88c709461974a2688cd0c7a22cc05e88691026006434340bd8c7a460a00cc039007617849c24017802e1904115827d082e2314459891f289a0064251893d0e2e3a64434936d213224da00cc063123e003c033801905ae01a445a842d0992004c05e88b3006a0a04237824904fe2f42140c6410456018c48f800f00ce006416b866b082e01a445a842d099222cca26803700722ec46728dd5175e0be441b934b108221a43468729127909f6031891f001e019c00c82d70cd6105c03488b5085a1324459803b0ade10ec13e827f002e08ac15b8bb11bf62ebc9a588690501005e00c891f289a22a400b88ac88772314459891f289a128c49e86d508d50a0601c806300d2247c45a842d09923754459803719ca0be45d78bb1289a00ec21d8439106e2104397893d11d21a2a13fc037006a00e45ef8c0918220bdc1438285181509f6031891f001e019c00c82d70cd6105c03488b5085a132400980bd1166513401b8035007200ec6558bd11906310413e8c8d08e210ec12482f90fe242b44564019918a22cc48f944d050224f436a827f0f420e24059801908d7161c48c9455124900660318069123e22d421684c9118a004c00780bd006a006401d87e707d211ac21a8bd508ca2f3a3d0c281123e09fca26893d0c7a22cc96888eb0166004c031800f116a02f448f80670f420b6c48f801300c6003c45a80bd00ca00dc01a936511220d940df81b91a3d1e8601a803b193a10d45e6427f923e5134140893d0c7a22cc36a87170cd6018c03488b5085a13244628013001e02f403380b3171209f481e886910c24e84a0b82db11d632341d0827f194111be48f806300d222d421684c90026003c05e803908dd0a060318069123e22d421684c909460a02237c0b319050a0648f800f00c6019c16d82bd1c01005e31c88b30e2e1b5400b872884fb00d401d8cab08722f4200bc4a30c7219ac20b806300d2247c45a842d09922314009800f017a22cc00b806710d221843fa88130d1a1a1c2f0828108de2e241ed87a10bb609f40fe8c848503128c31c803700720a1c14082850f422eb45de8b8f1756)) (q (ReplayFast.packedGroup 6 0x371c0c18d4e999704bc6904cbf9876332c0c58cbe83d71824a0c8076838307040f54401809a100403b4fb981de04727dac62107ce0f1e1e384f69f570104a864fa79ab6062c65e4d578326062c6ab4d218266049c6904cc5825204dc6624f9f8c8e51727cec03320e93e4636486c30ef304f40a58522877f0fdc1df87789f0b248c1594de79bce080c6f843cfa3120f3a21fc095087d01d6368834300ea491a248cfcd09213dbe0dc8d6c9eb734346b0818b18c13d467a8819d030e06646244f518e0606140c18c4e9e9b05a40b38be4914f2284453818303123152450cf4d114e22827a6cc5b1a0e06946b5409ba266026a727c5690dca1ccc39b861f0ca64be43a585970e220d3c7a84c299e9a393c619843318513d461d0837e9c9f10d421b8e4e9e9b392c61684391cb5393661784351c993d2e64884671bfd1196a57846908ca32ba001c3f7000509261248df48e331c6460a4f2b8bc2176a792cdcd02de338273dc1591ece3ae48658e7a887b18e4409875b087a41ac3434ef18dea0742775c5a70b463ba60a480e90b753b8626685750aa53b5e11a8ed18c9e18ca6aec63f29a514e6269853909e9000621983f701a212ac3fe87fb0fc21dc4000925a94e300bc8bf490181b648e424793208567240409d42aba35a3bfa031c7bd22560bac11f83a50de219f419a833d05560acc031813f01ba29c4824488785c21b5444346bfa126218435f48a7830a229a48cc91912a9333e62e8d5d031634225facccf1ac205cc5fa4cff822e3fd40c1818b18d1336e2b4854523a5334e0b6816919b530c61fd853497f3037403b4be399a630c45f1816f17f1334e67f8d9702f2334a67fc16d02e233fa764c04900960cca75fc04b043601da75dcd0302ce374275ac50d06713ace25d84b700ed3a962bd8583136133ce2b98577135d306e60d8da8983f307c67981731b590586374816093ef27dc0a9894e9d3335dc6c98e738d0a367247ec3e111f937ee32d8c0c9bdb1ba49ed870c9bbf154420c855302a626326edc2a1203218ca6eac4c120ad373e31e914a9a9b0d0c2eb887b0fbe4b8a6a5c1b91d7d35263758f6a9837306c6764d35899a5352387c34f0e1d349e1d0919286bb08c41cc835c8b8f0b841ac44fd8dba3bf440091110b8e13f437e4d1f99e60bdc6ed46b58cb608b415f838f248a1ebc35a883f26c133de430872c8e8719e411f839f03f644ac100874301120aca672c22d22d532b63208f2a858f02dc163942899571ee44194ca98bde501a646c6f70dea3a8a137c223043e09ba642c0e704be478a599c0db24652c76068928285e70dcc8cf82f30ec129c62c5812294df15ec2a946bf8e5a1cac30586ad1f0d0c3610e830c86b71afc1ad4a6d8dce19b42fa83db0e1a14a42834a5996ee2d5c53c8f611675294633094be8f5f08b432d82bf0f5e4c524b7c57914a225bc64286f10ade15d453794e3132a1bc47bf8e6b14b229b45448a7125d62dca544c7630c3e1d2a537cead163929b67568a8894b31c842de4a5192de32142b786f114a223643a5861f0af21d8c5994a51990a1bc42b78ead0af22cc24b7cc850ade39ac37885750af225bc7bf8a5114de2cc432b867b1eb20af44ca935f13a9294673588d921e62c745288b2f07120e8429f8637132a43d49688a8892df15bc3788f7f0af215d4642856f1cd625bc58e8a59191a2d2a4b7ce6b23d62654368838d12de29b41188c8b13a525be0ac86d10c6e52ec75a8861154e15844b74c8d8cf632347ac8994991b18dc6464aa587162a92646ceb50a9e308a645c1550ac240ba644c419220215749044c858ade4262641c2310cbe0af431b82e70fa221a4a248c418d6652ea615c215271917e61718113062107ce0f985f91f69308e31b872d118b21a4430886d1e063ae43ef88c484a319043d8875b01320942411c71b1045304608a802503c1303620c907698171ba429f90109813157489644438c7a110a5f6c6611f9d2f7e0ec80a109e12f562b0872c979f1514125c6e50e2100c60168031057e092a5e6c0e509912ef65f78c2f0a0630aa5dbc38f1e5e21cc74888630e561acc7394bb3894623fa5d8c6491fde003c7d848df97ee237c3ae4baf8bf6490a07bc0f720c1110e01680330832157422146078ac21cb4784945684e3193c11c83772686077c74e8270801f003c3034b35801e2cd256fc00f15bd2eb60078ea48ec3003c3b042ed801e0bb25d5c00f1d912e3e0078f909713003c7b74ae5801e3d2a4a4c00f1d75250e00790a6848b003c1224941801e450249ec00f203d24e60078cf6926f003c7fd454b801e152a49ac00f1f3924c60078f84907b003c41e492b801e3d32212c00f08490b6600782d8924f003c7704925801e3b5a015c00f005501de007807692471c8c0af49218cd223e248fc54521e9246e4b282b712a124664a989591012255a48bca47056e27ea124cc2104923772489c3650705244639093f685e3003c36582f305e208e43b0490f90ae52f2486cf25034606446944909825a140c2338f64920b5414480c4d3234d23fe31e947691fb15c4a6748fb872e3f023cdc3970f3523e637092dc91eb1c6ca5148bb8ce222ea05ec4a3017923be39190bc878b18a41e248ed8cce508a404c663101123ae368948c8027049c00948e981be4a22473c0dd2a0108061cf89348387) (ReplayFast.packedGroup 6 0x2fac9958d2723261bc418e80ff15124714875c38320392fae5f581eb23152fae34190eb0b36103c86581eb0992037c8538beb10ae057c34882bd0bed43ae0f590ff21d6215c3788ead105143ae95290cb21fe43ac2a281eb21321a0c88882d71f16461c2748569017e42fc3a88385203944460f590cb21fe1d1c0af875120b5441e0f585a8a1ff2ffc87581eb2132151434190ff0826182427488e1102943fe8658d56a1d707ac86585a8a1d3033c0688e00a19716742a285a1029607ac84c8683037e4c9c06d82d717f20b14631817903d6426482e826b21d22ffc86550e988ca10dc4cf406980d236ba452c8a50705432e6a78e5d034a32c285ecbef02e633227ebc6370c7226aa698c1eb1a4d30e631b92b129751a463488fd7267e34c25f5ccdf18724d240c78bea987342f40c9818f02ea30e285ed34502f24d1a856ccb1033e3972853c8a1114e428e68b818f1b3542166cc8d0102da30ca132c2652699420685c815e9f4f43a46d741eb9f4e057c0f550139a6606346fc4fa7874207ac2cb858924aa3fb442b905a9aaf355c7d390130d0a3f32832c17318293f367e68dc69ff7104c30482211d353466684816f1abd07ae0f585970b122ffc68c4f259ff63c94680816b19a907ae0f585950b1e0f6422c4cbd8d0a32f2831c1671b013b5632a825d0c6517162e28e0a99ff355c74c8ed502ce33fa1d5cda3075637c27fdcf2502ce05d46cc4f259e4a35b25f9c17917e53fd60b68c209ab7356c69986851a9d17166f285c51bfd3fce3428e429fbf187ca0f4cfd9cb633f40b78d929f6b09849c24e65832e36026fbccb11b26065c6a747f39356128c4dc43158fe636620f5c58f0a8a16540f585890b2e151c2a183151bee1c8491f923d01fa1bc43674df7986e333c682c29b1d51333e8748fde862b1a0c667901d0e42419494287cb20c60c52667cbff0e8d21fe43f8dae8e8f355c74c81831a422f843428d5a83d707ac2cb813b0e42335c3a38c37886235b469481991b6d2fe660a8c370d0a30b2218c4311b0e063468b4431830e42020f5c58f03d50f5e3e586ed08610b166828ce883d70f5c0f587630d06215c92841eb8a86151c2c483d7199e07ac8be8ea905362fe41628d8c83d71a0c2a283d70b2e162438187471fe6097c0f5919a87af41cc37883d69a0b34143428cfc9b3f061465343d78a8e16542cb8589199e0f5c68cd16f18dd0f5e42883d7070a3ed41ab87ed09be3fd21ebcc6f008e1c846cf81df07ad31d6053826d24ad318e72d8e070d0a3992628cc7518c606140c18c5084c7098c9984c6f9fbe31bc636818b1a2d333e91e91191bed31be0c2818318b1312e6678c6f030a060c6254c6f98de065c68c4851a9ae21427facbe1123730a448d4ff385aa1fb41c24fb5870e42e41c24cff99d21a146824be19ff635da3f8cbe119fe1fc47fa485190a2373276ace991aae059c67e4d9fa2320e0a6c6c371070935d667481671aed355e76a8da29a23365c0c18d529a1f428c26e86ce9a1305d40b58ccc99cf47bc7f98c7782ba24ac63b4cb98baa0ce262bcd23034631e2621c42120991eee8e587bb12e9304e6ab8cb918ad2ff66c6818f1a210f1674d83c5209921fe6878c1d02d235f218ac6750dda42147da85db0bbe0c6c18a830f0b6a21fa5eccbfd182605dc0ba8bd8878b400c1e24327864e310a609cc1302e6339a668c365070932e60c78cb897c333fc68942659a12063c0c18d7484ab099412a485190a233440b48be097ff05045ff4d0f82ee05ac5f94cd79c8e0c0c6874cc79d4621f25f5cbeb02e6331a5fecd9f17fa335a025c04b0665099e12b82670c652ffe39081230de246b2215c42b269e05d40bb8bda88572ffc2158cd887af193c2e082730f120f5c11d82ec84d710141f6425984b209aa851c78908b1343e0a3905897a7195422e432782e605d45e941eb8a86151c39081eb04be343c85f83270f114256171831097fb05e45fe4df7a38a0e0a6d0cda107520ebc6da4da19bee0eac6d049ed857e27b2848c92b0931423e0989228a0eb18dc90291849f17104c7c5506b8c964c3a831c4e124d1023606e8bf9058a02e405f8023011a0faca40446b9256125221cc43908d5417624b84051ea131de044849a8e0731dc38150578332357a687c2d70dda19d47da85de98c7318c0c58d0ea0a734540c98c469ea319ec213c49b092e109c1f542178082085a381c7031ea2316c0d18d069a1334240c48d309a5b060c0c6818f1b091dee1b186ce83d708940f5446b800e11ac006c0330ed21dcc21c925b001a41d2235c773233102d6235877b0169085e02280431a59012e025821700ed40be6488d77032e34ca80fd1291aed404e6d18c91031634ca7fdcda3030634ca7f6c90d194e36dc0c58d468fc310d493d877307a31f841e84feb826204cc70c4fe781a203546034f5b8f0e1dd49414bf9808e2fe263bcf511eb606440c68c469807215c952914497a32f4460180d101962f2a601cc03018a31da5e8c0cd01aa031c5e84fe18a9e15927efcd6d18fe065c6944cbf914e32fa7eed02109311c3e375870e9faf062c0c78c8e9f9b32c40c58d4e843b087411183108d2331bc68c81a51b411a3e348860b0d1d3f1e31b86d129f13f160cd8e0893d70afc15e89ea9f8310341e085f107d127b615e89ec9f7f0ad480e4d219b26))) (q (q (ReplayFast.packedGroup 6 0x114c323808708ad3d367a68fd8a0cb032c02e50638ce63e161648fd49d7733d48318dae9c1b1d7c43591b89a3f218c8dc4cd39842461c7194c01872624825facd1f1c192f765fa8cd31802059c5ee4e939d76366a1aed3e51d260d727c0c1d107053a8e8a08e32816b00fc05a4d2385d6487a663c2d923f5188e31186290d4131d6313862d09352fe628b8f8088ab348c6fc43c7878e31d405643c788aa331a162c2c51f0a2fe211ec23d1d460f1a7eecd5f0336346a692cd2520ca36d2683d18b1ac2069c6834d85a5ce411c8ca4cdd8c06332c66e4d83840a083c6f24253880e094c75f4713843e0cca112d32529e608943894d439b0a328c6a181971b0536168518c690332314a62acd85194a066462a45ff8bfe17f403b4ec79d8e374203fc07d00fe2f5a6c2c19d1949351633885f51fb934968328d24994b32946c281971a8910362068ebe998704b40998139198546764748023252146668cc8187299546666c2819118d541968328d2d1a2a0654686518d8e0e1b3a8c5c19b034234728c4cd6d18fe06746db4b6596ca37d2832c187030635126d9ce41031a35620c5cca51a8a062c6da445b8106116a62bd06518ae36ca89dc64f2275461e0bb8dae8f8b0bf43e2872888a3039496b90a508a134966b581991a49460e266841b243545fe33f82aea2fb1b14278516d8c6e18ec4af516b81ca45d28acc5e122b145963de85f6a1df1b4487751558c4a0ab22acc65b281e156289cc65b282132ae6558f7899cb18fc67251118d8a1c32883c00f0e190c96192946ca1ff1d7c2ac50fd98f6068c6924f4f8c923d3a85ec6230c521a9a856d22f01564b5c043849a82e7340c61a81731ba131e66cd8c3502da340a193c32718f139de1c98e7727d9249e1758927066d365e3378fd4903b053440e4927829a438482a89271109354e6a9939f1b2d428e0ce81a31a25421e72083a91c394196832818d0316328a832cd430322314a230c64708c10b36168838685970b2c166807685a30b3c1688076a0bb215c532505387165122230c4610d4d3c36786872b10c23d9c73a885ea07f44b43dc8ae0a02f42f46945009a02e0a523bdce490ef60e0a763c1871c8137ae31b8ec6990f067c63942839bd60a0c1438c869ff7069c0d48c589fe733e4613816d1b0d1c6638c8ce89f733ee47f98199033a31627f9cc6d0346345a7dccca71a8e065c6c34fb5a0ca33a27c2c16d1d3132f665e8cb0881f103c82e4f7d88523e1463e440f881e51d27adc0fb227d1e063bb87811e7b1e346f74ed59c7e35540d18cb685db0bb419b400381a2000a440c6cd11011c6e38d93ba9d5b15e4a1246b58c721ad2733c6e3262528861cf8a208f3715e43cd4e11824e46826f7c1271f71331638592848c0704bc66241dd8c060772173c65f05cd372e11394dc9b570e6c843410d805e0432140c64f05010fc606683f09b4b1964a644da19bf235dc0d08e089ad32ea45d28189178d355e7318dcd03123662691cff31c7534668048e08987b30f40af4d118722546a663d257198d34261c692cc99e71b44a5d43ab80ce0eac6fc4c3d8e4643f25f3cbe702f233025e5cbcb02f230f266cc0d11eb5331e76a80a4997f39747338e0898a333e40b78d869827318c162817917f12ffe681817918692ff665b8d55034a398a1d6cda11bde38441d68da497e72fcc67989b10afa26f25f9c9c713a215c44dd4beb9e623cf446b45f38be63a8a4f4d26d1efa48ba470c2bd057e27a2453c8a719b2342467848a79a3236ac0b38d7c91434b0c21541dd83ba466a3f8d1b10d191e860b78bf28e8f1d1c6888189031e344a3a3cd691a46066c6e5444d889a35b4694819b1ba11a4606f9068889b428c0c181891ab110a6a6c8dcd186605a46cc41eba30a419c73e408d83d6238404684ed0a8a07ac84c86830b72104c98c42f998c62fe40b88e98811b2ffc04640d9a15a364a046c2f90ace0be406c81eb21321a0c21492630b360232214cbeb01b2038c8ba915503d640fc85342f997d6036407181eb21320be42148cc71d5910a6341854503d6426417c8ffb085a2fac06c915504d640fc883844d0852038c7da92a088531fc465f88a7114231440ba8bfd0f42414a17ccbeb01b2038c8aa81eb0e4243fc33d82f90b51103e0c9818f18b103668aa8beb0a8a103c2cd81eb21321c84341842922de493406c922724c60a84225917522721d1c274916a885307ac84c868318de355c0418ffb05ae029a207cbeb03d6441c3488ead22da1a440f5867b220e103c5f591552222426439091ab08511a46883840f03d62fac2a2915522224264341826b22de1324348842d1ff61134609905d114608440699165218a326664c905c998f331c8b6c44d10f9331e6639224a2d73e2c85f44298852029a883d155220d459665f88a71142314409788af17f935d66ba8da2a2ab541c5f5515381e2345a232c465296a52ba8a5c385070609a4188514199ea05d46d7513b83b21702899c0cb01ae3242888c0e50b51432e1628c6302de3a625f5cbeb0d0615140f590991ff640ea63ed4d727a1304e6098c7ca0bb34a46e881a518fd34c66488e09035237e25f5cbff03d6462c5f5408da0ba0a6c16a92cf225e02325f5c1eb17d634c481fcd05207e3aa2698c1eb219634c40af90a6a1ff07ac34185a90a86525a5f5d0cb03d6) (ReplayFast.packedGroup 6 0x180e2bd85811379085e4e789ab181a2712019cf99256e16ac7d286c50e1a1b247b5861d09ae1be42ad85ab0ade17843bb91ef02be00cc30182271fae1b242658217121e12923bbc6031a423544618880d0f062f44085877722a52f466708cd5030633223f6c7ed0bed12964f289ad138e27448198ffd0daa1d7c4c5886b218220cc4b042178ade156c39d865b0b1a085c0a7913f227a01444868bd11f9a3d8c43b8873102608bc46b8553134639342529008842f34846378c371aa23b748d5848f063647dc7f3821717c24026160876a9d533aa406e9008921f0e844878880a56f3e9426b86c50d923dac2d592a98c3a4aa2958c81b1026437a954d29302be44fc89e806906ca3fb294bc57b28714a4e7e9926d18dd33ee0af8cfaa5231964a0a469b8c7a1a6a946c9e5135a2ecc4dd4c7185c649b4853831d2296444a60fcc71183d46661969429074d33fe67f918b9d76098c7e94fdd9fba06240c78d0a9a5b2c5c2518b3c9a0f34948c58d071a5a343262bc51f0a421bcc62b907898e306540d48c709ac31b64a544c878cf23b42591cb0309462c8a63dc1951a0d316e6438c7b034206540d48c5a98f7321c8cc8d6b033a31ea643d28d2522321c6b052918312064c630528da33236d28eacfd302ce49b49388c6e82cf3f4c0b3926d1a35258e4b2896312d6221c4ba4ec9a3aa127a68dc3891a350bb676482ec93d312cc4f445598ae615625efc65517bd31560a78c5495bf159c56f518b8312462a178c64905e1220636288808787021c1e150e58aba3cdc7c186ad08321adc8728550878b310c1e247e187ee1f82179c72305e5201e2b88806887704bc21d4909819624227d5c3f51f552b7e3268ade91432284453400182f20002944c43309614626371950a8897038c2258b709bcf0b8c7798de706651a9e3378ccc8917122c3388483256e1a9a82bc41921651a6e1ca90ee8d2b1a5434d4edd9a420fec6a84de78dea4e34188416b974a2ea40b58bc49a73360c6f34d1ba31206440c38c6c98af01cc038860897d305b466441699a3a2fa40b48d0c8a4f1cc4293433d867a0cda048c09102b92f9e1998edd03f92f2e0bb8a770322068c5f38c56864f0a1c0bbc32702ee2f2a060c0c11a72415c68d423b8042006c00f823b0ec14a16324866f2666039444141679b6e33e40b38d869a7306340c38d0a818336a469c81831af502fe060945b017d333632186a697b700840f047a18f422f6c0b88ccc8ba3174419c52838dee0ce26f6c0731821013637485210a4601346f682b8a3ab05847d782db080e00da380c6d923aa1c0293bd2311f820b6a67dc3831d7500ce017803319f53c6611f8f1885db1bdc17652699c3633ac0bc8c189f873f0c7195263847242927e1cc2102f233d2722cd8119ea05bc7194d7d889e01a229cc4090a712516102812b12892e465c88ba502ce2ea2144cd7d17510a0e1418df91bca0a24648446188c2370e3128fc29b7719c496486a688c31aa432484610b6a09ca6becba502d22e0a5e4c4d31c8911262ea94ec878711241e1417782ee05d45e44cf180aa0582677c4351ec9330609c813119dd180e3018cc099bb0974136863293db27b432b4cb9997251b249ec521009a24f24f4c4591fee27a499d4c1d983a33c46be4ccb82522512660cccb19ba04b4660425384a6175416b4db99b76370c1fc8db89b770fec1fb8dbaa4bf17c42dc4ced9b5235ec0b38ceca187134c86193bc9c8b015427585229c5f0fec2984d3f9c5e140c69f444b81c639142254cf182da33c292ecceb1af205b460c4d7399c6303c0b68d72a4b7050c82c525986861b6473b523385aa48ca8d2c6750dda4692913d03b161948463689210a3f340ec8fc8c429a7b489c50e450589fe141469e4559899a1562928d2510aee15cc58f5251964e15f45a14817899a205a926c0212299421e8438e08a4830adc50851d790a20d9453b46658c8216bc115866523ad3ffe338922f1ffe42b2919c393298d489e04c8b0ca44b16bc3328822a44300a41f5521fa66a52e287dc6d1226a1ca42b0863f142d11ae759846a94e70bac87d4a218dea2882239c4c10c8e11720fbc3e10fea20bc2398a7303ed487616486730d813e561c98f9493ff20cc89a912d13fd2f7e2a285671d360f645ef514995222bec5a28a570daa158c8a4521b947a2c1a906c6d124132abc36a8b80a40b034402e46ab98fa1aac21451d38462474a8fac63b057e07c499e85e12961475e8eb9354a0df41bc9c041558dba05528f3cdaf184205a46c051e3984e38fc0bc8cf8a3c31b1427a51d3857a18e417351418da21bf235fc6e10ac215cc26686bea1f739bc8a090faa3434b941c780651c0a3c248d051cf9d36470c0ec80a0a363519c8d3c7b922693f6636c93e49e1b1f448294e298dbe2eda713c75f10d644d269dce291c4e140469d46bd8ac23c3230cceb907161af4a0b4155899a05542b886191fb1028632a80a099070e2c64151a584fa206a8d0c35b26d54536326914c87330444082435d87320d728c3c6d511550f4e26a83d2a29b0f649875141822e453219ed32f0679428e7188d410a0238d213ec63904f9186617086d30e3a18627ecc155268105fe083817e9f8f178c7e344578c6e1b4432d94bb23e621a4433882f1002178c42284ff0df9114e37391ce88a302b405284510896)) (q (ReplayFast.packedGroup 6 0x4fb453290ef11ba0e6c5ae874315ad055e2ad856f21a243bc1cd8ad681ef00cc05e80f70e42195c2ad815711821b440da85750af22c7c395867b10c22a9c7ac8ace836b054c36881b511562bfa0dac1530da240e477041578da2156c2b785890b0e40e448340f7806602f42d581530cae1b442ad856f21a2057c6c48d6d1b2a364c0da81b707f203dc29788110fd212bc258921921ad03de8b19035162502f6019855b01ee3f5c0ab89cf13c226ac2218721058602f446089c4817b10642ba84cd0aa2206c40c87f5105e204c4008237137202f4a1990df07b63cac4eb4237902620bc33d823713ae1bb43f383891cd63d644ba91d3133508de36e86590bc6172426794731e5a078c1ed898912be08dca40916112550b0e4d584190ade16242c389b90fe627141619457234a275a221c9cf135610644f0855b13ca196c2bd86d92826085c439822f0aaa0e542d5858513721fcc3fb81851b8d055e2ad8157139a268c52589d10e42110c4de85871181110e368941d10d2204c445888f0886272433a84451cd63d644b68c231325111633a86ed0ade162413e89b082af129c0ab889488874de43b741578ab61b44a0e88611ece1c840ab832b088623044d044438aea1334770844526fa377a195c5890b0e22f20abc55b0e421d4c46086d1283a21847b3949510d21d6c221841914de0cac2ab815702b207144b74a6f8aaa11140a7933913211d4e2ad856f0b12161c3a948958e42156c4d4889514be23044e14a5f8aea3ff4819875f0daa21ac4c388332182257244ac897112a15bc2c48587136e270c2518ffd1b8e3964725881b037606f41fc88130ed60b047bb44a7894e16aa525c9cd0da250744308e752826175c301839b23d6264a45ec99f28ae26823a9c6d1283a21847b388690fea106481a85550ea626ba253c55b0ade129c368941d10d221843fa8f671cea504c4d68419206a15544e3858513761d4e32e84a31b8e061423844a7935243944f140f7806603dc45e8b0b0372129c3908a4b11822d1c0dc86f11cd629a41c882bd26be2b6c1d087531b6a15fc5954a4b8b12371c2518b2a894f03dc45e81b91b722dac4968b0b16de16ac6e48dbf1b8e0e5421a84a3094e36dc6038b2b24da29bc2c28c6f1ada0c7409d8da7231633841968d830686043245ec0f702a622f439081b9161e297c4608b030aea35ac0af8e6b0742292c1c88db494bf03dc45e8b0f0e4223ac4608a5e95a741bc2674a5f83721bc47358a5f07220af49af8ad307421d4c5918db0961f06e40a9855b0ade16242c38d6d1b7e371c4838a6f103e301c3cf843515ee22cc42b8a4a917b22f40a980f70ab616ac2b781b91ada36fc6e38a6f180e10d458c907b072a161482b4a6f904e499c27a48bd82a603dc2ad8b1503720d8439088bd11d623045ab48eb8372054c2ad85751dc236f46e2881f086a1e5c0be48bd962a162459d84a31b8d03de07b8a6f0ab62c3c368941d10da1f7c5ea9389117a39ac52448bd8e4222f4460c6ef1dc60acc7cc48bd8da2507443687df271206e443587951cd6295c45e88c10ede298c33a8f5902be28ec0a893b3226235923b7c6d1283a219c4008869102618dc38b86590bc6484c4758da5267a4e0427e852d040a1dba5eac55b0da2507443687df0b1206e49c48dc716ee128c42b8a4896ef215c5274b0f8ab62c240dc91b910da1f7c58793891cd6299a587c5892012371a537c55b0b5615bc53786d1283a21844358e750f2a504c58681b91b7e371c6d78435276605f40c08c0715ba053c0838263225635d415e8a6a94df2db41ca82338cb6529c8dc40f78ab629bc07b41c58da25074433880110d2204c43086370e2e19642f1921311d636949bc933d27024aac8388139008608140e2823325b1133e36d929086571adc267896f0da25074433880110d220bc9098da525224e0409c832a94df1b44a0e88611cea3d9c2d5856f2826240c2c48587120f054c77090d70aaa106457749038ade054c77090d70aaa106457c8585160903de2ad80f68c0f2a9c67b40f78b5615bc07b85890b0e18dc0a9890315ea181c58049038c6e10645ea855481ef054c07b8deb0b0a34b40dc8dc6815313ec32d857b0db2504c43b887510e620bc4098801045e29bc86b85550d62184420c8af7120e240c90080a9161d0d865c08b150af610642aa875f06c221e457588dd222a2ddc3a18a78a0f715ec89c9413160621cc20c943e848303d412046c78d8e2f247cc4deb8af637aa07bc15301ee15ec2ba8b5881ef37ac07b8b16a0af415c86b84a30ebe2c6443c85d6a0af2cfc57b86d920ad3f9e1598fe6a013128c5944fe7817e31ba7e6c15320fa435a706c6d12935354607a913c81ef10647068554806700cc2ad80f71f3235444e589a713ba27042ba85ab21a2265c6e7c15921a61acc4554d5181ee3e642ad8d511b9e2d9c5a98b11252e054c3708419072a42ca6e7cf09160e373c5a14f098af6236c76ec75f2215354607b8d510b552f567848bd49aa33e9426b86c91f323544954824a9c9b272c2bd90ec81ef13948fd80f69aa32da45bf8b1316aa054c266921f21ea2aaa690cf4121ca267a68fc7210dca440c6068bce986f128c5d04c0d828a41ec8c640338066303407bd0f50dd60e0c7b58bbb01ed303601984e523f52f4668f8872921f180c4e3857513a1) (q (ReplayFast.packedGroup 6 0x1d7c43c90e7222e2fb41c7897513ae28844cd425f8ab600cc0418fa90ade097c222c4451a121474877863d01ed14764d489cd14be270a07bc0f7134512be4d489cd1e9226da185c9b1135e40d44cf425f80661634391864324863f4424585fd04be19ec12f891523ba190c338872322c20b940ed892b21221d847b9902112864d4c77a84f506163e9a222c9e3135a274481a89c6876b26a44e68ffd13850d8e52890ef13a90aee4df89c9292a269211bca1b1e2a28020bfc2e50d8d05a636d83450bd21bfa060d31d1e89020e0418033046e03040bf855b09a60aec0dc839506a60d8c585816902a22b6c3918445076a51ec3ec85831cea2cac7a2920116c111161a185bd153d05a61b181691656160c863416989a619c4900816916c235946b18f45086a1e4c43943638af6054c863435396d6054c1b042bb837236e415d89ff226a44b486c90c115090aee1ca81b909a62184435886d1ece39d43cc87950fbe236c5708f4525c60edc15a820f05763f649ba83470dee3b8c08b835302a20d8c9008a4f11aa2b0a1b1ca99217226521a9c17d016a06aa15dcb2924022d7a120c57b0b81020e0198237018205fc2ad84d306a6020c5b78b6d226a21ac43687950fbe1bdc120814f27522b7411c82eb21720dd42228aa0848306e415d817a810700cc11b80c102fe156c0a98363095e2c6459f81b90af235ac6de8dc50482057421a8083180912be0a984af15f22c5c71390d6895f12bc896436382a6156c0198237018205fc269867102d21c0c58c81b91732357c6b28d63086a05f45f8879124da2a9c24b8c5b214e2bb41b1851c8e07118c0a984fb0d0606e46dc8d671aca358c3028b17095244d43fe886b101e1e5429781332721181684f912c86a7181458c8b6f06a628ac04c81b902a615e459f86711ffe2fc40b4c24102d1181612789ff095f21ac3ca84ae849f27fc435879516da34f450e86d12766093c0dc8add14d64e540be44afa7220aee0838f98830303447b2417f89f6156c2b78585201e05fc0c0860520c6509c2578a69165624b44948b0b16d60e4c05984170db206e446187f71cee36e46e480d705760d1c29844af82a61c0c36c883b21ae1d7c43c9117095d1c0e0a98b3b14f21a6e86b90cd116518163028a1b16562c2c5b586410cce105c36c81b9072a3aac3cb8db7295a2b6a302c1530d36435c3af88792446054c513860516291a6e0a98a0b0c0a2bda0c0c1810e061a6c8d8903f16111a6e594869b15e11c0e2e086bd0fe62bd20c0c18113fe218473a8ae124462ca20c0c5c10d7a06022e0c6d90da23a0c46d418182a628243028af482ff16140bf8181167e2dbc481881f0f3e22cc8318a7c830316142b785c10e061c6c58681b9226a371c6df886b086a1e54603818102fa49b4083814f20fe1464949471b9c4e240a381c56f16da2c5c0a988ab218248222e0cb3d0da217020bfd00f0b0a15bc1a9817f0da2170438d863d082e1cbc434886110d63d9c3ca89031a7a287438193b30ede49b49988add29b629aa41dcb2b15ee29540a9841921ee445a3f9cb2902a6461c8608a8c8f2f08ac88b887726da47745b0476f84564db4a25471b961a280c87889028b832cb40db8af882ff2db45148b171206054c04c881f0f2e05fc7cc444587124dd21cdcad516dd0bce5ad857516dd02ae93680ab015a007c0358123214d0b662c08b1a82d347bc63b40c1806616ac2c68671088a19247ea8f8505b2057c2c683a71a2203041318bdd073604ec2458169173e060c5d340c199da04ec06042d98b1a19c47ea825f8c921c8c11d86711dce08e485f913b04be24ac16c82f301ea13d2222c44502be0e146c08ebb1b5e04ec0c18d40888b00cc22285c08aaf054c2ab47039a7a06e460345c18b561634338864327f2170433dd30f070e4bea2e0c6430b821c8c8b081db0ec2250c27a830b23cd0b0e58b8b6d058628a2302c1b91ce1111601985ab0b1a1c8c8f783c90889155e253875f10f212bc1ce8921222e1b645ab44afa44629e21a9c3531631129e2aa883b08322c0a222c6710c864774921930f09164a048b09090846f00cc1c082370dd23eb47b584d308873034918439b874e3444381813b17b90d4e5b78a2b058706e40a98e70846f00cc2d583810b1a08dc0af90f507061bac7d68f6b0c0a0d4c5d890591f4a1244366926d0156021c6a24237806616ac2c6867111a643d437591fb1f5a3dac26a84d70c0a0d4c1f58bb1070e4bec1228cc7011242420dbc153115505564c68c2312cd03de4d69163134102f64c89163133900ce01980bd0cae03dc5b389dd162210640db8b7f0e42055447588c116a5055620c81530ab615bc2c4858721a2155459b8b5315ce206c40f815513ea2aa48608a230c8220e411683890e361bc4a5941b782a6156c2bd85550ebe21e491140f7806602f432b855b0da203dc4e589a702ae1c840da910110c23d9ca4a88c1138106d62b78587206a27020abc65713be15ec8b18f4921623cdc4e089b5099623742c2920113a503de01980bd0cae1b4407b8b070c7a055c5b481b50efe21a4430886d0f623ae43ef93a307224fec9aa937515ae285c9c38a9a836b156c8688ad70e5e218475c93fb20b9055e31e86570da2156c36c877f10c239d4a018b2702ae06d42c08b4309a648045ae86611b5647ac56b41b58db2) (ReplayFast.packedGroup 6 0x188433783d70b1206d413b89a31c4e0caa13bc58904ee18644d842778ade40d20dac8570b8102f604b80bd0cae269c0da89ca817b15bc2ad827706b2197429284a3017a371c0c28d928b17020c5e78721006616ac30e855709de019c0af86f90eed155e01984e32416020a292c9a31c1a26a21acc9bd13421d4c4e142778b1226c44db8753133d02f620b88ad09461fac3ac8470812f18dc31e89a68107019c019855b09c6020c04b80bd04ee0d6428e89ab139e27844cd84190db20e3c2bd936321650d662ad89e5135a27444f1899d0c7a1b44740872e84ef156c2b7858504ee19ec4e789e1133626e436c870284ef15bc2f489e4817b025c04180670ab6149405e89ab139e27144f0899b0ae613341c78fa11d6e439a05ecd61121e02f44e689a91172266204bc0830066019c04b85ab0b0a09dc1c083590aae26ac4dc858b13b9155e1c085571346272c4d8858b89462f0a2abc56f0ab6155c4d38fd71a410d660af89ad133a26ec9d48c3713bd025e04180670ab6025c2c589ab139e27144cd8573099a3e8440f875f13ea21e44e785730dc243d44c482e1071e53141ac458b8b56019c041858b0dd640422c5c09721ea162c4c989bd110e26022c5c55725e626322abc56f21ca393204bc5ab13ca26b431e89d1138e156c2b791c91ff9020e01984e300ce156c04180971d62155a217c57b085d155e2928557042e19a428d45578a4a3584301815710e61d041c9851a8a4b243c1b0451ba25617da1dacd61076a055c4398f82894f3d0469089b4876b272c32b89dd22c62702041c14f0066138c033855b01063ac41da448b8af627221dac90f06c20ed443988dd1d421bd436343b586c208bc0ab84a7139d055e431822f076a03dc368903c815302a424589cb02ae269a245cdeb149502a64ee89cf01522782217ca4b13950ec64e792e113710d864e389e5135a274481a89e286a71f9c2c590c285e30874988406780ce00cc27184ef05e2471467d42f18066138c9058066858719cca23427789c614942c6406780ce16aa11bc5812291025660f8c1a80cf02540af8067006613bc11b9063074e059a11bc38509224cc46668673074e3444676409580ce00cc2718095012e3ac427184ef0e4615bc2ad858d0ce208dc13b906305e23f542ab86cf056a29a436b8669118509de2c6900f1d42323437a87230ade190c92185b50916511420a82c304ee44aa161c5571616286c534866516c109de7dd87bd06461a2211bc6710796156c5b78b811206207c3ef823720c63f5453e82b503720e441388ab106860ec211bcb19085e190451540958066138c75881b90066138c277872300ce156c2c68671012a025c11b86491fde08ec11c8fb1091618cc5b885b504ee47547a690f902ba03ec48642378ade0b0c38d824e812f020c019409583720d82033c09700ce057c0dc876f1ad9019e01980970b5643442b7872303720f2c2ad84ef09c6019c2c285250eae0d4c1ca92230db236dc4398ae3045e08dc04a934325263aec28d877a812b06e404a406789c613bc86887230372156c0338361872a475404acdb7218a36ba033c1b907962c645b78b5b0c72054c481881b0eb6204c7cd809523f63a841b08c8d0dea3f4c034906d16f2276c862806726791d5e58c8b7f16de2cfc4818f1311591d5694b82f2885f2c645b78a2b1206106421745258b0a1ba424f8faf0c3a3f04292442f81321d5a04bc0330eaa025c2d541c596d215d45aa40978372025c0af84e31752475204bc1b90ab61c8c8688dc719c200bc271808323aa46e4435879510c23d9c0dc8daf06ae053c61e90f902fa0e544818b0d16da025c21786f5038a2d8a3aac4ef00651aee6d586ad0d661f92225cb9123a9020e27191fa806700cc04191d90cde16ac2c4844b0d76273c4e289b9099a215c88d897529aa266a35dc44b010600cc2d585890cde476435d89a31342267c26688572236259ca6a898c8d77112c04180330b5616242b791d90ab618f47d4879123ca18643c987cb07121d5483186bb1386266469a89728eab1d5489a86d110c2515455389908c3318f44c989cd226a218442b861912d91e4e2b787910c7a215c2e086bb8da2440490b903510d21aec4c888f512d51e4618589b68eab25743aa89988edf054c9b18ada89cb4dc4a2b444b810600cc337872123ca057c22592850de21dbc8f384e51f01112e0af838523ce19bc390844b0d4d1dbe0af8ebb23163f541c240aba60e02aa363d22313a914762ad8d0906c614744d1898d02b2468228ec55b0c7a43bc752863d0da2134c2ad92010af625a44e4436393522734257863d072a15ec9008f3706c5020e04185aa817b03dc31e90ef017a12961c78992817b42c497280bc888b097c30184448577097c28e86d101ee40f44308f671cea180ca33830b0da218f481e90ef10c20e4c73a85f70402237415d425f921e1292041c0830066156c2b78fa904be161436389e51356273c4f089b908321b64381899b0e460e54859814f0ede257c83193431fce3e623b7d22310ee3c0c893912b12e91c0e9b194cd11d91b1e2b791eb0bd219ee2578d0921de439c31e8873134626347488863224117a64f189ad13a222c44ce45c1935227344db899912e6275431e85af1d81097e2ad803301063ea42b7825f13ca26ac4e789e1138a358426684190aa2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4820abc4d3277904869eb8721214e0acc7e980e5014e2f3400f8539024503de01985911a4e025a060d2a5012f03dc04b89cf01ee025c01985910242059c0ab80c1049e2caa060c5670b22128425c846309f6134ca288b6b16162d9c5b080670c72178ca208843107e3bf473a936f0a4a175c06083db0342374c62b8d6c82cf055c019859102cd055e07b80330b221d5430c412181ee025c5b740f782ae00cc07b84c10972131c04b8289006603dc25c80970b22156c0bf81f3024209dc36c913510c239d475c835883e7055c01980f70e4612e4262859109a61bdc2de8ee31792147c08f8b8f03e60fa401183c923fa3f4a13bcb29049f160c30c417f812e05fc0af8add037209da0bfc157006603dc26084b9098e025c2c884a10ab60c2c5968b6d161a06e489a863d1b5e21a4436824f0eb61f7c1bb92b515420f2c9ba817f05e60caa144c5910ab60c2c4d189d11362273431e86d90da242bca014157824200cc07b8097098212e42ad8289137a27444d88bf30dc2055c4399402851312e426385910bd2097c179844d02763a4a12fc58305b108de81682a71bb50486019870301ef159c11b80f7012e00cc2c88167024108de07b80330b22134c0b3823705121bdc28f8bc9080613245e6949721c23f4c03490c5075508de26985910976097c2698eb1046d0a2626986f70b7a147c4918403179a0a2212fc6f705e6147c5e48d691d763bbc23a83c71fa508de2de815f1ad1059e18584bb096d03de2b380970066128407b81670ab6272c4de89a30cb61b845db8993046e0ed44e68bf30da2369447f89c9040225b211bd0f50dd6260412f870c82cf03dc04b89d08243156c4e58a4b13a103de019859101ee0d8c09080970066164425d816705e635a422682b319f63a4c895823685e7113c49182f3056603ec332806882cf0ec46b4844d05663f4c75d816725ae0ddc63843b185c6113c49182f3056603ec4ed8665061d0bce0af840f011241a40ae839f05e50d8e01985910d1203de9eb80f685e703d404c42178d22103a090c033042e4f5c2c880f781ee35a422682b30241097e2f09074842f00cc04b855b0d1212845b48b0d16da16ac6d281b914d62d8c9d6824f175236bc33f8e6f046a467423a8255055902660b98099202d04860918fd3003e45a207bc0a92252103a054c0df209102660d38f1c812f00cc2c884a10ab6026404b89e50152131c25c84c11372106c2bb866701ee0c2c4f094671ba221dc43987f5045e11c40c283b081ef27944dc8667042d02a604c809713ca159c2ad803313ba196c05484fb0b2212844d58fd7083204844dc84b70aee2784a09887710e61d6c11780f7256904864ee865b094212eca28830b13ae27842f18687107e39d427140a9938a085ca3884b31371025e04c80330b2212842ad8097098e131425c84c10152134c185812123d61472090c4fb0ab626b44dd89e30c7a1064368903d10d221843ad8f67256a15e407bcf171cc22f1c2aa84d107f2053c7c9844d0566340a054c0a901ee17dc25740a997e6097a04bc56705e6026401985910ab6025c09080a9094e12dc21740a98b22156c25d830b085e156c6e884d3012e02a41b1818721dd0c2e7d7849f044e3b22090c4a1135a277c18589bb096e04844f186f30da24a342e0897710d219e42bc827c896f05841cdcfaf24ee43d402a430b894212eca2881210dd205847d7849f200a16ea179c0990066156c2b382f3012e243c25384b707690bce25082f284bf271c26689ad0832097a179c9c7099a26b420c890f04bf097c2a883cb28a6206a07bcbf301ee3d241854121935a277c4f18da513b102662b3809902be054c09081b91732357c2de83828243048404c815f0066164436382f307351c0e26384c50bed026604c80330b221b1e2bd86188d1300cc25bc4b7097617da04cc121006616440dc8099167e15e46e840998372054c58c87230b2212dc25c84bb16fe17dc5c08dd11ada1d5422784d328a2301c5bc80990bc628ac6e9823918ae193c5a841218ace048233dc637288106de0a990d6824304840af81531edd04862ad8f09036e00cc2c881530bd21bdc7718121037235b46d7866582ba4314319c089114517a61588618888302bc23841b78ab63c2401984bb097212dc2c884a10ab617dc8f58633088248342f481b710ce200417581530aea06e46448b5516b235b46d786b71b4a16ac1b28b4f26062982319cb050aea18660dc8dd0888318f42c581b910d236bc6e8875b06ee15d422045f7926e3522220ca13160a026422045e9a41a507458994b9155500ce2b380328b8350744ef45aba7a646e21ebc8570dca446c88c83a105d619d48f7860f265e0f5a2c5d1352372195a2abc3e11d59149688a88dd14b2504c5b944e38af62374a3f8b7287af53b438a4359a8062b0c0a88bb70c2e52921a9c12112790cae1c4836e84ef4ea46b641b5a34e488a05ec1b9072a457c1db408382a637aa033c65b0cc22dca019c0830e4200cc27784e300ce161c377835324e23b8a033c0330106019c2ab858b017905560aa89bd13862644740913482ab05544e58993184639ac4b641558aea06d44d38e6b02a906d681990350d66434c4cc40bd8b56162405e89cf138a266c4dc84cd29aa215c4ba40bd82be15bc27183cb0ab602f40da89bd1342373c4c841b58b12) (ReplayFast.packedGroup 6 0x10b448445499c0633a41fd9133005e37c469980510676375c2a88549085a45d481745519c220bd46fa8ecf04d22f6a2a4c3fb1be21e1c3c587e91f1e1f8c2588d39042630c43418e0b0df2094a19dc0ef06760bdc95f453d8a023d9229cc11f0dee14f429145278e96097a292c27b2465147e263888283af15d40eb43198632148a221c4d30dd2110a133c647084219c47f8925704ce3dc2019c0330b5914761c894648a1714ec93a4505a7522b72274c67f0cf203e2271c1d105c63ad226ec53f0119134604b85a689972314a5d44bda17651ca25dc5930b1e030225bd211275d12be024900c873714dc1cd44a78996471216fc6b505bd115e285808c889f30ac7de435b9d7205641c6835b1cf5112e1188aa50d5e1acc45b8f0c888b19647e343638e4616f216fc65b0c7608b43d782bf107222d41d9868d076e082c1fe813507e10a460eb90371605075e16f8b0505221c9442b81d685230b7c582829123ca2bfa148c2df160a0d8c1488b0086c70d8c541918510ce2004222834327022bf43a1937b148d0d8e16f8b0506c6234457743638cba26841728637088a0b7c58294bb10d221b440987df2712291c33e905f07460ddc97c89fb16020afc838933d0bc20d8a222c2df160a1b4436a8b0115060d3c5e742df85be2682201c6d10db24f8216fc2df156a1c8c1758403072a111458086d1017a457c9ba8a8304e227ec48b863f0e863d1c57e44458dd63ea43c4901088072bfc16f8ab508061ab436f94bb15fa21b43a187df2712291a201cafb0cb615ec7c343d7812e16921b1d18115f90d861c88f5c85bf4bcc57d428b9126025a0ebcb03156a075c58086d1148e0e2c11889a119162bea0ebca47071608c447b86eb05be0a2c15e891715fe19240ee83012336438c5d681cf15062c1444687cf113a19a436f833f0f6a2bf4a36866d03ae152431084bd16690a2e16f838b05160cfc1a791c715050b7e2f085fb15fe4abc4208e9110c63104829428b846251b416f8b051aba05944fd863721c62bfc145884715050a2e33487d113ea3c0c43d8f45051634ac57e42df91ee2eb40468afe8523215c52388d915de23cc57d81b1156a479457f8261811a0f5a0d8c579083619ac059911f04620e5c0ac88fb0f361f443e987d501a63c0c3fa879d09a20a4475690d50362080c1f98cca815702ac4b591d112ca472c1c6826112e252ec430896d05a713342ba8e7a84c34744055896b239625b42ba903312ce472c8e8896505a625dc33782610e5221b43ef886710020e34055896b0d8246d415a85e107660edc19f81b3179e37544b9852911c509868e8863f0c7a252c4b383d91d3613042b386c104c21162169d1d1015625ac81b91cb1ef2258c43988630f761ca431e8e9d12cd02ae8e8896512da056416980ab12ed0b4e4b691d10e42476437789710c6e0b4c16f8f0e85a725948e58159216d0b364e589df25e6265a15dc6d306861c02156cd61138e1b744f1417382864322041c56101050556370857323e5037636d8456815715ec9fe4085810a0ec404b80ab0de2163c7bf8d2710ae4a940af858f0e4a156c2b384eb1d260552055c58f1a4e1bc4390872502be151c26e9273238a0e0c7ee40858ace021204cd3a9133a054c56e4085810a025c2c783b10ab60d84275809902e63a4c936924f081d026604280970e4a137427584e90ab60ec41b0859b0b1e162c4308e75013202ac20180dd1d421b5c1ca8f3081570d840558723038a47540dc85ab029e371c6df8605149902661d88085012e150c2cd858f013103760af8cfb1d763f4c5c88cff05c6452c7788dca81331c9426e84eb09d2156c1b080ab055a0e7c92780988157057c2254085810a025a04ac6f5067102161d8858f0ace150c222854709d613742ad84e905761c8c042809504724bdc168940124e249b42074095815601a2042c3b10b1e166c2b38543088a1c942a384a7010a149c16686a91fa2498412f8d18810b156c27482bb09ba13ac75086f505d60b4c889831f25ee3bdc04280dd21560252169cea10dea0bac1bb80dd0156097c0b942bb8e4a0aea06ec67106c6333406e821d05a5111627584e90ace166c2c783b10e4a156c0af84af074e11145c8844e888b1c9422244af8a86151c2cd84a78ce60b2c66644758b1e025a1dacec71b350d86392890f076a0d82156c23f23163aec7498fd304be49b433f82ad092e109c78d90ad0bb24d0c3bd444fa3163aec7498dc3217a36347a7825e81331c9415d840f24da02620e2c403038910be2ba857f164d100e2bd858116850fa67208db7031e351a1e3c5f50dce3eb21d8c545012d0d8e33884268563349463d8d0684bf0ac412f857b05610d66831832ba5ea4064794430b8c7e18f44fe42f39db2401a16cc02b127a03cc46342a78cee427490083e52762136c49542898c3a1c4213bc9eb272d093e2b58871226e1d4439883c90b12173c9ea40978ad2025a0bfcf570bad03de6be8eba812f025c019859123b603dc12780c10066025c2c8844d02fe1c8415992a523260c742c8856710ae1c842ad81550b7a14e41c19497203905560aa89cf12ea27144dc8d35133505fe879817f21ea0c74875424f81ee057a0f9cd3b0a0a34fa0bfc0eb1b09059e53482bd16cd048659b82bd14a903060608033012e03dc2b3859123b6057c2c88857205a)) (q (ReplayFast.packedGroup 6 0x2a442c08aa081e701e409d8d32808701e46998bb500860acc6744043827e03cc04785290086168c0748eda808701e4699804301e7023c703852900f234cc07992c51aee04fca8281c10b3216140c88e01254e44ca0e0c08f0b4603a403c8fb31a65064603c8d332a0a13ec09e80fb011e381c2cc929d0b0a38049538f4b1eca10b421b81c081e704fc6f88191182a1e2c3f183cd1c161e1c3d180791a6604f407080f308222e2475f82211bca375c17b81d281e703cc03c8d33032230543c587e30f0e00bc5da8e0107f614bc27d8eff038601447c78d39065a0cc477c41c3976a46aa079c191182a01e4699808f1c0e1e2c3f187d7176a015c29784fb2a0a35dc0b780f31c0246ac89940f3811e381c2cc8e091fc210b493680f28323064403c8d330046368c09e951283231e2c3f187870eea14a40478e0700f234cc70085ad07f610dc09e852f163a13ec80f408f811e380c2ce813e811f01e46998049176a14a404b8593011e13ec15980791a6654146bb8e09176a33a40c88c15235603ca0c8c0791a6654146bb816d017701e469995051aee382405d80f3833e324205dcc03121d023e03c8d33009214a404b859f1c02164c09e8bb5011e24147ad8c1521d2468c6748133005e01e469980511a620c741968d391c5d023e04780791a66012429480970b3e2ed41598d771c020fec0158ce8811f01e469980490a52025c2c98e09176a023c8d58c911eb6067c6bb408f80f234cc0248529012e04f48d180791a66012429480971bea164c01a8719218a34c201ac079006a34ca03cc13f01e635dc03c85931f8901e60478e01176a01e489990e9017501e604780f31c0e064470185a3038638040968d77022e2ed48178079086e02ea03cc3fb0a5e20343b88f6508c645bc8b88c1500f202760b8809c83db1dcc407852e838738046bb84fb0a0637fc0f68c1502e201f40e187e11bf907b62818dff022e4a3c81741c3a45a065c648419181e635dc2cb8fc481e707b4703808f1c0203cc64881c31bfa07d467484ed09ce380c0c89267182a10dc4848c8d1bfd07d60f68e07011e38040798c91024e03bc1f140f3811e38045da80db23564a9c60a84631df643a4674812701de03cc6ff83f303ea07b470341f5886e05e425593b5021507b62c9815f1c12069c6fa83651bf103ce34e80db1df633a40778127011e2ed48d58c1521d24a9c07981c31bfa3804020848f091238240f6859d02be380c47785011c5e16c42db8e0b041a375a0f6d0e91c02381c2d1943d02f2052c59a810b03fe17cc3c38f8f07fa382a0e1c1ed19d203bc093808f1c02070c5da83f103ea46ac60a90e90002381c2c9859d1c1214f470141f5811e38040f68ce9024e03bc1f881c307ee44cc0fa43f188c64a9c64884691c12164c70383e387a230542a48eca87a305e48bd929883db023c70081c3079603d40f68e090b26165c2788e032106135489e8c91226624246ff83d108c6539c1f343d187ee07d625583d10ff907b66a881a51921070e21684350381023e2cc80e90b42167c7048e031c0e023c6fe83f90385070693f8c14811f166470485a11c06167c7038bb503da0f04a8a8ce9033607046bb83ff1c1616c423e808f034a23a464841ed81d2166470485a11c06167c7038dff07ea070e0e08efb19d107062808bb501de3e4c0d28179017632420c8d0811dbd04fe0118da2824711ec31040238366008c5f09013218a37d2079cbb5005a02ee8d58c148103123c28786208047008c7048193031206546488d771bf203ec18e858a804703cc701802309f614646ff803519d200bc05d83f5008a154404085308177035406680c71c0230544a38c908103008c28a83f1176a010c69c811f2015010e5da861c806b2ed4159402b81e23e4a011c0231c0200ac241926b10ae1632015c0f31c06008c700803502760fc4091813f19d2014464880c7032237e41968d39005500d61fc83f51bfa37fc1e09176805737c4017855100533e3c3c3843b0ed5008e1f88123027e03cc0158023005200d46488185032235dc0408df8806b035409f813b19d200bc0358551036648ec05c80bb0cfe118c2478035065a0eaa01acdff008a39bc13d8e0307f601c40398bb51bca34e43b68e870f561a0c0f681c30b8a375c30485b50b663b5c87a930e80570fc4091806b009200d46fc8187032235dc648808907c641a40fa802a806b03cc70183fb01aa0fc4091813f1be204ec674802f00d601c40248551065a379469c80430eda1da47c787ab0ee61e1c01a8c91030a35dc040c1b3218a407201acce90aa207040108081011230547da8d77241e00d49c182471bae0bd40f041c1817200ac13d81c087e303ec6bb81871bf20cbc5da91ac81e715440d985550ad616446fc8df124aa48fc2888d77004e007c07680f3065a06146748d751bca34e464880430b4a17048b780bb24de305406f8dff1c020fcc2c783f1086e381a2e0c483091e38046ff83f3211d169606180d50176120c70045918aaa37e42b58e09031235dc07d8e09032632440c48d770b1702240d98ecd203915ae2aa831d1bf115560c381951aee49547044551976a04dc09a8129025e380c6f88d3324ca33a211dc6490475152609e8d33192215247008599034a38222a4c071027a34cc0a58e030286052409280e1192215246ff902f24fe) (ReplayFast.packedGroup 6 0x39ea3e7c9c725d6074a3ddc9c519e6218c420886710021b4431b8239270e0e84468897f135e0d0c32e9381137e3a549bd80aa8f7319d437680ab25d6320c4bf837d13891ed612382da8f5f436c16d89548f5709c43cdc99125e626f21e7cc0b13be0f3c4f282df23d626721e7c6e90e3e0f3c7d74797924602645d24793a8e6419c73f47918b3e025a20ec2c9046a5012008c41d083e00423bfc575221d1dee827825e8eef4d4c993433585d644ac1cf874323de4c5c0388835246a0ccc83c83348eeb44ac16d4601884223ba29dc3f7041906462bd81908887054c5be41f78cc64db411481f6864b1ee491140f98156110c51f80f9148a477c521853b064a28e430088611ece4a9451b946b147503e607c8443147e477c521853b064a28e42c0922310e6218c055860181f21b4484b89e70efe3a7451a44438c02290c5c684428c0302ac1928a3901f21b44a5d88611ece28ec2b8c1530ac23b8229dc0f90ae228fc1928a3b145a0d0c37c8443171a14ea2b8ca3b01f228b41a183250df2477c29dca4301560e0c2b08e0f1c66438476d808488870b6c4f34325864a40dc521432581f2110c51f8325274a178c27d85e126fe414429d8a34864b110c51f80f90da2291426983250b0e14dc9de83db15a626543f386ef1dc61c849384443a0a228d48ec8a45088628dc29dcf491475110e51d91d9148a4fac4ca9051146a18f407c86d10aba3444393432581f20d0c8e28a2c85b71a0c15f812e81f3290407c8d11074e0c9407c8a4505b628dc2c183a71a22290c2218c0b0b1a3902221ca370b063d7c4398863147e180405542db81f2291416d8a390b020e9c6888a3b209e28d41928a431e6e3de2192d1df0ec628fc32989e705aa46f216dc58501f20e9c5228d1105b62efc2bd8a3a85b703e45228d1109a614ec16d8161285e0f6c1929159132903e607c88d9146d03e651d80f923b228e488185e10bea20244ca40f988c61c8451f84dd22062f3c2b884d30b0e110c9de909901f115c688185e1147628e42b88a351012426c4ca4571947628e42b88a3f0eea290c31b91030bc24ac47fe4775979e28fc26e86e50ad2393c5448b8d1d7a00642d682d513ce0c7493582bf218a312a389d1d702ef05dc0d48cde82c7015477141018202058a163c67f058d085610a871283a31bdc0e84709837205449e6838d0e111dce1ca8d4c8edb14fc1eb40478cb6011a3b4c1cf1f91110622088988d47370c38d86a284ef09dc09747618bc2460405547598c0a333210dc3e504351d5e315862501be39b21bcc3791d791d4e2a380768e630e94055449f857a008a1e7c4d3093e30343ee401b80360f3a23ac01b08e9134600d84d08067006c019472f8036473a1ebc01b07ad12ee00d84ba85b3006c16c42a780360a9a145c01b0515021600d80848183006c06040978036025a1d8c01b07611c6e00d8ee88e33006c5ef45ff803617fa38ac01b28351c0e00d91068597006c16542d180360b42380c01b1dd51bce00d8eb28d8f006c79a46af80362ec2050c01b01410ae600d82b88d33006c94341098036042214fc01b053d16ee00d85ba801f006c007469180362b7a344c01b1759199600d87608c33006c5d5460580362e3a2fbc01b15c917a600d924a84f3006c13c45d9803625222e7c01b1285091600d82448b8b006c4a045c1803624e22dfc01b126d152e00d854a8b67006c49a45a5803624c22c8c01b1079162e00d892a884b006c212456b80363bb203bc01b00ed155693186988aa312cc2c640f781ee3a8a2a4c85108560d945e545418346345229ec18f18e5143e32d87f089ab39845bd8e56897b1b849f344af8da20af461c41f184564892023d245107e07c200dc0470035092e26e824a891b1b9438644898b0615e45b7446b9b6e361c0c48e4084374374799821b0de619dc9cd9143285e136c2a0846a89074374799821b095e047c75982a6879b02cc1e6447d85aa27c4011447b856e256a238d24114b5112615e80aa887712f492443e393da04ba1e6d47d0b7e197420b84a308e10d6e13591910e19072e1ad81cb15590d6e54e835b150a157431e83e30c0e2a021adc3e315020f34557815908760d6c43091210fa61d7c828904f152a4d04546443b8af215d4546902515290fc6a4a855d12150f8e0e58aad130e0fc41f18aae87e32a741f88a31130e072c55685610b56479432b43f18396261c1f88857155d0fc655683e386622a720e5c1cb0ec50f3e2c98474879b261c198c5611e110b7e20d815906b60e344308e0529761f4c35890fe841b10d490241f58a42134ca1a908283a7215c05541c39ec2122a0e0c9cd25e6278a0bac99925e6273209fcdb71b3e361a00cc0190e6504be16a802280c3206c43b885e80bf11a464d40498cb60e3c16f8f2c803b0f3c085401b8092018402f801d003606fc0ae8c6e81e70fec8cb40bb81de05d47fc408f891a188203cc9a302b22632021cea513a215e44dd4035880e11242ea92208047010c0118e03026600d467440238086008c6d181351be201e4699812f19d22ed493240238b2e023c0118da0811f010c03c8d330a6e04ec6748131063a37c2011c0231b46010c03c8d33176a241467481331c0614dc03c8d332a0a04fa021c13f0086380c29b80431c06165c03c8d33011e381ca828d7701e633a40b780ba8323))) (q (q (ReplayFast.packedGroup 6 0x12342dd80df189505fe02c89b9002626dc03189bb085a1a0c0bf827b057a008ca4c824e82ff004c4db80591372018c4dd8e4f0dca02ac33e828a80c7027c31c865b00b226e4024887710261a1c2f0868d056a4f04055875b0062254c32985b90796018c1bd898f071e01644dc803112a6027c02488770eb618e440993c10156196c34682b50d0e178432985b90796018c1bd898f21c625f44398e910b8e186c21e855b0e65018e32987392212156c21f401380c626ec009806300b226e44dd837d038625f2031c0591372027c0bf826107424f144a98cad10863bf416d80630e86078c9c589b284c3027c31c898f10ae02ac9e193c082ff196c32f81d31375016631c8059136e05fc13089bb0692197c1bcce6b01550d261a4809f00b226dc31c86871082218c73f4349813e01644db86d12566254c31c85e10bc6438c4d9897d230a21a419ac813054d0986368865b0db200c4024828d211a254c43b897d131e0ddc11c91b680b3016413089bb013e012443b88130a1619ea02cc2611376196c02c89ae84c309840bf84dd2132134c68f90c284c305fc04f842d0d0626bc046909904c2168c2d380e90992104488142618762167c72e8e590a0213fc6a78e531dfe009c1f7417f8ade027c4d890e5137605fc2c389ae82ff15747fe903310361d7c36a875b10d625f495d83cb218220cc4a9409f8942128c04f872502fe26ec19a856f0b0e26c404689af0aba40d44db80330b2609844c7815f23d10cd619a84a3013e128431c872d0ab6491c2d18545136d0cd625189b1094621a44178335135e21847b39495013d0cd6251817f137614dc2c386ef213226cc2698ee3277a0f6c1cd84cf136d0a36023918482ff128c04f8639009221cc431950f0e59027e25184a11372027c4db824f02fe26ea127ce4f09ba086e04b85ac82ff128c4dc8031171a254a04fc4a31372027c4be817f03871b64018804912a621d43e0880128e617848cd81cf1f92436c4c7417f894626ec5c6895305b63af4839824f06fd027e25189b9013e26ec1be895310ae0b6a04fc4a313720df4009c01312a5016647889b0808f21844318e75008d0126023822f009202ac04f83950cb63d1479786e100b205fa04fc3951e8a012432d8f6301561cec0e180428093027c0248ea52229027e9f686e1008e218c01881b112aa1eac86d897f230a2712024c65b26120e4c7a285d7222a15bc10d848a808f027c023833500922104018865b072a4c247a2828d01564f0431b8348851b160423191eb02fd027e19a80491082196c14682a7072a027a19ac39529390a3631b8031066a15dc1a440478cb6011c146838f00922104018809f054e18dc19a94a10693255c5c689ce866b54444a942a78d0e4f043b0428d95c2263a023c0470cb64c2432d824d1ec615bc7a285d71392086e4e6821b07ca120c96340478cb606c43708046849b1cec684409f9e8a26cca5089c88093196c1ca8ae1261253044de89b10cb60e547b1856f1e8a1284245821b054d011ea0684a51e5d00c6126865b072a00c43ec87bb1cea2b847a294c102fe1e6c3d789c480630e5415f803107660cfc12680131386011c2f0904280630e5432d94c1008e004c02483950cb65304439886310ee20bc3d8863b057e1b842c0850f07fa46141db83b3006206ec0de821306921f1c3ff85ed1f1d01264398e9110ee204c78187b1013e0e5412680470bc2004c15f889b13c20124146899b066a51b4123924f0ee90cd617586eb0672348c0f1839f0d0202aa04fc09f072a011c2f082bf07660cfc821409f80260e5432d824d1ac23cbc43b8813112e1ec44398e910092266402385e1048e1a0c04f424d808e178400982bf048e196c341824d072a1ecc7a2887710e621ec3d8882f10263a443ef949327d2012425085e50772179c4cc809f86f23c9c32581cf013e0cd405545e7808e142e2f08fae877327844dc850b067e0ee40d985850ed9179632d83950f663d1443b881327d220bca49887b0fbe21cc43187b1008e17942f3824d0bc2004c15f8725106653ec01883b3037606f419f805d0a1610b400a47bb8cb61f6c3ec88631cea530c84b47b38026011c2f0824d1f5e26dc86e89d4849b0934055873d95c23c04893424d849a011c2f082bf072a2b8443d87df0a160a3619f83b2849b004c32d824d13c233948f58998849b192c0098897048e1a0c570887710e621ec3d888131d221f7c024899910920cd2023c63b057e235c41f8e7515c2011a02cc75d08c6196c39d879b2256053c5f989bd0e7a106c8504047872a016431d82bf11ae20fc73a804717d652747a286e102fe070c4c78743136505fe3cd89af040226fa02cc63b057e235c41f8e7510961f7c3d9865b01560e4c1159115051a064c7ca40138026091c16d80590bc6178436c863b057e196c79381cf02fe1eec79788770f62204c126822d23e905fe02c85e10bc60afc1bc918113060d0c1ca817e8f774604a8c4059848e0b6c2f185e12302275c1ca840280271b6431d82bf072a2faa005c04104160bdc538801300b21e1c005951683631e6c4e381d313221e6c4e386f111123dd44d781b113791ee634182bd004644bc8ca9327012e03ac2d644a7938a271c67988610f7626443dc89c70f9e1f4c253897e8f7333cc431884101564de43dc89be8fa739ac2b789bd071a) (ReplayFast.packedGroup 6 0x3602002c0051c6233d409980451c5a0fec09e81bf264e036c07080231936308401b8e23050e02d410782030642383a01bc023063a0cb46f48d39050a02d2015c005006e13ec71880451c5a0fec67a807b0056360203dc005008a38c467a81331c5a0fec01b84fb01f644fc61080c703da01ea063c69d0f7a508203dc0451c5a03440028e31026600bc1fd80031c6a00dc27d8051193601ec0d4927b1c46389418e80090a6101162cf8037000a2eec09a8107219100dea828d81000638d401b819f193500de09d8cf52a0a36040018e351776300c48791ab1fe900761018de8800b167471980031c6a14dca828d810b4238b45dd8eff027603b407e8e45000a38943c486f1121d001609d8cf5000638d42a784330aca06844108e230f0a0c7408581311c1d000e00185970006001400e8c2101a21664716401d800a000c5dd91ab0b32326c0658e2c800b38c45dd800518420acc06a8d8119ea03c40638e0f027200dc09b8e2b008a0fd49148009003a389209bc0d51b0203c400180e1018e383c09c8037027a4a3c14a8051245207fc10989251c6d00160638e0f1c6204e406a80371b02000c09e80051c56146414a929d0276009c0768cf522ee38b417384351c4a0d040049228800b031c7078e3102720fd40168045000a3e3c3c380d51b022eec8bc8135856633d2002c0d51b0201f401b80c71c1e000c09e820f042600246fa8e37000a176471640d58006541407d913f18422eec48285191c56031c7079255198238c427d85931c6616647168437066a0602063cbbb0c39014e8b9836c806f000c5dd82b30b263912014c13d234500161df8e24800736bc00280d5006e38ac0028daf018e0c947078135026e38c414a820b091e48b48ce916f027638947168c210052014c001420b806e38ac09b8e31052a36bc00280c700a204ec0144137806e38ac92a8d81080a00146d78185247e0a3c64d40379b5e04dc92a8d81006e383c0c28187247e326c711801f11ce0ebc0114037826e49546c080371b5d04de002813b1c620fd46d78045000a031c01480d593b6360401bc187006d00a667a80291c610026707820b001100a66d7802f1c1e04dc0148e0f040a37a4196889f1c4500261a48ddc800b002406a85110a3238ac6d780c7064a383c67a8e3107ea36bc09b84fb00090026004835b1eb636021adc0d519ea144471885191c560fd427d8325005500de18e8e2280130c946d780c709f6144428c8e2b008a38c41fa80d5012e308467a802f1b5e38c409b8e331f2614c400481ff0b5a0c74712803716c903565dd82b2818f035406680c71c5a30844a38c9a864b2eec1598ebb1eb601a214ac3fb064a45dc716425799ea167c7e18f9281a72eec06a80d3018e38b46fa8c9b24da48bc32a844704ae11e414a90888693383c10985b51c6d0d060228051245a38aa19ac46308ce4a9c64d4321864237a2192c3f507f238ac1e08e2485cf33648bc42dd8ace454216dc06b02264934052410f893a4a6a002c02f0a5e3e4c4068811000a1e0c7c78341021d00de20480eb006d0a9e10e82dc85330a64960428f804e48e2145cca504fb09f40cf819b189d09f663081a51a19098637484d30fba42e402a424ba40e425a0bfc325275d027e3be93dc80b31974368863700b205fca5d88690fea204c34385e10bc6027c959895882ff4acc4b040598cba1b4431b805902fe08962f090e282af1b4431b817e80b31974368863700b2055c0bfc28f0d0d055e2f185e1083619743688157015605fc8c2886918721fd415a896f0881055e32e84ae813f106c2ed83db0af211b202cc6f90c6e1a0c4c5918510d241d440982a729bd004e31c809f0026197481b815703a6089402c89e313a21b442ae91011b4a21a419a89d880b3197431c8f49139a1b4436c828d00b242344c082711325089632e863913ca27844e786d9291221dc40986870bc60a9c4eb41d382ae027c0e980430449074e125903702ae074c4f2809f04c209f4374839b1dc509f61e589c713a24aec789949484c3151481b815703a6279484189c7049f0fc44e8424b83a6055c009858d0ade0f3c4e8422580c6006c72e41d383a6027c31c804910ee204c285944083a740dc009809f049608944e2875d239a21dc4eb88130dce09f433c81d28497055c5f942258026027c3758f49137a3d243ae91cd10ee2724409867b0bc2197420b87f508da0f6c84581d3a8fa02aa0abc15709ba004c0e986e5179e440c3808097208e426487991450b3e0c74232816106b5074e009856f079a074a0abc1d302ae15bc1e6801282af40dc009809f044a093c4f086db04960f6c1f089c50a6e055a127c09f002640dc11285c30e42093c13089c30dde14dc26985230566430a130c57f079a4e3a127c73b0cba18e42f186db0da2092c86f83db07c2210c40091410a524acc0ab84a712a9092e31c85e32522209486f4225844a47b44ea89d70da20de45d9855d1391089611283790cba092c4ea84af13ad092e37686750fce0e2415e82310e3a105c32e86391eee0b9c42087d127e508964cd899910ae1b440558bb30aba264a0e1d3d72a2505fe8c0898280c7166c3c8405992ae006601889d0802710b402c89b9002626dc03189bb0dca05fc00c87330e6e187c329824b208a254c15f871f0c3a393c3728683049e137486293d7044a)) (q (ReplayFast.packedGroup 6 0x260c330820503964704605897b11e225fa102d1df13121b440f6898b129a12e48ef898903fe260c33085af0c7e2604102897b0aba4404a34872710d225fc1c488230b0a14dc114822d21920f5c4bc8edf06e10816323930b05ba22ea0ffc3c7039607fc4398863275d07fe4c081ed131651444bf85731f9e439c33480ab130207b44c583c7039640d44bd8421292209320fac031171a25320f6c73b03fe261410281f503da229400041f583fe2614952801312f60814328898912fa07d44bf910313021784404812d1306480c4bc420583fe261495280130407159c4bd41ff930207fc952897c83ff07d44bf91df13121a240e586d10aea40cc4bd866f236a1784404944f130507d67bd861f03ea1d8c4c441f5a3b2261482080ab057a40944c0858712fa1cec31b844b004625e489781ed0a7e4c9c26841ed9316072c378911b0742215c3f6867513061a0c0b982bd278a11144c441919356004c4ee418f881a1b1c19c418da19e3cea0c1c5df25de17720c0c6491fa2365c2c6417385aa008c055844908f50426084832717b104de0a9869a826b1cec0c8412d8af20b7a094c8e108e1048e095833a823b1bdc271410b87ee4a22084d1d7085503de0a5817281e7158412040ed828e20da06ac62f0ead034e269853881a30bbc01280fb067903363738cb8818f0e7c53940c5a14a114205dc1090bb2168a04ec6c90d9a1b1426982ab066d020627a8f99110101ee3d08c1c80d3054c465405f8ace0f64826864d102a186200ec01d178a46aa02dc53703e9007600e842880af12146ed875708f100de0a9815115ad00ae3c680f2803b53d4842400d82a227da005c06d29ed00260b6938280074d64375925a8003002400080c71b5d000600480011936032c71685990002000c9e74001977646ac0048c2100ae034471680011c6200140018d4119ea03bc2cc90a304ad00260008e31000a000c6a08bbb0012007485185031c56002c015800d000a33d49478b33006d002e0008e31000635042818e2b214613ec1fd83f9001500ae004801d09f6000400190a300b6326c7188d410a0638ac0028cf5024e00bc0208bbb0056383c19d8ddd032e36042c98fc324fe4a8c454842d0caa096c01188651dca083c310876b1c4a1bec7ce83bd25dd016e00284751d4500ae0008003003a428c0048005003653fc7e1401d801200740008e31000635040028cf5024e14bc79e880a803b000471880031a82001467a80ef024e0fec1fc83ff1c5a389471b80f70e3604743c787830b6a3f8c70840098012000c6a080050f0233d2004c0011c62000c6a0800519ea03bc093804109f6428c2818e2b02161e1c00492532456002e06a8e2c8013000c6a0800519ea03bc093810b0f161f8c3c387e9000238c42818e2b214613ec5dd805b0a6a1be40048daf0016383c37d820f040a101c6fa8de9090e00d412982930d29002e02d81ff0292002c71b82110bd637d407384010b32164c7128e2d251238ca005c149000635040028cf501de049c38d84071c5a24042f48c9b18420f442c98e32801306cc0008e31000635042818e2b21463e9c0c1818d091e3604711801d20b500060008daf018e000c6a0800519ea01047d38183031a063c6c08e231c6a49e42c780231c6600ac05d80011b5e000c6a081831b020024716818f1c6a3e9c1f983f71c5602047124001800635040028cf5024e00bc0208bbb029616842cb859d1c5a38d471993cf0336069c06d8d811c461a748d592a724f20a8c6108fc308c6008c6f480d1086e0004101805d1c4a0fcc1fe8e2b1c6e1a4c60b8e0f1bba0924005402b8406083c6f4831b1c1d00368d58068801336bc0018d411f4e063c9658e34800b00140048e2d001a36042cc805e801b00140048e2d000635040cd85991c69002600280031a8200246c0800d01b6065c64d401d9a0a0a8c00e802280130024006cefb00090026002805f005638cc004806f0186039c06d80e10046326c610802d086e165c0018d41008238c409683fb121238ac78283eb07ce118c006805c80bf38d40018d41034a354464d402b8006350400284eb1c6204b42778e250b2635442b38e352146326c93f807b1841002600280031a8213ec0048e250a6e38c4096802b2106499c610859f1c5a03442c98d5119de017c71a407b818a11a4677402b800635046c0802b033638d2015cd810012389429b8e3107f2000c6a0812d09f60014297802b101a30843b8807a801313b400180091c6a350404e819b1b01027600180091aa24f3a004c0031a8238c409684fb000a01040158c21005a166471683fb01a238bc2978009101a53bc3b8802300f608246c083091bb901ee03e85990b2638b4719843701a20272015c0031a822eec8d58c9b24ce3992006c211040638dc2ea8de8800b00140018d411b5e04a402080c708ea38cc0668c2119a601ec27685951c4a30a471683f7001a1e9c3fd84ab0962060c7d38463058200ac6c0407b9b5e000c6a085ad01a64b2c03d40d582463892069c0031f4d03366d780031a82499c03dc1831b0100ae8258df4800b36bc0018d41031e38d2001c02b00f600146d780031c6a06249278d80818f03340698c2080f7001400180458a6e1342015c00500061342002cbbb0566011471680031c6a00ac64d8469000900ae0158cf5177646ac06380379fea) (q (ReplayFast.packedGroup 6 0x168c96481d684170204993800b06aa1bac61285e91f5a09141058002848b006c81b8597028a13cc2da85b104ae09142e7950284af0e0c03d4081a64e002c1aa8c250bd23b7c000815f0102006c0a2801b06d21bac8398fad070e094e2da864f04e502060058355000215140df80e90102057c1b389230dd640042d1408180160d540df80e91dbe00049938c250bd2036c0a2859d02be0d9487983c906ce248c37580c319b622440408fad070e541412b8035092e094a12bc0c328760f9c129c25f08ca30d472e8d031cc21354728813319dd0936607817919c509260078cc50d5109064e08b430ac22d4a0ebc53f04bd00e601c81d7161908161718312840729ec5358a4d14c240d453e414589f2541c101814509f2168429b85450b2e21f4102815f2a0a0d94493420389f221f429b8e450b2e168412082031c69090693f8fc2828b13e42cb887d028a057c2d085372a0e081622c820517c5051627c814b037e03847e1837709f2052c43e85970a6e16840a28e63178a080c8a384f724e63f0c8428ed3218a022476a414589f2168429b859710fa05141019147040b30a414880390aea15fc5868f7515e1080e4f48ff70a4d05166818bff02de4a8c6cd40398b020a42007c145029200e4007882c8073051401c859f040500e60a28039098e080e0739484807305140a48039001e094a0a2c203043500e60a282050436181410f8038840b09241c082410e0e1aa426384c500c60812124c14501ce0922109c55b0c8a084c12680328427084c6a485450ab6131c262869f0e2a094e88884f2849b3524109854501ce0524124c6eb0e05084e2fd82128483247c92d42139a9215142ad86a9098e1314102c643202248d42b5918e8407131c26285be806715140194183803e009437b8352826b0e9c33f92fd0672031421340bd817a060c5a340bd921e2d2405e81c50cb618dc35d8acb026a1ab436f94bb168221b43a187df2712295a09acb49017a0714487813503ff0e549f041359692196c31b86bb15961b5409a827115c6038a05ec25f097219c44878b49175e33345a282b50179060e0c191df0389060e5c681ff030615b414886eb16921a0c1ca871f01c60afc3da86b500462b2c734839f20b2243c99493311e3907fe0c1856d05222d241be886f01c61ad4565418396922d1436c818306fa038c571890e83072d2409a8773121d038e071857b0b022832071ca1d0aea284a062c2a3246d01661c28000803307fc4b085670032256c1ec866f0e422b1436080e30189006600c904f12a500662b6895f08c6414481d85e1123207fc4b0808d0ace0f6427884d722fa0f4c74d8463003219d484d818312ba072402c8425288507fe00c857b03fe256c2b3856d12be45b481d85e104062574827909b12a6256446f905112a9080e81d85e11d360f6432d86d928261b4443b88751026200434386fd2386128429484d7209a116427c842505b6076c08a41ff83fe15b44af41ff8ace0f647cf89532382257436c944f12b240ec2f0801903fe1b44a3388df10ea255440084d3238507fe2b785772616254a0fac26726b9006600c856d139d07b68018182803307b44e58019139a255c0fa86d1237e41c20fac1ed139607d44e8865f0cba02ac78589b0803307b44e58957003215b40f6800102e63f941c241f583da272c018895683db159c0f68421096a41320f6c1ed23be273a0f6c9570c7e26c40f689d10cce47044e68043253d07b63238763000247941c241618dc2133484988610e5a182c308907680c305848ef806113090586023815587060002030c1ed03ea262a023c161008e15b44c4404785d626040ff898503da262c023897d0e4a05540e5816100c202ac11f8723083622444bf8559029e0dcc38c838683ff05540e591c102c105560aa898103da262c36c804712fa5224439822f00c202ac2bb841b272a3cea0b0c1ed13162604023897d12f6004c4c28f4903fd01864c0804712fa07b44c580610836199c83b8155a3d625fa030c061131226042ae897b03da262c023897d0726528443b881302aa26148df92ae82ab011c4be898103da262c1c9806113125284439886310ea20042ae897b0ab647040e586d90da24ebc397894c80c307b44c5804712fa01842ad87a50e7a2532030c1ed1316011c4be898100c23c0c86d91271299011e023856902c225fc0aa897903da011c2ad898b131251444c186611c5105860238203008e05544bc81610396260426681ed131615cc2ad8fa10ebe21e440c8805130213340f6898b0ae61b84024838f130a2944536898282c326040f6898b0ab6458c2b4898882ab05544c2816103ff477c4c4416182aa261439180470036081495c897a82ab011c2ad856913122f440f680491315011e0f6898b03fe26141098979008e262401887a51299011e0ff898503da262c32d89810c6e0584023815512fd011e4c08161008e15744bd8229896650f20b0c21312f207fc4c281ed1316196c4c086d10396413c4bd90e511e215bc4bf826102c1011e0ff898503da262c023941c842726040f692f3131507fe0ff820b9c9200020ffc1ff0ce207b44c591df131208144bd92bd0842470479191050452072c4bc80ab0db21b441c786690e7e214c3974205840a2ebc0e54205930207b44c586d91a5d07fe4a6898103da262c8ef898903fe) (ReplayFast.packedGroup 6 0xe0e81b8abe870340dc5114297a06e0e0a130c4c3097e16fa080c8a7020210aa0c4c46b076a06540d08d6c830f061c0c481950342357a0c4cda9031235ea0c3ce211afe061c6d6420b8a6e025a0e8c6ef0b0e47647bd9041204a426430f862b0a6e134ca7191c5206e0e0c612933700b24f6413a80e11f6504e681691450b59048e81b801508e6195a065d0370b0a12ec06581150b2e045486489230b7a3b7a08ac001218a04547be8c7d1aa23fb208ad16f1eb63fb2065d037041612ec06580ef803a0c52065c20b0b0a13ec06594d902f2050c0b884d303a20452065d037097645bc0288fb918de16642cb80e11bee3b6c0b78d951af2345c63683fb0196539409c80e11c8a335401780ef0a62048c4a2820f1ade35c40118269052d05be0b794e51992065c622420ba06e161425d851904b616641c0838705661c8c5e18ba5178205c40a9815122de3e5c56140d780a2035c6ca8cd51af200bc099820a82f3098466a817917f505c65d2817117050e1e288851509e50e0612d813d178a0acc765908486ff3d6c12dc16b04b50df626986e906f10dee24b8513081d0de63bc809e80b340dc02c4155a06e05521b3d1ad26550d7e11687ee846f3a9c3a041f18c8207c200cc01912a1015e02b823686b7502c512406590c201921a9d037070d0d462d78661104507b674d83d503d90d3625c8fb128c23f6a14fc29f29e6410a05dc5a90b4642f4311814b01750d26294821a817b16042bd80bc868317842f194b101f10cee2448b2b0af62cfa19ac9cd1ffa2782193d05b00390c962b0815320623b82190d2d5043508a62b3822886370e5c1f080b3193d0c66a82833c86273094005860886230c446d98dd08623069c0ca8d2880cb1cac39686b10d66184c032835e861b3d145708b5d28a22c9a184c6d10e3a1834426924685e7157430342e78ac23f32169c1590aea0b4c43092470c260b9a177d1bf10110b9e30887d485bf0e3416984cd278e218498f42dda25201c4427428b98aa0a2c2a08c6a85b70b94159831085ab066c0cf8c52858f0f0c66e42c5a4fa451c3269256858314340e842af81662b1a151c5610c0d06de2b081b68537134414ac4b90b190a4e00d8f7e851f0a1c941422384460c32143c34b069a01da142d1ab18dd074e1ca82851a12074c1a789e3071206cc19f884926b644ac14389e512c24a9c368909710da1f7c1dd82b5057e536c4ef41d387123424142839526b244ac0a481b3067e0d440e98249050e4a9c1478f19001e039c2a5428f80c2277c00989ad0ada279436a94bb10da1f7c1dd82b51e36159c7fb4287829219fc9938edb01b63c6a124c6050de618644ef80131359074e11f8edb01d205249938edb0492038406d89df055e145c314867f09d2074c4dd89ad08ba006c2324285872202aa13ec2a9050602aa09fcd1b027d099e1fc843884b70acc792425387da426412f424d81a6027a108c2d11fa9000e0a480028103052487a8080841b17ec41640738422066c0398c2d0b3230d2039c20d1866052c61782110336065c0a18bd717ca4b143c587e3186a04f40a5812500e60fec29784fb12022ef2108c13d17dd083609e8bef0336083205acfa3016a453a106c01b186902d68fb829b0c9247fa04fd037022a06fc612800b0bd2000c99380e901b6008c126820d24d233ac0008e17192e306400d859d1fd60e1c4898e1d1c32091c709846907f60a1c04f80b5086a08441048e151c3e16d46ec420d849a008c106825300360004489908684a73f0c48983a923c5083606d825b004600041c1891306d208341d48ca6841b00041c3802301d208341d48e3a841b008c10780db00a203a423483a919f204c410691e307f6167471e420d805a030c79f820d08aa094c71c425b8046000448983a9184d093606d925d049a096c0cf8c7900364214130c17102de2f9212dcc4502da2f5a126c023041e03a4a4f80db00a2030c66a8c6d17f600bc0988179000242141c183870036167411c8c791b2a11a41fd8f3f041a0b141298d88822b309408a802700aa3b7c0df80e901b6030c00585e900064c9c1268051004637dc68b8d7918da2fec095820f034a00b46cd801b0b2e36646ca843707f63eac717805d252a363a126c055049a095e0cf819b18b10936126819704ae006c65d425780aa0c540b88bd6849b01541268d5502e22fba126c01b1ab1091613e81a703520684623420b841e38ba0f9c6f722ae0cda0ebcc69034a344a0e2d099204a3d42094c24d1be502063758f6b00074c9c612800b037e0d542f480e90492020410581d70b3a000c0e286eb184a215c87991190e964a947279099063a187c3158383200e0fb413a8d7303e604a20e2c0db01d209140aa86eb0b3a036c07481c504ce091438f82572002096c13042678d9a0c62130cd111fe5096e98d8b8d20d5095e06d8c25063a0c6c1d382570e6a0dfc16382f284af187c8aa4245a3d6071663c82490dd630940e2825f058a125c122872305d617c4810424584920714162825f0dd6055438f82ab048a19fc1d38fb8848b30942f884268007075c105800b06aa1bac0df80e901b6000c5e4824483af082c04081bf01d2036c612800b0bd20d5499381d7000633c4122c6270c5a1c84724849b04be2ee20ebcbe303ae095c99c8be30492168c662853f058a07120ebce4f0e66))))) (q (q (q (ReplayFast.packedGroup 6 0x73c05082ff020e46ba087c3f91d3a093c4d6410da1c6466c3b480608217159c39740d781022b041c18ab701ae2af4079898c81af035c55d810b18160a42085c08115820e0c35f898c81af02045608383156e020c4c640c985d20e62040c6f10706032455d8081157a1b447ba8ab3156e0b9c4c640c98de20e0c7bf801b01922ada040c0810d122aea040c38309ba236455b86e50e22440c1138081208e006c064cab91319020634180f9057a008ca4c92cf0b66086a02ed09526024a6a027c02d13a100e6605821b052a169a016c039005a025c02780390196169a027c039005a025c1e0804f0ac62c3410d85510b4d013e01c802d012e06e46e6402d8a8a2db429481b9007200040168ba9143a013c8628d6d0a0a0ddc55083431b4e0c7c18e8cd7089a1224792404f97520f046db838d07222b7453583770e860d645508b6316d21b6c0f54039878201740058c25007216740a580070d32165c0df8fc302f2036c0af950506ca3b542b18bff0ef62c3201cc05d169202045b686dd07821b4461281b30072035c2f0810b14d6032450e93af096e21a4433886110da20bc4008eb90f321f7ca3986ff15420cfc02782b505960edc09e814307123bcc84a85b523c1013e0d9804f0752008a027c673021a2354895804f202a2d8c0a781e3015e172c27f81ae821b2b7404c88388193042c535805d169202045b6803901ae178434186dd07821b440d9892f1266091c164810d10ce218443688010f321f7c37e94730dfe14ac2968aa1068a4d6c56e8099071a0edc3d680c9035e14040d5410d81022db41e09135147a156c58684c107b21d34140410b80ba2d240408b6d0072035c2f086dd07821b440d98361143a19240859135147a156c5868e9d07b2027c0a184f882170f04368886710c221b44008eb90fbe51cc37f93fb26ae2a8419f8add056a0ddc9a182392226499c13a40d787821b440d980d710c221b475c87df021629ac1c8836127f63a2450e8add04e22a82085c0d710d20f0481d940725362c341e581cf0ac609443e48a1c81af0f0451e9226807301745a4808116da1b741e086d1036624bc499845116d252ec434886710da20bc40087df0a3a29ac01c918116c619642f1938b088a05a49c084fd02ae4e6437e4039807228741e08b6d0da2178418994730dfe39bc2e9874315420cfc0af809905c643040ef8ba50d9e139c84a40818dd61514037c0810e21017602e84d3019601bca8981bf01b616f4758892318ea02645968ba3170a11a45d0406f8196034a02ec0cb049900b60dc83c1048e000402c8ba906a600b45b686d106c229ac895839f1b6e01740378fed1eb63df2037d1ab011231f4088815c80bb2ea404b801b010a0b046e881a71a5100b6123800100b200b41a94039848e2da415f9329004500b6123802d16d20afc0118545053e086a016c72305ca22442a2829b0435001e77d806f0a8a165c27584ed01b6039c07080e9018601b40028c29060e04ec27584ed08b2008c02880d7041e0ea4003802d0072094c23283af15ea2bcc201808d15f100e60e28038805b30d46ac8e511cba00b409583f71f3a22bc02e83bd1cae118c93740078046083c27584ed0d0602ec6dd86a704be394472e8e6307ee048c1a380070ffa042a06bce1d1a6e069464b40a79b3635640cb8cba807300e424140879c8a3c940bc8263228e03849368023048e09a4136825d014e0144043814501ae2f146cc8d01196e378499980f101920824204810d0296102c2f4923503aa386c3d18131257d04366808bc51cbe04341fd83f51cb639540878eee81af05e479280e1014e007c0a28e45228e09b4131802324da122c15c85970b323bfc7b48cfd26663b6c0b7808f1a2e035c5668d9488130bd417b80031c350ae60bc8f2501c2029c00f8e45228e09a493681450572102c34c919b0be61684232849708da4cac18a42b982f23c940708e45228e09b47b49333231e3db40a280a7003e008413485a309e6102477f82b923361c042e8448b891614dc864448b891604ec93694e518dd127668b81a518d9122e29b80cb0916169c07480f721061024005807682e305e41598171178905e60bc9084825f11ac097449b8a8a209c279448f834a14f2246c23f215500fe01f9064829b104c0a680768917032c2d14335a06e0cd219dd037067500ce81b8032840740dc1014241a06e09020c8d0370321122681b84ba890f40dc7a140c1a06e03020b3d03702cd048681b8120890b40dc3b74067a06e019a241d0370ea911ee81b8fd688f340dc8b64475a06e452a239d0371b1911c681b8cd086df40dc1b74015a06e0052236d0372a110dc681b837088d740dc4f7445da06e2d32228d037201d111e81b893a870b40dc1c24441a06e29a221fd037146510f681b8ac8887340dc4f04437a06e2d5a21ad03715d5109e81b89ce884340dc4af4417a06e2712208d0371335103e81b89d6881b40dc4dc4407a06e26aa202d03713b9100681b8b6a87fb40dc55443f9a06e27921f9d03714f10fbe81b8b8087db40dc52a43e7a06e29f21f2d03716f10f5e81b8b5287ab40dc59b43d3a06e29d21e8d037167d0f3e81b8b18879b40dc5bf43c3a06e2b9a1e0d03716dd0efe81b8b66877740dc5b943b9a06e24fa1dad03715610ece81b8a9e875f40dc57b439ba06e2c421c3d037150d) (ReplayFast.packedGroup 6 0x15842b1802d13fa00341ca8a0d1ef221dc439882f10c60f6481d864d209e17845028bf7142a497c6548a19080643ea0d8c1b51e122862006c4d302ae1bdc2de8eb102ea248c009800d173905d60ba8384831f14444934175a1720d4a0b2c561026d058e7928ecb02f1058602583a100b104760dd81190359043e17194e52226042ea72847481af354c16a81d680ff17ec38740798ae60582002c0790026001403f840d084e035c02584cd29aa1cc203fd2a500f3004c1fc800525e6109a009c01300e3247c0aa405d89ba01fa009c005021601c497989b1000a01e4038838f08061cec166805900260b243398071000a160c9fe814f00f21b64476887510020e3c972830905c2018439d810b0da2077c02e841d22de5394794919918dd01c6000829700e20b8c087815f01322e94237410f80e2001403c810b13761b440d882df13a1042e00980590216215c027811d021e26b208ec7972351042e03c8059002600141c784030216043632482c91fa1042e39d82cc80f300140e0807190ae004e00280ab0026043403891d9204a195c4db863700f101c6009810b213201643788f7f00e20552086c013021601640008297023a04340d84071a1c643043908e8505ae01c437882e324e6063a08ec1df21c64264327872103a247642688dcb1e220472086c0590026001408590990156476c000838b1e0e008c15e89cb099a0b4a085c013000a02ac1c582310ade16242c381b1021a1b4408584cb136a07544e5410b8026161c0d88005015608c41c5856f0b12043436e804b0e92016428f810b0bc217f42ff843b00c2077c14385f8821b26dc0ea89cc82170164871815481af06c4022c1d10b0e011203cc44b1399004e02c810d015605d400286d907163f641ae8873000a059431e8079000a0e2c02c889d1d3a0182002c005002601fe87a815480271514002c1550216263c208807f132e266436894bb10c239d400281b10eba2674434882f2866265484c801b0002023400991bb01ad0016208807f132e2664368810b2976218473a801301ae263c4c985790a6e519c2b384d3133a432448886ef0b0e058c181800480ff01fc085d2a5133a264c4cc86d908221b442bd930d02fe21d479b894f1002042c06b407f88222664368898f00fe267436c94030b0621d440089931e92035c0bf810b129d01fe4c786830822266436891d900fe06c44c69455132501fe03f92a5131d01fe4cb84c10c8e016490e80ab0cde1b048ec8f890e42118c811800108c6016412381b10e4210b412a848708464bbc0af80b3195e31b46588bd707ba01fc7c640a3814601da0adc3d922760284278403b905e204c9c5933d03c60ad401d413792ae10842ae8018825b0e840254117848e045634183e2815f270c08b8115025a02bc32b412d822e1a0c0ad8b210af22d1208bc11702b62c84096813716b104b602583a115a2045c32b815b164210dc0968b4482b7195c0ad92a516b1056e21b80831689045e0578b59022e023c5908137886e1af45a2411794ba02bc5ac8437222a3c845a240af886e215c52e91db0b122c845a28561026d023e04780af0ade1d4408ac0bd16b102be04780af16b210dc08a82910ac62d1476e8442822b193430040af8746012a047cad1011e2d642c48ad1011e39ac5ac408f8e7602f474784368097215ca04804b042e1f2c46788e5015e07ac5a18a6516ba0f8405992df232604548a285990412023a08ac11504d60c8208accaf1b8220a482d8430815f012c10b88e5164d012e10b87cb119e239402586f10e9e006c0ad80af07aa04544da40af816602bc1dd89d30ac2045a0adc3d3015604562b08153064e3b546cc9505022902be05980af0482270408bc327196d02be05986e307c2399c40381e3022e2212025c8e5119e1f2c10b824d049e294c58f8ac7085e0e5c0ac82511c82361c057801b02b638fc2ae8af3237e390ca7682830096089c7f6424f91ca233c3e58217049a106c12780f914b61dfc40f875f13ea21ac890424f91ca233c3e58217049a19ac0598251132a2b3c127855d05de035a128c39702b2329c82d8d86849b0f541eb83d307760f0c20d8557204e1dfa047c61f15ae2994593824d072e02cc04788651946328464e8433160d093e07c8995055e2b1c47e8ace849b2b5c5a18a65164e0c6c5ae404b81ce233c39086f11f6e44bc96792730b22012a113c22702be233c09d91930036089c15a88e5225e48f48e28297114e26d405589cb11f6265a113c6f11f6e090c89786f10f96233c175911922520cf210bc8cf011a239409c8217027e3fb40af88cf13b61bc43e582dd117d085e467808d04121bc447281390e42057c1558fb884131bc43e588cf04860bac18c911883d7006c8c941398272451404b41d5899a4d9a0e2cdcd290638fa0d5d0a706ca32620b7c217089905a6246905b06e9045608a813e82af0d4c000412b873e02aa087c3f90c7a1574303899d13c61b44a2c91eb138d04361fc810d00c23a7413889ad133a18f417989d0821b043c4e384d313c60fe417a810d0bc2274482889ad0c7a15743c9860702561c8c4ce412b8dae1b3c091c2eb02a904361fc84d3207626b473f88670f820434758899c821f27441fc810f00c2278c09185e120760fc44d6412386860fe436e86d128e61e4c42a89ad0f7e0f6474d85672276)) (q (ReplayFast.packedGroup 6 0x28e5a1811901460d3c5e78b690022272c7bc887310c60292051c0110cae1b44051411980222d0c54d86d50147028c4308e7502322b5c096811a81470044394863d0145046675c8e750022046408dcf7916d104661ab801100960e9453293fb00250396008886313960296012921a8147009458340a181663b0c0c18cb4808f0e541864025804a011c2b38e9b03b202848d74047804a03948288e9b207608841ec856710fa13e42a285471f1618641e24025a09e40ec01280470826159c0ad40479d3600940ec903b04420f642b380a109e2051c0518690804b3a6c81d822101ca00948288ded0ace3a6c81d822107b21824023917d028e3042023c5671d3640ec11081e100420f640f683c51fbe130c052402581ca414474d903b0442011c928871903c200948308bcf2645011e38c903b213641442f08011008e285c50f8a071422059427240478232039481d909b20a21784008811b15262a6c5518a8b09ca1584023411b802218fc74d903b044203940f0802500221b5484d80e520a240ec2f0811b105621cc8308bcf023a2d5446e8b4a823b004408e8b3923122cba08ecbf70eba2dd208dc6d523e1046684d80e520a240ec2f080110232265453f8acf13f22b1c5fb86d50495046684d810701ca414481d85e11d36073c0088717023218fc116811b15262a6c5518a8b0b5e198c5fb841b1d3d046e31f81071d36073c36a82e10f89046600889f3143e281c50886d505c20bf43e18bf681cb159c02fce9b03b640ec11083d90c9a017c8d784f909ae104c212904d08be03943a9405f9d36076c0888113084a017a008c0110dee0464171921507860efc08d92f30799046e022801082330044022811b07fa195c08c83cd1a96101208dc0110a7e43d420280cb06fa134208cc3bf023215e41ea4119877e04642bd83cc82334094008c119077e004409683cc8023101408d80110ab6157c1cd80678966310a008c3950022053c1eb8c0111f20f4c3a18066823700440a783d707aa046c1e6857d23060efa08dc12d0233057c008c3d700220f34378812d00960f0c1d28f7507a60f542bf8405016306e43e6403f90ae1bc417191c521ea0d3c19c84e1089d00461eb8581077e090411383d70dc2085c058801107b639bc12683d303c6445c08c88168023085c12083d7007e21cc1178f3b0832004408cc4190736105430d82270cee0f5c0ef8217286e1cec08c83a704123ce42354119a25607ec1e18b9b06be46a41c0403f83be44341eb4011848e0f5c26686e10a0e142408c811b0b86077c10b9437044e118c22383b9073612cc6c984a90ffa1fe43d4803f00223cec3af8879222e1d141e981ef0c2e44ac0e3885d0785004622383b90c3600440f281c707a621740ea403f87f61b8401f9167035a06343cf8615205502c61df8217048e0f5c266822708c6077c370844707720eec0338a5111f221dc43988790ab620bc117879d1e76047420c839b096602c428388450b9a081c1ff81ad1b1636443268864835b00fc8b381ae81630efc10b83d703be0eec5288873045e3cec20c839b083e233443b882f035a02c48df8858835b0f5c8958233078502c61eb83df03be294443c879d088e0f4c0f381e9035a3a3405881bd035d06b60ef81ad03721012126c67722b9091e0ef83d70dc2200c402822f10ea445c3a283d30c2a44ac79d8159078509060ef83d704820f0c0ac943720510906175912b04820dd2113c22707a909061e982390a4a0e020efc73b071e077a119d3690809089e1eb86670afa1b841ca874510e608bc11383c304661dfc1df423388360efa113c66707ae15f437083950e8a21e43ce912b07a6101445983be843f006c63e421782a61012042c0850905085636c86e1015d083617b8c8084130f4c73c83d6840b176c9d5858c831f1bdc2d4818f043507ae27d94ab0b91077e0ef81d5a2560f0a06ecde7042a425201bc15302a200dc242850500d22b2c06e899483831b5494f91f30dbe1d0c4ea413f9fda495409f41a39c8232ec0d18d5882c706840d48c6c829b304c95090ca800f00042a280070b3a052c005830706aa0ddc002950702be05e20a2c04b07420012003c1eb000e087c0a58355060a0002003c53703d6001c0a28317063e16742d0814b264e3b6c9ac8059040a03841ab8723073e0d94687878902f207520a2c14501ce150c2fb4145828a0d2c0ab4145809607ac00385970b42052c1aa8205028a1aa4351814d04f211cc06d81c12a0a097c00385970b3a08245ff8bfc828b07ac0a5835505c6001c2cb859d0b4208240b194fd037e541c491814509be1e247788c8d06460b5c24b846505060aa46098a528413012c2cb81d3121e39020f5c34f02ad077e1e6839307a5075e313862f29d1075648d80228383039c06d8dba80cb2a9c03241bba0aa3f4425c8591103a086a0dac6f706f1060e0d98084801f1c2c0074161a2560012071c31107d1013606d804c80331bdc67384db01f6060c85c8926801b06d40b080e312c2038c1ca800d037600642bd863d0aba0fc479b90ef015e3d141e38a0e8377003407180190af643941f88a10836b038c4ab41b19aaa398c0cd8d9881c705840da800d01c606c40278a13099a054c2a9875f10d646e489a8a25041a28a20d8c395224608cc0d8875f11b6283450b8f79238221cc1859462836b) (ReplayFast.packedGroup 6 0xbac11c837504e21c8c02a80fb22523d6c048913d021207b414340a5811e063c175823906ea029492780c10b4d0296071808f803209ec0c7827126b2002c04f813d023500ee138823905d60dd400c803b025a063c047827b014a4d6400595050237090c5f340a5811e06e43348215118639dc15a833f004a0bfc1d6408f85d609ec0b4808f0196228a01dc2eb0032063c138803b011e06e41c88db6811f1bdc9ac809f023e0cda01dc019025a023c1e883910075023e00c818f025a09c41c8803b167a2c9454793750fb608bc2b8804e80770bac13d81690166329a00cc03b031e09c400c808f087e0fcc6a5857b0881023e0c7803b06620064138839514ce4f8c517401984e21d0c052811b0032080ca5d88611cea18dc1ca8f4715c2100c5984019831e0294198827102361d0c13f81ff05d608e41ba867f0e4607641648019004a023a0ecc18f014a0cc4138811b0e8615bc13f84ad042e0762052c743031e0bac11c8375029e04b413880a50ade032c22e82330766352c20042338ade0bfc0dc8395261a08dc43c82b50f3a3d54a1d40a5831e09c40528203020f0ecc3b98400814b15ec047c3951c8100ee0c7812d04e200b40528107011e0ed41f78343037200ec19d8dd126b23872101c723059500ee09683ef04e20ed436983430e860f9439191a90cfe0f3c16593810c7200ec42d408f831e04b4016823904e2046c2b0872b10c23d9c2b882eb06ea053c86b808f23d62c92047c18f025a00b4138811b0ac21cac4308f670ae2219c40087430e4647ac54b808f169e0d0c36d93810dfe0b242f082c2820f0f9c53d81070ac21cac4308f670ae247ac53040a58472063c065812d05fe15bc01682eb06ea053c1388723040602943a191a904660ed41f283ef079e0d0c36993811062110a119c11b0c6e22ac1928290814b0f9c53d8a61020e0292101c239031e032c09682ff0ade1c8c10b81fb03b2080a0e0c65b0c6e07020c7c18f04e6006c09682eb04720dd474b82710e4608cc76f93590b2e095604e84f284673fb409f80fb04360244119858d13b6120412a83aa84673fb437b85151879063e139801b05d608e41ba812d04e2022494582330b1a4a9c0c7423384e608e4391864f0925085e175823906ea44f400d8723035a085c249823284e70bac11c8375079204b4138827326b20b74044802906660bb414c890f210d0b76139800b04e24d64175823906ea47bc09682dd29d6541413e83130086421a189d431287607f216ec3370dee243c0d1427391460bac11c83750112057407d80e2846718a40d68723235608e480d8ea905ba09cc2da8232842f08e43918287042e05a2141c5430a8e0a0a188c06d190e072a186c76521f905de0bb8a76832b02040ca81a918910c2e739811c861304f404f4307833e069468543059c82067465d43038296027a17fc0cb0b190bf6018842085f70d0c3e0880105f61ae473e42f784f61ee216dc2bf05b6008a13cc5611789070e8fc83d904f106ee34181c2802306ec00842f38bf6004201bc683006d003e007801085e34dcc008403980720042149c29300210436086801080ff01fc008412f8d0604ba161c2c300210bbe3418ec485d31a0c99b42778d0609da173c68306250b861a68010817702ec00842138426004214ac295002107d60fa801085bf0f1c0084211842200420c0c18100210a9e34182a685bb2b1400841738d0605ca0c8c68303210b6e341932885b3501400842d78eb2004216ac68308f90b4e8e0801085a3302c00842cf8a3e0042166c68327ad0b2e1ac801085930cac00841678d06059a090c68302410ae634182f0855f418c00842a98d4e004211dc23b00210a8e6668010853f370c008429b88c2004214bcbf900210a3e85e8010850f3d3c008428385a20042140cfd5002109e67cf801084eb1a0ca3c426d8d064c92135cfe9002109a65d7801084c71abc008425d8d160042129c6831e3d0946a488010849f1a0c16b424d8d0627c2125cb710021091e336801084831f2400842338d4a0042116c665002108a68ec8010844f22ec00842219d5e004210bd2f5002108269768010840f4b9c00841fba57a00420f7c697002107b6341912e83d31a0c8ca41e79f6200420f2c68308d5078e7f7801083bf3f4400841d99e5200420eacf7f0021072e3418608838f17bc00841bd8bea00420dbc673002106d63388010835f19bc00841ad8c9200420c6c6430021060e3418e6882fb1304008417b897200420b2c4c70021056e1678010828f1a84008411d8d52004208dc6d10daa072a083c6d30da210fa072d1eb025a0094535857b0aea2982064c3a1017b0bac1b740a58c6e0c92051c2e3051d02060d3848e80cb1c8c16d404789ae0322012c73b0179004e37b82d8802300440528013008e054c0088561014602940728065002218f4012808081cb011c008856101460294303872d10c23d9c2b88045159d028e05280e5008e004457489df01460a8a052c0e5008e004409680a513be218443581b90ac2054c7b387950ae206dc0bd817d16aa2ce408384d3019614dc114835b2192082c00083770369028e07280110c7a028a072c04700220cc407241198aba448c3af8fa081cb011c2bd8011004a269c79b800523d63de44e040a5808e004460480a3804a2c4a023c0a301ca21cc022804716d1))) (q (q (ReplayFast.packedGroup 6 0x2c05a85290b4638740118d031ab206c402b820f019e026c1338de30b6e394201ec01700ce013c8d580db037e01cc01f94fd29ea00f403180231a0603c470e820f019e39749298d02807f00fc033800b184a013c73085a1000e152c29f85a501b6010438282ab014d010665f8208807f3984033814b037e036c00b804f060a029c040807500220d4c71a4017802e366a00cc06729ea013c8d5802b003205e402f402b80ce036c0df814b0b4653d4014804f23560744290847f02f2010a00cc90f012a007200bc067184a002c00c813d0bd24c9c5c48029009e0acc63680511b263354011808517f606a4234802f1b0e0c741968d791ae234e409880170a7635bc2da8d888033006424e40218de2075200cc0670042167403180190016013c8d580db29ea53f405a81bf024a36540118d1717f635e46c98cd50a0201046f7820f00550086010801900ce002c612803f01b6300c045890f0086028ca2880c48117019c06d81bf1806007407b8094807f0084171804f01ae022c01f846f21320256012877b01a1022e171804f08de243c02fcd27000900fe06b802105c6013c033846f004a017c06886f1007e215c95281d505ce0ba40dd8e988043013c0aa801f00420044375806724b644ac04581a51a2d022e37c8067188e30ec04580d704260ba407282bd18b9022e09380630b3a319463383fb0a0214ca010c353060e317a00fc15505d644ac064801900ce002c02780db29fa451405c8021003e022c1b98353002208ec37580e506720314a2885c50caa0094241890f01a216aa00cc019017a055200cc067003253f406d81bf029607cc19994f50096013c1719113212a037477981c922560a943628385020a09642c5825e810b364c1858022809f02ec5d18097012a1c8436586c30e46019c612800b010a01ac7c8813d0292097c2418025026a013c0318278810b1c8c0aa86c9264e06fc06d8085170a06945c940bb812a1c8c39080670132054c0a88bc70e4600942c18f911586544c0df80db18e9025e0338097177e2e8c0ce8199171600a45cb409780ce025c0d0819f03362e540148b86812f019c5cf81a703522e4c0148b84812b1c8c00240679ad213440338c5b214e01d40aa854500d901d60a08074810305040aa807585820cbc939406d8022055a033c06705661132033c06700da025c864406d8a6e019e226807500ce05548d58081233e061c2488329063a01841b986250c560a8411c90ab1cda4a94036890f03c22fd2040c15506a600441d885a880eb019c0aa919d00ea1edc091837300ae187c80c8ed106a5019e04080670b4d01de15f813680cf02048d58851000a0b9403b836722561bd4197823d00ce0dd203bc0812356151c2a1807701be16a203bc851000a4d0c3a3813705620b9403b821d04ca0adc0954081889a025c1b3832f0311009e77f80ff238a009ca82813d2a2600a461280810e464d0c778927106e20fac31586310932097c2c6808f860a366a040c13d037e038401493271dfe03fca82813b000a0214040859302e102168e29271065a075a040c0e118f2058c7f940678c5618c403390aa80eb18ac318848d047e019e06a8494806b06540408c4f0326347200cc24505150056186818a8023006401d801100320e7c096827104721c8c00a80610156010c01a91ab1a0a451481680230436112429482d9053604740e785e100ce445443a8075136e1b4c17d407580ea10e44e68f49135101d6369876680cf278c1fc89ad0c7a01d201ac12d002a00641cf80ab04e200440218061006a01568f5858c806b32ec6cd80b3030a26ec92c89b6802b004400c839f025a09c439182ff002a00d404f813d014e034c12f40358e4609c40968019073e004400a82ff214e01547498019025a004417f872304e20e7c00a90a704be082c12d4015a356451405f8fd2802300641cf812d04e200442b78585003600d40338389010a025400a80bb00c202ac23d82ad0892023c32f850f057612841a440bb8176034601685610abe0f3a05dc403020e157c3b98386812b37340dc80610156023c88a887310c6232420b84271bf6101a042c2e90046112404f814300d6021c8ba83651f8500d6008801b04e208e439181ad047606d40fd817b092602549ac8c250b2e08440f18143027a4ccc0428315002a05e401a8d371af2065c64b4095835a05ec0ef8283043502160ae8ed301ea13ca01ac34300c1004613882eb00320e7c04282390e460a1c0bd81b5035a077c0f180bb028e00440ad915b092e0a0c4928097027a034c17080350129021600c839f010a02ac06882e9093d034600c803b09a2034400c8723089a0cbc105836681a313442948019073e0214055865f025a0e241388061011e16a4259816f01a2355c15d801481a314dc927408580320e7c13880850966018c06884d102de0dfc35540d1aa2a00ec043408580320e7c17582710e4602149ac809f05d201ac09e8001218a030417386f50cee50c432783391cda00d424b40c1997e3a640cd8d5a810b0064096872309a216a427580c1010a0dec8d5803b1fa5030674980a5a18a0002047c9e31f960fe201dc3650001006601d801904f60bac11c8375011e029437b94510b0a0344319815c814b023c0c782eb04720dd439180a509120304084cfed235644f407a8c7c818300ec00c827b031e) (ReplayFast.packedGroup 6 0x14096802107f20bf411c8025082e01241758375009e1bac43b882f072a196c72181eb0be2103a012c005025a00841fc804910ee204c781804f05fa0e7c05582bd00460094745868f0c2618d423d84a127260774206825307b24f22012c005004204b41fc804f0dd60bac17e87230bc21b3c18084df0e190086002800100420d94012837702c205ca012c005000200841b28035225602ac2a282f6804300141758005025a0094028802100c200d41b791850a8a21a417b882f01561bac3a18fad13b2178432c81ea8043013400290a902e601d4010823f057e0dd40118183225201147f64051809a00140968025138d013e17e8011000901368f5800480971cf4206817f136d011689e80f5057100fe631811c807316542cc801b008a00e402580450b2a4ab4491801b007e0acc279403f807e166402592cb1fda43147df404b808a0984021815f025a4b2c01f804b0472248c15a804f009a0b3424084771da1013e8b5821904de431413e404d8de609240c88025804a0002025c0450b2a011e87a8156808b010c01f815f0022011403b815f002e05ec02a4045a596166400d80a5038900fe9658599003601140af8047002200fc0e240478b2a166400d80470073005c01c404782be011496585950b32006c01180eb03d20e7c0e24045804601140af80eb04261654023839f03d1011e49192cb0b2a16647f686eb05110116491804501ea0acc0489173008e07bc011404782be004496585991fda008c862836b04da088c01a4045808e012c021815f002212842b7814f23de011401180eb009a01840088137009e27441fc9187229a26b2027c01108f2143c36c84390382045a026c2e3054d011e0af801106d6011401180eb054e00d2022c5950036005c864829480870294020c9232596166402082b31fd901062ca845b0b32087a01fc471000100f60d18ffb194e06946a3403580da0552018c1b904f600440aa81cd00620bfc086803500d212140a8809906824e9201ac10d0022057c00d8155046a35b45d28c250b3246a40438143022206fc993858b06223a62018c011005900be065802d82be0022012c00500620a3403083770019008616d800c803300640108857002e04b4002815103724a9488e82e9004600940b34021802e04b400281b9254a0064025843d10ae03e415e80b3004634141748c7e8033005c09681550096215c17191c50de24a9400281b9005a0164000863707121c8400c815f248e0024434886d0b0e006c22b882f0fbe0084015813928ca4b8c5bb8a570b32009c18a833f2866011c2b1810b0672298c5248bd303f21092016c017025a0172012c12d004a05640aa812d0e42057c0048045011a001400d802b0b32364c0168c6d08ce363c3108f0509f24bbc08993271d3100b639091ab01b605e408981be8057096c1428428804b04b442b83ed02424d7c0024019825a006456c800502be00242b78589165202c442b8a66803300640968021800a057c55c801b0011006642b83f3025a10d411882bd0e1210e200bc229035e1c8409686f10042215c14980170b3200ac00c94ff004900ae39081af025a1bc40108293002e002c0a1932705ad00962cc800502be0064a778181070a01ea00cc15505c642541878385190a0a0200bc15505c600140af80170b2a391c4288101070a121c14040178b5a05940be824b0851005601a80148013019c00b803d0336068400480291a8e005c01e819b00ce002c009801900c6002402791ab005253d406d81bf00e62fa42ce8c25016a017c060802500860134a2881ca8013005c01e819b033e31640158067009e3bfc00480fd01fe1bac367402b802e00f40cd819f18b2019c00c859d001243d400fd1eb02a90026033813d037e030c612800b0bd24c9c02782b3003216740318017007a06840cd819f005a014465380d9196631140118bd705ea0c741fd802f0266002464b8787041e3e3a00cc0670016309400b803d0336067c0278019003e095c5c485a30a7e0b04016401f8032004c01e801700ce002c612819b033e009404685a31712316200cc0190079004e015801f00ce005c01e819b033e013c009803f264e544c15485a3004a0b0462c40138056005c01e819b033e019c0099327007f04f462c40138056005c01e81a1033e329c0338c250016018c154829f051e1674015801f002e00f40cd819f009e0a8c0db83a718b204f418e802724e201942f484d903b6024c009402b80ce002c01e802b009602d41548063003100ae00b803f00ce036c0df814b0052148402791ab00e653d4005803d0342066c0158d471992018c05a816d053e010c0c6829c807f005c012803c803f005c01e803f002e00f40cd819f009e019c0168029003d00fe10382d1004900b60aa800b26b200441a98c4d233e324c159830903c230fc1068060804b243c0128153005900f6033803d027a013c1598c25001617a463c8067007e00f409e93270082008c02b831d0a520cbc89580ab056e01d4388801080eb00342104057800a019c01e804f0566309409e800b0bd231e2020c03d009e0acc020808f235631e2020ce4100ce012c01e813d264e005c0ce81d30052323c1d48c94807b00f400b8d590332390201ec0a700ce013c8d594f518f2019c00580b5007a005c033804f2356036c0df807300fa00fca7e94f51986)) (q (ReplayFast.packedGroup 6 0x40c07a81750855003600386eb0012057c491800d001e03b400980430435003e003800902be126c2a4400d8012248c159800d0b52495410d400d8012057c0008039265a0042004c00700020024065801b001a16642ca801521ea44ac1a9926b001e229a00bc00103ca093404189ea802b00041c2887f114e48bc007c13b199d00360068033000d0036004801b000e00042cb90f506a6055404f82eb00d6050c03d83730aaa02b2003c001000e002400d80150b32003400c814329ca06fc993800f002e093c02c8a21025a007200bc007001200542cc800d0032050c993801705fe06d41514019800e002400a85990036000400c8179228e038476d810f212a1c8c1628ff70b6a432c08e401985c653bc3bb830f22560e1200ac007003d004e0d5801480231c4c215400d8002055a003c15f0076004c00891ef02be0064010800b184a0034003817b254e00f2003c5a30296169400391a3052e2f9a006cc250016248c1848b89001a168a010c923000216a40bd932d015205dc1598014803300440af82eb1246000400c84d10042003407d835300a5008600880e30033057c03180130022006401e808922e253f4a45867f06660a64151401985d6248c2379504802700440af812d1246000400e8035073e1d0c00c800b04ea0b9c009802300c632fc22a81a70352356c0148cbc8033134400680e28027057c096801d073e000400592a304ea008c00980e92a2a3b6c8f183a924d1004e0af812d002200743a182e70016000413a823f073e00d449185a3003232fc01f800d00b60252008c15f025a004400e839f02be04b4008801d047e00d417f801b00860064009401d8002045409782d501e609da00cc00b000209d4100917f016e0b9ca7a814c8027006c0218923043600340844011a3de057c09682ff0086006c052801306d200440da80190b2e0a8c07394ef1df6095200cc9230211004e17580010f7a0db48b9829f01ea1ddc4504011924603ec0c6822c80030004009801102be0064009801102aa0024065801b002e007c0138599055e0e9c010801d1a85007e004801b004900660098011005a006c00f8019004b05ac0154019803e004c008802d00360554612800b004a0b8c00c81cb218200bc39092a50cea0b1c9698178805f004c0088155003e00b400d802f004e03bc0188021874e34447dc94f518a100660098011005a00bc0aa8027184a007c00c8021230208141d389011f710086009801102aa007c0178020804b007c0098011005a006c01781550d861bc437a802b05ce008601b82251b39007e009801102bd004e00f80130b2e1bac0374013803e004c004802d06ca54141bb80031a45007e00f854509a1007e03882eb06ee007c1b780410065007e038801b0e460d940154013803e0ddc017400f85f20472006c2c1249d0016007800d084e001421c802105a6101c0a283f90af6084c1688417099a3e843af887914a20b7c2074005800a00340a283f9084e103436c800f285621cc117804d001a109c206841b028a0fe42bd8021082e16340128f3a801f00340a2839507f10016006814507f20e540108045029e004c0068427000a05141fc800f084205ec2c2801b082e012c0278625047e02ac48e88771e06014420781f10092101a028c00d028a0fe405586690042071c178404f801a05141fc86d9084e15ec3a0800d001e10840028723004207ec2038641084e01140a7804b02f605141fc88770f620d4420781b5038e0882025c00d000a003c210822b0a3501160228061001a05141fc8005001e10841a993f522c901160068427008a003420b8021028a0fe436c857b000a42d425e88730ab608bc79d841904ba101a022c3630009003e002800d00220084007826b07f1003e022823900221c8c010804b050e11dc01081b5035a077c00d826303ce0b3c0ad854d001e1704956814309e5012e010800d084e012c008840d05a251c420b404b84260042022c00d084e00440108213001a0084008820707f20b441698417080e1b8426685731f42206c3af882f10f2445c0558241021a17840de840d17ee103a006c021000a0034008821305a606b4025804505e6079a025c723073e0b2a012c14f0025003602680250c0600140278d61216a00340288f3710e6218c43a880510ee012c11f8021036e18fc3918717275e425c05789a90d6209440fd80c7073e10544db81f713a9014602680250c0605fc4e6404f801a013401280210426013c65589bc809f008410982d3004a01e402680250c060a441ca81191e6e1adc85a404b804202ac02582d3042609a4022c02501560e7402686030e7600842c6804500261b840a7905b124202844d8404b804a0034026860302fe013401286031ac2445c4398863045e21dc4098669001a18fc0578335009620cc4d4855b038501264328226808b013401289bd05223d244d7402580420094002804500fe0042022c0750042005c012807f13c61b4484b80450042005c002802500fe278c39188611ece271c01089d1121e40d44d6856703ea26ec2c6841b1ea60022022c00506c600960ab8021002e0014010801100c21b5402689c7121e274481982d3135900860268005025a008420b83f905fa013c2c086e1072a08e40128e4105d61bac1ba80390c1e38ec02285e10d0a115411b82ef036604fc10d4045809a) (q (ReplayFast.packedGroup 2 0x3b7c07691b3069e4e9c8f7839f0672114ca7640018012000400680070dd6000c1a9847102ea0d3c04e4003801247bc0078001001a4a8c00580070dd6057c09682eb0f7a44943bb830300060c24094833903fa033400b8246801f003400380010b3a011a006c0070762002400386eb00020034044922f02ba) (ReplayFast.packedGroup 0 0x5000e1bac004892302be0bac0068001120a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31794 : (runProg 6 (evenMask 217) (s31794,get4 s31794 0) p31794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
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
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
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
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h64 h78 h79 h91 h96 h106 h109 h112 h114 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s31794 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z973 4),Z5136,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),Z6784,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u114 Z2706 114),(R (R Z7677 u64 64) u128 128),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3982 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1132,Z5337,Z1132,Z1132⟩,⟨Z2011,(R Z6949 u30 30),Z2011,Z2011⟩,Z2857⟩,⟨⟨(R u65 Z430 65),Z4502,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1317,Z5677,Z1317,Z1317⟩,⟨Z2196,(R (R Z7169 u64 64) u128 128),Z2196,Z2196⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z678 u30 30),(R (R Z4791 u78 78) u109 109),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1548 u96 96),Z5872,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u15 Z2420 15),(R (R (R Z7361 u30 30) u64 64) u128 128),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3745,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),Z5187,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1900 117),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2739 117),(R Z7738 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z264,Z4143,Z264,Z264⟩,⟨Z1169,(R Z5396 u109 109),Z1169,Z1169⟩,⟨Z2030,Z7003,Z2030,Z2030⟩,(R Z2906 u128 128)⟩,⟨⟨(R u91 Z535 91),Z4620,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1375 91),Z5722,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2237,Z7197,Z2237,Z2237⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u15 Z721 15),(R Z4840 u78 78),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u91 Z1592 91),Z6272,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u112 Z2498 112),Z7431,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3827,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1065 117),Z5232,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1948,Z6895,Z1948,Z1948⟩,⟨(R u53 Z2763 53),(R (R Z7795 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4223 u109 109),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u32 Z1200 32),Z5531,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u112 Z2070 112),Z7038,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z581 68),Z4718,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1405 32),(R Z5791 u109 109),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u112 Z2275 112),(R (R (R Z7256 u30 30) u64 64) u128 128),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R Z3234 u64 64)⟩,⟨⟨Z811,(R Z4872 u78 78),Z811,Z811⟩,⟨(R u65 Z1689 65),(R (R Z6652 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R Z7473 u64 64) u128 128),(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3873,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1114,Z5284,Z1114,Z1114⟩,⟨Z1976,Z6923,Z1976,Z1976⟩,⟨(R u53 Z2817 53),(R (R Z7847 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4304,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),Z5579,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2166 106),(R (R Z7081 u64 64) u128 128),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4767 u78 78),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1473,(R Z5830 u109 109),Z1473,Z1473⟩,⟨Z2358,Z7298,Z2358,Z2358⟩,Z3339⟩,⟨⟨Z911,(R Z4901 u78 78),Z911,Z911⟩,⟨Z1782,Z6744,Z1782,Z1782⟩,⟨Z2666,(R (R Z7563 u64 64) u128 128),Z2666,Z2666⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),Z5145,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),Z6800,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2717,(R (R Z7686 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u65 Z212 65),(R Z4013 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1146,Z5368,Z1146,Z1146⟩,⟨Z2016,Z6971,Z2016,Z2016⟩,(R Z2881 u64 64)⟩,⟨⟨Z461,Z4510,Z461,Z461⟩,⟨Z1328,(R Z5684 u109 109),Z1328,Z1328⟩,⟨Z2215,Z7176,Z2215,Z2215⟩,Z3088⟩,⟨⟨(R u15 Z709 15),(R Z4797 u78 78),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1553,Z6077,Z1553,Z1553⟩,⟨(R u112 Z2435 112),(R (R Z7376 u64 64) u128 128),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z5191,Z1023,Z1023⟩,⟨(R u117 Z1913 117),(R (R Z6862 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2744 117),(R Z7751 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z277,Z4174,Z277,Z277⟩,⟨Z1176,Z5413,Z1176,Z1176⟩,⟨(R Z2051 u48 48),Z7009,(R Z2051 u48 48),(R Z2051 u48 48)⟩,(R Z2910 u128 128)⟩,⟨⟨(R u4 Z551 4),(R Z4641 u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1379 91),(R Z5729 u109 109),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2242,(R (R Z7201 u64 64) u128 128),Z2242,Z2242⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u15 Z725 15),(R Z4846 u78 78),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u32 Z1611 32),(R (R Z6348 u64 64) u128 128),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R u112 Z2504 112) u128 128),(R Z7444 u30 30),(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3831,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R Z5250 u109 109),Z1088,Z1088⟩,⟨Z1957,Z6902,Z1957,Z1957⟩,⟨(R u117 Z2783 117),Z7805,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4242,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1212,Z5540,Z1212,Z1212⟩,⟨Z2079,(R (R Z7052 u64 64) u128 128),Z2079,Z2079⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z589 68),Z4730,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1418 u27 27),(R Z5795 u109 109),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u106 Z2284 106),Z7269,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3257⟩,⟨⟨(R u65 Z840 65),(R (R Z4878 u78 78) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z6713,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,(R (R Z7482 u64 64) u128 128),Z2635,Z2635⟩,Z3587⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3877,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1119,(R Z5290 u109 109),Z1119,Z1119⟩,⟨Z1986,Z6928,Z1986,Z1986⟩,(R u53 Z2821 53)⟩,⟨⟨(R u68 Z378 68),(R Z4390 u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1271 121),Z5583,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2173 106),(R (R Z7117 u64 64) u128 128),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 Z3028 121)⟩,⟨⟨Z654,(R Z4773 u78 78),Z654,Z654⟩,⟨Z1481,(R Z5834 u109 109),Z1481,Z1481⟩,⟨(R u112 (R u106 Z2386 106) 112),Z7303,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3353⟩,⟨⟨Z930,Z5064,Z930,Z930⟩,⟨Z1814,Z6755,Z1814,Z1814⟩,⟨Z2675,(R (R (R Z7596 u30 30) u64 64) u128 128),Z2675,Z2675⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),Z5161,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1863 68),Z6823,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2724 53),Z7702,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4034 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1155,(R Z5382 u109 109),Z1155,Z1155⟩,⟨Z2022,(R (R Z6981 u64 64) u128 128),Z2022,Z2022⟩,(R Z2885 u64 64)⟩,⟨⟨(R u106 Z476 106),Z4546,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1338 u122 122),Z5703,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2222,Z7181,Z2222,Z2222⟩,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R u15 Z713 15),(R Z4817 u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R (R Z6168 u64 64) u128 128),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u112 Z2482 112),Z7385,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3451⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3791,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),Z5205,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1931,Z6878,Z1931,Z1931⟩,⟨(R u117 Z2751 117),(R (R (R Z7762 u30 30) u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u15 Z289 15),Z4187,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1180,Z5417,Z1180,Z1180⟩,⟨(R Z2056 u48 48),(R (R Z7026 u64 64) u128 128),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z560 4),(R Z4646 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1387 91),Z5744,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2266 u42 42),Z7235,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3204⟩,⟨⟨(R u15 Z731 15),(R (R Z4851 u78 78) u109 109),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 (R Z1627 u30 30) 32),Z6471,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R u114 Z2598 114),Z7455,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3854,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1101 u30 30),Z5263,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1966,Z6909,Z1966,Z1966⟩,⟨(R u117 Z2787 117),(R (R Z7816 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4270,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1224,Z5556,Z1224,Z1224⟩,⟨(R u57 Z2102 57),Z7064,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u15 Z602 15),(R Z4756 u78 78),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u91 Z1429 91),Z5811,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2316,(R (R Z7286 u64 64) u128 128),Z2316,Z2316⟩,(R Z3261 u128 128)⟩,⟨⟨Z885,(R (R Z4882 u78 78) u109 109),Z885,Z885⟩,⟨(R (R Z1738 u42 42) u50 50),Z6725,(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,⟨Z2646,(R (R Z7487 u64 64) u128 128),Z2646,Z2646⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3881,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1124,Z5305,Z1124,Z1124⟩,⟨Z2001,(R Z6936 u30 30),Z2001,Z2001⟩,(R u117 Z2835 117)⟩,⟨⟨(R u1 Z392 1),Z4470,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z5655 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z7133 u30 30),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z661,(R Z4780 u78 78),Z661,Z661⟩,⟨Z1497,Z5863,Z1497,Z1497⟩,⟨Z2412,(R (R Z7331 u64 64) u128 128),Z2412,Z2412⟩,Z3373⟩,⟨⟨(R u91 Z948 91),Z5072,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1822 4),Z6764,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u114 Z2694 114),(R (R Z7642 u64 64) u128 128),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1004 68),(R Z5169 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1879 53),(R (R Z6838 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2732 53),(R (R Z7726 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z248,(R Z4042 u78 78),Z248,Z248⟩,⟨Z1161,(R Z5392 u109 109),Z1161,Z1161⟩,⟨Z2026,(R Z6998 u30 30),Z2026,Z2026⟩,Z2897⟩,⟨⟨(R u15 Z500 15),Z4606,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u91 Z1370 91),Z5707,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2233,Z7190,Z2233,Z2233⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u15 Z717 15),(R Z4823 u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1568,Z6236,Z1568,Z1568⟩,⟨(R u112 Z2489 112),(R (R Z7394 u64 64) u128 128),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3460⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3806,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),Z5226,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1942,Z6884,Z1942,Z1942⟩,⟨(R u53 Z2756 53),(R (R Z7775 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4210,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1186,Z5527,Z1186,Z1186⟩,⟨(R u112 Z2064 112),Z7034,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z566 4),Z4702,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1391 91),Z5749,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u106 Z2270 106),(R Z7248 u30 30),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R Z3209 u122 122)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4857 u78 78),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z6560 u30 30),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),Z7462,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,Z3543⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3861,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1107,Z5280,Z1107,Z1107⟩,⟨Z1972,(R (R Z6916 u64 64) u128 128),Z1972,Z1972⟩,⟨(R u53 Z2807 53),(R (R Z7836 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4298,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1232 u96 96),(R Z5563 u109 109),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2123 121),(R Z7072 u30 30),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u15 Z615 15),(R Z4763 u78 78),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1469 u30 30),Z5815,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2321,(R (R Z7291 u64 64) u128 128),Z2321,Z2321⟩,Z3331⟩,⟨⟨(R u114 Z897 114),(R Z4897 u78 78),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u114 (R u106 Z1755 106) 114),Z6736,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨Z2659,(R (R Z7521 u64 64) u128 128),Z2659,Z2659⟩,Z3614⟩⟩,⟨⟨⟨Z175,Z3885,Z175,Z175⟩,⟨Z1128,Z5310,Z1128,Z1128⟩,⟨Z2007,Z6942,Z2007,Z2007⟩,(R u117 Z2845 117)⟩,⟨⟨(R u65 Z422 65),(R Z4482 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1308,Z5662,Z1308,Z1308⟩,⟨(R (R u106 Z2188 106) u122 122),(R (R Z7144 u64 64) u128 128),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,Z3052⟩,⟨⟨Z670,(R Z4785 u78 78),Z670,Z670⟩,⟨Z1533,Z5868,Z1533,Z1533⟩,⟨(R u15 Z2416 15),(R (R Z7352 u64 64) u128 128),(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3380⟩,⟨⟨(R u91 Z958 91),Z5111,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1833 4),Z6776,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2699,(R (R Z7659 u64 64) u128 128),Z2699,Z2699⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3718,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),Z5137,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),Z6787,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u114 Z2707 114),(R (R Z7681 u64 64) u128 128),(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3984 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1134,Z5354,Z1134,Z1134⟩,⟨Z2012,Z6953,Z2012,Z2012⟩,Z2859⟩,⟨⟨(R u65 Z431 65),Z4505,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1320,Z5678,Z1320,Z1320⟩,⟨Z2198,(R (R Z7171 u64 64) u128 128),Z2198,Z2198⟩,(R Z3078 u64 64)⟩,⟨⟨(R u15 Z706 15),(R Z4794 u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z6028 u64 64) u128 128),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u15 Z2421 15),Z7366,(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3749,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),Z5188,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),Z6850,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2740 117),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z270,Z4154,Z270,Z270⟩,⟨Z1172,Z5408,Z1172,Z1172⟩,⟨Z2033,Z7005,Z2033,Z2033⟩,(R Z2907 u128 128)⟩,⟨⟨(R Z541 u79 79),(R Z4630 u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1376 91),Z5723,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2238,Z7198,Z2238,Z2238⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u15 Z722 15),(R (R Z4841 u78 78) u109 109),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1594,Z6284,Z1594,Z1594⟩,⟨(R (R u112 Z2501 112) u128 128),(R (R Z7433 u64 64) u128 128),(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3828,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),Z5233,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1949,Z6897,Z1949,Z1949⟩,⟨(R u117 (R u114 Z2780 114) 117),(R (R Z7796 u64 64) u128 128),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨Z334,(R Z4224 u109 109),Z334,Z334⟩,⟨Z1205,(R Z5534 u109 109),Z1205,Z1205⟩,⟨(R u112 Z2071 112),Z7042,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z583 68),Z4722,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1407 32),(R Z5792 u109 109),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z7261,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z814 1),(R Z4873 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R (R Z6672 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z7474,Z2613,Z2613⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3874,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1116,(R Z5287 u109 109),Z1116,Z1116⟩,⟨Z1977,Z6924,Z1977,Z1977⟩,⟨(R u53 Z2818 53),(R (R Z7850 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4306,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5580,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2167 106),(R Z7108 u30 30),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u57 Z3013 57)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4768 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1474,(R Z5831 u109 109),Z1474,Z1474⟩,⟨Z2368,Z7299,Z2368,Z2368⟩,Z3341⟩,⟨⟨Z917,(R Z4902 u78 78),Z917,Z917⟩,⟨Z1787,Z6745,Z1787,Z1787⟩,⟨Z2671,(R (R Z7565 u64 64) u128 128),Z2671,Z2671⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3725,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z984 4),Z5146,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),Z6812,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2721 53),(R (R Z7687 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4017 u78 78) u109 109),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1151,Z5369,Z1151,Z1151⟩,⟨Z2018,Z6973,Z2018,Z2018⟩,Z2882⟩,⟨⟨(R Z462 u42 42),(R Z4522 u109 109),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1331,(R Z5685 u109 109),Z1331,Z1331⟩,⟨Z2216,(R Z7178 u30 30),Z2216,Z2216⟩,Z3098⟩,⟨⟨(R u15 Z710 15),(R Z4798 u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u32 Z1555 32),Z6092,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2444,Z7377,Z2444,Z2444⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3786,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),Z5192,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1919 u109 109),(R (R Z6868 u64 64) u128 128),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2745 117),(R (R (R Z7753 u30 30) u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4175,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1177,Z5414,Z1177,Z1177⟩,⟨(R Z2052 u48 48),Z7010,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R Z2911 u128 128)⟩,⟨⟨(R u4 Z554 4),(R Z4642 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1381 91),(R Z5730 u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2250,Z7212,Z2250,Z2250⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u15 Z726 15),(R Z4847 u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u32 Z1612 32),Z6377,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R u112 Z2505 112) u128 128),(R Z7449 u30 30),(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3832,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1097 u30 30),Z5256,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1959,Z6905,Z1959,Z1959⟩,⟨(R u117 (R u114 Z2784 114) 117),(R (R Z7807 u64 64) u128 128),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4243,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1215,(R Z5551 u109 109),Z1215,Z1215⟩,⟨Z2083,Z7053,Z2083,Z2083⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z590 68),(R Z4751 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1422 91),Z5807,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 Z2285 112),Z7275,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u65 Z851 65),(R (R Z4879 u78 78) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z6716,Z1712,Z1712⟩,⟨Z2637,Z7483,Z2637,Z2637⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3878,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1120,(R Z5291 u109 109),Z1120,Z1120⟩,⟨Z1995,Z6929,Z1995,Z1995⟩,(R u53 Z2822 53)⟩,⟨⟨(R u68 Z379 68),Z4406,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5584,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2175 106),(R (R Z7127 u64 64) u128 128),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z656,(R Z4775 u78 78),Z656,Z656⟩,⟨Z1485,(R Z5835 u109 109),Z1485,Z1485⟩,⟨(R u112 Z2388 112),Z7304,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3355⟩,⟨⟨(R Z938 u27 27),(R Z5065 u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1815,Z6760,Z1815,Z1815⟩,⟨Z2684,(R (R Z7604 u64 64) u128 128),Z2684,Z2684⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3732,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),Z5164,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),Z6825,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2725 53),(R (R Z7704 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z225,(R Z4035 u78 78),Z225,Z225⟩,⟨Z1156,Z5386,Z1156,Z1156⟩,⟨Z2023,(R Z6982 u30 30),Z2023,Z2023⟩,Z2891⟩,⟨⟨(R u106 Z482 106),(R Z4590 u109 109),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1339 u122 122),Z5704,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2224,Z7184,Z2224,Z2224⟩,(R Z3102 u122 122)⟩,⟨⟨(R u15 Z714 15),(R (R Z4818 u78 78) u109 109),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u32 Z1562 32),Z6172,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 Z2484 112),(R (R Z7387 u64 64) u128 128),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3452⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3797,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1044,Z5206,Z1044,Z1044⟩,⟨Z1935,(R (R Z6880 u64 64) u128 128),Z1935,Z1935⟩,⟨(R u117 (R Z2752 u113 113) 117),(R (R (R Z7765 u30 30) u64 64) u128 128),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u15 Z301 15),Z4190,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1181,Z5521,Z1181,Z1181⟩,⟨(R u112 Z2058 112),(R (R Z7030 u64 64) u128 128),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z561 4),(R Z4647 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1388 91),Z5745,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2267 u48 48),(R (R Z7237 u64 64) u128 128),(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z758,(R Z4854 u78 78),Z758,Z758⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z6489 u64 64) u128 128),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u114 Z2599 114),Z7457,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3536⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3858,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1102 u30 30),Z5264,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1969,Z6913,Z1969,Z1969⟩,⟨(R u117 Z2788 117),(R (R Z7822 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4278,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1229 u96 96),Z5557,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7065,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u15 Z603 15),(R Z4757 u78 78),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u91 Z1430 91),Z5812,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2318,Z7287,Z2318,Z2318⟩,Z3263⟩,⟨⟨(R Z888 u50 50),(R Z4894 u78 78),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u106 Z1743 106),Z6727,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2647,(R (R Z7488 u64 64) u128 128),Z2647,Z2647⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3882,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1125,Z5307,Z1125,Z1125⟩,⟨Z2003,Z6937,Z2003,Z2003⟩,(R u117 Z2836 117)⟩,⟨⟨(R u65 Z415 65),Z4477,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z5659,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z7134 u30 30),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,(R u121 Z3039 121)⟩,⟨⟨Z663,(R Z4781 u78 78),Z663,Z663⟩,⟨Z1498,Z5864,Z1498,Z1498⟩,⟨Z2413,(R Z7333 u30 30),Z2413,Z2413⟩,Z3375⟩,⟨⟨(R u91 Z952 91),Z5084,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1825 4),(R Z6769 u30 30),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u114 Z2696 114),(R Z7648 u30 30),(R u114 Z2696 114),(R u114 Z2696 114)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R Z5170 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1885 53),(R Z6839 u30 30),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2735 53),(R (R Z7729 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z249,(R Z4043 u78 78),Z249,Z249⟩,⟨Z1163,(R Z5393 u109 109),Z1163,Z1163⟩,⟨Z2027,(R (R (R Z7000 u30 30) u64 64) u128 128),Z2027,Z2027⟩,Z2898⟩,⟨⟨(R u15 Z506 15),Z4610,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u91 Z1372 91),(R Z5717 u109 109),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2234,(R Z7192 u30 30),Z2234,Z2234⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u15 Z718 15),(R Z4824 u78 78),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u15 Z1569 15),Z6244,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u112 Z2491 112),(R (R Z7396 u64 64) u128 128),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3462⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3809,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5227 u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1943,Z6885,Z1943,Z1943⟩,⟨(R u53 Z2757 53),(R (R Z7786 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z329 u79 79),Z4218,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u32 Z1187 32),Z5528,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u112 Z2065 112),(R (R Z7035 u64 64) u128 128),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u68 Z574 68),Z4713,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1392 91),Z5750,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u106 Z2271 106),(R Z7250 u30 30),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3211⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4858 u78 78),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R (R Z6568 u30 30) u64 64) u128 128),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z7463,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,Z3546⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3862,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1108,Z5281,Z1108,Z1108⟩,⟨Z1973,Z6917,Z1973,Z1973⟩,⟨(R u53 Z2808 53),(R (R Z7839 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4301,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1233 u96 96),(R Z5564 u109 109),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2125 121),Z7073,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3001 57)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4764 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1470 u30 30),Z5816,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2348,(R (R Z7292 u64 64) u128 128),Z2348,Z2348⟩,Z3333⟩,⟨⟨(R u114 Z899 114),(R Z4898 u78 78),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1765,(R Z6738 u30 30),Z1765,Z1765⟩,⟨(R Z2660 u113 113),(R Z7528 u30 30),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3886,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1129,Z5311,Z1129,Z1129⟩,⟨Z2008,Z6943,Z2008,Z2008⟩,(R u117 Z2846 117)⟩,⟨⟨(R u65 Z424 65),Z4494,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1310 u30 30),(R Z5672 u109 109),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2189,(R (R Z7151 u64 64) u128 128),Z2189,Z2189⟩,Z3072⟩,⟨⟨(R Z675 u30 30),(R Z4787 u78 78),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1535,Z5869,Z1535,Z1535⟩,⟨(R u15 Z2417 15),(R Z7353 u30 30),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3382⟩,⟨⟨(R u91 Z961 91),Z5129,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1836 4),(R (R Z6778 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u114 Z2703 114),Z7661,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),(R Z5140 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),Z6790,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2709,Z7682,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z207 65),(R Z4002 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1135,Z5360,Z1135,Z1135⟩,⟨Z2013,Z6965,Z2013,Z2013⟩,Z2878⟩,⟨⟨Z436,Z4506,Z436,Z436⟩,⟨Z1325,Z5679,Z1325,Z1325⟩,⟨Z2207,(R (R Z7172 u64 64) u128 128),Z2207,Z2207⟩,Z3086⟩,⟨⟨(R u15 Z707 15),(R Z4795 u78 78),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6040,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 Z2432 112),Z7367,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),Z5189,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1907 117),Z6852,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),(R (R (R Z7747 u30 30) u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4170,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1174,Z5409,Z1174,Z1174⟩,⟨Z2042,Z7006,Z2042,Z2042⟩,Z2908⟩,⟨⟨Z546,(R Z4634 u109 109),Z546,Z546⟩,⟨(R u91 Z1377 91),Z5724,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2239,Z7199,Z2239,Z2239⟩,Z3158⟩,⟨⟨(R u15 Z723 15),(R Z4844 u78 78),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u91 Z1597 91),(R (R Z6292 u64 64) u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u112 Z2502 112),Z7441,(R u112 Z2502 112),(R u112 Z2502 112)⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3829,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),Z5234,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1950,(R (R Z6900 u64 64) u128 128),Z1950,Z1950⟩,⟨(R u117 Z2781 117),Z7797,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4234,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1209,Z5537,Z1209,Z1209⟩,⟨(R u112 Z2073 112),Z7048,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z586 68),Z4726,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1412 32),(R Z5793 u109 109),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z7262,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,Z3237⟩,⟨⟨(R u1 Z823 1),(R Z4874 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),(R (R Z6700 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z7476,Z2623,Z2623⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3875,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1117,(R Z5288 u109 109),Z1117,Z1117⟩,⟨Z1982,Z6926,Z1982,Z1982⟩,⟨(R u53 Z2819 53),(R (R Z7851 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4310,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1268 121),Z5581,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2169 106),Z7112,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u121 Z3026 121)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4770 u78 78),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1476,(R Z5832 u109 109),Z1476,Z1476⟩,⟨(R (R Z2370 u42 42) u48 48),Z7301,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,Z3351⟩,⟨⟨Z918,(R Z4903 u78 78),Z918,Z918⟩,⟨Z1808,(R (R Z6747 u64 64) u128 128),Z1808,Z1808⟩,⟨Z2672,(R (R Z7577 u64 64) u128 128),Z2672,Z2672⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3726,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R Z5157 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),Z6818,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2722 53),(R Z7694 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4018 u78 78) u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1153,Z5370,Z1153,Z1153⟩,⟨Z2020,Z6976,Z2020,Z2020⟩,(R Z2883 u64 64)⟩,⟨⟨(R Z464 u42 42),Z4534,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1336 u122 122),(R Z5686 u109 109),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2219,Z7179,Z2219,Z2219⟩,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u15 Z711 15),(R Z4814 u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R (R Z6100 u64 64) u128 128),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R (R Z2453 u79 79) u109 109),Z7380,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3787,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),Z5194,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1924,(R (R Z6873 u64 64) u128 128),Z1924,Z1924⟩,⟨(R u117 Z2749 117),(R (R (R Z7758 u30 30) u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4182,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1178,Z5415,Z1178,Z1178⟩,⟨(R Z2054 u48 48),Z7013,(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z555 4),(R Z4643 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1384 91),(R Z5731 u109 109),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2252,Z7220,Z2252,Z2252⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u15 Z728 15),(R Z4848 u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u32 Z1614 32),Z6425,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R u112 Z2506 112) u128 128),(R Z7450 u30 30),(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,Z3517⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3833,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1098 u30 30),Z5257,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1963,(R Z6907 u30 30),Z1963,Z1963⟩,⟨(R u117 (R u114 Z2785 114) 117),(R (R Z7811 u64 64) u128 128),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4246,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1218,Z5554,Z1218,Z1218⟩,⟨(R u57 Z2095 57),(R Z7058 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z592 68),(R Z4752 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1423 91),Z5809,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u112 Z2287 112),Z7280,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z859 u113 113),(R (R Z4880 u78 78) u109 109),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R Z1734 u42 42),Z6722,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2639,(R (R Z7485 u64 64) u128 128),Z2639,Z2639⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3879,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1122,Z5303,Z1122,Z1122⟩,⟨Z1998,(R (R Z6931 u64 64) u128 128),Z1998,Z1998⟩,(R u117 Z2833 117)⟩,⟨⟨Z387,Z4410,Z387,Z387⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5586,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2177 106),(R Z7128 u30 30),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u121 Z3036 121)⟩,⟨⟨Z657,(R (R Z4776 u78 78) u109 109),Z657,Z657⟩,⟨Z1495,(R Z5836 u109 109),Z1495,Z1495⟩,⟨(R u106 Z2391 106),(R (R Z7306 u64 64) u128 128),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3357⟩,⟨⟨(R Z942 u27 27),Z5070,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1816,Z6761,Z1816,Z1816⟩,⟨(R Z2690 u50 50),Z7635,(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),(R Z5167 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,(R (R Z6828 u64 64) u128 128),Z1871,Z1871⟩,⟨(R u53 Z2728 53),(R (R Z7711 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z228,(R Z4037 u78 78),Z228,Z228⟩,⟨Z1158,Z5387,Z1158,Z1158⟩,⟨Z2024,Z6989,Z2024,Z2024⟩,Z2892⟩,⟨⟨(R Z487 u78 78),(R Z4592 u109 109),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1340 u122 122),Z5705,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2228,Z7185,Z2228,Z2228⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u15 Z715 15),(R Z4821 u78 78),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z6200,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u112 Z2485 112),(R (R Z7391 u64 64) u128 128),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3456⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3801,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),Z5223,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1937,(R (R Z6882 u64 64) u128 128),Z1937,Z1937⟩,⟨Z2753,(R (R (R Z7767 u30 30) u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨Z304,Z4198,Z304,Z304⟩,⟨Z1182,Z5523,Z1182,Z1182⟩,⟨Z2059,Z7031,Z2059,Z2059⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z563 4),(R Z4648 u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1389 91),Z5747,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2268 u42 42) u48 48),Z7245,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u15 Z759 15),(R Z4855 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z6492 u64 64) u128 128),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u114 Z2602 114),Z7458,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3859,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1104,Z5266,Z1104,Z1104⟩,⟨Z1970,Z6914,Z1970,Z1970⟩,⟨(R u117 Z2789 117),(R (R Z7829 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4282 u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1230 u96 96),(R Z5561 u109 109),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z7067 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z2953 57)⟩,⟨⟨Z609,(R Z4759 u78 78),Z609,Z609⟩,⟨(R Z1446 u96 96),Z5813,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2319,(R (R Z7289 u64 64) u128 128),Z2319,Z2319⟩,Z3317⟩,⟨⟨(R Z890 u50 50),(R Z4895 u78 78),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u114 Z1744 114),Z6728,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2649,Z7506,Z2649,Z2649⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3883,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1126,Z5308,Z1126,Z1126⟩,⟨Z2004,Z6938,Z2004,Z2004⟩,(R u117 Z2843 117)⟩,⟨⟨(R u65 Z418 65),Z4478,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,Z5660,Z1288,Z1288⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R (R Z7136 u30 30) u64 64) u128 128),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z665,(R Z4782 u78 78),Z665,Z665⟩,⟨Z1499,Z5865,Z1499,Z1499⟩,⟨(R u15 Z2414 15),Z7340,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3376⟩,⟨⟨(R u91 Z954 91),Z5085,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1827 4),Z6770,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2697,(R (R (R Z7651 u30 30) u64 64) u128 128),Z2697,Z2697⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R Z5171 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1888 53),(R Z6844 u30 30),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2736 53),(R (R Z7731 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z250,(R Z4046 u78 78),Z250,Z250⟩,⟨Z1165,(R Z5394 u109 109),Z1165,Z1165⟩,⟨Z2028,Z7001,Z2028,Z2028⟩,Z2901⟩,⟨⟨(R Z517 u27 27),Z4614,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1373 91),Z5720,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2235,Z7193,Z2235,Z2235⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u15 Z719 15),(R Z4825 u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u15 Z1573 15),(R Z6256 u30 30),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u112 Z2493 112),(R (R Z7397 u64 64) u128 128),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3465⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨(R u117 Z1062 117),Z5230,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1945,Z6886,Z1945,Z1945⟩,⟨(R u53 Z2761 53),(R (R Z7790 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z330,(R Z4221 u109 109),Z330,Z330⟩,⟨(R u32 Z1191 32),Z5529,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2066,(R (R Z7036 u64 64) u128 128),Z2066,Z2066⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z577 68),Z4714,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1393 91),Z5751,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u106 Z2272 106),(R Z7252 u30 30),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z4868 u78 78) u109 109),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1659,Z6577,Z1659,Z1659⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7465,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3866,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1110,Z5282,Z1110,Z1110⟩,⟨Z1974,Z6920,Z1974,Z1974⟩,⟨(R u53 Z2809 53),(R (R Z7841 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4302,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1234 u96 96),(R Z5565 u109 109),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u106 Z2163 106),Z7077,(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u57 Z3002 57)⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4765 u78 78),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R Z1471 u30 30),(R Z5828 u109 109),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2356,Z7295,Z2356,Z2356⟩,Z3335⟩,⟨⟨(R u114 Z903 114),(R Z4899 u78 78),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1770,Z6739,Z1770,Z1770⟩,⟨(R Z2661 u113 113),(R (R (R Z7530 u30 30) u64 64) u128 128),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3955,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1130,Z5312,Z1130,Z1130⟩,⟨Z2009,Z6944,Z2009,Z2009⟩,(R u117 Z2847 117)⟩,⟨⟨(R u65 Z427 65),Z4498,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1313 u30 30),Z5675,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2191,(R (R Z7162 u64 64) u128 128),Z2191,Z2191⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z676 u30 30),(R Z4788 u78 78),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1544,Z5870,Z1544,Z1544⟩,⟨Z2418,(R Z7358 u30 30),Z2418,Z2418⟩,Z3384⟩,⟨⟨Z966,(R Z5130 u109 109),Z966,Z966⟩,⟨(R u4 Z1837 4),Z6781,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u114 Z2704 114),(R (R Z7666 u64 64) u128 128),(R u114 Z2704 114),(R u114 Z2704 114)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3721,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z980 4),Z5144,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),(R (R Z6792 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2710,(R (R Z7684 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R u65 Z208 65),(R Z4006 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1137,Z5361,Z1137,Z1137⟩,⟨Z2014,(R (R Z6970 u64 64) u128 128),Z2014,Z2014⟩,(R Z2880 u64 64)⟩,⟨⟨Z440,Z4507,Z440,Z440⟩,⟨Z1326,(R Z5683 u109 109),Z1326,Z1326⟩,⟨Z2210,Z7173,Z2210,Z2210⟩,Z3087⟩,⟨⟨(R u15 Z708 15),(R Z4796 u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6068,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 Z2433 112),(R (R Z7369 u64 64) u128 128),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),Z5190,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1909 117),(R (R Z6855 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2743 117),(R Z7749 u30 30),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4171,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1175,Z5412,Z1175,Z1175⟩,⟨Z2046,(R (R Z7008 u64 64) u128 128),Z2046,Z2046⟩,(R Z2909 u128 128)⟩,⟨⟨(R u4 Z548 4),(R Z4638 u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1378 91),(R Z5728 u109 109),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2240,Z7200,Z2240,Z2240⟩,(R Z3179 u64 64)⟩,⟨⟨(R u15 Z724 15),(R Z4845 u78 78),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6316,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R u112 Z2503 112) u128 128),(R (R Z7443 u64 64) u128 128),(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3830,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,Z5249,Z1076,Z1076⟩,⟨Z1954,Z6901,Z1954,Z1954⟩,⟨(R u117 Z2782 117),Z7800,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4238,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1211,Z5538,Z1211,Z1211⟩,⟨(R u112 Z2076 112),Z7049,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z587 68),Z4727,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1413 32),(R Z5794 u109 109),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R (R Z7264 u64 64) u128 128),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,Z3256⟩,⟨⟨(R u1 Z825 1),(R Z4875 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),(R (R Z6708 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,(R (R Z7478 u64 64) u128 128),Z2634,Z2634⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3876,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1118,(R Z5289 u109 109),Z1118,Z1118⟩,⟨Z1984,Z6927,Z1984,Z1984⟩,⟨(R u53 Z2820 53),(R (R Z7852 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4386,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1270 121),Z5582,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2171 106),Z7114,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u121 Z3027 121)⟩,⟨⟨Z653,(R Z4772 u78 78),Z653,Z653⟩,⟨Z1479,(R Z5833 u109 109),Z1479,Z1479⟩,⟨(R u112 (R u106 Z2385 106) 112),Z7302,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3352⟩,⟨⟨Z924,Z5059,Z924,Z924⟩,⟨Z1813,Z6749,Z1813,Z1813⟩,⟨Z2673,(R (R Z7587 u64 64) u128 128),Z2673,Z2673⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3727,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z987 4),Z5160,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),(R Z6819 u30 30),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2723 53),(R (R (R Z7696 u30 30) u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4019 u78 78) u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1154,Z5372,Z1154,Z1154⟩,⟨Z2021,Z6979,Z2021,Z2021⟩,(R Z2884 u64 64)⟩,⟨⟨(R Z466 u42 42),Z4538,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1337 u122 122),Z5700,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2220,Z7180,Z2220,Z2220⟩,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R u15 Z712 15),(R Z4815 u78 78),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u32 Z1557 32),Z6145,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 Z2481 112),(R (R Z7382 u64 64) u128 128),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3789,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1036 53),(R Z5200 u109 109),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1928,(R (R Z6877 u64 64) u128 128),Z1928,Z1928⟩,⟨(R u117 Z2750 117),(R Z7760 u30 30),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z281,Z4186,Z281,Z281⟩,⟨Z1179,Z5416,Z1179,Z1179⟩,⟨(R Z2055 u48 48),(R (R Z7021 u64 64) u128 128),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z557 4),(R Z4645 u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1386 91),Z5743,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2264 u42 42) u48 48),Z7224,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u15 Z729 15),(R Z4850 u78 78),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u32 Z1623 32),Z6469,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z7452 u30 30) u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3837,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1100 u30 30),(R Z5260 u109 109),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1965,Z6908,Z1965,Z1965⟩,⟨(R u117 (R u114 Z2786 114) 117),(R (R Z7814 u64 64) u128 128),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4250,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1221,Z5555,Z1221,Z1221⟩,⟨(R u57 Z2100 57),Z7059,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z599,(R Z4754 u78 78),Z599,Z599⟩,⟨(R u91 Z1424 91),Z5810,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2299,(R (R Z7282 u64 64) u128 128),Z2299,Z2299⟩,(R Z3260 u128 128)⟩,⟨⟨Z864,(R (R Z4881 u78 78) u109 109),Z864,Z864⟩,⟨(R (R Z1736 u42 42) u50 50),Z6724,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨Z2645,Z7486,Z2645,Z2645⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3880,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1123,Z5304,Z1123,Z1123⟩,⟨Z2000,Z6934,Z2000,Z2000⟩,(R u117 Z2834 117)⟩,⟨⟨(R u1 Z389 1),Z4414,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5654,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2180 106),(R Z7132 u30 30),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u121 Z3037 121)⟩,⟨⟨Z659,(R Z4779 u78 78),Z659,Z659⟩,⟨Z1496,(R Z5837 u109 109),Z1496,Z1496⟩,⟨Z2401,(R (R Z7319 u64 64) u128 128),Z2401,Z2401⟩,Z3359⟩,⟨⟨(R Z943 u27 27),Z5071,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1817,(R (R Z6763 u64 64) u128 128),Z1817,Z1817⟩,⟨(R u114 Z2693 114),Z7640,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R Z5168 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1874 53),Z6833,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2729 53),(R (R Z7722 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z237,(R Z4039 u78 78),Z237,Z237⟩,⟨Z1160,Z5389,Z1160,Z1160⟩,⟨Z2025,(R (R Z6991 u64 64) u128 128),Z2025,Z2025⟩,Z2895⟩,⟨⟨Z493,Z4602,Z493,Z493⟩,⟨(R u91 Z1368 91),Z5706,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2230,(R (R Z7187 u64 64) u128 128),Z2230,Z2230⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u15 Z716 15),(R Z4822 u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u15 Z1567 15),Z6224,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u112 Z2487 112),Z7392,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3458⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3803,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),Z5224,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1939,(R (R Z6883 u64 64) u128 128),Z1939,Z1939⟩,⟨(R u53 Z2755 53),(R (R (R Z7768 u30 30) u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z317,Z4206,Z317,Z317⟩,⟨(R u32 Z1184 32),(R Z5524 u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u112 Z2061 112),(R (R Z7033 u64 64) u128 128),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z564 4),Z4694,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1390 91),Z5748,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R (R Z7247 u64 64) u128 128),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u15 Z760 15),(R Z4856 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6509,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u114 Z2605 114),(R (R Z7460 u64 64) u128 128),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3860,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1105,(R Z5277 u109 109),Z1105,Z1105⟩,⟨Z1971,Z6915,Z1971,Z1971⟩,⟨Z2806,(R (R Z7831 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z353 4),Z4294,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1231,(R Z5562 u109 109),Z1231,Z1231⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7070,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z2999⟩,⟨⟨(R u15 Z614 15),(R (R Z4760 u78 78) u109 109),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1447,Z5814,Z1447,Z1447⟩,⟨Z2320,Z7290,Z2320,Z2320⟩,Z3320⟩,⟨⟨Z895,(R Z4896 u78 78),Z895,Z895⟩,⟨(R u114 (R u106 Z1746 106) 114),(R (R Z6730 u64 64) u128 128),(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨Z2658,(R (R Z7511 u64 64) u128 128),Z2658,Z2658⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3884,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1127,Z5309,Z1127,Z1127⟩,⟨Z2005,Z6940,Z2005,Z2005⟩,(R u117 Z2844 117)⟩,⟨⟨(R u65 Z421 65),Z4480,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1302,Z5661,Z1302,Z1302⟩,⟨(R (R u106 Z2187 106) u122 122),Z7141,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z667,(R Z4783 u78 78),Z667,Z667⟩,⟨Z1531,Z5866,Z1531,Z1531⟩,⟨Z2415,(R (R Z7342 u64 64) u128 128),Z2415,Z2415⟩,Z3378⟩,⟨⟨Z956,(R Z5107 u109 109),Z956,Z956⟩,⟨(R u4 Z1831 4),Z6775,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2698,Z7657,Z2698,Z2698⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),Z5183,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1891 53),(R Z6845 u30 30),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2737 117),(R (R Z7732 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z251,Z4122,Z251,Z251⟩,⟨Z1167,(R Z5395 u109 109),Z1167,Z1167⟩,⟨Z2029,Z7002,Z2029,Z2029⟩,Z2904⟩,⟨⟨(R u91 Z529 91),Z4618,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1374 91),Z5721,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2236,Z7194,Z2236,Z2236⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u15 Z720 15),(R Z4838 u78 78),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u91 Z1590 91),Z6260,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u112 Z2495 112),Z7430,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3467⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3826,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1064 117),Z5231,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1946,(R Z6891 u30 30),Z1946,Z1946⟩,⟨(R u53 Z2762 53),(R (R Z7793 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4222 u109 109),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u32 Z1197 32),Z5530,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u112 Z2067 112),Z7037,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z580 68),Z4715,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1394,Z5752,Z1394,Z1394⟩,⟨(R u112 Z2274 112),(R Z7254 u30 30),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4871 u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u1 Z1663 1),Z6592,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R Z7467 u64 64) u128 128),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3564⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3868,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1113,Z5283,Z1113,Z1113⟩,⟨Z1975,(R Z6922 u30 30),Z1975,Z1975⟩,⟨(R u53 Z2810 53),(R (R Z7845 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4303,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1235,Z5577,Z1235,Z1235⟩,⟨(R u106 Z2164 106),Z7079,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4766 u78 78),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R Z1472 u30 30),(R Z5829 u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2357,(R Z7297 u30 30),Z2357,Z2357⟩,Z3337⟩,⟨⟨(R u114 Z908 114),(R Z4900 u78 78),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1773,Z6742,Z1773,Z1773⟩,⟨(R Z2665 u113 113),(R (R Z7538 u64 64) u128 128),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3971,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1131,Z5336,Z1131,Z1131⟩,⟨Z2010,(R (R Z6945 u64 64) u128 128),Z2010,Z2010⟩,(R u117 Z2848 117)⟩,⟨⟨(R u65 Z428 65),Z4499,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1314 u30 30),Z5676,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2194,Z7167,Z2194,Z2194⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z677 u30 30),(R Z4790 u78 78),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5871,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u15 Z2419 15),(R Z7359 u30 30),(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3385⟩,⟨⟨Z970,Z5135,Z970,Z970⟩,⟨(R u4 Z1838 4),(R Z6783 u30 30),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u114 Z2705 114),(R (R Z7672 u64 64) u128 128),(R u114 Z2705 114),(R u114 Z2705 114)⟩,Z3692⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31794 ok31794)
