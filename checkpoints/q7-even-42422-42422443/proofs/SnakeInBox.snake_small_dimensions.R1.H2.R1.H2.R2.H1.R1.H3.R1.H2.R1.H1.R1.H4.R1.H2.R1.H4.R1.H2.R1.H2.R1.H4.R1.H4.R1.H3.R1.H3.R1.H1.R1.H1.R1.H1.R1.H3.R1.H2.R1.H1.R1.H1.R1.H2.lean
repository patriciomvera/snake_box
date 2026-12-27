import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s27018 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102263507337270) (lf 90117) (lf 90117)) (node (lf 8412526037914533249156) (lf 15301640288) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286981) (lf 936826793187508238) (lf 5973286981) (lf 5973286981)) (node (lf 974947) (lf 8560136017098110894116) (lf 974947) (lf 974947))) (node (node (lf 11476885643) (lf 1135026961791287386) (lf 11476885643) (lf 11476885643)) (node (lf 95119232770189) (lf 15234875406) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912791167120) (lf 990876586591076372) (lf 114912791167120) (lf 114912791167120)) (node (lf 1153060609606910172) (lf 7674728343549600366652) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1237015) (lf 95663954509870) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 1022431475763118118) (lf 3959873587) (lf 3959873587)) (node (lf 1810525) (lf 7969714098252183502870) (lf 1810525) (lf 1810525)) (lf 3178801)) (node (node (lf 6241296397) (lf 15435874358) (lf 6241296397) (lf 6241296397)) (node (lf 8389107765) (lf 855760899175251980) (lf 8389107765) (lf 8389107765)) (node (lf 909421) (lf 120956614574106) (lf 909421) (lf 909421)) (lf 3408241))) (node (node (node (lf 1335443) (lf 1035930177802911802) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 1026933971449659468) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 1153006176531857422) (lf 5302231115) (lf 5302231115)) (node (lf 1126035161941164210) (lf 7674692302657953431590) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 81605370723245044590043142) (lf 7600896314765679738910) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 8707709974640019669132) (lf 1022401787874983958) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14832836805) (lf 846766893925957652) (lf 14832836805) (lf 14832836805)) (node (lf 1153061709118554302) (lf 17181425726) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 3825410069) (lf 8486430111093989425198) (lf 3825410069) (lf 3825410069)) (node (lf 103916265447589) (lf 1022435875017654328) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287299617) (lf 7674692293861860409366) (lf 53332287299617) (lf 53332287299617)) (lf 3473723)) (node (node (lf 88521357615255) (lf 125356808634426) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216705583) (lf 84671790792716) (lf 69823216705583) (lf 69823216705583)) (node (lf 1958059) (lf 8560036935707285307424) (lf 1958059) (lf 1958059)) (lf 3473789))) (node (node (node (lf 1171591) (lf 786439) (lf 1171591) (lf 1171591)) (node (lf 15637815465) (lf 1135024762163822678) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947140) (lf 7674638246268285353998) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17249001705) (lf 8117414165925346115632) (lf 17249001705) (lf 17249001705))) (node (node (lf 2214731791) (lf 9298086841542593069086) (lf 2214731791) (lf 2214731791)) (node (lf 105015240155279) (lf 1022438072027676698) (lf 105015240155279) (lf 105015240155279)) (node (lf 135804250415255) (lf 12616957972) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326217) (lf 8560262142076933308496) (lf 3326217) (lf 3326217))) (node (node (lf 6107389979) (lf 837768493180338228) (lf 6107389979) (lf 6107389979)) (node (lf 11511025036863824265240) (lf 140752723673156) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 107598678076773038304280644) (lf 1153049058022850582) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490127)) (node (node (lf 6509830175) (lf 1135009369001033786) (lf 6509830175) (lf 6509830175)) (node (lf 5570601027) (lf 6494001588452941152268) (lf 5570601027) (lf 5570601027)) (node (lf 7315497005) (lf 7674692299359418548256) (lf 7315497005) (lf 7315497005)) (lf 927828393717252126))) (node (node (node (lf 1384593) (lf 17046683653) (lf 1384593) (lf 1384593)) (node (lf 12550758563) (lf 1022413881831981068) (lf 12550758563) (lf 12550758563)) (node (lf 1071971074416656526) (lf 120955809267726) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1040507) (lf 8560136028093227171896) (lf 1040507) (lf 1040507))) (node (node (lf 11879587985) (lf 126455380754476) (lf 11879587985) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 140752723378208) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777865) (lf 1044956066809085972) (lf 1777865) (lf 1777865)) (lf 3490079)) (node (node (lf 2214813709) (lf 963869282746941492) (lf 2214813709) (lf 2214813709)) (node (lf 105015911211163) (lf 140754334482524) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076870068535266394310) (lf 8117396139432208695322) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3514795)) (node (node (lf 12013887651) (lf 13825343566) (lf 12013887651) (lf 12013887651)) (node (lf 118211393167559) (lf 8117423153333391573004) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114718439) (lf 118757993938976) (lf 17114718439) (lf 17114718439)) (lf 1135001673023848492)))) (node (node (node (node (lf 286731) (lf 119855693643830) (lf 286731) (lf 286731)) (node (lf 56628003266595) (lf 17046683744) (lf 56628003266595) (lf 56628003266595)) (node (lf 7047159881) (lf 5903633721598635327502) (lf 7047159881) (lf 7047159881)) (node (lf 811059) (lf 17181212708) (lf 811059) (lf 811059))) (node (node (lf 5167751181) (lf 125353251962980) (lf 5167751181) (lf 5167751181)) (node (lf 130304007577765) (lf 124805710135316) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761491) (lf 738678302235164692) (lf 1761491) (lf 1761491)) (node (lf 2089087) (lf 8560226102284798001212) (lf 2089087) (lf 2089087))) (node (node (lf 118208171548823) (lf 113261375242286) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824099) (lf 140752723427366) (lf 12550824099) (lf 12550824099)) (node (lf 68725718605901) (lf 1153009475603660822) (lf 68725718605901) (lf 68725718605901)) (lf 3473717)) (node (node (lf 1302559) (lf 6443073590) (lf 1302559) (lf 1302559)) (node (lf 139100906021037) (lf 9395404812) (lf 139100906021037) (lf 139100906021037)) (node (lf 909387) (lf 17181130778) (lf 909387) (lf 909387)) (lf 3506545))) (node (node (node (lf 1089541) (lf 13825515598) (lf 1089541) (lf 1089541)) (node (lf 7046766629) (lf 125351037239372) (lf 7046766629) (lf 7046766629)) (node (lf 5302214667) (lf 7231844330904412749838) (lf 5302214667) (lf 5302214667)) (node (lf 8523800679) (lf 1153025969352065062) (lf 8523800679) (lf 8523800679))) (node (node (lf 113811198713999) (lf 117658348077086) (lf 113811198713999) (lf 113811198713999)) (node (lf 26941189349391) (lf 1022425977131155478) (lf 26941189349391) (lf 26941189349391)) (node (lf 14765670596) (lf 990883183660941332) (lf 14765670596) (lf 14765670596)) (node (lf 3162371) (lf 1153035866970128452) (lf 3162371) (lf 3162371))) (node (node (lf 5973155865) (lf 963865984212058158) (lf 5973155865) (lf 5973155865)) (node (lf 103366241173668) (lf 1022425979681292348) (lf 103366241173668) (lf 103366241173668)) (node (lf 1585320401054597152) (lf 104463671476246) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3547567)) (node (node (lf 105014166282391) (lf 139650460008506) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216672799) (lf 6789122472035066576908) (lf 69823216672799) (lf 69823216672799)) (node (lf 1663147) (lf 7674638256163890004000) (lf 1663147) (lf 1663147)) (lf 3383707))) (node (node (node (lf 204817) (lf 15301640199) (lf 204817) (lf 204817)) (node (lf 3959791659) (lf 1144034160576036954) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939107644646129676) (lf 101164599672846) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577798329) (lf 104465416306736) (lf 16577798329) (lf 16577798329))) (node (node (lf 3288473613) (lf 98967589650476) (lf 3288473613) (lf 3288473613)) (node (lf 131404458746023) (lf 1022408385615937568) (lf 131404458746023) (lf 131404458746023)) (node (lf 972895731106496662) (lf 12751192084) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3244303) (lf 1153042464845299792) (lf 3244303) (lf 3244303))) (node (node (lf 102815008776331) (lf 119858847760436) (lf 102815008776331) (lf 102815008776331)) (node (lf 101716906541208) (lf 140752723689542) (lf 101716906541208) (lf 101716906541208)) (node (lf 128108474179749) (lf 7674566195271317061658) (lf 128108474179749) (lf 128108474179749)) (lf 3277145)) (node (node (lf 88521290481808) (lf 14630469708) (lf 88521290481808) (lf 88521290481808)) (node (lf 13624729795) (lf 7674638245168773726220) (lf 13624729795) (lf 13624729795)) (node (lf 138554371768492) (lf 1153024869437767712) (lf 138554371768492) (lf 138554371768492)) (lf 1035914784640122910))) (node (node (node (lf 1646761) (lf 117656670355532) (lf 1646761) (lf 1646761)) (node (lf 33538393350181) (lf 1022435872064864268) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750412365) (lf 1153049057485979662) (lf 53331750412365) (lf 53331750412365)) (node (lf 2089211) (lf 1153025970560024632) (lf 2089211) (lf 2089211))) (node (node (lf 1204243) (lf 94564443062316) (lf 1204243) (lf 1204243)) (node (lf 97318524526761) (lf 1022418281489170468) (lf 97318524526761) (lf 97318524526761)) (node (lf 12765696388745191374874) (lf 5903651740395191353366) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3195173)) (node (node (lf 4093861909) (lf 9298140896832749518900) (lf 4093861909) (lf 4093861909)) (node (lf 9224227824150619963546) (lf 639588114242846732) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1908841) (lf 8117414153830718210074) (lf 1908841) (lf 1908841)) (lf 3359079)) (node (node (lf 55528894341157) (lf 14362083414) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023109831) (lf 1153029266142167052) (lf 127008023109831) (lf 127008023109831)) (node (lf 17114718383) (lf 1153042461624074272) (lf 17114718383) (lf 17114718383)) (lf 11678031918)))) (node (node (node (node (lf 1138821) (lf 126452897726518) (lf 1138821) (lf 1138821)) (node (lf 127005338427555) (lf 139653278580836) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012103) (lf 1153003977508569102) (lf 15638012103) (lf 15638012103)) (node (lf 2023635) (lf 8117360117232259432486) (lf 2023635) (lf 2023635))) (node (node (lf 79174300680324) (lf 95668115193886) (lf 79174300680324) (lf 79174300680324)) (node (lf 103915460010125) (lf 124807857881108) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698602707) (lf 846764694902669332) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884832075838) (lf 1153042463503122492) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 963853893275631750) (lf 125356003328046) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33538930286629) (lf 1022431476434206768) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510321741) (lf 6936768487716607623190) (lf 6510321741) (lf 6510321741)) (lf 3522871)) (node (node (lf 18144022421519) (lf 119853210615862) (lf 18144022421519) (lf 18144022421519)) (node (lf 138551150198956) (lf 6936651388628737638412) (lf 138551150198956) (lf 138551150198956)) (node (lf 109412288176133264657432618) (lf 6789140497428692369440) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3252619))) (node (node (node (lf 565253) (lf 14362386518) (lf 565253) (lf 565253)) (node (lf 11342766245) (lf 139646433230924) (lf 11342766245) (lf 11342766245)) (node (lf 14698504387) (lf 8560009904213916385294) (lf 14698504387) (lf 14698504387)) (node (lf 7986798647) (lf 120957419880486) (lf 7986798647) (lf 7986798647))) (node (node (lf 113811198828687) (lf 126454441230366) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637770711055) (lf 1022407285701640218) (lf 34637770711055) (lf 34637770711055)) (node (lf 48934106587159) (lf 990888681219162132) (lf 48934106587159) (lf 48934106587159)) (node (lf 3514795) (lf 1153042464039993412) (lf 3514795) (lf 3514795))) (node (node (lf 12416458905) (lf 95665028595758) (lf 12416458905) (lf 12416458905)) (node (lf 34638441930775) (lf 140752723607612) (lf 34638441930775) (lf 34638441930775)) (node (lf 843875) (lf 8117504223624242528278) (lf 843875) (lf 843875)) (lf 3375437)) (node (node (lf 105014031999119) (lf 7896134307331279798330) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551866527) (lf 8117288045344570212364) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389533805) (lf 1153018272367902752) (lf 8389533805) (lf 8389533805)) (lf 3506559))) (node (node (node (lf 1253511) (lf 15435874311) (lf 1253511) (lf 1253511)) (node (lf 3959775243) (lf 1144040757645934694) (lf 3959775243) (lf 3959775243)) (node (lf 12322920481182758551622) (lf 8117423154432903200782) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17248755897) (lf 114361021104176) (lf 17248755897) (lf 17248755897))) (node (node (lf 5436219409) (lf 102266124582956) (lf 5436219409) (lf 5436219409)) (node (lf 8781442908838841073806) (lf 1022421579755667488) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1777753) (lf 13288128532) (lf 1777753) (lf 1777753)) (node (lf 3277077) (lf 17181638744) (lf 3277077) (lf 3277077))) (node (node (lf 120409073868939) (lf 12080513076) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178124558541550600218) (lf 1044959922079203408) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1062975421309026468) (lf 1153009475872096282) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3473755)) (node (node (lf 88521290481808) (lf 917580) (lf 88521290481808) (lf 88521290481808)) (node (lf 1613893) (lf 7674674273965792755724) (lf 1613893) (lf 1613893)) (node (lf 7584211023) (lf 7305793446681575456800) (lf 7584211023) (lf 7584211023)) (lf 11543814188))) (node (node (node (lf 1812062219) (lf 125353251864652) (lf 1812062219) (lf 1812062219)) (node (lf 90671650296583557193433100) (lf 140754333827084) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 62128917192783) (lf 972859988789870612) (lf 62128917192783) (lf 62128917192783)) (node (lf 14020088513050675347548) (lf 118759604551736) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10403111059) (lf 963864884700430380) (lf 10403111059) (lf 10403111059)) (node (lf 797232803100295312) (lf 1044959919126413348) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 121510733439179) (lf 8117261029244364079126) (lf 121510733439179) (lf 121510733439179)) (lf 3260711)) (node (node (lf 6241624091) (lf 12482723894) (lf 6241624091) (lf 6241624091)) (node (lf 33539064504365) (lf 78074720927756) (lf 33539064504365) (lf 33539064504365)) (node (lf 62129454243913) (lf 104463939911706) (lf 62129454243913) (lf 62129454243913)) (lf 3539303)) (node (node (lf 99517413499043) (lf 138552827412566) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489772093574) (lf 1153035863212032012) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13577312605488510992464) (lf 6936768495413189017636) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 963865986695086126)))) (node (node (node (node (lf 1204359) (lf 12483354682) (lf 1204359) (lf 1204359)) (node (lf 1035923583082487942) (lf 16912449648) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564335817) (lf 7010456380421731205134) (lf 14564335817) (lf 14564335817)) (node (lf 2056371) (lf 7674674288259443916838) (lf 2056371) (lf 2056371))) (node (node (lf 43433863667727) (lf 86867861487646) (lf 43433863667727) (lf 43433863667727)) (node (lf 6936768500368374268044) (lf 1859604) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698569875) (lf 990879885126008852) (lf 14698569875) (lf 14698569875)) (node (lf 141304358887615) (lf 114361960628286) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2214797335) (lf 139649654702126) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025198314593337380) (lf 140752723509296) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16913244378) (lf 7969822184643240591382) (lf 16913244378) (lf 16913244378)) (lf 3309881)) (node (node (lf 34636696870935) (lf 113262180548666) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638576148527) (lf 6789095450437302304780) (lf 34638576148527) (lf 34638576148527)) (node (lf 1941675) (lf 8560027928508030550048) (lf 1941675) (lf 1941675)) (lf 3375485))) (node (node (node (lf 122887) (lf 14630821978) (lf 122887) (lf 122887)) (node (lf 11879653541) (lf 1026933971449806926) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140421) (lf 8117315068041846112270) (lf 51132727140421) (lf 51132727140421)) (node (lf 2023639) (lf 8560118009296671146032) (lf 2023639) (lf 2023639))) (node (node (lf 7600842271574581174406) (lf 927828389892030494) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 91277957943849737030778894) (lf 1022420479841370138) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12618104419557713788998) (lf 1044936275599491092) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3211529) (lf 118760544075846) (lf 3211529) (lf 3211529))) (node (node (lf 3959676955) (lf 981883680853508148) (lf 3959676955) (lf 3959676955)) (node (lf 93696104703966975552176150) (lf 1044959920871243838) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1859747) (lf 120956346138646) (lf 1859747) (lf 1859747)) (lf 3359055)) (node (node (lf 855771900802187406) (lf 981886979791339578) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 139650796044446) (lf 6493992581253686394892) (lf 139650796044446) (lf 139650796044446)) (node (lf 7315693645) (lf 101165807632416) (lf 7315693645) (lf 7315693645)) (lf 10604290078))) (node (node (node (lf 1253509) (lf 917511) (lf 1253509) (lf 1253509)) (node (lf 11611234443) (lf 1022401787203895308) (lf 11611234443) (lf 11611234443)) (node (lf 12322920480632667160590) (lf 114358739402766) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 140753998905528) (lf 120958090969136) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 14026940559) (lf 117659287601196) (lf 14026940559) (lf 14026940559)) (node (lf 1450033) (lf 1022435873407041568) (lf 1450033) (lf 1450033)) (node (lf 1549287205854838808) (lf 140751447654420) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3277079)) (node (node (lf 981886983952621706) (lf 981883680853688372) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 105016045559963) (lf 140752723837016) (lf 105016045559963) (lf 105016045559963)) (node (lf 108203214782563297027211302) (lf 8117360110635189665818) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375457)) (node (node (lf 11208532131) (lf 119860592590926) (lf 11208532131) (lf 11208532131)) (node (lf 1026930679425286276) (lf 7674692288364302270476) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927727) (lf 8117504229121800667168) (lf 7449927727) (lf 7449927727)) (lf 981879285692973100))) (node (node (node (lf 13624254603) (lf 981902375437156438) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 1022408384407977998) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027440328) (lf 828746997589819412) (lf 14027440328) (lf 14027440328)) (node (lf 114852565098911132447113276) (lf 7969849227131725791292) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14161240211) (lf 1144008871808598060) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 1022420480646676518) (lf 1466419) (lf 1466419)) (node (lf 1126020867820241050) (lf 6493974572352735019030) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3506477)) (node (node (lf 4093911053) (lf 14362001462) (lf 4093911053) (lf 4093911053)) (node (lf 68723570860077) (lf 747674506507747340) (lf 68723570860077) (lf 68723570860077)) (node (lf 13282128667113555558440) (lf 8117504225823265783834) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3457387)) (node (node (lf 125905692598437) (lf 126458467762266) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436416071) (lf 17181016076) (lf 5436416071) (lf 5436416071)) (node (lf 974965) (lf 1153018272636338212) (lf 974965) (lf 974965)) (lf 98964972601396))))) (node (node (node (node (node (lf 155653) (lf 1089590) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 15435874400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028805) (lf 990869989521260558) (lf 7047028805) (lf 7047028805)) (node (lf 974931) (lf 7674728330355460833316) (lf 974931) (lf 974931))) (node (node (lf 13624369291) (lf 125353251864672) (lf 13624369291) (lf 13624369291)) (node (lf 103915460059277) (lf 124804904730644) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027391120) (lf 10334978068) (lf 14027391120) (lf 14027391120)) (node (lf 1153060609606910140) (lf 108864268189756) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 47832447049751) (lf 102266258800686) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550840499) (lf 1022435873809694758) (lf 12550840499) (lf 12550840499)) (node (lf 53332555817037) (lf 8117288050842128351254) (lf 53332555817037) (lf 53332555817037)) (lf 3211569)) (node (node (lf 6241624085) (lf 917558) (lf 6241624085) (lf 6241624085)) (node (lf 8389107757) (lf 882782497342128140) (lf 8389107757) (lf 8389107757)) (node (lf 893027) (lf 8560280126788628873242) (lf 893027) (lf 893027)) (lf 3441009))) (node (node (node (lf 1597587) (lf 102263507779642) (lf 1597587) (lf 1597587)) (node (lf 3825541159) (lf 117654187327564) (lf 3825541159) (lf 3825541159)) (node (lf 5167996995) (lf 6125039686479826386958) (lf 5167996995) (lf 5167996995)) (node (lf 8389566565) (lf 7674701309857208188966) (lf 8389566565) (lf 8389566565))) (node (node (lf 96216999387275) (lf 837756398552432670) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709976289488437388) (lf 1022405086409916438) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 120960776290500) (lf 936838887815544852) (lf 120960776290500) (lf 120960776290500)) (node (lf 1148555360443678910) (lf 7969930296323065118788) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 5972893717) (lf 927837188266770478) (lf 5972893717) (lf 5972893717)) (node (lf 846777897163571364) (lf 1022438074040942648) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1585320401323098192) (lf 103364159832086) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3506491)) (node (node (lf 88521357615247) (lf 126456320278586) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216705567) (lf 1153006176397639692) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859787) (lf 6789194540624220913696) (lf 1859787) (lf 1859787)) (lf 3506557))) (node (node (node (lf 1237127) (lf 1106016) (lf 1237127) (lf 1237127)) (node (lf 15637881001) (lf 1026940568519573594) (lf 15637881001) (lf 15637881001)) (node (lf 100344237589254090412032012) (lf 8117360104038119899150) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17249001689) (lf 103365904662576) (lf 17249001689) (lf 17249001689))) (node (node (lf 3288473615) (lf 1144001175227203614) (lf 3288473615) (lf 3288473615)) (node (lf 131404458762415) (lf 15234973722) (lf 131404458762415) (lf 131404458762415)) (node (lf 118211661586583) (lf 1044938474622779412) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195149) (lf 1153040265822011472) (lf 3195149) (lf 3195149))) (node (node (lf 50031738740763) (lf 12080218164) (lf 50031738740763) (lf 50031738740763)) (node (lf 1405154423310975000) (lf 1022431477910601798) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 107598678076773038304280612) (lf 6493974574551758274586) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424599)) (node (node (lf 53328528793625) (lf 1144016568389992506) (lf 53328528793625) (lf 53328528793625)) (node (lf 5570617411) (lf 8117315066942334484492) (lf 5570617411) (lf 5570617411)) (node (lf 16980484325) (lf 8117414157129253093408) (lf 16980484325) (lf 16980484325)) (lf 963857190736281630))) (node (node (node (lf 1646737) (lf 17046741118) (lf 1646737) (lf 1646737)) (node (lf 12550758539) (lf 1022418279878557708) (lf 12550758539) (lf 12550758539)) (node (lf 1071971074416623758) (lf 1153042460416114702) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1007707) (lf 7674701319752812838968) (lf 1007707) (lf 1007707))) (node (node (lf 14027071633) (lf 11543642156) (lf 14027071633) (lf 14027071633)) (node (lf 91882494582086001678942224) (lf 140754333990944) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1777817) (lf 140752253059092) (lf 1777817) (lf 1777817)) (lf 3522847)) (node (node (lf 4093911067) (lf 9298122882434240004148) (lf 4093911067) (lf 4093911067)) (node (lf 102816351084699) (lf 15571116136) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076870068535266394278) (lf 1153022670011826202) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391845)) (node (node (lf 8338730055520019054755) (lf 138552290541646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393151171) (lf 104463000387596) (lf 118211393151171) (lf 118211393151171)) (node (lf 16040911055) (lf 1153040262600785952) (lf 16040911055) (lf 16040911055)) (lf 95666437537838)))) (node (node (node (node (lf 548875) (lf 8926265398) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 126459138850916) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 6124994650483552600078) (lf 13490512069) (lf 13490512069)) (node (lf 679987) (lf 6789194543922755797030) (lf 679987) (lf 679987))) (node (node (lf 81000834017446539126980612) (lf 1135032459349426276) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 124806918242324) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794259) (lf 747685501624123412) (lf 1794259) (lf 1794259)) (node (lf 1720444884832141422) (lf 118759872987196) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 118208171532435) (lf 117659421818926) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824083) (lf 1022418282294476848) (lf 12550824083) (lf 12550824083)) (node (lf 6241869901) (lf 7305658333195195957270) (lf 6241869901) (lf 6241869901)) (lf 3408183)) (node (node (lf 18144022454295) (lf 963883575726948406) (lf 18144022454295) (lf 18144022454295)) (node (lf 139100905971885) (lf 1044912086343385100) (lf 139100905971885) (lf 139100905971885)) (node (lf 909355) (lf 1153049058291286042) (lf 909355) (lf 909355)) (lf 3359091))) (node (node (node (lf 106501) (lf 13825064967) (lf 106501) (lf 106501)) (node (lf 3825606697) (lf 126450683084876) (lf 3825606697) (lf 3825606697)) (node (lf 13893198019) (lf 7674566188674247294990) (lf 13893198019) (lf 13893198019)) (node (lf 8523800663) (lf 8117504232420335550502) (lf 8523800663) (lf 8523800663))) (node (node (lf 96217938911371) (lf 119857371365406) (lf 96217938911371) (lf 96217938911371)) (node (lf 34637904994343) (lf 1022431474689376278) (lf 34637904994343) (lf 34637904994343)) (node (lf 14765719748) (lf 828759092217905172) (lf 14765719748) (lf 14765719748)) (node (lf 3195139) (lf 8560262135479863541828) (lf 3195139) (lf 3195139))) (node (node (lf 10805780631) (lf 9298122879135705120814) (lf 10805780631) (lf 10805780631)) (node (lf 103366442524836) (lf 1022431477239513148) (lf 103366442524836) (lf 103366442524836)) (node (lf 12986944727638820388896) (lf 1153025968278323222) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3227973)) (node (node (lf 105014166282383) (lf 927843783054819386) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216607263) (lf 6936696424625011425292) (lf 69823216607263) (lf 69823216607263)) (node (lf 9224444023323630321834) (lf 8117360113933724549152) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3408255))) (node (node (node (lf 335889) (lf 15301927012) (lf 335889) (lf 335889)) (node (lf 3154468899) (lf 1144040757645852768) (lf 3154468899) (lf 3154468899)) (node (lf 100344827939109294114897932) (lf 7010609502809062080526) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577667257) (lf 1153025970023153712) (lf 16577667257) (lf 16577667257))) (node (node (lf 5435957261) (lf 8043591158634331406380) (lf 5435957261) (lf 5435957261)) (node (lf 131404458745999) (lf 1022413883174158368) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108004270019068054) (lf 140750239547412) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3260687) (lf 17181573200) (lf 3260687) (lf 3260687))) (node (node (lf 120407194820747) (lf 12080382004) (lf 120407194820747) (lf 120407194820747)) (node (lf 1531963) (lf 1022435876628267088) (lf 1531963) (lf 1531963)) (node (lf 1062977070778040516) (lf 8117288053041151606810) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3359067)) (node (node (lf 88521290481808) (lf 786508) (lf 88521290481808) (lf 88521290481808)) (node (lf 14161600707) (lf 8117360102938608271372) (lf 14161600707) (lf 14161600707)) (node (lf 1957999) (lf 8117423164328507850784) (lf 1957999) (lf 1957999)) (lf 1035914784774340638))) (node (node (node (lf 7379454317793767374980) (lf 119855693643852) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 1022438071088152588) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434573) (lf 720658405899026452) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056411) (lf 108863999754296) (lf 2056411) (lf 2056411))) (node (node (lf 1543675923) (lf 94565516804140) (lf 1543675923) (lf 1543675923)) (node (lf 97318524526737) (lf 1022420480512458788) (lf 97318524526737) (lf 97318524526737)) (node (lf 12765696388745191309338) (lf 6493947550754970746902) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3227941)) (node (node (lf 6241345557) (lf 98963563479092) (lf 6241345557) (lf 6241345557)) (node (lf 9224218816401005428890) (lf 5903597691702104670220) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 62129454243941) (lf 103364428267546) (lf 62129454243941) (lf 62129454243941)) (lf 3408231)) (node (node (lf 88253503491431971867082756) (lf 125358687682646) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7896134315035445444742) (lf 8117504218126684389388) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040714415) (lf 17181179936) (lf 16040714415) (lf 16040714415)) (lf 11677319175)))) (node (node (node (node (lf 1204357) (lf 8926396470) (lf 1204357) (lf 1204357)) (node (lf 783718705347707014) (lf 15435956326) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027399365) (lf 5903651735997144842254) (lf 14027399365) (lf 14027399365)) (node (lf 2023603) (lf 96768163708966) (lf 2023603) (lf 2023603))) (node (node (lf 94567463469188) (lf 98966650126366) (lf 94567463469188) (lf 94567463469188)) (node (lf 130304812884133) (lf 124808529051668) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134467) (lf 855771894291628052) (lf 14430134467) (lf 14430134467)) (node (lf 14093884496544902529086) (lf 127555966140476) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 963857191877664902) (lf 126455514972206) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 33538930286613) (lf 1022438073504071728) (lf 33538930286613) (lf 33538930286613)) (node (lf 8389402717) (lf 96767089967126) (lf 8389402717) (lf 8389402717)) (lf 3211577)) (node (node (lf 34636831121431) (lf 7516979254) (lf 34636831121431) (lf 34636831121431)) (node (lf 1135011022429913260) (lf 8117243009348296425484) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1958125) (lf 6936714450018637217824) (lf 1958125) (lf 1958125)) (lf 3449251))) (node (node (node (lf 1155205) (lf 14362001415) (lf 1155205) (lf 1155205)) (node (lf 11879653543) (lf 1135032458745249868) (lf 11879653543) (lf 11879653543)) (node (lf 14698504331) (lf 1153009475066789902) (lf 14698504331) (lf 14698504331)) (node (lf 7986667575) (lf 1153042462026727462) (lf 7986667575) (lf 7986667575))) (node (node (lf 6420178585566483398790) (lf 10604118046) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943850287122169894) (lf 1022408385213284378) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 65426915254343) (lf 140749299908628) (lf 65426915254343) (lf 65426915254343)) (node (lf 3547567) (lf 114362497499206) (lf 3547567) (lf 3547567))) (node (node (lf 14563942553) (lf 1144009971320225838) (lf 14563942553) (lf 14563942553)) (node (lf 31339772698647) (lf 1022431477373730878) (lf 31339772698647) (lf 31339772698647)) (node (lf 1876195) (lf 114359276273686) (lf 1876195) (lf 1876195)) (lf 3391821)) (node (node (lf 7010483411371519295630) (lf 927843784262795322) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 140200551768223) (lf 87970325725196) (lf 140200551768223) (lf 140200551768223)) (node (lf 7584194637) (lf 6936804522011184791584) (lf 7584194637) (lf 7584194637)) (lf 3539327))) (node (node (node (lf 1384583) (lf 15436144742) (lf 1384583) (lf 1384583)) (node (lf 11745468587) (lf 124805710831654) (lf 11745468587) (lf 11745468587)) (node (lf 100949364581849158054887438) (lf 104463134605326) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15638143161) (lf 1153035865627951152) (lf 15638143161) (lf 15638143161))) (node (node (lf 9731956877) (lf 837764095133827116) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959783715651726) (lf 1022424878290599968) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53332287348809) (lf 990906273405468692) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293461) (lf 17181671516) (lf 3293461) (lf 3293461))) (node (node (lf 837756402512576650) (lf 138550545711156) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178115550791936065562) (lf 140752723771472) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 57731273252903) (lf 6936714446720102334490) (lf 57731273252903) (lf 57731273252903)) (lf 3490139)) (node (node (lf 10805772432) (lf 16912449612) (lf 10805772432) (lf 10805772432)) (node (lf 11953832472922519257092) (lf 8117396131735627300876) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7584210991) (lf 7674728328156437577760) (lf 7584210991) (lf 7584210991)) (lf 11543830572))) (node (node (node (lf 9597722763) (lf 138547391594572) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 124804099375118) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62127843434513) (lf 10066509844) (lf 62127843434513) (lf 62127843434513)) (node (lf 14020088513050675347516) (lf 120958627840056) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12013723795) (lf 981879283209945132) (lf 12013723795) (lf 12013723795)) (node (lf 97318457409680) (lf 140752723410980) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510733439131) (lf 84672461881366) (lf 121510733439131) (lf 121510733439131)) (lf 3375405)) (node (node (lf 2214764557) (lf 102261024309302) (lf 2214764557) (lf 2214764557)) (node (lf 4094124085) (lf 693631310173995020) (lf 4094124085) (lf 4094124085)) (node (lf 62129454243881) (lf 1153025968546758682) (lf 62129454243881) (lf 62129454243881)) (lf 3342697)) (node (node (lf 125905692565667) (lf 139652339056726) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 1153040261258608652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577312605488510992432) (lf 7010555471708161441828) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 95666572099630)))) (node (node (node (node (lf 1204363) (lf 102263507484730) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 17046683760) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638077641) (lf 8117261024846317568014) (lf 15638077641) (lf 15638077641)) (node (lf 1859795) (lf 8117396146029278461990) (lf 1859795) (lf 1859795))) (node (node (lf 81604190059559036492267526) (lf 1026907583170396190) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8707709976289488486564) (lf 127558583386132) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14832836819) (lf 10737680404) (lf 14832836819) (lf 14832836819)) (node (lf 1153061709118619886) (lf 120959030493246) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 3825410071) (lf 927837185985052718) (lf 3825410071) (lf 3825410071)) (node (lf 103916265447603) (lf 1022420481854636088) (lf 103916265447603) (lf 103916265447603)) (node (lf 53332555800657) (lf 8117396137233185439766) (lf 53332555800657) (lf 53332555800657)) (lf 3359035)) (node (node (lf 34636696870927) (lf 117660227125306) (lf 34636696870927) (lf 34636696870927)) (node (lf 34638576148511) (lf 6936669403027247153164) (lf 34638576148511) (lf 34638576148511)) (node (lf 1958115) (lf 6789149504627947126816) (lf 1958115) (lf 1958115)) (lf 3391869))) (node (node (node (lf 188423) (lf 14630469639) (lf 188423) (lf 188423)) (node (lf 12416524453) (lf 113257214640206) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 91268994875406) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114783975) (lf 7010609521500759752752) (lf 17114783975) (lf 17114783975))) (node (node (lf 7600842271574514024582) (lf 86867861667870) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015240155307) (lf 1022425977399590938) (lf 105015240155307) (lf 105015240155307)) (node (lf 12618104419557713690646) (lf 855787287454646292) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3227913) (lf 1153040265150922822) (lf 3227913) (lf 3227913))) (node (node (lf 6107160603) (lf 102266661453876) (lf 6107160603) (lf 6107160603)) (node (lf 93696104730988573316399126) (lf 1022431477776384068) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1876069) (lf 1153042460952985622) (lf 1876069) (lf 1876069)) (lf 3408207)) (node (node (lf 855771900802154638) (lf 9298140900131284402234) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1144019321196232862) (lf 6936714439023520940044) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7315693613) (lf 8560118000500578123808) (lf 7315693613) (lf 7315693613)) (lf 10603446279))) (node (node (node (lf 1384581) (lf 1106032) (lf 1384581) (lf 1384581)) (node (lf 11745452195) (lf 1022405085738827788) (lf 11745452195) (lf 11745452195)) (node (lf 114912858267791) (lf 1153035863346249742) (lf 114912858267791) (lf 114912858267791)) (node (lf 135255501242552) (lf 1153042462697816112) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 10805715085) (lf 119858310889516) (lf 10805715085) (lf 10805715085)) (node (lf 62125695688749) (lf 1022438072430329888) (lf 62125695688749) (lf 62125695688749)) (node (lf 1549291054346862616) (lf 14496235540) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3293463)) (node (node (lf 981886983751221386) (lf 98962489573428) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916399648923) (lf 15235514460) (lf 103916399648923) (lf 103916399648923)) (node (lf 135805324288167) (lf 96767358402586) (lf 135805324288167) (lf 135805324288167)) (lf 3408225)) (node (node (lf 11476967587) (lf 13825212494) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 8117414146134136815628) (lf 1630279) (lf 1630279)) (node (lf 8523735119) (lf 114359947362336) (lf 8523735119) (lf 8523735119)) (lf 94566926254124))) (node (node (node (lf 10403045515) (lf 117656670437462) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292645) (lf 1022413881966198798) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912791167120) (lf 846761396367736852) (lf 114912791167120) (lf 114912791167120)) (node (lf 141304224653533) (lf 8117423179721670639676) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 945853788618670227) (lf 98967723868206) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 3691421747) (lf 1022421580158320678) (lf 3691421747) (lf 3691421747)) (node (lf 1126020867820175514) (lf 6789122477532624715798) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3408175)) (node (node (lf 6241394701) (lf 14630469686) (lf 6241394701) (lf 6241394701)) (node (lf 8389107771) (lf 792710503452540940) (lf 8389107771) (lf 8389107771)) (node (lf 15638257893) (lf 114359544709146) (lf 15638257893) (lf 15638257893)) (lf 3506539)) (node (node (lf 125906229502117) (lf 14630649946) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286983) (lf 1153049057351761932) (lf 5973286983) (lf 5973286983)) (node (lf 958563) (lf 7674674287159932289060) (lf 958563) (lf 958563)) (lf 981883683739484212))))) (node (node (node (node (node (lf 286727) (lf 8926101558) (lf 286727) (lf 286727)) (node (lf 8412526040113757855876) (lf 917600) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973352521) (lf 9529622542) (lf 5973352521) (lf 5973352521)) (node (lf 974899) (lf 1153035864822644772) (lf 974899) (lf 974899))) (node (node (lf 7453250302387237781643) (lf 126452763508832) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511141) (lf 124805307432980) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728595) (lf 1044919782924828692) (lf 1728595) (lf 1728595)) (node (lf 1153060609606779068) (lf 8117504244514963456060) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 84022336846697872777953286) (lf 837765194645454894) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170915) (lf 15235072038) (lf 12148170915) (lf 12148170915)) (node (lf 68725987057755) (lf 87970996813846) (lf 68725987057755) (lf 68725987057755)) (lf 3244337)) (node (node (lf 6241624077) (lf 16912449590) (lf 6241624077) (lf 6241624077)) (node (lf 103916399665325) (lf 936825693675880460) (lf 103916399665325) (lf 103916399665325)) (node (lf 893003) (lf 1153042461221421082) (lf 893003) (lf 893003)) (lf 3457393))) (node (node (node (lf 1597603) (lf 1089612) (lf 1597603) (lf 1597603)) (node (lf 7046766631) (lf 119853210615884) (lf 7046766631) (lf 7046766631)) (node (lf 6107537483) (lf 6493974567954688507918) (lf 6107537483) (lf 6107537483)) (node (lf 8389566517) (lf 8117423167627042734118) (lf 8389566517) (lf 8389566517))) (node (node (lf 96217938927759) (lf 10603823134) (lf 96217938927759) (lf 96217938927759)) (node (lf 1433647) (lf 1022418280549646358) (lf 1433647) (lf 1433647)) (node (lf 14765719762) (lf 792724797103849492) (lf 14765719762) (lf 14765719762)) (node (lf 17249067261) (lf 114362363281476) (lf 17249067261) (lf 17249067261))) (node (node (lf 3825475609) (lf 9298086850338686091310) (lf 3825475609) (lf 3825475609)) (node (lf 103366442524850) (lf 15235219512) (lf 103366442524850) (lf 103366442524850)) (node (lf 1585320401323098144) (lf 7674701301061115166742) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3522875)) (node (node (lf 105014166282395) (lf 12483166266) (lf 105014166282395) (lf 105014166282395)) (node (lf 34638307647519) (lf 6125039685380314759180) (lf 34638307647519) (lf 34638307647519)) (node (lf 1859755) (lf 6936768493214165762080) (lf 1859755) (lf 1859755)) (lf 3539325))) (node (node (node (lf 1368199) (lf 15301640197) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 119854284406874) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 96766553096206) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17249001657) (lf 1153024870511509552) (lf 17249001657) (lf 17249001657))) (node (node (lf 5435957263) (lf 9371981904228622581790) (lf 5435957263) (lf 5435957263)) (node (lf 105015105904807) (lf 140754333941786) (lf 105015105904807) (lf 105015105904807)) (node (lf 135804116066455) (lf 140750105313300) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162383) (lf 120960238452816) (lf 3162383) (lf 3162383))) (node (node (lf 102815008776339) (lf 113261777895476) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622761) (lf 1022435875957178438) (lf 12416622761) (lf 12416622761)) (node (lf 107598678076771388835266596) (lf 6936696432321592819738) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473751)) (node (node (lf 6509830169) (lf 13825065036) (lf 6509830169) (lf 6509830169)) (node (lf 13356277955) (lf 6936768482219049484300) (lf 13356277955) (lf 13356277955)) (node (lf 15906676909) (lf 103364830920736) (lf 15906676909) (lf 15906676909)) (lf 86870479077406))) (node (node (node (lf 1384601) (lf 17046683655) (lf 1384601) (lf 1384601)) (node (lf 6862972516324592599178) (lf 1022420478901846028) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1071970524325265550) (lf 127552879132686) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1007675) (lf 8117423177522647384120) (lf 1007675) (lf 1007675))) (node (node (lf 14027202705) (lf 138550008840236) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795094032) (lf 1022408385884373028) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1794139) (lf 2097172) (lf 1794139) (lf 1794139)) (lf 3522851)) (node (node (lf 6241394715) (lf 981883681256456244) (lf 6241394715) (lf 6241394715)) (node (lf 9224227824150620029098) (lf 2097379) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076843046387410583718) (lf 7010609509406131847194) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424613)) (node (node (lf 1351717) (lf 139651802185806) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 1153025967607234572) (lf 127007486173379) (lf 127007486173379)) (node (lf 16040911023) (lf 120957017227296) (lf 16040911023) (lf 16040911023)) (lf 837765197128482862)))) (node (node (node (node (lf 286739) (lf 9060483126) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 15301738596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399367) (lf 7010438366023221690382) (lf 14027399367) (lf 14027399367)) (node (lf 111830139851395718072385586) (lf 6936768496512700645414) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 95117487743115) (lf 94568603549726) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304812916909) (lf 124807186710548) (lf 130304812916909) (lf 130304812916909)) (node (lf 1728707) (lf 792721498568917012) (lf 1728707) (lf 1728707)) (node (lf 14093884496544902529086) (lf 120958896275516) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 711652314142883974) (lf 119858445107246) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 837768498751226002) (lf 1022420481317765168) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8389369947) (lf 7674593214670058078230) (lf 8389369947) (lf 8389369947)) (lf 3424567)) (node (node (lf 18144022454287) (lf 117654187327542) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916332548268) (lf 140746883760140) (lf 103916332548268) (lf 103916332548268)) (node (lf 811051) (lf 6125057710773940551712) (lf 811051) (lf 811051)) (lf 3391859))) (node (node (node (lf 172037) (lf 13825531982) (lf 172037) (lf 172037)) (node (lf 7046832169) (lf 7516979276) (lf 7046832169) (lf 7046832169)) (node (lf 14698537163) (lf 8117288046444081840142) (lf 14698537163) (lf 14698537163)) (node (lf 8523800631) (lf 114360350015526) (lf 8523800631) (lf 8523800631))) (node (node (lf 113810124955787) (lf 10603986974) (lf 113810124955787) (lf 113810124955787)) (node (lf 26941189316623) (lf 15234940950) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 846773490995822612) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 1153040265016705092) (lf 3260675) (lf 3260675))) (node (node (lf 12416393367) (lf 981880382721572910) (lf 12416393367) (lf 12416393367)) (node (lf 31339772796951) (lf 12617277500) (lf 31339772796951) (lf 31339772796951)) (node (lf 1859683) (lf 7674737329858134196246) (lf 1859683) (lf 1859683)) (lf 3342661)) (node (node (lf 105014032031895) (lf 102261024456762) (lf 105014032031895) (lf 105014032031895)) (node (lf 105015911243935) (lf 7010483400919983849484) (lf 105015911243935) (lf 105015911243935)) (node (lf 1941613) (lf 96767761055776) (lf 1941613) (lf 1941613)) (lf 3441023))) (node (node (node (lf 79791760605869320014184452) (lf 15435874309) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959808043) (lf 138546787516512) (lf 3959808043) (lf 3959808043)) (node (lf 1695823) (lf 7674692289463813898254) (lf 1695823) (lf 1695823)) (node (lf 17248887001) (lf 108863462883376) (lf 17248887001) (lf 17248887001))) (node (node (lf 3288604689) (lf 810742497369554988) (lf 3288604689) (lf 3288604689)) (node (lf 7010555477762724118670) (lf 1022418281220735008) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1108004270018969750) (lf 936856480001851412) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3293455) (lf 120960775323736) (lf 3293455) (lf 3293455))) (node (node (lf 120409073901723) (lf 125356405981236) (lf 120409073901723) (lf 120409073901723)) (node (lf 94905178124558541550665770) (lf 13959454800) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1062977070778040484) (lf 87971265249306) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3391835)) (node (node (lf 10805821592) (lf 15301640268) (lf 10805821592) (lf 10805821592)) (node (lf 14161633475) (lf 96766418878476) (lf 14161633475) (lf 14161633475)) (node (lf 7584211047) (lf 104464342564896) (lf 7584211047) (lf 7584211047)) (lf 1134993976442454046))) (node (node (node (lf 1138699) (lf 8926265420) (lf 1138699) (lf 1138699)) (node (lf 33538393350157) (lf 15234859020) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750412361) (lf 828744798566531092) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056379) (lf 8117504242315940200504) (lf 2056379) (lf 2056379))) (node (node (lf 5570207763) (lf 1135001672419475500) (lf 5570207763) (lf 5570207763)) (node (lf 797232803100295312) (lf 1022421580024102948) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 104576584816600607743361050) (lf 7010456384819777716246) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162407)) (node (node (lf 4093861901) (lf 1144013269855109172) (lf 4093861901) (lf 4093861901)) (node (lf 9224227823600260169882) (lf 7674485122781442850828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731273498697) (lf 1153024869035114522) (lf 57731273498697) (lf 57731273498697)) (lf 3424615)) (node (node (lf 88255274378863047984037892) (lf 126458199326806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 114358605185036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129722695761) (lf 1153049058693939232) (lf 62129722695761) (lf 62129722695761)) (lf 11678048302)))) (node (node (node (node (lf 1335429) (lf 138547391594550) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 138553901154406) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270277) (lf 6493947546356924235790) (lf 14564270277) (lf 14564270277)) (node (lf 2056419) (lf 8560081975002093977638) (lf 2056419) (lf 2056419))) (node (node (lf 94567664820356) (lf 7600869293167915466782) (lf 94567664820356) (lf 94567664820356)) (node (lf 130303739076749) (lf 124809065988116) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 936836688792256532) (lf 14430134419) (lf 14430134419)) (node (lf 141304358953199) (lf 17181409340) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 963857191810515078) (lf 11677859886) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 31339638464533) (lf 15235153968) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389369933) (lf 1153018271696814102) (lf 8389369933) (lf 8389369933)) (lf 3227961)) (node (node (lf 34636831121423) (lf 139646433230902) (lf 34636831121423) (lf 34636831121423)) (node (lf 138551150149804) (lf 82472767504396) (lf 138551150149804) (lf 138551150149804)) (node (lf 1941731) (lf 7674584212968361459744) (lf 1941731) (lf 1941731)) (lf 3187075))) (node (node (node (lf 1351813) (lf 14362402902) (lf 1351813) (lf 1351813)) (node (lf 12416524455) (lf 9298122896727891165262) (lf 12416524455) (lf 12416524455)) (node (lf 981897982089117834) (lf 6936723447322287325198) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2089207) (lf 17181229094) (lf 2089207) (lf 2089207))) (node (node (lf 7600770206283894702214) (lf 138549069316126) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 91277957943850287122169870) (lf 792718203456716826) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48934106488855) (lf 936849882931986452) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 8560226107782356140102) (lf 3383707) (lf 3383707))) (node (node (lf 14564139161) (lf 9298194936729743179822) (lf 14564139161) (lf 14564139161)) (node (lf 34638307581975) (lf 12751495230) (lf 34638307581975) (lf 34638307581975)) (node (lf 1892579) (lf 1153035863883120662) (lf 1892579) (lf 1892579)) (lf 3457357)) (node (node (lf 720663361889681550) (lf 927843785336537146) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 105015844126878) (lf 8560009903114404757516) (lf 105015844126878) (lf 105015844126878)) (node (lf 7584194605) (lf 7674674284960909033504) (lf 7584194605) (lf 7584194605)) (lf 1089543))) (node (node (node (lf 1646727) (lf 917509) (lf 1646727) (lf 1646727)) (node (lf 11611234467) (lf 124803965157388) (lf 11611234467) (lf 11611234467)) (node (lf 12322920481182758551566) (lf 1153025967741452302) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 140753999036632) (lf 118759067680816) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 10805715087) (lf 11543347244) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959783715618958) (lf 1022425977802244128) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53332287348761) (lf 13959299092) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162391) (lf 1153049062720471132) (lf 3162391) (lf 3162391))) (node (node (lf 981871590588432522) (lf 139650057355316) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 94905178124557991190806554) (lf 15235481688) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 108203214782563847118798918) (lf 8117315074638915878938) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539291)) (node (node (lf 2617548835) (lf 17046683724) (lf 2617548835) (lf 2617548835)) (node (lf 11953940559313576148996) (lf 101164465455116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8523735143) (lf 8560172043696106668064) (lf 8523735143) (lf 8523735143)) (lf 94566926090284))) (node (node (node (lf 10403029131) (lf 1035941172919189582) (lf 10403029131) (lf 10403029131)) (node (lf 90673421238059478307651596) (lf 1022401787338113038) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192781) (lf 720660604922314772) (lf 62128917192781) (lf 62128917192781)) (node (lf 14020088513050675216444) (lf 1153042463234687032) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14161207443) (lf 94565516967980) (lf 14161207443) (lf 14161207443)) (node (lf 97318457376912) (lf 1022413883576811558) (lf 97318457376912) (lf 97318457376912)) (node (lf 121510733373595) (lf 1153006177068728342) (lf 121510733373595) (lf 121510733373595)) (lf 3391789)) (node (node (lf 4093911061) (lf 622646) (lf 4093911061) (lf 4093911061)) (node (lf 68723570860085) (lf 720652908340871180) (lf 68723570860085) (lf 68723570860085)) (node (lf 62129454227529) (lf 1153029267081691162) (lf 62129454227529) (lf 62129454227529)) (lf 3359083)) (node (node (lf 125906229436579) (lf 14630518874) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 120955675049996) (lf 1646665) (lf 1646665)) (node (lf 111225344864161882050265136) (lf 7231916400593078714404) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 1026916381478387758)))) (node (node (node (node (lf 1335435) (lf 102263641866298) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 139654889193596) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 84671925010446) (lf 15638143177) (lf 15638143177)) (node (lf 1859763) (lf 8560118003799113007142) (lf 1859763) (lf 1859763))) (node (node (lf 81605370651179753903570950) (lf 1035914782559354910) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8707655931444491223180) (lf 17181728788) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564352197) (lf 1044923081459761172) (lf 14564352197) (lf 14564352197)) (node (lf 9445881521099734106302) (lf 1153042463637340222) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 5972893719) (lf 95663954690094) (lf 5972893719) (lf 5972893719)) (node (lf 101716973740197) (lf 1022421581366280248) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332555800609) (lf 101165136543766) (lf 53332555800609) (lf 53332555800609)) (lf 3391803)) (node (node (lf 34636696838159) (lf 119859250413626) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216705591) (lf 7674539165976971395084) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056431) (lf 8117315077937450762272) (lf 2056431) (lf 2056431)) (lf 3416479))) (node (node (node (lf 319495) (lf 786437) (lf 319495) (lf 319495)) (node (lf 15637749925) (lf 981902372954128470) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140365) (lf 1153012773601722382) (lf 51132727140365) (lf 51132727140365)) (node (lf 17114783959) (lf 7305757426680649449520) (lf 17114783959) (lf 17114783959))) (node (node (lf 1187857) (lf 8412643126002923978782) (lf 1187857) (lf 1187857)) (node (lf 105015240155303) (lf 1022431474957811738) (lf 105015240155303) (lf 105015240155303)) (node (lf 12618104419007622332438) (lf 936852081955274772) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260681) (lf 17181491270) (lf 3260681) (lf 3260681))) (node (node (lf 3959644179) (lf 837768491838160948) (lf 3959644179) (lf 3959644179)) (node (lf 1515577) (lf 15235317828) (lf 1515577) (lf 1515577)) (node (lf 64328477483077) (lf 127553416003606) (lf 64328477483077) (lf 64328477483077)) (lf 3440975)) (node (node (lf 855771350710796430) (lf 1026922976333529146) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139650795946142) (lf 7674584201973245181964) (lf 139650795946142) (lf 139650795946142)) (node (lf 8389501005) (lf 7010609512704666730528) (lf 8389501005) (lf 8389501005)) (lf 86870344695838))) (node (node (node (lf 1646725) (lf 16912523388) (lf 1646725) (lf 1646725)) (node (lf 12550791339) (lf 1022408384273760268) (lf 12550791339) (lf 12550791339)) (node (lf 1071971074416656582) (lf 118756785979406) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 140753059381432) (lf 17181311024) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 11879456909) (lf 11543511084) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672361) (lf 15235022880) (lf 62125695672361) (lf 62125695672361)) (node (lf 1777879) (lf 140751984590868) (lf 1777879) (lf 1777879)) (lf 3375389)) (node (node (lf 8043618172539877081226) (lf 927840485727911988) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103916399583387) (lf 1044959922884509788) (lf 103916399583387) (lf 103916399583387)) (node (lf 128108608413863) (lf 1153018271965249562) (lf 128108608413863) (lf 128108608413863)) (lf 3473761)) (node (node (lf 12013838499) (lf 125358150811726) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 103363488743436) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523735087) (lf 8560226086891635212320) (lf 8523735087) (lf 8523735087)) (lf 1026915281966759980))) (node (node (node (lf 11476787339) (lf 1135024762768031830) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511147) (lf 936826794463068174) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912791167120) (lf 855768595756695572) (lf 114912791167120) (lf 114912791167120)) (node (lf 141304224653501) (lf 104466221613116) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3556974613) (lf 8043591159733843034158) (lf 3556974613) (lf 3556974613)) (node (lf 3959857203) (lf 1022425978204897318) (lf 3959857203) (lf 3959857203)) (node (lf 9224362949183415074970) (lf 7010483406417541988374) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3457327)) (node (node (lf 6241624097) (lf 786486) (lf 6241624097) (lf 6241624097)) (node (lf 4094074925) (lf 828739301008375820) (lf 4094074925) (lf 4094074925)) (node (lf 15638241449) (lf 8560226083593100328986) (lf 15638241449) (lf 15638241449)) (lf 3285391)) (node (node (lf 6641602578041397330052) (lf 138553095848026) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028807) (lf 720654007852498958) (lf 7047028807) (lf 7047028807)) (node (lf 958547) (lf 7674692301558441803812) (lf 958547) (lf 958547)) (lf 98964972765236))))) (node (node (node (node (node (lf 155659) (lf 117656670355510) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 16912449632) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 5682272792713718054926) (lf 7047094345) (lf 7047094345)) (node (lf 811091) (lf 1153040262869221412) (lf 811091) (lf 811091))) (node (node (lf 1155085) (lf 8926396512) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 124805575901204) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 140747823333396) (lf 6107619411) (lf 6107619411)) (node (lf 1139548160517701820) (lf 114361826410556) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 84023517438318590189256710) (lf 11677564974) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170899) (lf 1044959919260631078) (lf 12148170899) (lf 12148170899)) (node (lf 6510321755) (lf 8560009908611962896406) (lf 6510321755) (lf 6510321755)) (lf 3309873)) (node (node (lf 10478164998020239933452) (lf 17046683702) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 139100906021045) (lf 990868890009632780) (lf 139100906021045) (lf 139100906021045)) (node (lf 892971) (lf 127553684439066) (lf 892971) (lf 892971)) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 13825064965) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 1135026961187029068) (lf 3288670245) (lf 3288670245)) (node (lf 6107553867) (lf 7010483402019495477262) (lf 6107553867) (lf 6107553867)) (node (lf 7852564533) (lf 104464745218086) (lf 7852564533) (lf 7852564533))) (node (node (lf 113810124972175) (lf 113260301500446) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941189349415) (lf 1022420479572934678) (lf 26941189349415) (lf 26941189349415)) (node (lf 14497235140) (lf 936839987327189012) (lf 14497235140) (lf 14497235140)) (node (lf 17249059068) (lf 8560226106682844512324) (lf 17249059068) (lf 17249059068))) (node (node (lf 5972959257) (lf 9371873826633658515502) (lf 5972959257) (lf 5972959257)) (node (lf 101167217918116) (lf 1044959920468590648) (lf 101167217918116) (lf 101167217918116)) (node (lf 1585320401323032608) (lf 8117423158830949711894) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3350935)) (node (node (lf 88521357582479) (lf 138550948364346) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216672815) (lf 6493974566855176880140) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056395) (lf 7010555469509138186272) (lf 2056395) (lf 2056395)) (lf 3359103))) (node (node (node (lf 1630343) (lf 15301910628) (lf 1630343) (lf 1630343)) (node (lf 3154485291) (lf 1135026961187078234) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947084) (lf 1153018271159943182) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577798361) (lf 8117423173124600873008) (lf 16577798361) (lf 16577798361))) (node (node (lf 2214731789) (lf 95669054717996) (lf 2214731789) (lf 2214731789)) (node (lf 105015105872015) (lf 1022407286104293408) (lf 105015105872015) (lf 105015105872015)) (node (lf 1108004270019068102) (lf 990896377800671252) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3211535) (lf 8560280156475442823248) (lf 3211535) (lf 3211535))) (node (node (lf 120407194820755) (lf 117659824472116) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416622745) (lf 15235334214) (lf 12416622745) (lf 12416622745)) (node (lf 130307766132933) (lf 7010483408616565243930) (lf 130307766132933) (lf 130307766132933)) (lf 3227993)) (node (node (lf 6509830161) (lf 14362001484) (lf 6509830161) (lf 6509830161)) (node (lf 13624713411) (lf 7010555458514021908492) (lf 13624713411) (lf 13624713411)) (node (lf 16980484269) (lf 8560136014899087638560) (lf 16980484269) (lf 16980484269)) (lf 1026907585519583262))) (node (node (node (lf 1646745) (lf 17046757502) (lf 1646745) (lf 1646745)) (node (lf 1417261) (lf 1022431474018287628) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 17181032462) (lf 1712209) (lf 1712209)) (node (lf 2072827) (lf 104465953177656) (lf 2072827) (lf 2072827))) (node (node (lf 7674638256168252850316) (lf 139649520484396) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11216124826914660876304) (lf 1022413883442593828) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12765696388745191374922) (lf 140753058463764) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3178789)) (node (node (lf 1812111373) (lf 981883682330198068) (lf 1812111373) (lf 1812111373)) (node (lf 9224227824150620029082) (lf 140753059471464) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076870067985174806694) (lf 7674692296060883664922) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457381)) (node (node (lf 55528894275619) (lf 119861129461846) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023044291) (lf 107761535320076) (lf 127008023044291) (lf 127008023044291)) (node (lf 17114718415) (lf 8560280130087163756576) (lf 17114718415) (lf 17114718415)) (lf 11677319173)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353251864630) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 138553766936676) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270279) (lf 82472901722126) (lf 14564270279) (lf 14564270279)) (node (lf 2023651) (lf 7231916401692590342182) (lf 2023651) (lf 2023651))) (node (node (lf 774698310208405636) (lf 783713200205316126) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304007577741) (lf 124807320944660) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728659) (lf 828750296124751892) (lf 1728659) (lf 1728659)) (node (lf 1720444884832141374) (lf 8560280145480326545468) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 7895918115861830975622) (lf 11677728814) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482805) (lf 1022421580829409328) (lf 1482805) (lf 1482805)) (node (lf 68725987057741) (lf 8117315072439892623382) (lf 68725987057741) (lf 68725987057741)) (lf 3473719)) (node (node (lf 34636831121435) (lf 1035945568885194806) (lf 34636831121435) (lf 34636831121435)) (node (lf 138551150198964) (lf 5903633720499123699724) (lf 138551150198964) (lf 138551150198964)) (node (lf 614443) (lf 6493992592248802672672) (lf 614443) (lf 614443)) (lf 3424627))) (node (node (node (lf 303109) (lf 14362001413) (lf 303109) (lf 303109)) (node (lf 7046897705) (lf 138546787385420) (lf 7046897705) (lf 7046897705)) (node (lf 13893197963) (lf 87970459942926) (lf 13893197963) (lf 13893197963)) (node (lf 7986798679) (lf 118758396592166) (lf 7986798679) (lf 7986798679))) (node (node (lf 113811198697611) (lf 125354929586206) (lf 113811198697611) (lf 113811198697611)) (node (lf 34637904994319) (lf 1022405086678351898) (lf 34637904994319) (lf 34637904994319)) (node (lf 48934106587207) (lf 855780690384781332) (lf 48934106587207) (lf 48934106587207)) (node (lf 3416479) (lf 120959433146436) (lf 3416479) (lf 3416479))) (node (node (lf 14563877015) (lf 9298140893534214635566) (lf 14563877015) (lf 14563877015)) (node (lf 34638441930791) (lf 1044959920737026108) (lf 34638441930791) (lf 34638441930791)) (node (lf 827491) (lf 108861718052886) (lf 827491) (lf 827491)) (lf 3260743)) (node (node (lf 105014032031887) (lf 102262098198586) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200551866543) (lf 7674566187574735667212) (lf 140200551866543) (lf 140200551866543)) (node (lf 7584194661) (lf 8560081971703559094304) (lf 7584194661) (lf 7584194661)) (lf 3473791))) (node (node (node (lf 1187975) (lf 15436128358) (lf 1187975) (lf 1187975)) (node (lf 3154468875) (lf 139646433362016) (lf 3154468875) (lf 3154468875)) (node (lf 44535523106831) (lf 103363622961166) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248886969) (lf 8117504237917893689392) (lf 17248886969) (lf 17248886969))) (node (node (lf 5436088337) (lf 11543167020) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 1022420480244023328) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108003719927611542) (lf 936857579513495572) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195157) (lf 1153042465382170712) (lf 3195157) (lf 3195157))) (node (node (lf 120409073868947) (lf 126455917625396) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550665754) (lf 15235416144) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1044961022799544484) (lf 8560009910810986151962) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3440987)) (node (node (lf 10805821584) (lf 15435874380) (lf 10805821584) (lf 10805821584)) (node (lf 8338874188302428700867) (lf 1153018271025725452) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8523751535) (lf 1153025968949411872) (lf 8523751535) (lf 8523751535)) (lf 837764097616855084))) (node (node (node (lf 1006739467) (lf 9060483148) (lf 1006739467) (lf 1006739467)) (node (lf 33538124849165) (lf 1044959917515800588) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843434569) (lf 936831191234035732) (lf 62127843434569) (lf 62127843434569)) (node (lf 2072701) (lf 114361557975096) (lf 2072701) (lf 2072701))) (node (node (lf 1812127763) (lf 927836087681400876) (lf 1812127763) (lf 1812127763)) (node (lf 97318457409704) (lf 1022431475628900388) (lf 97318457409704) (lf 97318457409704)) (node (lf 12765696388194831515674) (lf 7674539171474529533974) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227943)) (node (node (lf 6241345549) (lf 9298194940028278063156) (lf 6241345549) (lf 6241345549)) (node (lf 1548349) (lf 8117206980551277395980) (lf 1548349) (lf 1548349)) (node (lf 57731273498665) (lf 8117423161029972967450) (lf 57731273498665) (lf 57731273498665)) (lf 3457383)) (node (node (lf 88255274414894044227608580) (lf 14362214486) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486466154191170060422) (lf 8560226075896518934540) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454063665) (lf 8560036937906308562980) (lf 62129454063665) (lf 62129454063665)) (lf 95666437718062)))) (node (node (node (node (lf 1138823) (lf 12483338298) (lf 1138823) (lf 1138823)) (node (lf 1035920284480454790) (lf 139653412798566) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012101) (lf 6936669404126758780942) (lf 15638012101) (lf 15638012101)) (node (lf 2056403) (lf 1153018272770555942) (lf 2056403) (lf 2056403))) (node (node (lf 1171471) (lf 10603642910) (lf 1171471) (lf 1171471)) (node (lf 130304812884109) (lf 124809334456340) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698569923) (lf 972865486348091412) (lf 14698569923) (lf 14698569923)) (node (lf 141304358953151) (lf 108864402407486) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1677910037) (lf 138550143057966) (lf 1677910037) (lf 1677910037)) (node (lf 33538661720085) (lf 1044959919931719728) (lf 33538661720085) (lf 33538661720085)) (node (lf 16980353243) (lf 7674674279463350894614) (lf 16980353243) (lf 16980353243)) (lf 3277113)) (node (node (lf 17044242358287) (lf 12482871354) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564735) (lf 5903651734897633214476) (lf 1564735) (lf 1564735)) (node (lf 1941707) (lf 90170691190816) (lf 1941707) (lf 1941707)) (lf 3219847))) (node (node (node (lf 1613957) (lf 14630469637) (lf 1613957) (lf 1613957)) (node (lf 15637749927) (lf 9371909873022863589454) (lf 15637749927) (lf 15637749927)) (node (lf 42336231399437) (lf 7674593210272011567118) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023655) (lf 6936804530807277813808) (lf 2023655) (lf 2023655))) (node (node (lf 7600842263877932630150) (lf 139648580960286) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 91277957943850287122137102) (lf 1022418280818081818) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 47834326425623) (lf 990893079265738772) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178761) (lf 1153035867104346182) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 12080037940) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407855654) (lf 15235268670) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1859779) (lf 118757322850326) (lf 1859779) (lf 1859779)) (lf 3490125)) (node (node (lf 855771900802187414) (lf 963872581281824826) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 139650796044462) (lf 1153009474932572172) (lf 139650796044462) (lf 139650796044462)) (node (lf 8389501029) (lf 7969822190140798730272) (lf 8389501029) (lf 8389501029)) (lf 10603446277))) (node (node (node (lf 1187973) (lf 1089648) (lf 1187973) (lf 1187973)) (node (lf 12550774955) (lf 1022399588180606988) (lf 12550774955) (lf 12550774955)) (node (lf 12322920481182758518798) (lf 8117504219226196017166) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 140753999036600) (lf 1153040263674527792) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 11879456911) (lf 113261241024556) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959233624260750) (lf 1022431475360464928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12691792317210438467608) (lf 1044949469739221012) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3227927) (lf 17181769832) (lf 3227927) (lf 3227927))) (node (node (lf 981886983952621714) (lf 927840484519936052) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105016045559987) (lf 1044959922616074328) (lf 105016045559987) (lf 105016045559987)) (node (lf 108203214782563847118798886) (lf 6936768489915630878746) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3318163)) (node (node (lf 87650737709102135901454371) (lf 117661569302606) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15369543875) (lf 7010609501709550452748) (lf 15369543875) (lf 15369543875)) (node (lf 7449927759) (lf 7674737335355692335136) (lf 7449927759) (lf 7449927759)) (lf 963864887183458348))) (node (node (node (lf 11476770955) (lf 1135020364721520718) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 1022405085873045518) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62128917192777) (lf 792718200033984532) (lf 62128917192777) (lf 62128917192777)) (node (lf 14020088513050138345532) (lf 17181376568) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12013756563) (lf 1135001672419639340) (lf 12013756563) (lf 12013756563)) (node (lf 97318323159184) (lf 1022418281623388198) (lf 97318323159184) (lf 97318323159184)) (node (lf 1126020867820241098) (lf 6051252714582900473878) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3457325)) (node (node (lf 6241394709) (lf 13825065014) (lf 6241394709) (lf 6241394709)) (node (lf 4094124077) (lf 738667307118788620) (lf 4094124077) (lf 4094124077)) (node (lf 62129454227497) (lf 1153030366593335322) (lf 62129454227497) (lf 62129454227497)) (lf 3391851)) (node (node (lf 99517413531813) (lf 125358956118106) (lf 99517413531813) (lf 99517413531813)) (node (lf 4899528773) (lf 1153042460281896972) (lf 4899528773) (lf 4899528773)) (node (lf 13577312605488510795824) (lf 96768029491236) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 12080685108)))) (node (node (node (node (lf 1597579) (lf 1026922978548154426) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 113256140750924) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 8559982882616152113166) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 7010609516003201613862) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723237347941498886) (lf 102265185058846) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8707709976289488486540) (lf 17181925396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832787653) (lf 140748226035732) (lf 14832787653) (lf 14832787653)) (node (lf 1153061709118619838) (lf 127556100358206) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 2214797333) (lf 927837187193028654) (lf 2214797333) (lf 2214797333)) (node (lf 103915996995749) (lf 1022431476971077688) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332555735073) (lf 7010609507207108591638) (lf 53332555735073) (lf 53332555735073)) (lf 3440955)) (node (node (lf 10551816850933027127318) (lf 12483035194) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 34638576082975) (lf 8117261023746805940236) (lf 34638576082975) (lf 34638576082975)) (node (lf 1958091) (lf 91270202834976) (lf 1958091) (lf 1958091)) (lf 3441021))) (node (node (node (lf 581639) (lf 1089632) (lf 581639) (lf 581639)) (node (lf 12416589993) (lf 117655261151318) (lf 12416589993) (lf 12416589993)) (node (lf 51132458639373) (lf 6936768483318561112078) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577781975) (lf 7674692308155511570480) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973581) (lf 8486430102297896402974) (lf 1140973581) (lf 1140973581)) (node (lf 97318524477583) (lf 1022435873004388378) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311441649815) (lf 990895278289027092) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293449) (lf 118761215164496) (lf 3293449) (lf 3293449))) (node (node (lf 3959644171) (lf 8043618184630142189620) (lf 3959644171) (lf 3959644171)) (node (lf 31339772813337) (lf 1044959921273897028) (lf 31339772813337) (lf 31339772813337)) (node (lf 57731139018789) (lf 17181098006) (lf 57731139018789) (lf 57731139018789)) (lf 3457359)) (node (node (lf 1318945) (lf 102262098362426) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 90169349013516) (lf 4765294659) (lf 4765294659)) (node (lf 8389500973) (lf 7231970441589584003104) (lf 8389500973) (lf 8389500973)) (lf 86870478913566))) (node (node (node (lf 1253521) (lf 16912539772) (lf 1253521) (lf 1253521)) (node (lf 11745452171) (lf 792710506875322380) (lf 11745452171) (lf 11745452171)) (node (lf 936862535504150670) (lf 1153040261392826382) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1024123) (lf 7674692312553558081592) (lf 1024123) (lf 1024123))) (node (node (lf 14026940557) (lf 125355869110316) (lf 14026940557) (lf 14026940557)) (node (lf 62125695672337) (lf 1044959918857977888) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564384921) (lf 14764703764) (lf 14564384921) (lf 14564384921)) (lf 3408159)) (node (node (lf 2214813717) (lf 9298086853637220974644) (lf 2214813717) (lf 2214813717)) (node (lf 105015911276699) (lf 140752723869788) (lf 105015911276699) (lf 105015911276699)) (node (lf 131407143297191) (lf 7674674281662374150170) (lf 131407143297191) (lf 131407143297191)) (lf 3490145)) (node (node (lf 12013854883) (lf 126457662455886) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 1153024868095590412) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449731119) (lf 1153035864554209312) (lf 7449731119) (lf 7449731119)) (lf 94565516541959))) (node (node (node (lf 13624270987) (lf 119855693693018) (lf 13624270987) (lf 13624270987)) (node (lf 103915460059301) (lf 1022431474152505358) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027440272) (lf 936833390257324052) (lf 14027440272) (lf 14027440272)) (node (lf 141304224522429) (lf 8560145037491505184828) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10182836929063844724740) (lf 11677384750) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3557187619) (lf 936839988602601510) (lf 3557187619) (lf 3557187619)) (node (lf 1126020317460381850) (lf 7674566193072293806102) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3522863)) (node (node (lf 4093812749) (lf 15301640246) (lf 4093812749) (lf 4093812749)) (node (lf 68723570810925) (lf 846753699786293260) (lf 68723570810925) (lf 68723570810925)) (node (lf 1049465172316979368) (lf 1153035864151556122) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375473)) (node (node (lf 8412490009117514285188) (lf 139652607492186) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416069) (lf 792711602964168718) (lf 5436416069) (lf 5436416069)) (node (lf 958515) (lf 103365099356196) (lf 958515) (lf 958515)) (lf 1144013270325116980))))))
set_option maxRecDepth 524288 in
private def p27018 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40344688375119140361bc837f12751b3e3cb86ce8d9b1c1c3ab86cca01703ac0835009825e0432803c3ef08c91c363c9870ca00b189c3c7c7930f1e18323a3c7910e8d1b163ca86c4a0071dbc39046c38f2e1b0a800c0e100d53ffe071806a9ffb1ba435c4ffb9df61c2a7fcc1311fef038c0e946bd809a1af43a44ff580820b5a375c7910dd53fce06c806a8ea704d4035469389ba132a0acc62b090e13a43a987610e461ec41a8858b0d25055e0ac801b02ad3fc61a88fed09dd3fbe07181d100ce12027d1c6690bd23e8a7f6c7250e521d527f5c6690c76178434e4f178cca0e743af474b8a4e3c5c3a54fd98c663f627f4c66b0a2e1a0276ec0e103a11d0e3c987428eef122c76e45918ba211ac2c8877708a11d063b087409fcf1ca43924f638e1e1dbe3c3876e9ebf16447b187208f4f19941ce8f5e8d1b1e9c38d86610d1a18141a64fe59e3e1e627f1c2d9059d3f8624384e69fbf1e743ad47398f521ce27b4c5311ed12f1e1378bc69fbb18a42ea868a9fb7168c30d84fc9fb3040c19d4fd787ba15527eac5110b82022478a4fd382ca05dc63e4ee3882e01aa770c66d1dc20dac771830906163e527e8c6bd00993b8633685a904c2098c77047158f221c523bbc7770f3a1cea38cc7570e311ad635a86f29f9f3d843454fcd8b9e1a2a3bcc7790b213f2e31e869a9f2719b430f830906163e4c27f4fc9892e009a357c6af0f353f1e23585f69ec3143433187a70f561ad435787990e9a3d842c286769ef7198c21285bd1ef53f1635a87990ce53f0e05884609f5b3eb43a14fc18c3e12927dfc66d04ba0ebc2f483650c261a8a7dec7a90e951a4633086909f7719b4131815106d53ee6031806703953ede3ad85268ebf18b434746b18d621d7a7dac0f102293ece2e7862d0d153e962df8fa50d153ec6246848f004d0bce33683b10d450bbe179806105dd1336336814d1dd91326266861109913ebe2ee86610c5a0e9c3464fad8f261eb27d5c42f0856009a7d4c6610c52175434645598a6215627d3c5350bc60fa431f85669f4b1bfc33b4fa3875e1a727d0c237046215327cfc5350a7208523bac6b50eea16427cec6790b221e643d487748df31cdc3b086f89f371ac43a94f098f321ad43a587a71e113e6621385db0cc217e42fe868b08fe139a7cbc79d0e993e562198f938862009a23fc47f0e993e4601181549f1f0e242e3829a9f1b15ac2ab4f8b9ede1eb27c4c6030d153e1e29b8539004d3e16315868a8e6b1e1c39a4f838b6a11ac2108089088d3e062f98f7f8f361e743c04f7d884a19847bdc7ab0d5e1d343d386b50f32142433885fd09cd3de62e78f778cc21a327bac5330b8615327b9c1df04353dc6058825d075a0b4a37fcf550f4d1ace35986fe9edf1e4c3b64f6d849a0aca7b5c24705b60aca775ceeb0b213da61ee85589ecf037417a4f538d263d4c1594f658b221d447b1c7870ef13d86331850d09ce17f433a4f5f86020d327aec5870b1e17dc15484549eb7093418083548d1719843454f5989ce111c3a587a90e613d5e3a58f558f521e6237ec7870df93d4e37e87870f5d3d4610985e5042d3d3e02282130bca3ca27a6c04d0e2e1af63be86bc9e970f141f64f49806a08c40ec82009e8f03840e9408f80660a2c0474f45892213e279cc30306c936be309861f098d368e79c8da3045e36ba79cc22b045a36ea6eec409080a37722aec55d08223ce27a1c5350abe16aa7a0c1d903fd3cfe299853707b13cf611982310535375679e8dd507fe37726e8cdd107f20fdc6e94dd19bae0ffc6e84f3d880e100c6e94d998cda095c2d54d8d9b1a368410f8d989b1b08941148d8c9e73011479c4d8f845a08a46c74f3b876a17a41dc4f39842e00941f74ded9bda17bc6ef4f3785160bda79ac0f909160552799c5350cd218ec3104f3185223cb2797c32106913cb6019808e8dd31e5c3744f27808a3c9a794c2311e513cae09881d09e5301140ec82169e4f085c00a806a8e3b011411982188dbf1c743ce86de9e4b197c38d87230d6a1ac43cc875309d213ac2fe85850cf13c6e33385c30d051c7e330862d07521a4a2c1c5830cf21e6435a871b0f160d342c6860c8b07160c2c3860d069a1e3c3c9871e9e0f19841d18f1b1e0d1dee39b85910d621dea791c5eb08c93c860a3814b004d3c7e3d4871a9e3b1984180862d06aa3c6e77e868c9e333c0c2914f178f521d6223fc6af0f5511e623c806308fd3c562348421088d073e0e784fe9e2711a42934f1181620b4a13bc5c104ed3c3e33083a10bba09343488efd06a13c3618183289e1706dc16081b48a9714cc2a54f098cc2176c213868b0c06139a783c661074604e41bb824906a13c160a183549e073b943ac4f018206067a777c66b1ddd3bfe31285bf06fe19ca77cc6611dfd3bce3308ef90d6a1e64779871d0d5e1eac77fc68f0d2217e42c086729de70d3c2ff8ef29dfb1eac77dc79d0e393be6330871b0f4e0d3c302868e84ef022413b4ef785fa0d3277ac4690a453bce1a885870ce53bc6330874b0e9a1ad435787990f5619c42c0868a9ddf10b4776c49109fd3bae3ce87769dd30c041a94ee78cc6050c1a84ee58f521e9a771c4fd0c3e0daa0c3c089030d3b8627e81cf892e126401341cd839a017c0e74edf87920fca76ec51709ed3b6e21083dd08a13b6602f806505ed) (q (ReplayFast.packedGroup 6 0x424e2d08368a12308fc1a4508f8d821ae2846d08509d5422e17e834ea1130c3400e8152a10f01ec05d50859eae19e2841c63909be1962840c5e920ff18d434d477d8a0610943be507d891613da829c50320a541ee2f486a0830f07040c350798a1e41de2de8670a0eb11a45cd506f849a41ba839c5bd0a12418c838cf570ce141be1bd867920db3f941a8506b8e7e1d427e5c5e71f9541a60c68526a0cf1ac42915063890e1424829c42509cd3e7632f824d06f63e72820cc3303263042809c2410afd402e21384e6a00f03c408650018d721b041734ff1892213da7f0c24d06a93f5e31a8fa58bce1a6a39ec73d0e8612e27bec0d701713dae123872688bf167c22f4f5d878a0fba354c6a90d593d6e3328ff08b2310842c84f598bbe3d727a9c6611ea53d563318f588b07197c2c14f378082418a797c53320a53c7600b90069e0b197c7d241598cca05620e7c66b039d3bde3178fd69dd316c47be4edb8cca3c125cfc39d1e392e6e2eb8eda8f5319ac820479d82ee2e7a3cbc17517351e563328ef68f2300ec805478b8a62404a3c3c23f20011e163308f548efb198c7f047798ba63daa3b9c3991eb51d7e330875e8ed308ec797476380ea3cd23b0c0dd1e6d0d4633283508a8314bc2a045558a6215520f6c02f03d907ae01781ea87a700c41e943d580620f52045c02b0115041e01d8106820b00ec08240ff805a03fa04dc0390135027e01c809e813b00e404e40a180720282106c03d041907be01781ee8eaf199477443df807e0f7a347c6610d1d155e29885568deb1e7437a47338f3a1cca39bc79d0ec518363d4860c8e5f1ea43b4400f8efa003a378c77d0de11b2e3be86ca8e571df439747298f221caa377c7910ddd1b5e3c886d683af1ca40eb47118e521c42371c7290dc51cb63b087368dc31d8437047278f0e1de2383c7870f091bb6393872c8dcb1c9c3b946c18eae1c1a355c7970d551aa63ca86a88d7f1e54376460d8f1618320ebc6e503ad0136360804c8d731afc02646b78d720132356c6b70099003e356800e8d571aac00747258e4a1ca43d98f769f1b17342988f8c8e9b0e8c0a1834f0c1619841a8858f0c0a162c7bb87ab0f3a1d34277434d8cca0d321aac66506a90d3e332834e86a719941a946718cbe19c233cc65f0cf119de32f867689d7198c27544ef8cc613ba273c66309cd13a633184e889db198c27645438a5e150a2a2c52f0a89402602190089f9719a47e54f73808a3dca7a7c2311e9d3d460228f50811f03740474fa18a663e827a5c0471e953e3e12b8f8e9ee317ac7b84fb580863ed2832c5db1f093bb63358eec9e8b19ac7a24f398cda3ce27a0c2311e81157611b855c842701141094215808a085210bc045042d086e022821a87df011c1f743f3808e0fca1f6c04707d90fae02383ea87e3011c1f84edf808e3b7a34fc6690d3d1a76334869c8d4319a4350469b8cd21a6a351c6690d450866022821883ff00d40ff44fb8cd613ea27cc66b09f10db6336836c89ff19ac27f44f78cd613da27ec66b09f91dde33587768d0b199c34240938066024a048c0330121078e29c81e2879f14dc1e740b7808202da05dc0410175159e29a8566821f010c08741118086044208ac0430229044e02181128173010405c40b3808202ca05ac041016902560198094821b010c086454d8a6615322a7c5330a9d159629a85648ac714d42b145618a6a15820fec03503f9081601a8204840300d41004203806a080a1ecc03707b10d96336836486cf19b41b343698cda0da21b5c66d06d53bfe32f8efe8aa314cc2a846878cce1a1a341c6670d051a0633386809377197c4dd4fdb8cd63f6a7cfc0451f3d3cfe01b8f3e8d531aa40075063816601f403f85aaa0c3286448b82db11c9417e1f785370796188282ecb8f18d6059c674505b8c4203ec82d449389261254013505b8b4a168c0428f86a0b3183c32a50578082011416849bb8cc619944dd50558b7607a413950538a721694100829ca0a331541568e28a09f18e426e8658a00f007c2179006a09b1224253504b97c2331c0b98dca815b10bc0568084a09304cc0e94b9f82be05cc5cf5047825e04b432c50458c26410e32a8657026a0d2224fc49f0c4141062458620a07f28541ee89f0a07b40f40bb817b171140f666f817317e92eb65d68c930302372a668ccd5180a113c6684e9798a63a642278e96a077005c00c8154a07322d40e08a06a03f138432a4fdf8e4a1ca480f4fc58cbe3f1238dc5310bb218c438d479b9fbe1e6a38dc20b0aad1a3632f868c8d6b1ad438d50378c4616dc339c65f0ce540d612b829c9f4718d47d147098e121bde3c386f6a067059c5575031806a3c32817cd43191a059c5d3502d80b240ae02b81d28ceb197c33a4ef7849a3bda814c27d0b55409e5db81671aa13d5624384e88d1b19cc7aa868c8e7f1e1c39f502597362eac0b38d449737057c0b98b9a9f8b3f1438d5023861a1882810c665049a0e641a6501f8f663ea280ec6fd0e41406e10f8b068f2700dc25384a909a21404291476d8eda1e4c39e501989ba131a3b3c7870ecd3e962828fa4a02f19a433682c10775405644f83a912e1404e2ea85548d771e4435d804c9ffb01347fe81ea8ecb1d943c9879ea02304b403546d58f2a1b52807c3dd139d400609890008f1b1e743c6860ca01b) (ReplayFast.packedGroup 6 0x159c85685609943154411e854a923711d4238891a9777354c5dd81671941487e0a8910a9bff2f746ff826b1c8548763228620a43730bc682819d1b9948660218041037948560a68f932429485e909836aa42b0534909836c9f27187c7c952138b52098413181cea4230384824520f8c5a3dda906c23b0409482e1c38682a40f122431050858c56121c9035063a0c614248425209a1721a2a903c5051de13bde2988ef6a40b19c47ab900aa407179c179506988e2109c2e885b10a0a19c43d087990f461cfc7de86b108aa41a4275520187d244b48f884cf0ace402411b91ff8042084a8fec1031a0947ee1ed846708b947e60968112a3ef1e8438385f09f2713fc2198f92a3eb18f42f38eef06be1a8a8f9c491098d47c61f4863f098d47be2e2829ea3db108422851eb8ad217c2266c4cd029a16a41b651e99dca3f728f3c14d22e947967bb858b0699478e3ba86f2a3c3105c1ec51df8af6196a8eec3dd20ca1ebc8edc73f08a14766282900b23af3e6c3d18676a3ab07942a8472d8e5a1e228e9c5cf0b6611d42f851ad8ad20b642f950d18c3e46b4868836a9e030ea478051d1820634228e5d1cb121d473e370819ea39b07ec2e2829aa397241c83c85f9239616c428786770c4a188c8e4890311f60e0c1b7830312222434463853303f617143d483230c9215328e5c5cf1dd21a2a8e4c51306f619da8e3c62506ea19ca8e2c5130ced470e23a850f0a4547063258324a37f10b483e51138b8a444a8dec7710e220cea8ddc4790906036423251b98c8e18828dbc11101eb03d40798620a36b01cc0698090a3671afc35651b181d603fa8d7c305069146b6184826106d546ae2e2854c8d7f1b5435f8105041a062415280b29dc704c406a8ee288c7106c241445f88be118a360c5e10d450b8e35c86c105c546a62908ed0a34f106c20c8654a34b039424151a381be12028a1c06522854686082800d0419467e09881d2a33b069434f519b8c2212928ccc06303a5465e2f483b30d413b5e2f78ed6a32b038417a806503a5464e06d90489f0316c47c046a981ca120415bc06905e9093e20385ef05660adc125824f018a1aa28c8c5c70d0d463e24e8620a31b03dc03a835b02b5462e07b862088b7116c240518983ba08028c3c2310425461625f8110a30701842bf518189ba0fc28bfc075012111ee02f847a813f01bc04f517d80e6034c05a517b9eee45e677e834ca2ef037c0485175885a13fa8b9c23904013e067c08670a29f3eac8a74ee3806e3b8a8b8c3b701620ee28b7c491099545b67d884a6a2d718141a65169818603046d4516780e20272612c0cf018a309280bc6d702092d162028b5096072d14581855316ad3cde06b82c1202e3cda881d1030141124e24984ca8f1718a47d48f8b0f15459607d80269ebb102c7ae516383aa07aa8b0c28703fd457e1b9837d11a13c0e3488f030a4d45764e8846913c1456e37f9106a2b319b4181836b0b4a18828abc25706d1455637f8676a2a7036c04a51518256044a8a7c5e30b55453603a8154a297034c04a4c27832e309a8a4c38706061a0c2cc836aa28f0db41858114973711a47ea8b9b0e721cc28a2c2291fa1450e02f82f4a28309741b64449884a112226ccfd109b11d262ee89308dbb3ef436e44d98e92136289fc5c707121a0a89ec62b0d1d44ee2de8676a27303c408749b58c06162427349af936a11a44d751378b420db289ac3a3134944ce2e38682a187134486151318c5a260a897cf9b0f621d7c4c14f538bba3d4a896c5e30c7e0fa42b0475f87521d7a895c58f06a9449e1d59126a2530dd43ca51278bba1a4276dc39f049a3b6a892c253053d448e12982d2a243094c2d548eb8b7a23aa88fc5e9075e1a8a88ec35b0c411c56382871506850dfe31285bf06fd446e2de8a2ca23318d434f51178b7e19c20acc14102b142a631290a8a22b0f4422450858b7a4212889c1fb0a9923ae2df88eaa2233e2c38d4f638c62082c38d86799ec60cda1bfc37f0cf1443e29886310f1d443618183669ed7177c7b5510b84c60da2884c5690ac5441e1c086250ce90ad604c85df0569441608a8fb501e60d9a306c60d0f31440e35d86c8a20316a414f50ff86020d3a87ec1c11aa143ee0978112a1f3018403281caa1ef018c1ec50f589121292879c05f090543c609c834ea1df0c0c19250ed86b2055a875c63d0d45424e84986a2a1d304ac08650e783f643962e28550a1c70bf41a950e186b20ee286fc25706c943761818620a1b71eac3578670a1b316dc3118670a1af01f405d50d584ae3ce2869c26121a3098c7d850cf80ee3cb2866c50b09d542d631b90b4a1971ddc2cb8fe8a19318ec2f0869a9de33bc427385850b1219c437f868aa18f3b9427385890d1543160e68dcea18715a432a50c1803a0c320c3c5030276061a85fc56907b6158285ac57b216942f67cd84e8a16b15842b285930bca3e867d090b5042542ee24584a2a1731bfc33950b78bca158285ac1d90a9942ce1e283eaa0cf143c83c846920ce1e8a858c6731fca0d3a857c5e10c76103c20e85608147097c05182d2a15b08dc10950ab9f2e139a854c3810cf1429e0e08dea87a70f4c376804ca14b170c34050a38f1a1eaa850c25d05ad427e2e1854aa13b01ec059509b89c219627cec4211f3942660789097825a043284ac2430afd))) (q (q (ReplayFast.packedGroup 6 0x3afc2278eb8a4ef3b948325275834a13ea36dc3410db604128c5c3eb24a60fba07cc0f9231548d60329234a4e70a042d5526b80e249326abcd5724d632b2938c64301e91b4e369871906850a8e20e927085330a642cc82a2a2db006c00c8013004245b2938c133246d156e2ad8216a4df07f49158200a4db036c048526b82be3692934c63d2331499e06a81d08db71c6436d5139834244e2932c06f017e0272931c0f5021d498620783eaa4bf03c4088525d891613e292dc5e70d4149660ee830ca4af004400b806a863b0c7431043c7878e0f6292ac6390c6e0fba929c5e30ac5494607c848b02b501de03b80790b55493e2a483d8a44b08c4912524d889e0272925c2ad0135459e0cb9166a48b06bc84e523d825e44e291bc03301b601aa919c419090546662f386a2a2e70ecc109502b8716464213cc02507ca0852138c2710b0e09e280dc243047615325aec48909ba129a3cbc79716e6058c5bf420985360a8406e8090827b171c09e8b5d00362954341861d04124056328832494ab169429985391552024403080dd04020a6a104cb5d041204f452a80f1157129565ae861b0c3a14cc29b80fb14aa45fc03183d9094d2956104813d14a91cde2a187370ed53f6e500856b14052d7610485c7027a16945ae8ab915a629525aac07b1f0d2b4e535923c955316945544a8b951626a44c3839b116d2a2e80a839d0746225a53fc99f073a25f2532ca8715d22c6c18b8a8a87eb030453f42098b8e04f42d2861d07ea08245328324841316945ae820895530a845ac829e87eb171c09e85a5159e0fd414d82a101ba2d521fac13d0b8e1a0c299853515520a1c565901b15a600c48158adf0c9e15c411e8acd061e3f6c2bf822b06860fd4208841b0e2e2b5456b803f01a23f42815d01b15a62aa41438acb027a2b3c2e386830a6614e48158acd1fbe080454280690626490c4a891638bde2b5a815c6511ff9406e5548287159614cc29a853707b2105c209840b15be2b5c56a8f290bde2b242a98a12955304f45544ffd8c360f442534fdf8c3a0c927edc61d064a1944542812315b12cfe3838750960f2c1c59f83ff16a12c4e589901b15e13ea618b91629e7b034c03980b29e1f01848bf4b5d806a00cc1504b238b4a1874299853916460a6a5acc5330a7245ca5aad17f155e05a45424b3b80ce4662591c32504012a361d986a2950f2c8c5468311150d2c8e189831515d52c4e114822515c92c1e203840316752b060ea8ffc95732ae40ba816315052ae6546815f1571299e06380cf14cd299609881d301c2036c14f4a5594aa29940b98a8c94ab05d452a4aa9959e2a1454bc17f14b529ae00b804f0121296679e821694ab05e452a4887910e2c5c1108b06910f08b41128af4910b05d4597485980e6024242acb4f0a422d52429c15f15852146362809a909b14cc29c92449097006c0484849956e2ac418a8a82908b14fc5694841807e00ec554483d959a14745914705838222ca381c5350a72085a2bbc58f09d915c62998539047a08022b7caaf150605cc52c456d890e13a209ec13d0cfe2d92251cb5916a61484570413f88260f6209ec61b027a00dc254413d8b8e1a04352813d07120e2c09f41e78826490a09fc2090c3614cc29a813f1422285c2b88a1a827f08242d1861b0a6614d40f38a1310b2215450684a3027e15b42b785770a0e13dc4fd46ab8f563bec1a7457784ce2b6c0e281c720022c4c145888683cf082430d85330a6a079c4d089a30ae315ac09f85418c9a12920f3c20903ce128e32682fe83cf04fc0f3888685ff186c25241e786de14cc29a826705220a2c0f388451092253450585710ae60bfc56d8b13038a071c35d870505c20e847ef879485ff14cc425861b0a0e27dc7ed9247115e070417f41e78c3614d42b585750aee253c0f382ff85fe194425241e783ce04dc29a8851109a214c0e081c5038e22c435d8705248e27e42838f0f05c22c4a0f3c5a30c3614d427e89f90282141c560413d87120e2c1b785330a6a171c133923316ca19fc4428a011406267c502856b0412221c145813d027f48fc56f413d940a252c30d85330a6a193409e84a30afd04f629a8a030a662804420883d0b361694296821d046e04f41cb83a1059e243a09ec56b0b5e1754314862705fa19847d487af0f5a1eac3b387070f1e3bec2a085430be217cc1e08795069e079c06882e1027e04f435587028413082453548858a6614d402e805b006615fc44244a3882e128a535c60f246e29ac0e9923b0cb529ae91b9048910f221c56d8a6b02e62a5a443c88714b605dc52a488782f6060454248858a6614d401b88851106221c2b5886d16ba29bc21f8b3e84130824098902aa493423c1704135826a01ac11f823b0539491e0a581471f0d491611d8200a487037c24142ff959a2b1c18a8a8484972d1c5aa84b51559082691b919e83af092c10481e705fe075a920c243069148fe5ae8177153548f603a8f86a47714cc29a923980ce01942bf523780c2038406d8f2ea46b01840e952339412183c2cd86a50d3548c63aa8fe7069d1af621384ea89af1af426b522f8b261664169522d83be0c32915c5c50a9546160979184a45310b42305227898613143104235846a085a912c1d903f9488e06e8f2c9c1b0ac4706522184023d2411e8562a15b0c2413083649aa7) (ReplayFast.packedGroup 6 0x3ce42cc920a899b05347c984cc88ff1e1423f8f84a70b173c7c253838102056a9c0c07524d945ee1d085dd049a45ea9bfc08102a54df616d85f2a6f711fc2745379816217ac9bbcfc30b520b4a9bac5db13b54dce2ef84210ee94c7e213931ea6e3168414f52d3a5a24b4c27b536f8baa15629b6c7a3220d41b68368674a6d709341a952bb86ea4aea9b4c5af0e4d4d9e1cf9128a6c74d8c4ad536583ba18829b1c96b08d625729b0c09325b201e427e535f8c7a1882989d2d9176d3d16335863d1fe23d142d1843326250c7e18f8620a673124433584cb035a3bb699c8eeca6bb00d419450eb8bd243aa9adc6130d454d6605882cca6af036c8cf5355829a4b729a9c20b0ab14d4623f900aa69f3fb4277534d837606dc03d80b6a5774aec3ca42b780c60ada9a5cde919c605cc5fb5335a66a0db2658c3b1029a32c29a4c63d05e54d1e1d991989fc702047f1528982fe2e5a890c38921bd15862f085608ef7171c09e9120820f1dec944400f801e041a9a2c63d15194d0e383875ca683170c2a8533f806e00d42a8533d8c7a131a546c5e9151936fe5d58dc1087636fa99dc5310bae109c39353399f2a4cde2d18620a66b095c1ca4f95860a3e52999d2930c413a7e2f78e9e86d30db41b4830307294cc60b38bb0a65f05341b4532d8ad20f442a5532b84ba0eb41b453298c621552993c30325b94c9631b8560a647184c32d532188421c9a7cec5bd0bbe3e7298fc5df0e4d4c7602280470acd1bc62d4829c841b083437886d8a6370c0c8a0531984161de2425c05f10954c5e21684faa047008c0129022a62b11ac944531381f2054a988c42d1f85003e00786d8a61f14c42eb8726a61b1244310530b89da163c1a853098bd610b42d5530780ea056a7f1c0f902b5155e2f98fe30aad442637e8707056617cc1039108a59f0c14967478f8bc218ec2b1458d8cca1d3c3aa878f1fce16341aa52cf84aa4b3a982c5970b520a82981c03500660a62980c01f0046054a519c5b30b5e28ca0aec02302b909d604485c104e94bfe032805f05d92f6e65f8bdb02e6370a97ec17f0302370a95ecd230322313a68ecdb9257a347297dc25706060e141b550d5870a4352909c42709dd3f1e2e88fc69ed716d47b54d59a4263e4c1b54cb186da16842d486a30c2213fa5e5ccb11ab2059c5e55141875e450297cc6390995357e6af8bd102c236d276ed1431db94bde21284eca5eb01dc0485281841201d41504d6181ba025265bd28106d52eb665b8d6102ee2eb2979c57b25ab18dc2b14f91803e3e42825c3ad25a92eb66b0816b1a852e068258bad02ee05ec5c04d6198ee05946464cb79b5632c40af8d5897a732dc6b0816717a53f8e1038fe2a5e3167c27f4f659eca13b2977c0df24f94b867a082cf05ae08e497052ed84820bda975c0f902a94ba6021804103754b9e07282f69f9319b41b6862101f205447e452e586124b241b652e38b6a09d2970c0d705ed32869098f9306d907f62a88ca103f94b7e3b785589f8717ac7e152dd84ba0eb41b650ab9f0a121c85587aaa5b73e6c27552d980ea024a96bc6fd0e1d4b5612e8f38814f029c22f5217829a485a03ed087017601f41b551f9a3f20c922a1c5b70c46150a7cac61f060e3e5427f44f989f213ec24c92d38866009a968c497086213da967c1f103c516e62dc852f03d2091c1be87750de609da7adc1430d221a3c2c585890c063d6a966c41107d54b2e33986ff0ebd4b2600e802102a9423621285092119478e16d824723c609d2963c01d04aa082239bc5af0ad61cdc96050b9a1723dda33cc631041619e49605129a38e3f9489452c18ad61c6a8a7c535229d436e2d890da8db7046c36d4b238b2a2c8a82fc04720bd16462d985909eab10947aa52bf8c5a4b0252ac59514a947762ed91dc9e5f165479752af86024afa907c5cf241d3ffe0218ffea4d70314935524d818a49327d4c21f1f512b4e0198ad283af14bc0eb4ee384863b8a941c0dd255d130609784c0a49f0e1c9415169882e493a8b0c63d223d2aa62ca8aa89def175c77b409f817e027a612c23922c123ae062916890a3034461247918b6223aa3b9c1170f211d8633287728e0308fc3b042e581860b944288700a58b00e463346c18c761b02859c40b21653d3e0ec8f4e9e97102c7a54f41806a3d02961c5eb01620b5a960c39d0e4a1e9a95fc249073a0d3295ec1911891436e86d920ea5270c1c94952bb9fce1e9433a52b9828213aa95bc38b0d054ad67f68352a56711fc7bb52b18b02161c8bd4753847e1d4a957c239050e0bda260c4c102214ab606f8094a557008408852a98076047435d52a78a9607fa952c59708c14a8e06e927ca543035c84e529f81be45fa94ec5930b420a6a94dc639099d4a660719048a52f036405b4081810602042d5529581c6120a949c305004d4a4601281fea30f07648c3528f839e053c0134fff82563ffa7fdc30106763fec1a650dd8cda4372946c5e907661a72945c305060e3eaa944c42108813dfe7bf85f6a50f42a417d860c8dab184432c42d58d8a1b5404e800702090b3616a85a105994a162e18686a5073ce4940c5990d0d48263d58efb21fd3c0631292088ecf3e1c1e286210612009a2a2c7a10ece1512370c75f1e021b843d8527f86e60d3a93ec0751e5949ee12c8084a4f309345cf4eb998ba)) (q (ReplayFast.packedGroup 6 0x195a18cc2fd0c4e09240f490550e120c62a3dc61b28f3105425254778cb210748094b5581e22d52a3ac41d0afd51cea398c9f02f62e32a39c17728e53fce20c8ff2a6df3f747c5936ea8e706045db46f58dea1beaa38c90d05b6236a767cde91d9e14847645335a66a0d9aa37c593254951b62e2857b0a9951ae28f851d1d8551a626e8654a8cf41d43b68ef6a8cb055c0a9848b003a4b4a9eacecb1d7a113c63344cf8c7a1244267512b885a44aa83bc50527aa3e5c35790530bfa41da7b5cf6b0ea1518e21091dca8c32fc46bf816719b1517e2f0863b2639517621390aaa8b73f0ca268f2289f34b4479084f8a8b30e04a245457930a0e6448b5455881e461425f802307d5172697985c8a58f17140f992c6899f010c02384ce9f434bcc2e2857b1f4150c67c387a89963053465886130c3e50c2a29c4b51a7d39ee73d8be102fe331a96bcfd925ae0ae236fc6df033d49fe17e927e960b14e410d8b04a37b46f42ac42b38bb20aca83bc50920ed3bce1d181391de547a68f487989de70dec77950738c4a41caa28c18d18a544ae2f384648f67121c3d9912b06aa1eaca27c58b1eed484e2439212a89b10341f753698bfe19ca7b4c62f1ed14cce33585a308664cca99bc66b266e13fa776c66b092218f477650e38a6a18fc1f485e3274a18842b380f5245940760a090e29dcf14bc9b442b5849a0ad480e8ee6a84b1e6433b4fc59f8a0d4a2c1c6070bf618043048582a2f33f9c3d2867688970934a12444388961614221468d8d1a51342ff9178a89b3ddc2fc868ca55f0de4957544b873a483aa24c5b10ce5479631691e4a88f17fc1a952cd8ace158c1e492cc85670e64810820b203a0acaa22c23d03fd0986184826106d9510e03b808ea8830f5c2544f698bae3da2a1fc431079d3bc6243862b1de150f628a85bd215150ee03a8026a61b19ac98647258c16180c1d087251fc150e60db807b037550de01a8326a86b3f949e344ef8cca13baa19c9a3049a244aa18d2f10d45506e393941a9db73f9481b44ef8286109ca0f87210ea23b6c30584eea72f0dec9cb538b8cca4e2aa17c56907b61582a16c3a9130950a61d09428a8570ea44bd5429874e25c2863cfbd218d3a6e74d819518c1509e2ee868aa84b0e7c1a8542387421a42a10c0dd22fd45ae348868f0b1645aaa0fc24d263d16362c684ee8e8b1d1425e541d8b9e1a427cec5151f39506e3d090d89aa70f946a947a78c5a1e9a900c5e3240150662d086a2a5674acc3c25409884e5022a0bc5e708b9505622e9413881e0fbaa08c07b02a5503e31c865a9f733ee494a50718b7a140c30185f920e2414a834c62520d1503607082f6a817319c0c88d3e9eab142c7aa54098bb642aaa03c5cf215550162168f229eab17040448f54a80718d43528fa4a80311c42d885230f3619c29ffc50d0ec94ff620991baa7f7096c9845377816217ac07180e126ed0f861f0845e8d27122434953f98bfa19c28d0c01d0042056a560c6350d451bbe39f8458843f087c56046d78dae1bbc8d0406f80de026a9fbc28b25454fd631080f909e6056a9f9c113021a18e407a4753882a00dc02080d70ea54fc61c49190a7df037417b53a78a2e122c1c393a70d0d098e04992d904c60daa9f6c20b142d4fae04488e6a19b10948664765890e402a2a1c5430eca43629f4c14127cf141c35e53e5826e4eb2224c50b08914f8e3838720a7c31094393474d87461d3297ec17325f94b9613092e4a61319ac984539b8c564e6a9b7c62926dd1dee333877a946716c45194ee380823b8a127c5d3049d46ce01e91b2a50f18949434767808e1d9a396c72d27bf10942818446a7bb4d3406b81baa07b40f46f28c9b03022eca9edc249118d3d7e1268f5f2041158631d85609e771a6c79d869ea7b3070404c8c2ea7af170c99f4f2381623c8a083c421020d4f563ad8522a7a73f9481053d186020e6c87853cf8ba211c42f853cd8b9a17c29e5c3d10ad2427a9e4c95111f60b6c4645021860240829e3c24d06993f1e2d98fc6a74b18fc9d253c58eee4f0e2cb8686a7830f141ec512b9df63e5c89553bf8c0e414a9dec48b22e94eee23885f6a65b11d42d985f691db16cc47651ed82f2149a8e6c46923d911ce2398450888b17c49968444a35b444c8d691cca4ff050493f512ba25613ba990c5bd26414ee61ec84a8a76f07c49634a2188e211d4510495788ea255a9ccc66727314ed620a84a8a6a34d449cd52b78b8e4ada862d03921893d6e2348f5aa75317ac8914f5b8a224ea478a474d8e9a3bf47ad53b3828227f23d9cfe70f661c8c7cd84871eee162427753b19e96129a9d7c51721494eb628b925ca757145c8df53a982c2149a97bc50b25ed4e9e2cb84f6a74b0fa426753a388e2148a144c24905114e6e2ed8f768f4f0c041ce92b10ce61e9c9cd42898b9e4afa13dc27b051216aa9d0c1f50aa149e62ee9278a73f0f6c22851ef84ae47ba9cec37d048e0b6c13a52e3849a0ddc04482db069a1ad4971539ba56242e23d3c7990b163c7c3d353998bd61dea9cbc13921614e560798114a72716c4338460d8a5e183486c539186ee4aba9c7c249257d42fe21085f1217e114296fc0f502291d1696f8744a71b1c941aa50038ec2400c38d50db8b9e436a9c5c24d26e54e2612991cc8aef05042bb8354a70f3f941a6520b870e) (ReplayFast.packedGroup 6 0x18741b289a889fb15040078987073204f41cb823b0b36169430e85330a6a285c508891911ce18c42dd824914364b84a4085cd06460dbc33f84fd0eae1c843b787070aad13f62d1861b026e050427e456f95d22bc419783c315c9150609e85330a72080c47389550ae20dc457580698cfe1502007c987001e20f4034833f8a66284450e85b705b20dbc81b87a10e0e286c29a8a1729020cfa0ebc23b0c1e14cc29a94770cad02d63ff80450b3616941d68ff50ffd02ae1e1856e801f003c384861d047602d40eb80ab12a91c2603480b5001e16942cd90570c3a08ec0eb87ff116e1c245318359141207340e08849155d1ffe30e8a6e8e1320f42b4856f8d4e1c220ebd4370ffd02ae11d861d064e16942cd90570c36187429a85390a6e3ca416882cf077202ac0d881af22c902d6187883d00d2003c05a856f03ae212609b860f0c36187445b813b266e27fa2b7c0b5026e0c3c41e80690b4a18741b6838e816b0c3c2d2859b001e20f4034823b0a6a02d40eb82cf1e522a3a0ebc3ad071d02d6187800f107a01a4299853903ae02d403282011561075e187823b0b36169429a82d305a23ca455340b58b4a166c0079057107a01a411d81d70ade02d20ebc535021a212401a8f291f0e01ec0eb4849951e21241ac9410816b45f4187859b0b4a14cc29a85390026006c05a8061042e080479782cf10920d641c9456f861e003c034859b0b4a14cc29a853901522ac47948203059e0a4441e806903960e3c1ac856e95630c3c41e806904762a3c553c84914f30d641c74a638b36169416783c31671003e0078918907b01a409e8a79070e20f41db841505de2c3a41ec83d00d229e41c3813d06de08ec30785330a6a285c50888e71352286c318856b04920c041a687210ede3e34103833314c62a1c32b923f0cb5298e11d859b0b4a0b3c16883b9229606bc0d881ab14ae075c0b08aa2907b08ec41e8af3164d20f60348a79070e08ec58e83b72936298c33f923b2906193459081d3107a2822531c23b0e120f0c531470984761c22531c13d0c1e166c2d285330a6a14e4a22909b2026521c5314a87a9064bb253cc539027a14cc1018a790ae22bb253cca790a8316543408539027a14cc101861b0ae2286ca40854115e129e629c813d0a66080c034800f0b2a19fc53c8359123215c41d68ab1116e04ec7f489fe94f301a409e838c878714d429c8237042d01a6a4b83c300d115c64aa94851421154e0e08a0880d308ec30e832512aa08ec29a806915f23ca4532406984762c6c1998aa7061e08ec58d860f0a6614e4543857104022cbc03485531652522c32d43c38786294c09e895506fa239a529c955070228721e1c23b1fbd0cfe2e685f283af2acc5508333156d03be2b58542801f14d429c82a50436003c1db949115f5003e15285a50c3a075c1b683bd01de0dac29a853904364fb4559833f159203840d58a7900e2003c97f81d2867f058452e828b05dd075e29a8539054a086c433886327da524c1de8afa81df0a9429a949115e9003e29a8a170c62176443088650a66284429c82a504362acc57d83bd0312294c11d8af7027a4bec5848a1d12aa1e843cf87a50c460bec0eb833f0ede1c3419d910f0ab203bc25b83c3001d2bd629a8a170c6217642998a110a720a9410d8afb077a2c0c1ac8a530476183c57a813d25f62c2450e89550f421e7c31182fb0ede1c3419d910f0e36156425b856913e6137432d4af58a6a0a9429c821b082a2bd2584c5331422168c30d813d25f628744aa85b72152140428684fd89fa27fa581c5a50c3a14e429b836b029205144338863004d2b5603380690691294656e8615953205cc5364415a8fe286a11dc23b082a106e2058f3e882b08ec570841b0a6a18545288413082a285c56a8b030a422822528cf3f0475185611d86151e7d292e098834900c2467a30ac615027a08ec570841b0a6a018c034841305ee467c525916314a12b565a48b4294972c2456a4615943a08ec5a5841509422b8420d860f0c3a185429a86a716be137482f8a9d0a26292a5a5c41b0d4e41625a2cb450812101c5a54b45968a2d5aa4bc535142d04fe2998537027d2d265a8855316012cc60988f4696132b242a98ade953b2a745b345458b6e188c2a290d895c314d429c8234953b2c242a98b4894df524c96e423b8a7214cc537823b03fe04f442683210a6a3ca401a841b0b4a18743538b6716622c2454e948f06d6285c2a98b49008e524c0e6817515c12bcea408a1a94df286ca40841b15e22bcc30e9497165e526409e949b06ee09bc4d4826314dd526e09e88e6a9331a9c57954979682525633f86a69683186c2544845908a2b7a579c41b0a662d9c5a08af30a7e2842a49c14502923e1aa48d3ed1231523e4d4837b14394fb69f68986894726a41cc898688372824a4786530c9e14cc29a84a308364252a47c5330a6a4254031919e96172c2c0b98161150552260e088b6a47f484456f9489247e19fc597548d94b62b2c1358ac6961740cc54242ed80b6015c1764a6396162ba41358a62951f2bb458e8315151d522e29a8537097e0fba422c845158d52260ba8a9aa90f452c168548583d2239aa41c5330a6a460e0319182a90314cc29a8a110ad6285aa3fc91905b6239a58cc5ef163151f62998539050a08e40ff516395be458c56547098c1e)))) (q (q (q (ReplayFast.packedGroup 6 0x2086009862d14cd1f2631190788ebf016402b805b00ba3c9c009862d0d163f743af85db10e91d7e009862d1e2e1d7c3478fdd0f920e5c410825d258529b624591e694d300dc5ae87991dca004c5348807270a204a534c0130c5a1e647728a679f9a215a52dd3d7108d20c641490651061290e1698f510599289e2128509215522264248838910b129c245851890b3180c7e64849891600dc42448558a5e4012009c01310c521361368df69093145c25447df8b5a16dc2d8933f1111072e24385b123b1004e31a8013151a1ee2009c5e9002600440c481cb02a61ece1d78ac08397016402b8189107e072c0198013006e043440181c120ba040c5ae88308eeb16c433b475388ea41da3a3c5bd21191c260cb8d048de7364418b8db28dcf187c25446bf8c4a0bf485846159a8e309c67e44db89d213ac243842510d1135e91884e888b732649988d4a88370e1c81843f596fe32440b08c7a85ff18f48b742e3901e4f5c40a42d7a026195a15fc52f0eea1bcc82a424b808a01042d4859f05ad08a620593c083af03640eb41ed828a0c2c96e41d7881a116a0eac2ad05c106c67a891230425023e18a8cc280d314345214049809602f4824804915b9012e7fe813e8093031c5368069019e023c11481d7057e2cac5808049009614e42998c2515de2a4c7d482672545012e067808f00d208a40eb8b2b02c62af2024c0cf011e04fc29c80690a66309457781b10a7e2d4411482bf16020754020803300e63e1c07481d70092012c05e860f0b4a187437382e315561afc125833316662c7c160864f248a02dc7d2836b22e106c6067853900d214cc612808f15de08a415f8b0103aa010401980731f0e03a40eb81b1166607b4373824b15560b8e27e8ab88497012402580bd066a1afa0f6c1d5009607b41339222836301a40478229008200cc0398f87017a186c30e82c10362491407d408f81822a0494f808e843f04fc1e88b40841b18b418087b2811f01cc034808f157106c60d882c101650416106810480d30334067806905c62c440399176827f087c54c8b3d027e12840bb8b5a827f2cf4424813f0e120bfc09f824b044a1c2410f8ae1151205cc52e424b827e1c2410f8a9b0496213419088848787035c1e142ff849614cc29c8c2515c2221a125cae1162504fe09f8a95043e2cf40af8abf0496289c534424b827e087c0b98a94827f0fd410f8615167a04fc5a28709083614dc29987530fbe0f6403380630496087c0938a27236a024400d806d05fe00b40af86bb09ae2aec53a86c9095a12d49268aa10312043a17fc12715222a0c53982ff0d921d1c26d4753967a04fc3a9821e84972b8412547df967a04fc5a74753817a08a442c8a668837106c59e47098c1e196a1fac21f167a04fc42a42ff831a49aa171c0cd018e2982125c03f007a2bf2114c0cf07e9087e10f8b3d0a6614dc59d83d8843f2cf45b2824b14ee212409f8adf15ae101c54291b514b6032c10f82290242048c566875315b108a617f8ac7057e2b240ea8adf045200bc01b9033057e2b2406b80410a7214dc03d8b55004e2a8c07491b3066a0f0c568421f95ae46d452d80cb150a2b7c20382ff158e08a40178041006e183c2d285950a6a14e45659163291a0a743ef870916aa2a8c08b82e3054a06040bf8adb159e128433f865b072a0c3c1a2821f042a2b2217fc2ff14f6183c250865a94f721341908a85236a2a5c5674a6f81c6120217fc61b0a6614dca3c83d884972cf412582ff155e1c245378adb02d62a12537c13f15ae031401c85330a6e128456c8849150a0f646ee812315be00b40b48063159e0254133829105162b2c6c7916320011c265858a5a85ff092c17f870894c72d9c58c8b528e131c245614a5980a2074a384ca9902ce29b217fc24b01b61c2482482fe8e131874307861b266e036c384424b95ba2cf42998537049651ec1ec424b812e2cf42cd85a30a6a04fc2308f4b04962d3c2278b4684972cf425085351e96186c30784c7145e092c4eb4a2f825644e2513c5330a6e01d487b809089fb010c07884fc909314cc29b91e085cb0abc172483d8a1a141c2858a2e8fff14442898a268e13025409e85188ae314d429b944c834f069c933456f834a07322abc32f11fd15062cd85a50a6a14e438190f9034a068c169821a89fb14e429b803328750afe11982bf1f3d0f0e1609244867f4aa436442cf8c3a51f41928b5884770a448a541d780e6023a055c39d120501a606080cd14f5003e00780690155003e00783970786075c48c8069130e166c2d2861d059e22dc1cd89a9067e0d920ebc3c303ae003c1cb89190476166c2d285351e522d64167423b80d2075c5298987001e169429985950a6a14e411d832f09fa2bac57c8a590ae113f60eb84fd00d20e3a11dc06903ae294c27e823b071e2c6a27ec3c31232218c05a43c3930e003c1cb85a50c3a0e641d288b71352219c43183c283af261c00783970476169430e943703ae0e641d288b71352219c1e1d49306d9075e48c8069001e0e5c2cd85a50a6a0f0c79482cf0d4e075a1e1c23b0c3a0c9a034c987001e0e5c11d860f0b36169409e806909fa26a41cc89190cae0f0c54382ce89fb14e409e8533001e0e5c034920b0406261c11d860f0ae2195c2b4856e80d313f42a08069070e26a2034c4fd00d2150600783970b4a) (ReplayFast.packedGroup 6 0xaa6662817317bd097e00f802302b5076e4618899073a228a057c1ad21310176017914480b7097c057808480b311d423589b280af0e1c78640378e463f9c7cd87a509da161433b40358b8e0a6414f81db040100ce0088043202100a625f918500460fba00ac03108760ffc1e940138b261684150401180660afc009801500b6084c008885710c61fa44018301073200a419e8679109e1e3c32790c88053004400987e90052200c3ed8033006a0cac1b78edb20410046008881680670044014801300ae00cc00a8035006e016c02c87e5103e153c87382131002206c3e782f110460b6c2bd89a30112082c5e04059805200dc02c90e7108d01663e887db06f2004401a8037108e153c2bd82b310ad004615f8863002200a401a8f0d00260e143f482a90fa10046008802900ae016401a8f0d0392004c1c282ed0fd2200c3dc883f074a07046d383590fad0046014805b002600541098635006a3c341c282ed00ae00cc008805d24060ec405b902d090220fc3f4882910ae11c41e08bc902e636a21e0cbff194a0ac465742a7848e0ddc13a86b5204100a6412802910520a9c3c942a985b6215a153c8570fb611ac2d9805700ba00a423e87f7006a00dc32f8625054e19cc33882a9087e380c18b8ccc855300cc01a8b85062e2ef2153c46b0b66177c210805700ba00a423e87cd0022004c05b801500b61e843cc873f0e0e17dc2f885690552114c53e83db26e615841538215186d0aa623585b30026005402d82a9055a4dcc1098afe849f18949c94029857e218c00987e90052215c16d80110026015c12780b305b2179c3fb87d500ba21743dc87d10b624d9c40b87dd09064a92127c7d510ba004c42b85e70fee16c41278ac1072e18d43f087e90b6203b440b424f8c6a0bca0e1c5b101db0e64894402990ae1f6c3fb86250fc61e4c31a85b1072e179c009805900ae004400a805b00ba44a417a8817107e480c05987b903a2084c40182fb005220e4241922880531ed42e985b1072e197c01480370a0a19c47c08dad0f421e7c2b481c30dfa1c1c3c785f7109e082c88785731c1e32941e080ed049d1f8e31a91988fc3179c00982f30fc644a440047df890e13b23eec033006a40d23edc85d0fab1f6c3ea801300ae016c34185c705e21fa43e8885705b61f6c3ea8033006a39145e7826f1bf11f6e35287cc8fab1f3435287cd21921f549eb805b00ba15fa3eac8570faa1f341c587db070e0dbc159c0130fd21f4416d82b28fb7004c00a805b04261e3a3ecc6810b8e0e32159c0130fd2213c40b8803049a0aca3ebc033205d1f563e686a50c6a016c82193d700ba15fc3e686a52191023e0478e61062e32e23e6c2bf10c51ef61058f688ea7188418d904488370c0497142bf8f261ef43c9875310ae004c02b805b05ea17743448661006600d43e687d1048e0b6c15f841b102e200c1db938f178e37ca15fd3d7108e004c02b805b05ea00d43fb81e9057e0df46f842bf86de0afa3e6c7930ea6004c02b805b05ea177401980350b8e4c0c7c7829d06de205c12292bf100516ee0b38d5c886f0bf48bd42bfa7ae099c0098033006a00dc17687f7108e16ec0f482bf177237d421b88248ea71d4c42e408f8622023a3a9c7d50ea61e6477288570f9a3f323eac7530f323b9442b93851f5e201c01b8b5c8ea71f5c3a9850110ae16c42e7939321b218943ec87af0e0e004c01a80370fde21c43fc854f21ce15a49be87d48fb3215c3a98501272617e47e647d78fb2215c2e787530a021f6c9c28013006e2d743eb47db88ea16c40098035006e1ebc3d587070d5e17c42fb87c90cee15a416c836f0a9e4c0c3fa82db0fb91f663a9850110ae16c401b8b5d0fb21eac357943d21b219dc3fe88830706439c3ed47d990f618ac53347538fb200dc25584d110ae2d74254848b0fbe4e1443d875310f11f7e3d88f7b0d62470c43f47d990ae16c401b886d16ba12a4434861f09164e1443587ab210a141435786250cee1fe41b7935c8faf1fc47d788068f9b004c01b862b16ba1fc23dec3a710051a361bc868c8f27004c3f4478d85f621523afc6ff2725149664d8cd50a42336a26dc11103750b8e2e785f28027136c0098a5b0a49004e01b8b5d002600d440782e3100e153c2b4880510261f7c2e793850f5e1c1c2f884751015149626d8857006a00dc3af8525111643943f045258a4a211a3afc0130c5a00dc5ae805700b6099c17b885d0ebe3de4a2583a91062205c7b887b88ebf16d400987ab1df61abc9578eff0fee205c818882506de145433b45258026173c01b8b5d006a153c2a8857b0b8a1f5c3ea8a270fb2122c3af87db0f6211d4358879289b729a4009803716ba136c403880b0a4a12a4242848b1012204c9c287ab1f2e414c402452589b6004c01b8b5d100e140486c88151092201440484252156173c40944db907e004c316803716ba198441087ab0f623e5c358878d0f9a21243de84ab09a220e401985070a4a136c0b0815f170d1ef64448501006e2d7426d81370066050409d87bd094e1344292816102be1e5c33f8b8c8f7b121430f905310364b743de47cd806e1fec440848b09521e4c253850108ce134443985251dea070443b93110f991fee01b8b5d10fa3e5c3be88728f1b14bc01b862321b240dc280850506de12a4242861f09161e349ae82fb0ff5)) (q (ReplayFast.packedGroup 6 0x2bf623a8f5491df11d44774afb81ae01aa57ccc9f190e05845c648fd81f223f257bd43902b52bd65c48bd5062a2efa579caf317ea2e240b58ba095e72bcc6c0818119052bce0b3816f19bd2bc61248a728e5b16cc23a872d23a52bbe90c81bd036e0354035426583c20994576c01b06192bae77e941c952304b49f9435182820dcc96d835092cf1cd47cb86b11521256678c941c927f0774101493981f2188447ed0c102b5232e2e985d10b9a2482426c17f02f2326a137cb5d045213b2134cdff109a09a41378bcc909b21345df441b927e232c4ac893911fa106c4b342a785b60a9a574d1a91d952b96498846b123d23be23588ee92032f7466081731b89076e0ed83a3120126be137853f11bd1a4e31c8692935701644d789be80b301644d68471135526566ae8d7f0bde362a499c0b1245d24162e78a26920326541cd89c287430e844e18995073224ca1d0c3a1120a0e9c4b943a187420e7448041e38e3a078a570c14108fd2b7e0ee85508dbf040c36f4adb828204121fbc023004a0c320eac3f703a92b6667981911839222677d8f9702822a3c274858f11112b5e1818387196d2b4631283750f4d10de1b98436959f142c23f4acb89ea0552548c4250b6611d454884ea959307043704ac7860a07fa561c49110092afe1ce90fe955f14445574abd8bd63c4243ac43110e91e6e293879b0ced2aee1ee91db0ea12ae6904944a956f18d45464ab380be0d221b3c30b028a0d9a558c5d926a52abe21284750e9704ec0e0874b09d52aae645817916f12a9e3318f649543145c8154a9b80ce43ca54bc23d04860c9a54ac5bd23ae1df23afc75f27092a4e9da84a4944b037c97a480f907a203c5124a918a4e05849ef4a8f8a0e4ae22c8c53107ba16423dcc3750f712a263528fca815750a405588fe950f165c2cf807724d926d64e882db120d1b5e2998620820b42f453e400994fa1a3c3488f9b1369001e11086d70d92026c003800902092a1611c832294fb1ec453e868e950718dc2bd865694fb1ec4a0e913086ab0c040a0835486a305043d88723069e182c1a84a7b8c160d3a302c3db0caa134425c435189ae0d44302944e94ef164c34d47cd828214343e64a758a464d0c2f84a738efa050495a4a698cc64f82533c815079d296e2d891552709291e09b93bc944f109485548c38c6a196244cc07502a5222e77b8f8b20c9200e1d388029113182c1a948838c564d42440c50d0cee3d5c3b2487f8b8a095c1c292fb03f64a0239ec62f07ba175c21384870e7a114243ec83d0ff6291a008c0111fe502d600880b490f70044a49487980223bb243bc011286121d6008933290e7004465048718022519227cc01109f121b60088d5890d70044790486980224b4a266c0110999218e008933890bb004490a485780223f2242ac0111f29213e0089216909300447ff484780224a2a41fc011252520e6008928e8ecf00443b348318022491a09ac011026920a600890d2904b0044868482380223e4a410c011229d124e0088492903f004482d478780221e1a40dc0111dc1205e0088faa902b00447d841cf8022073a013c011004d01ae008806a902719b433581568fff17743ff480f8a2a142c4fe480ba4ae054a401c20b1005202671f8e3d089e30fa403c08308692016334935e90073da47c5939a8c2f186c308861725bd125e24b849107e508562f485e104292006820819d032a34223f7c5d30fdd19e62df8678856b0e7c15a47ff8c564aca3fec663283d1836311860c878311ac1e0431986e20c623fdc5070ffd1fe62cf92cc8fef1894a2c47f58a6a2c12392c5dd0e49156e11b855a80b710bc02d4029881e00a23f8c3b1196101be05f806e8e8312243a047ef8b6a478a3f4c65f250d183632f860c8fcb18fc90044738ba211ca3f0c65f26411f7631292ba8fb7198c98f47d78b664c523eac28725451f4645a889f06f222323e7c383070223223e6c37b20d91ee63578efb05fa471c2c3834c8f6b0dec9e847938b4a0db23c4c6a71bd5112e09c844a8ef3122426e84a48edb0d7c0a941d58442423c0ea4741808e010c94d472b896a3ae237acd2f089e34ca0e8c1950326303a028c051009e0742365c51b1bb51ad63be906b20e919e61248379288e19ca1efc7410f11002e365872b013a002c1ef4671877e0fdc1ea4275848e0b6c3bc86f504e913b62448639203112fe3b68450890302c42f583ad2141114e32280f8888b10648d243bb915222cc2e888a5084211ac2d98453116e19848ee906511621ebc3d5873f0e0e3e5c31b847d0bca22441dd8f591dce22bc22288ab0a161d92229c8b31152120422988ac89031e844568481115e1f2435288b4890322a43a888ad0efa22ac4598533097e120444f44bf915222cc2d986a5115a22d422987a12391114e2d984528777224444f824d0cca22cc45285b30842174445b83bb20ca0e843d78b350e4d11162d9846b084214cc2e88481116e19848ee906511621ebc3d5863708fa1cd439f87070d5e164c2d08fc71eb2111416c82db0e4e021c44685fb053e0e241b79449116912062d986350d4a22b445a848b21ba224c31290790f42114e39f845320ea22c223ec5d10e0e1cfc23590be88a711d439f8707279e50bc1e0c4210ba21142178c07b1e390bb615782ad1c490afe6218c3905563142159c63928d1) (ReplayFast.packedGroup 6 0x388a19ac3351a2e0cbc686433586620cd470c45bb86620cd470d45498b761522450c7ed1bb62ffc0c88d32912b11c428f8e8d118222841ba889498bf14dc8114c1f972a307a069cc5119fd02de0698073016e45f262dcd7b031634ca628ccf90bde341a621cdab0bde379a620d22524563d2201cc03b007130e60ef8026986f22e44564c2b8bce309e2308c2388be10ac1f7403d807600f2428d18b08be10d230ac0cd10a1152630a8549182606746744b8f971e3252605c93f10a1301e0c581931ae12c2e08f8b0a97fb308c6894bf387a204fc1488297050615341e385aa97a319a434b83570c4124fe0688bf2840724fc1018ba98a7218825d2c94b08ea250a5c7cc8d0bde32725b5ccb502e62f421f5c3c907d52d665ac8cbd02e62f625acc311129a15ac4a7403d807e00f46854039807a00e4605423996b208e49b2926e8de700ec6034225808a08cc03540cf971e2ea45b58ba4818b1bcc18983151b2501760628c6b191e32746448c8b044a046c203805d0e2e2daa062c0c5019e2ff2612cdb1188e064468a4c098a423952400c80118aa373c0c88d2a980f00e460447539baa089439486b68243048408f811719f51ca63a9872895f7010457d4bc9817a02fc020806a8b7715242dd81950326301a5b6c7e30d4d2dae1998340819708e411f832a818f032c06380cf1791032e5d380cb1b5102fe5b68b6b017d22e623a847111712dae06580c516d502fe5d780bf18552db606380cf01822db20cbcd511866065c6844c238322311260ccc5b032234d25ffc17718ad2c2e092811918d923ae29d8b0a90a323ac4288c408cf308e411f83268aaf32946558caf0cf2155a1ddc3bb114d19e665282b117fd14264e5850913e9105e16d867912050fb620b83c5045215ec1f649b5936a23523f6cc9518de064460047d38fda0b6c3e94b0184561c5408d8b0096b7047c5ad4c15915a229445a88a9152a22aa606c0a5076606c22a1c54308ea2b9623589da8e2b1c54170491b92362b9448e4bf3818630aa5eecbdd17d323bc46a4bdd85b626d423589088a87274c2a189cc97ab011c205806a979b2c147948328978f19a4088869701e92f06073806a96f301145bc43cba1660fac1e584a8816f2a3405b4bbf91be0b6c4884bb99a8206446344b95832234f25bcc83f004e07641944b67832231ca5afc19117292d6e09181171a012d5e08c812718e12d56334927102212d4e46e82db121d2cae06c8b2a96a31a9c31a8b389697014c0ff4b49843e1a9c31a865b09c61de43349262968b49c40874b43825e04425a0c1ad1f692cf692181e70832129a59cc65b09c613740884b35872e0cbc16688fe966702ac48c4b2f8b8e49b414e4a778cd2199c35347978cd6199c28c4225807a00e461142238446089411682211c3908961118e0b044a38e2111c223045e08ac70a4753844a08bc6cd47299b42088c6dd47099b72088c6cf46eba216009a35dc3f502f21e5a34dc993074e24c2338c16902da2dd21fad02507e916ee6768d47032230622a4c5490336063c0cc8c088a9318540c6818b1819001e15680068a770fe4384818b181d0fe66a68709185d09ae44981c1129507566678ccd03aa329a098cc6f19de05ac69840fd81fa04c45fb843917d104c621d843d1d6100563528635002a14ea07ecea917e210fc7644015802a04c435286350cce03f434d85930b36178434183f903a6460c030865509361d4a07ec1cd0942005409881d301c61a9431a86551dc63f5c8648f4b27aa005409881d30d4a036c31a86552192105c84a8fd71e96038407180bd002a3b8c352826b01f900562a486a50c6a196400a84a10d4a18d429d45498d4a18d48ce81cc802b1a9431a80150d3d14ee53b8680802b073435286350cb204cc84d8fd7035606a486492991e8e412405e80db23023394a3092c50a7600545fc453b8b762f3a00ac1671ac635dc6ba8cf50456046c1df801487f30fe42a540fd8d4a3c6c2e1863501fa152432b901b0642410a07ec6350d4a42940e6928d1eea465407e84a10cb103f60e68189233e194c07180fc87f304c42a88321248109ae96281890a9209ac7298bf11c0a336475b8c5b0056089c09183fb07f109ae72e8e09044e00bc13543f98d761b24932426b880a4b140c48ce502461aec3648c6724ca2fe207ed2c50a763b0c72b8ebb17e6317c1fc802b24ca1b2436286eb0e5219c475685491c0e089c13586ad03de03f466e46ef84160f7437747278b7e091c32f84270bbe2cbc39387510f42402c2fe9116965f181c2fd92049657104c2414b2982b650fc0134b279bd205ac64f437986f209242df936906992c862d987070e6a11049e585f0963f269c3b089848b8b094c29985c50b5515562e686310ad617c48fd85548d1b09243464b1d9e3e3b94180839d23c92c6e2f2877a963344447d7470f8cc611d421285f70f023e5c9df8eea8ddf02642ef8fd925ae1c3c2c786ee802301040084b13823603ac18980fe9623104c8d2409d8a924a448b4400180760b5404e80010d591bfe31290650dfe41e2587c5e525e51c260c68708961730546a1819119d5099613285aa9613372c663815f1add2bb600e8aec960b077c10b43f7a0be0fdc1f74b0382be3392580c121024a31aa57fc16502be337a13ac20b04e929ce1268a72931f18b4314862b131d))) (q (q (ReplayFast.packedGroup 6 0x23ac18b889515ca22e2083c3b1191606d2017c4db005e41240e680db034a2bca01fc9cf13be50cc5018511020d00be1b784e3043e136c5e386990c9a13841e5856101ae1a9432186510cd200bc14b8291236a2fcc92186e709520c9c62f8485036a2eb458585ef1142230444d826b20720bec312865f17061e7c88788b0805f136c34c821f01ae1a94271864309c21934334802f04fe0a4c2d5803f063e07dc246848b08f231c201fc21f178e1a641c78a7917a20bcc92e848d08f210d4313807f11420eea017c4e3043e136c5e3869909c20f2c06b86510c9a1344378907d077e0c3c1c28327060a187c37391bb0de204842b08c8f0c4e00fc39b8871058e00ba438c627007e048410d802f8446031c0178b8b1abe25bc1a185751e991cde31388a117690efe01784e3043e2f1c34c84e107961a9432186510c9a0e3c53c8bd105e6127423c8627077e316c1dd4627975a17bc5c544db81ae2b0426d8bb12326138456080d709b62ec48d191b5253a19341e5856109c619443138325060e3ca408881bb10e221f2313c4e11582035c26d8bb1234646d494e85e90c9a19447a4855689b72b042cf907d0bd2168432684e10796158410f86a509c6190c328866906de136c148889d20924a64030804f01aa28cc3138385063e07c42478215102a02140888137066a288402c891b049a282c49783010c463f12313c1e50ac23d2410092ab066a28844ab891b0c4e282c39b8cb0866b0cd44bd898112fa25d44bb86b512f1227626d82912079136e560859f20fa16842c980d7053a464c56085930b42035c14e91b50bd2193427083cb0ac2138c32884db064e0c1c182811104361b9c8c681bb03ce21f62a4887c89b72b042c985a101ae0a748da85e90c9a13841e58561043e1a9427186430ca219a41c784db095218840f3918d06163dcc0888549036e21f65d68b0b113617bc19a44db9582164c2d080d7053a46d4271861f091e0db403a84db1e69142643e85130a11226e44e856b113532c65018caf88ea273a651c2331609319699a838e8d53122c96893b881af484410f80d70d32328c3348b7f01ba0a3c97a40d7958217a435485a10b26193427083cb0ac2328c90884e3195e4f7406b8b7f050e4a046324caf843e138c5aa4cab81f20d649c14ca38516484481e4bbd994636540b98bbc947335f474481711d8d28865108a39144211ac5144c7398e62dda2cac5950b4a0a7a438d0d510e2005c0a94871837643544384c43997a057c6b34557983e310c655817502fa155c2f78cd29957390c64ec5ef1d0d310e60f8b8f193a060c6214c1f983e32ac0ba817d19c132ae7478177198532766d285ef1b81307e6e38c9d0306379a5edc59722012ec62c993709757205460f4b7f96fe2eac5d88b75030a32625bfcb7f02f205d40be8b8696ff2f6c0bb817b16fd2ec60c192fd17612eae5d592fd192132161d881ba96172c2c6428d8302be3382642c17702ca3212585cb8f1a9e05ac6f34121961604825dac1b507752e2e5c58c9d176a059c6a74ca7881e0fc21dfc0c7077e36a2652cd4902ce2eba650c12f178d310e6218dda991f13dc12f83d8991701d492843eb8cd21e3c2b083eb1e852e2e3ce8ce102ee05ec5c54c8982e605dc5b74c7391d60eea638c43500fe039c92b4c6f8bde2eb2632c5490775317e3348a790d320d64193831f0102494260fd441004d2ea6806892e92bf17a4168437192ae01644af900d06e2239218acdf11c6e0c546564a0b92ea11d44be4925924a25144a789470e7a2522492c9251752282a492c925170618943d186b10a5224b449490631239210e41684711085300614a9272975316c45c191290f46267c35885288de3165c37847c9a46630aa3bfc8ed12ae26ac48d82fd049a24bc80686251f8907560ea8c008e7310d424684a881db070c4658a330bee1dfc39c87810d5e25bc076852f183e2ea44a987c912952ea63dc8ba9122d307e4d1899f133641d44cc4ba9a2524e2c4f1453f9bfa3a2429f8e8094cf127462f83d88387070c48d4a0b93c627c450a873d13f927ae4d1856b1341277648482db11ad257e72185ef12bd25be50589eb13ba1cf44fb496394ce009a188d03f13c503160628c89191e0c44648431792c60c5c65e83151bf925a6097925e92c70c5c18983111945257e0478e0091db16c42da88ec926b16c48fb8b82925f274c23a8a069257257c4b789690e7a258a492c925125624d439e892e97071894a2443179bf632d418b8e5e91770a141774031805a00c40158b8281a349bc8c48ba8818f031c0684121824231ac08d8c8e87a748b419a43bf807e37446eb8dd31bb22ebc6da8cff077e10fc115811b07a522e645c88ba807f00fc01d8d2c92af4d8c2388956972b2e5463240d781ae2bec17480b30172007c03f8bef87de505a5bbc3f90775031e06680c681a3031c06880c9175d2c5e66b817317dd00be016802f00562dda0aec01f02b92c3644882db11192b9e3c7922d1e6529866c3818b1a7923ae29d88eb183e17bc62d48df88be103c6154845908a523446f49af827e0a645308b0d162e26bc5734c6980f61182076c90713a625d44cb80ed1285070e634846b12ee278c4a281c313312ff65fe8dac98d3241c4e98975132e070c4a14bff88e211d44e248c1992a37640b58d48866b0cd47318d250666) (ReplayFast.packedGroup 6 0xec036cd1d0e2a36b201dc89f06f622d2002c02f09360034799864d0f1e077c352945f215e14d43348519000a0a3413e823307d6208498491fe800b00bc006853509c6126c5aa836f1e6619343c781df0ac2128491586a50ca20be4a2f863b215e140413386690a3228cc036830f070a0c7c37886c110aa0e5c09b856f0076001423c83e510d640e433b87991e3e0d3c018c89f0382267a002c6c10f1e1784a2f8005076a083c1638bc0800b031c09b8397146606bc8b98461043a022c5b5812100622ef458b83430e261c6437481ef03d615d400286b8811701641a78fe70f4a19dc497403b824200c46d1803b08f248cc0eb844d00c202f43798213054a326c5d9808b0d8e1adc04f8c31080630a205fc4db0e161d6c29588ad13d23f644be403b8062031c5c78dd501161adc01d80d281171b3c075406d8446146202ec17502f22e12006c02f00ba003432686430ca20c941838b3901de0cac16781e51946138c27080cb15f643bc18792110d4a1284915850104ce19a42228519179230ac05f84f504f617a434c81bb02a601b404581bb07762e54062c1c11fb5022e0908039006237543a987290d721b0c38c80cf01160f2c6df40bf864a21540da83bb07f2210c62d400d805e0174554849b0cd21284321864d01de08e40098ac119424c1431092110d4a138c32884e12456099c222851909fe0f0c1af80f9185600341d982eb05d2202a006c0bf0062328c00681c316d62c5c5ac8bbc801b031400640ef805e01742ca8bb115820e5c14c86690936190c31082f903ca2f6c35284e309c21284326922b0a02134428c8a3309fe04dc1af80f90ade0a140fb8bcd06822a340d782f108ce11e41f7855501de14fe0ba817906f62aac5b48b7b055a245a1f7c2f90a8a0f2e077837b130a285450789170ad6082c6d040ef9346269c07789a08683054c1da825900f6257a178c137072e06bc073806b103214fc1bd885e850b0d7c92c405d805e099c1788285051a09f432691ab0cfe138c32186510c9a484416c836f094200c424d85010a321114519822303b20c3c19382f90c3a328c5aa83410b3e172c2f486990bce13fc9ee8f7d026e02fc00690390cee1e843cc87071e3e17dc02c936b123500360908d8d0ea61b3c374800d00ba32521a0c651064e187417c8a330a3248442808669158216ac1cb84f5085a215402081b50a7e14ec3e087c70f961f0c3e287bf0ad6519a178c02f0cfe1284018849b0cd214641e5830f0c9a1944270864309c610d456082f10a6e18741e383ef064e4cdc23c81f724be15bc0638b0722c621043818121110e2a647e88b250e2e05cc1a08a5706662972178c02f0cfe0f2c334849b0c8610d4560839709c6138425090e7146619443268385061e14641b7850104ce1ea45aa831f05f20c1c18286f109fe04dc2b782f108f2155626d876b0f02155c1a78fe70f4a19dc4c28a150aaa283a2abc9a3134215544b8454589b61d6c3c0852b1fb64f3450144db9df61abc1a78677134d0bc627f84db24520bc40d7815289b7031c27f8137072e00c465383cf09b614fc43583b520720a9433b87991e3e0d3c4d58b6b1602394229fc819069e3f9c3d2867710bd136e0908da3171e375426d815300f61bcc07fcfd10d6e1b44075c6e9001b03fc00680eb03d633da26dcb8f02422a340d7821b0ea6376c36791b118a110d62c985a10b360c7c14e43cb805e19fc28c849b04470e3c32181d983b218742cd933706b22b020ecc6690c422f441ad92f11581041e29b85a317dd035e1208afa805f00bc2f38ac1043e3284352864309c2193411180d70cd2490c53591b52452118461585970b5210bc929809100c203741e5820903b2205440b91730c420c2c07c8307020e228444f829506e6224a1e5c223005e138492185e7236a1184217809101ba190c326859724522b0410f8ca10d4a035c334836f195606d45d68b0b0bde228414a43c78a6e14d42d183ef05010efe5d781811bb10bb65d68b8b0bde0bb43ce8cd485db32945c742818bce0a0214acc15052720f44554281a376505a111c02f01ae40f20f9cd031b9606646a541d585da0afa098cb8502f6334a06bc1cd0c9a48442f384e10c862b048249299268e06ac06d8c2b08c2494c8c386f0805f035c326802f245642cc2b091ab03f207cc32185330cd2463c24e91130d4a138c27084d1026206fc82481cd009e036c54684f903aa2ec456082f3072e070c492822304ff0dcc1c089a6844724ac1bd893a83ab1a941c78b5517a20d6c577413181ae1934017922b2166158423c91ab03f207cc32185330cd2463c271865109c240f414891b5050229ac035808d175603dc938830b160a06d44af83b50aad041e6378c1e81db0dec29f4077864e319201fc1b518e500be06b86a509c61944270864d04ce134410f83cb0ac2136c1cb8bc7005e1aa423c80772092073405e80d501b606941d983b105323ca40f2822301da0f4401f8a21125e1514289880e807f28cc4dd88cb147225bc297856b007d03b601e86e700620c9407681c31d0e04c4737811b03aa2c4c18986d280ef193432880d709c2138c10f84db178e00bc5bf91b50d321a94321866900ee0cac0834077843e0a5414085ab00ee0f1c39c4107820e12a41ec827f1f2231ca13fc6690762299a083ca6b020e1d8c4128b7704d6)) (q (ReplayFast.packedGroup 6 0x57c66c40c583aa0afc10e8e46817f0da41c8408f9bda36c2036cd81031634e2017c17702fa059463d40058d4a023c0e681070942126c06f84192486140423380c5247a04dc01785e7000a19a4268864d0ca204843218ac1011608cc9808157085a120c8d288ed078e0a0405e80d901f21ea4a09918b05f22b9c103830f0bce2b041da82a5072e031c6d180bf0fa201b45fe826d176508ce334911f06be43bc17786210dae080c11c8844820f00bc04780c5020e46fc0ab4107811e073401785e701be10640628ac106b2490c5bf40df811e031401786a50bce190c2708ac10466126c06f807b020e03dc3b641078cd2188479981068467179c334821f237e03e4964903b02aa205c63440c58d4a03120ecc67f0019031601785e7000a031417781d908324b9c072864d04661e3c56082c10f91076617787e3057a0b0446f864d0f1d0316062802f093645d428c40df8bce48a428c40c5818a138406f80d90905031604784e1039a0014062839101be490c00640c5805e138432186510c9a023c0e6800501be120c921804f001a179c5608b49237e087c1b7839506862f441ab83270ac612342478f1d004e07d4062829481bf1934047802f039a00140ec82ec811f1a941dd849b06e2106401785e7011e0bcc00280df09a22db4326869707660ec40d7808b072e140423381370cd2120c1e388ed0a32018402780f90c4244ac0a583c307ca20fc57343c384320be4177831516a641841e186fb0eb614ac1e5853f07a70d3c7f291c88797268c4b88903263223421e1cefb0d5e472420b88d0862b0f0c18a8b7b02f232b21e1cda5174e05fc6464371805e023c352837109c20f1a1ddc02f011e00142f382f301be40f21b8c5e70cd22db432181af076203e491484610b2e4e0a179c1a51581023e047802f000a037a167cb5320c21414a3840dfa296076494c80df059d07668a585e708c210bc049408f800a00bc321808f2806179c17983910019023e099864d005e179c00293bd03a64a64908806301aa190c3289403158230ac54682f3072e1e3c8c38391065614642848077011e2ea420d81d9028235a2167d27d1e5a006c1674343872a0e4418183af230e0c9a1a0cd311cda38ac62b83358236001a18ac17302ea2f12178c1ad2479098e1818262859f2d0c0da42859e522c14193427d82fa05ec5ec427b9912300a062c3f9018a298211cca6504d500fe01f832484630d9c0884225a15a0d9c375408fa2be2eec18a85ef011d00fe563832a805f1934002802f0126006c6b0915322964b6423c84e3022200fa0e1cdd91d0a05e45f5408b86b20e4203bc5091af23a140b68bea805f11e435286430ca219340028077038600bc2b78b7f0a02126c045856f0461088e17783cf1ca23a1c83087d3107e1f3a045c8ed0cd2022c7df83b3135630dc4978a0b06f6075e8bc87b4811723b41778bdd03ae022c49741d7864a188436b8203135d022e1cb813705f20d7c4d5837b011500be0e1807708f21a9432186510c9a00143348ac10d82164c2d0859f0b3617a4653802f0446140424d84a10a320f3c310854b044a075c118ce8700bb01746ed41d785de075c42181e506560dc4856921f10710896002813708f241240e68a2f009e1fc40a5886b107e07743bf83d3062e24da111cac10bd2167c03b86a520fa2dfc00286c108f2412406a80610432142473d822305de246c5ee82bf043b0ac470841c380ee1a943218005044a087424d8519266e003428c847920920734908804f151a0ec442a81c31d0e39443e79060843b089403b86a524ba003400281cd24220ecc1d884790a1208747438d7902d2334a112c077001a2b042cd84e30c8619a482480d5039a46dc0de40778d4a190c0028391072a0c0c03b83590762073481e849b266e146203bc6510d4a00141ca839106060c9c0f2864308f219343348ac10d8201dc2c985a10b3e166c01787a9231e152c5a88f410a12075c19a4077872201dc2d283688447334c5f5817f1d0908765ee892f13560dec720407787220e54181826106d243748c780770b3220a42a58b4a841f19a407c8fe307620552104ca6504d62b720f7c1691a9507ae41f832483b324f423a894083af28842a18fdb0ad632ba003c333000d03be2f482f5176103b6689818b1ab503ae1469028813f1e746408161170d00be33480f90d2a16aa002c00501d601d404f864d005e128491586a50c86194424d8b3d0cd229ac8da917f0a32018406e84f51646188407c80ef0d320d7c9148153156e300419581c3062e24ec4a680ed12a503be3608ac12332329c94e81dd12c503ae04f864d005e128491586a50c86126c002866914d6146427f93370b2e16a403c885504120244069c06101a1033e6cc8fe2813f138c017849b000a0a441418297013e01d435286430ca219a453591b50a324e0411181d909ea0c9c41f925f0c3a4c042d586990375027e017800509361a943218a6b0a32088c42a9336801b1aec1fa8671251231d2002c02f0936003479990af0c9a138c3c781df000a089411982eb04250016002802f09360034799864d0f1e077c250922b0d4a138c32882f90bc2517c31d90af0a6a14041338299244208c45aa90ef00d6461c05e82a5181a146451981cd02421b0442a8397058e04dc04f80c7a07200c41bd9179069d027e1878da31b8a) (ReplayFast.packedGroup 6 0x15be2e785cd118915ae82882ab055e30f22abc17b1ca5155618483050719128e6658be502ce35ca055c0ab09462cca29dcb031b11036606c9232863f0c7c92c43f98a762b641fc4295932a059c14a400b8ee6002c36c42658c3209922a8d40b1bd51516078914c8a874af46e2453b826e14ea295c6632675133e2d893ce819b033449f411f823e2d5a04ec23d013912ee2d38a86891f133c43c41f98afa07e221fc5d3221110f6336876688730e8c21c443b9d36379221ccaeb069d10d61ac83b6883716742d3846485c30d6415f40a18186028436682e087d7199c1c483eb02b5105e336911c879719b41ad887b0c410f0e28a8a1e865f0cc41978d0e877f3b2c76b8e5c877739dc6338e5d1d4238d41578b34863333940c08bf885d70bac7628bf508763aba18bc2911e6201840ff4315969e2c542f78b62861b14dc29a85a30b365052176ce991d3e3922175c2eb17ce10e45f642eb887a10fc75242e9898206d20f7c2eb05d201aa0b8d19315e500be17681ef005e32640b18c80805f00bc0b88c7483df0bb41dd817503dd0bb61768c91005e32fa176c3bb1b86057c6b442d79c863274749417785ae05dc6a6816b193505de57f817719050b5e6c08cdf02be379213ec62b0d163eb425d41c3838609f417641e1a4b20c340f0829a8473235446c88dd0efa236a0bdcbff0631027e04f817b04722e5c0c08c74847305bc0b58b74826304c41df8c94826304c40b9817717d507e60fc91aa8447011c92983e5187100fe01f82048393300c5b78167183501b60368de480a7014c6f540df81b24272029cd89031634fa002c053025e0014334863520fe04442cd80f480a700147eb805301be03748bf81c904720014111819705ad0bce28c82f1891613fa16bc05308f208e48be80052192329c16b40df800a3f5c0298635016e41fc2cd9119039208e433480df08f20bc418a83cb05e50c5603a80f9113205541af84f323710bce0298239000a3f5c23c800521923f5c6538635016e0b5a178c0051fae014c31a80b7039243246538239032e0b5e9ea88a681bf001483f85930d02166c2cf80530c6a072411c866920fa037c03a92ea8393014c06d81330472072215fc391071e0a4419342a9855210d464f42a982ee105a11cc00500a64324334863522323f5c83f84e1016e0ec465385930b3e166c11c81b500ea03e4154917f0942126c53593f500c2258c1e7883f20862b7c2bf42a9800a41fc2cd86350cd23f5c02980b7047206d407c80752232167c1d8907d02b508e68c9805284470b0483d8f7c81df03bc34f421d8552372210cc7d9071d03be3508613226d03b60d79086811705e40ba8b8c80ef46dc0da40599b0a338c0b38bf680a7001483f859b2232420431a80ed00a6086424d90dd0769014e0768635000a41fc2cd866900ee03e47eb859f0b264324653908122320ec40d280590d06022c245814b0f5241f418284a11652014c02782f501de1f4c18a408b8a320f0a02cc00522320ec4076863520fe166c334807701f213842cf90c900b2122c86587a920fa022c20d831b0942439c16b405980ee001488c81a5076203b431a907f0b3619a409b8fd70b260e5c84090c9043a126c25085190c420c7c2a892b705f20c6c32b856908f23b2c02c8a2117ba16bc295421d8d020f0a076c00500ee03b431a907f0b3619a407c91190432126c310835f2111086683f859f0b2641f4340854281db01dc0029119076218d483f859b0cd203e41788fd708f2167c2d085932192329c84080ed0a02126c250862124b22bb447e8551219629e49408219067a0874111421988f218d432b856905e60c5a076d07f0b3e164c8408fd72232432483e8218810b03b46d64077800a41fc03b849b0b3e13fc28c8015068501de002907f0b3e16842c990811fae4464864925d0d021514254848f00ee150c2848479078602149d091952092460c11c42198d0214249a586810a12062423c81ab232a412411c8061017a0bcc3298219057d1516002907f0b3618d4334849d231e01dc86e8f3b20fe164c340925d0a120c141838fd708f2167c2d09081223243249a580858356465482480850472013c5d5918280ef001483f80770b261a0492e85438a1207349a54077800a41fc2c9868124ba3f5c88c83b108f20e3c28482f300ed14fe1bb837b11c914ae465891b0be64f8c7f044db907e0ca222dd47326950f2e0478bb9184a17bc1e5443582fa331220bc1831b910c5e18b894f128e250c20b8944883716842c9829d086a496220bd46712950fd6184802687df0e9437743eb827a03e21e5cc191bbd0f1e0308348878714249a543bb830600bc0b58d4486e30eec1b88ce302ca321a090c15f02ea35b2063c08f132a031c0af812082f71e7404f816502f62dca1ddc37102be05dc6c24371964e35421a1caf9204e2be40af817317450d0630a8c0a86332b944e542f3872e0ec41d980591236255c3ee892e85830b047be42ed975e06146e042bf8682393a15ec17b17390a565e78bfb0bde2fc2140ccb319ce17bc66c426d831a315211ccec91cb617bc76a41d5851635820cbc19703aa30840c88cf4846714d4299947514c5087602c895714422f7418c8be883ab06340c58c10824332cc2f78ce6813f027c22d41079bbe33640af8d7e81bf14246718de902be3612063c995011e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x464c16282d5a92a05c2162c6a702da42dc2f292612166158c01283c9213e0b1418a877b05d607fc13488e882db13440b68a0484fb4ef417893ad08621a9c93093d5052a28ea014d299005109e66298e671c9234a471380cf81860cd2038c2af0562384a014d04901aa018c03880290d8230aa014d04900e2029c186806100c604cc067827905aa19b4577827d0c6e00a213cc0cf20920354038946f014e4ddc18680bd00c2018c8c992110dd628bc13c825f24aa504c2f185f708c109e60c492290bc6504c13c88a2819f41240389377061a013c030806323264844099864d14ee2db432193ab019e09f40a4831f06b619fc8c782eb140a28c44c4891d074e0bb213ed1b715dd033e038904916da4eac32192110266193405383db26ee0354030806309a2103c5778101019e28fc52789310bba09f2067c3a105d901c645c80cf00e20b5651782619a7e39dc750833112f905b64f489db13ea05ec39e8a0281473d4405140a1877e2812038c0cf209203540308063242204cc0c48aef014209843368b651cba319c73b8ea11b1208ac03891b70776156c1df40a1a09203548c99211026605b416a80a10cce0d8c3239483236d0d8ea2a88cc81430dbc1c88e5d18ce39dc7508d8917f2099c11582af01421a6c0b789f50d2a281a16ac2f10b52167c16984a28463147413482d482db362474a816d17f1033e824804f00c2464c9088a770d4e190c067885d0462052443d831f06b619fc8c782eb13950c7e32690ad102a18841b1831523224a1401f86d2862b19ec250829f0db108c6353904900c2018c0998aef046219fc0b840cfa092190c353921114ee193402785a7026e033c33f867d063e281418a8fe30b9627a450489f5159e272a18fc147029620c424587a909ee13e418f85a9165e1552067d0490d4e484453b864d01aa23b48d0825f24c2201c06783a105da3a5c51d40cf8d4e412447686430c9a03540309193242248bc166887d0a82128406786d9a54e1b4e13486d88b4f4124030813300c62bbc3218a770b4e1b4c8db45a7a092190c06a8061242204cc1668703236d157e28c85091da5103e22f840f061a097c8c594130abe11842cb85f68b3b16742d3846091db145c9e248eb864a237e309865691a7022457a48cd877e293c51d89bf13260e7474b48c58c22195a460cd651976059c5eb48b9800a281236cc6d911f1228e1d088a19c9634ac62a8e69066a38a241ec17b140913ee28b84fa8d3729240a089c28947128ca30817b0d36293a14ac295050106660cc883d1b99227608f8b5b192d226e0bd915c86db20a41b6403f807e0c74102488793de221c50c489593a627f43be89f0878f2b5454d83c70905221e4e8895120e627ea0aed0ef02ba07aa28ecd7b1d0e05a466a42e595d237aa038c07103360b920ccc83d033104a628e8e5882470474091812918d921f634386a690f321e40c7945090f335c40ca8c1c907b20f46038cf288c716c488d40e581ca118a438c6490c4121166a88c330336373a421c645025a498a41ec18f031634a241cc4132485206e5b38c0490332ecc5af8b709017314c69481911b991f8e42a83248fb3281c1c0838311991f4e3e9838306f6234a3e9c8f706ee270216ac8e911de23d2106c1410419076e0ed89c311460ea44b94003823a1f4a000c2d500021ab43648003202d1f4e0948cfa8fa3049408c8d18833335340cc8d04819f2ec4067451d9caa14746d644fba78613ea3e7c48b26c11f2e1548de902ea338a3e4c42d08f1190632086208f8f122c25247c5823634023e1c98f0d1d104e209840d079d1f0610882d08f7f1a2c7ee85db0bba24823ceca5500ea2aa23c7c62b0c5a263236cc8f511e623c447485cf084a1b64855477f884a142ca0346e192fa022408186e1172205f45c94773860225f2365c99f1412281446e85cf04922e7c4be451f8a3e1b2a3b6c22927f91d9e24381048de71bcc4a88f9b0f624e123b1c14d10351d4e288850713911ce62e7847e8e6f457c1bb88c88e530dcc4a246f392921df44a1451b8a363b3a346c6f31da516fe503838112950f0e39485bf0d1a176c1e147298a2a23a238cc51514511ae61a386b88e2f1f3c472837d12a514fe29f88d10706269a365c6cb1bc911ee033847a8e2b240c1bd89168d973b142908ecc8a3751ac6f1851b1bbd147e28f86cb1bc1147e28e851f1d7d1c4e8a190908e17281c1c188dc8de737ac28e8ed08de3281c4cf837512950676617819d1a091bbe6b88cc902ce2f8a003cc591ca239bc71680071a651ba64d2814113f509ee5c0827b05621ba2375cd8917f2059c672427b84f630b2374cbc3195205cc6ce46e7998e35bc0b38be08db323cc28588e882c3058464d8bb302ce353236bce511c5a0aac74c422797da33540b38d7a844308b411382211bdd058636b8c8302c22e2236bc17302be2e82034d03700d107ce0f986d70326062c6b746d799e2063c69346d387422cda368cc61031a3602367c81708c11b1e3528fa28d870e744c146bb8a26441a0dac1bb06b206d2314c6610c52428c7ee46b9868a01aa35bc39d12ed1a567cc8f090ce919c62e191d48c4f161c854461594fe28222fbc5a71fc517ce2f98dea8a7714ec6f545f399ca05cc5fc45a59da63b2c28f8dea85770aec16185aa8afb379469c819118c115d62d88f7f0ee9) (ReplayFast.packedGroup 6 0x15362cf859b05e21ea409b82f926d6243a1b6c54b0a1a05041b68fc51252163c3ef454b925a40844c8436d849a40847e28141132108c6034863506da1bc41189347140a281c2a0c5b10a3908c631a823123320e5c502894b140e16c43fb87991e3e267c894927f125914764f489f51102276a118ca05140e16c4118896112ca22044ae42318b621fdc3cc8231136e26cc44089b884633c7c7de82fd04624dac0a089f486db00a4034836d09161404252436d92962adc4cf8a07121e0db43ee42118902084441044fb8bc64b52260c6130cb111f631987e887d73e6c9b6406980d228221e4c6250e8d0bb60a684fa85d3145c85d424ba632280a034ca050b9e01a41744203886610c4125406980d2080c0a693ac8497092c013420393d22814101870b00d2080c176862b0792173c4fa8fcf140d0f26181814d26aa4ef435382ef062a11e42ab42ed8f1e0f2410187d905da28fc52083eb14790bb61e482ed149a29144b5840f8a1a189477842ed85da0f263c78069029a4ef410187d907910cd60a6921910b9080e0348335081e435443f8397075a080c3c78f770f561abc5008a07101e4362207c3350f1e16fc50389f5140a0fae7b08fcc866b01a40a68335277a4bec3c783c9a6ea281c4a584631e010f0e2d9847c84b340844be406980d2267a118c92d1252247c10cc1412425083610c868480d3282430a806913d225f410689f480d301a401485170f8d05b629a893327f650141f283c880d328241f5839700d226fc4db881d1382173c2d8862b1eee1ebc3d587070d5e1fdc4a0816d0eea43641b787d3137a46b487381fb04b20f5c26d416d8a2a26b2034ca07140a0dec1f583970b9e16c43c7823121721eac2ff8efb0d5e0d3c3ba81370a0201a40b693170a1105b61cb837b04621eac35787750a2a103c1e1816c80d30dec1f583970b6208c43d586af0eea140477d85cf0f1e42e42ff834f026e1a9c01486370caa15ec92e806889470f443eb4393891610b4a02931128b6011c54d840d252a20e4069839304390f0e5118a2b143e2624445839d0ad2444c1e1440f8f561abc1bd90370e310fae35386151d410f2e01a87a8879321ac8ba43bb8c6e477a1d0cb6d24b50db6487839912f90d8e0ec8342866b16fc97d870a863f03442f9431596a628120ecc1d9013d0bb62e782e885d70e248ab42e993ea27a44e582d58a16289a162c5010ee9034e05880d28407173c3a4416d840605b4516420397061dd428a895a83df281c1bd899e81a717ac0f7912281433f9c03bc7a50ee900a645c84e301a60284014820302c203743338091012a46d400d813d05d201da101d42104c217ca069c02901a600a405086a70be64fdc10142a9871e0e4418281f1064d00d630d860f0069098681e867f02b70b1448040a182b602840148177275a14044f48a0913ea281448289ca82b7028401480d38d4e36245818788814300a4069815b014244cc13040a181a600a40508261a5b217ca050c0d302b600a42f985c70d02126c865813d0cce4a7c8c691b90141056e069815b0e163a540ad80d309c600a41c8826109360bac22d415b82b60534069855e84c30d6497481450796192c260826084d30aa43e58e9082b7056c069802904073a5467281750f11056e1c780d30052056c22d8c8b05220a5c2af84e120fa1aa453582d50a99056e06980290be60e3c14182970a3225a403a84a1093619ac0a384f514d62b4c8da85ab03760edc98482c90bca4b3c6538b2881a7138c01486510c9a1a9c321815b0292034c17692d90d4e199c321864d0ca22dfc877867b093612842a5820304d22372176c6a7005219fc81e82eba296497c0da40d38cce3e3c2e3838904ae4fc4877829f09361284048922b01a5056e321864d026e138436586a70cce00a409e80f902b619fc81e807505220fac7ba86a882b7171c09e866711da056c9c1807517610b563238874858b21345d98175171109f66e48121198908c67bc920f0c5626320b8c76f258103468bf809100f20bc201fc03f00b7187c1b6403f807e18743c9403fa1ba410a014c0290ca619449089299014100d630e8831266d00a6014805b2092013c8c99299076248440d481a503560624118803f014e51bc01a864d0c8e15740b885190a12034469d8c631cea033c71941718cda1a0c34083570936207a01ad29928de412403080632326484401a86570c6e49547ae80250abe0efc8a4913f145a25ac47a926f11a500d6824804f00c2464c90882d50c8619b44129159006900fe01481ab034a484402d83b12532464c824804f0462018403183ad0cda06a40c482c504fa1934323803f06ae188424d817084fb09f432b83bf0c6e28fc5278993126228ec4018a12858b2c945408b15155a033c3fa427d85da190c353866d104a456401a867b15e508c6336882309160bc413e85a32371016e90888b900b505b6a1e896a81a314642848e5a806b1a9c43e849b0942427c06880350da5016e01481a500b619348c986ea807f157c333864702da2a0c3429133093600fc118416d8afe3c6c2af405b80520edc824806323264a640d281ab04fa016c32b863702da308c7e1405b805206ac0d292992326412413e83b700c2018c32182c5014e51bc7e1805b0792308c428821105d60bb6a4a8af285d716a4353831510f90b1694c904900c2)) (q (ReplayFast.packedGroup 6 0x7bc468890305b626920efc635268e480c2f38ac1280619a49de81af225648a42b8840d03be0fda1cac1450c6a480ca01827f071e00a41ca87fb0a323a321eac99d13fa1f7448643958c6a480ca01838f0bce2b049de81470f3a06bc8959229081a4a7c8d2829924b21ea21c9c50703c90dfe5f8867f17d50d3e8af873712750b8ea3889fa84ef18ac88386250f3242147729427121905b6283873882b309fc49d837b12a505160a2802902da1d4c0ac89e7138e27bc139c1e504e33ecc4bc41e58f5e1eac4b387b082b305b40a280290de607940ac915f04e226944fd88e3069e2742138c7530b9e1534570854082b31d4c1338265134a27ec1b9815884cb18ac3a985cf270a15343d787b1086e2b8438386b1106e20ec4e491d3265a11d4108c22d0a46149c26984d5038e49220f2c145005209940b686f3042207944fd88e313a20df43be85c1011210943a887350dee11241e88273122a3dc424082d9244a09c40f49341141909ce1be86610bba091c2dc82770ce228320f2c0290ea6173c9c287af0f561bdc3838f97047216d41be837f05c64cb42b489c92156163c139905503ca3dd44e6437f85b23dc42f642118cce095c2e3837f10b6169c2ee85d5122a284c0f6821086ff0e2409e85c7005218ac3a985cf270a1eb43d5870d1f2e0dfc23f90ab0efa04dc2c7841f12ea0bac9958d9905f60e5c2fb85e3139e082c58c936f06763d4c25a85ef12b10dfe9c287b10d621ebc383876f0e6a173c1c482570b8e099c3158753106e20ec4e4897b08ea16cc8e9932d0a46149c2b482d9045a134c26a81c71ee23e3c14f9249009a461c04386ed09f6111c22189f90846082c7c683d4869f0bf4578426582da00a40a2826513ce27c44e389ef1dd241c47e6426582da00a40a286f3110e4e143d58f970d5e1fdc44a416da7564ef40a686a7071e05b449d895306f63a520b6c38f04fe3a520a2c02913e605b40a288e713fe121c50d8afd13a9077e31b85e3263a4ef421681af08ca0f9443587a904ca077c2e4416d805205149d588e712aa0df44338395143a155c28989a906fe0bf412487991e3e291c1a94145828a26a44aa82fd06e619944f98029143605b44ff8507090e050426b88890ada0e5c3c087510e9e1d5439a8fe706a64dac2c3858b0b1e246405893a913aa0b6423a84410bea0f442b4922b0ac505b69d581450052523c50e89a912aa27cc28982fd02da27fc0a0856d1e4a3e6c1a987a30c4d05b64d4895505fa00a450e851310ce523c3538a1b220e1e6478f93bd091604dc4ea936b069e0d4c23a8919072e162c2ba839305b205b20a2c0290c2a0e2443389f32322286c28089870aae27fc0a2932b1232174c4ea84870cc618cc21284750efa1d443a78b210abd05161c488670aae27fc2438663130e18cc2e3800f026e05142b687510e9e157c4ea92c7084a11d440b8b210b96366230aca5314da28744aa89f313fe189483189d48bdb17dc2ee85a728e20b6c2f645a793de18544fd4531813e0d645c0427584ea24321d3c663142e25544ea88e7143614c41be85a684eb25244ff89fb11b625ec4fc89c906fa0e9c13a461585aa27422fbc919122a242c486877f120d17b647388d905aa23522d3c089084a1fba2d1c5310bb229a22bbc9791f5e242a2b9c6330f19158e4c386330abf25543c68a108abb0e0c440455b930a1e3450744b1922e0e9c4c2440f8702251a1e5c5d10a1611ac3eb85b3079617c2118c50d081e27944aa823113e5103e2588945081e275a2abc14d1046213a2aac5e5264915364d2899d0efe265a2a5c37711b5150646d8377271e25ea295c2db12151476355939a8a2b4e7437c8f8284b7096c3e044bd97ee3a440bf8ce289732f9474e8181199511ce30884a688df1ae432c412d825a46da22cca9728e90946315862f142d08664c288031429026e1ee85d70c5e14c4243842704321d443a7873f0ede1d0c22c845108e63bdc25c84bd0bda11bc2b992a90ffa14ac3648251013513ae889893a82b31b0c0ac44b18a1a1a52231c7a712f10f2e1e8856924550ce60fd946c80ef1eac35791ca80d312c419c402980d201dc01487f107621a9436386351fae44fc7f5869d0b261a0428089f50cc628144ed8a03121e23741e584270b6a091c9878750805301a4231807700521a9431a8ab70caa230c2b4899f0d4a0cf488c839712fa243c50183011ec5118e4f4806900ee118c31d84eb268e267c4fa897d121e121c0a087610e463e6c97b89ca89d701a403b84630a2a0ecc27545158d8201a2275c99f13ea276c4be890f0282121c213934f0ec1118e9d583eba8be18ec24585170eee3ccc27c81df0ff10f2e4f4876513b50db653d930a83df050428681ef0b0a13aa118c48707d6402a03bca05140e01dc03483b1046216fc86a870a846301dc2d880690c6a480c3f8851c80ef01dc50341ef8ce61e647de81410a1a13ac274858f0c163f1203bc99f03de01dc1188a0500d218d49a38540846301dc03481ef140a08c41cb880f0b621dcc33b87991f7a3c7c1b6854b0bfa15da118ca0522322db42a04077940e267c034823106f6118c2458635156e0f2c03b8ac1072e15547f387a50cee140428a907d10de21d203bcab70c6a0dec2cf854d20fa3f9c502850100ed0f2e17c8301101a0f2a2aad3c7069e1fcc09b88550795) (ReplayFast.packedGroup 6 0x3f9c12884d10caa15a477b82311fd615ec1cb927f12e215cc4d042518e7a4324118c9a3139e244c1b982fd14e5086631a899d13f62724486866506e617440028421049a19542c889f90af63fac4fb83971dce1c843ca4211939e23842348f54816b026c0148069009a051428b907d07d61f2476f889b1d8a3acc288900e813700a4034809b12aa176c05a8231129102d604d895500d200a4026862b0a2e25447e687b10d62250c28882111de9026e05a8029028a026c1c6915f1136094204dc26700d206240a28029016a09dc04d87530c5609944fd89a5090e1b0c9a8409b935227fc430866505fa0dcc24381ed02821d3c3aa8fe726d6246410c8a170136286a10cc2190ac509de05a827700d2013483287b10d62051401488ed06de226c13f85290a460594288899705fa14741ce897484ff013428b821084ef0134014851700d2286c238848b13aa1444108852302f31d7439a84a3095102d60348029009a051405a817904ed08e64e488db173627e20bcc753113611e476281791d96419433f87ab1d0e3e5c1be823882f31d4c2ed83891d0e41942d387af0f561ec439a8f970d6207b429389c902f216cc78a4277816a27fc4ea81ed0ea21c1c39a874f090e198c7ea88e70ac60f2c50d40b5829a145c24582ed27e24d8444d8479016a41943d886b10422148c29481650579084626887c6816b27544738511016901a61088145128a00a402686350d4a4a34484827713b2121c4e2877d0eaa3f9c13f89990e5201a213fc6a5227e235c57e89e084ef1a948654211828a08444ec89e513c2173c16a89c484230514014804d11da084428889c4842305144f28029128a18ac0268277133210dc1c6826713c24e143d886b10f5e1c1c2e7882b104e271444d932d0422474a13bc517105a4fc43b187cf138a226c23c88d7016b02241bf404d809a251c0268953028a09dc026827f129e0f742eb80b512924ffc21387510e7e11444ab8950816b013405a814500521fc41c7893b06f63a0c653849707e60fc476f8e8b00c6019c20981d305af3a1c2908dc484ff00a413b8513009a02d413f894927fe1d447cd873f0f46109c86c894d0af625442b085d108e24e7a13fc63b0fe22a34360893b126e23ec1cb837b049a40842ef85830e421f844a14277828a01344a2425d82824fa47f6936a838f1464252404d809a27c40a28029106620bc4eb89ef0702189428985d10b6211c4a008575126a1e6c204822d038e071426c4069849a4072026c04d028a00a412e80b500d20e3c13f8a19005211c412840698fe21fec4fe81ed0ea21d3c7de873f0eb21fc44fe8427090e198c50c85d108e2114429183db207e12cc85a855a809b02d412e804d071e01a41c08625156e2cb44d289151f3a2742034c04d071e09740a280290d761e8438383810a26174423884cf0aea0b642b4838108f20b5a026c25d00521aec3cc8fbd27fe02d43f889fb0d761e7c3cc8fbd27fe1fc441d88370e1a1e8438383810c4a144c0c480050ba216c423884cf28021e6c2ba8569081213540e3822d0c6a0134356865b0dca1b1419e827700d218cc4bd42778ede1cfc1ee8f6908a2115c214924a80d31fc4204856913f215e42f092d50a5e25ec103847d05f601a212ec14513c60e040a280290a2602d44e28a9513b21fc41c789e102f6094623c8e86816b02d44a380b512a6051401480b50a2625544a2894320ca16f43d787ab0f621cd435786b11e2a44ec0bc8f128463141ca2e42198af642d458790b31882153a101c2db0ae907b62838764816b051401480b507ca0fdc0f682030f5e1eac39f86af220e278c50a907513a5080e7ee906513bd07b61fb89e5143a285c88387a10e7e41d44ea40b5816a09fc014820307ca07b2101c9f313e2266c312846283db051410c85e5016a07b410189e320ca1ebc4e9863707862862101c62b220e1e6477290650d1e1adc4cc41ed8432287488387a1028a279431b85e513aa0f0c50d40b580520f9410c83ad04ba051401481ed26aa4cbc05a861306de0fdc10182310622107a118c625220e1d7c3cc927713c1080e35389e5143a285c50d86250bae11c4a0090c3126907b60f6820313ce27c420782308407080c4f1940913f9080e31291071de21e6493b89d883db09444ff40b58bca0eb40f6825d016a4d540a6932f06120da41018d99113611e414b86a728c1086601483e504ee08641fb440d93ca0f7450b43f793e627c44f691e9220d09465298231143908660a2802907ca094410c83f7220e1e843cc876f1dca1efc4f2898712321ef450b4219881a1f0c3d586af220e278c10c8916881b279450e8a17220e0f7420643e58a22144c4e9427784ee0e3c13f83b7015639f213bc27707c9107e4f18a1d0bb641943d7873f239a274a206c7a10f321cfc772913d13ca24642ef91cd13a90f964f989f122b615da13bc14500521a9c1f28ea1066a09dc20683f7896228721f2c14500520e5c1f2827707ee10361c0823087ef121c4f1888314390f961f285571d2a0e0442f43e58c6e14d41ab87a884ef27fc13b89fc87ab284c105891483bf19fc6c04145828a18d4a01802924064d1c0ef89531276254449b88fb072b144c1bd81ef814240820efc1450bce2b041cb86352406500c1c79347005209fc1ca82ef03be1fec1ea8e4320c2189488387991f7a))) (q (q (ReplayFast.packedGroup 6 0x16aa208c0010c41103e31c846e88170004336904f15221a4a203c87f11c50eae1d587fe88071a2c2fc939284e71b0493482728803179c36743ffa22607ec327832a87d7007c0128431039d0cfe1d4920e8233182c08c427d87d609f444f4095a5b20252108c409067d043e8568210812b46d4049809507f2006c02f810e87ef22341c188b487e73ed4400436d82820db2196c1031f6a3412194cb79259d0c8640d8c9a814702546b0806101450c5e1169248861b0dec4d242e180020c0c90e90ee857714ac46c428f80020a3415d40a3a36a024c04a82cd003a028a12dc7ed046b05d46ed419b846a21e46a6819b185d08d643c8dcc832f0d0c8da81968467208c42a838e845f00042798416844722d41c08892843f0a3c6b04209a36a08241fc4197832e0826089884b022900ce019904e831f0e5c0c74207a72a47e2100c5e504b506461818876827f081c59a411b8b661c3a08cc62f0e89012e3098222806b141c56d400f8a0e1d2a005cb3b0afd00060258001253200d4000804b0c3a14cc29c800b0ca2484408c8323001e165408d41198002012602681cc806b012401a821e8093000494c804a806b0004025800b209219fc0e6804f006a1462005c04b0c1e187429985350092013400584590cad002e000804b2422137429a8537282614e4329823514c6002a024c1cd0001003e00091930095000652885350096137400084190b3645dc8d180731e39000602584dd14a20004026804b0c3a14cc29c83f300ea003c1f980010a6a14dc0259413009a0c84307861d0a72195c1a28235153a284c11987010faa0ca2007c651064a0c5c193400b953a284a000c04b09ba2944025830d0a6a14dca0983210c1e166c30e917d16ca19441f984fd0002003c35286a305c23c3c30e83250a6614e410082088003210408c8049027e0f44583852d0a6614d456e8a99169e2c945a38b6315022ab4227822f0322000400584b7117a22fc196853d0c510fce56e885315310c86025864d16c90496190829c80ab01540278482823748d40ff411982322b3408d8aa2823304640928aa487d704ec09c899c87cb0e941cf897282cb2b14571816516c10f0e30c80f72705063e4228195031e308217dcb0d116509f60a088aa824309f409083c3193d07966ab81e502c605d463b400380061f443e28db6844b137400240338d260acc2768411006508461128149004d01e617d8210809b013403c83e50d260fac15943ed96ba0fb427643eb821249020c1c4bd07d606140c18b8c87d72f7c0c08cc487cb013403c904e87974a7c10e43c5997a2f640b98dc0824304840b48d50843b0874045c08b176e05fc64f43c382c6321a085d22f02150e9e54f8ac502be2b8a1a7c34f1ce50ac62b58e4b1c2e0ac462340d180be03421b4c0dd25e90d3e6308e591a72033c718432f8b760cbc68d431199be05fc5fa42fb85560c4216bce1f1c760ab4625411f85ae3a2a08ec11f023901e603c804d05f60cf626e87c685f701e428b836884ef0a0c14b85aa84eb1324023849284bb2f4c12e816f02d62df212ecb99030231e2085c25302160a7203cc0790ef20132118cd4702d6324a0fccd051b5a36e46cf80cf185d04765ad889d023a31aa0a2c145069e3b042018ea283cb08c46a141e1857a0cf20a2c4050785042e8918f4f0599000e093800280f3013412e814503c246d4280863909ba1a4c276810b02120f6c5ae82290816490c28c867f011a4b6404a8079037207b41cb8b39077615a413a81f90f16273c50981e5140507e61d38918811b0f141148a6b03f24b1c5ea808d004d01e6049809500f207b47e183ed1671078606d81d302121a4a0a2c04d0c72051412e86a70cce122434984dd02162d7402581d904ee24e20a2c25d009a1a9c0a292350cce19fc33d86390d26137427681a1025606a40858b5d0096074c1a48229093e0f140708b3907762c1411283ed26b2078417d41e383c60a721e1c3ff080e3aaa1a7c40108123a9a17dc34f05f50e366de8d6502be32ea17dc3b705f50dfe4a58373133d0da612e86a6867b310c6e042d59cbe348471f82d518990c461578c34846305a4646413d827a08c217dc0ab118107960f2800885ab033c71042bd857a058c0ba8c7e857b35240b48c9484ef13742448639098e052421e425d8d4a013412e827704ff49a477781ad0d2509de02681c7891213740e3427389124ec499e4265913620f212ec04d09121a4c276810b04722d742f0934907da2b9a128d0ad234108e65ae8f4b09d908c612b85c717622f6c2d542199d1612d469142119c1a30fa0f6c061156505e609591b6828b013c52c40b5a5fe3d1a04dca9b1fed01a67f693e8809b00a4026806913de05144eb809b13ce251c28380b50d4a18d4946890b02f2236428a89c682f344fc899899b06de0bf412e40b580d2026c4f389f313de141c13989c6813701340a2802900d2275c4f785170916271c28884a509a205e477a4069805201a4026809b042202d44a4842703da1d443a7873f0e1a1a9431a928d11f6177c4a88471000a114432c83db07ba0cf44a785e11fd6159c1cb83b1126e081c49d863306020cda108c09b005201a40268145016a18d43528219076244fc34e8feb1136172c11c8487084e07b455d8210843318d4352928d11360864331848703da1d443a787550ede) (ReplayFast.packedGroup 6 0x5c4114091802e1e1a035c017102d015600b881480a3005c0e74027802e009a027c01700d5011e6048e50808b14dc7374041956e010435280971196013402287f1076243544f1890913b2235c286838305b605ec2ba40458d4a025c4f18999121225dc2d884eb13b5010635280970d8218ec2f0839707620ecc020853f13c626644848977049e235c2d8843f0e41010636083b307621a9404b804d0672276c51980408087106428c404193c6266448484eb12ed005e00b87411069005e00b8041008e015422f882c802f0154023804127aa216c3a08055002e011c0228043072a11c40278eb30ca2193432183dd0a561594408404f80aa011c020804308e20cdc29c401986323b4a00bc18900a2013c021804107f2005c0488019002e06240a9804100862064190815b02e60d6490d4395805222b21bcced128a63af21a6cf190d150cde3958eb285730ae472642a184a60a6c15082c3043d0b9e26783df078108de31e866b09ba1064294869281eb17449dd40a98c622ac2053c0f707ea054a008d12d083a3e9c11b863f0bc64c7424493a5025e01ac008845f014e02a43f2401189124e94097912d0c7e178c98e841d1f4e08dc00891bb083610ac217841101ea046c013830921c50ae6622844f1ca10a9e17784151cb909fe1c3804c849f0c0481093db0699092657b81b684073d7422e41efa806025e0258583134a260c50c830103de24541cc8097141a188c2db830d0abd025e04b804b03de245450c89830b0626942f38fa1140a1e4427540978096260c509863103de0f542c189a5122a0e64126830114320e84502820313de025c1868ffa812f11344c1824907b617641cc824d096a093c04b81af05724ef437d89fb1f2e14d2127c45f22562744233907713f5092631885d90732093418085910ab21dac3b88efb0d5e1acc388876106f20ae47b68337018608ac17386cd22cd080e2ec869309da04041ed859083df465c1d98b6c82e317642c8411b907e1042025c04b0bce18d45608a8d072e07bc4c28917049a05c4507804d023609fc10189fd276628541aa90030e4215a437e91132632239208dc1ef009a05c4507804b0c6a2a3448b824d130a281c2f389f113a60a9c08d88e513fa3e8488993bd142a15a409b900284070fa485a411b8b66245c2e9877d02361d4483085a31f4228520b8c5af0a5e012c31a8a8d03de245c12685d3130a179c560839702e227f41aa872114d2274a0b8c1ef009a18d45468917130a217c2f3804b277a106409b814b060a20fc3b08d530e4205c450a41ef8bce2b041cb8635151a012c2d881ef0406188c12488ff049a144c3e6906f148e25ea124c6230b622a342c18301072a1c54858813702824ef448641ef8c6a2a34025897d121e00a413f837b101e07ba101c5e715820e5c31a8a8d0096160c12488ff0ba6080a124c5b1060209242c585d30b11092618085b1072a24444838589009a472423a82490f42093c46345898e2a4e1c8e444eb86f64f4c8e442038b6223fc4bf8a0b009a144c8e482030f42233c127c70723d6444a025c58907420ecc2c189a71206012c468824f132e11d4101424f8b06144c4d3404b8b06265c2c1858907420ecc48185d3134e16c44b8850f08ea012c4d1824f0be215a44f591130099093e3c187811ede1abc960871b049e26842b484ea809711d428789030ba616c431a85e71f42268486c87a10f321c1c7de85f10ad244b42b0899b0efa26749de814b028e012c20c45918c62082c8de45898b06267a101c3830405160e1d883a08af30dbc89986f089cf1d443d7885909cd10e609c843884db373c1368d728aef22cc1cd89a48ae701ec2a1457185de3972159c4dd0565062e691818b1b8915ae4cf874d1411159e6a68d6b02ea320a2b1d0e922a218f407a455fa86a19ca2adc5e90f65153e8308e5c8a9b0e5c0dc4547861e01320d3c12b034d008e01192548a8303e4983453d989239bc2278e6a8a731bd460745378a4239c221fc24705b610fa01ac141006a29f4301860b1f362a3c2c78589271914d60a085070ad914ce26e940e8a5b151c8f0452b9a6639bc1998e2c86d311ec089421f843e0da2249d047092514a607a851d87da145684b932288cb1224224445d88ca2cac22e44fd8bbe13f2221c639088513f63328f5e89f70dec7b044d78d4a44fa05dc6a5256d01fe86b807f017513569588b1d284910a631c8428830b18d4352869e82fb06140be8bb2831b326c602818d1905134e8da85508407174c101407f80fe104a264c2db12050f2e1e581208433086474144c78c6a3cea25ec489267912ee98083ea878703c4803909721050ace31c86590636110a121d3eb13a900ce159904f048600ca000c00107850da6000836884ef000413b4179800205e2096c001025912de00088708963000442144a980024b7a251c0010c81127e000921c892f00049bf44178002105a249c00124c5120e00092f481d700040754481800246da107c001041d11fe0008c0088fb00047f1446f80022d12231c001158511660008a2488af000425d44538002114a224c0011009111e000944288870004986444180024fca040c001010110f60008856886f000486e40f9800203e218ec001063910c600092268853000490340f5800203d2211c0012371107e0008f36883300043d444138002)) (q (ReplayFast.packedGroup 6 0xef43bc88a8849f229428b839d114e22cc24593ad049e46441e1888c849f0dbc45983f7113e093c45b43f78a2e4fc4446839d114e22cc24588a5078702242359361115a11e42888bea873b10b41ce907c877b0ef445a4223a1b2088a1cec8b3116e140428b86a7116a0e7445483bd8ebe296c31182238076088c1fb439d8916137431c8eef0786132a12ac43708ba046a111c22310fe22ba127c137071a225a0b5c16f02d62e3210cc219089108f609e9193047a07341d6824f07620ef412b824f06d604f47e0845705e5093e9c0813c847b04f49c09156830708f4127413d827a11340e68254827b063409e86a7030604f428c4255831a04f4353821c828b05141148254831b2ec41ce843b0d2e06320bec57d02fa150a21dcbb1073a0ec40e68bb1053247bc09e839d092a0e741cb8043087512561d8835f0606462487c800c873b4d6c86f418d976241fa0afc567031a057c295416782ce3552180c39d060218b426a439f8c56121c86387990cee16042c290aa865f0f7425f87bc83ab0bbc2a741a98352171c34041a9835206fc0ea81a9037e116a0ead2d906e106a60ea808903524c4c1b842d3915625ec08189e683ab075428888dc83ab37a40d4c04901b30364340902b065e06a43bc859705a649d40ea41a9865e06a40e687051bd214444e8432f940a06a606c8685070e06a43bc8029098e0ee20d4c0d90d02165c342838720560cbc1dc82d324ea06a434981d485a70b4c2d2432fa05600541cf82d3a55a116a0eac0290ea63b4a06cc6852056036476c81d51e8e116a06cc4950d0a0e1c8158e5d01b202ac18a8e9d0a2226d206cc6810b32164c81580a305a6036422d81cd246a2cec0d3846300520cbc57740d9892e1a3406c85a4892f125c0e644e1934a1b0c50d4497a0561a0424a8685070e48d4a06809b0b2e41f43a98e9d1d9202ac4998264892b1a042c986a088c7068c0e642ad9c4e39241568c528897108427e4449857627ba1c6c39d1571058e0b1838c887714c45bf42b59026125a0e4c2b5039110163348562865f04cc87a4223809a088a09ec66d02790286050802884ab0fec20241e384aa078a13dc66d0901092e21d824b04f6223a027c4e109c6013a125c32f049505fe5f2817f19950bde0868113092a03cc22442b5a36a2bca125ce25065e349c1998e6482cf2f0c0b38ca8841b07340b041d79c5e317469b8e55019e39c20e3c67905ed058e294816302ea31f20a1ca09075225f2018c14324d2075c15280a1076a00c431e91f50831050e05082370063075c15280a1115a071c3528a8908c627d4277815700620c5405d820d0af214044ed86bd133e1d547f3844a8063005454482a5115a00c46a18f7d182602644ed4031915a00c44ed8143056a16b412544ef83ae071c3528a89002a118c4fa8663054a44fc18a82ef091e2ad45d689db0a02281446e84271ed61af2247c669030a0d7c21444638142118c45641d7940a075c4879161133d118e09d89f483af123c1bd85b10cde0284456890f08c614240eb897c88c7028445690eb072e0dec1a58f4508c6140417c86771fca43c2247c90f0abe281a050ca05268a243c026863d0142267c12cc489086d092e1b7837b0d06281a050c04d0142092c1bb80bb11b9092e02682590e421bf44be83990d4a02ec864824b11b90286503824d009a16c41bd80a1091e3f9c3d285090ced123e1bd8258814318f4247849108c610ac09b82f91fe20d4c28080a0899b1334392937a877b05cc1de44e9886e0ee2255c50f069a17e483344038ba212ac3d087af080512ae31c85d10e7e11441ed91f287df2214255411987de040c1ee8118873f1a9400a82250a350d9e24c802682870e7c213814309de181c2fd86010c121632087c367021d0b867dd8190854f0e1c82540fb81f6009a13fc6a7054d004600891f082e709fc0b98667009a0b848a444e78ea21ebc7c484e889b313642734583827614043c290cd138d159609d90cc8abf1a94840452d87160132256c99f095a266c2b281890abe08dc31e855f134a15940c485e90cd23bbc11284290d2603e422e8515092e14b45ae455f934a11d42af8565895a266c9a2889e895b12b44cf455f933a109400744ad934a11d431a84ad0cd22a344b8889f0952040c6998fb9006247f22acc11323f9155e87d86170949020e28b80828a6f01dc9c2443985fa10e21b9c373211514be6a68c9b0a5705a46e2423196123f4c11845299a8e05a4649450381f22262035c06b273113e659f80f4808b01146dc44db8b421a6479c44d98a06109423a8b2088130b8c2b843e98d4a465a008c3e90021101620284091d6911be26e812f08dd13362ee9422877b0ef417542d18b8e44948da82d0810719ac968925d20fa122c2088083002d12ee126852f0b6e506a053c12709b1005e00b80a68237005c08d445d802e12ea119c01704650fae00b83ea821f005c087444f802e1f8a200c0170801103e00b840e889b005c2ab403f802e00fa069c01701a5016e00b805a82bb005c0ae41eb802e07aa21fc01709b510f600b8b288323005c0c8442b802e21d220dc01710e50fd600b84f887bf005c43643d5802e21a21d0c01709990ce600b8862866f005c21e4321802e215218cc017108d0a8e00b9236849f005c1514135802e04d20e7c017105105ce00b8824812f) (ReplayFast.packedGroup 6 0x1349d589e513aa11a4288848b0a2e2a84121936108f22faa053d3ab0022029c1328479039a07a2053c0a714124eac4ed85db002201944a5848b0a2e2a84132847911ba25f431681cd26c23c1c0e18387133d07a60e08dda835313c4215419f8aee260a0c2c06504d505b620689f28287019449b413b8c264702097c49f06490326097848081272664484839912ed02263918103027207048e74083870e0c62032c30f009a00440e680890382019404187531bc9020e2808093061e0134008808900ca070404180c913f6173c4e4847528563c0a064c30f01260224032804d0106030e00881c1039a0d4c061801113a244bc2b240c3827603240e08667155e05b44ba89c7075210a41af8dcc8107013400889ff14362abc4ea40658a2e0224187804d039a019404186110c86030c27b4083809a020a061c7c90a3d02260498a051412173c187804d011227d4008897d0e3e1eac7cb8565139502269f28095012601945028089061e013428b80c30c86466a061c9e91412004428b93ad08324fc44e592d906b63ed437088dc812b145c19e408994120c3c026801106fe10e44cf406580ca429428b808900ca4294280830f009a0734008809302ae09f487e830f009a050c4fa4089861e067c0c280650186013400889f5027644fc46e90a50a02170c0e6840b139602542c18425011217045d0875125921cd488a81fc833f4ebc03240c3a14a3c6c187804d0126145c0614065861e01340088093033e286c502832300ca44fc89a89a5006a145c4fd4065861e01340e6819f140a1c14506801111c607a46cb920d040a413c03289830ab227ba0c2c30f0309067e187804d0022024c0c28a091396173c0d4851713ea15947cd87b10e3e25f20c2c04d039a429c0084093861e024c02686a5098d029e31a80828127029c2a381cd275a145c04940a78a8e00440c28a0513f6135c471837d014e27420c2c5470022199c0cf803113d227d4352863509ae3e8c09d8493030a237418a82ef12fa0df40818d1121da33aa0cfc547002207043528fa309ae18d42a3801106a20b4c1b089dd0a0e04ec544869f05760e5c2b687550dc6067c08188cf12ea0df4053436189ae1a947d1857085a70734008866713b2070454486350d4a135c7d1849305de51c41698cf886a3151c0e6801106a2070435284d71f460bbca388dac86a3151c2138471001e00420a1c8ad139628244cf8143084a0d42049d3f102a2024c81e435382ae09f46a643138cfe37141898c9a864706a44e84319809a0042174c3d109a20ba216bc011038227d2111c021003603e402841798a7e088a01bc6750cee17f42ff8587006e0d4a084c59d08c20c64208842f00a9008e0d3884908be1674056812b02f2008c08840ad88be0f8c2618109086213140d0811b05460c6423085a101590ad60a5811a855b12b4481407980f20b5a14fc199002101c603882ac852701044f0422d8082248a092ce49188a06546d64117a1ea155a067c02d022e4922037c5a10b26049414f404786361042022c0471b59000e001804500de395462e8e2f019e34da037c34100dd084608f81e1052605d40b48d4c82bf46d40af41ff856a0d840fcc0811596104a0b9c2e3082a1d9c2244057839a01340b98057229206949054173a49e069456b4057839a015c0d2817280af07340268303246a199c79c90ad21aa073c02b81ff093e0c8a02bc1cd009a3ce418190d5215a043c0e792350cf6199c02b83d709464a9a0efc5070282077c6c440c983823532037c1f90a42001a015c22d00560324108806e86e710cc01342ab9232507448a429388ce1492136c66d085101c60388c3b0556311211fc23f1509093e1728028848f036c241422387223a520c7c18f04d9061e09d8566818725544ff8a09002204ec0e081cd06de030c4ea83c9143a0e240ab8d4c81870dbc47389d5014f159436e8186802322cc008803b115622b405388a9000a22dc2e78f850f563e5c1b940a789ba004600888b5007622ac3dd87b7115a0a4c11187a10f321e8c39f87071f7a3b9435880a7114e091c12788b6814f16c421385d1099e11c407a876508aa11442918527045a030c1fe80a6844700ec14988b50b62088c33b4247807622b44558fbd0e5e091c45483738efa2292123c669091210a434984bd23e203cc44b851507b622c42b485cd26510046333803b1156091c28088ad114a10941b9848908524be4079851507da09bc5448011116e15bc26c4373915a00ec45588a9090e1df457e87551f3622347f387b1270a22dc26b81850176227c13e839706e6224a123c24705cf07340bb424785ce22dc01d88ab073a22a42438157026e135c363888d11222c3417785b5114a4b642e98247084a142c0448a5f154d0e7601d848f02ad0b9e01d88ab114a22b41c9824f9f66225a01dc24f116608943e388b305ce145c45a88a50b7a22b412785e7277a04dc31a8ac108320e5c1af82f9113e00ec1e942e7914e229428088ad0a2e22d41de83c10ba211d42de824f0c6a08dc20c88a905f20e742b482e714e90ef623a85bd0e761cfc39986af0eba3c548f68774873b0f6c1ee856111610b9e2b4946705ce22c425984af0af61834457424f916e22cc2e7839d114e093c45a83c30a0222b44528c37077a108425588a909a2100a1e1c24f116622dc45688b50a26)))) (q (q (q (ReplayFast.packedGroup 6 0x30c46e831506ee157c2b540c3800207042838aaf1aa2352c33f8d4506ee235205dc0110106267c4ce8aaf132d029e1d981b8810327fc144897a80e7000404180a111ba267c50289f514120ddc0a0838d12f901ae02681cd030a37ac026806b039a0982035c00125b201340e6811080cb00046b040578282077c6b54055834a1baa00bc38700ad002623c851e8003005c9f885010176029c041806500d6004402690d5072e00044f389ef13e600241c989c68003000400b806b0022013443f83030176020c333807312f627fc4fd89f7270a1ebc3b792c100aa27e2039c001002e01ac008804d21aa0e5c43f830300e64fc428081370176199c2b687670ea2261c50d8a110ede4b0450b80558c6e10440358011009a005c03981490712171c9db80548003005c0358011009a43541cb93f10a02000403981370176029c0418919121a1d9c485406b80ca005c1c4805727e214040008073026e02ec053808303120704040832d00d6260c48c87391219020604180bb014e01944f380c313e501ae04180a7031201940e080170712015c039832d12f601940e0801727e214040398137017615b47cd8fbd0f621d64893852713aa11d450d4065802e4fc4280800100e604dc05d80a701060e54504890f13ea0eac4f44017817600040538073002e266c09b890b13e649e44bc4017817600040418073026e005c032890d13fe49e44bd4065802e020c4ce4017843e40ac2808073026e121c00080bb015604144c38073026e087c8158501090e04142b68f9b0f62000405d82ab0eaa3f9c039813701761d844d4400180e60004032838b03da45fc00b8081000201941c581ed15aa01cc0d28253014e171c09a80e5053a424403591a5049d039600b808100ca0e2c03981a50002029c3b4806b078e093a035c06500e6020c00b8081075a46840d280a700520004333867f08a6147c035847a80cb005c04083ad000201cc2e380830cce1a0c322847d0a820192040c017000201cc2e380830cce055c876913f27e2114c0aa81ff00ea01961619124802f01cc0418065039a055c7c883892242005c03a815a80cb14b40008073014e171c04186670d0619142298003260e4494598812d0491000e86a804c800305a407280730106000c00080f1009a0a9c983815a8003000c026800301ca0004a1c816900e6020c153825f03d5000e000816901ca01cc053808302ae435488281851b7234146e68331028500062e381690d061a1c072825300e6029c0418667054200045a08003010207e407480f902ba18dc0c28f291b3e36e43848d051b8a0b4419983130db6213420f82871031000e053807302d200045a080e5054a099c1618bb1059606cc0328011068234745808bfc8003171c0b486670d06039403980a70106062401483ad035e06b400082c317620b242a081b30c86000a000c07301060eb42e381690cce1a0c23e80010c2204bc026416987120e2c10f40e581ca0e2c02440e58092020c03981cd034a09442e3868308c648d459d8253054e290c90883ff064a000499185e5202501ce2e38073039a2cec91a804d071605a40db81d924220c941958307060a4c8c143806b01ca0786132822683b3171c0398b3b246a0734026838b02d206dc12986672712449414d8457232611fc58d8325012a4c8a0dbc34716620a8c892416980e60734026838b017606dc1db80ab199235c40b48e7c836f01cc0e6838905d60eb40fb407380e60134088c1851a9a05dc64d81691b8a19fc29d4073822202ec053838b256e4bec03981d9076e0ee401482110367171c33384790bd61162039d2b7071604440538163040e076401481b900e645dc1084163836e0a7a088c0bb014e171c1028643047a0e2c9db901525f6187c18384e3022207648da8b3d03c2058c0d9826500d60eda0b1c4e902c508f6026818502ee326c6a6867f0a55081695b804d030a081205dc6a521021a9431a80bb09ae01341da869e843f01340c281cd01060d4a0e1c21f0019029e053804d038507de8ca823c8387070c04181f702ae184c30f84171f22005c03a81cd02b507de053818503ee090a0b1ca8b02c5090e0e6852e83ef029c0c281f7040b07346f541f78cfe0b9a0e1c6670851029e95b81c30c9e029a0e1c1c303f609ba0e1c38b0655029e889826e812b404c2bf81f72539020e0418095138e020c04a80a7009a070c55088d883874eac041809513ae070c10282431faa1cc477282708487020c10281c30d12029c9d5806513de27844a885db08f245744e893a71306138474c85110c5a0d3431c84d10671020e1698243010608140e190650f5e1cd44718fd513a10b4e0538aa10099090e04193ab13c1020e12180a703124eac169899901060bb2169c2050486070c3158fcd0f621ac43d7873505a614443eb82e927450b4e053804d274e265a121c1c3040a18ac7e687ab1df61ebc39a824327220b4c7ea897485a7070c3158fcd0f563bec12193ab272225da121d3ab04860b4c55088d685a7090c0e182050c563f343d886b10f563bec3d78735154223b446a88cf06de16cc7ad8abe848701340534205814e025401441c3814e070c05081c3141107f618d84c08387029c02681c3275611e413280a707d21a9400a90c920fe0b942c985cb0d06089415989d113c2260c4f789151426108419741c3814e) (ReplayFast.packedGroup 6 0x407c048803f0c9601548cf9193009a00d406a810b015605fc25c81df1d2900fe32586510ca601540879193246a00fc0a68417002a127407e410f821e123421b8a4a828b27bc4f08a05142627ec35a89d0825b194488c80558ca2464c02a81cc80d301a41aa411d81763b2a08cc51306f60c0207fc4c1083a237a077c1a506421062064c5051f2e1abc9fc900a806f3d5c01b40c38c6a0d6c00040b58da23792033c06700be137c20740af8f721eac1ba916b1fca3be2015c0ef066a00a402690d5264e44341b780b51cba1d4c0de802b08120e7c224406b80d627ba056c3f906b205f2035c983122a284c02c89e080cb0fcc0c740038762000a02cc20b0bb20462023c65b0026195201ec06516c100b60358058805705242b840138cd619140568651008e02ec3e381a9068a0784245831d09fe00ac17f80af158243ac0098f67253900ae056866b0c8a011c05d864f0ca200ac3e381a904460784245831d0186444c25381eb0192194405680bb0c8a193c01580470f8e06a4335822303c2030c0969113068a122c2538229063a07ac2b08bcd007a047427f8267061e056ca10917f236a226405e80a103ca011475c852504420514016817501fd07ae59e80130ed907960f7829283c3191405686510f8e077e18d800081870c0c170404781761914056848b08560bc421b80830cd6011c0158347019211e40f78441018600420ecc339005107560a08083023d062e0c58d6a823719ac1b3811a804300740108328805700ac0e6407995820694028402b805616a42d080bb15820694178402b815a0d141a3864500560fd48d78418808703a4088812b0f7a0392015cff90c9e19140568043089a0d140d481d5031219ac328848b093e0c7427f8305233e2cec0a581a30342069413a8a4301b6084c14c808300f200ac05581ef0d8208b41f88219101100ae68f8c4b17ae39e473f802b1c75075607080bb156e0bd2021c66b0916011a000c0010085071e00083ee838b00042df41bd800209fa0dbc00105e5012e000804a83670004a1641ab800208ca0acc00102b1069e00082a883370004385418580021c5a0c0c001059d05e600082be817f000405f4173800228ca0b7c001125d05ae000850882d3000458f415f80024cd20aec00128ad054e00090c4829300048304143800240e20a0c001072104d600088e4825700044c241118002245a084c001146904160008a1481e300044d340e98002278a072c00113e103760008a1c81b3000450c40ad8c8a036405680dd06ae106206ec0d9015a1914328841b045e1f1a06cc001071e02b2066c001071d032e017850316fd02b600080bb015a05641e38a4b0193194408f866b0c8a00c405084b1072a030c0af800c818719ac07c857302a502ee00086a6815b0f7c00081ed0d4e1fc4795917f02b5008e01188ac814f066c8da800c81470f3424c83728107000429f4081a5a2122c21f8a9303ea1aa2039c00113f901ae0b58c8703022e8a032cac502de29c202bc50527261e84383873f0b6211c49028f590c0e1f6a01ac00102f1005e00086a703a9005628c800180d600541c3800104c6005c0ad402385f6011200bc06b002e005601186930029008e00a8639006a48d402b8667034e2cec0e6806b015a08e4276848909ba41341f383d907da0eec18e8f74802b00d491a8b3b010200540958a2f0546019200ac073004600d400a92350002503405580a308c6020c16640a3810201cc01a81cd000206f48a58064810701cc0118035002a02ac91a8001281a020c3338463234248bc10b8f510c6e11f2040c073004600d400a8057246a0004a0681cd26f202aa039c035002a015c91a8001281a2cec0e6806b035601cc1db85eb184e18dc100810880e700d40e681a50002454c032c05703c1008e02b802304ca3a62011c035002a07340148057246a0004a068b3b00d6020c01193791c920b8c2838173026e06f48a586ee80af026c01ac083006a01ac333805700ca036404080730a82190c28f4081800200d49778073a07a019601a800125b2056c33f85f280af020c01a807302ad00d601a805700d6000400680cb27dd015e000803505de01ac333806500ae036404f867d01ba1c0422381c725da0b0c30993230a6608c40648f0b1515015e01a867f00ad019601a86a500af01941a14035806a397402b867f1759015e0f28035806a2694502808313f60004471837700ad00d61b18083006a09f405d80810282267c1f489a90b9e028c1cb86910726265a051c001014502060008363006a02ec041827d2296267405380010106152c04088da8177000404182e30282021e26488d0806b02ec061803500e6141c6c0403581860d8c05d80012296021c28092ad1b1201cc33f80e501e21a94152867f031203342a68034819b033400088e710c2219407440f18a0219fc0728073000223442da83e91352173c27380f10e6a17bc9ef899681e31cb44cb40e580e603340c4800101ca231c48187e70fd603a616e837701d1039600082db11a21a9426688e681870d8c05d81890002452c04182e311b620ec41b89f5133a152c15282dd05be030c95680e90cfe354461080e51afd03a66a28d67182e03960e2847108ee440a061c0010106152c46d806b01b21a9404040bb8002020c05d80c30a960b5c6a88d450cfe05da061c0110002)) (q (ReplayFast.packedGroup 6 0xc64a0c8f3880370a9400d82ef008a4bec3898057232a0adc8a1803300b201b4008405980360a9402c866d05de01148ca869903860a2c0b0406da5f6057c036822501ae4c8a036c15f0a920c2c0864057854a006c177804525f6465415b914300660ec40af8713044a4c8c06b81b8808b006c152804503de0ec48ca91430c6a4f7407e827a808b006c1529195228600cc950804506b20d7c803805700fa01b44568543015a071411f8f6680fb0adc8d2406d8a3e09b400240578c6a0002022c01b054a465495082ef008a0a2c31a82572286435414686c111760d6c80387130e3a078c19b800102d6092a022c01b054a0bbc86a825706ca1c4c8ca803301fa001499182411ece056a00dc01b008a000c0e64045803601143f881cc808b00cc02282a5029216c418a801b037e0b6c0c088db00ae07bc46b847101923eda02bc1cd003700cc02282db054a18d400d83b1002201f402b8315136a01b420c88da80db2abc019405780fa015c019801b0762004431a8085044a0d64000931702d6045c036408580ae016400d869904ae01f41d882a5031a0dac79e80750c6a4a7ca379229041d01f602b804500360ec400882a50c3e0d7c1ab917500fa063479e816b002a02d203ec35f0c3e45d41ab80330762004416d818711b5015e019804500360ec4008805905b60a9402b830306be0d5c1ef807d010a052446b88c920d2236a042c30b002219b40c68f3d07f211bc28e811480fb00cc02283b100220b6c15288dd13b6063404c8f3d08f205ec62c40578066011400d83b100220b6c152808500fa029c02b88dd13d2276c4be8257020602641b58fb5181d015e01980a7000a006c1d882a5008a021403e80110c6a015c12b818d06d64a7c04440a780360ec41528045010a01f400886350cda015c12b818d06d601d422180f902a90226000851e810b0d6431a800102ed006e31a808500360cd420d801101120d6c20c405780660b6c152831527b2235a00dc6350d464664019804505b60164152801b062a052446d88d70b62015c2fe862523b24f241b784da8037000c042816b25ca1b04152801b043600540624089814e03f47da408580660224112801d010a0a9431a919900221fc464292970142005428f40898c6a021404486a3233200cc02c82a5002250e49a6929700c20284149821508e21b5a044c085190a0042042c2a5010a0224360821a8113062431a830908324b92042c071054a18d40c481992332421a02dc15f00b610da022c0890312073405c8089031201641528635010a2ff479e908701be46641ac835f1c8606340c2819b202a011205cc0890312016415286350cda073405c846f020200c402280ed025104060c484a881db03640db835f000103663e4801481730624092801b803649a405c805f05ed006e089811500be006a044c0d9002200cc0f787f10762028402680890a2618d421b80ed06de073c79c40ed8b62174c8e285750f3211c47de89d913ae15b409b805a81b3004405083b10fe207bc31a8033009a10dc86a848501d201cc3a98135201616d427c4059a2320ec47eb90c9002203b406c89db140625f402c89e881b30a9488c80ed076200447eb80d881db44641d8840a81b300cc00286350d3e03640e6805306d20b9206ccfb501da05f2044c30308c901ae026826a806f06241044033940a00dc01980d90a1a06240e681c11bca00cc2728014806f004403581ef13c200cc06c80370a0a281201bc037002201ac04481010066036439388e282034d1448a4089806e00440359345122a00dc008808900d5025e9a485e1047102260f793450066036432f80fd076202242f08fa113c2109c2ef8a05134a283428284ba811303f43498101072e19a421484ed05f20f6c4c18171142501ae01b83191436122431c843709ba00cc06c850d00d60c34509869523e22782035c03301b23f7427d8f7b132d00de008803309ca01ac0f7803707621b040a2403781b20c3401980290a0a13944f789a50dd200dc29a406b943600a401980d90a0a27bc842839f0c460134506830d0706101a019c9fb0112065431a8419012e0d7c31a919903260224019855b0d8201aa0cac0bb0326062401981cd032a04dc0cb4195832600cc4c18a1b13de2b245024193802202244fd814d0fe200cc24593bd13de064c21b8a1b04ca27444f0863728c6284a0c9c9ef029a4ef43f880d91436274450289e10dfe2542044c9a5006627bc0c9801101b2260c0c9819f140a02243da4193832600cc0148195134a036428989830602286a0cac19303de18d454689a508f2260c06c89e104ca274448a8b4d0b7a112a0c9c30d01b100ce4fd8033130500ee31c83ed008d00ce248866b01b200cc31e81930fe210dc2ad8031039a1c1448a803b12a20e941c08dcd1b8a0d5c2144193806628144d28193031f1a4c26e863d0cd611040c78237080a2a6c2f4842d04de17140ea419381b200cc4e885bd140a4d1427589148067036405d8a1b00662694568895105660c3474a40338176124431c84dd0cb210dc0f68032831f0ed48cc8236815f0e8c057417d839a1542096c03109ba047a087cdc5189e065473e40fd8d8249a411c40b38c6a424a048cfc1064901566918e7d0326371200dc01b016500fe94c81cd0ca61944325901f012200fc1df89d0807f04b432586510ca6) (ReplayFast.packedGroup 6 0x89401a4025801a004c012929f000a007401784f5038e00dc01c8003010500e601a8004806f04f414c8bb1002e07ec3b6402fa84201745888445038d009600987c7044a009200ec01300a60074012c0bb04d10076006801300a6119c00280bb006a508400e808f22fe018402f834925b201d4245866b0ca612dc32481c705ca03dc12a808d1b5e00a200ec01300a602ec0068005006a45fc03191b525b213d4233904f02f605bc22f84610bc60e047ae8ba521ce0254475400d80260014006848b167a0af402980bb0241004e00e8013000602ec00a82688027001400e80250026005401740358176022a009c005003a0094009804d0c26184409d8639025e024c01440258cd202ec5718175153d007600a801d000a05ac9c08310803f00248868082803b0054009804d246a007406d8af2803b013c8cf80908027073401b8003004e02ec10e854500d5001600e8015003a012400180170c6a19a40d48053000a007c00982f100f6021403a8011078a00d42a140138006005c0d481cd010a0bc2002c04900a618d400e8003002e06a401c802102360144980818900962a34009832b230e001459d919508c6068453782d4800b012400180170072008431a801d0352014408d93010142009408f812d000900968bb815a8027004c74a4021804a008200ec0490006005c31a866900ae01141fa801d0101011602486690006011402b402f805e15045bf4057839a032a01cc0570092000c00b80870132004c195832503ba00e204cc049000600dc022c04b0089015e0248003002e18d404c8225006e021c0c480a1151a010400482ef04e6015c0a4947103960aea04cc0490006005c31a80010c3e089402384a7013a0cac00980878006131c0439118812f4d5c0bc409387960b92047c08f02ea0a02044c027089e0132043c1890011021633584f3056901fe16684710562275c0748537124d01f64d881091316046451b407183fa1042029c46704ca179c914842d0bce00cc025800309164ef4a0880f708ca3ccc002820322d900ee7da91468073187c18383d4806f055c013c027236a0832013c027002a009c0e6801102d602d2013c2f100720734013842d0b3e165c1f5866b0022058c1fc91b5058201fc1638037035600ec8a080ba807710cc00b8141259e028c07d403783160f7c8928082804f0044029802701e619ac0088343085200da01cc66b004e03cc008842922a200dc0b04027885a0454804803a800f021402f925f00fa038c06d80d501c202f4030806309ea13cc0e681890052051c0a58141034e009c133810b036200e404386c108020fc41e784a103ae01c413c81230126001c29c82b90a7a3344236822b019d021e05580bb1141021603e81cd034e0fd203ec0d501c2018400a816b00fa055c0d091a1031205040d8834e80fb036c06a80e100c22f2c373825d03920abc0a081a7027e06c40b3404582d6011202dc05b101501de80380d10a8901b65ed927a80d70044269821c80b707440ce4059876e03647914055802a13cc3358410809302ec74a4017819a005a01aca9b0881005e02481591b8a013400881c102860134008899f02720dfc06681cd006616c400b83971b8a1afc0354017809a07340668011133e04e400b803106fe00446b58fb500a9008e1cd897c802f01341bf80170c4a004401182fd015e076c9cb85bd1461008e00889c30c4a265c2de92cb12e5005e00889411de625b2004c0110046016c00b803505de0e5c05d81bd1cba2d4c036800905b6233c316920f0f5a1eac3a186af0a2601dc46c90db21b217f42ff8bbf00b2238431b857b0c0a42d203bc30304d901b617780871cb900d600883ad004600d200bc05b0022005c1d680f0802f008c00b405b80460d2c01ac0bb0069016690787ad0e1a1ebc3b7862d1632082c05485ef067612d44ac402380220ecc17780230292015e00180830282390a011c0110046000c0258083028202842898045802a11e40bd8e84804718d4001804b044a11e40ec80ef03a9006e017809f052e1162007c2ad132d0026001803312320444004853712150026004804d0222435446383830066000c48c85cf074223fc486862d1e0a243a004c00300660e5c004811100ee0aaa004c919000700242ad82ef0006156c007801b004600ca007c55b00ae003c004814f0c6a0bbc0a881910fe23b7400d82b70066469448d80451d0e00440f481c4808b0a2c0618130801f18d402291988013002402c81ef0fe205ac007931b00990166004801b0066015c02c83af0045016602c800900ae00540b5863524d200440e681f3272a016a02cc00900b2015e31a83df03561062004c009008b006c1d7835f076218d401984190047015c00840098c6a466403681cd001201140618033044a11e42ad851f210e008c18a812480db07bc3f8805982d6156c0074009808a0e140268045018600cc112801b0c6a07342ad91990012243a02bc90f121a2abc483400f8036015c487801b121a00cc2d8801b0fd61f9c48485d1084e11c4064800f0e761d6c3c0801108a21154291852701ea133c04b83fb0182049c18b855d1215015e00d8110808b016486a80b3008a006c31a86a30bd2015c088838111f501662ad801b118e04441c1801b0166011431a86a300af00cc48781890bce421c484810f08e23fbc74340458c6a))) (q (q (ReplayFast.packedGroup 5 0x1a2405d80170936001c94c8b3d0be5001e00b84a10936004c00786890176001400a814d000e0c7c0a6814109ea051c0a5866b12d2013400e8435035e0a3c7e180e704ee17941648ca7259e10f200ecea1037602940554007834a00fc0039048802f004c00786890176001400b863708e63d7400e80150052053412781a108c60de49ea845f00f9007654d8b2b08f2026c92f81b500b206ea00bc04d001e1a2405d800503fa0152009c04d001e1a2405d80050c7213740fe80550ef1003e0078013002e137434981ad04e5005e0098003001e00c40c78156802700140078013002e204c545835b0851005e0098005001e02ec06e85b109ba18e41b7804d0566019c32a89ff0ad214343ba87a10e0e28249e789e504b20e5c0a080ab01a602c48d383e08027001400780bb01ba18e41b78013009a0acc4ff850d0eea1e647de8f1f06da09644d440138022073487085531b9d003e00780dd001e004c0a18011000604dc002836f01e204ac072839b0dbe4f42009c6350006089409b804b01422adc078812b01d204440ae8169049a1c84034876f0e0e01cc0218047020a15a42bd8173279d003e0078013000a000c11285b106de47143d087070a26005c1cb801d0022055c0e080530f35007631a80030b620dbc8e287991e3e3ef43d08707026e012c55b801d12ee43fc4cc401d8b624f3c9f38569008e26744bd84eb1219005e31a8669000603e40028141044a007488c8003002e18d433480410d464f3c07a856905b2196c023854100dd007600881cd1f6a504402d4013801e16c4002836f238a1e6478f8fbd0a2604dc05d898713e615b44ff8013003a0d740a6803b00220734a4491d0803b144c2d8836f238a1e647de89f30ada27fc33589871e3e1e84383873f028226a427590ff0eae246454582450b16163c00e842d0bd603ac55e401d93ca11c49e784510ad20f6c2aa816c802704dc1b7839706b243fc4d4400f872a003c5048029026e0014001822502ae25f41b7899f21fe3f9c3d282c50f8d003e504800307ca008c007400d802206cc0a94005801a07340028189009a007400f804d0042003400e8013167648d401281d31e8e0a8c06a806d17b60142012c04d068e022200ec04d001a004c00281a5029a020c00e8133068e0c9419584c1264607ec05d86c1247100760268005002605340068083004248d459d814b003a13d40d281a31e8e0a8c5d8810b00f202ac05d817e803b4b441fa843f03e2020a006c00d0026001400e802500ba45fc96c91b500be00bc0e38035028e02342768029046a149201ac05d002201dc12d402f803a0094112811c804b0014006929f004a) (ReplayFast.packedGroup 4 0x14148823b001206e2008c01103ce129a009c3270522002486780be8023000c0038005002202ec32e8701018d00460078003001a01340038005002208ec19380bb074e12da008c00f001a013454b80290006062400380050022146c00a866b22ea104425b8637064e0a141488009250601fc0834011800602ea007c00d009a001430986190006001c05d8071001e0dc48c9802c801f003402680050636000c05d86190c2601c407f8007001e0d0c9218107002a45d40bd400f800602ec00391932532518400a93bd02f5000e00180050c6a001c007861f0001003e31a8669082206ac00a4003801a003c59d804b14de001c001859f05e205ac0bd8ec48007001433480030282003c008800715e5004614b8246801f00440018005001a0504050804b044a18d4334804d000e06e4009800f05060a5c23c82e50d32104c0d480148027001c00680110372000c002814101420894334868d0a3e1a6400d4011801a012c31a80b7001f001c0b0400d804e001e002836f001e1a2405d800700220734870800d002614043ba87991dca0cfc853897c8027004422d91b50ef20192003c00f0d1202ec0098029000e005c00c845b253e169200cd1930031005e003800f0d1202ec00b84a50daa4d5c00c4017801e1a2405d800700261a340144007801e)) (q (ReplayFast.packedGroup 3 0x430f8009118a1b541b8802d03060c9a004c37126ae00b2002c00f001218e4000800f001218e42088003000e001405d8164800b003c006804d001218e420884370006001c00280bb012e00f2004c0030022002405d800706850026008800f0006001c05d800924224a6414a802d0f2e108a004c00301760044007800d009a001c0048347166200b40e980e3052a19240004009801e003402683270cba196454b8637001207ec0054009801a06240268009000e001401581408023003c006804d0312001c002801101b64d5c0094011801e000c006804d000e004400a83270176192c1d38410802b00340268189000e) (ReplayFast.packedGroup 0 0x66003400286110c3e000c02680070176))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27018 : (runProg 6 (evenMask 217) (s27018,get4 s27018 0) p27018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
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
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h47 h64 h74 h78 h91 h96 h102 h106 h111 h112 h120 h122 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27018 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4314 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z914,(R (R (R Z5632 u32 32) u96 96) u112 112),Z914,Z914⟩,⟨(R u4 Z1833 4),(R Z6895 u74 74),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2920 57),Z7529,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4642,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1108,(R (R Z6090 u47 47) u111 111),Z1108,Z1108⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7064 u74 74),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R Z3205 u122 122),Z7742,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z493,(R (R Z5215 u91 91) u112 112),Z493,Z493⟩,⟨(R u57 Z1248 57),Z6426,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2348,Z7197,Z2348,Z2348⟩,Z3545⟩,⟨⟨(R u14 Z670 14),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u14 Z1519 14),(R Z6739 u74 74),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u53 Z2721 53),(R (R Z7392 u47 47) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4402,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R Z5657 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),(R Z6931 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R u121 Z2945 121) u122 122),Z7591,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z306,Z4968,Z306,Z306⟩,⟨Z1127,Z6170,Z1127,Z1127⟩,⟨(R u106 Z2173 106),(R Z7085 u74 74),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z3261 u111 111),(R (R (R Z7795 u47 47) u64 64) u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u4 Z560 4),Z5263,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1325,Z6514,Z1325,Z1325⟩,⟨Z2472,Z7251,Z2472,Z2472⟩,Z3594⟩,⟨⟨Z732,(R (R Z5515 u32 32) u96 96),Z732,Z732⟩,⟨Z1568,(R (R Z6776 u47 47) u111 111),Z1568,Z1568⟩,⟨(R u117 Z2745 117),Z7421,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5800 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1945,Z6976,Z1945,Z1945⟩,⟨(R u124 Z3083 124),Z7648,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u4 Z339 4),Z5010,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1163,Z6278,Z1163,Z1163⟩,⟨Z2225,(R (R (R Z7134 u47 47) u74 74) u111 111),Z2225,Z2225⟩,⟨Z3359,Z7835,Z3359,Z3359⟩⟩,⟨⟨(R u14 Z609 14),(R Z5333 u112 112),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1418 u60 60),(R Z6626 u64 64),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2581,(R Z7292 u64 64),Z2581,Z2581⟩,Z3686⟩,⟨⟨(R u14 Z762 14),(R Z5570 u112 112),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u1 Z1668 1),Z6806,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u53 Z2763 53),Z7447,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z4080⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4465 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),Z5982,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2027 u111 111),(R (R Z7031 u47 47) u111 111),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7695,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z5122 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1203 u32 32),(R Z6346 u64 64),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z7168 u74 74),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,Z3465⟩,⟨⟨(R u14 Z654 14),(R Z5383 u112 112),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1487,(R Z6700 u64 64),Z1487,Z1487⟩,⟨Z2660,Z7349,Z2660,Z2660⟩,Z3763⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5604 u32 32) u96 96) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1796,Z6852,Z1796,Z1796⟩,⟨(R u117 Z2843 117),(R (R Z7480 u47 47) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4338 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z930,(R (R (R Z5637 u32 32) u96 96) u112 112),Z930,Z930⟩,⟨(R u4 Z1838 4),Z6902,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2927 57),(R (R (R Z7565 u47 47) u64 64) u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4678 u120 120),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1115,(R Z6118 u74 74),Z1115,Z1115⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7068 u74 74),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3211,Z7757,Z3211,Z3211⟩⟩,⟨⟨Z526,(R (R Z5236 u32 32) u96 96),Z526,Z526⟩,⟨(R u121 Z1279 121),(R Z6446 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2356,(R Z7201 u64 64),Z2356,Z2356⟩,Z3568⟩,⟨⟨Z705,(R (R (R Z5447 u91 91) u102 102) u112 112),Z705,Z705⟩,⟨Z1535,(R (R (R Z6745 u47 47) u74 74) u111 111),Z1535,Z1535⟩,⟨(R u53 Z2728 53),(R (R (R Z7396 u47 47) u64 64) u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3831⟩⟩,⟨⟨⟨Z35,(R (R Z4426 u32 32) u96 96),Z35,Z35⟩,⟨(R u4 Z986 4),(R (R Z5687 u102 102) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1887 53),Z6938,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u57 Z3010 57),(R Z7604 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z317,(R (R Z4982 u32 32) u96 96),Z317,Z317⟩,⟨Z1132,Z6206,Z1132,Z1132⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),(R Z7103 u74 74),(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨Z3317,(R Z7807 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z566 4),(R Z5278 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1339 u74 74) u122 122),Z6542,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z7262 u47 47) u111 111),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3620⟩,⟨⟨Z737,(R (R Z5520 u32 32) u96 96),Z737,Z737⟩,⟨Z1572,Z6782,Z1572,Z1572⟩,⟨(R u117 Z2751 117),Z7428,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4447 u32 32) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),(R Z5822 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1949,(R (R Z6989 u47 47) u111 111),Z1949,Z1949⟩,⟨(R u124 Z3087 124),(R (R Z7657 u47 47) u111 111),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z5075 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1173,Z6298,Z1173,Z1173⟩,⟨(R Z2237 u111 111),(R (R (R Z7142 u47 47) u74 74) u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3385,(R Z7839 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z639,(R (R Z5344 u32 32) u96 96),Z639,Z639⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6650 u64 64),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2602,Z7301,Z2602,Z2602⟩,Z3729⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z5590 u32 32) u96 96) u102 102),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u65 Z1698 65),Z6823,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z7452 u64 64),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z4102⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4478 u102 102),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1087,Z6010,Z1087,Z1087⟩,⟨Z2032,(R Z7036 u64 64),Z2032,Z2032⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7704 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z387,(R (R Z5131 u102 102) u112 112),Z387,Z387⟩,⟨Z1209,Z6358,Z1209,Z1209⟩,⟨(R Z2318 u47 47),Z7173,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3489⟩,⟨⟨(R u14 Z658 14),Z5395,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1497,(R Z6713 u74 74),Z1497,Z1497⟩,⟨Z2666,Z7358,Z2666,Z2666⟩,Z3784⟩,⟨⟨Z882,(R (R (R Z5618 u32 32) u96 96) u112 112),Z882,Z882⟩,⟨Z1808,(R Z6862 u64 64),Z1808,Z1808⟩,⟨(R u117 Z2847 117),(R Z7485 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R Z4202 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4352 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z956,(R (R Z5642 u32 32) u96 96),Z956,Z956⟩,⟨(R u68 Z1854 68),(R Z6916 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2937 121),Z7574,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R (R Z4924 u32 32) u96 96),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1119,(R Z6142 u74 74),Z1119,Z1119⟩,⟨(R u121 Z2121 121),(R Z7072 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7765 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z5241 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1299,Z6470,Z1299,Z1299⟩,⟨(R u14 Z2363 14),Z7228,(R u14 Z2363 14),(R u14 Z2363 14)⟩,Z3579⟩,⟨⟨Z710,(R (R Z5481 u91 91) u112 112),Z710,Z710⟩,⟨(R (R Z1550 u78 78) u96 96),Z6754,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u53 Z2736 53),Z7400,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4434 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5692 u102 102) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1914 117),Z6944,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3014 57),(R (R Z7627 u47 47) u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z327,(R (R Z4986 u32 32) u96 96),Z327,Z327⟩,⟨Z1146,Z6238,Z1146,Z1146⟩,⟨Z2193,(R Z7114 u74 74),Z2193,Z2193⟩,⟨Z3337,(R Z7814 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z5294 u112 112) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1347,(R Z6566 u64 64),Z1347,Z1347⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7279,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3671⟩,⟨⟨Z748,Z5533,Z748,Z748⟩,⟨Z1595,Z6789,Z1595,Z1595⟩,⟨(R u53 Z2755 53),(R Z7433 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4451 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1043 53),(R Z5865 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1998 u47 47),Z7005,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u124 Z3097 124),(R (R Z7675 u47 47) u111 111),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z5102 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1178,Z6314,Z1178,Z1178⟩,⟨Z2242,(R (R (R Z7155 u47 47) u74 74) u111 111),Z2242,Z2242⟩,⟨Z3417,(R (R (R Z7847 u47 47) u64 64) u111 111),Z3417,Z3417⟩⟩,⟨⟨Z645,(R (R (R Z5348 u32 32) u96 96) u120 120),Z645,Z645⟩,⟨Z1471,Z6666,Z1471,Z1471⟩,⟨(R Z2611 u122 122),(R Z7306 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3738⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R (R (R Z5594 u32 32) u96 96) u102 102) u120 120),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1712,Z6833,Z1712,Z1712⟩,⟨(R u53 Z2809 53),Z7461,(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R Z4138 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4490 u102 102),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1097,(R Z6028 u64 64),Z1097,Z1097⟩,⟨Z2038,(R Z7048 u74 74),Z2038,Z2038⟩,⟨(R Z3179 u64 64),(R (R Z7724 u47 47) u111 111),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5158 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1231 u120 120),Z6394,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2326,Z7184,Z2326,Z2326⟩,Z3503⟩,⟨⟨(R u14 Z662 14),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1505,(R (R Z6728 u47 47) u111 111),Z1505,Z1505⟩,⟨Z2672,(R (R Z7367 u47 47) u111 111),Z2672,Z2672⟩,Z3792⟩,⟨⟨Z895,(R (R Z5623 u32 32) u96 96),Z895,Z895⟩,⟨Z1816,(R Z6873 u64 64),Z1816,Z1816⟩,⟨(R Z2880 u64 64),Z7502,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4372 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z968 u91 91),(R (R (R Z5648 u32 32) u96 96) u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1862 68),Z6923,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2941 121),Z7582,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z301,(R (R Z4959 u91 91) u112 112),Z301,Z301⟩,⟨Z1123,(R (R (R Z6158 u47 47) u74 74) u111 111),Z1123,Z1123⟩,⟨(R u121 Z2128 121),(R Z7078 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3246,(R (R Z7784 u47 47) u111 111),Z3246,Z3246⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5246 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1310,(R Z6490 u64 64),Z1310,Z1310⟩,⟨(R (R (R Z2398 u78 78) u102 102) u112 112),Z7243,(R (R (R Z2398 u78 78) u102 102) u112 112),(R (R (R Z2398 u78 78) u102 102) u112 112)⟩,Z3586⟩,⟨⟨Z717,(R (R Z5510 u32 32) u96 96),Z717,Z717⟩,⟨Z1564,Z6768,Z1564,Z1564⟩,⟨(R u117 Z2741 117),Z7409,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4438 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5732 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1935,Z6967,Z1935,Z1935⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7641,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z332,(R Z4991 u102 102),Z332,Z332⟩,⟨Z1155,Z6254,Z1155,Z1155⟩,⟨(R Z2210 u47 47),(R Z7126 u74 74),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3352,(R (R Z7824 u47 47) u111 111),Z3352,Z3352⟩⟩,⟨⟨(R u14 Z602 14),(R Z5319 u91 91),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1365,Z6594,Z1365,Z1365⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7287 u47 47) u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3680⟩,⟨⟨(R Z755 u111 111),(R Z5559 u112 112),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6794,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2759 53),(R (R Z7441 u47 47) u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4455 u32 32) u96 96) u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1059 117),Z5966,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2003 u47 47),(R (R Z7024 u47 47) u111 111),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u124 (R Z3101 u122 122) 124),(R (R Z7682 u47 47) u111 111),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z5118 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1182,Z6330,Z1182,Z1182⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R Z7162 u64 64) u74 74),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3427⟩,⟨⟨(R Z649 u78 78),(R Z5355 u102 102),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1476,(R Z6686 u64 64),Z1476,Z1476⟩,⟨Z2639,Z7339,Z2639,Z2639⟩,Z3758⟩,⟨⟨(R u65 Z840 65),(R (R Z5600 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1761 u102 102),Z6842,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2819 53),Z7475,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4158⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4590,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1102,Z6050,Z1102,Z1102⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),(R Z7057 u74 74),(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,⟨Z3183,Z7736,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z431 65),(R Z5177 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,Z6410,Z1235,Z1235⟩,⟨(R Z2344 u111 111),Z7190,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3533⟩,⟨⟨(R u14 Z666 14),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1509,(R Z6735 u74 74),Z1509,Z1509⟩,⟨(R Z2690 u60 60),Z7384,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3806⟩,⟨⟨Z903,(R (R Z5627 u32 32) u96 96),Z903,Z903⟩,⟨(R u4 Z1825 4),(R (R (R Z6882 u47 47) u64 64) u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2914 57),(R Z7511 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4266 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z915,(R (R (R Z5633 u32 32) u96 96) u112 112),Z915,Z915⟩,⟨(R u4 Z1834 4),(R Z6897 u74 74),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2921 57),Z7540,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4650 u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1110,(R Z6106 u74 74),Z1110,Z1110⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z7065 u47 47) u74 74) u111 111),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨(R Z3206 u122 122),(R (R Z7751 u47 47) u111 111),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z512,(R (R Z5222 u32 32) u96 96),Z512,Z512⟩,⟨(R u121 Z1268 121),Z6430,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2350,Z7198,Z2350,Z2350⟩,Z3546⟩,⟨⟨(R u14 Z671 14),(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u14 Z1520 14),(R Z6740 u74 74),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u53 Z2722 53),Z7393,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4406 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R (R Z5673 u102 102) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1877 53),Z6933,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u57 Z2951 57),Z7599,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z310,(R Z4972 u112 112),Z310,Z310⟩,⟨Z1128,Z6174,Z1128,Z1128⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z7089 u74 74),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R Z3263 u111 111),Z7803,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u4 Z561 4),(R Z5264 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1336 u122 122),Z6518,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z7254 u47 47) u111 111),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3595⟩,⟨⟨Z733,(R (R Z5516 u32 32) u96 96),Z733,Z733⟩,⟨Z1569,(R Z6778 u64 64),Z1569,Z1569⟩,⟨(R u117 Z2747 117),Z7423,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5817 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1946,Z6978,Z1946,Z1946⟩,⟨(R u124 Z3084 124),(R (R Z7649 u47 47) u111 111),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u4 Z340 4),(R Z5041 u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1164,(R (R Z6282 u47 47) u111 111),Z1164,Z1164⟩,⟨Z2230,(R Z7135 u74 74),Z2230,Z2230⟩,⟨Z3373,(R Z7836 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z615,(R (R (R Z5340 u32 32) u96 96) u102 102),Z615,Z615⟩,⟨(R (R Z1420 u32 32) u60 60),Z6630,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2582,Z7295,Z2582,Z2582⟩,Z3719⟩,⟨⟨Z765,(R Z5571 u112 112),Z765,Z765⟩,⟨(R u1 Z1674 1),Z6814,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u117 Z2784 117),Z7449,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z4088⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4466 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1069 117),Z5986,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2028 u111 111),(R Z7033 u64 64),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7699,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1205,(R Z6348 u64 64),Z1205,Z1205⟩,⟨(R u124 (R u106 Z2284 106) 124),(R (R Z7169 u64 64) u74 74),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,Z3467⟩,⟨⟨(R u14 Z655 14),Z5388,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1490,(R (R Z6702 u47 47) u111 111),Z1490,Z1490⟩,⟨Z2661,(R Z7352 u64 64),Z2661,Z2661⟩,Z3776⟩,⟨⟨Z859,(R (R Z5606 u32 32) u96 96),Z859,Z859⟩,⟨Z1802,(R (R Z6853 u47 47) u111 111),Z1802,Z1802⟩,⟨(R u117 Z2844 117),(R Z7482 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z4194 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4342 u91 91) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,(R (R Z5638 u32 32) u96 96),Z935,Z935⟩,⟨(R u68 Z1848 68),Z6904,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2928 57),Z7567,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z251,Z4686,Z251,Z251⟩,⟨Z1116,(R Z6126 u74 74),Z1116,Z1116⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7069 u74 74),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7760 u47 47) u111 111),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z532,(R (R Z5238 u32 32) u96 96),Z532,Z532⟩,⟨(R u121 Z1280 121),Z6450,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u14 Z2357 14),Z7220,(R u14 Z2357 14),(R u14 Z2357 14)⟩,Z3574⟩,⟨⟨Z706,(R Z5455 u91 91),Z706,Z706⟩,⟨Z1544,(R Z6746 u74 74),Z1544,Z1544⟩,⟨(R u53 Z2729 53),(R Z7397 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4427 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5688 u102 102) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1909 117),Z6940,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z3011 57),Z7619,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z321,(R (R Z4983 u32 32) u96 96),Z321,Z321⟩,⟨Z1134,Z6210,Z1134,Z1134⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),(R Z7107 u74 74),(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,⟨Z3319,Z7810,Z3319,Z3319⟩⟩,⟨⟨(R u68 Z577 68),Z5283,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1340 u74 74) u122 122),Z6546,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R Z2480 u64 64),(R Z7264 u64 64),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3635⟩,⟨⟨Z739,(R Z5521 u102 102),Z739,Z739⟩,⟨Z1573,Z6783,Z1573,Z1573⟩,⟨(R u117 Z2752 117),Z7430,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4448 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1036 53),(R Z5846 u112 112),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1950,Z6992,Z1950,Z1950⟩,⟨(R u124 Z3088 124),(R Z7659 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z347 4),Z5080,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1175,Z6302,Z1175,Z1175⟩,⟨(R Z2238 u111 111),(R (R Z7144 u64 64) u74 74),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3386,(R (R (R Z7841 u47 47) u64 64) u111 111),Z3386,Z3386⟩⟩,⟨⟨Z640,(R (R (R Z5345 u32 32) u96 96) u112 112),Z640,Z640⟩,⟨Z1447,Z6654,Z1447,Z1447⟩,⟨(R Z2607 u122 122),Z7303,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3733⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u65 Z1700 65),Z6825,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2806,Z7457,Z2806,Z2806⟩,Z4104⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4482 u102 102),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1088,Z6014,Z1088,Z1088⟩,⟨Z2033,(R Z7038 u74 74),Z2033,Z2033⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7715 u47 47) u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5134 u102 102) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1211,Z6362,Z1211,Z1211⟩,⟨(R Z2319 u47 47),Z7176,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3491⟩,⟨⟨(R u14 Z659 14),(R (R Z5399 u112 112) u120 120),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1498,Z6716,Z1498,Z1498⟩,⟨Z2667,(R (R Z7359 u47 47) u111 111),Z2667,Z2667⟩,Z3786⟩,⟨⟨Z885,(R (R Z5619 u32 32) u96 96),Z885,Z885⟩,⟨Z1813,Z6870,Z1813,Z1813⟩,⟨(R u117 Z2848 117),(R (R (R Z7487 u47 47) u64 64) u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R (R Z4203 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4354 u91 91) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u91 91),(R (R (R Z5643 u32 32) u96 96) u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1857 68),Z6917,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2938 121),(R (R Z7575 u47 47) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R (R Z4939 u32 32) u96 96),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1120,(R Z6146 u74 74),Z1120,Z1120⟩,⟨(R u121 Z2123 121),(R Z7073 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3237 u47 47),(R (R Z7766 u47 47) u111 111),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z5242 u32 32) u96 96),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1300,Z6478,Z1300,Z1300⟩,⟨(R u14 Z2364 14),(R (R Z7235 u47 47) u111 111),(R u14 Z2364 14),(R u14 Z2364 14)⟩,Z3582⟩,⟨⟨Z711,(R (R (R Z5490 u91 91) u112 112) u120 120),Z711,Z711⟩,⟨(R Z1551 u78 78),Z6760,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u117 Z2737 117),Z7401,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4435 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5696 u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1917 117),(R Z6945 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z3015 57),(R Z7629 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z328,(R (R (R Z4987 u32 32) u96 96) u120 120),Z328,Z328⟩,⟨Z1151,Z6242,Z1151,Z1151⟩,⟨Z2197,(R (R Z7117 u64 64) u74 74),Z2197,Z2197⟩,⟨Z3339,(R (R Z7820 u47 47) u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z590 68),(R Z5297 u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1349,Z6578,Z1349,Z1349⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7280 u47 47) u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3672⟩,⟨⟨Z752,(R Z5535 u112 112),Z752,Z752⟩,⟨Z1599,(R (R Z6790 u47 47) u111 111),Z1599,Z1599⟩,⟨(R u53 Z2756 53),Z7434,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4452 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1053 117),Z5903,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2000,(R (R Z7006 u47 47) u111 111),Z2000,Z2000⟩,⟨(R u124 Z3098 124),(R Z7677 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z361 68),(R Z5108 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1179,Z6318,Z1179,Z1179⟩,⟨Z2247,(R Z7159 u74 74),Z2247,Z2247⟩,⟨Z3418,(R (R (R Z7850 u47 47) u64 64) u111 111),Z3418,Z3418⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z5350 u32 32) u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1472,(R Z6670 u64 64),Z1472,Z1472⟩,⟨Z2623,Z7310,Z2623,Z2623⟩,Z3739⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z5596 u32 32) u96 96) u102 102),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R Z1734 u42 42),Z6835,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2810 53),Z7462,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R (R Z4140 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4506 u102 102),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1098,(R Z6030 u74 74),Z1098,Z1098⟩,⟨Z2040,(R (R (R Z7050 u47 47) u74 74) u111 111),Z2040,Z2040⟩,⟨(R Z3180 u64 64),(R (R Z7727 u47 47) u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5165 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z6398 u64 64),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2328,(R (R Z7185 u47 47) u111 111),Z2328,Z2328⟩,Z3527⟩,⟨⟨(R u14 Z663 14),(R (R Z5424 u91 91) u112 112),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u14 Z1506 14),(R Z6732 u74 74),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2673,(R Z7369 u64 64),Z2673,Z2673⟩,Z3800⟩,⟨⟨Z897,(R (R Z5624 u32 32) u96 96),Z897,Z897⟩,⟨Z1817,(R Z6877 u64 64),Z1817,Z1817⟩,⟨(R Z2881 u64 64),Z7503,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4228 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4374 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u91 91),(R (R (R Z5649 u32 32) u96 96) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1863 68),Z6928,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 Z2942 121),Z7584,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z302,(R Z4960 u91 91),Z302,Z302⟩,⟨Z1124,(R Z6162 u74 74),Z1124,Z1124⟩,⟨(R u106 Z2163 106),(R (R (R Z7079 u47 47) u74 74) u111 111),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z3258 u111 111),(R (R Z7791 u47 47) u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u4 Z554 4),(R Z5247 u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1315,Z6494,Z1315,Z1315⟩,⟨Z2465,Z7244,Z2465,Z2465⟩,Z3589⟩,⟨⟨Z719,(R (R Z5512 u32 32) u96 96),Z719,Z719⟩,⟨Z1565,Z6769,Z1565,Z1565⟩,⟨(R u117 Z2742 117),Z7412,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4439 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5734 u112 112) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,(R (R Z6968 u47 47) u111 111),Z1937,Z1937⟩,⟨(R u121 Z3036 121),Z7643,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z333,(R (R Z4995 u102 102) u112 112),Z333,Z333⟩,⟨Z1157,Z6266,Z1157,Z1157⟩,⟨(R Z2214 u47 47),(R Z7128 u74 74),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3353,(R Z7826 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z5327 u32 32) u96 96),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1367,Z6606,Z1367,Z1367⟩,⟨Z2560,(R Z7289 u64 64),Z2560,Z2560⟩,Z3682⟩,⟨⟨(R Z756 u111 111),Z5564,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1603 u96 96),Z6796,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2760 53),Z7442,(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R (R Z4071 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1062 117),Z5970,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2010,(R Z7026 u64 64),Z2010,Z2010⟩,⟨(R u124 (R Z3102 u122 122) 124),(R Z7684 u64 64),(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z5119 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1186,Z6334,Z1186,Z1186⟩,⟨(R (R Z2268 u42 42) u60 60),(R (R (R Z7164 u47 47) u74 74) u111 111),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,Z3428⟩,⟨⟨(R Z650 u78 78),(R (R Z5356 u102 102) u112 112),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1479,(R (R Z6690 u47 47) u111 111),Z1479,Z1479⟩,⟨Z2648,(R (R Z7340 u47 47) u111 111),Z2648,Z2648⟩,Z3759⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z6844,Z1765,Z1765⟩,⟨(R u53 Z2820 53),(R (R Z7476 u47 47) u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4162 u112 112)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4594 u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1103,Z6054,Z1103,Z1103⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z7058 u74 74),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3198,Z7737,Z3198,Z3198⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z5195 u32 32) u96 96),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u57 Z1239 57),Z6414,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2345 u111 111),Z7191,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3538⟩,⟨⟨(R u14 Z667 14),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u14 Z1510 14),(R Z6736 u74 74),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u124 Z2694 124),(R (R Z7385 u47 47) u111 111),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3808⟩,⟨⟨Z908,(R (R (R Z5628 u32 32) u96 96) u120 120),Z908,Z908⟩,⟨(R u4 Z1827 4),(R Z6883 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2916 57),Z7516,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4282⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4322 u91 91) u102 102),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z916,(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),Z916,Z916⟩,⟨(R u4 Z1836 4),(R (R (R Z6898 u47 47) u74 74) u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2922 57),(R Z7556 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z225,(R Z4654 u112 112),Z225,Z225⟩,⟨Z1113,(R Z6110 u74 74),Z1113,Z1113⟩,⟨Z2083,(R Z7066 u74 74),Z2083,Z2083⟩,⟨(R Z3207 u122 122),Z7755,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z514,(R Z5228 u112 112),Z514,Z514⟩,⟨(R u121 Z1270 121),(R (R Z6438 u47 47) u111 111),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2351,(R (R Z7199 u47 47) u111 111),Z2351,Z2351⟩,Z3547⟩,⟨⟨(R u14 Z672 14),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1531,(R Z6742 u74 74),Z1531,Z1531⟩,⟨(R u53 Z2724 53),(R Z7394 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4422 u32 32) u96 96) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R (R Z5680 u102 102) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1879 53),Z6934,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2953 57),Z7601,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z315,(R (R (R Z4979 u32 32) u96 96) u102 102),Z315,Z315⟩,⟨Z1129,Z6190,Z1129,Z1129⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),(R Z7095 u74 74),(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,⟨(R u124 Z3291 124),(R (R Z7805 u47 47) u111 111),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u4 Z563 4),Z5266,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1337 u74 74) u122 122),(R (R Z6522 u47 47) u111 111),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R (R Z2477 u47 47) u64 64),Z7259,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3596⟩,⟨⟨Z734,(R (R (R Z5517 u32 32) u96 96) u120 120),Z734,Z734⟩,⟨Z1570,Z6780,Z1570,Z1570⟩,⟨(R u117 Z2748 117),Z7424,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4445 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R (R Z5819 u112 112) u120 120),Z1023,Z1023⟩,⟨Z1947,(R (R Z6979 u47 47) u111 111),Z1947,Z1947⟩,⟨(R u124 Z3085 124),(R Z7651 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u4 Z341 4),Z5050,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1166,(R Z6292 u64 64),Z1166,Z1166⟩,⟨Z2235,(R (R Z7136 u64 64) u74 74),Z2235,Z2235⟩,⟨Z3382,(R (R Z7837 u47 47) u111 111),Z3382,Z3382⟩⟩,⟨⟨Z637,(R (R Z5341 u32 32) u96 96),Z637,Z637⟩,⟨(R u124 Z1435 124),Z6634,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2585,Z7297,Z2585,Z2585⟩,Z3721⟩,⟨⟨(R u14 Z771 14),(R (R (R Z5587 u32 32) u96 96) u102 102),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u65 Z1689 65),Z6819,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2786 117),(R (R Z7450 u47 47) u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4467 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1070,Z5990,Z1070,Z1070⟩,⟨(R Z2029 u111 111),(R (R Z7034 u47 47) u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7701,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z5125 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1207 u32 32),Z6350,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2295,(R (R (R (R Z7171 u47 47) u64 64) u74 74) u111 111),Z2295,Z2295⟩,Z3486⟩,⟨⟨(R u14 Z656 14),(R Z5390 u112 112),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1495,(R (R (R Z6706 u47 47) u64 64) u111 111),Z1495,Z1495⟩,⟨Z2663,Z7353,Z2663,Z2663⟩,Z3778⟩,⟨⟨Z864,(R (R Z5607 u32 32) u96 96),Z864,Z864⟩,⟨Z1803,(R Z6855 u64 64),Z1803,Z1803⟩,⟨(R u117 Z2845 117),(R (R Z7483 u47 47) u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4344 u91 91) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R (R (R Z5639 u32 32) u96 96) u120 120),Z938,Z938⟩,⟨(R u68 Z1851 68),Z6908,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2929 57),Z7568,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z257,(R (R Z4908 u32 32) u96 96),Z257,Z257⟩,⟨Z1117,(R Z6130 u74 74),Z1117,Z1117⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7070 u74 74),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3233 u64 64),(R (R Z7763 u47 47) u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z5239 u32 32) u96 96),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1282 u91 91),Z6454,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u14 Z2358 14),Z7221,(R u14 Z2358 14),(R u14 Z2358 14)⟩,Z3575⟩,⟨⟨Z707,(R (R Z5474 u91 91) u112 112),Z707,Z707⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z6747 u64 64) u74 74),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u53 Z2732 53),Z7398,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4428 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R (R (R Z5689 u102 102) u112 112) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1911 117),Z6942,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z3012 57),(R (R Z7620 u47 47) u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z322,(R (R (R Z4984 u32 32) u96 96) u112 112),Z322,Z322⟩,⟨Z1135,(R (R Z6222 u47 47) u111 111),Z1135,Z1135⟩,⟨Z2189,(R Z7108 u74 74),Z2189,Z2189⟩,⟨Z3323,(R Z7811 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u68 Z580 68),(R Z5285 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1344,(R (R Z6557 u47 47) u111 111),Z1344,Z1344⟩,⟨Z2507,Z7272,Z2507,Z2507⟩,Z3641⟩,⟨⟨Z743,(R (R Z5525 u102 102) u112 112),Z743,Z743⟩,⟨Z1593,Z6784,Z1593,Z1593⟩,⟨Z2753,(R (R Z7431 u47 47) u111 111),Z2753,Z2753⟩,Z3883⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4449 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1038 53),(R (R Z5848 u112 112) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1977,Z6995,Z1977,Z1977⟩,⟨(R u124 Z3095 124),(R (R Z7670 u47 47) u111 111),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u4 Z351 4),(R Z5081 u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1176,Z6306,Z1176,Z1176⟩,⟨(R Z2240 u111 111),(R Z7146 u74 74),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3388,(R (R Z7843 u47 47) u111 111),Z3388,Z3388⟩⟩,⟨⟨Z641,(R (R Z5346 u32 32) u96 96),Z641,Z641⟩,⟨Z1469,(R (R Z6661 u47 47) u111 111),Z1469,Z1469⟩,⟨(R Z2608 u122 122),(R (R Z7304 u47 47) u111 111),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3735⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z5592 u32 32) u96 96) u102 102),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u65 Z1703 65),(R (R Z6826 u47 47) u111 111),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2807 53),(R (R Z7458 u47 47) u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4114⟩⟩,⟨⟨⟨Z175,(R (R Z4486 u102 102) u112 112),Z175,Z175⟩,⟨Z1090,(R (R Z6018 u47 47) u111 111),Z1090,Z1090⟩,⟨Z2035,(R Z7042 u74 74),Z2035,Z2035⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7719,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z5136 u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1229 u96 96),Z6366,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2320,Z7179,Z2320,Z2320⟩,Z3498⟩,⟨⟨(R u14 Z660 14),(R Z5402 u112 112),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1499,Z6725,Z1499,Z1499⟩,⟨Z2669,(R Z7361 u64 64),Z2669,Z2669⟩,Z3787⟩,⟨⟨Z887,(R (R Z5620 u32 32) u96 96),Z887,Z887⟩,⟨Z1814,(R (R Z6871 u47 47) u111 111),Z1814,Z1814⟩,⟨Z2871,(R Z7488 u64 64),Z2871,Z2871⟩,(R (R Z4204 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4362 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,(R (R Z5645 u32 32) u96 96),Z966,Z966⟩,⟨(R u68 Z1859 68),Z6920,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2939 121),Z7576,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4941,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1121,(R Z6150 u74 74),Z1121,Z1121⟩,⟨(R u121 Z2125 121),(R Z7076 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3242,(R (R (R Z7767 u47 47) u64 64) u111 111),Z3242,Z3242⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z5243 u32 32) u96 96) u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1302,(R (R Z6482 u47 47) u111 111),Z1302,Z1302⟩,⟨(R u14 Z2368 14),(R Z7237 u64 64),(R u14 Z2368 14),(R u14 Z2368 14)⟩,Z3583⟩,⟨⟨Z713,(R (R Z5493 u91 91) u112 112),Z713,Z713⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z6761 u47 47) u111 111),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u117 Z2738 117),Z7405,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4436 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),Z5723,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1919 u102 102),Z6961,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R (R Z7631 u47 47) u64 64) u111 111),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z329,(R (R Z4989 u32 32) u96 96),Z329,Z329⟩,⟨Z1153,Z6245,Z1153,Z1153⟩,⟨Z2198,(R Z7122 u74 74),Z2198,Z2198⟩,⟨Z3341,Z7821,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z592 68),Z5305,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1358,(R (R Z6589 u47 47) u111 111),Z1358,Z1358⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7282 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3675⟩,⟨⟨(R Z753 u111 111),(R Z5538 u120 120),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6791,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u53 Z2757 53),Z7438,(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R (R Z3923 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4453 u32 32) u96 96) u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1056 117),(R Z5958 u74 74),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2001 u47 47),(R Z7008 u64 64),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u124 (R Z3099 u122 122) 124),(R (R Z7679 u47 47) u111 111),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5115 u32 32) u96 96) u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1180,Z6322,Z1180,Z1180⟩,⟨Z2249,(R (R (R Z7160 u47 47) u74 74) u111 111),Z2249,Z2249⟩,⟨Z3422,(R Z7851 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z5351 u32 32) u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1473,(R (R Z6678 u47 47) u111 111),Z1473,Z1473⟩,⟨Z2634,Z7328,Z2634,Z2634⟩,Z3741⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5597 u32 32) u96 96) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1736 u42 42),(R (R Z6836 u47 47) u111 111),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2817 53),Z7466,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4142 u102 102)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4534,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1100,Z6038,Z1100,Z1100⟩,⟨Z2044,(R Z7053 u74 74),Z2044,Z2044⟩,⟨(R Z3181 u64 64),(R Z7729 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5174 u112 112) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1233 u96 96) u120 120),Z6402,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2330,(R Z7187 u64 64),Z2330,Z2330⟩,Z3528⟩,⟨⟨(R u14 Z664 14),(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1507,(R Z6733 u74 74),Z1507,Z1507⟩,⟨Z2678,(R Z7376 u64 64),Z2678,Z2678⟩,Z3801⟩,⟨⟨Z899,(R (R (R Z5625 u32 32) u96 96) u112 112),Z899,Z899⟩,⟨Z1818,(R (R Z6878 u47 47) u111 111),Z1818,Z1818⟩,⟨Z2882,Z7504,Z2882,Z2882⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4396 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R (R Z5652 u32 32) u96 96),Z970,Z970⟩,⟨(R u68 Z1864 68),(R (R Z6929 u47 47) u111 111),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2943 121),Z7586,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z303,(R Z4961 u91 91),Z303,Z303⟩,⟨Z1125,(R (R Z6166 u64 64) u74 74),Z1125,Z1125⟩,⟨(R u106 Z2164 106),(R Z7080 u74 74),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3259,(R Z7793 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z5251 u102 102) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1316,Z6498,Z1316,Z1316⟩,⟨Z2467,(R (R Z7245 u47 47) u111 111),Z2467,Z2467⟩,Z3591⟩,⟨⟨Z722,(R (R Z5513 u32 32) u96 96),Z722,Z722⟩,⟨Z1566,Z6773,Z1566,Z1566⟩,⟨(R u117 Z2743 117),Z7419,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5789 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1939,(R Z6970 u64 64),Z1939,Z1939⟩,⟨(R u121 Z3037 121),Z7645,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z334,Z5006,Z334,Z334⟩,⟨Z1160,Z6270,Z1160,Z1160⟩,⟨(R Z2215 u47 47),(R Z7131 u74 74),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3355,(R (R (R Z7831 u47 47) u64 64) u111 111),Z3355,Z3355⟩⟩,⟨⟨(R u14 Z605 14),(R Z5328 u102 102),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1394,(R (R Z6618 u47 47) u111 111),Z1394,Z1394⟩,⟨Z2574,(R (R Z7290 u47 47) u111 111),Z2574,Z2574⟩,Z3683⟩,⟨⟨(R Z757 u111 111),(R Z5566 u112 112),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6800,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2761 53),Z7444,(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4074 u102 102)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4462 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1064 117),Z5978,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2024 u111 111),(R (R Z7028 u47 47) u111 111),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u124 (R Z3104 u122 122) 124),(R (R (R Z7686 u47 47) u64 64) u111 111),(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1195,(R (R Z6338 u47 47) u111 111),Z1195,Z1195⟩,⟨(R u124 (R u106 Z2271 106) 124),(R (R Z7166 u64 64) u74 74),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,Z3451⟩,⟨⟨Z651,(R Z5366 u112 112),Z651,Z651⟩,⟨Z1481,Z6694,Z1481,Z1481⟩,⟨Z2649,(R Z7342 u64 64),Z2649,Z2649⟩,Z3761⟩,⟨⟨(R u65 Z845 65),(R (R Z5602 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,(R (R Z6845 u47 47) u111 111),Z1782,Z1782⟩,⟨(R u53 Z2821 53),Z7477,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4166⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4614,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1104,Z6077,Z1104,Z1104⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z7059 u74 74),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z3199,(R (R Z7738 u47 47) u111 111),Z3199,Z3199⟩⟩,⟨⟨(R u14 Z452 14),Z5200,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u57 Z1242 57),Z6422,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2346,Z7193,Z2346,Z2346⟩,Z3540⟩,⟨⟨(R u14 Z668 14),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u14 Z1517 14),(R Z6737 u74 74),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u124 Z2707 124),Z7386,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3823⟩,⟨⟨Z911,(R (R Z5630 u32 32) u96 96),Z911,Z911⟩,⟨(R u4 Z1828 4),(R Z6886 u74 74),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2917 57),Z7525,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4286 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4334 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R (R (R Z5636 u32 32) u96 96) u112 112),Z917,Z917⟩,⟨(R u4 Z1837 4),Z6901,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2926 57),(R Z7560 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z228,(R (R Z4658 u112 112) u120 120),Z228,Z228⟩,⟨Z1114,(R Z6114 u74 74),Z1114,Z1114⟩,⟨(R u57 Z2095 57),(R (R Z7067 u64 64) u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3209 u122 122),(R (R Z7756 u47 47) u111 111),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z515,(R (R (R Z5235 u32 32) u96 96) u102 102),Z515,Z515⟩,⟨(R u121 Z1271 121),Z6442,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u14 Z2352 14),Z7200,(R u14 Z2352 14),(R u14 Z2352 14)⟩,Z3550⟩,⟨⟨(R u14 Z676 14),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1533,(R Z6744 u74 74),Z1533,Z1533⟩,⟨(R u53 Z2725 53),(R (R Z7395 u47 47) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4425 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R Z5685 u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1885 53),Z6937,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2955 57),(R (R Z7602 u47 47) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z316,(R (R Z4980 u32 32) u96 96),Z316,Z316⟩,⟨Z1130,Z6194,Z1130,Z1130⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R Z7101 u74 74),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7806,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u4 Z564 4),Z5267,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1338 u74 74) u122 122),Z6526,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R (R Z2478 u47 47) u64 64),Z7261,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3613⟩,⟨⟨Z736,(R (R Z5519 u32 32) u96 96),Z736,Z736⟩,⟨Z1571,Z6781,Z1571,Z1571⟩,⟨(R u117 Z2749 117),Z7425,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4446 u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),(R Z5821 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1948,(R Z6981 u64 64),Z1948,Z1948⟩,⟨(R u124 Z3086 124),Z7656,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z5060 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1172,Z6294,Z1172,Z1172⟩,⟨(R Z2236 u111 111),(R Z7141 u74 74),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3384,Z7838,Z3384,Z3384⟩⟩,⟨⟨Z638,(R (R Z5343 u32 32) u96 96),Z638,Z638⟩,⟨(R u124 Z1436 124),(R (R Z6642 u47 47) u111 111),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2598,Z7298,Z2598,Z2598⟩,Z3727⟩,⟨⟨(R u14 Z773 14),(R (R (R Z5589 u32 32) u96 96) u102 102),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u65 Z1692 65),Z6820,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2788 117),Z7451,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z4100⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4468 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1076,Z6006,Z1076,Z1076⟩,⟨Z2030,(R (R (R Z7035 u47 47) u64 64) u111 111),Z2030,Z2030⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7702 u47 47) u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z384,(R (R Z5126 u32 32) u96 96),Z384,Z384⟩,⟨(R Z1208 u32 32),Z6354,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2316 u47 47),(R (R Z7172 u64 64) u74 74),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3488⟩,⟨⟨(R u14 Z657 14),(R Z5393 u120 120),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1496,(R Z6710 u64 64),Z1496,Z1496⟩,⟨Z2665,Z7356,Z2665,Z2665⟩,Z3780⟩,⟨⟨Z873,(R (R Z5617 u32 32) u96 96),Z873,Z873⟩,⟨Z1805,(R (R Z6860 u47 47) u111 111),Z1805,Z1805⟩,⟨(R u117 Z2846 117),Z7484,(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R (R Z4201 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4346 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z950,(R (R Z5641 u32 32) u96 96),Z950,Z950⟩,⟨(R u68 Z1853 68),(R (R Z6914 u47 47) u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2936 121),Z7570,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4922 u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1118,(R Z6134 u74 74),Z1118,Z1118⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7071 u74 74),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7764,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z541,(R (R (R Z5240 u32 32) u96 96) u112 112),Z541,Z541⟩,⟨Z1288,Z6458,Z1288,Z1288⟩,⟨Z2362,Z7223,Z2362,Z2362⟩,Z3577⟩,⟨⟨Z708,(R Z5476 u91 91),Z708,Z708⟩,⟨(R (R Z1549 u78 78) u96 96),Z6749,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u53 Z2735 53),Z7399,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4433 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z5691 u102 102) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1913 117),(R (R Z6943 u47 47) u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z3013 57),(R (R Z7624 u47 47) u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z323,(R (R Z4985 u32 32) u96 96),Z323,Z323⟩,⟨Z1137,Z6234,Z1137,Z1137⟩,⟨Z2191,(R Z7109 u74 74),Z2191,Z2191⟩,⟨Z3331,(R (R Z7812 u47 47) u111 111),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z581 68),Z5290,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1346,Z6562,Z1346,Z1346⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7275 u47 47) u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3647⟩,⟨⟨Z745,(R (R Z5528 u102 102) u120 120),Z745,Z745⟩,⟨Z1594,Z6787,Z1594,Z1594⟩,⟨(R u53 Z2754 53),Z7432,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4450 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1039 53),(R (R Z5849 u112 112) u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1984,(R (R Z6998 u47 47) u111 111),Z1984,Z1984⟩,⟨(R u124 Z3096 124),Z7674,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1177,Z6310,Z1177,Z1177⟩,⟨(R Z2241 u111 111),(R Z7152 u74 74),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3413,(R Z7845 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z644,(R (R Z5347 u32 32) u96 96),Z644,Z644⟩,⟨Z1470,(R (R Z6662 u47 47) u111 111),Z1470,Z1470⟩,⟨(R Z2610 u122 122),Z7305,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3737⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z5593 u32 32) u96 96) u102 102),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1706,(R Z6828 u64 64),Z1706,Z1706⟩,⟨(R u53 Z2808 53),(R Z7460 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4134⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4488 u102 102) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1093,Z6022,Z1093,Z1093⟩,⟨Z2036,(R Z7047 u74 74),Z2036,Z2036⟩,⟨Z3158,(R (R Z7720 u47 47) u111 111),Z3158,Z3158⟩⟩,⟨⟨(R u1 Z398 1),(R Z5141 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1230 u96 96) u120 120),Z6378,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2321 u47 47),Z7182,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3501⟩,⟨⟨(R u14 Z661 14),Z5410,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1500,Z6727,Z1500,Z1500⟩,⟨Z2670,Z7366,Z2670,Z2670⟩,Z3789⟩,⟨⟨Z890,(R (R (R Z5621 u32 32) u96 96) u120 120),Z890,Z890⟩,⟨Z1815,Z6872,Z1815,Z1815⟩,⟨Z2878,Z7499,Z2878,Z2878⟩,(R Z4206 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4370 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z967 u91 91),(R (R Z5646 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1860 68),Z6922,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2940 121),(R Z7577 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z281,(R (R (R Z4953 u32 32) u91 91) u96 96),Z281,Z281⟩,⟨Z1122,(R Z6154 u74 74),Z1122,Z1122⟩,⟨(R u121 Z2126 121),(R Z7077 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3244,(R (R Z7779 u47 47) u111 111),Z3244,Z3244⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z5245 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1305,Z6486,Z1305,Z1305⟩,⟨(R u106 Z2380 106),Z7242,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3585⟩,⟨⟨Z716,(R (R (R Z5509 u32 32) u96 96) u102 102),Z716,Z716⟩,⟨Z1553,Z6764,Z1553,Z1553⟩,⟨(R u117 Z2740 117),(R (R Z7408 u47 47) u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4437 u32 32) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),Z5724,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1931,Z6965,Z1931,Z1931⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7633,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z330,(R (R Z4990 u32 32) u96 96),Z330,Z330⟩,⟨Z1154,Z6250,Z1154,Z1154⟩,⟨Z2204,(R Z7124 u74 74),Z2204,Z2204⟩,⟨Z3351,(R Z7822 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z599,(R (R (R Z5314 u32 32) u91 91) u96 96),Z599,Z599⟩,⟨Z1363,(R (R Z6590 u47 47) u111 111),Z1363,Z1363⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7284 u47 47) u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3677⟩,⟨⟨(R Z754 u111 111),(R Z5552 u112 112),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6792 u64 64),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2758 53),Z7439,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1058 117),Z5962,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2002 u47 47),Z7023,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u124 (R Z3100 u122 122) 124),(R Z7681 u64 64),(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z5116 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1181,Z6326,Z1181,Z1181⟩,⟨(R Z2264 u42 42),(R Z7161 u74 74),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3425,(R (R (R Z7852 u47 47) u64 64) u111 111),Z3425,Z3425⟩⟩,⟨⟨(R Z648 u78 78),(R Z5352 u102 102),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1474,Z6682,Z1474,Z1474⟩,⟨Z2635,Z7333,Z2635,Z2635⟩,Z3756⟩,⟨⟨Z833,(R (R Z5599 u32 32) u96 96),Z833,Z833⟩,⟨(R u106 Z1746 106),Z6839,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2818 53),Z7468,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4154⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4546,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1101,Z6042,Z1101,Z1101⟩,⟨Z2047,(R Z7056 u74 74),Z2047,Z2047⟩,⟨(R Z3182 u64 64),(R (R (R Z7731 u47 47) u64 64) u111 111),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5176 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1234 u96 96) u120 120),Z6406,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2342 u111 111),Z7188,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3531⟩,⟨⟨(R u14 Z665 14),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u14 Z1508 14),(R Z6734 u74 74),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2679,(R Z7382 u64 64),Z2679,Z2679⟩,Z3803⟩,⟨⟨Z901,(R (R Z5626 u32 32) u96 96),Z901,Z901⟩,⟨(R u4 Z1822 4),(R Z6880 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2883 u64 64),(R (R Z7509 u47 47) u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R Z4262 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4398,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R (R Z5656 u102 102) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,Z6930,Z1871,Z1871⟩,⟨(R u121 Z2944 121),Z7588,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z304,(R (R Z4966 u32 32) u96 96),Z304,Z304⟩,⟨Z1126,(R (R Z6168 u64 64) u74 74),Z1126,Z1126⟩,⟨(R u106 Z2167 106),(R (R Z7081 u64 64) u74 74),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3260 u111 111),(R (R Z7794 u47 47) u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u4 Z557 4),(R Z5261 u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1319,Z6510,Z1319,Z1319⟩,⟨Z2469,Z7248,Z2469,Z2469⟩,Z3593⟩,⟨⟨(R Z728 u47 47),(R (R (R Z5514 u32 32) u96 96) u112 112),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1567,Z6775,Z1567,Z1567⟩,⟨(R u117 Z2744 117),(R (R Z7420 u47 47) u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5798 u112 112) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1942,Z6972,Z1942,Z1942⟩,⟨(R u121 Z3039 121),Z7646,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z335 4),Z5007,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1161,Z6274,Z1161,Z1161⟩,⟨Z2224,(R Z7133 u74 74),Z2224,Z2224⟩,⟨Z3357,(R (R Z7834 u47 47) u111 111),Z3357,Z3357⟩⟩,⟨⟨(R u14 Z607 14),Z5332,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1397,Z6622,Z1397,Z1397⟩,⟨Z2576,(R (R (R Z7291 u47 47) u64 64) u111 111),Z2576,Z2576⟩,Z3684⟩,⟨⟨Z758,(R (R Z5568 u112 112) u120 120),Z758,Z758⟩,⟨(R u1 Z1663 1),(R (R Z6803 u47 47) u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2762 53),Z7445,(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4076 u102 102)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4464 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1065 117),Z5981,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2025 u111 111),(R Z7030 u64 64),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7691,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z5121 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1198,Z6342,Z1198,Z1198⟩,⟨(R u124 Z2278 124),(R (R (R Z7167 u47 47) u74 74) u111 111),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3462⟩,⟨⟨(R u14 Z653 14),Z5371,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1485,(R Z6698 u64 64),Z1485,Z1485⟩,⟨Z2658,Z7347,Z2658,Z2658⟩,Z3762⟩,⟨⟨(R u65 Z851 65),(R (R Z5603 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,(R Z6847 u64 64),Z1787,Z1787⟩,⟨(R u53 Z2822 53),(R Z7478 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4175 u120 120)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4622 u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1107,Z6078,Z1107,Z1107⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R Z7062 u74 74),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨Z3200,Z7739,Z3200,Z3200⟩⟩,⟨⟨(R Z464 u42 42),(R (R (R Z5209 u32 32) u91 91) u96 96),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u57 Z1244 57),Z6425,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2347 u111 111),Z7196,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3543⟩,⟨⟨(R u14 Z669 14),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1518,(R Z6738 u74 74),Z1518,Z1518⟩,⟨(R Z2715 u120 120),(R Z7387 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3826⟩,⟨⟨Z913,(R (R Z5631 u32 32) u96 96),Z913,Z913⟩,⟨(R u4 Z1831 4),(R Z6889 u74 74),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2918 57),(R (R Z7528 u47 47) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4310⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27018 ok27018)
