import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s36800 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440987) (lf 828744798969462806) (lf 90117)) (node (lf 87650737709102135901454371) (lf 1135024762902249558) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13758980291) (lf 1008901980485484590) (lf 13758980291) (lf 13758980291)) (node (lf 13355938164704931299370) (lf 1022420480512458788) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1646745) (lf 2953019397) (lf 972865486348337184) (lf 1646745)) (node (lf 33538393350181) (lf 1035923578652311580) (lf 33538393350181) (lf 33538393350181)) (node (lf 679955) (lf 1144026463994478644) (lf 679955) (lf 679955)) (node (lf 8389599349) (lf 127558584352872) (lf 8389599349) (lf 8389599349))) (node (node (lf 5570207763) (lf 112159112134700) (lf 11811668016) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 1026907583170314270) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272279) (lf 9371909862027747311674) (lf 15101272279) (lf 15101272279)) (node (lf 2089087) (lf 972854491232059404) (lf 2089087) (lf 2089087))) (node (node (lf 86871821664394) (lf 136347495333895) (lf 14765719640) (lf 86871821664394)) (node (lf 12349472928) (lf 9372080983420424912926) (lf 12349472928) (lf 12349472928)) (node (lf 1892579) (lf 124809469067276) (lf 1892579) (lf 1892579)) (node (lf 3260711) (lf 693635710636474388) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3457383) (lf 6936696432321592819738) (lf 1204363)) (node (lf 125355399856260) (lf 1135032459349426276) (lf 125355399856260) (lf 125355399856260)) (node (lf 121510062301381) (lf 8264979110216524578862) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389500973) (lf 15235072038) (lf 8389500973) (lf 8389500973))) (node (node (lf 7453250302387237781643) (lf 102263641554972) (lf 8560081973902582349860) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 117653515976732) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16443449493) (lf 1144040757645852724) (lf 16443449493) (lf 16443449493)) (node (lf 8121147447) (lf 6789068428839538032652) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182836931263069331460) (lf 138547525812268) (lf 1044936275599540280) (lf 10182836931263069331460)) (node (lf 34638710399003) (lf 837756396002246686) (lf 34638710399003) (lf 34638710399003)) (node (lf 9150593986187843141784) (lf 8412679180088710447180) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3449251) (lf 6051207674188580175886) (lf 3449251) (lf 3449251))) (node (node (lf 10478020865789331144716) (lf 125353251864630) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13758931139) (lf 126450682724396) (lf 13758931139) (lf 13758931139)) (node (lf 9003074085041039229092) (lf 15234875406) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408183) (lf 990888684977258516) (lf 3408183) (lf 3408183)))) (node (node (node (lf 122887) (lf 3473779) (lf 103364428267546) (lf 122887)) (node (lf 1384489) (lf 86864371630108) (lf 1384489) (lf 1384489)) (node (lf 14027415695) (lf 9371909855430677545006) (lf 14027415695) (lf 14027415695)) (node (lf 15839592624) (lf 16845832248) (lf 15839592624) (lf 15839592624))) (node (node (lf 9961448981879765196806) (lf 138546786828295) (lf 107763145932836) (lf 9961448981879765196806)) (node (lf 11879702697) (lf 1008918473160097820) (lf 11879702697) (lf 11879702697)) (node (lf 103367511405016791359471638) (lf 1144026463994478646) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13872496543863466164312) (lf 990876589812301836) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 963857191810515078) (lf 1008901983103090734) (lf 108864268189756) (lf 963857191810515078)) (node (lf 1548349) (lf 1134993975837900830) (lf 1548349) (lf 1548349)) (node (lf 140202833862815) (lf 8486511197877514797142) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162383) (lf 999887087736193038) (lf 3162383) (lf 3162383))) (node (node (lf 88521357582479) (lf 1026922978548154426) (lf 88521357582479) (lf 88521357582479)) (node (lf 127008023060679) (lf 1026922976333217836) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076843046387410583718) (lf 1022420479572934678) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3547567) (lf 990899680093700116) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598041) (lf 3473789) (lf 6125057710773940551712) (lf 598041)) (node (lf 12416524453) (lf 102258474057756) (lf 12416524453) (lf 12416524453)) (node (lf 1513254010118275088) (lf 136347495350324) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2056437) (lf 15235334214) (lf 2056437) (lf 2056437))) (node (node (lf 3288604689) (lf 1134993976442454046) (lf 103365233573926) (lf 3288604689)) (node (lf 33538930286629) (lf 1144037459110920220) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653068439) (lf 1144040757645852726) (lf 135804653068439) (lf 135804653068439)) (node (lf 1121530463204868280) (lf 999889286625263628) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10805780629) (lf 102263641554996) (lf 122060286918718) (lf 10805780629)) (node (lf 34638576082975) (lf 8486466131094915432478) (lf 34638576082975) (lf 34638576082975)) (node (lf 123710025179297) (lf 9371981942711529554020) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326231) (lf 9529966606) (lf 3326231) (lf 3326231))) (node (node (lf 53328528793629) (lf 1035940073407561804) (lf 53328528793629) (lf 53328528793629)) (node (lf 13490512069) (lf 1026943867054456876) (lf 13490512069) (lf 13490512069)) (node (lf 16712016101) (lf 1022408385615937568) (lf 16712016101) (lf 16712016101)) (node (lf 3178833) (lf 7969714098252183502870) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 990895282181341206) (lf 155659)) (node (lf 11476983971) (lf 1035951068523839584) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 1144009971319865390) (lf 1679437) (lf 1679437)) (node (lf 1941675) (lf 1022431475628900388) (lf 1941675) (lf 1941675))) (node (node (lf 1006739467) (lf 95666437472284) (lf 114359947362336) (lf 1006739467)) (node (lf 33538124849165) (lf 3624304668) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134467) (lf 1117010363385823284) (lf 14430134467) (lf 14430134467)) (node (lf 8389566517) (lf 16846225512) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013707411) (lf 117656804573228) (lf 114361021104176) (lf 12013707411)) (node (lf 31339772813353) (lf 1144001175226777630) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509769) (lf 9298167921729048674362) (lf 123709622509769) (lf 123709622509769)) (node (lf 210015244697662) (lf 990899679556829196) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 837756402512576650) (lf 138546787024903) (lf 15571075176) (lf 837756402512576650)) (node (lf 13356277955) (lf 918829986595848236) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 1022399588314824718) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457325) (lf 6936696429023057936404) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3309929) (lf 87971265249306) (lf 1597587)) (node (lf 30239724199971) (lf 1117019159478976517) (lf 30239724199971) (lf 30239724199971)) (node (lf 130306155323533) (lf 9297996778346138517550) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941709) (lf 124809335144496) (lf 1941709) (lf 1941709))) (node (node (lf 42333143965709) (lf 117656670355484) (lf 999900283352317988) (lf 42333143965709)) (node (lf 97318524477583) (lf 136347495350300) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443285653) (lf 918836583665713206) (lf 16443285653) (lf 16443285653)) (node (lf 7986798679) (lf 999880490532110348) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832447049751) (lf 95661001654277) (lf 990910677626060856) (lf 47832447049751)) (node (lf 11584834534455804051482) (lf 1026907583170379806) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 23220273178) (lf 9371909871923351961676) (lf 23220273178) (lf 23220273178)) (node (lf 3178761) (lf 7305586271203111387150) (lf 3178761) (lf 3178761))) (node (node (lf 18144022454287) (lf 138547391594550) (lf 18144022454287) (lf 18144022454287)) (node (lf 15369576645) (lf 102258474139692) (lf 15369576645) (lf 15369576645)) (node (lf 1892455) (lf 1022407285298987028) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 101165002326036) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1171591) (lf 3375481) (lf 972862187813453850) (lf 1171591)) (node (lf 7046766631) (lf 837756396002066460) (lf 7046766631) (lf 7046766631)) (node (lf 14966939847) (lf 9371972905825460846638) (lf 14966939847) (lf 14966939847)) (node (lf 974965) (lf 1044959920737026108) (lf 974965) (lf 974965))) (node (node (lf 11745239183) (lf 86870478651422) (lf 792724798043455526) (lf 11745239183)) (node (lf 1450153) (lf 1135019264605519900) (lf 1450153) (lf 1450153)) (node (lf 119311441748119) (lf 1117010363385823286) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775456473) (lf 6789122472035066576908) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3825410071) (lf 1116988374025961518) (lf 1044956072446328892) (lf 3825410071)) (node (lf 33539064438813) (lf 8264979101420431556638) (lf 33539064438813) (lf 33539064438813)) (node (lf 17114587295) (lf 9298185951520720978006) (lf 17114587295) (lf 17114587295)) (node (lf 3326223) (lf 990883187016384526) (lf 3326223) (lf 3326223))) (node (node (lf 122606218076311) (lf 1116994971229945914) (lf 122606218076311) (lf 122606218076311)) (node (lf 8486466154191170060422) (lf 1144016568389681196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500754985) (lf 124809469149206) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260741) (lf 14765162516) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1187975) (lf 3383707) (lf 91270202834976) (lf 1187975)) (node (lf 15637881001) (lf 125351036813340) (lf 15637881001) (lf 15637881001)) (node (lf 1712333) (lf 963872580610506804) (lf 1712333) (lf 1712333)) (node (lf 2056439) (lf 124809469624400) (lf 2056439) (lf 2056439))) (node (node (lf 10805715087) (lf 1144001175831429150) (lf 1044926379994890278) (lf 10805715087)) (node (lf 93089501971846011145191444) (lf 1144039658134208540) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061571222) (lf 7896125300132025040954) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 7674638245168773726220) (lf 2072701) (lf 2072701))) (node (node (lf 14563942553) (lf 117656804573236) (lf 1802302) (lf 14563942553)) (node (lf 69823216672815) (lf 8412724190796216795166) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709890896033) (lf 9372081023002843512934) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277083) (lf 118756785979406) (lf 3277083) (lf 3277083))) (node (node (lf 87046200935750735069642768) (lf 1135019264605519879) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14027399365) (lf 1035953265466703916) (lf 14027399365) (lf 14027399365)) (node (lf 16712016073) (lf 124805307678752) (lf 16712016073) (lf 16712016073)) (node (lf 3359063) (lf 6125057705276382412822) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 10066837526) (lf 548883)) (node (lf 1351717) (lf 1135030260326170720) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531386436) (lf 1008901980485500974) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056363) (lf 16845668388) (lf 2056363) (lf 2056363))) (node (node (lf 10403029131) (lf 3489890311) (lf 14899478560) (lf 10403029131)) (node (lf 90673421238057828838834188) (lf 123151745187868) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564352149) (lf 1117015860944044084) (lf 14564352149) (lf 14564352149)) (node (lf 2040053) (lf 6124958620587021942796) (lf 2040053) (lf 2040053))) (node (node (lf 14161207443) (lf 125353251864620) (lf 127555160834096) (lf 14161207443)) (node (lf 66524279119897) (lf 7527055295275178770462) (lf 66524279119897) (lf 66524279119897)) (node (lf 136903762043033) (lf 9371972912422530613306) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114808566) (lf 122060555780108) (lf 17114808566) (lf 17114808566))) (node (node (lf 15944730714125) (lf 139646432870407) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 1135002771930857516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598382910851810972958756) (lf 1022408384407977998) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3457327) (lf 87970862596116) (lf 3457327) (lf 3457327)))) (node (node (node (lf 106501) (lf 3457387) (lf 747682204699901978) (lf 106501)) (node (lf 88859811120682653817520134) (lf 1135033558995271782) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306960629901) (lf 8412634127599762243630) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735143) (lf 124806918291512) (lf 8523735143) (lf 8523735143))) (node (node (lf 79174300680324) (lf 125351036682245) (lf 999902482375606308) (lf 79174300680324)) (node (lf 96768768655502) (lf 963872580610506780) (lf 96768768655502) (lf 96768768655502)) (node (lf 1098997070428668052) (lf 1035930175722176566) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16712130791) (lf 675616914080448524) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546408279848181766) (lf 95666571755566) (lf 14899675192) (lf 84023517546408279848181766)) (node (lf 103916399648939) (lf 1144001175226843166) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980386013) (lf 8486529206778466173004) (lf 16980386013) (lf 16980386013)) (node (lf 3293449) (lf 6125012664882062114830) (lf 3293449) (lf 3293449))) (node (node (lf 34636831121423) (lf 918836583665713157) (lf 34636831121423) (lf 34636831121423)) (node (lf 12027664485213765386246) (lf 125351036895276) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108203214782563297027211302) (lf 1044959918052671508) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359035) (lf 882786895388983316) (lf 3359035) (lf 3359035)))) (node (node (node (lf 204807) (lf 3473785) (lf 10335272986) (lf 204807)) (node (lf 3825606697) (lf 1026907583170199580) (lf 3825606697) (lf 3825606697)) (node (lf 122059750981830) (lf 9372062977818008420398) (lf 122059750981830) (lf 122059750981830)) (node (lf 974947) (lf 16846143550) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 837756401035460638) (lf 96768163708966) (lf 1187857)) (node (lf 3959857203) (lf 1035945568885194780) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415303) (lf 1135030259721961526) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238713) (lf 990879888347234316) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5972893717) (lf 1135002772669693998) (lf 120959432949822) (lf 5972893717)) (node (lf 68723570810925) (lf 9371783745845017919518) (lf 68723570810925) (lf 68723570810925)) (node (lf 193520556769360) (lf 9372081014206750490710) (lf 193520556769360) (lf 193520556769360)) (node (lf 3277077) (lf 999895883829346318) (lf 3277077) (lf 3277077))) (node (node (lf 8191075032088930599054) (lf 1135009369739460666) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5973286983) (lf 1117004865827602476) (lf 5973286983) (lf 5973286983)) (node (lf 13282196222757233557544) (lf 16845553686) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3227975) (lf 693636810148102166) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1187973) (lf 3506559) (lf 828750296527601696) (lf 1187973)) (node (lf 3959808043) (lf 139646432804892) (lf 3959808043) (lf 3959808043)) (node (lf 14027432137) (lf 1116994970222805044) (lf 14027432137) (lf 14027432137)) (node (lf 2056419) (lf 124809469689944) (lf 2056419) (lf 2056419))) (node (node (lf 11879456909) (lf 8925904940) (lf 14899527718) (lf 11879456909)) (node (lf 31339772796951) (lf 1135043453861691420) (lf 31339772796951) (lf 31339772796951)) (node (lf 1777753) (lf 9150503897146556252218) (lf 1777753) (lf 1777753)) (node (lf 208915598770236) (lf 999900281741705228) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 32437673631771) (lf 125353251864628) (lf 118760409858116) (lf 32437673631771)) (node (lf 12685090993) (lf 9371954882630858309662) (lf 12685090993) (lf 12685090993)) (node (lf 1013431976714764448) (lf 1022401787203895308) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490077) (lf 127552879132686) (lf 3490077) (lf 3490077))) (node (node (lf 123705863954585) (lf 1008923973201428566) (lf 123705863954585) (lf 123705863954585)) (node (lf 15638077641) (lf 1117019159478976556) (lf 15638077641) (lf 15638077641)) (node (lf 893003) (lf 124809335013408) (lf 893003) (lf 893003)) (node (lf 3539287) (lf 6936723451720333836310) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 14765178902) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 1035953267547095140) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12249124497688531337228) (lf 1135002771930923054) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389501029) (lf 1022425978204897318) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476787339) (lf 9060139036) (lf 747687702258040868) (lf 11476787339)) (node (lf 26941189316623) (lf 138546787024924) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443482329) (lf 1135032458745249844) (lf 16443482329) (lf 16443482329)) (node (lf 2023543) (lf 78074720927756) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 136348368306220) (lf 882806686598283320) (lf 1220629)) (node (lf 16711622825) (lf 9150368773764572102686) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 9298276008120105762874) (lf 16711885001) (lf 16711885001)) (node (lf 3162371) (lf 990873291411587086) (lf 3162371) (lf 3162371))) (node (node (lf 33537319477269) (lf 112159112134710) (lf 33537319477269) (lf 33537319477269)) (node (lf 97926681079912863791333380) (lf 112155286732844) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644005) (lf 1022425976594284558) (lf 134705812644005) (lf 134705812644005)) (node (lf 3375413) (lf 747678906165018644) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1155205) (lf 3482023) (lf 828746997992718362) (lf 1155205)) (node (lf 8486285992611741450374) (lf 1144050653720461432) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854109071898132620) (lf 8412679163596036030510) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906709681) (lf 1022435875017654328) (lf 15906709681) (lf 15906709681))) (node (node (lf 1171471) (lf 136348368306204) (lf 120957285416996) (lf 1171471)) (node (lf 11215841098488869093392) (lf 1116994970222805020) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 963882476215304246) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 6125012663782550487052) (lf 16577781975) (lf 16577781975))) (node (node (lf 711652314142883974) (lf 963865983540641797) (lf 122058407657532) (lf 711652314142883974)) (node (lf 1126003273486450842) (lf 1008893184392478750) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862871) (lf 9298276018015710412876) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244301) (lf 84671925010446) (lf 3244301) (lf 3244301))) (node (node (lf 34636696838159) (lf 963872583764852794) (lf 34636696838159) (lf 34636696838159)) (node (lf 12027736550504384708614) (lf 139646432886828) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 135805189808295) (lf 1022405086409916438) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506491) (lf 122055723302932) (lf 3506491) (lf 3506491)))) (node (node (node (lf 204817) (lf 3375485) (lf 122060555894810) (lf 204817)) (node (lf 11879653543) (lf 1144001175226662940) (lf 11879653543) (lf 11879653543)) (node (lf 122059348295822) (lf 117653515976756) (lf 122059348295822) (lf 122059348295822)) (node (lf 811059) (lf 15235317828) (lf 811059) (lf 811059))) (node (node (lf 5435957263) (lf 1026907585385365534) (lf 8560118003799113007142) (lf 5435957263)) (node (lf 12550824099) (lf 1026943867054456860) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631447) (lf 1135032458745249846) (lf 122609976631447) (lf 122609976631447)) (node (lf 1121531563521933496) (lf 6936714439023520940044) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10268893333) (lf 8925921332) (lf 120960238354494) (lf 10268893333)) (node (lf 16912982202) (lf 9150503881753393463326) (lf 16912982202) (lf 16912982202)) (node (lf 123710025212121) (lf 9150621011627589025888) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211543) (lf 990895281644470286) (lf 3211543) (lf 3211543))) (node (node (lf 999886538786652302) (lf 963882479369502796) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 7047028805) (lf 1026938369496236076) (lf 7047028805) (lf 7047028805)) (node (lf 15638257865) (lf 972862188551864346) (lf 15638257865) (lf 15638257865)) (node (lf 3375437) (lf 6125039690877872898070) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1253521) (lf 112159246352389) (lf 990895282852429856) (lf 1253521)) (node (lf 12550758563) (lf 918829986595848220) (lf 12550758563) (lf 12550758563)) (node (lf 15101206673) (lf 1026932871938015284) (lf 15101206673) (lf 15101206673)) (node (lf 1859763) (lf 16846094424) (lf 1859763) (lf 1859763))) (node (node (lf 14027202705) (lf 9060139052) (lf 999902483180912688) (lf 14027202705)) (node (lf 65424767508503) (lf 86864908615710) (lf 65424767508503) (lf 65424767508503)) (node (lf 12691792317210438467608) (lf 8412679170193105797178) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1139548161054703804) (lf 999902480764993548) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 85231410240267290920763402) (lf 126452763508788) (lf 14765572166) (lf 85231410240267290920763402)) (node (lf 103366442483872) (lf 9150620975343705309214) (lf 103366442483872) (lf 103366442483872)) (node (lf 827491) (lf 1022420478901846028) (lf 827491) (lf 827491)) (node (lf 3277089) (lf 82473304375316) (lf 3277089) (lf 3277089))) (node (node (lf 15100813457) (lf 1035945571099918422) (lf 15100813457) (lf 15100813457)) (node (lf 630859) (lf 1144052852273938476) (lf 630859) (lf 630859)) (node (lf 909355) (lf 15235022880) (lf 909355) (lf 909355)) (node (lf 3277145) (lf 990888685111476246) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 999900282412793878) (lf 155653)) (node (lf 11208532131) (lf 1144031962022789206) (lf 11208532131) (lf 11208532131)) (node (lf 13758980235) (lf 1026916379263402030) (lf 13758980235) (lf 13758980235)) (node (lf 1941731) (lf 124805576114212) (lf 1941731) (lf 1941731))) (node (node (lf 1646761) (lf 8925839388) (lf 120957016981536) (lf 1646761)) (node (lf 26941055082509) (lf 1116988373152940060) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761491) (lf 1008923970718318644) (lf 1761491) (lf 1761491)) (node (lf 8121131109) (lf 1859806) (lf 8121131109) (lf 8121131109))) (node (node (lf 1812127763) (lf 112159246352428) (lf 7969876242132420296752) (lf 1812127763)) (node (lf 93696104703966975552176150) (lf 1035914782559272990) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564384969) (lf 8412724206189379584058) (lf 14564384969) (lf 14564384969)) (node (lf 69826975227967) (lf 120955674804236) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 102265185853586) (lf 136348502523956) (lf 14899937368) (lf 102265185853586)) (node (lf 103366442483872) (lf 95661001654316) (lf 103366442483872) (lf 103366442483872)) (node (lf 1859779) (lf 9396051980) (lf 1859779) (lf 1859779)) (node (lf 3309863) (lf 990876590349172756) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3539303) (lf 720660606935629850) (lf 1335435)) (node (lf 125355601207428) (lf 1135032459483644004) (lf 125355601207428) (lf 125355601207428)) (node (lf 130306155323589) (lf 8412553062806469427246) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 16845684774) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155085) (lf 112155286536197) (lf 96768029491236) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 123151745204252) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16443482309) (lf 1135043453861691444) (lf 16443482309) (lf 16443482309)) (node (lf 8523800679) (lf 6936642381429482881036) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268876947) (lf 139646432804869) (lf 12348538936) (lf 10268876947)) (node (lf 33539064422427) (lf 918821190502875166) (lf 33539064422427) (lf 33539064422427)) (node (lf 5570650139) (lf 8486466156383682871372) (lf 5570650139) (lf 5570650139)) (node (lf 3482023) (lf 6124994650483552600078) (lf 3482023) (lf 3482023))) (node (node (lf 10478020867438799912972) (lf 126452763508790) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 15369543875) (lf 136347495333932) (lf 15369543875) (lf 15369543875)) (node (lf 8707908163813707907236) (lf 16845488142) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424567) (lf 96766955749396) (lf 3424567) (lf 3424567)))) (node (node (node (lf 188423) (lf 3506547) (lf 882790193923866650) (lf 188423)) (node (lf 2751782949) (lf 783713199668314140) (lf 2751782949) (lf 2751782949)) (node (lf 14966988999) (lf 9150593962542034059310) (lf 14966988999) (lf 14966988999)) (node (lf 129757943038128) (lf 1022424880169648188) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 9961448981879698046982) (lf 138547525812252) (lf 14765293604) (lf 9961448981879698046982)) (node (lf 11879702673) (lf 1026932871938015260) (lf 11879702673) (lf 11879702673)) (node (lf 12618104419557713690646) (lf 1008923970718318646) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 13872496543863466164280) (lf 84671790792716) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1253401) (lf 1026916379263352837) (lf 114361826410556) (lf 1253401)) (node (lf 33539064504365) (lf 1144001175226859550) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114587351) (lf 9150593984532266614870) (lf 17114587351) (lf 17114587351)) (node (lf 3211535) (lf 87970459942926) (lf 3211535) (lf 3211535))) (node (node (lf 122606352326807) (lf 1026922978682372154) (lf 122606352326807) (lf 122606352326807)) (node (lf 14430036163) (lf 1035930175722176556) (lf 14430036163) (lf 14430036163)) (node (lf 1108012517094375590) (lf 1022425977131155478) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3178821) (lf 8560172037099036901396) (lf 3178821) (lf 3178821)))) (node (node (node (lf 598057) (lf 3506557) (lf 738678303980027936) (lf 598057)) (node (lf 15637749925) (lf 112155286667292) (lf 15637749925) (lf 15637749925)) (node (lf 1513262256791027728) (lf 138546787041332) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2007267) (lf 16845946950) (lf 2007267) (lf 2007267))) (node (node (lf 5436088337) (lf 1134993976576671774) (lf 882796790993633318) (lf 5436088337)) (node (lf 33538930286613) (lf 1035953265466703900) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116066455) (lf 1135043453861691446) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072827) (lf 90169349013516) (lf 2072827) (lf 2072827))) (node (node (lf 12416393365) (lf 112155286732805) (lf 14496235582) (lf 12416393365)) (node (lf 69823216705583) (lf 9150548917749667250206) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025113761) (lf 9298276031209849946212) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162395) (lf 107761669537806) (lf 3162395) (lf 3162395))) (node (node (lf 53328528777241) (lf 1117004866700378188) (lf 53328528777241) (lf 53328528777241)) (node (lf 14027399367) (lf 1117015860944044076) (lf 14027399367) (lf 14027399367)) (node (lf 15638241481) (lf 1022413883174158368) (lf 15638241481) (lf 15638241481)) (node (lf 3244369) (lf 990879889018322966) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286731) (lf 3375457) (lf 103364159832086) (lf 286731)) (node (lf 12013854883) (lf 1035951068658057312) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 837765192095285294) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859787) (lf 1022435873675477028) (lf 1859787) (lf 1859787))) (node (node (lf 1812045835) (lf 95666571690012) (lf 118757993938976) (lf 1812045835)) (node (lf 90671650296583557193433100) (lf 102258474123292) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14430134419) (lf 1135024762163740724) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 5534662810227242549260) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161191059) (lf 123154228576300) (lf 118759067680816) (lf 14161191059)) (node (lf 66524279136309) (lf 783713200071098398) (lf 66524279136309) (lf 66524279136309)) (node (lf 136904298930391) (lf 9371954898024021098554) (lf 136904298930391) (lf 136904298930391)) (node (lf 210015244632126) (lf 108861046964236) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 18143888236565) (lf 138547525812276) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 963865983540641836) (lf 13624713411) (lf 13624713411)) (node (lf 64328208785445) (lf 1022401787338113038) (lf 64328208785445) (lf 64328208785445)) (node (lf 3506477) (lf 720657308400746516) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597603) (lf 3359083) (lf 6125057707475405668378) (lf 1597603)) (node (lf 56628540203047) (lf 1117019160351539302) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306960629957) (lf 9371783754641110941742) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484325) (lf 124809469362224) (lf 16980484325) (lf 16980484325))) (node (node (lf 42334217805837) (lf 117656804573212) (lf 8560118002699601379364) (lf 42334217805837)) (node (lf 96768768688294) (lf 138546787041308) (lf 96768768688294) (lf 96768768688294)) (node (lf 1098999269854691524) (lf 963872580610506806) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7986798647) (lf 81373255860236) (lf 7986798647) (lf 7986798647))) (node (node (lf 84022336846697872777953286) (lf 95666437521454) (lf 999917876880801848) (lf 84022336846697872777953286)) (node (lf 11584834534455803985946) (lf 1035914782559338526) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 190221015138330) (lf 9150593979034708475980) (lf 190221015138330) (lf 190221015138330)) (node (lf 3211529) (lf 990874390923231246) (lf 3211529) (lf 3211529))) (node (node (lf 34636831121435) (lf 138547525812278) (lf 34636831121435) (lf 34636831121435)) (node (lf 15369609413) (lf 112155286749228) (lf 15369609413) (lf 15369609413)) (node (lf 57731273252903) (lf 1022420479438716948) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227961) (lf 846758097967349780) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1237127) (lf 3408249) (lf 120956614328346) (lf 1237127)) (node (lf 3288670245) (lf 918821190502694940) (lf 3288670245) (lf 3288670245)) (node (lf 13624729743) (lf 9150620984139798331438) (lf 13624729743) (lf 13624729743)) (node (lf 958563) (lf 15235252284) (lf 958563) (lf 958563))) (node (node (lf 11745222795) (lf 783713205641134110) (lf 990888686185218086) (lf 11745222795)) (node (lf 1450129) (lf 1144026463994478620) (lf 1450129) (lf 1450129)) (node (lf 122610110881991) (lf 1135024762163740726) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905775456441) (lf 6936696424625011425292) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5972893719) (lf 1135002771930857477) (lf 14765490236) (lf 5972893719)) (node (lf 68723570860077) (lf 8486340030305348829214) (lf 68723570860077) (lf 68723570860077)) (node (lf 1144037465621446814) (lf 9371972927815693402198) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3178773) (lf 999890386271125518) (lf 3178773) (lf 3178773))) (node (node (lf 122606218076303) (lf 1135009369000722437) (lf 122606218076303) (lf 122606218076303)) (node (lf 1646665) (lf 963882476215304236) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 1044959918186889238) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342661) (lf 14899380244) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1253511) (lf 3408255) (lf 7674638256163890004000) (lf 1253511)) (node (lf 1400875) (lf 126450682658844) (lf 1400875) (lf 1400875)) (node (lf 1712329) (lf 1008908577555300404) (lf 1712329) (lf 1712329)) (node (lf 2023651) (lf 15235416144) (lf 2023651) (lf 2023651))) (node (node (lf 11879456911) (lf 95666437472300) (lf 11140579366) (lf 11879456911)) (node (lf 93091568025198314593337380) (lf 1117019159478976540) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076770979996205891734) (lf 8265060181606887161914) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 208915598835820) (lf 990888684440387596) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 14564139161) (lf 123154228576308) (lf 1818686) (lf 14564139161)) (node (lf 69823216672799) (lf 8486511167091189219358) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709622460577) (lf 9372081032898448162936) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375389) (lf 122060555796494) (lf 3375389) (lf 3375389))) (node (node (lf 10625756950164884619280) (lf 1135019265344110668) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14564270277) (lf 1117018059967332396) (lf 14564270277) (lf 14564270277)) (node (lf 16712016041) (lf 1022425977802244128) (lf 16712016041) (lf 16712016041)) (node (lf 3408215) (lf 738672806421889046) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 114359276273686) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 1135030260460388448) (lf 55528357437477) (lf 55528357437477)) (node (lf 12248998395249496195084) (lf 1026916379263418414) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1663147) (lf 1022418281623388198) (lf 1663147) (lf 1663147))) (node (node (lf 11476770955) (lf 9060122652) (lf 127554087092256) (lf 11476770955)) (node (lf 90673421238059478307602444) (lf 125351036878876) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832787653) (lf 1135030259721961524) (lf 14832787653) (lf 14832787653)) (node (lf 16980549861) (lf 639588117061419020) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013756563) (lf 126450682658821) (lf 846777889176649784) (lf 12013756563)) (node (lf 11511025036863824265240) (lf 7895990176750040891422) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101272265) (lf 9150620990736868098106) (lf 15101272265) (lf 15101272265)) (node (lf 140204511772894) (lf 14765096972) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 33537051025429) (lf 139647037456436) (lf 33537051025429) (lf 33537051025429)) (node (lf 1613893) (lf 1144009971319816236) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 1022413881966198798) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178801) (lf 6125057704176870785044) (lf 3178801) (lf 3178801)))) (node (node (node (lf 172037) (lf 3506539) (lf 91269800181786) (lf 172037)) (node (lf 127005338443943) (lf 1144040758115811430) (lf 127005338443943) (lf 127005338443943)) (node (lf 8707854109071898132676) (lf 9298077843139431333934) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927727) (lf 1022424879901212728) (lf 7449927727) (lf 7449927727))) (node (node (lf 918813498284261508) (lf 125353251864604) (lf 103365099356196) (lf 918813498284261508)) (node (lf 96218677297294) (lf 1008908577555300380) (lf 96218677297294) (lf 96218677297294)) (node (lf 1098999269451923604) (lf 1116994970222805046) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712130775) (lf 82472767504396) (lf 16712130775) (lf 16712130775))) (node (node (lf 87421443301523) (lf 837765197128482862) (lf 936852081955291196) (lf 87421443301523)) (node (lf 103916399648923) (lf 837756396002263070) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353229) (lf 9371972922318135263308) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 693632412101591054) (lf 3326217) (lf 3326217))) (node (node (lf 17044242358287) (lf 918836587491065914) (lf 17044242358287) (lf 17044242358287)) (node (lf 12027736542807803314182) (lf 126450682740780) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 135805324288199) (lf 15234924564) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391803) (lf 936830091722735636) (lf 3391803) (lf 3391803)))) (node (node (node (lf 335879) (lf 3506553) (lf 990899680496353306) (lf 335879)) (node (lf 7046832169) (lf 1035914782559158300) (lf 7046832169) (lf 7046832169)) (node (lf 114362766901390) (lf 9372080992216517935150) (lf 114362766901390) (lf 114362766901390)) (node (lf 974931) (lf 1859646) (lf 974931) (lf 974931))) (node (node (lf 1140973581) (lf 837756401169678366) (lf 6936804525309719674918) (lf 1140973581)) (node (lf 3959873587) (lf 1117010363385823260) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 1144037459110920246) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641107641) (lf 87970325725196) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3825475609) (lf 1144009971790233646) (lf 120959567183934) (lf 3825475609)) (node (lf 68723570810909) (lf 7896125284738862252062) (lf 68723570810909) (lf 68723570810909)) (node (lf 193520556769312) (lf 9150612004428334268512) (lf 193520556769312) (lf 193520556769312)) (node (lf 3293461) (lf 96766553096206) (lf 3293461) (lf 3293461))) (node (node (lf 999887088878043286) (lf 1144016568389681157) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 7047028807) (lf 1135019264605519916) (lf 7047028807) (lf 7047028807)) (node (lf 15638257893) (lf 1022405086678351898) (lf 15638257893) (lf 15638257893)) (node (lf 3260743) (lf 990876590483390486) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253509) (lf 3539327) (lf 7969822190140798730272) (lf 1253509)) (node (lf 11745452195) (lf 95661001654300) (lf 11745452195) (lf 11745452195)) (node (lf 15101206733) (lf 1135009369000722484) (lf 15101206733) (lf 15101206733)) (node (lf 2056403) (lf 1044959922616074328) (lf 2056403) (lf 2056403))) (node (node (lf 14026940557) (lf 9060122668) (lf 990893084902883376) (lf 14026940557)) (node (lf 34638441930791) (lf 1144050653250650140) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526963769431) (lf 9298077849736501100602) (lf 66526963769431) (lf 66526963769431)) (node (lf 1711436585663037500) (lf 101164465455116) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 2080612379) (lf 125351036878855) (lf 14765555780) (lf 2080612379)) (node (lf 12685090977) (lf 9150611968144450551838) (lf 12685090977) (lf 12685090977)) (node (lf 1013431976714698912) (lf 1022405085738827788) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178785) (lf 5903633724897170210836) (lf 3178785) (lf 3178785))) (node (node (lf 10805829777) (lf 1008923973335646294) (lf 10805829777) (lf 10805829777)) (node (lf 15638143177) (lf 1144040757645852716) (lf 15638143177) (lf 15638143177)) (node (lf 892971) (lf 124809469231136) (lf 892971) (lf 892971)) (node (lf 3178841) (lf 747680005676646422) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138823) (lf 3506533) (lf 14899396630) (lf 1138823)) (node (lf 92370051022980) (lf 1117018060839911524) (lf 92370051022980) (lf 92370051022980)) (node (lf 114912724082829) (lf 1144009971319881774) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693645) (lf 1022431475763118118) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624270987) (lf 102258473926661) (lf 91270471270436) (lf 13624270987)) (node (lf 34637904994319) (lf 139646432870428) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832836757) (lf 1144039658134208564) (lf 14832836757) (lf 14832836757)) (node (lf 8523817079) (lf 5682263784414951669772) (lf 8523817079) (lf 8523817079))) (node (node (lf 83417800140907063963435012) (lf 136348502523948) (lf 936849882932035640) (lf 83417800140907063963435012)) (node (lf 16711622809) (lf 9297942726354516951070) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 9372062984415078187066) (lf 16711884953) (lf 16711884953)) (node (lf 3195139) (lf 81373390077966) (lf 3195139) (lf 3195139))) (node (node (lf 33537319477261) (lf 117656670355510) (lf 33537319477261) (lf 33537319477261)) (node (lf 11953940559313576148996) (lf 117653515960364) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108474179749) (lf 1022431474152505358) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424565) (lf 7231871355800711905300) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1220741) (lf 3359091) (lf 101165404979226) (lf 1220741)) (node (lf 1035920284480454790) (lf 1144052852273938437) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854109071898083468) (lf 8486466139891008454702) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906513073) (lf 1044959920468590648) (lf 15906513073) (lf 15906513073))) (node (node (lf 81604190059559036492267526) (lf 136348502523932) (lf 122056797044772) (lf 81604190059559036492267526)) (node (lf 1369121227842846736) (lf 1135009369000722460) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 47834326425623) (lf 1008918473160097846) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144050661371723990) (lf 6789095450437302304780) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 7895918115861830975622) (lf 963865986695086126) (lf 1044938474622795836) (lf 7895918115861830975622)) (node (lf 1126003273486385306) (lf 1026907583170396190) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123710025162911) (lf 9372062994310682837068) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260685) (lf 720654009865863182) (lf 3260685) (lf 3260685))) (node (node (lf 88521357615255) (lf 963872583899070522) (lf 88521357615255) (lf 88521357615255)) (node (lf 118210990497987) (lf 918836583665713196) (lf 118210990497987) (lf 118210990497987)) (node (lf 1108013067185963206) (lf 1022407285433204758) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3522875) (lf 1044916484390240276) (lf 3522875) (lf 3522875)))) (node (node (node (lf 335889) (lf 3391869) (lf 14765211674) (lf 335889)) (node (lf 12416524455) (lf 95660598984732) (lf 12416524455) (lf 12416524455)) (node (lf 1712209) (lf 123151745204276) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 16845930564) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 1035914784640122910) (lf 101166210285606) (lf 2214731789)) (node (lf 12550824083) (lf 1035951066443415580) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 1144039658134208566) (lf 118211661586583) (lf 118211661586583)) (node (lf 1121531563521802424) (lf 738667308863750156) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805780631) (lf 9060139060) (lf 122059749982270) (lf 10805780631)) (node (lf 34638576148527) (lf 9298077834343338311710) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025212113) (lf 9298276029010826690656) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227927) (lf 103363622961166) (lf 3227927) (lf 3227927))) (node (node (lf 1318945) (lf 1008918475643289676) (lf 1318945) (lf 1318945)) (node (lf 5973352521) (lf 1117010363385823276) (lf 5973352521) (lf 5973352521)) (node (lf 15638257833) (lf 138003608715290) (lf 15638257833) (lf 15638257833)) (node (lf 3440973) (lf 6789122477532624715798) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1384593) (lf 138547525812229) (lf 103364830920736) (lf 1384593)) (node (lf 12550758539) (lf 963865983540641820) (lf 12550758539) (lf 12550758539)) (node (lf 1728595) (lf 1035940071326974004) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 15235530972) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 102258474057733) (lf 103365904662576) (lf 1204243)) (node (lf 34638307680279) (lf 86865042833438) (lf 34638307680279) (lf 34638307680279)) (node (lf 12691900403601495359512) (lf 8486466146488078221370) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1139548161054572732) (lf 103363488743436) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 102815008776339) (lf 126452897726516) (lf 14899789894) (lf 102815008776339)) (node (lf 12617973936) (lf 9298194927933650157598) (lf 12617973936) (lf 12617973936)) (node (lf 843875) (lf 1022431474018287628) (lf 843875) (lf 843875)) (node (lf 3522851) (lf 5903651739295679725588) (lf 3522851) (lf 3522851))) (node (node (lf 1008894837821472912) (lf 1117010364258517078) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 614467) (lf 95661135921198) (lf 614467) (lf 614467)) (node (lf 811083) (lf 16845635616) (lf 811083) (lf 811083)) (node (lf 3342681) (lf 999895884366217238) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 90119) (lf 3490139) (lf 101165136543766) (lf 90119)) (node (lf 11476967587) (lf 1144031962157006934) (lf 11476967587) (lf 11476967587)) (node (lf 1663171) (lf 1116988373152989230) (lf 1663171) (lf 1663171)) (node (lf 2056429) (lf 1022424878559035428) (lf 2056429) (lf 2056429))) (node (node (lf 7379454317793767374980) (lf 2953019399) (lf 122056528609312) (lf 7379454317793767374980)) (node (lf 33538393350157) (lf 1135002771930857500) (lf 33538393350157) (lf 33538393350157)) (node (lf 1728707) (lf 1026938369496236084) (lf 1728707) (lf 1728707)) (node (lf 8121131061) (lf 2056414) (lf 8121131061) (lf 8121131061))) (node (node (lf 10134659219) (lf 117656670355500) (lf 107763951239216) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 1116979577059901470) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711885015) (lf 8486511182484352008250) (lf 16711885015) (lf 16711885015)) (node (lf 210015244697710) (lf 122055186432012) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 102265185853578) (lf 138546787024901) (lf 1818844) (lf 102265185853578)) (node (lf 4765294659) (lf 95661135872044) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 15234859020) (lf 1859747) (lf 1859747)) (node (lf 3375405) (lf 84672327663636) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597579) (lf 3228009) (lf 990879889286758426) (lf 1597579)) (node (lf 1368103) (lf 1144039658604183652) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 8486340039101441851438) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941733) (lf 1022420481317765168) (lf 1941733) (lf 1941733))) (node (node (lf 24740957888523) (lf 112159112134684) (lf 828752495550857252) (lf 24740957888523)) (node (lf 97318524510375) (lf 125351036895260) (lf 97318524510375) (lf 97318524510375)) (node (lf 14832672917) (lf 1144050653250650164) (lf 14832672917) (lf 14832672917)) (node (lf 8523800663) (lf 666609714825691148) (lf 8523800663) (lf 8523800663))) (node (node (lf 83572884127876) (lf 139646903238700) (lf 999907981276004408) (lf 83572884127876)) (node (lf 34638576050203) (lf 963857187447668766) (lf 34638576050203) (lf 34638576050203)) (node (lf 23220338762) (lf 9150548943038434689100) (lf 23220338762) (lf 23220338762)) (node (lf 3514795) (lf 6936651389728249266190) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 126452897726518) (lf 1302559) (lf 1302559)) (node (lf 13758963909) (lf 138546787024940) (lf 13758963909) (lf 13758963909)) (node (lf 9003056068993060733092) (lf 1022401787740766228) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473719) (lf 828743699457835028) (lf 3473719) (lf 3473719)))) (node (node (node (lf 319495) (lf 3539315) (lf 891797393312825370) (lf 319495)) (node (lf 3288670247) (lf 86864908501020) (lf 3288670247) (lf 3288670247)) (node (lf 14027382927) (lf 9298167915131978907694) (lf 14027382927) (lf 14027382927)) (node (lf 15839396016) (lf 1022431477239513148) (lf 15839396016) (lf 15839396016))) (node (node (lf 96217938927759) (lf 139646903238684) (lf 14899511332) (lf 96217938927759)) (node (lf 1450159) (lf 1035940071326973980) (lf 1450159) (lf 1450159)) (node (lf 12618104419007622332438) (lf 1026938369496236086) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872496543863466033208) (lf 6051252709085342334988) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1677910037) (lf 1026916381478387758) (lf 990910677894496316) (lf 1677910037)) (node (lf 33539064504349) (lf 7527109338470707314718) (lf 33539064504349) (lf 33539064504349)) (node (lf 14967038111) (lf 9298167937122211463254) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 90169483231246) (lf 3244303) (lf 3244303))) (node (node (lf 122606352326799) (lf 1035930177802911802) (lf 122606352326799) (lf 122606352326799)) (node (lf 127008023044291) (lf 1116994970222805036) (lf 127008023044291) (lf 127008023044291)) (node (lf 1908841) (lf 1022435872735952918) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 114359142055956) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79791760605869320014184452) (lf 3539325) (lf 90170691190816) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 117653515894812) (lf 12416589993) (lf 12416589993)) (node (lf 12396644407632368042000) (lf 139646432886836) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007251) (lf 1022435876628267088) (lf 2007251) (lf 2007251))) (node (node (lf 5436219409) (lf 1144001175697211422) (lf 120957419634726) (lf 5436219409)) (node (lf 31339638464533) (lf 1117018059967332380) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 1144050653250650166) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089211) (lf 747674508118507532) (lf 2089211) (lf 2089211))) (node (node (lf 14563877013) (lf 112159112134708) (lf 14899970110) (lf 14563877013)) (node (lf 69823216705567) (lf 9298122870339612098590) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709890961617) (lf 9372063007504822370404) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195163) (lf 108861181181966) (lf 3195163) (lf 3195163))) (node (node (lf 53328528777233) (lf 1135019264605519877) (lf 53328528777233) (lf 53328528777233)) (node (lf 14564270279) (lf 1135030259721961516) (lf 14564270279) (lf 14564270279)) (node (lf 15638241449) (lf 1022418281220735008) (lf 15638241449) (lf 15638241449)) (node (lf 3260753) (lf 999887088273063958) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548875) (lf 3408225) (lf 120956345892886) (lf 548875)) (node (lf 12013887651) (lf 1117015861816655968) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 918829986595913774) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859755) (lf 1044959919126413348) (lf 1859755) (lf 1859755))) (node (node (lf 1812062219) (lf 3489890309) (lf 122060555943968) (lf 1812062219)) (node (lf 90673421238059478307651620) (lf 112155286732828) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14832836819) (lf 1144031961552699444) (lf 14832836819) (lf 14832836819)) (node (lf 16980582645) (lf 5682236762817187397644) (lf 16980582645) (lf 16980582645))) (node (node (lf 10403111059) (lf 123154362794028) (lf 14765391920) (lf 10403111059)) (node (lf 66524279136297) (lf 783713200205316126) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709622509721) (lf 8486529196882861523002) (lf 123709622509721) (lf 123709622509721)) (node (lf 1720444884563640382) (lf 114358605185036) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 18143888236557) (lf 139646432870405) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 1026916379263352876) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 1022405085873045518) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522861) (lf 7969714097152671875092) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 738675005445144602) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 1135033558256893957) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793800333) (lf 7896125293534955274286) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 15235153968) (lf 15906676941) (lf 15906676941))) (node (node (lf 80999653353768227677749252) (lf 123151744991239) (lf 101166076067876) (lf 80999653353768227677749252)) (node (lf 792729753094504590) (lf 139646432886812) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 990910679371776148) (lf 1008908577555300406) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7986667575) (lf 5682272791614206427148) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517438318590189256710) (lf 95666571739182) (lf 118759604551736) (lf 84023517438318590189256710)) (node (lf 11584825526706189451290) (lf 1116979577059967006) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 190221015138330) (lf 9298167931624653324364) (lf 190221015138330) (lf 190221015138330)) (node (lf 3227913) (lf 999881590177972238) (lf 3227913) (lf 3227913))) (node (node (lf 18144022421519) (lf 139646903238710) (lf 18144022421519) (lf 18144022421519)) (node (lf 8412634141899923931268) (lf 117653515976748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798918) (lf 1022431474555158548) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277113) (lf 990895282047123476) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1368199) (lf 3424633) (lf 122056125956122) (lf 1368199)) (node (lf 3825541157) (lf 963857187447488540) (lf 3825541157) (lf 3825541157)) (node (lf 14966939791) (lf 9298194936729743179822) (lf 14966939791) (lf 14966939791)) (node (lf 958547) (lf 16845865020) (lf 958547) (lf 958547))) (node (node (lf 11745353871) (lf 86870344515614) (lf 999895885439959078) (lf 11745353871)) (node (lf 1466419) (lf 1008923970718318620) (lf 1466419) (lf 1466419)) (node (lf 135804653084887) (lf 1026943867054456886) (lf 135804653084887) (lf 135804653084887)) (node (lf 136905775325369) (lf 720652910354235404) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214797333) (lf 1135002772535476270) (lf 14899707964) (lf 2214797333)) (node (lf 68723570860061) (lf 9150422816960100646942) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 9298276023513268551766) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 91268994875406) (lf 3195157) (lf 3195157))) (node (node (lf 122606218043535) (lf 1135009369605242938) (lf 122606218043535) (lf 122606218043535)) (node (lf 4899528773) (lf 1026932871938015276) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738601) (lf 10067140630) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162439) (lf 6125012669280108625942) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1384583) (lf 3441023) (lf 990888685782564896) (lf 1384583)) (node (lf 3154485291) (lf 136347495268380) (lf 3154485291) (lf 3154485291)) (node (lf 1843409) (lf 1026922976333217844) (lf 1843409) (lf 1843409)) (node (lf 2023635) (lf 16846028880) (lf 2023635) (lf 2023635))) (node (node (lf 14026940559) (lf 95666571690028) (lf 118758396592166) (lf 14026940559)) (node (lf 93091568025198314593337364) (lf 1135033558256893980) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061472918) (lf 8412634134196832010298) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436585663037500) (lf 96766418878476) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 7969822190145161576596) (lf 123154362794036) (lf 15570108478) (lf 7969822190145161576596)) (node (lf 69823216607263) (lf 9150593953745941037086) (lf 69823216607263) (lf 69823216607263)) (node (lf 1013431976714764496) (lf 1022395190134030348) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440925) (lf 14765113358) (lf 3440925) (lf 3440925))) (node (node (lf 10625756950164750401552) (lf 1144026463994478597) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15638012101) (lf 1135032458745249836) (lf 15638012101) (lf 15638012101)) (node (lf 9150634525732254580904) (lf 1022431475360464928) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424599) (lf 999889287296352278) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 118757322850326) (lf 1138821)) (node (lf 55528894308389) (lf 1144037459715145824) (lf 55528894308389) (lf 55528894308389)) (node (lf 12249124497688531386380) (lf 1035923578652377134) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1126029664382959786) (lf 1022420480646676518) (lf 1126029664382959786) (lf 1126029664382959786))) (node (node (lf 13624254603) (lf 3624108037) (lf 6789149506826970382372) (lf 13624254603)) (node (lf 1433647) (lf 126450682724380) (lf 1433647) (lf 1433647)) (node (lf 14832787605) (lf 1144037459110920244) (lf 14832787605) (lf 14832787605)) (node (lf 2072821) (lf 7674485122781442850828) (lf 2072821) (lf 2072821))) (node (node (lf 14161240211) (lf 126452763508780) (lf 990895284463042616) (lf 14161240211)) (node (lf 11511308765289750265880) (lf 8264925058224903012382) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16711950553) (lf 9298194943326812946490) (lf 16711950553) (lf 16711950553)) (node (lf 17114808542) (lf 14899314700) (lf 17114808542) (lf 17114808542))) (node (node (lf 33537051025421) (lf 102263507337270) (lf 33537051025421) (lf 33537051025421)) (node (lf 55530505183301) (lf 3624304684) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132933) (lf 1022418280012775438) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244337) (lf 738671706910261268) (lf 3244337) (lf 3244337)))) (node (node (node (lf 303109) (lf 3539307) (lf 792718200973688858) (lf 303109)) (node (lf 127005338427555) (lf 1144040758250029158) (lf 127005338427555) (lf 127005338427555)) (node (lf 8117504253868195217548) (lf 9371864819434403758126) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735087) (lf 1022425979412856888) (lf 8523735087) (lf 8523735087))) (node (node (lf 112159649513604) (lf 126450682527749) (lf 882795691482005540) (lf 112159649513604)) (node (lf 1450033) (lf 1026922976333217820) (lf 1450033) (lf 1450033)) (node (lf 1098999269854576788) (lf 1135009369000722486) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 17114783975) (lf 5903651734897633214476) (lf 17114783975) (lf 17114783975))) (node (node (lf 118208171548823) (lf 837765197262700590) (lf 972880879511126076) (lf 118208171548823)) (node (lf 103916399583387) (lf 918821190502891550) (lf 103916399583387) (lf 103916399583387)) (node (lf 138553499295948) (lf 9150621000632472748108) (lf 138553499295948) (lf 138553499295948)) (node (lf 3178765) (lf 990876589946519566) (lf 3178765) (lf 3178765))) (node (node (lf 34636696870935) (lf 918836587625283642) (lf 34636696870935) (lf 34636696870935)) (node (lf 98531217821732469624815622) (lf 136347495350316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288167) (lf 16845537300) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440955) (lf 972858889278570516) (lf 3440955) (lf 3440955)))) (node (node (node (lf 598023) (lf 3187075) (lf 114359544709146) (lf 598023)) (node (lf 7046897705) (lf 1116979577059786780) (lf 7046897705) (lf 7046897705)) (node (lf 122059750981774) (lf 102258474139700) (lf 122059750981774) (lf 122059750981774)) (node (lf 974899) (lf 2056254) (lf 974899) (lf 974899))) (node (node (lf 2214731791) (lf 963857190602063902) (lf 828753595062485030) (lf 2214731791)) (node (lf 3691405347) (lf 1135024762163740700) (lf 3691405347) (lf 3691405347)) (node (lf 135804250415255) (lf 1035953265466703926) (lf 135804250415255) (lf 135804250415255)) (node (lf 136904835801273) (lf 6125057699778824273932) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5972959257) (lf 1144009971924451374) (lf 122059078811710) (lf 5972959257)) (node (lf 68723570745373) (lf 8265060166213724373022) (lf 68723570745373) (lf 68723570745373)) (node (lf 193520556703776) (lf 9298185957018279116896) (lf 193520556703776) (lf 193520556703776)) (node (lf 3326229) (lf 828740400922951694) (lf 3326229) (lf 3326229))) (node (node (lf 999887088878043278) (lf 1144016568860000314) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 5436416069) (lf 1144026463994478636) (lf 5436416069) (lf 5436416069)) (node (lf 136904835916005) (lf 1022420479841370138) (lf 136904835916005) (lf 136904835916005)) (node (lf 3293511) (lf 999883789738131478) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1384581) (lf 9060057093) (lf 101165807632416) (lf 1384581)) (node (lf 12550791339) (lf 95661135872028) (lf 12550791339) (lf 12550791339)) (node (lf 14027432081) (lf 1144016568389681204) (lf 14027432081) (lf 14027432081)) (node (lf 2056371) (lf 14496325720) (lf 2056371) (lf 2056371))) (node (node (lf 11879587985) (lf 3624239109) (lf 8560118009296671146032) (lf 11879587985)) (node (lf 34638441930775) (lf 1144052852273938460) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769417) (lf 9371864826031473524794) (lf 66526963769417) (lf 66526963769417)) (node (lf 139104127525053) (lf 846753699920838668) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3959660571) (lf 125353386082356) (lf 118760544075846) (lf 3959660571)) (node (lf 12685025441) (lf 9298185920734395400222) (lf 12685025441) (lf 12685025441)) (node (lf 1013431976446263456) (lf 1022407284762116108) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211553) (lf 675621312126959636) (lf 3211553) (lf 3211553))) (node (node (lf 15100813471) (lf 1026938371710943318) (lf 15100813471) (lf 15100813471)) (node (lf 8560262142083443769540) (lf 1135043453861691436) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 909411) (lf 138003608764448) (lf 909411) (lf 909411)) (node (lf 3211609) (lf 8560036930209727168534) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 127553416003606) (lf 1204359)) (node (lf 1026913085091496068) (lf 1117018059967332359) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 112713566560397) (lf 7527109347266800336942) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693613) (lf 1022435873809694758) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476885643) (lf 102263507337244) (lf 6789194542823244169252) (lf 11476885643)) (node (lf 34637770711055) (lf 102258474139676) (lf 34637770711055) (lf 34637770711055)) (node (lf 16443449541) (lf 1117019159478976564) (lf 16443449541) (lf 16443449541)) (node (lf 8121147495) (lf 5903624713299868942348) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182728842672787832836) (lf 138546786959365) (lf 120958627594296) (lf 10182728842672787832836)) (node (lf 136351858360472) (lf 9371729702649489375262) (lf 136351858360472) (lf 136351858360472)) (node (lf 136904298930377) (lf 9372080998813587701818) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260675) (lf 5682272792713718054926) (lf 3260675) (lf 3260675))) (node (node (lf 33537050976269) (lf 123154228576310) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940561512800755716) (lf 123151745187884) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 130307497435301) (lf 124809334865934) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473717) (lf 91269397528596) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1351813) (lf 3391859) (lf 846761396502233114) (lf 1351813)) (node (lf 1035923583082487942) (lf 1144052852743716988) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027415751) (lf 9150548926545760272430) (lf 14027415751) (lf 14027415751)) (node (lf 15638077617) (lf 12348842040) (lf 15638077617) (lf 15638077617))) (node (node (lf 9961376916589078724614) (lf 138546786828293) (lf 1044925280483262500) (lf 9961376916589078724614)) (node (lf 1369121227708629008) (lf 1144016568389681180) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12618104419557713788998) (lf 1026932871938015286) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2039929) (lf 6936669403027247153164) (lf 2039929) (lf 2039929))) (node (node (lf 963853893275631750) (lf 963865983540641799) (lf 12616974396) (lf 963853893275631750)) (node (lf 9224218816401005428890) (lf 1035914782559354910) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114603743) (lf 9372081008709192351820) (lf 17114603743) (lf 17114603743)) (node (lf 3293453) (lf 7674566188674247294990) (lf 3293453) (lf 3293453))) (node (node (lf 88521357615247) (lf 1008908580038639674) (lf 88521357615247) (lf 88521357615247)) (node (lf 14430052551) (lf 963872580610506796) (lf 14430052551) (lf 14430052551)) (node (lf 1108013067185963174) (lf 1022408384944848918) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3309887) (lf 9932619796) (lf 3309887) (lf 3309887)))) (node (node (node (lf 598033) (lf 3416479) (lf 14899429402) (lf 598033)) (node (lf 15637749927) (lf 3490021404) (lf 15637749927) (lf 15637749927)) (node (lf 53331750395977) (lf 125351036895284) (lf 53331750395977) (lf 53331750395977)) (node (lf 13651122103079349665842) (lf 124809469542470) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3288473613) (lf 1035914782559158279) (lf 846767993571999782) (lf 3288473613)) (node (lf 102266595197074) (lf 1117015860944044060) (lf 102266595197074) (lf 102266595197074)) (node (lf 135804653068487) (lf 1117019159478976566) (lf 135804653068487) (lf 135804653068487)) (node (lf 9187586568371679461560) (lf 7231862344203410636812) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12416393367) (lf 102258474123269) (lf 13959299134) (lf 12416393367)) (node (lf 34638576148511) (lf 9371864810638310735902) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025212065) (lf 9372063005305799114848) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277079) (lf 120955809021966) (lf 3277079) (lf 3277079))) (node (node (lf 18144022470681) (lf 1026932874152804428) (lf 18144022470681) (lf 18144022470681)) (node (lf 7047094345) (lf 1135024762163740716) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915977) (lf 15234973722) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457357) (lf 6936696430122569564182) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646737) (lf 138547391594503) (lf 882793492458749984) (lf 1646737)) (node (lf 837765199679471754) (lf 1008901980485435420) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 712787) (lf 1117004865827602484) (lf 712787) (lf 712787)) (node (lf 9224480056518695862450) (lf 1859804) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1543675923) (lf 102263507337260) (lf 120958090723376) (lf 1543675923)) (node (lf 34638307581975) (lf 837756396002181150) (lf 34638307581975) (lf 34638307581975)) (node (lf 103972048137830297584074776) (lf 9150548933142830039098) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1139548160517701820) (lf 882782497342472204) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 102815008776331) (lf 136347495333893) (lf 14765654096) (lf 102815008776331)) (node (lf 12617973920) (lf 9298275992726942973982) (lf 12617973920) (lf 12617973920)) (node (lf 811043) (lf 1022435872064864268) (lf 811043) (lf 811043)) (node (lf 3309861) (lf 6789095454835348815892) (lf 3309861) (lf 3309861))) (node (node (lf 1335331) (lf 1117010364392734806) (lf 1335331) (lf 1335331)) (node (lf 614411) (lf 837765192095268910) (lf 614411) (lf 614411)) (node (lf 811051) (lf 1022408385884373028) (lf 811051) (lf 811051)) (node (lf 3359067) (lf 96767089967126) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 548871) (lf 3539291) (lf 846759197478977558) (lf 548871)) (node (lf 12013838499) (lf 1026943869269082208) (lf 12013838499) (lf 12013838499)) (node (lf 1663115) (lf 1135002771930906670) (lf 1663115) (lf 1663115)) (node (lf 1941707) (lf 1022425978070679588) (lf 1941707) (lf 1941707))) (node (node (lf 1138699) (lf 9060057116) (lf 10737926176) (lf 1138699)) (node (lf 59926672416781) (lf 1144009971319816220) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728659) (lf 1035945568885194804) (lf 1728659) (lf 1728659)) (node (lf 8389566565) (lf 15571116136) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403094675) (lf 117653515894791) (lf 108863462883376) (lf 10403094675)) (node (lf 1515577) (lf 1134993975837818910) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 9150593969139103825978) (lf 14564384921) (lf 14564384921)) (node (lf 1720444884563640382) (lf 9395748876) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 102264984453258) (lf 138547391594548) (lf 15571058792) (lf 102264984453258)) (node (lf 5570650179) (lf 837765192095219756) (lf 5570650179) (lf 5570650179)) (node (lf 1876069) (lf 16845471756) (lf 1876069) (lf 1876069)) (node (lf 3440941) (lf 6789122476433113088020) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335443) (lf 3260777) (lf 999887088541499418) (lf 1335443)) (node (lf 56628540153895) (lf 1144039658738401380) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510062301325) (lf 9150422825756193669166) (lf 121510062301325) (lf 121510062301325)) (node (lf 2072813) (lf 1022431476434206768) (lf 2072813) (lf 2072813))) (node (node (lf 42334217674763) (lf 112159246352412) (lf 990893084097576996) (lf 42334217674763)) (node (lf 97318524510351) (lf 126450682740764) (lf 97318524510351) (lf 97318524510351)) (node (lf 16443482261) (lf 1144052852273938484) (lf 16443482261) (lf 16443482261)) (node (lf 8523800631) (lf 990873291277369356) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 139647037456428) (lf 114361557975096) (lf 1237015)) (node (lf 11584834534455804051498) (lf 1008893184392462366) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 23220338714) (lf 9298122895628379537484) (lf 23220338714) (lf 23220338714)) (node (lf 3383707) (lf 675618013592076302) (lf 3383707) (lf 3383707))) (node (node (lf 18144022454295) (lf 138546787041285) (lf 18144022454295) (lf 18144022454295)) (node (lf 125907840344261) (lf 139646432870444) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074083391570215076) (lf 1022405086275698708) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506487) (lf 7969822183543728963604) (lf 3506487) (lf 3506487)))) (node (node (node (lf 581639) (lf 3252619) (lf 936833390257618970) (lf 581639)) (node (lf 3825541159) (lf 86865042718748) (lf 3825541159) (lf 3825541159)) (node (lf 14966988943) (lf 9371954891426951331886) (lf 14966988943) (lf 14966988943)) (node (lf 15570960560) (lf 1022435875286089788) (lf 15570960560) (lf 15570960560))) (node (node (lf 10671497359) (lf 139647037456412) (lf 6789194543922755797030) (lf 10671497359)) (node (lf 11879702673) (lf 1117004865827602460) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748167) (lf 1035945568885194806) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543862660726840) (lf 6493974566855176880140) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 2214797335) (lf 1035923580733145134) (lf 118759872987196) (lf 2214797335)) (node (lf 68723570860085) (lf 7896044219945569435678) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699579551) (lf 9371954913417183887446) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260687) (lf 7305658328797149446158) (lf 3260687) (lf 3260687))) (node (node (lf 87421577519247) (lf 1035930177937129530) (lf 87421577519247) (lf 87421577519247)) (node (lf 15503909063) (lf 1135009369000722476) (lf 15503909063) (lf 15503909063)) (node (lf 66527500755045) (lf 124809334931478) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227973) (lf 122060555845652) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1106053) (lf 3359103) (lf 747685503234785312) (lf 1106053)) (node (lf 15637815465) (lf 123151745122332) (lf 15637815465) (lf 15637815465)) (node (lf 15101206733) (lf 918836583665713204) (lf 15101206733) (lf 15101206733)) (node (lf 2007219) (lf 124809335406672) (lf 2007219) (lf 2007219))) (node (node (lf 9731956877) (lf 1144001175226662919) (lf 122056931262502) (lf 9731956877)) (node (lf 33538661720085) (lf 1135032458745249820) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191327264458147414166) (lf 1144052852273938486) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056379) (lf 792710504392294412) (lf 2056379) (lf 2056379))) (node (node (lf 12416458905) (lf 112159246352436) (lf 127558113624126) (lf 12416458905)) (node (lf 34638307647519) (lf 9371909846634584522782) (lf 34638307647519) (lf 34638307647519)) (node (lf 123709890961569) (lf 9372081021903331885156) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244315) (lf 114358739402766) (lf 3244315) (lf 3244315))) (node (node (lf 10625473221738958618640) (lf 1135019265209892940) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15638012103) (lf 1144037459110920236) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899593) (lf 1022420480244023328) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342673) (lf 87970996813846) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 122055857520662) (lf 286739)) (node (lf 8338730055520019054755) (lf 1117015861950873696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 963865983540707374) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056395) (lf 15235055652) (lf 2056395) (lf 2056395))) (node (node (lf 9597722763) (lf 8925904924) (lf 14765260832) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 117653515960348) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564352197) (lf 1026943867054456884) (lf 14564352197) (lf 14564352197)) (node (lf 16712114405) (lf 5903597691702104670220) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013723795) (lf 125351036813317) (lf 14899609648) (lf 12013723795)) (node (lf 66524279119913) (lf 6862972508620426952734) (lf 66524279119913) (lf 66524279119913)) (node (lf 136903762043081) (lf 9150611983537613340730) (lf 136903762043081) (lf 136903762043081)) (node (lf 140204511772894) (lf 118756651761676) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 33537319477275) (lf 139646903238708) (lf 33537319477275) (lf 33537319477275)) (node (lf 14161633475) (lf 1116988373152940076) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280612) (lf 1022407284896333838) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440943) (lf 990879888884105236) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1089541) (lf 3441003) (lf 90170288537626) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 1135033558861054054) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886822541) (lf 8265060175009817395246) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484301) (lf 16845766704) (lf 16980484301) (lf 16980484301))) (node (node (lf 81000833945388945089052676) (lf 123154362794012) (lf 846766894060372004) (lf 81000833945388945089052676)) (node (lf 96768768688270) (lf 918836583665713180) (lf 96768768688270) (lf 96768768688270)) (node (lf 1098999269854691476) (lf 1026922976333217846) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 17114800375) (lf 6124994649384040972300) (lf 17114800375) (lf 17114800375))) (node (node (lf 84023517546404981246148614) (lf 95666437537838) (lf 14765457464) (lf 84023517546404981246148614)) (node (lf 11584834533905444192282) (lf 1134993975837884446) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101305037) (lf 9371954907919625748556) (lf 15101305037) (lf 15101305037)) (node (lf 3260681) (lf 82472901722126) (lf 3260681) (lf 3260681))) (node (node (lf 34636831121431) (lf 139647037456438) (lf 34636831121431) (lf 34636831121431)) (node (lf 1630279) (lf 123151745204268) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 1022435872601735188) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309881) (lf 103364025614356) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1630343) (lf 3449251) (lf 1044919782925123610) (lf 1630343)) (node (lf 7046766629) (lf 1008893184392282140) (lf 7046766629) (lf 7046766629)) (node (lf 14966907023) (lf 9298276001523035996206) (lf 14966907023) (lf 14966907023)) (node (lf 958515) (lf 16846127166) (lf 958515) (lf 958515))) (node (node (lf 6420178585566483398790) (lf 86870478733342) (lf 8560081975002093977638) (lf 6420178585566483398790)) (node (lf 3691421747) (lf 1026938369496236060) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881943) (lf 1117015860944044086) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905641238745) (lf 7674566187574735667212) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3825410069) (lf 1135002771930857479) (lf 127555966140476) (lf 3825410069)) (node (lf 33538661785629) (lf 9297996769550045495326) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332287299617) (lf 9372062999808240975958) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227925) (lf 990888684574605326) (lf 3227925) (lf 3227925))) (node (node (lf 720663361889681550) (lf 1135009369000722439) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 5436416071) (lf 1035940071326973996) (lf 5436416071) (lf 5436416071)) (node (lf 108807751456828358694338600) (lf 15234940950) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211591) (lf 6936669408524805292054) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1646727) (lf 3473791) (lf 96767761055776) (lf 1646727)) (node (lf 3959791659) (lf 138546786959388) (lf 3959791659) (lf 3959791659)) (node (lf 1712273) (lf 1035930175722176564) (lf 1712273) (lf 1712273)) (node (lf 2023603) (lf 124809335472216) (lf 2023603) (lf 2023603))) (node (node (lf 10805715085) (lf 3490021381) (lf 122060555993126) (lf 10805715085)) (node (lf 93091568025196665124454420) (lf 1144040757645852700) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798001593970114710) (lf 8486421110491804434490) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208915598835772) (lf 828739301411323916) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 1269787) (lf 125351036878853) (lf 108864805060676) (lf 1269787)) (node (lf 11732412989545260630046) (lf 9298167906335885885470) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8302034753247350751392) (lf 1022398488668962828) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3473693) (lf 14899331086) (lf 3473693) (lf 3473693))) (node (node (lf 10805829785) (lf 1144026464464650316) (lf 10805829785) (lf 10805829785)) (node (lf 14564335817) (lf 1144039658134208556) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 1022435873407041568) (lf 909421) (lf 909421)) (node (lf 3490135) (lf 90170020102166) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 122060555862038) (lf 1204357)) (node (lf 55528894341157) (lf 1035953265466703877) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124496039062568972) (lf 1116988373153005614) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941613) (lf 1022424878693253158) (lf 1941613) (lf 1941613))) (node (node (lf 10403045515) (lf 8925921308) (lf 6936723459416915230756) (lf 10403045515)) (node (lf 34637904994343) (lf 136347495333916) (lf 34637904994343) (lf 34637904994343)) (node (lf 14832836805) (lf 1117018059967332404) (lf 14832836805) (lf 14832836805)) (node (lf 2007269) (lf 990869992742436876) (lf 2007269) (lf 2007269))) (node (node (lf 7748434236364146507923) (lf 126452897726508) (lf 103366441533496) (lf 7748434236364146507923)) (node (lf 11511308765289616048152) (lf 8486285987109820284958) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101272217) (lf 9371981919621785370682) (lf 15101272217) (lf 15101272217)) (node (lf 140204511772894) (lf 127552744914956) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 18143888187405) (lf 102263641554998) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953832472922519257092) (lf 102258474123308) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 130307766132901) (lf 1022420479036063758) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309873) (lf 90169885884436) (lf 3309873) (lf 3309873)))) (node (node (node (lf 565253) (lf 3285391) (lf 96767358402586) (lf 565253)) (node (lf 783718705347707014) (lf 1135043454465704056) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8707800064226900869260) (lf 8265105211006091182126) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906709713) (lf 1022431476971077688) (lf 15906709713) (lf 15906709713))) (node (node (lf 112159850864772) (lf 126452897726492) (lf 936838887815757860) (lf 112159850864772)) (node (lf 11215841098488869093392) (lf 1035930175722176540) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1761367) (lf 1144016568389681206) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 6051225687487578062860) (lf 17114783959) (lf 17114783959))) (node (node (lf 118208171532435) (lf 918829990421299246) (lf 120958896029756) (lf 118208171532435)) (node (lf 1126003273486450858) (lf 963857187447685150) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15101321431) (lf 9371981929517390020684) (lf 15101321431) (lf 15101321431)) (node (lf 3195149) (lf 999883789201260558) (lf 3195149) (lf 3195149))) (node (node (lf 34636696870927) (lf 963872580610506757) (lf 34636696870927) (lf 34636696870927)) (node (lf 12027736550504451858438) (lf 138546787041324) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 128108608413863) (lf 1022401787874983958) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473723) (lf 120956211675156) (lf 3473723) (lf 3473723)))) (node (node (node (lf 139269) (lf 3219847) (lf 118757591285786) (lf 139269)) (node (lf 11342766245) (lf 1134993975837704220) (lf 11342766245) (lf 11342766245)) (node (lf 122059750949006) (lf 112155286749236) (lf 122059750949006) (lf 122059750949006)) (node (lf 811091) (lf 1022425980218163268) (lf 811091) (lf 811091))) (node (node (lf 3288473615) (lf 963857190736281630) (lf 7231952430489609371686) (lf 3288473615)) (node (lf 3691405331) (lf 1144031961552699420) (lf 3691405331) (lf 3691405331)) (node (lf 122609976631495) (lf 1117018059967332406) (lf 122609976631495) (lf 122609976631495)) (node (lf 1121531563521933528) (lf 6789140486433576091660) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5973155865) (lf 3624304645) (lf 13288128574) (lf 5973155865)) (node (lf 16980091067) (lf 8486421095098641645598) (lf 16980091067) (lf 16980091067)) (node (lf 1585320401054597152) (lf 9371972933313251541088) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162391) (lf 101164599672846) (lf 3162391) (lf 3162391))) (node (node (lf 999887088878010510) (lf 1144016568994218042) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 5973286981) (lf 1008923970718318636) (lf 5973286981) (lf 5973286981)) (node (lf 16712016103) (lf 137999044558874) (lf 16712016103) (lf 16712016103)) (node (lf 3342663) (lf 84672461881366) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646725) (lf 9060122629) (lf 846764695037116448) (lf 1646725)) (node (lf 11745452171) (lf 837765192095219740) (lf 11745452171) (lf 11745452171)) (node (lf 15101206729) (lf 963882476215304244) (lf 15101206729) (lf 15101206729)) (node (lf 1859795) (lf 15235481688) (lf 1859795) (lf 1859795))) (node (node (lf 14027071633) (lf 8925921324) (lf 101166881374256) (lf 14027071633)) (node (lf 31339772698647) (lf 783713199668428830) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769369) (lf 8265105217603160948794) (lf 66526963769369) (lf 66526963769369)) (node (lf 1139548161054703836) (lf 990895281510252556) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3959676955) (lf 126450682724357) (lf 122060556255302) (lf 3959676955)) (node (lf 12416589985) (lf 9371972897029367824414) (lf 12416589985) (lf 12416589985)) (node (lf 1013430876934635680) (lf 1022418279878557708) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244321) (lf 7969669061156398088212) (lf 3244321) (lf 3244321))) (node (node (lf 15100813465) (lf 1026938371845161046) (lf 15100813465) (lf 15100813465)) (node (lf 1663051) (lf 1144050653250650156) (lf 1663051) (lf 1663051)) (node (lf 909387) (lf 1044959918857977888) (lf 909387) (lf 909387)) (node (lf 3227993) (lf 91269531746326) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1335431) (lf 3424615) (lf 6789122479731647971354) (lf 1335431)) (node (lf 1026913085091496068) (lf 1135032458745249797) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 121509793849485) (lf 7896044228741662457902) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389501005) (lf 1044959919260631078) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624369291) (lf 102258473926663) (lf 990888686051000356) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 112155286749212) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564237461) (lf 1135033558256894004) (lf 14564237461) (lf 14564237461)) (node (lf 8121147479) (lf 6051198665889813790732) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836929063844724740) (lf 138547391594540) (lf 122058139222072) (lf 10182836929063844724740)) (node (lf 1531963) (lf 86865042898974) (lf 1531963) (lf 1531963)) (node (lf 136904298930329) (lf 8265105227498765598796) (lf 136904298930329) (lf 136904298930329)) (node (lf 3416479) (lf 5903633721598635327502) (lf 3416479) (lf 3416479))) (node (node (lf 10478020867438799962124) (lf 123154362794038) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 112713432342723) (lf 125351036878892) (lf 112713432342723) (lf 112713432342723)) (node (lf 9003074085041039229124) (lf 1044959917650018318) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522869) (lf 792714902438805524) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1613957) (lf 3424627) (lf 990895282449776666) (lf 1613957)) (node (lf 1035923583015338118) (lf 1144052852877934716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966989003) (lf 9298122879135705120814) (lf 14966989003) (lf 14966989003)) (node (lf 15839592656) (lf 15235219512) (lf 15839592656) (lf 15839592656))) (node (node (lf 9961448974183116652550) (lf 138547391594524) (lf 11006361636) (lf 9961448974183116652550)) (node (lf 11879702697) (lf 963882476215304220) (lf 11879702697) (lf 11879702697)) (node (lf 12618104419557713788950) (lf 1135019264605519926) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66527500640313) (lf 693631312589963276) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 963857191877664902) (lf 963865986829303854) (lf 107764756545596) (lf 963857191877664902)) (node (lf 1126002723126591642) (lf 1116979577059983390) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101321375) (lf 8412724221582542372950) (lf 15101321375) (lf 15101321375)) (node (lf 3326221) (lf 990879888481452046) (lf 3326221) (lf 3326221))) (node (node (lf 122606352326811) (lf 1008908580172857402) (lf 122606352326811) (lf 122606352326811)) (node (lf 15503794375) (lf 1008908577555300396) (lf 15503794375) (lf 15503794375)) (node (lf 1044962122311188646) (lf 1022418280549646358) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3350935) (lf 7305793440084505690132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 335897) (lf 3441021) (lf 127553684439066) (lf 335897)) (node (lf 11879653541) (lf 3624239132) (lf 11879653541) (lf 11879653541)) (node (lf 12396644407632368042000) (lf 126450682740788) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023669) (lf 1044959921408114758) (lf 2023669) (lf 2023669))) (node (node (lf 5435957261) (lf 1116979577932939294) (lf 990895283255083046) (lf 5435957261)) (node (lf 33538930286643) (lf 1135030259721961500) (lf 33538930286643) (lf 33538930286643)) (node (lf 122609976533143) (lf 1135033558256894006) (lf 122609976533143) (lf 122609976533143)) (node (lf 1121531562716496056) (lf 7969732107153134878732) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14563877015) (lf 102263507337268) (lf 120960775290942) (lf 14563877015)) (node (lf 69823216705591) (lf 8265105202209998159902) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179345) (lf 9372081019704308629600) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293463) (lf 122055320649742) (lf 3293463) (lf 3293463))) (node (node (lf 18144022470673) (lf 1035940071326973957) (lf 18144022470673) (lf 18144022470673)) (node (lf 7047159881) (lf 1144031961552699436) (lf 7047159881) (lf 7047159881)) (node (lf 136904835915945) (lf 1022407286104293408) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490125) (lf 720658407912374294) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1384601) (lf 86870478536732) (lf 936836688792502304) (lf 1384601)) (node (lf 26941055131661) (lf 1026916379263352860) (lf 26941055131661) (lf 26941055131661)) (node (lf 680003) (lf 1135019264605519924) (lf 680003) (lf 680003)) (node (lf 2007157) (lf 2056412) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 102263641554988) (lf 122057602351152) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 1008893184392396830) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691900407449987383320) (lf 9298122885732774887482) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 9335178535360133824700) (lf 936825693676224524) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 837756402512576650) (lf 136348368306228) (lf 14899871824) (lf 837756402512576650)) (node (lf 12617908384) (lf 9372062969021915398174) (lf 12617908384) (lf 12617908384)) (node (lf 1876195) (lf 120955675107340) (lf 1876195) (lf 1876195)) (node (lf 3227943) (lf 6936669407425293664276) (lf 3227943) (lf 3227943))) (node (node (lf 2617548835) (lf 1135024762768031830) (lf 2617548835) (lf 2617548835)) (node (lf 1679563) (lf 963865983540690990) (lf 1679563) (lf 1679563)) (node (lf 614443) (lf 1022418281489170468) (lf 614443) (lf 614443)) (node (lf 3391835) (lf 6936804516513626652694) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p36800 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c54652925322d54af63938784a57718a431f52b9a5561c1295bc66f066d4ad60b3831ca56720c430052b181563c52957c71f10b54ab61aa8ba2a557219c43587270e3e21643ff923da47a4aa62f886f0a4c70fe430f9262a54f1b9c13a833aa54b09d430a529b901e218c93f8722a4e3033422a52498cce19ec257498390d21ff2391c5290a4e17dc93842a18ffe216c39140b181622cb4150898322d548e60f0909085430d5c150497d80fa02040fd47ada486318237fc6e70dfd0a8691c8ca301622cb4648898112fa45ac4c1909105420dd41b9885b221e44c438f880d0f5948e60588b2d24723242921c6a70e11203e433886b0e4e1c7c42c87ff0e451c96392880e9307260c602836718c1260e3738275066e19bc630836b0e2e32923d6c2510aaa154c07283db02ae01943d683168e4714a429385f10c9a1baa389c36b18c10de60868180867f04340a042a18682493a058c0b10c261b9c4c1897f05420cfc16c82db080d0a86058816f07ee14a43fe872710b205ec4c1897f230a0a841a0835725350a8630986070dce0cdc33382d90df2100c29a40b1816209ec0be8378816302c4150837986f23294373833f067619e4391924286f31b9c19f866f0e250a8605886e7130625fc0bd926f06f22a5c0b782a119461c8c390c72117451e4629a91848e471b9c31a8615180a495c066863b08a90a8637386270c2902c613a8ba3016205bc19a82a118c11c8631083550de2497c42c86530e4e1ff429342a1980a1b9c15083798e2a3292150c6350d4e0da4386913922ca21ac924871f19461ffc29483f90a6631f2058c275180a4a8c6528635254a318435383690e1a21b443787210e461e8c3c88275180a4a8c6528c6106d21a9c31a826b0dce0ce41669139209a25fc15081f301622a5c0ca8f048543074c0ea812701720c041508307056a0de2952c275180a4a8c652863524872e8c921834106ae497c65152a38dce1c5292fc62124bd4a86242848700594a7e3738716a53b1b9c19f529ba49e328a276c6b70e25139e276866d09cd4a6631a86a706d21c1a203c407080a00b294bc6eb252b4934949c6a30c621c1a948c57b0b614a3e2c083c70d72170a927d24f0de14a36782819d22714a2e2c0858504714a268cd8704a50f105491a87d90cae20ae393882b0c014a1629d8574a507180442c886910551e2e3ef88110f1546562bf8667232a480c12e85a0a503149493fc725100949f63738357067549ee8ee8524a4f321743ff44038806100401652778e0a47768ee87fea4eb00a40c0438f813e0e3c08a802ca4e705bc2945245a48a21b2938c6530e0949be2c18585005949b63528704a4d721843eec8390fb949a663086a70e09499e34386eaa4cb05cc54b526390d61c7c3ff88670e4e2164375864d0a4949864368706a4bf1bc492ec8590e4e219c382525ba10e49667de81971e0d495e066925584ea0aba929c36918c149461af8c60a49f18845d1524da45a219a925cba324930d5454b524786962e8a3c7c78f248b213c40f52438d4e3182914c70d24520a7a920c601100648fe41c8830a3ab475438651d782ea475a91ec5250c9a1bba91dc2d3064d48e60f08a96a46f14c434a86f6a46b149420a92338ffa21a43ec523190d61c12917c7fd245b21a442c42a38e1a48a4151522b90721e42914c791107221ba913c31500ca1eb63d6872f906e1cba10ec03d04ae0872912c74d2447215c3ba522181b6079a085c10b021219f290fc0b7016218a404a82770c2948762b18644a43700ec0b18084a43316dc1f3920e843b080c10e52178892485c1e48443071210ca90bc3e107c610ca907c04d241d4856026825b0109484e0838124a423041c0b18124a41f08ec01583c889af137426b867ca41b013c1f38084a4170c742ea821ea413160437286b50cf9481e01c80b0a40b0ddc8805201809a4802901c257009a080c11d52018476006404251ff809a096411e47cd90aa1f328fec6e523f71abc38851f98e4e216437951f78f621ee4393872510b2201429385290c9a17c437951f5865a47ce32d852aa3e31b8c31586930df147be18c831b010947b6353836b0e1947ae1f88084a3d314542b847db8f0e1f6c8f3d1b10bfe105a8f2c8690f61478e8dc8706a3c3470c2a851df90d2202a8eec71f10d5476e33386f8a3b30f0c01647b38f661ee438f872510d6201438285f70a5146c631191b0a3af0d8c31a82710e1647568dc832aa35715e4345861d2355474e2bf859e8dff0ce419d86670c121bfa8e8c75b108e1d128e7c211056a0a328e6c7050ca614928e5c173234547261a4826f0655471e1f586d6a38b05dc19751c3a322202a37dc6e30df547062bf83ab0b4d46fe344862106a21bb28dec171236b46d439388590dde192432791bb8e120ca48dcc86b236f21743d951b58f62219c8d9c3290caa1c228d8c0ab052146be1688326a35b1b8c37c51ab842e164a2abc1db0aad46a63fe87ff0e4e1c7c42c886b234f1bac2f78704a34b05dc13891a50a4d1bf631786e30a661bf28d2c65b065d1f863a088550fc1468e1fc8528a3431c24435871f0ffe0fe4311919f0cae14928cfc63504da4676383919b8c0221ac42e882ca3331b9438a519785a60cb28cac2d90475464e0bb832aa32321a4433518f8d2a1bfa8c6c0ab033d462e138826f171d) (ReplayFast.packedGroup 6 0x361e01c803d1b0d384641c88189b0f38bc70882831b0d388e4f789e11366398c4f34dfb8fee00e401f8c990bae25d4372860f0dce191421b8dfb1c4627bc4f089b31cc72404351863125ee497a711c039007e388a72dc5150961388e7368e5b081e361a6fdc579147a273451789e70d4618c4162861b07f2247c4a6826f06c646726e8c53f0ae936d631885ac88c7118c0f587e5106e1de2396c8470e5a0192636c463127f4bbc03247f78cc219a46368c990bd624fc32289751d124c742eb85870cea19c430886bd1cda37ec07187f70daa0b2c042851102be05946da80331c46398c1e782c5044637448ff820e9cf3163c3768e41902e213c42f4e239b6a00cc07183c900560e2472d83d5058a37466e880431c82054c11c8e2305ee091c91347f79cda1984334931d1bf6038c35e8e7907b605542a787e388c61f8c42387f709fd4cae0ae8084a63b4be497a86daa62b1fcc3abc8550ead147e28f8084a5eb059c97a4e898c1e3a2241ec85d107a197249fcc9918da4c743348661262a1b6c31e893f23dd4ca60f49305a60a1d6a49fce791c5e19cc334861100960124026804f1ba2368c71182ad1cc613ac14c84b9127d4c9e98f811d264b1fd43a6c8570e994c7623c847526394c8e1a38bbea6432e9c1a38bc8a63f0f5c27f531d8a6a39fa98dd2fb0e554c663fb8847262f1ddc0f6531588de1b5431e85eb0a3602140248611009a0ab40258e411c5e37446d18e2305ee0a64498522381fa04b23d5c15f02711e5615d83150f561e5239bd2230e6d4c4e28f931188f20212987c84f0f454c36345883f909e20fc32e530b908e1fda984c7730e8321543a053078fee4c1642387768e1b1a8c318870d09d54c0e351863108a61c361d7870d248a16b297fd2510f6d4bf618d92e0a5f7215c39b52f982d24bd607a80849d1301240278452993325d463686710cd21984320863f0db24bec13280f919323a240429215009e16f497a8a3099333264744c03d007e3a2470885891cb54bde1a5834711e1326607c86610cd21b6413292fb0dca19c43738085242a007c02785bd06e2326497a89c7146a25ec4d28917042e0d1c1af90aea5eb3a2471185ab1cc525d663686710cd2198497f89750bc2190431f859f0db2168413280f9007e021400f8c9984ca086a4bacc6d25ee25d413285eb0c8131b633486610bd218fc1f786d692eb4bdc97f92f518da4bf43738e4d059625d2636d2ff25ea1b9c32293031c9a326497c8c6c99330d1c64c497592ea47bc4e0834712e125d64e1834712e94c0e5108a2308de0212980c0f701094bde97f92f50cd2198436c85eb0bd24bda97eca2114464b8297bce4d25ee32641a1834717d94bde37389c313824bdc042864501ee0e0a64cd2fd19314bfe97a86690dce198497d85e11c9a0c6c36d8e4102ca36d41718c9918da4bf61a58b9ea5f719a433086d702d61b6297cc35117814bde4e189c125c14bd63738358a5e713fc397c0650e5e1fe2977d2ef0e594bc61ed81550a9e13fc23287f725df211c3f152ed86e21902975c0490565289e5128a2701094ba60768084a5cf05ac04252e5858a0e02971c50509d12016352847d0a4e201440887b910e20cac0c2c5f90e19060e0c2802103054b8616582c9010914b62f886ea896b0cac961852c895b12b433284b4a5bf07842aa52d985b60b6420147118dca1c428e2c2d302ee471429392c38f761f04403524f8dca1ad4388523786be490a8efd1df0ff91c56356924e85431b8c91b40b1a5b24b7c1a0871518e20a8465280b10c2e1bc442c88690ffa15245968543191211f496152df8e2a31c41508ca525bb182430292b7a56e1c4296dc84f0fd91c5638a92d98c4e328a96bc16b04ca4b5607c8084a5a705d48fa52d18f821eea38ac71517454b3e3d292519072208238fc54123311c5638a886910b21c7a91fc601247e1eda91dc35f2475463e169835d064d1c563d8826f06961c545968177231d1c563029251194a152438a5251a4a209bc1a587b1064e0b4c63052cd878e16ea925c8670f62491e3838655064d463e8cb8c608f5b479442c471f8c2e491c378471382ee14a237fc6e70dfd0a861508c050e3e0b1492b871316591c7e8c787ff0e3e21ac3d6518fa496463c65182a1180a4a9c1a092ab05423014630924306d62cb4965c2c524ad499638987aca4a71a8c3188704a49f04a4182524b82de463c6518723901e1c8a8edc66705b212ac1d0802ca31f0a846028c9784ea1b9c1ab83370cce1be2390c1cb012e060237fd1db066d1be631386f885432a5c15086ff165a18d40b983570e42328a416c46908a51c9e1f6808485431bfc59692530c6a1c2c435871f0e4e0a8465147278e4e494c31a870b10d61c7c41686e7231e185c317862b18fa2e8c64b83f904da15e43004727a4a618d4385886b0e3e1ffc37f8b2d0e4e328c2998c7d23962a5a393d2530c6a1c2c435871f0dfe2cb4150d26505411bfe05886ff08fa151464446ffa4a618d463086a70e1a21ac38f87ff10ce1c9c42c85270a4a0fe463e924b19460d5c37f524ba496493a37fc16f0a661bfa964c47d0a491d8e42a8762a58f1de4962c72f00c91eae42387aa8f5f20243d752c3a4ca149a95fc47d097d02c605892bf180a09d416282ab08da191c322825d0c0e189422883e7258316dc2f652bf8dce)) (q (ReplayFast.packedGroup 6 0x13411c423b809a08ea11fc04d047d0f2602783c88e2f1b9438b423d809a08f205ac0390169083e2c2820e8723160c1c84125807604922e1c5810b8504ee025813a827b012c09e41418096050209fc04b027d033e02480ce816700e405940b7807202da09cc04b027116862bf85a08b4b15fc2d245c18b0217022dfc5810b7d16f62c085bc8b7716042dd421b807a086a111c03d0445087e01e821e844300f411043ad807e0eb219bc6e7066d0ce6373833886771b9c19d433d8dce0cf22d1c57f0b45169e2bf85a68def1b8c37b481f8c4a207a945c04d2515464e1a5817723ee464a9a6c28505023b8a9a5c6190d0e4a5a38cc719002531b60728c6c8fdb213c3f6847d09794d2634886d898db0f3c6365347819e026404dc09b0c29216e42e885b0dd94d16360884b2687217442d86eaa683444488586bf21ed0e361e48583071a19f299fc67d022e4cd299dc489091600b299cd07b2286153c8a353358c1a4cd2993c151006e4c9a99ac60b014249ba97bc6310b5d4bbe331866b0dad4b36024804d05594af634792958bc21b5a8fdc61d042e0a328e3c6b30b02175c96650e3809e139a86acf61053243aa2cfc68f238e167a864d037031a3bb284bc6b309d2199436d50958d661a44830c5050db5313631a86311899396e24184b08dc31a4472d46df8dbe197c370502b9e063edc0cb90829fd30f941f583908a3f147428f4fe38316065c7604f9982be057436d4f9387fe115273cd0251fc606cc79f4c99803600740c049d588d21912497c6910a321b5a3fec46f0c891eee2f4846b0c7d16c603b807500e201cc3fe85b11062175c7cc892f13a91ec63dd87c125dd1bce379885910d21ec40ba832c93ab01dc03a807100e616c441885d71f3247f43fe803f103e3fa431089d5138225c44d08a19144a09bc344835f20552756038807500e620c42eb80771f3217148fe89d51f2639e44ac835f193139e634385790c4239e27c9c6870af218844c78e79842e39e24eac6870af218844af89c513aa085c2c792532322204a64cc6210d0e3e4c1378c99131e25e4815c6311df93266137821705a2326499c4f93807a3e4c4af4fe980ee01d403880730b6220c42eb8f9923fa1ff4478891511fa249434488f706be4a5401f881f267624427ccc2c504ea48041554d878af618cc3558d868b631fdc2d887fc9f27085c85f4ed583ea0e026c3c22b0b5d24be97b895f06a223f2433c14f244d208601d803f26691e8e95e87b08f1f21a443392928b63019c03a8019046e492c01e8039007e207c8fd88210b621e3c1a8892b131e25e41b4822b21320a24772478f807600f4475892511e224541b4822b21320b9c7cc45b180ce01d400c8237007200f401f85b1125e1a9c3d1892b12e225e431a826d06d215e411590e321323b942c482830b5e1e3c14f47a380ce01d400c8237007600e401e87a3128a28641b4822b213243747728f9905060b94864837121a91e8e3108217059e1a240338075003208dc01e87a31b0e0bac179909a9b0f1e7c3e088650de524be01d8039007a254c4c78a251466085c1159099212e3e4c76a836711ca23140c88197205641840dd83731fd20bd484a45b1807a23ac49288f11222245431a83690d4e1a2430c822b0b624262410c9a112b224bc47b8619042e09b41a88821051a24bc0338075003208dc01e87a3052e426a410c78d0f8221948df47a3807a42fa3ccc57910261e642c782eb0b8a0c1c36c45b18dda0b3c2bc886110be20e442788210f4616c42d782ff075e17142c482e51b0d4cf6343933b8c321bb2925c58124954ce62bc88130f0a163c14685c5056a19023cec79d0f1320e43c45337a1663ebc1729116a66b14542565333807200fc239843aa66306446e9532d88da115a8d7c271235d492e2eb86b10b7948b67df8225056a0a7a8fccf911da60644814507d88da19127dfc5d70c813ec623e85269dfb1bb4916924a9d973ec483e81971df93af64178ecb03224082417c18b032e3af240ec327103347e43d844c7898e19f23fec7fd0bae28bc2e2803f103e28847df891f058a47f451e882f130e18c4351861d0af21a2c2c78813102e2064434884f10721ec440e87870f3a16bc11282ab04d609d44e682d106864cb28f1d23b06be478a997c2dd0cf94cb6196829105de064445f531b84e20d6c19352ef90e64a4a8cec2eb2233206441c879c9f7f3efc03a80670ffa175c00c8239129a28bc01e89a90456426a86bc28d1f87205c42787869f7f261c01f881f1442085c48f4f9ba4561eda744cfb105ca4462736c2431c3d388e98d80649bf711b431f4d87807600fc7cd8fbf0b563f0a64cc8690f620c9a3fec6910ff925d601e803f212a43642c490d68e1f151c38747fd8fee1ff48fd8a3c8ffb18fc22d846d14221ff433686990d6228bc318870510ce21a4405803b007e12c427885508ffb18fc22d846d08d21b5c28289ff09e2279c50883f908fa14943fe886910161542418c2c50c8120be10b8986903f15fc34785e10b3d1fde3fb8c9912ea37ec234863d0bae17142bc86e50ce619a43738e230c36361c51e89cd145e247c1fc826f0d4618c4300882f1062213c41c881f100616b41d783f925921c4c4ff88e10a8a398e28284e49b0f00ec01f86e50ce6198434384b10a0a361c4928915120a0fe435191a92591) (q (ReplayFast.packedGroup 6 0x1a6ca205453900e49fc968887128a548a631a9228a8bb02ac20b545b8d720f1c2dd5459842e1a2c2c7545786d6490aa2ac36d0e11514e1b2870b0e1217e432a832ea89f0db4a275451868e46baa27c6350e154b761ab940325ba46b2a26c0f503f5512e0bb832ca893085c1755447866619f2a22c3f90e25510e2038614a8831bac9268708a87f17ec292543d8c421baa9e5c68f279550ee1af834d100b05d440253b78d124edaa1cc48309d54e0e30f9382a86f1a24a1ad1a90e4550ce0ac8138a86349146c3542f8d7216f2967c6ab0456361c96782fea85b15ec355883ea857203c384542984f60ceaa13c35d05a605dc19785ff0e2550961a994238d121bbaa10c26f0696463aa07c17705a6503aa0fc73310b14b1e96381e6a83b0c1c84a541b8e5a1d12a0cc2d30e29505e11590eaa82b20cc25f5413a58614a2a08c68126e9503e42685270bfa4eb2a06c1290d5a4afaa05c2d3065150260af813ea80f096c11e540580f601fc0fd54038cbe1c42a00c27510854ffe0b381fb00f60c729fec69707c20eb29fdc483095d4fe69178528a7ef05c419453f582b604e29f9c74d0e514fc6259816907d6148241dc36510754fbe137832c927f0f7412a8461927e11829f6d27f10e21c229eec69b27b94d0e9a1886aa4cf186493353eb84f24fa613d92a0a7cf024c90353e58d720f1c241850109c94f8e2979184a7a71ac49e952d38baa4b4a9f0c6b50e2d4f7e23e86a527bb1a049edd1a90a4a17c42fb925d0dd54f662798552a7af203440592af2322469a9ead1910a4a17dc38253d38baa16ea9e8d27f0a4d4f3e92686eca79b081c10d53cb8d62175436b84f1097a0ebc2dd535fa6be218a9e4c1a7097d4f1e4c1852490671fbc41953c5907e200429253c3890612aa9e0c1a720214efe09c84eaa77b097411b53bb90c61baa9dcc20b046d4ede1a986eca76b49049ae53b3872e1efc03253b18c561a4c37b53af90ae114a2f3d2af0fd5167e2f3859e874f18b41d391d2a75b49fc419537d8c564df29d5c097019d4ea634885190db54e9e957884aa74b04349d1c15d02714e8634185c70d854e7e40b8800a73b14549cdc6910dad4e6615782b104e608ea9cbd2790a494e5696d8800a7271e5c395539182c604929c7c275066d4e369c18528a5a718b4969538b821604929c4d091203606bc8b551db8e561e5c15d5189a3b646229c3d0110972458a9c2c52f0aed4e0e91786eca703188437651df83c205cc8ef537f825e1d5c38e537d8d26474a9bdc6ed26f348bc7d853778a2a1b7a161c2c3057e02128c6c1e12319477e29391df0aa54dd630f86eaa5e318b497853738d6e1c429b2c62f0d2a4d929b8d22f0ddd47c61ab91f0a6df1a049b6c61f26ba4dae91786eaa6d318bc8d653678c5e4d9629986f6a6c703dc0fd5361899614829afc7250aa14d7623e935b87f214929acc5c5075e16b29abd05d034e406a9aacf43035e3cba9a9c1db07014d1e1289226a627097c11152f78d1a1b6297ac10d02714bc634b92d38756474a95bc0e5057b1cac3cb82bca56713cc360522384e20cba90fc25f0435485e0d69090a4171abc38b51dba2621afc8c151c587120f228dec3f9105146960a99226a32b152c8b547998d161e628c9c2db23b531b60238c6c9b6b0984905486986c2469242ec26f2325215e024934690ab11dc989484f87f24b4a426c35d23890a8e31a82a2908f00e490f459f8afe167a422c0e325e1210e37292b69083013c90b483b869a46f241cc57b25ed20be0cc882e906f010c91148358af636d2387c6e50e1d209e13292f4904b01348ca458d8af2163208dc033023516b62bd85ac843300d410c4399806e0e621cbc037072d0e6e01b839a815b00c405640af806202ba097c043025d04b6021812c8263010c098412b808604aa08fc033023d02ee02080ba817f010405f40bd808202f2061c0410185030602080c0845f01141174231808a08c2116c045045904860198120873b00dc1ce411d806604721d9c04707650ed602383b48763011c1d843b9808e0ee21dbc047076d16be2bd85ae902b217440a473390d21cca3f4c8690fd1004e41b80128f9320dc3e44781906e1e0239dc8370e75204641b88268e8f20dc3a347e5906e1f923e9c8370fa51f4642388248f8f211c3e3477f908e1dfa3adc8470eb51d3e423874e8f83211c3e842018f8208023d4c7c10f511e7e3e0879e8f1b1f043c647ef90221fba3efc8110fbd1dc64088770905320e49594817909e21323cdc84f0f351f2e42788168f7f1efc3e547fb8f7e1fea3f3c7bf0fcd1f5e3df87d69013202441447bd90121ef23cbc8090f2d1e0e40487828efb20243be471b90ae1c6a3e2c8570f891d9642b87648e33215438c465d908a1972419c8430cb91dee420865c8e6720ec32e4601906a1802398c8330c0108063bd820080cb1ccc032472b8e620192394c72b00c91c76394806480271c74009471b8e36004a8eac3630c6a05d413891d48fff0d940bb83290cb60cac2ff86550bf21c1c435885d0ffe14aa2c7c5790b1d16462bc85908b2715e42c94fe98b063fa23d5c04b0f553e4e2348f9293ab18a44ea53338c524cca3fbc6e30fed1be637186f889db1b94276535181e2481a19fc04b067d484601d9210a433097490c52138076484a9a7c091240d08de02682368473) (ReplayFast.packedGroup 6 0x53a47ab8da11b46011c7b28a1d0b72127408885b71ee208747a284a91ed21afc4c0956505ca049478d44a9808a3d346d08da3008e3d9450e85b9093a0444a61449d808e3d940228f4d143a16dc7b885b91b46368433386910d2e53a410e8f571e8a12a47b4849d09423d8c4b98f1a943b01147a680471eca368c6d095790476009c1058a1d2ae6483c09e4a1d808e3d940228f4d2af208ec01394c31ed2480c7a286910d2e53a47ab84a91ee20f9c2f644a98d2e1a4450e86bf1ec6260425482e51e35530e0af94c2aaf301147a692031e8a011c7b2808300fe55e47b484d3079200a409e5579808a3d3412d8f5704ba3dc403f84f10d7e1b7c4c082e51e36559e082812480a3014402a815b02be3d0c7b4956709fd55de0238f6500a2015425b84d309f63da2960c25d2581287635f8589143955d63e487f892e70b942c48972aae7136c271867caae31ddc0f5520f810201fc907556f8dbe55b612d823aaad704140ac813caad316dc2dc86d6aacf011c7b2854f1ece110c7b7556582b2057478d82e51ead558e101821aa95711f4a554c038d121a1c6015561843e087413185bcaabf0b6413c8336aabb058409253bd8b864ef42dd555b8b4e098c8e950f982ca484a858c0f701f20dfa77ccef921620a0c87c555988ea03bc21c439f8c5211c41cf8436a3871a6c8e18552aaaf03a49d555358c761852a96c04b0092076253cca7923322a1ca9a952d14f5555623e852aaaa7191c1bb86deaaa347bc04285eb0dbd553e2808574aa6b4dcc5438a79090654d442f8859102e46449298a812a06471ca2d952515061714278869b0d8154d653995432a6a2a12aa6c261044529e653c8a72aa93175c31f4a79aa862a1453c886b255e54d68df8a5a94f355245438a7914f61514a9a8a42aa9712c421684aeaa9329e49b98a7a94f329e4521952d0a922a1aaa3c6a508fa4f6a9c1d38326b955169e78704aa5b540ca96847d27b62a14aa1c3572a831a5437c553f86ae1be2a9ed2e10c8d54ee31484730c7d29e653c9517150a540c23e853d150e54e635293da94f3069425b950314fa152c96e8a8523fa4db45418a790c5211a452d863f0c421714a9955378d1a1be2a9ad45714e94a7e2a4929eaa671a7c2799344a74f4e9c3605531859e1ab4399552f878e516ca9284ef0b861eac12e8027046d54b63568a74aa57057409f552980f204e2a93c4f109d154961e386b909c94c5e3969316aa47042c9c855218d2a46b2a8fc09106754d9e3489366aa3b21648c89252a3831a5c8e0551baa2e2a12a8cc7070bf20c9aa8bc627054154562e9863e83e307c4286c50d0ae9544e29e920aaa233844401550f84c6088aa86c2cf0e65121633684850dae54261f683acaa0f49fc43186f0aa07541c541950323fa2a1aa81d5031506541e3428a72aa07540c53f868b14e5540ea848a852a06193433f862b0dee4d6c93f8871103e125c95e86b12a0d10461fc8410aa1709bc19355098d1229caa83d2531501540ea818a78aa0b09bc52d55038cfe540c9b38a84aa071a043438a8314fe54061d5881e8df71a5437d54ff8a7e15ca9f4c67b29da4fa419e54fd8906148240ac815109553ee34483470dd9470e8e18704a9f30d545c3455788b6155a411cd870456208c3d48304a773177c9dc85c2a9ef1b3c364867ca9eb0a74116421985ca0862a79c15d0da61b3409e81118222043c33e54f1811e039c90347d78022002405e83b10e931f5c3a454ef804e07049fa443b81fa047a21ac43b0c0e10d220fc431083e1852a76c2d904f20cf2a75c7af0ea553a60ae825b0639539e01880df0e39108e2ca84230759539630486130871538e0138023030d538631b8614a9bf065c08e439d8f8a0e742c38222a63303fc0c5811c80bf018c02f805b263213e2a64c3ed0c5253223cbc6250bd91d863eb876085731cac3cb82b88f7f153c8c1473f872e1efc39f54dd80fe1482a6dc0790a415366095800f0459535e32f866d095d53563df8754a9a705a429054d1821a1eaaa67c1292926405220dc41b08521852a66c24d006a010c0a492c4893b123c24e867ca9970094059477ba4a21deaa64c5950759531e089867c8efb03f408e473d84ae08da030c06100ba018c10c877d0ea61cf4a62c11b001202b2a61c4d30279530636a831ca97f03fc0c8811ca97b024405954bb813a0602a5cc77d0ea552de17b81ff04611d0e04480bd015e4bec3a15247a322479492354b58ca21964a59c707296346e419351d9826e4762a57c25f043d52b60d68147294e040c3a2875b02591c9e01f8726a9571a7c27984bca9530b445e4458d9c821632a53c08d0179440e1ed83d5220552963ad812a90131cac40485d0a38b0f848e254a38a6e2102a50c025240d527e3539440857b094415e549d875e1312a4dc3552933188437854978156068aa4ac0ef016d524e0ad813ea9231d343ac548f81220602a46c0e7016d522e31a87069e7706cc79d54898f360bb2a43d29d05b60502a42c24f2589520e13a8711290319bc94e547f8d021bbaa3ec3390cde1c42a3dc73b0ea151e613a929ca8ef0fe420b5473a58a51caa3ac69b0e1151ce3fc84faa8e31a3436b546f8d4a1c22a36c61f0de151ae086813aa8d3194c2fb8524a8cf0b3c180546590e2218c38587090bde518e32486eaa8c308441c985a6a8bf)))) (q (q (ReplayFast.packedGroup 6 0x5682992c1512649123e1e695ca890b123c24253b98cde4ee21c6c04f071948d61fc92349b6b00f46da51e38d4e478ab29c1572ca559161ef9644abfb06ccafe532982064ca2b02c0d92c09586634d9618ab8b0234ae247d781b21f5aa19c1052865208e3558822a96b17d4a5a566b85a659aa980c04b26010a4e0a78292acb30364a5355f781b202f2adfc3d92b7d4c1e0a59306abeb06fcad754df829a537a3a1c0d30e854e860a5843a8433093410c41f18a7607c22bec69d274108062be82008e1f1ad438755d582be5962211c3f10845571e0b495d4aaff09a4afb551587da571a200c25d2be90e7e200839ea5a71894a8a4a778d1e4b4a41cc6a3107120de0a28836906b1a8c41a47938d6e1c3a15dc0d7057655fc3c947f794f229da028c04100a1181630287f685670334159566b84de0d7c193519b8af6466c94955a782a2569a1d3c5e3074d59a60ba8528accf49fc2945665a5860cb2b31c5292cc34774383565f8bde17cca59565d884e1912b2dc6810d854b9e13292e6a997532c1d6565989aa04f2b2bc83d0f420bfab2ac0f3016d169634b85a4aca71afc18a56518106020411b80270279593e021814b0e59593634785a0ac971514273409b84ee026ab24c6432c8f181c22a564584aa590e0ab872c8f8f00dc3e3872d000e0e5ab20c0f1269d1f8607593aa88bf1f8422f563f8c26116239bc737244158f60798427297958ee0d48e9aa3d7099c8f55639813e027430a56378d2e584239ec2030e7958d61ff86290c294ff6a6b84af095a4ff427544118c3e1042980c15b260155d6aba8396ac6718a41ff8f932c630a9cb17c0eb10ad507e9db82cf283d58b6332866d0db557f6ae181032bf958ae3a08757017a002409554db80fa536ab14c8730e15589e2eb86deac4b21847088592ac470b14157562189724502b0fc34506515876077934eac3718a4133863d0e4e10cab0cc6812a89585e9038434ac2b19b433286d69cdb03f4736477d828a1df2b09c4df027513f696287f909f9584631285a0a98f0454a63560f8112583a8e0c62d2381583e06980aeac1b07fc116560b806e0f54962557daafa02bab04c3e5010957460c6803101c6051cae8410b8d9a1b4c085560781d2574ab02c1b70179580e0e181faa64b047499284faab2303ccac85601811657a2affc12f0ec20ed2afed1d1025557ee2d4823aabf300849035575aaea13e2afbc16b298157d62db823aabe70644af355f187ce0f2271bce3703cd57be07780b2abdb48940f355eb81de481aaf4c0df081e02baaf3c08b015d4ca60a381a7265204b2af2c2690109578e0a482550256578618a95a38f5e1d7a736c1452b4639b2a35c1bb28d5577e04480d3017957762f095db8c4a1902aecc10d0279575e131920c91d30414a6148e591d2239404255d587de15ac29055d3802e007404255bb802a006c04254eb839256ea090d4eb0241574602181a7258d0e2e1c583acab9f0494348810aab9b1acc35883c8ab97011c1c293b2a633053498c55c98126025430a55bb899e56eaae3c59b0759558e14e80ba84af095cab155c583660a6405d55c38366529aacbc0332b2d5706019815107b6565aadfc3850b560ecaadec5310df556ee0af946aab73120c27755b7807203bc04247c5879a0e141d883970f8a1f3aadac6251bf556ce2258614854f0a9c30a55b1839251aa983c4b902590a4e07f82e502350a2e14585f3052507a60f4930709f156be2ae81fa8b33166410e55ad82be133c09d55ab8e561ebc18942318f0608c2ad4c0350296010c1ef9484ab4f047499284f8ab4b120c28286910961568ea48811c92e703844b955a183d2489408e51eb81f247aaacfc03707ae4b1274dc08d017520be4178e9b031e3a8aaceca5914920d8c5215595ab2a066c0c78d70ab3712e46e554ad81aa52b2accc2e3029e046aac7c1451cdb03f40954e0dab1e39b47065597a58a1d4408e40e781ce023c06755959baa06346bc54af8afe1614a57559381ca035c6cd4dab8a660eb26d4d5931b560b846d4559385c60b947005591884e02caac7c24f049237f2ac6c037006a3812ac5c0db01c635eaa62c72d0e521ce43a694c4ab13006c03480b29ec70f947b15587831603fc993558590521edc19655838ee21ee298ac12d262a13e2ac0c0d32589559e0ac9566aaff1d0405d557d8e6e07a271bc7730eae04aa719c57f0b0a20426bbce371c66103c6bb557b804202caabcc0470086370aabbc0b300420492ab9c66b0cee13ac22184e8aae33a1c73b86bf1c7d55960638454a9e716042c2823aa5830cb4907c5ff0a553da62bf85851ecb098c10f4f638b02160c26583c89ce3223c44980849cbb222444580849bff39dc735854f1bf137262108db187d20eb22dcc03b0b71368e7068db105ca38ea50ec425095526066ff85891c6525ce39695709023098410f472f8d16162417545cf9cba39c425c8dc88b73041c048926e8953201c9688328893b0f9c96040518086014479740558e5e13e2029c609055d01466d18da1008e01147b28f4d143a16dc2dc849d00a21b5c36c84d329e501466d08da3008a3d340238f65143a16e424e811100a2530c7b440518952161c0228f4d29d23d5c6d08da3008e3d9450e85b9093a04442db8f710b52015402986bf0b9e20443fc957700a204f2254c0451e9a) (ReplayFast.packedGroup 6 0xd7c17686f510d646dc16996632e9e29babc4c0cd039d5e0606d92c68deb5e0437a834d2f0f0d1c52e57858c3e1864561531582964c52bc1c04500860c12b0fc1752c3d5dfe2bc861b2efd5e061a586f4aeff18d41388828aefb1a0c169830b042e542c1a1975b0f695dee2a29524acdb1a14b3642ed85da5502a30d4612361598e0ba87b32cc553fe23694feaef30fa42555777ae3e480abbac04b026a4c42b31c32f0bf217fcb315773872612ca9f9c5010adb14dc2b642ed86821bd417693f3246d5da627985508fff0f7c39644b58ffe46e425a568f83ea5a3a9f9c86b236e4fcaa5ac2c51da9517696888730f7249fc23e8707281717dc29553f3868259aca058a6ea37711ccbb44c318a0215c237ac6a10de9296e9f9811e8deb1a0491d465d819a0ab22d0c5012a490bb61a082ed0d0a46ea176c34106be0b4c35094b5102e1e6c32e847b0d2a46ec185966d05da0bac36285c50232084427884af09621bd429983930b425dbc169835f2cbe52cc6188a5b02ea1ecca054c3184de59ac10b91e30f6e30c453f85f70fba51728ddc6a105a60d7cbb98a5d02ea46eabb9d7732cd55a9e0ba96a6aee74b444399236aee30f1c277576f8c4e20c2b5cc1752d715d86abf8ed4a8170d7ca05523b85a60d7cb2f86ed24765d82bb6c345180d5dae03d807906395da63149728aecf0654769477b8b8a191a284c57b0ef6361a0f8c53b03e215d428492e0aecb176435c83c10b755d3e1af974f2a162a6258bd707162d5d8e30882aea8cf0c2ca335761acbe4f3a91dc8590bf2479491d575f82e6416aa05c17528155d769269266903b597c9e785f910391eb61a587acaeb71e6c17543c5878a170a920c63324815d66132921aaeaf0f0c1c8575585063c4aba9c16703f55d460258049039d5226a44885ead07205cb41574f869259aaba6c26f23c55d2e11587b5261e0bfaba4c5c510615d0e2a280cd2e85031603d80c527315d1e23492baae8b04440a05743878e58fcb11574190625cfe158825d27315cf60ae813cae3f1894b8f520fa41e0cbaa1fc85f10b220fc4c1943ea72b04a40b992bf272a149ab9dc25d04795ce62a49198a3bb3ec48ee926cae6f18743985735858a2752938c3ff24e15bee382886d2df621aab99cfc323f55cc604895eeae5f0ad41838380a2334464177572d868a0d245ce572b88b65ca61628644ae4f5c2c787572585a21a6ca59c3630c6a09c4a595723ac7205fab90d1e510255c7e2e98640ae3b0b14158571ba60a04c2b8cc6352c31474e31291d2ae2f21ac95791beae2b171c41c57138b8e5162b88c63125215c3e1b1948aad235a44b6f8084ab0b15ecac2570da28e453c35f91168b431a4c2d0570bacaa5c26b5086448fe3189c37b47ad84de1eb23d4c7a90fe1549e0939526ad030564b405707878e5c1635c93bcae0718d49e757018ba6516ab7fc0cd05615bf61159290adf720fc93c943eadf34fb47d856f7819a3e4ab6cc4692db25ba2b7ad08b202a069c82b54b58f6a5bd232ed4b50cba20fc96896f590da5462a5ac5fd29695bce1f384e6ade31994277527188d215149385633ac662752b77d08f1f92065c78956ed866a1852b45c4692d155bae2e98642add318a423496b4adcf11a4b72c3ff086d5b8e2a487169d6b067475a56e1878a4ef2a86c6a12a195b7e01f803d0b4d5b760748856adb71714a2d50819e0242040cb8fb4a39f473c2d04d378b8e34da3cfc79f10c95b66a788452adaf572405a56d580f617b2b69c45b08295b461ef84fcad9f1a3cb4656cd8d6216eab65c6670cde1b72b64c04d009e170a3c0c22d0f021d72b63c3f9082955f604580db031a55f2b5bc57b2d6d5b1603c957aad8714ac2ff832aad8317fc19652c19306479496056bfa98e061ab5ec7bd0ebd5aee4c1852aad7314ac2fd883ead6f1aa441f56a987fe5aa2b5ac3ff08715ace3038642ad6302ac311828e816703c405956af9f3e40d40c88ee6ad5b3eb477b819720f15aae0ce9078ad53119c22a442f96f62d041158b1a883b10742178614acaf15ec355822b2cad5a9e1fc852aad4b572405956a38e66204ab50c0f1016d17562ea969f8d6216f2b4ecf5920f206b48045275804a49d2b4dd5c926a15a662e282110b410f1602783c500595a5e079934ea75f183430993aead2b012c02481d6ad270b64b38929cad235a3404183ed04361682b47c53f019a0752b46c5a72ab6086ab45c3ff0c523e4ca7884388c030fe4300882925a2200c427527ba4da11f493d5689812202d23d2c22b05fe0a7c91587a4ad0f42fc1448f068277057409d56858b8a5a0e18386c2818f031c22b5681820a04eab3fc53909d959f62e282b50c8d59ee30c86870b1d4fe61fc93f924cd463e0bb942a8f5b1bb43d6918eacf305cc391558584e218ccac256778c3615e410b826d069e20ac3c291b0a45b48b492544b582ee1c2c38485f90bee194c25a56758dda4934a2b5673a37e4934a2756718046009c0c0538d87f24e32b37c3f92cd147ce31a827106c620a43db880323e60cbaa8fc0ab069e3b62a7dc0b50126547a3c6c78d10c94f3e9e78706a62311dc9885451a9f61eb4a28550b85a20d0ca85566d86161a8436154cf834a533aae5c58128851c362bd870ca60715ec98151938cf6464a943c3f9250d4ff624193fcaaeb0f5caba55a1829a)) (q (ReplayFast.packedGroup 6 0x50fa76cd2dd1aba3b646218369199d3b6696e8d5d06ae557c5f18a0f141a4e3c9538ccf1922199c16d836b16da05f456e802d069e1bf469594fb01563b6431583a32d193b666488be31aa6088410b8ed8afe7187c9db57f182e6149cbf7c47d26e6350a9f6d3ed0a515fb629483f90a6634aabf5c21102320bbabf4c1d3012e075abccc3ff2f315f9e0bb944b2fcb196c29352b38d3e4aca2d6c6330b5959760b8832c8b1b18642c69266812718a404993512cb95f8e3098432afc344142c490a2afbf572490353d983c24f62beecc3506ce3302bedc36b18195f661d785c710695c56430885f24a2205cb8a82f30af95f5e8c89298afab5f542aa80e101b60a3abeac0e501be0a3a9eac98327a95f4e0558f1288c705540718462af9f0db45a0575f86da0da452352fd858a4bf2b30c349176d59261768aaaac7f0bb45a055e582ea1c8aa15c6a515a550561b0832aa4770d2c91d53e3a532333a60bcc1706be309a9ddc7dd0edd4dee16981290d5a50529b5c6a7247521a64c191e510d14bf62368646a5c7011c0229710a5af154c2a8815301c656aa68bc6292549345616286429a2759847d84d0586d632ca677c5150d221b6a5e1c68f178531be2f0864697871abc2cf4b4b83623db255bc3e507910c4618891db04a2094c36149c78c3e194c324936b26b50b066378cef138e34141608b4b156e060c5e181e102e602ac81494951d8532c693194650e1249fc329935a8b3f18942f095dd257a167c31f92d70db131be1608b4b156e05cc6378d131962345c34d93651a2a48ce3409434996331bc68982c116962adc0b98cb124fe218cb1f93651a2932c6658852698df31bc1608b4b156e05cc9b38d15284a21644c196790a4e345c658c47d19613436407872328561c2c93f86490bde4eea612c17326f5271e4e38c251a2a0b045a5852f156e33bc0b9861f07f214a493f88630de20d545e14cfb87e25792658d37319f5309629889c785822d2c55b854183065d7a160c2c11a0a14fc4e344bd87f249ea1d4c623015648d2160c54d058233ec2a089c70a92345c352847d26ba0fe493d8801130618d496d880b184a03341d484bd0aa20ebc22d97c50c26588a1d4c9c7058233ec2a48d170a824d741fc927b1786200c3c485ef0bf211f41d4862709e6344c34691ad156e0d0405596b125c648d24e3c3a90c4e15042048bc324662ada2a0ccef26ca0ea668a85411a0a0b0467d964909e213cc68983a92fa634542a08d052e72345c1608cfb0d4a27144e393e30aaa076c65892fd1a1a1a1c30c944106d2309416280c5070211ac8f752fd99621784a80862519de20c430f8c2518de0da434494408753344c68a89c5138e5f3c42c92671a1a207c2f086470dbe0ea497e57d39a2a5f3c42c92672fa63432b24cd150a823414b9c8d17058233ec35293e30aa25f3c42c92671a1a5924be9c62508b65f462f0863eaf9f5ce468b82c119f65f3635297cb93064644a9cc7050bee4b229f1c80b27ae464434086870e0a344c68686352bba0b146124541aa72345c2a093e32416344a9f1c2c119f61a049f1936d19dd4f8ea9c8d170a824f8aa9cc2c119f611f4be58d0d0d0e54e2be5c2c119f65f2c2978cef156e11f41fc861f26ba4f744018d130fba207c1c9841701562f0abe5c53f23095f26359850b25795f1e34d8704a5631714a2c52318d1a1fc2160c545058213b468b42c199621a9c16092312562345495792671a1a4a54b24cd132c7f1a04a1e8bc2a52b1a5c359850525294ac62a292b0a5c7116c15a8644a563189c9b28ab719de2f0c919d70b256147661de84568cbb120c97142c18582309431a87931a2d0b068ec94e323b203342a28f9319de1974160823b019a151422a861305650b068ec80cd0a8a3e4c67782c10cbb116c0b785f70bde2f0c55b80ab0a5248ccb6342c18582033422a96490c26097432e51d9938a271c2a280cd058a0abc15881d9041209dc8ec963eaf8b114422980cd0a955f0e12c8209054a08daa6cc75b0efe5362be0c08901755efe09f81390d660442bdec16124255eee16d929c94b7054407f8a5aaf731d4408f47db8156188c3ed57b787fe11a4219539787f24e5abdac0212f6701e409253ada6ba11f49d657b180261da40bc52d98c5251e433c92d925495d6e8df8351042e5d6c42f57afacf6390493357ad87ae0f6c20857ab8f725ea693f966eaf4f0e4c08c84b2a39f1894b8f85d3239d201e31488068b7b19bc2de57a581fa565a25ac36509695c4e30e9712a54b1b9c95256ab832e5aaab49c2792d25594e12a9652ac0b0234b0255c581ae57123ebc3cf0fad4f9629b93e4add71894b7557118d465c42b73c6292dcd516630e9458af474834042804908ad507e344941ea33b1874a2c821723395e863148640af3f174c97848158c3a171ca2c88150af95e760a69596af370d141a48ba6ae970b4cba5931aa47f09c491f931a963b0d7458e550584e25412403c4730c8917f64008807107e4b442fe832caf3311a422857978c421eb2bcad2792591130602380430981560e31596de8b47174c2d153f782e24fdcac1918caf2702ac7815791901a1542bc7c5c52edd4fde169835d27ed5e361ad8c08af1707c4323531b85a64c6abb8c271064d5d3e35c9770acc70e241d6520fa36e49e490746f58e9e1df2176d2370d42) (q (ReplayFast.packedGroup 6 0x35e4721840f1c89362e6db8d8b035a374ac04c25d04714cc69988da6943b19dc30186632e16109c50e58078b02161416482c50471601633586630db538d670985ab1c69385e21283ac9bfb37f42c48e169a6f34dc69d580397ee171c5f958018a5e0eb2354c6a927595ffe7078e2d05063612bfece0f1c7e0b946d957fb84ba4a2abfcc2171c1d5fde168868b04de085c8fd879d05d5537e00494deafe30fc49de579195e62ba42e38aeeaeab182432056bf81b605340cb81e6a9ef0fe4b3b52e987de4ba2996d0c5221e0a0c78a5245a4a64914b885177a0ca3b4c141906ea1df06fc8c249c3a11e46042a7917c937700ec01c803d1f2e3b8c0cb9064936b22fc1a789868d8f0d441aa8e708b17430cbaa910c8977141436b41898bd217ac04240678092013c0338189265a26fa1e2c049009e4cb20c4c54d00ce06241e289d68313019c27886c7137606244da804f0096406c8bd84bb26b6260c405858a831306249b289d08d8f13c4033818913a2270c371801b0092012c36384ef0cca11ec33b96bf1142477c0ec88d28d8f019c027804d009613c434c86b90d660b044e4899724a614cc436917721de405c40b85ab05ee1b1a4e1c9b500ce012c278858b101a202c93c919126b6494c23d974f0581162e02780490aa2116c22b4189831226d4033804f00920ffc22c43c580d601bc90585210d6e120c277418980ce013c024845709e2116c9d8979080cf13c40c489bf0b16274441689b5009e013400e801b00ce007c0249263276220342a8845b08a6270c42c898326ba26ec2a184cd078a275c92982c09387504493389c913861784bf653b1a4f24abc9ad864d26e9162e31386950dee162c22d882d136a4ec4026801d0036019c00f806d00de2284a7b97f11376133428283c50bd953de450858b08b620b44da804f009a16fc16094f70a0a26ecbf8c47d2fe153de0c489bf00d601bc27889c90a42150c2a289d711a618c40f091c28b17013c0248453091a2284bf693b1138620b44da8049009e114c30583f7031201ac026801d0036019c00f806d00de162c29085ed099a0f122c5c6950c36189c2bc86e3009a492c28294f7058246b432289bb059a0d0415a86a925924eb440187dd0f1223fc05594770b160a2a416c04f00920ffc41657f1875223fa9d8c01f0c561a4c9d884972d195fbe35a96c8831315842ac855f009e012427885370a7a26ec4eb847d03120b04b6484530d62181c4e482a127ba27420c4c6a9003a006c024804b0a7e14f4469818913ae39e431897ef0e0e344c43692db27915fbe0d781ab1fa55fb6303843f0c7d5ea61f283ef08a15e4e2eb96cc8f3f0d4ca12879f05dd575e01e95d689df012c02784ee854f0a9c42b574b8972406ab9bc54503a558260279608ada70ffc1d097568f2b09443ca561f85a2587aad8c15d2b6128363198a0caac30d2c13783631dfb18d477e519b8c6209bc311919aaa335ea464854b18c420d54376541986ba5062a2ec35325715056344936ca7df033c9d59428a41f06a47af4d5ba9260e02197c47d28ba483c197886b0309341e94992451071310e1f183c897c71a943834add8d565d2a387c70f1a0e2f8c6ad8add02ea1a54621927f0c4e5fb437b52838d2a1bda8cbc5790c324a0c99e4ccf90b21bc25f1cbe3199e2b7240cc8190659333e667870f1a0e05d4310834b04de465c9f1d2d110ca1bc220cc2712829104e20c85f108254ef62c0857f0bd94a7eb699728a523187cb634f9bafae216277ecefd1f36193ca584f9b8e0e192477e4d59869659aa621cadd0e1e341c5f183491ab21ee43878c431a0d35663878d0705a6333a6a1c6a72a3132461a5862104de1ee443181750dda193c1964c4397c605d49f74b6d8af209bcb9b4a0f8c9e1bb2506c35b263608ac7cd829e8e1f28346488b6d1a864a9c6218ccf1ab208aca76823f0e1e2f8c50790dc9aa709a418e4a0d941a354c5b68d4329da1c3c5f183390cde55846488217215e283e1a78adc941b2db46a192a7141e2834a7683390676199c33782db0c1209ecb4693bd071200b26aec2d904f24a726a1cc9106ae356c5f191bf10b2464442f930f10c249443448b6d0e1e4a7c3378699253a09d4621948b1aba1adc35a8ccf1a863564167822b0c664a44a1684bb06094a7e64883571ab62f8c8df885923224a7c62193e30e22357294fcc9106ae356c5f191bf10b246445b6870f29065fbc6ae4e039dde06348384d2ba01606b47ad4b6dafee35745f186e725ba356c31097931a562b74bfc83331922380c8df885913062db432f866d2ff52db6bf8929f16d95fee33e92090d321adc6ac8d43199e15ec23e941eaff34b746ad97fb2abe5fe431683ab2d195fee34b97f8af275fdc6ae92dd08121c3c5f18add2d1214d4bc957f99aa6557c3878be3192208841a88217215d380e648870f17c616142bf82211aa6085c70157f78e1e5fbc435927902de1c8c2948d5b07f234ac1ab86fcafdf490c667540b9306464429485270bee194c3834ed9a322260c23e940b24d91c3e648870f16da3b646ae836b199d3b666678ed92fde356abfac47d107d5fbe9b98d430d5a0b3c3448be308fa50fc8df470f999e1c3cbf78d5d06d24b2c621470f859e3b646ad8be3237e217c344942d1ab25fd435386ad1aba1c3c6a157f597c646fc34494fb859e) (ReplayFast.packedGroup 6 0x3fcacb57fbb0323962422d3bd0d7a2112acdc1a92cb1561e0d395589b8b05540a38dc4a51712e402a4e19808e011470c4e3982a638e2706c24125163832739ce732b36397a718ce132b0e38c2bd2caa105da2ac2aacc10326291d3e1a48c54817f02fc6fc8e592ab21d3c33586771b4203a474181c503f6113c0ad84eb2c8b1c442a555599cfa4cd62ae8e829cf715fc2c183ed30011d3e24f8497266a5564b22856b1b3a1d3c0e28e7aaab3182c3019558ac1f16142c18049011e583ab22c497093e4cd401f860b0c06160421c96450ac214048e28450ac1f583c016564581de05a42c285831b420124047802d03f6583e33b8679038206f408b4e1780924b826f9c3370305369e45088bb05da226237ac0890575087e2b19832817f087c72c80bf1c2e37ac6f9857f0b060f841d68581238a02e4305845509be36e437a842d1be11bd6204860b0c0635cc21c960f094a1ce437a8da69be737ac2218df29c2f396470b857f0b060fa423483ac9c2f02e472c803f0c1615fc2c0984307da60ec02791c508aa14dc2a294050bda4c7484a4df78e7602b205fc21f1cb2611c05f8e6b1c2e15fc2c183e9075a10243a181a50afe160c1f48df70759590e0a297a49c2f385c6c24df79b9203dc239874fb08207ea39ac3d12c8502fe2bf85831bda0fa46e48e17075a35cc20480310112034c05787430e721cd40d28741017e0a543a797fb1bc20a6431e8de28e9f1d3c3e080411bee0f4cb228def093e369c3be8db9309237940a782550e596126c098df707a60ebcc0a83b7096e54aab22c3d3008219dc33184f12c8a12bc6f28e331bbe093cb2794331b71611e1d780b90c16116c22945478a72151c0fd583f86961bb299ac6770afe160c33183ad07d612ba10fce59043e4cd4c1f8df10afe160c21683ad00fa02dac1fcd73266212946f85335843e60fc72c80b91cfa611c6e4803f0c1619dc33c8581009e471499a8455094a137c08b58479cb239f46e4983ab08b1574b0158438c0618fac20c57f0b06020403f807902d261041d6583f9cb203bcc1f8e7cb08319dc33183a5095e0584ae98124b07f10b405b583d8c06600c322583185ea578a70bc57f0b060fa470b421f843e3a0a2c6c6870b1951ae0ad946a843f60c472c86770cc6087c6e484af1be2157e2af81bf01ee53ce0b481fa843f60c405c8e590cee18342bf85810b0a160c3318df9037e60ec1f091c51ec60eb429b954b03065014c1e837306ea53cc10f82af2ffe5ff450e8b82b07b183433c8336b07702e4c1cc60b08a560de07781fab06b50cc275583382c206fc9b158319cb2129473e582f8cd619dc025804f09d560b617e8930b0570dccc02582985360aeac13c6030cc61bdac12c0f33047109c05b580b8092602a621c5810b06310ac10c0e903f553ce30685810b0a53cca0281bd055e08fac0fc25905524a2ac0ec08b01ba02b2c0dc44509c95fe60e393aaae93023c9a8422d848e0bdc11650d78d161a245f64f698c06601cc0f4d37b036069c0d48d8892ab255471f90d71ca60bcc2c085851a6e5d24743860d1ed25fe2ac3c2fd1b7d435e2bf8cdb2b0e2ee430e982530420ad43018663235a0d041ab981d18ca32dca2c826f21ad561e6329827183660846738bb904da561c1a082b50b0233842bf8cdb12aa19ac331821723f61e1c3e5967b2e261714c115827858a6082c12c58119c215fc66d89550cd6198c2e285c730471b6467258218b021614c10823f143a306ac10c60d0c060aacc0fcf690c8160762bf8cdb1772085c63255878cc6180c8d68ce71c962ee41a88c64a5d7561c026860d25d6561e33c9586b03736e40d98d8cb01b2af40b98b50b01700ec2c28583012e041c01657f782ee05d452c57498c065d227b4c5810b0a381612e823a9b971dcc0f34dc39b860d4c1a28d1c9b872bd41a38abc9ac336f46e585ab1b8534de11f8e2093af5fdc53849559ac2180c320826512aa05ac18e86791a6e183419b82b50cc6180c8d68d61060e15fc31f82cb0b620fbc9708a27147e249cc0589d69a6f3584c064a1d9c423da472949558cf23584c06860d0c06190419b863f01f20b2433186f9106219ac36b86770afe1604c0d84b1143a25542388e871c0a5e4469b80ab2fee35e24aad8132436013c4aa581b9ac26066301863f0afe160c1f497470759605e29d9432b02b60546f54dc98afe160c6e458159bc216ac6fb578daf1a3a1ab12c6190d0e589493358138b021614ab64e57897213f2703ce570b12381abc6ce210b563982ac3d26f28f155ee7438e590b12383a937c17b02fa49ba51ad3910a5e55ea502cdb32b0e37724d7d78d18e925562c0804b135e28d44aa95730456281470e8dbd097238626b0cd610b021614134823b0c1a5fe616282aa9ed30a5c7164d619ed235847b485810b0a09a411d857f2ff23884707822b30263122bfcc57f19b63da46328e0f042e2ee26b0c57f0b02358465097f917e54c76134866b0cc64c7472158139812085c5c95321afee4c845fc57f7afee34741aa8abcafef0d2c1a48af4ae435164b90950a93af264cbfb89d6b02303c4add9206b01f0fccc015331a66236960cb818d1b495fc613497f0b007099c9de4e058afe1604c018bee9a6f15fc2c08d371a6535d67048d75081e3812c06c60325d9602e1a8834b18e9390e30186449b6f))))) (q (q (q (ReplayFast.packedGroup 6 0x23dc1768d9b11f91cbe39791aa91a3236450193f902de3cec93193dd1f12366c46882ed069612d446648d194062344a2b89949b371ba471b8275253a199c29a8d9a9f1323649fc816f08f6280c93192531e761a0c9b68f891f4e0bb4a8c88969f4f0b04ba189b89f130334039803b007e01dc13a94790676495c33384b106ea14842a281d49eff0f1c2f64f3b9c6e278c46c88b9123202ac01c803d12fe085c77148d991b2281e7518a1a91b323647518a0691b33a8c46c4dbb8d3600ec01f86812822217c42c881713061b0427884b108f64d6a46ccf3b1c6e01d403b89dd11b217b44888039002e00547bf8a210d2a1be44598357015627040c38dba9eff280c34d8073002e1a04a08885f102e1b0495984f113ea120c35c83c72e864efa79dc5c511b300fc01e85a5143638dc4ee88d92ede288246cd41110b246441628a0313420bb4a2b89c124ae236271bc039007e5b9a6cdc073007600fc03b8f7e940738dc50186951e75280e71b8a031b3627bc7c48f3b9e7628f27c4c073007600fc03b95170a663dfe25694fd0965366e71b8925140628e403980751efe28f44d6898f063a0c2c6cd4f7f9c6e3cee4c78e37140628e47518a250d0624944d682cf06165d6a751c03d007e1a5c739c6250b4d280e71b89ad1ce627bc71b803d238228942bc803f0076569450186ad08fa4d9c51e8619118a507c4c74e739c6e00fc01d95a514064d7493f8863100226b4356847d118a263c16797f3147a1a4c5128e6f8af24c32734c2172a3d20ce23e8833281938d6039803b007e01dc32f8e349c6f38dc734866d0e2139a6a0191fd00e600ec01f807709624dcc2904e6789721f1271bc03b007e1c448cc865f0cda385e70b8559096138d633686b70a4212c2718c7130bfe5f9a715c61f271938a60d98fe49c4f19ec2594e17807600fc703c65f0cda12ca6fec275002e00540c0929c9be3199c2584deba0463cec7ef4de98a4e14a423e83f913b112a625485269bc705d40b988d09b8f02ac6ddc1751d8536a67518f89031a3dfa6d1c1531f4d36864e086931399367e34095329b3b26a44c3830b146d366e01c803d0d26289446282171b2b02ac76b482b8af220ac3c291fa9b2751641a197329b2302ac4624d8f807600fc28084ac8d271a4cac14d8d87c2598a6c4c2831fd935b601880412b010ade14c82b69ac30f748ed4cdd834e051c71b4c43a60a079a4c0d64915e1142654e8a8b059e19fc34b86910d2a2ad455c8abb06165d6c530405d8d56142202dc65f00b61c4455e405b80b61a4455c405b80ba2ac434a8abb151619fc4c08a4926da2984557967300b526060fa853f08da53fc24c857480bb140402e81f50a761f56236857480bb1a6c34a8abb0cc619849f28537058258cc3188aaf24c61c1202dd1bb0fed003e02d800f29e25954213805d001e016cb2a842701a2481c00d8df1007202fc1c986770cc612ac1f7816925c108c617b95e280bb38a406b8d9c80b7003c02d80bf0726182c3018433291a399c06c8d9c80b701746f8800f0072034405f83930cee180c33184b102d2159c0fd960f00b60b2431f83f3302101766f8800f01a257e4aae405bab26364c06c8e26801f36146cd8981001e03740698d931ada378c068805902c207ec0e28e2a80b302fc1c986770cc612c2007cd6d19ba003cc0383771b72378417e8de8801f33746c280d31ada003cc0f83771b19003e66e8d610c7a2604ab98c431ada016402e805b017e36241bb8def1bc260546f5838509720ed4aff87d5001e08c26c4ccdd1ada0ddc6dc4cdd9ac226046c498070cd618f433186dd2ae6310ca5795710afe160466b8cdd1992381c7394d89b00e36246e782f71c413626c038e309ac3371c6c249819b0a037c4c08e6a934b07140fd49819302361406e80d31b26111c71549819be236140698981088a36824c0c377130218f4c038d61134a36246cf8d990b5636424d2d8070afe00f401d89a51c0e38d44b883751b51269601d803d1c3e368c71d82f712b1260631e83ef0afe1604c038377134a362401e803b1432268c4bc8da3017e0e4c2c48dfd13020bdc6dd4d8982d20fbc70b49a5817e15fc2c08d891b3e36446ca82f7134a33544d1858925f2097c6c74df19ada37e26cdcd851ada366c6e3856b0aca37c26e3c0df1cd5366e33586771b3614dc2744d9b9b0a35b46cd8e691cde51ec6dc85691b8d39be6f785691cdd51ee2a680dd01a635b402c805d017e51ec6c68de31bd618f4c0f8385097260541da87cd0fe613e2a3dc5691cf939a66c280df1ada37b4733855d1cd1366e6c280d301be310c6cd844f1cd136be0b081fa9b030584ad74d6d9b5e036cac580d51ada111c6c04e7b86422a726d7c0d51b5e3682703c0bf0726381c2d58dfc865f1a9c169832e9b5f5d246d74e59870a0ec23c0c781025536be0708e2c817f396405f84971cf936b697d874d29bd36ae07081ec9afb036c98c947b2bcd35ee1e792c4908b0f4c96240bf817e39642bf85831cfa3724bfd83ed075a1294204842d308e099c6d58d7b108a36bc0cb8d7c9b57396473e8dc92ff60fb42bf80bf03b637fc2c18dab1cf617146d658479cb239f46e48e429b5b2b642c68ade9af735ec0cb8dacb0834744ac7583b834a4e8aa6fd4df015d60ce39492fb2bcd60660d2952aabcf0634af358018316) (ReplayFast.packedGroup 6 0x5d344ac48d98d4e48ea410d1bf1c8246aa3f4c6872705016e02d803b007e1fa4ad288e110421a4c4fa936513ba0fe4349805b140649ec31888d91431238602d803f103e268246fc2252495233601f88cc904300fc02d87e91042233640f8a2090431fa4410805b007e207c48848218fd2280c31088df10d620846ac834b27c5208641088cd00b60b14bc985d7055e111432348df80b600fc95791bf103e25c244bc0432c85208602d8019007e182413a96cf13811fa63f48821112d236e35885d70dad208602d8a03007600fcad288210dc214bc298866d24ce27fc4f383f924f618c451785d72739225e3f488db140600fc02d803b2b4a266c93389a926ca266444b83f908fa49ec31889a30c4e23dcaa4845b0751236e01f805b0076569450188db13e2499c508936513b60fe493d863111b2282246dc073002e00fc02d803b2b4a04f446d886b10e249e4392926711be016c9b2803f0076569447088a526ba22a2470c03f00b600ecad28de902de1a4401c817511c212c42788553120b06340c58eaa91c311ec33d935b28f226ca46fc03f00b600ecad289ff24f211f429388bf02de05d40b989cd11c209d492b833b019a0dd40e748db919a016cbc985d7058a20c4323844500a523662eb976e8fdb1a1c9ba47e990b2016c501803b007e1fa435387ed0dc211ec9ea48d5a7aa21623f6c7e910b246443f688cd80e601c403a80772402280c91b945724a6236c4e2888384ea0aca3f6c7e900e6005c01f805b0076569409e86910d62175c3f684f10dad1fb601c803f2dce1fb402d803f007656944f88a0310c61c9442c91911306515c2a98de911aa076c0b797888fdb016cbc983af14061a9c3f6885e8fd3016c01f803b2b4a21644c1803913365b9c9ae899889830d4c44142fb830e05d4817405b91be241402d93050d2e2364510821705f622fc0558073007200f403a831d1b3a3b5a02dc9050d2e237c46c82fb098200e401e890b06b21fa402d89c11cd2257a3f4c8df05f601cc038807500ee1fa4a8c8e708fd31fa450182ed0982005c4858015030e237c48282fb0c4619fc4b5885923ca542c1b2968f119925ae8df86ed0696257a485c9050cce130403980751bfa0c74a5a490591b21fa44b589870d0a23644b587e9130e130448289ff08fa280c485869b00e601d44d48d9d063a59b4167884b1c7a20f24b5c90b0fd20bec6dd8a02921713042e292fc920b00ec01f84830a0212c246fca030fd2236448f82c509823a8c03a807727be11b4482864727ca17b246cd51709811fa617d84c1140600ec01f87e90a6228dc45c83f90c3e23644fd84830a024f9429b84b11456197c33f857b0c6213949ba83af10c22164928882913065c441359679044a0acc46f48d98d4a11f49ed88d18d0e281a3f4ca0709821fa4a8b8a368fd30bec2608d8f13f61cce343936c85f7130417d873313c50bee26082fb0e663a8c4ee42fb89820bec399c52f26650bee341857914061a6c46884f10a020bec42c95171202279c30e86ea85f7276450191910fd211f495f87090e660bec4cc48d18d0600ec01f84ad0a62279c9ef86190dd62764430848324a212c49f285370cbe2784bec84e4898338dc46c84c111a21714480890b13ce5ebc10b8964921738dc26088d911a224042e289db1e761a0c501869b007600fc34a890b096213c436088511c2251644b2490b8d3611ec24193d513b2212495948d19c6e130479d88d913322594bb789e7059e0c2c341975b1201214e18582cf05d520fe021937e8b1f085cbd744c180e601dc46c8f3b098220fc29084f10c361a0c501869b10a61b044288e110b1e242c10b896a90a717142e3945b141120fe3418a03007600fc41f937527be21644f89191090612c432f885314124a4cb8a899c90a701cc00b83c72ef64efa41fca03007600fc5088695096219ec4ce82ed1f4e26f2260cd9b11a20fe446c8f3b0d06280c34d8587007600fc03a80771fca4e3426085c5277a17b441f88530d821b0c278899509621a546ce49959406120c4dc485394063cec34d88d900e600ec00b8019007e01dc428884b1092214c708927927aa1c94a2c852908f64c1425884f10a42154c35c81ab132a1b8c9974995ae86238241fd35d273e4aca260d38d1b36280c46c8f3b11a21a0c34d8579005e4c349ad93d5100249fc405884925b620fc43892531f1249f427992bf29564acc362855109820bec1e785cd132a0b4496b4f8991b2161c7c4530d94063cec34d88d90b0e11ec23e927d27f24c349298f88a61b21bc4368e11102e4c329fccf3b11b2161c2e38f88a71b366c50188d91e76234434d85870e1221bc436886b1c22205c93c935b26ba11ec98685c50b8e49f47c4530d8d0600ec01f94590d8213c425893058d2a261a93eca0328b626e64dc82ed13353f967f2827511a2280c1fc88d91e761a0c34d858700e600ec01f807710da21ac40b927926b614a423d816f253a199c25884f10a421b042e285c728b63e227f2cd9b11a2280c46c8f3b0d061a6c2c38073007600fc03b92531f123e9c333867b096213c4290945b0b8a1b044288e1128b254fc4c34fa784ea005c00a8fa725393e2603a80770bda5dbc5174d9b9e76234400b8015123e3e2447e8d9b1f4f4b2c0c04f8994060bb447b4d9b84ea49f2468c8d927f205bc4688f3b1406)) (q (ReplayFast.packedGroup 6 0x25d60aa81530d8925c67b79217203525ae1f683ab0bd92596ba3846907fe160c2c080bf2be20e4c22994f12dcd257e00a974713aa099c23483ff1f261144b1980eb07ce483433186770cd64ef42888f9909d1256608695292755254e2268614929b064cacc4949899e50224a3c0e92c0525160ae8139027e1384088493b8c52492c2c086051f7e5524be183ff2a6924de2ed8640811f023caf74933802a47ba495c01519f524964be8520923f00c4c194919834e04b248acef31e2e1afc78743b18e8e1f4c05e800d076124460a782e506250e6e1c283cd073524061ea803701c6054c39448fd82565af41b748f789061acc73148f1802a07dc97048eb8d2212ba470c0db2bcd237e18a95a30261234614d829921c923367a78f49052e3d72462c487030112ee359869109751036167830b081922fe7d781971df522e60128029030d22ce0a58149225122a601a9484914b052c096489d8f724b4493f8865255214aa447c2750555222600a808525ce099c36c4799802a03e48f592e70db116c631285e12c99130600a804b265501de26994c300520f2203ac2f52b1d01ce8ac8f03081e4542038d6a106fd016e01b840f07aa4eca01fcd8725fe4c6a01ec78900772184378403984da0d24b5887a3263500be309843680330d6ca284017aa16085c8f28798802b00e400a85b10c5200fc40f8017005e016c0398071003201d403b8237249647f44a98a3d124a289c4f784c1146500e600b807300ea0c7401d803f00724664388865f0cda385c71a40399d4600bc0398071007200f403a8077147226b449288c5144e38dc18582171b2a27ba00bc07500e600bc4c7888f063a25fc4ac805b003208dc49580171112493c9b98979027a08ac44e89710c4a5b7a44ec07500ee161c2e385ed1fea25d417a90e8911f00bc8fe898e898309b431984c09113197c0178711131d005600a954090fb43ec776828921451bf616885a28d2709c4506440d8d16512200ac01523fa103200ac341081a4b7403980710072005c00a807500ee4d940c386931ce2257c4788dc712c91a4e00b840d25ba00540c395171c6a4d9437e8693081a1ba401c803d1b4226cc47e821701563adcb718de28d271a4c168887d11121e944ee488990fa0b4401e81750f4a240410b902e90fb016c138826f11d51e960ba97ab06591bf6206936525ba1a4c45988b9114a22742bc868b05a2168c9b988a88b471a7c9d6440d805e10349b289ee881b00bc4c78693144a00e401e8925042e364477142fb8c4e1902175c191206d0a1e1728eee805f0bac37e802f130e0a1c10b8ea314410a1e01782eb117e01cc038803b007200f47cb8ee31376064481790c32bea4312017c02f0dfa0bec1758039081a0a1c1418efb06ae168c10b8da106c63c1a2d1c2fb0c6a23844af42878dfa00bc20682fb04da00e401e8ee321660a1c1ab85a312be0d8c85f45a3807a42cc1ab869305f618d43d288b3113a168c1b182d1248e20ac34686990f311e961ab8039007a3b8c01d8f97002e00540c88187205d168e17d889d2e4a22e2206c039007a4d32017c02f06825504175802f136a1bf2017c2fb0dfa09b4175840d005e233451085a30f4a28ba415c2d129651e961758a370d36261c31a89a91b3a0da416787a4805f0bac206898710fa0bec37e826d007600e4017803d042e47ec3c387cb235651641ec882b21463e5c771837106ea42b485f89bb20ca053c12a836d2f0120ae01e90b2881b550417d86350dfa09b434982eb06ae10344b88da106c6542c16887b7296648ac34d86a3053e286c46f8a18881b0bec31a86fd04da0d5c01c803d007e187447b88d11112085c4158ee3081a4302444c2fb04da18d4447895f11125ac247bc05b0032005437e82fb0c6a09b4313835704fa1b8c47b888f23ae257a47bc61d007200f401f82171056428c70783f72a6a10da468c2fb04da18d44b289b323f622261b192470f091bf617586fd2a82247a37ec2eb123e189c1a082fb0c6a23c41ab88fd06c609c416891af29661edc34d86a324562464916891485f7016c49582eb129a1a4c4a282fb042e23aa17dc05b05d62534475805b007200f417d86fd126e547c44442fb80b601cc0388017002a00f403a807706ae24cc17d8e5c8b4b0d8c2d246c7a4ba4dd2260c3510c3e15e410b84c1235646fc430878912d620a2260c7cb10be46fa175cea311a20bac02d803b007e130449588eb128a0d448df88611c2251642e2938312765694a2d89492e26251a260c6c7122223c4260933d10b2464494c88f68d8f1b1c4ca91bf10b2464494c89a08d8f01cc038807500ee1b1c136863505d601cc038807500ee4cf48cb88611c222664055840d235639c24ccd33d10b2464494c88610f120bac136861f0522085c4ac496b881a0a42468c6870d122652175c2eb1c6e24022d2c2711df90bae4b5807500b6006411b86e9007a00fc175924b103e16c4314893712ca27744f08369042e08ac84c42eb80b600f401f88d1133626648df82cf06160d4442f88590f36205c8c882eb2cda4a6410b85c50b4a25124cdc039007e5b9c4f1496b92d626641a8862100b638dc4f19719126d2666310805b00e601c403a8077125625fc31a86c72c31234634088d0932b3a8c4b8496b8dd216c431489988b47189401e803f0b45242e1678e6e91c3) (q (ReplayFast.packedGroup 6 0xd5c4408341030a21e432d81750651061637c834106ae21e44408175030923d63138c4b0a665ca469a8aeb08b60ea45f848a390e251d445188b190c61c2438592430c9217bc3758ce2914721c443188a3116223bc384870b0c9217bc375889491df21c4a3748b190e2490a451c871248621c4385887110c617bc45194630e11228e438929319bd22568e38cca910329b454b950b157121ee1608175152a542c53548799a1e31c4a2c8bc48cab1ac42eb8fbf06e24bda254cc71178a1714a2c8d0e830b12a41958655030921de313863e90eb189c32247db88de55923ecd1d12bbd1e7e34a84b08f1716d4901403d8c3e0d5401e91b0882702ac3ee878928c2104a3c3d35d02ea59923b7c1f303de02123b6cbdf04de4d9c3d28d288b23188c3c487dd0156479a1c8c125064b009c10d42e98056344c1c841a185d20d0401a8033064a06844c2891d0b22269c167876d143e164c34591188edb247443d8031006a2f0c2f08625147620c44d3894b04da0a44beb87848b2318743118a1f2a0227920d0c03500661e1c0d08621110223bc34488f5059e1e7a0d0c1a10b2200d4019876d0d121dbc376885f0f36225416782ee8edf1a240188035006e00cc9db886110be1f743cd82ef0cb61954a3b93db10f22f0c4f6476d90ee2f0c2f08625131a20c44ab89291f361bc22c8d501034300c401a8033121e22c44b791bf0d12218442f88630f121e6c3b8829105de0684136894302de0b34a3c43258b220ba41a08325139624748fe8a3b0c625d344d343258eda220447d8875006a00dcb12890f064a2f0c4914325864a18c48f188f4864b00c401985f30de2216443191fd23221dc44919293064a06823b6c76d0bf209bc8fe89d30d46497a3b6c621006200d479542e986ae4d9c34686e3068200dc05f8031006a00cc3b689b11136257447d83f90fb6188c3cd94770fb2260c96489b70d66120c84a867d060e0b34174476d806200dc019876f0eda258c47781750c4606849dd94768edf00c401a8037114622041fc862304de0a443c584168edb00c4019876f0eda05d40d0476f85a200d4019879b0ede0bba4efc6af0db525de7598f0f09723c2a489c2db080d23c62f095b4916b1a249c1450d8c4a14dc2368dfb20fa178c478850d1b1d1dae2e297468c5f396436a83828b23164445a4593806a00dc34585928b231644489834f12ed164601880330c5e17cc2f88591058205d40d0876b130647948fa479d8cb60cb22c8c62f12261644516861d23e2285a3b7c64f0c9a00c4019817503424b043b5462f8ede193401880370c5e277c1fc8417278e1f62317c67f0b2228b431785330f3a285c34589768f3b00c401b803307563c247e0968d0046009cbd992068edf16445168031006a00dc019879d03421dbc70887dd0b2651dc50b89df0a660eac7848fc120a6484c03c934e8f3b05bc0ba82c10b2228b4018803500660d5c19c833b059a25dc489826b05de1e7414847878c324cf47208f488b2300c401b8f3b0b22277c30f8f168b23244c3108f3b006200d401b974713aa171415a828b0f0e1e243e588610b221bb450b86812a0228a27c4c031006e187ca3b4f49806a00dc34385929e7722d41aa89129e5700f41484f1787f21bc493584169dfb040c0da81789c4703741228e233039005600a92e89daf00549754eb7802a49ba751c0152639062600a81889cc70054b044e5d802a5e2a5e1c0151785167e00a859e9cb30054a9e4e3d802a4b6271bc0152f4538d600a94429c2f0054bba4dfd802a5b820f8c01503e137a600a93109bc700549804dc7802a4b9a6ddc01523d536b600a95509b4300549f54d9d802a4fa26cdc0152b95365600a933a858700541614d93802a4cfa1c7c015071d147e00a851e9b23005497c4827802a209a42ac01510a9363e00a92e09af700548c94407802a101a201c0150805344e00a92a099f7005490a4cdd802a4832016c0150059021600a808499671b9c0c14c1782964a2a56ec635142128f677d8283216528e660b836906c632ca51bc6772ee602fa247c48f10911a0e30c868324ce5c5494b4a33826a075a517d3710a4d28ae33b866d0ce61994ba24a27802a0fbc96a4a25a6aa06e40d88fe694430524095446387b6118a2a0c1a50a8126d602389b4924b05a44924a1b81b636b250cc10319b91cd6023873494231a946894a0d8d125d6a4edc6ad13b5271630889c4941309bc6c94a078c4260fa501c15b2c0527fe0ad984493f70d6c56e400d828a00324a6c0ff129927d61e68e5880ef0f9403b49f1848658324f7c0d52c751226244975693cf1224b6949e381a65f024bcc48312f12786021901a93bb06f4aab49db88fa4e524ecc6a5279127361ff96d8938b18249d749c186ca463a4dec4b7299d26ee35c952e92e70d249fb47c78d164672247c6852a19121601b848e8237199424240af802a0fcc13392f880b709444b9400d81fa046a002c40f0f8e1ce40578005001a016a4dcc1070e4126d60718d7a93670ce419d86670c1246b24d6d09122d606c47b749a986aa0d4454d49a39f364dd220cc1710831268680c8f6d035a423a4ced01903663db24cdc1a91e5526660bb94530e25265635c96c8931f01a400d920691d7120c28288ea930f181c22942b7848a4e4c15b497f8cbe19942754979809e012c28286b309d5) (ReplayFast.packedGroup 6 0xb0431886a30c4e20c43b6936509764a4c436886b24f2206c6768c6711de33a240dc3f90a4a11f45de8cf918d22ac4b3b8c1e8cab47f43b6953706ae196c9b289e107f2206c940865493c332a41678c6680cf54dc1ab84a905821db42e280670cb647f440d9365252621bc4358e1124f2278429283f919da516463349e1a6b62eea40dccb7059e31d2033c5c52a6e0d5c25482c10eda0d04346806713c2206c36d830717822f349678c550f8e32ba5e6cbfd0f8e308a5e0cba9259e2e1a40dc4a913c21714a9b835705821db41a086af26ca206c949886f1c22494441c8bc1179a51645d48d87170d2f365fe822b18a92f066578d8718452786033950f0c4e5ca416282950bd217aca9b84a90eda0684b9f804929e203b449981890702050c6f18445088e42ec8aa90ff223e3c144f09161049a03745d8c3d123b5019ea9b835700ce17a428d8d8f2a6e0d5c033851b03122e3631387fc903715ec65b8bc918ea33d43558bb08edb47f4a9b83570c4e1db45c6883110362f245cfcbb906b62e4a40dc6270eda1eec5cf47df86c60d7c5c2476da6ca54dc1a0862709521db43ef826f06c60d7c5e084bb1062303c6068bfb103629d25e0c36506be0d8c13785e1178230546098c0d14ea15ec318861d0c012f0616297292e7e111422388f7019a291c59a8b37163e206e16887868fbf1db4a9b835709520b04318857b26ca189c5e68c55153a32a41fc86230fbe12ec5e08cab04da4ed23efc623015617142f08caf28b259dc40d8c0b0fbe4a7a5e6c76d2a6e0d5c25482c10d4615ec9b283410c4e0dac1b48bc10b8a17845ec847d179a33b4633868b28b20b3cb514bd98bc217148fe8bd9183e258c6119095059e0c1c3e34bd9858a5ca4b9f8445088e23dc0668b46979b0fe4318927a978354dc1ab93650c4e12ec4188c1f183a1fdc23e8623015648d422d88768edb4d948fe953706ae0d0431384a90eda33d41608c75196e0fe4311857b0d560b3c5d884bb10623404615935d04da49025d8c5c50bc234443e3868b060e4eb484a8d008edb09bc9b291fd2a6e0d5c1a0862709522ec46608c65155a33841fc862305a205d43c395850eda306c24186b30976141416297292e7e111cc0d4bb184de47f4169835b176212ec4188c41150e1e1c61a4bb186b609bc8fe85c50bc22ec44b18a87186a312410b94591f8646c25d8c35d05a647f416297292e7e111422388f7019a2d9c52c878716b92e369b285e90bc247f4a9b835709521fac2bc8b9f124e2fcc5ea8ba717922ee4168868b06ba1aac1ad93ad16122e4c5c68bde973f2ec4a9b835709522e7c47f8ba908fa0dac1b48bbd15fa2e1c5c6d095058a2e325cfc47d173d2ec69b284a917620d8c1af8bb3172a2eac5c286a305a24d6cbb788010bc239bc3f54bb1a6ca54dc1ab84a905822eec351863124ee4d6a5cfc4a906c60d7c1b28bad15f623e45c284bb212a0b142f48b8d818a24ca3ced1b724f205d4b3485270bfe1e72580cd8714d52596239938492bf257c4b2963294d30d144154a2d83de07cc0c44a29a15e444c1728faa943f0d940bb8d0c8fd72ec45168bc10fd62fbc1af8a290fd62fbc50f8a68945329a45148bec945b28b45f68bcd0fd62fbc5d88be102de2e7c16790d72a8e2f6484a84bb1602243c436930f0bae22c45f44b018fd62fbc1b4836b171a2c04953837124ad2f863f58bef0d4e50dc5cf4a2d979a28b45d84bcd97621fac5f78beb05da2f045e6954317d92f365d887eb17de1a04aa38bd9173e29a4a12835310be4aac40b92532cda5b6c5f44a3b867e40422b8c53b0ae114760fc81f71476062428e856b1cb128ee0fc81f71b5a062423b9552945f11e423b89330dbe18f41c04a2daa6e0d5c5e08a690fd62fbc1af8a1e8fd74dcc3f58bd8942f404ca4990888fd746643f5853d17c11fae5d88a17171a46648fe8beb09e61524580940d0fd649e49ae97351799285e8cc854917622c041b391990a7a4dcc5808bb117b204a450b908729264042195c27106c60caa514c175069a46d41af8bb0943f05d49b28bcd07f214a493f8184895719f42558393017d285e5f081e114d127b61a78bc893a70794ad549b785b605ec19c49b18c665bf24d7c30b0d421b12163c46f058e03244d3c9870c8925d630f950726b925be28285010e1d258e4d7835f06d22ff24aec0db031a28624abc0fd2b311ece0ba82d1068a59a43d996c092870b6c71a493f8aaa0634b63492981c61b143608975127d17d62fb85f52789248e55a834b15cd1cfeaf4840f0e7d24769e881848c9319243298a2e921f0614384870b24fe51a247dc2531ac11e0612294d90e8a02ec004800b0f0123d60e1968091df11f473748b18d4e1acc2829095090612ec18385c50602049c386489584da1cc20c2d46511de22c40c288710e12490c352889491df061443892932486337a458c18510e251d445841858c4e0614941487982ea21e2451c175239121ee7828289217506160c28655114521e643887b92365195643892930f7254dc1a0835709520b0443d91b2895354dc3138654830b228c438947525261ee440d88ef0d2a1be41a083571102061443c88f519fa5c04254945a91eb462c0ba832a90f3312c16091af1939061637c83570682189c9498295058a20c42e281852e3e23d4160887b0653196c19441858df2)))) (q (q (ReplayFast.packedGroup 6 0x69c793478185321e02008c011198e069c7964011a04e331c7a04009a64e0024008873e9e2336542754f09a2fa3c4c2079172947b093412890a2800b0f54002487d90fa4d3451e42eb85d63bb277cc26719b93bc62fa96fa9dc30e840164edd8d4e186434394409db704a47f94ed7a49a50f2754c53522953a2609e81ce85d30ba40164e7186ba2ab2720ce4106c20d7453a4e4194860d6c52348a191420d2c4614a0f8a7a4662193c34b04de18845078326945f1ab423e940e8b3f1a3c2cf499987f2266242aca2f08ee11e442a893305920e02714ced7254936b60bb832e9b13059c07b892a9a8747948c882d306be350a6b0c6212ac134d6a1892989a63120c28184b09a27041ca4740158092005208fc14901fa0b8c08f4d11840a086a687c3db2ab134360a8815502ae3e1a67cc60f08a5338eb0287490765027604b809d055d338601994c48003010cb1580bd00021c7266fc4252ca907a60aa81e88b37166c10e413b821a04ea494c5511252154a663c1a91c51083633e820d0c291ece13782d102ea0cb43dc927f0f6532de13782d1195705d419692c31f6132767c09023032e3afa40dd0831f6e062c82547df8fbe206a643c20b047531ee1ad8aac98bf1abc5f7871698af049c73c81a7035a3cd21c6c38d00520f22625d01b05fa43c2620d01b05ea44c261ac17315b930566c48ffa982758b42584c0f8d4e1a8c3528cc6981b153c82a4bcd85a22f3240dc81b17912fee0c8818d1f152fce0f7816c97e303ac0424befa3fa152a44bc191112d2fb65f58a4f02ea2d225f5c17702e62aca5f4d075225a153c8934be18b36543a5eccea91de20b947704bcf9e2241640c88fc68f0f09bc3c342dd81d203ac1c0420d841a09f401082dc979b0b3c6564bc1809a09740424ba19f96062c8484b9f819a4e6202ec2cf00b9016e0a9805a90f305d41a2966710f1088e111950f06321b7a103c2070441005e1688343002d2e662e284ba970f1a94a2a4b1d81d60dfa43dcfb922723c140ce887a92e706f41bf487b9f7244e485d887b12e52b0e9468fb88f7f1efc8bf49e1838a261a4c9c3690fed25ee5d3836b15f125ce1738a5c92db0a242c487ea8cbb1acc32e49699df24d34887496795fa05cc530492d819a014a300c3490c01242635996f30dad240e4818bfb06da2c7a481c36906d62c2a40dcb8706d22ea23efc7df173d1ec601b803500623b723b6c76d1a16334c1ad8c468edb1db4610836919591db61b1835f18211cbe2058cb706da2cca2c3cc2b161e0dac60544a986be2c72205c36306b60d845a142ff82ea4772062c25704460afc15540678d4e0bfa01cc4a92a6e0d043b6806710364d9c01c80c523fa1cbc2c38bcf17aa4a4c25480c526ce54dc1a0876d00ce206c01c872f0b0e298c205886a8e5f47f41a08b9918f6315c64087b12cd50316033890304de1cbc01c881b0eda54dc1a084a90d1a47f406286db0d66259c4848a9518be24b4643496784de319454d8c8d125b0b4c3c340c58e5e545ca9b862709520dc44968967018a19024b3c96d101124b64bd8808818b54dc1b8831b060e47f4481872f1036019c3b68341095224246328993153625cc4fd81891662031460449098c624a4c137861b0af246f443749038e5e54dc31388f310121cbc01c8b9509522e84355953714ba019c3b683410d1a1b6c3578ba70c621c1c3ce886a8e5f54dc1a0876d00ce206c01c85870d160b442bc862709521cbc535888714be1aac9d68a6510124252397c76d0e5e019a404c7bb06e21ff4499472f87f2587c0ba94128b0f0b44b90950b0b8a1edc3da86df1c221e6c183872e881746dcb0f40398c4e54dc01c957f25d900e6313953726ce5c2c918881b0b0e125c24d876d0d7a12a40d0840b1062190497b91ff05920dd4359822300721a4c40490bd213242947ca90b51db60f6412a804502a60a1c06d91a5258e0bdc0d294091fd50a1e0cb82871db51a4e838906305ca3e2a01cc62708161904164887708de1eec4b3840b0c4e190443b846f10621eec033851b05920ad46c78e7111e6256c01c892c8817189c3dd840b08de1a4c033890305a6146c4ad8188920717142f589030a3617ac03395370682062473888f304de42543c389688d27171440d80670eda5c8428d81890d2647f44934903a6ce206c033876d12ce5c84481890892cf4d9c4b389098a360212349c0670eda425428d81891212221c23e81751239102e40d86272a6e4d9cb8592310936019c3b684a92e52191415a837523fa421c2c3950f0b8a0d044f08fbd081642dc88d8eff05ca065c5398a950d262a22205c5872a1e42fc8918f0705ca065c2058a5d1536466c54a49e1a4b22a34b908a62805300a401582dc91df56ecae98186914756dc00d95ea903754dc918881b0bc24df42f095dd06e2125c36f481b9036228c8fe8ae8914747f43f580670eda228c3dc927f103648c4b3785331a65206e254876d00ce1fac40d88a30f7249fc47793652cde34c2477c7b11145180613786230c01206e1378ae3152615ec31893652a162b0c3db86232379202640485891d1120267dd82e5224119562c483d91011019e03385e126fa54dc9188627092e4bb436f4067aa6e0d5c25482c10af6019c8fe8655103632dc6888c7526ca12ec355868b19ea4eb4680481b80ce1954a9b83570952) (q (ReplayFast.packedGroup 6 0x60da4acc14d1eed12260e38958880b101424442b7808a0ada3ccc3ef0f31296e0198a5a923f036c48f48fb81ca23ea6fec6b91bf9394678a82832189376e72881ab1bb54b9e1b683650b0d4b869418182a5b35dac9a752d783ae5a54086802ca5ab4d9405b52c194da29841768a5ea553040cc1852a18cbe5bc294fcf131f923db480c87d9106d4a5e8808ffd05ea43da946c60b08a94a2e26684d503ad4a0e3739446a5031b9c1998eb70cf946be41b87570ee641c2878c2991dc91cee06f873a8ceb19d433c91268f03406c7e591311ede45ac88790f1028a0bd43c04ce5a35e3db2628d5cd0712381a51cca3918a2346c1ad8ce498a328e46284da79b4e231a93ec14d023949de9f3929ca4df0ffc4c38432a4d759047c750d386b2357486948678066219a92ec9b7024949660119206a49b4f9c19d5247a6ae4242921d08f1e26063482d524181b203947a951f98a5e15ca8ebc0dd01be442245fc8bf20f524168fc890523ae3e1284dc24d048e426a75dc19b03323aaa008c01120b93a8675d818d03163a8291dd05b1f920644789522d807214d2912c3ef086948861328e9c9a5734ac83d5217a9b64d3a90acd8d0716114a906cffd035e4402900c0d501b63a628fac1971dd9422616c802ca0ff59041c04f199e3241fa7e2d0891e1a065c7e25069a0ea3f9c17b9068a3df062c0cc9040a3d705140a79004a3a32cbc57c834b1641364e8e891109b17198c33c86771b2534de69b8d8aa3cf21f452051e38322064c77d51d7832e3b0a8e8d0d10b56441a8e4d09b1f3a43ac86d8ff705ca0c4a3c0c0d70f0146d617e82f7224546ce8088ff705e640128d7c7431e2526764ce905aa33b423c8a5818f20b5466e0128ab6a327464c8148fe7036a421a8cbc4a1224d464e8c99051035e3f5a8c9c1ab2781463e037806b0a410a9e22682a6a31714840b58380a2ff06a47b050d784a24b1a865d7e122213dee94e83589cf3098c9e6488981d6222200cca431492291c52b80191489315e812906e93373dec62b899b1cf13a9e753908e91a33f24847818b20b523362ef80849143234446688a121f940967d1818b206d3f4e7e98a410c42295a7f1d3e7083d3f4e52a8a4f149a367c52b4f7dace232640c0840721ad3c6677f81971f653b460a48f7c805f18240174ec19da23b0477b818d207d3b060c78ec09dd73bac8364e979d2e3c62775ceeb032e3e82174c4031dc20ba279ad55f136e3cd27c1c27b0059228614e90ca910f22844434f7d85ee1e02794c0431e513dee62b8fd29d6b00ac11d4ea79fc63e0c0c68ea69d3b05ac18e4da9949229141a38a56905f20bc6d48e9d1d6a3dea75dcebb032e3df26d2c34506a632d26b8c08329b935be9988d731b4a35bc0c58d709d83066c7604ed1a0f23b440ca9024a2a32a4456f83471565234646888cca2533d8cc1c4f8fa2a244a47c75151ad5a066c0cc8ea6a2535aac76850f3831643ca893c16527153a5e0cb8e96a24357640eb4205840a088288dc40708a5434e16d802c9fff3ffc88982fd21a5446657e8347160d43ce8389225263143a60af95d8a1cb0534c004f47808e01140208f469d9f096c6434e959d2a3b3a794c0471e514366120823d1f353a560708e949d9f3a5407280dd1d9d3a7e019803500623a7a86bc09708a9433e1f29360a16b0ffc2294a378cc628da663ccc72169389e3338e26a18f1824bf150c1811a372a810c1b520413c8e0218f22a17b115422b8405079142de0a3971b03cd428691093092bbd081e10382210b0a19f2118c103046141ae126825521413c8e02280411e453e2e026825901093d9e5128f61210e06b48084f3d9f1613aa78ec27304353ba606f80d31ecd368e6868da29d8f06d403a4e2d9c5e38b433e473b8ea21cecaf94bf180922fc26f5c04d010908b60ff822c998f331c6f581b1035e3c7260dc4a918353a5674a80db01c63ba274acec701be41aa747ce951e7a037c06c8e8e9e7b3b3c0698f3c9d2b036c07180d51d2942d68148f4303663f9a853c3f30a4141566078706824309440905013a0aa42240d3901282a305340a84121829e048418b50a5884a545284fc04f07c20212838c14d03cd3ca60208f28a0cb03f40974c178086305a7f0c15d2bb105460a881451fc1372e05e87411b953dde0a381551eed2116023884492031d34480413d8dba146c282813ca0c7137c0a050538c525eda3e4c831058a014a003c14d263260043a880070f920e5a7fdc14d03164c640d395ec9feb148425b8ff3906e52443be4feb87ca134c0af85209fcb12e44fc496992d21f7a7e3c6e50a951cfe1ea83850e7d3f0e301860b086d3f06b2c8fbf8e9227d27ddc0df0e3a1d04aef4fa79f4e43cc12590a69f4f0934128909e9f373e6c7d38253048a43627d3cf9b218e092487a4f9b848e095412890ce8177079c98480ba873753541cd4f99ad42481c31695c894571364515498193022aea7cace6307e616ea7c5c1c909c93d261548f3b84b208da189c14505ea01d4ad183129e6b50a40164f2b89e65032793cf1f166a0da45884f1f86da5f6a78bca5501562c12417cda9033620ba75ec6b909d52826185822b00cd244e9c792a52abe244a3e3c2d106862824b9787c69d3b064c0ca8e9c9b533af46d44deb9fa2408c0d68f32998f331c0db81ab036a3c7a663cdeb0352) (ReplayFast.packedGroup 6 0x9ec05054ad8cc619e433b84aaa8f7098410d51d1a54e4fba796d1d1209a06d47964c0d981a40a2a31ced30a9e3c323dfc7bf2121178e2f285e301094c8e045808d1d3147460db904ca0b302340db98289eb33d648e8504d9ebe41340d9900ea02f416480b81b522c9483e23495db1b611cbe1b3872ea2bf457c0d5920ea2bf41340d88f36a2330b143f050df8da21b2c33e50c18c12190a059c0b30046487a83cd0291e8606dc843495da02a25747874a2185ea28827acd11906860d445a74091812246126e5c6352a890e2e7af900f035a42120f5c38b28c5024637d80911b9607ac953854b1eb253c40e6915f1d822b8453e836915453d660d2919d15be4c8c86041eb83d653c47608ae11566152c0e680cd28f6457a0f5cfdb20f245140aa903f1eb206a406a81eb0ee61d04a534dcba95a02442a581a5039252dcaaf929f228a41e48048f59226e372c0aa80d505fa0bd40f590df222a1dcc12d8741296a08da94fd29f26462b7aa61cadf15c24f7c56654b7834a3f6c8a290791eb244dc0aa80d503d61dcc3a0876d296b0a54060529fa53e0d4c1aa8b9ca90b52145f283491a1152b60e5854aa94b3344622949186d22b726e5d14520f2055483c90091eb25a7406a8dcb03d545468a89485869a0d4c63550c1a28a41e40aa90791eb20354860515f834a111c22791592096457c80691530972343a860d03f1eb2430483c4d2d897a34b2a3dc36314f90cbe6a28d0919a205d419743f587ea24ca65dcceb1a5e0bb465d5469a1e21c3aa14d077226a118c89953c58d3e351a991ca9106a2299a94fcbe515be0d3c6494fdba53e3f6c1a89322a53f324c635834b17393f6e5f283431a11000e0a58fda800358ac000871d0e8a000ca5250b181e642c28bcca6d09e629927edc1571fb502464e1837f012203e41be82652ad613041f484aca18f0bb453a4091a30a02442a581cf088e270a858d65527ce106a7c7d3df2f4935ee8c09019097245e250cc0e31431339631d93c4812302448c281c90a9502468c289c319ca02442a581a5020e1c84221837d21620dfcbac83cb28a651a21d0c46b08de486a048c10701225a242a581872abe51ec6bd82e907420cdc22190c699cb46142a581a503964a7c20494291f1e3392a14d69713854a7e4e194290a96072c0d28443230240648bc84b9253d50a6a1489c2a8f7557c4db802c8567095c68882b2a8df3634b7591c4a8d3423c8c08f6d203245e40aa80d503ce12e41d88778a8cb0d8c91154639b1a1162a30cabb15320d0c537545f86d60d9454e5453a2965146847819b1e25512684781991f91504e7209412a88f5e9456954138fee5d7ca09544395ea26a45384dc39b8631d41a68ca69b4b369462a5431820e05b26e5d62b0ee5306e06a8dca8b0f306c2c349639206258c632542981e652f2a09ca5906ce2ab2a07c2752c4550369e88ab8a7f356741b2836d0fed4fde499837ca7d711bc23593eaa657188499553eb92664fac36f42ad846a0ab29f5c63d07054fa61aa8b96a7c70d2c1a88a8aa7a31a04a2f53cd950a5db461453bfa77e2df29e4c6a50d4e330a9e3c6192a8911d60c486d688e311d423880848cab093c32a53c581e65a926b7cd6f1a110e561ca858ca783181c32253bfac7e2d3a9ddc60d0cf23adc94e53b5a09a3ee40c88f04a6af11a49ab89d4a76753c405a9655012a11529d7cbe71a16357c669826f0c4205d434082d310314eb629a84972dcd3cfe82e8f1503223f2a74bce971e7d4e7e7db904b03223c0a6b7cd6f1abd4e5669780ab17cd4e4e1768b38a1e32b84799caa305da2aca798cf311e660a5c14d8e909e6743c47494f31a7260644799829705363cc2799cf33053240c29c9cf1b05323e727c1c1171aba3e0c94e538d8c0660f431f537f86ca4dfa9c2d1ab2f4e0bba9bfd50b237251d29becd0b192a2f9c669977d1aad4dc61f983ef0c8d48961f592249cbf02fc1ec83cd1cbd4d9e2ed945aa6c30c2c4fd4d6f85da334269bc01d0036012402581811ade34dc43f5357ac62114a42ec36510b94d569689628a67f0124027845686630b6c1988e349ed73dac0d49058a677471c16053338726207a998d6b308a11f6e3ed86070ff91bd614d86f4a65f22844a0532b8c321faa993d4951e25005e30e8016832f065c848488980922222849c2f51f51407628185072b75065e7e581971e293dc680e90931ee2417a254c4a906d2161a98ecf4d221d435617290a29e9b435414b829b1e994c4687b8ffd1f460c4c8804ce3879e338a7d9cfbd1e0e064482842eb85d63e8a77fd0471dfe06447d94fd7a6223cbe7eb81b5036e3cba7ebcf3903723f5a988cf61202206cc828530d870a0f341da5309879e4b1a8fad1f51f45101e2038450a60b53c49a781d8a13b20dc1d8875c9f37093c12a8f9b043a4272980c7752d7d4b8e0a381e69beb040c621812c9233040c48c4ddb9bb637d246ec8e725c6237297fcb1b17020d8c5a752fda8665bba97cd0c505ca3f2a97bc10d291d3dc6a568f70a5db45a480c81b91ed94bae52a8a5914920bb4523400581be0012231c54f08c519d633386749b4705346d14dad86be36b2254c35b0951251e0ad8946a5d304249c84919828e2462488c24d1221286e0cb8a1aa51b090ca5b443b828a10ea894d129251941960a29064a0d709448354f7782c2))) (q (ReplayFast.packedGroup 6 0x2dc90390b1083e1074314809508650096b9c8073004a0cac4cfc70f2a8643c2195c073004a530c3874073865600940398ecd2a8601cc012832b1da23b347758695058a1fc424d899e9dd74d94b504ecd9d9a4eb49214ed1804a01cc64e4ecda9b602dca789207012a463c6b881cf02be3fac23884529d2f4e9ca3f48058d364f12195c32b2a823a5a195c0250e1e01cc74b86950fe2189caa1849729c65a3464e82c50eda4df4012870f0d3601cc74b816f2a861a543f88533193a0b141a088050c6a1c1c4359279236e0cac4f94e97804a536c9a7807321f24eb4b774c9da6e2462a2fac5f523b9250664e82ed128235ba64eccf727be34224c7ce9d06f925069ef8cc28c5f4d3c50a4025a3fa00e40128adf159a01cc28d8519115e363c64e88af1b1e2754aee8ac10fd22b62259d69b13a9009601c862f0dce12cc74b80250c522754b7489cd26a23d8cae440259d2e2504039924329e2595405b96a1016a1ff43238025131e261a764c6e7224d18be01c8e970a3618bc4ea882d2dd20ffcba380f12c35263e2eb8ab68c5f01cc4a08e970a32146c1ac8ec1131e59543174e978a6a146c28c89d5105a363a72acfaf20f6062c8204d418d4a1a8c6a0462fad4218ba5fdd0c920dd27ce67b935d19d520166108805186d267e3b68ba0928305bc4a08ae1159a27cc559851b0a32267c53e9491154527ce259894115c22b3435281cb02de01cc28c851b115e363c1c086d515461f241698bfb14f9250601c89411a8e11f40b78d5f0a4e49fc431949b17cd250601c8940933f495c441804d0585250625981cb00e63b2428c851b02de3954a078e971b1e25044cf836915ba27ca74bc38113aa1b5490896890c8e3a5c775902b08de0a6c4a089329d9314d49d6964113a9395687c835924d60dfa703c5ef0de132761a0837e97f75c3c8dc9464974332745fd8ecd03163a9250acba120b9282e7c38ec90322407a486d4492295222624d914a8ce7438439e90b28bd7126c8c244b38a3617ac03984b307e61b243678889224207522f5c4b300e65a5428d82c9144e31b2259c07309661b541c044b380e612cc0b583190bd6005432345eb83aa3f840eb44b3870201ce0b480730966571c85383770c8d170633d94b4896705a40f980730632398c1bb86d50d9a146467d89330b82012450582b11b263d344a0407382d201cc2f595c701ee0fbc905890d1caa05bc0de940f0966363c4f98a15133e52444a044b3ab8e503c1f78691007203dc0b49697242611a49d695dd03d612cc703823118a219ca72ad52d1b1e0624baa9481269124362f595c7007201cc9058e5506ea0b144864e5582d217ac07b95c707de3b44a3581bd007201cc90581a51caa3bd43b6853522c93bd63e48bc12dfd3956314893b29c65d0411f876d1ca93b462f595c707de00e4039920b01ee05a4a968d8f03125e8429a8641125a1db48b24e559ebe447c87f900f21ce035c7684e5385360a7486645eb80e605a40f98c6d214e0fcc2f58e3698db4cfc63697a91cb131b6303863e937f19bc9a4490d9fb61db489c460f8c1e1152118c6650cda1b62039c169037e01cc11895c707de00e48fe837b058a18f46c7890d2692284c457866f0d320d5419c8c6c885340f47d581911de90c4e3439546846307140b48231219e429c15fd7ed08a508c62a4807306f607cc0df81c5038605a40d2823106760ce4309866f26923be4229423180720dec11880af142627cc4cf88af142a50ec4df423182d20dec15f80390d7a0dec0b485191f161db47ed903d2226401c89d823121b90afe01c86bd057e3f6c73190b50a6a452489b903f222a4aa480441a1a29e3ebc88b900b266e09541894073837e07140e18169034a0dd403995c701ee0fbc7db91fd20d610a40d08c51269219ce99781888343110c33786b10d924364794975503424a743b68f0322ce412c87e900d1eba44748a980dd07a6022c05e8149283510a603981bf2b8e47f4835816906ea0fbc7db80f70d2242ac9a490f5084a10a4339867524ee1db4729876d1caa5f7a339ca372fbe19cc25950f5ab1228b2855c6690cd642c2835c0732b8e41ac01c93aca0d703dcc114fb781ee07141588bc10f913e6e8358f9b2156092c87a407380e60dd489680391e63275429a4e2782ea342a636ca15128247544df49e19fc602da039c073038a0dd42ddc0530c8901ce03994d506ea071489489e10b7644b24f0d1970dce1db472748a19e625aba039c1bf13c253541ba81c503e601cc7db85bb8d92191a039c1691142534c86790a7244a114c2dd861300e522860b488a118a34ea45e0934880e7314438794d307d6389c94e876d00e632ea628c8a1047a09749a448a1914248ec53e49e186ea07140778c6d18a2127c4f094d90d625254937919b2c2d31b69f382ae98a306fc07794d50386537433792771f6e1ac463683e518a13ede336865f27e131b61ba86c90eda43640d0900d1f6e454c8ac90fd028a31b2a6ec1c529b227860e2912901de05a4a6990cf07d6278467c926f2d4953660778169292a0ffc2298e632692177c55b91c5004a585aa6ac37523fa44b69b894d2a117034cafe501583521d0a4aed0152116415c8b1912d05ea2572a67c95902a23e32a62c24704a24342a5bd20101a63d0a7cdc2531f353f0e05f83931f8552d66d0929c8143) (q (ReplayFast.packedGroup 6 0x105263fd6b10bf212f220acecd005e153429a841506b231fc2ef914a98ff3504a4a80b5121910562a68535259630dc20a8d4118fe301c5d2935d07f218d431180ab04da200c6bf88289a831a948c28f1308fa4f5442c8d3f28a206540df905a9a7f381c95c4415986e4b2c379854d0a6a45a47898415197f02ac25e8b918c6a2e4261bd689292a3502619c2d112592f567138d3e8bbf1b742ef8c728f0f3c540cd819d212255747e546dd869e0d141a98bc6882f0b443c3441598660da465f428b89e21b72017cecd0a9a255401c860505160ffc41684690c522754ba396350f7655241658d8f145a24cc01793e72dce5ba48e293ad08a612940e6816c851735145ea8d51191a2f7c6948e290c420fe405588611c221f743c48415082e116c1c9881f0516352a5eacd4517aa35146538ba71902188c055935d2706200c34387dd1b96326a5eacbd517f234f431180ab08fa4d7491a880308b638443ee878928ee0e4c40f8d670517085ca2c967d05152f563448e2910b2260c23e8bd527064b2431085fb186d32de68e8cb717f13ca65ea8ba69a8b35144d48353174d30de61b8cc097ab2fe445a8bd49df3435487b40b5816a5ed405b4ef5804617fa5e9cbdd097a2f4a770d4f11f264eca76cc57b0c6646f2015c02b07913b4605592909d9b00946a3c53f03ea5a5423685750a26351a750c6810d123222744c6ad121539cebb583809c7b18943224e3784864bca617c6ad185d357e5d38d5f194938a68df97f317a9389e1a983551735372e99994769abf1a04a584d558c6a0da4167942d24c110e623986290871351e28b8e591b1e5d825e8d49928fe51b45e84d45994e0d3c5fc4d41816a02dca78802100f23a2269fcc8b069e2f72697c6811a5b32943448d6a909f09bcb5887851306479442742ff8c460bfa647d6ef21f2490a328c175191d1806328869b1a4a18045ed464b85da2eb217fc17507f247cc32582fe9a3f41ec77d818d20810ab613982ac9a073c4c8a5819d1f91177e1a2834917490efe1df85dd2d9908ce11985df2d3d00bebcc8f932c6a4714a78802e98db00940fa94ff08da14fc2ba933f1a06144c28b849b2766363c63687db278238dc22885db079222e44824d09897a33c2681c46723f133de42f9683070132ae340869f05a232aca1242ff8cae194432c82fe99a3318c1768ca2999f1a6ca454937810a363c49b4cc3a4fe218ca3f45c3846a170a655c8591306217c23e96b894d3350cb2f8cce93e7328c5348c4e875b4d941d6879e804b5ce401248198d2e474a194d1e5130605d419496c28bff18b44f945fd8dda21644c181750a52149c2ff865b1031009601295430bf9324e1fe83fb2f61009601285fd007251a2622d2f115b117f60128adf15c22b3435288af15221a242fe8c45253e299c3109383158238f46e58a7c990719bc36d4c45804a2b7c548868915c22b343528ab322a220ac9c18a7d2e6a2b022fec02515be2a44566816f14ce4de48df42ff8bfa14aa012c0252a860bfc6af8be70c4232549db8cd31a8e11f46af8c950d121ab4a7d4c378d5a507a617c68906a61bb4a0f88590bf65aea600c275058a4b3471e4be586d2085c84c4bd78c521b9c41683ff2e8e27543dd93bb0c2a28b4165833527ed2efe373846913aa58d49a882791dc200ba5cec6891c5526ce1ab89b2934717842d8947b0dbd216e31a84bc85ff0094aa18025253e0bfc314885b13463514310949910b246441ff8e29186e18d438296191a8224ec38749a3804a4b2c012885b13460bfa509c0a32dcd27ce1d587b493471a94314929f0dce268c0b797cd10262164a4c8a13192631149dd863508fa49ec93683f710da4b6c234963504f627cca7895eb039e114c093949c93e75b941c983ab235635524d1ced910b25264a52485b97ca2f5c3798b9c85ff009496582ff1a8a320c68f8c370d12268c66142ffa53e0bfc31a8c01188a505461742ff8d4a0bfa402ce050dad1ed634b968c88bf036422f94a68de71a24aa342ffa57234b2012c2ff004a342c67b847d0d2a189c3f886f90a662efc635834119d627cc31180ab07520fe4401845b0fba1e24b94841718420e4c31a826d2cee46c468182111ce5009617f80250de61c3c402885b1a8e389c23e87b51929216e379870f05da2014b968cc318b605d423e885b1f61323e23e89418bfa3ec2496c175195617e48ee485b85a21a142fe47b5868a0b4434285fd2d4e34bc2998be704de0cb43da879b1cde355c1d591c12fd612b2379c03905fd0cbe066892d2e810cae33594ac85ff521417f8d0b06560cbc16282ff1a1231ac3448d0b19ee1a940128a0b2bba0b046818631278d0cbe17f8c211a1633dc3528d0918d61db4a45886b255e509217fc2ff065e357a219c2c52bb90bfe17f834d08664ebc387443385fe0d3421988610de616c440f950104220e4c697859117cd1bce669843310be351c35682d31aae15e434397f488674cf46ab950128da34ba195c9410e1d0bfe21982c50656577438782ed0d02316c17f86f286570b141a6832b10b64dac62d86f385a20d3406682af04d61bca505c5d70d624e6a17fc6210bde0bfc5eb485b8c3217bc17f8d3e88670d349e4876d08660b4440ec2d318b510cea59881d0d12300220ec68710b50cbe668835f065d0cae3448687191d02567508a0a80e7) (ReplayFast.packedGroup 6 0x45e23e943e805f5ce401740c18d0a26ba01ec9d505960b24ba3882d0dce4eecb1a827b27ce5b9cb748727177e3684252817b05b604cc08b402f805e078c01e80c11912550c5eb8c8c818307949b280c084e71a6c3d940c18c4e0694b85954304e609e434d87b319d202ac1fc86231b063c5416f8c1f019a0b1415797291d323bb4135845b0886035c1d492871e16030423f86310e920ee216fc63504da4a2213cc34f1a523404168826f0f4909ce6a78cfd1a4a0fe43d988790e0618020f2cbdb03ca550c5de41e58c962f7a01ec1e3005e2f540f2803d17363224645869b0d02188492f85fd0c6a31a49658bfe807b078c01781e517aa17d420b869b007a11a43d9827918b2033416282af216a5e84b7f8273093909e6766802f03c62f540f285f5082e1a6c01e8629105a0ffc37392cb277618541358279062230fc31a870510de38443c485ff1a92187410b82df23550c46342869b284a18849ed925f27ae218442f865b0c6a18c47088789102e24e449e8c3b2faa5e7c61c945923f6172c1888a0c807b3b345ea81e50bea105c342869b0a9a00f41ac8ea8807b153429a92cb186e00f46938c3f01560fe4311863504da35fc944403da84a188492f943727ae21842fc86350c621f743c48c2d187624fc01e96b108b6085c15a96eb1871105e6a6841725964aac61e890f06d233222facbdb17ba1a6ca1b92b902ea18d45de92cb1715105e6a68cfd0d1218842fe41e597aa3544646942510c20794646942510c21e243448bdf0c4225542fe8d010dce58d413582790bfe352c410821705bf0e4c509829083cb1f747668d5117be18842a685351a5202aca3b96c70726116c61b8f0883c7078c0f283412a8107960f28ecd005e105c0f193650d4a11f49ea880b0f0a189c2fa84f305be154433f864f08b61be4496887506ae2e5c63382b518fd17d6352847d1746346463e41e59d9a00bc20b81e30d4a079427986852f960b7e40588490aa21b0422d85c510ed0796aa193650c4e11f46198bc51a1233c431a83a92e56309a0f1cecd082e1a9401782df03c6079427993df0bbe11f49ea880b0aa6063c8ee86352596301a0f2d2ad1945078e16f802f082e17d40f193df19a231ca0f1cecd005e105c16f85f509e61a9496593df174a26144c48c0708fa18d413693d50e0a470c25e927b23ba1e14405886d03ca078c2f8818d0aa24b6c148828f2956092c1e784608beb1a94651830f9a7e11f446a42df805e105c76686a50de613cc342830f08fa4f5440588490aa61b140c782df0be90c3e1878359005e105c37986851d9a13cc352879d08124f7c23e865127aa273c4e5880b109224a23cec68509e61a942a68535228a536c05b8ef727be194467980ab178d0c3e01784170de61a1476684f30d4a4b2c187847d27aa21243b586c0861f1a1427986a508fa4f7c9ea8785101621242a985510d821b140f281e307ba0c3c3ce881313ca27a42304813997e12f431185f90c6a0a3c4a7894b23b51e765c88bd28de73b342a686f3069e1e741ac89f3019a3aa41ff82c5055e11a4bd096ff04e65f1424ec5ff09391e76379834f0dce4b2c3ce83ff105a11a431493bb0c2a09e4135879d0d4a1bcc23e93d510261e1442c94250bfe358ca2c91fb0b8a0ad486046f38de62fd23cec6a508fa4f5442c8bd1189e216c69c4649869a4fa220bc41726ca00bc7668649194e357c6528991131a2e9c340885f10c61a7c279847d0c424b6c40b8725287e367ca5592bf0d8a154c1e982f1029209544e946499d9a00bc6a28417109e1e742e297a1056a0b1432484f3196e32aca128bc91856218442c88630c4209b43c489830e4a271c14746499a360b44324484f9d9a00bc20b86e71a8a2554b1a974704f217144278685256621444258e11255e1bbc5fc94590bfe359a427cd6b17ee46fc4308e1128b217fc6b24417805e3b3468e9543082e31d45d38c812f3611f442783a9056a116c43a4417aa86105c34289ed0d3e32744a09540993b19445e480ab19e925062a689410d2a536c05b8d712a861fc424d8eab19fe2414a71821b1dc60b947798371193933fe1ba95c710e92506aa184170d0a27b4279869f19fe39d423e8d2d19ea0b444a04d2d8d0a02aca5485a28ca30b44328494182ea250220bcd3b194a346c5fb89ed082d3476766854d005e351461b8d1d09e614d47898f29015634f45e8885910c6260c39289c7938e3ec268ecd3b12ea35aa4f6d79b13d93466055862327aa0ea49cb878508b621ac3228705056a17e414747b3869e1eca67fc6272e4d27ce35286f313e5316660f8cff0c6a51723cecdc30f3a329c652947f0d3e13cc34093a68f3b370c62c82d10c921a7c27986850d821e7442546499ad634b423e81750dde1924a1f4c599a36347434f84f30d0a3a5a5ebcc6905da31624f9c9f31a3100be0178bd70c5220b401c835913aa5d1c3dd82cb145a4fda5ebc6e70c5220b41ff93bb13aa5d1c5eb8615059628b413d92072dce5ba4252890497fb499c3f549c7831a154a20ad3cd06a60d345fe402f805e3b3420a80390a9a14d45ea89c706b2452a4e3d2cb186e271c61697d31715271e5ea8635138e2f2c693925f0d4e32e24e3c63517aa0fe44e38bdd04da188c055928708b6372c64596771a91372e31297d0938f271c95c4d41a92a02d446844158072)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf40bd8791191d05ee0e88049007a126c0eb809712e600f401780010932140c0b5976b063a33ec13083590dce05ec75b8333066a14d410784c705d11e46a7881d083af204c50a41d19026075a01ec0011026074401e9211032d00f601e81d1a9e200bc0e8800103aa4d3cb4487912ed5075640981d483a3204c0009567242253c40e8484584922112424d21108c120660b5831d00f64b523cfd76b016d1e4624188d48f0b552c29a468d8d661a348304781a2461bd617e90da831f063cbb39028831f063c0cd8ec28c9341d4324903a8ca355cc6ff4649831a3bca274c0e32c15136ebde8d0289a758f423044d1a3de064c814446188c222fa266c5df1ca9118675d8ed3033a3e421ddd201296e3b4a1d2c48307c60fa4272865f1a610bfea31818d18190a1e0c78f8484fb525491d41f19f92416c0c9914a83d7052426841a1930a44220c3c6e30942126cc1384cc800300bc00088130342012c09a956703760e041be82c9058a0b2c6c781f103d6061c26d84d305fd061e00081a103760df40178793102641fc1c082c9058a0b2c02581351b1e07c40f583570c4e0f2c42481c72ace04dca7188b9030e487c1438f47005e4d9480e864908c107ae01788490376071cab3813506b205f4199833503d6337484f83bb25ae083c40c931283e30b240f841eb8906140c79e865f29ae34c41d285348343204c01781a103d60b24165827d03de0dd437c86651cc64a8213ec1a1005e000440981eb05920b2c1be835704fa216c47786510f090ca602781f303de33743b783e30c8d07ae0d0802f10260e040f781f300020dec1ab81bd2f7a06940f5865105f609743c041a1800200bc19490f90342013c1f284e910b6363a349d10d1eda3c4c37a9168834313a40178001065243e442d85030a020b245f888132b724a2c1ba86b90f2200bc000832921f2216c2818d8f003e487c16482cb2ba642542ff85ed0002590419490f910260694349878703411a4e7de8f07033a44f2274c8131daa1e440008381037a204c19481ef26e207cc2748bc12f4113a687c81a50f01112e7a6910121a20a747a943299026000401784e708962fcc27481f3037a07ae273804f0cca120c258838907c2363c4ea893f065207aa274c04f07020ef46c7444b89ce013cbde810707020df40eb97e909060b14c0584e906b25d3c22583c30cde0cd43ce91ff005a1894989820e8ca3216c28188ee85ff427c3cf428786fa0d5c01c834107020b14328876d05fe1a4c1438fa488c300bc24186950f3e5a446d88be924b611843ef80ab28c63c3a46fc76d05fe448a230ce8f1d3e3f1484d84609027151401744718a6a5bba201d1b521d50ca62f1920e84fb189c371810721f2120c27481870cd658e2050c505212d0006017827d0592000402480a1038a07043b785030f09028600094f1007b241401795672e6d000613e82cb058a00bc05081ef080609f405083752a8209f400096a1014207bc0fa8375007a497429a8d02807b07d42ef8ea880034d9413e80a106ea0004194803d0523177c14843298142000413e95eb059607bc1649811005e18a4241901d074a1982000c02f04fa02840f781f506ea0b2c16282c90f260694ab381250722497484a801d0042574c2ef832908e24d441e585031e463bec89e9147222e3d6c805909b1dd2237c409800083e3012c70b81f0909304d4201d1ff2eca3e2a050c27d01425a8442481ce873f550429a40a1a6ca5d4413e82c9005e073c09a82cb010a04dc1be83591aba4eec201893d073e028249ec6e70c525a6a13ec02f070224f44d98959038207bc0e2827d093b53c479f427d8c4e1b8c0928695004e008437b849b093a139c33584452e5209f24c4c6950fe12566017838112b252542a281d92ace3cfa4c2d1071ea644147e0903692b34d9449e40a5971e1b74052494b9e9a0baa49ec3811296071449e9184929f42e487e82831e05252e49e802f0a8a0764ab38ee1247525063048644927f591c322493d870207d479840a5927a029414198291e4124f674590591d5924e69888ef91f450ca63b6832885ff00e4387865126ca32ec1858cad19a6304417f8bae9093559c48243298e1e212442c9191065251d4685492d87a20f5c8b74929a6ca02d224ec4830939237e7ff82f505e63fc246ac6912a9523362db980890f301e4afc44cd899a449a42dc50717e521462f192f0909f0bd435f95e290931c3ca3f8d6e8cc3016425886612b91204e0ab814b09ee28e480047a582c6354a3cec6e72dd905464ac81508d2719443b686928dbb052436e4785877a139a381c43529e25aa2332c65f0cca13a21dccef7077240fa36ec2f511bd09ce387865106162ebc66982731959134617a883e898f1344263415182a2533c0a58f728c93368c68687028bbf177c36e864880070554001427d84fa56ca3a4c3db25e51c0e839814f02a63e32379d2550e791446288850f01091b0602180411e4917762ee88cc8ca31c3c64a8c5b05da31aa325c345069e2ea2300d5951bcd17f61ac90d31f050286050802c8beb098c10d45cb8a9e343a24ed567093613a223fc3db00a90ade06b82b6882f03c47f143b983223eb21d4cfa920760644779429185224102188c1612b9d0a468f18fae84f3085c30e829083cb13cc4d741e3a566367c42585f12f2904ce1b193552ee1) (ReplayFast.packedGroup 6 0x1ad4a3e86b70b86559c663823f06e21e94320423faace0a440018d5d047e0004921864909362574330867b23660bd4201467b967e13cc59b466196721c3c1858b26898f58bc3fe80ce841f1a4c0018291041e53b4000866106720cec263866f0cf60b6c13d82cb140653cc0fd84eb00d60f0c01646938002152a330c291041e063a2dacfdf1d6206347e843a99c0640e2107c291000600046ae85b512fa50141ba83730436198432a8fb307520bac51e820f01d253cc14880030002111c2278941253a19bc33d84eb0a95083e6ae940f1fae08dc8e48f4d041d19560b0812526c60b6c32a46619bc6056c4a097bb027119564a0929c8b6b0a44001890506ae05ec2da45c3852224122dac2912485027e04f818085230a44238c6790c1a000c19b83571cfa14d47e1866b0002102438880bf0a96110c25b87c51cc10ba69de86408523000c000829108e20ba42e144db86aa1faa174d67124ea326437384db0c5216d4b1c802d07fe244c16d89dd05d1170e148884905220df22dac629249e4dcc13942e98a9611a4b7382e908a5136eaa1853489af0d4c1aa8af8898f501495a837a88e30a4426d829128a50ba625184d683d707ac3c0883e8523000c19a83570dce0a44b1a8534852311c4000897d2f7a0a4438886b70cbe19b4a6984ae852311c41ba8001280a25f400183350522012422380e9089e251c4ee80970862191ca7982ab0b6a170c788854a852311c41b983750002501417496711406086c7d3829088e3000c19a8357068205bc373800108e2559c083921121f21c840c0809f2c7218a429a89a1098e0e04a9a89c2898f2d545b78b9d164d11c6001833506ae1b9cb1a8470887f10fc26390211fb9194660690568c5f43ac8da901089a318e4b1c42879caa13441438f90899b0204264c0830639062e8438fbd03164142263c1af03563f3a21fd077200e069c81e44318c8e1e5c32242ff8046086a148d2ed0d25083e1798b0c814b01ec03f9576800700040c180a500060ddc1b8818f014a03c4001837100020ddc0c1920727ce02dc011801b00424e448ce8431041e1b8c9b486631c69083e00081830999061e0ba8b4c8007029400082c90596000c0c382ff06ea280ca7982910c525ba423497472dce3f0c107854b1f8e493c139420f92d6124c10742ff8002060c0018905030f02941659207016e18a40c3837505fe1b8c26386f885ff0dd42ef8e4d06ea07561659207016e18a472595c8830f0b2c05b862929e2481c162837d06820d6437195c90cd6609c388982511be44a46ff4003814a13241ac86270dc60b2c00081d51b5e559c1628187249e1c449b991ff0cbe19ac3f8962f093609cc001863d0886060c663864912ba10fc35f82ff17da417a21fc43f12ee2d8a17fc6bf09e63dc2001c001000509ceb7383ff238a4d5a001c183198e25740018bed16922c5459c835b20a1000e00182ff28c618bc6064187814a13241ac86270dc60d04165800103aa36bcab382c50306152c25b818711be1944b1782730c7a11a466386491ee2257435f8a39087e3c1a139c0012ace0d6431386e30a96061c241820f23fe00042a581830c9209cc4ae865105fe000ca318c0d2c5e18be7a1906921163f9a264c001014a0b2c6d7862f03ab559c90380b729e224a401180210c520d642ef921f024a1b04040814302ca3934ae480bf001e600c700832b271a3724724958d2ae21952052c4c9014a0754000818327fe2412317c0010306063e0c78d1e899302940ea800103061324bb59391003a058c1ac862710ea24ac32044c9aed60004ba98ec1094e1be40bdc17b0a690296052837b171a0d6221fcf1716b10ba607b8647278203a403d807d0a961ff422986251efd0a46aa0800103060ba2052c0a513aa13245018001280a18bc0ea818307520a441ac82fb10ea493c7d984472e7e08f4797894b16322c341858b0a85230e7c68140a583aa18bc00084c929e60a443718a03280a152c31388750c82111c21f957329c2344424182910c4e12dc0008183041e5d0411e800105d60ea47d98fd7298a252c052896306162c32148c00103060d6414844c9800218bc0ea84c88c5f00046d783808b132bf45848afb05da2c12264c183120907560ea976b09924b541ac41d589920d640ea8380899300041bd83b906fd131e33195c8877303bcba942e98a6a177c1dc420f878e3af20bdd6e7094a5ba201ecb4505da2cd2017c02127221982000c02f102600f40bd81f300020c640ebc65d097623dc1f384c082f70ba4000803d041e0dcc0bd81d7136e4e44681420f841e0ba6000803d06e65502107c001007a059c18e820f03ad05f679a817d0059083e01e81f50a6a05ec00083732abe17fc4db826906ee191c210800104c209a401e837706e6204c43e8787227e1fac8598589229d075e000803d02ce0c74130825b02f60ddc1b9802f0f26177c43e913d2dfe1f7a0bdc17b102646120bdc03d02f607569b2949483a355fc323417b807a07d40008167063a09a41bb8535084e191a01ec1d5007a323c0bd803d03a200020eac17b007a126c0008813032e074601c881882f705ec0178505007905ee000803d005e4884280817b2ace07440ea81c7120907560e8803d03aa323c0bd837f007a00bc26481372baa012c24c928106b10746000817b2ed6559c409862e82f7)) (q (ReplayFast.packedGroup 6 0x4cd4017857512260162017c1ed005e019402c8e43295e0024255983d0102484a032c7df001e07b401788b90a9a02fc1c9857f0b0a18047218243300e1e5cc218f6500ca251c6bb824d1ae9090e300860d0cf20cf42a6893d1c6612ac335871112aa003c2a68009017e0e4c2bf983d07ce3da4abc80652582251c6ba8213124507b6301852f2e150196032824303da1de43f284650fe1019605f803700ca4c5c3f384651bd9048604092f4805f016401781073016002430185850c7e4e341f3911a805f00bc7218371300e52bc40984c7017e39ac6c28777000900be29786032e11002601780090cd6198c21b885a805f048402491290f3100260048121009a00bc3068375259a287444547998cc619ac36d8437824201ac00e8009005e0dcc7198893024a10da090c819001223540b488ad024219ac331879906f52356c0288ad8012206407b88ad07de24ca456c00902ce206407b892b25dd206645680090cd6198c40c88d5015e1b6246ac12110320dea456c6630cd6206436d45838b02160c0e285452be260e240cc00906ee390a3cacfc30a69048600486bd0cd619dc33c8663115a05a428288d501ee20640908a3706ea3144ab58e21001e373c71f8e2d143a052417b87948243206445688d507de00240b480f7010a19ac33183750db2098c09048d58cd6198c46a88190db123564568009015e390a090c49b024122b6c15800890330dcc004472b9cbe20643c08de50e56377a40cc81904aa092470948199c76091c70f44ab817e15fc7258e871b0a25b470744379c9636cc1738e0e8527180c32040099cfa002424d866b0cc622b41498819115a0e02149c4ab0526235446f8039017e0e4c30586032c8210dc29a48df8a2a002246ac8ad024212ae30184aa852700bc456800911aa16042c18505156e1b5c05f8df91cd6383c6d98ddd1c7e0934480829291ab22b4090c02f0d7a19ac33b86790cc638b46d98e3f2ffa0482456c5810b0600242828ab70daa38cc01780bf072615fcc09978d2af62b8a443c5591d05002600498048daf2354c0f8e1885072a4c54a934b1531002602c8163242639f402c8009302638cc33586630dae18f401788ad11be0a0c30191ad0c1a19e419e888727d5237e01c860d0cf23dea141c0bf006e391c6ea88ef1af238047128e1507ae0a0c0228e22915b56440109390801301649088008842b02fc1c9860b0c0610dc5608fdb1b6d00266ff80bf0726182c30188df086e22e402c8e33001200bc2bf956715222b0456c88ad001e1f7c6ba8215128d237e02c80091bfe00bc331866b11be058c45784748013002433586030cc61b5c31e907c8013198c33580090db5251e05f80370e524c5c97d8ded1ba658046b9493d9bce37546e081a7017e0e4c6f38db71af255f46ea4913b02e55aa121cddf048637823bbce0f04863882004c0091172153471986bd017e00dc2c085852ace003c3ef956d0f2e1ddc6f78ddf1c6e37823bbc02f0d7a02fc01b81ed262e1ddc985931f1c16090c70e48ef9bce055472348df8c0603c432240098a9a002430188df2c82191246fc6bd0a9a37e405f8a051ced1f7e6e287de9027204c71c8dee91ab011c0208d98917302fc1ea83d71cc9002605f8e7707ae00bc35e80bf1cee39ac6d980091b09216e36c863d06f5212600081fa907f05a40009362903318f436c402f9d06000401744aba95e1912017c02f095619ac2829644805f19ac33186db103219ac33186db00b248440179804865712e47e0402f8c1a19e4017860100723dea017c671065601640b1866b0cc61b5c41f80bf072619dc301802f26a2390a41fc42701e656244954819903201f403480f71d464bba40cc4ab0cd6198c36d80012ea5204e0ab81551bc912ae2558e828fbf37bc0a58db88f2f01140218dbc895712ac2ac8796895719ac33186db0fbe058c90984aa8fe3386c1218e088fbf02fc1c986770dc112ae30684ab0cf24a72255c66b0cc612ac73e855b0ab21b6c02c8e4301e228d2255c4ab0fbe180430182a106b11806aca86011ae606546e947df8306153429d8c6c8f2f19c428a832a895719ac33b86790ce2198c2ae85610955105e0788417016d1e469b8852085d3180c0df837512fa5014174467b8c0619ec320478780de01b49de472b9bc236e400780bf006e55e43958783302a4a323c0c7811bca05246dc4781828e054c6df46c18392060a349c6030c820e0433dd7f10c8919d6a7984ea8cc3014cba046559e0e42fc1419100889b113422396310c8919268ae854f22c517f68d982f50de917b63128629299236c432344b3928a0e02107c1072ddd000e259820f0c1a19e4001929d2c825874739934e896712cc00145b5869e2cba20fd079036206ac79c40938b6a17b410780930b6a000c37385ed083e083a2f6c5350b6912ce10786e70966525405b96a11ce5170e33786748b6b000c373820f08e23504259c629096511c6107961d041e4b6483f420f88e2083a263cd851bf206346ee440388060bd41798eaf1f9a06347ec44038b6a0bdc7729067031a40c2148c4a7271508fe6d780e91fad083e10782910006000496e87110cbe19bc33686b70d6a51f46ae929d0c1209ec11f897d280a0dd4a4984310caa19049b185ed00d65a341d185fc847f000400186e7041e0a44a4187110cde4a74304827b098e) (q (ReplayFast.packedGroup 6 0x3b142318ede866305bc0a883310c8e0e042e292110a52191c2e2816f24b60dac6658bb719b2134463145299aa2359c5fc8ca709a33ec4a889458866344640c5c33f1ecd04ee02e81510276062c26883410b4e16042d9805d02a2062c26882cb058a5a4c2e08f3b0cd616e425383310c1218e42de929c866300143738dfb066214a494e45a78cca2d72268cd9d0b4e25043238383067a0e363d28df0831704ec02e815102de59c4b448221031616041c6834109a216ce323907d0702171430b83070c16218442f8e11102e596c5828b7328b22cb2268c34102a21b9c1b882c502de062cb389275067e19ac2688dfb0c2e4a6c305438da4662c145ac8b731cd22cb20c5cb5d1a8a34bc715415182a259c41c6413b8aea04ec0c544c7898e331a2d3d6a1031d14a64e285b30cf9054600286e70c4a56d434b955b0b4e39e4688872b0c2904ee2ba805d0a9a05bcb44813b06820cd434582c52e520aac04e8e950702185ca7488c5242212c40a8867f0a521b2c1b58e2b184a32e2365cecb21020f5c78c908127a21f8a345c33f0d160e04bb593ab1ecd14a683e86170dda21644c1852889a3001416585d909a218e449b9431005904ee1be837f02761a2e88c8f66871b18943da405d8c0a01743598cef0d2216bcad2405d80ba060c1c6869111b615d434985df06b20b1c21f92ff285101761c68575071e1a4446d881f0ce21a4c3bb86cb0dbe13bc2e2805d0e5631343458b2f16b62dd458394f716351cae309929c8d97001430285c106360dc437095cf0d96191a345c6050e561b7a02ecd511ace35a46738c53194e11f4345805c8eef367437080b5031d19b69c8810906710e3e34888db2ce249d43bb92110dc219b4243838f273a1c84af884528eef1b7c03295f1020e1c8488d472f86aa2c22395c0050702331c31c96308daf52c43f54671858a09d432382ab1aba38121c6c81f0ce20e32349d68114561b821c6c69111b60d6433582c78c0a0b1432383830bd21b2c499838d058d19c634888db103e1a4a301c6710c05199633286890d0e326a349c6c30cd71a4c33587031e4e1b5a381c6890d0e31e236bcc0f0dae05cc5ab8b2316222cd45a9847d1aa91b5ea05885929622f2c56e8b888cd72d746948cc11a6632040b986190cd51b0e16282750c8e0aacb498e048d271b0c34986890d0e240c64d46938d26240c1a98b9d270605cc59b836916251b0e36186890d0e300c64d8c85186a2ca2361c6930d860d541a98bd5170630d457c46c38c3e4e0c71586ed02e621643c78b608d273514332d3830cca38aa33dcacb27be2afa33cd36f149919de9278aea8a5305cc7d8852907f214dc69444c7ad02131a0c5c18b0ce35a047b389b9232519ae23e8c2e8ccb05cc5b345af800a548a113c2270b5d198e57a8acb15ae275c45a8a9a8c1b1534766460ba76e4cf459446038c061c847b34603920a5234663460195720d7c55445cf8e024b9a2dcd6a11209161634d942a8b072d341af8b3e8b031a6c3528b628aff1a6c36145478a8e457c81381b71e81151e8af9084831724140c5948d083d131e482948d098d143e7388abc89df199c64144c7998e04fcb62814089570014368894483af075c84a446588ce1c0a099c63502650afe15f845688b305bc7964437a41e191a203d33f080d08161678204874b147442a42e9a7725b32149c3ef07490a3e0c69014817f06943974081810202fa02cc50f00b101060208fba84871ab4419420586d2282205dc0d5017504f6348813c818b0814062421587a2305a109c1f51cb907b6935919c817f020c7ca40658d22304a02cc6651211003e799870e801303f40d695a0800b39f4004866b0cee183433c800500de01a4035800f00ca159ca6984ef2bea151c94e80031b4d003e002806b00d2006c0378009001e0164032849b0a42481c2a28d3680cb0014c1780090f0e013c026804b0b0239dc6e7978d1fca398202cc0090f0e013c025866b0cee15fc2c084ef231e173c4fe89f713f2171c740400f800a0124305804f08b2156c004800500de4e32002ce8303da01940078005304a52bc255402f81f20852007c06506ea01940178009000600140078371093652bc00480bf072615fcab8957b15c9003e03294af005e00240018005017e00dc0f684430dae397c109805906e20b141ab8f691c1a060c36081a5001e1e04963872a842b0fbc6e3405983da0194c12866b0ce20b2402c8a2702be111c6c5421383da609401780bf07265b9c29a41edb0860016032802f001218f4c0180050b0625f2002c0650012180c3318005235a18f4c0788b9005e183433c8dff00b210dc19e8fdb1c8a37540f68601042907b6b5094f10812365c5f5845e800b0194004863d0afe603c01780bf0726000c1ba94af1bfe2b640028eeb0a66299c5608d75042e2a42002c065005e00241ba980f000618f42bf8dff00b20dc44098ad90682171415a80bf086e2b7c30c933d10c238443c4967b14ce084c0f6828f000a39aa0f6c57f15b21864004870f0bf209b4137961914fa2acca41895480cb0a4c0f6802f0cc61be42c2857f1eca0024335860d0cf2180c0018645304a01941748711253a090c4aa41ed83da002433d837a886f00bc2dc879484875ffc96041ed80ca00bc004860d0cf20ba47bd406580121a4a017c02f0ab63a0a017c8870a62) (ReplayFast.packedGroup 6 0x29ec3fb8e410d220a2c540857b08fa04a435687f705a6540c41e937b0f4213c4174428baa061fdc53a8a4314f61314348828b24950ba6180830713bd0a2e35781290d5a0b4c11294190f421e9c41e87ef08f6482410582e9046e23341d7825b0516130a262ca7502521ab43fb85790cae29fc9e985d5075e089426287a9283112d625a8a7b0e3e290c3fb9503145e29d225ac71f0fee1e1c53c8183096a2a1c29c905c896b1c7c3fb8a43096a1fdca8d87a5868e29ca3ced0c715051c7e3ce871f150d1e7629f81f50fee29d41768a831116101c8f4479986ee3d9a3cbc689237e0d44a4447958b0a2b5c34f8af28f1f14bc1ff84390a5e0ffc314882d20fa54ec078961b0a2e07dc4b2478782ea05dc52144d189a251821d8c0d907611e0625c91248ef31a049a2477783064174398d7f730191cae2ac838e8e07096c1554587871e159428b85131b1e3964abf838089171a042e2934488170d8c5438c7b15790d8e1638a9d06c629d205fc587081602fc5a844078a2a0e3a11ac48b046a101a2c1c58306ca34145a646e1824e171441146cb8d42519a361c46d1ba1017602e8aae8827191422d84128d77473c57746938af618cc398438f8a620e3a0c3c173030d134e2698286889b4e941c041d78976425413481d6800b0014226468b800a538220bc005082d024e002809284e700141394291800a0a42106c005041919fe00296dc8cfb00143ce4311800a0c4233dc005271519c600289e08cd700147644073800a01ca332c00521bd198e0028ce48c7f00149ab4615800a5c8a305c00525c1180e0029282854f001415345f7800a5b5a2dec005224d16e60028f988b6b0014b5245b3800a25122c0c00512a515d60028d168a530014b4d44c7800a5efa259c0051c69128e00292a489270014b1c409b800a026a231c0052c6910fe00294c6821700140854111800a044220dc00508350fd600288568793001442343b5800a18521d1c0050cf90e3e2368018857f0d7c555415194e246fc54d4071870a0ed200cc52f02a2118c00c405d953e0bb4563401980320afc0388575092612cc4c0401988c60afc038866300322b5455d8575155636b429440198aea017403884a3057e236c29f8018858f0d7c4c94019830623c4bc2835909a20b1c00c837d2a5610fa15fc05d00e20afc2ba853709260e3c5648ad507f211f49ad880324fe38441c98a6f1532188c8d58ae707464b4c1e48aed14f231342bd8894871f124c2c2838f0d02131c425886b0e0a18d453c82c50c8e5a141c0438f958e2b4c54b838f11690afe2ba853f0aea14dc0388581057e2b2456a8aab15321a9423e82cf26b6200473788f115cd0afe038805d094614dc2c082bf11b623c42d38c0f0ce20fd4a09886b288249e4326935b0e05160656b8af515962ab454d86ad08fa4d7434482cf10025adc96d8e6f15de4f2c57442bf857e15d226bc69b0d4e2aa2263d2af24f21604a08867a857f14fc15f449395ae2bd4565936f15e50e36304863e80e315d429e8070867b0e3400084d680e315d419e805d00e20cf402e84a50a6e1b9c2d9890480e312941ac8071105d0cf62da8183057f017425184930b7214dc93a833d098e0afa2dcd6710a6e236c4d191c5057d16d62a6853b1d9904ee00281a5027516ce002948d2e16105ca378986898f0014373862525a611348e286bb08a619f430982d912850afe93a95090c8e446415f43c9858a17b4b94433d87c20f249698d8c866329048df8a4480bb01740a8c53d0ae901762ba853700ba0cf41988ac907f22bd44c08ad508fa149493f88711006384429f8af50b0a295ca2a8a8514de05441628ae715324ac4323433180ba0cf419884b38a7e12cc2c285a7098e0b1432385c50b661a0467b86ea8b67295455c885d14d9131e9fc93d1098d169e310861f14c5131e5698a5515722a0c0bb8adc896729645798acb157a29c40bb8681069638aa198c53f00ba0cf40a89785066212cc1a0838f27a20dfc1629412871f29b41a88a9686635e141c784c710b2260c2c096190bee18d453c927306611606563935d15a50fd6361941314f218d482a433d8d22181419e86b32b4a16bc84a433d867a1a4446d881f07ea2bd45648ae715da2b5455d847d07f218c4292927f16da29ba1fac53f07e913469f1978714c10fd640f9785067a060c002869111b618143498359058e0064663837f06fa113422782cb0c720fd219ec0050c0a1a4419e86b32b4a548c84a433d8d22236c19e8af515922bb456a83f90c6211f4292927f10e21344294c53f14ad13468f68aaa867b14fc19e438f95962ba43f48ad6867b001440f97850d22236c30286c3071e504c53c84b30c6a41544359279255e131c1a08d9d0dc219b436f84ef0706171431c833d2c5e184c9818ad126ba2b12263d33d0dda1a2454944b395962ba456b8a710d0e26a49c1405d8a9a01749428ecc82fb557c0be405d80ba118e29b8574871b16d45834331858a09d41c642218d361a048d49678827712cc663405d80ba060c2ef8359050e02d468f405d80ba054409d822117022d6c5ba8b65165e160423e935b1002242c5a0422180ba08841988941071b191c2e08381071a4a72198c221058a0b2c2ba84c7019e00840a08602844304ec0a896712d1208841988b5b16ea2d945838b2f0156186c23e8217246a)))) (q (q (ReplayFast.packedGroup 6 0x41bc1e9910901c6090421b81a500024b1a21bc14702aa05347fe910b11d23e8a1e9d0f700ee337c0d2859d20de098413490cb220a08bc851803500f6020c03f8cfb21a2011488882410ab22754a5e87d7291a40dc7a994a70e8a1f043e8872d2b7e17440a38155220e1af47fe8feb221508be88883d907a644148838389086d01de03b90f683ff41bc8fa921117f501de2ce906f1dda0984851803500f6020c03f8cfb21a207fc1348241034a440403b8f53045e3ff43efc1cd221d08be0d2824100f6020c03f8cfb04d2098485190d103fe00d42ce906f1dda440403b8f5301b644440a3822f221656a43ae87df0fff40dc3bfc1cb221d08be0a391011dda036c134911100f6020c03f8cfb21a20984120822f1f4647d444a81e6845f428c01a8045093e44141ec92c50eba1f7c908903680ef036c86880452222022414e95630e8a1dfca7a822f05fa16a46c98ffd00ee442c0aa87fe8b3b01047fe8261214601ec041807f19f643441b9920521f60bf40008a8905ce3e8c908903724ba39ea175c2eb08ba3bb2175c07f0ab24d8c2ce80411ffa0524120807f010603dc0d282eb2222098c5e090a321a20bdc4089037020604ac3af87af12223e8c252910c9023069418380412f7a24e2175c1a5060e01047fe82eb206e4a5cbde8fa3000239b2175c1a5014601047fe9101020605bc4278a2122161d6424f874d1f460bac3be459da20a04e4888859d000206940208ffd060e443494b88111cda03ecaae8fa290230c1c7fe9101252e213c7368743a216126c7d1459d80fe15649b1413980fe15649b180411ffa04e408180fd206e5ef47d14139834a01047fe807f010603dc5e090d105ee098c85181ff00620524021812b0ebe1d643c187af13e224447d197bd206e022c880871b053a0e147a98445220d01062ac8041221203dc09c445db04a4432020c559008204e6501910e808323547d1813906e643dc0a791010ab640dc22d80330ab201f407480ef03e63d4c77682eb036e1d0c5278409081e117488280410ffa28f42ce9214827323141bd90fb0ab640dc0ad8e2f0272043c19c88110b66443a408d101064223547d181930a111a3e13088110d1e0c7246ad433118b070c88748b987e22f022acc55922191f5e06d80d5115a3bb22acc8d50ab23ff402584f1118a0e3a2adc10d03764fd22acd10d0ab244242ad910e8ab3156488583db11be3d4c45c906f035644342a6838f009e441c25c87d7262915662ac910c91bf22e488680490ab20e3a46ad10b0ab3156488748c58aba443a45cd10f0aba443245ac409081e5cc477648ada91a3d4a44ac7750e9a1df2449c1db06fd221e9608a7090d30f6488841ab8356483242ed4f11dd9216e1e78857889e441a0d5d353035660ea42ac0ff2b4d06ae086903703564402423c147029a3ff4a198fa2906753c47a9482f8b6a1894a6542ff85fe481a411c0fd299a0b94bdc481d84d233723c0c781225520660fc81f70109204e31e857690030b040ba817714a515b6236856c8fef5f2435987e50c0a33bc3fb8d8d0a6e23da3fbc6910d66142c2d78e5a8fcb1f9430287f18c5214a44ea47e9908227323f3c04b198d1f96239852f0c525ad200cc0190aed1f8e1908efc8fbf040c17e812a8f7300c402041b183620a6c05d47b583720bf4c2095628f57000c82e47a982521b2a268c5df09a1145e28b85131b1d1e9e1698271109a19340bb8869244621643dc86eb24fe17c438947a582221eaa3c6c4df13350a3631093810f1a0a323cec04b21c51c7e9d196ca8c17182c35786b30a9518361b38eda85670b341d186e7179a2074635429f8566095c12f96fe8127024c14f95171a4d0a7e14f8d29141e024a14fcabf053e33a4306883b16a50a7e3068b5319721a9c38f82b5058a30b4a2a860d16a632e45e5826d0c6a18841b5886f24560a7c112822b1a46492c9e88d248e3f1e7461686350e3e18946908687179618843068b5319720dac35393cf06a231da3cec71f0c4a2f2c3068b5319720dac32ad40f018a523432a4787a81e5ca422084a28e3f41f404946fd90d649e4b3c460d8c1a024a2b7c38f0add13161a691f704de3244196927f2fc9024e55f8001098a14d48c28abf098a1bf462f80928dfb131429a86938a96461233bc2d104de5972262c0391a4a13146948abf18ee00045a9954319d24dfc5e544c58072349455f92dd19d232e45e58349249e31dc69184c5061627ec616466186d21a9cb8145d58d661a4424183a28a730d841b68abc89870bb454444b5a5ba12d492782c1096a493c262937315a211f455395052e72213452944b58af616a431392dd00724d94a9084c50682090c9b98539096a130c5509361151d12d601c8ac714da188c25a44c38af6130c5448a9f0d0a1bf2261c9fb26360c2c3dc84c3151914e655c8a9d15162abc55882cf0d0a168a262c627058a4664b9484470cc1130e93f935c896b00e425a944526ba29543c98ad2896b0fe401c827124fe1a4c33b428ba4fe1c943f78fb10aa6154450c92be84871fdc1218a8705160ba63fb87a504862a1ca8187f726d629d2145ca8500721e72121d73926e61fdc5218a7505a612d453e950314f604a41458a8309e60ba4a048dcd04850ba61458a83096a29f453d84f314ea290c3fb82d314f2540c0c187871bb2090a145ca4314ea) (q (ReplayFast.packedGroup 6 0x41bc885800101aa06942ac854f07b607a425b8024811f12dc6fa4071811e01c40b780b9002638bc88081cf053a43440d0810525d25cf42ea94e88343004c1c0408f82de004c83780d5034a3e8c62b808f029b1d343ba9070811f3e8c009931920dd01fe00081e680e3004c83789ef0e821dcc06a81a5000201c48388fa280e30004009906f13de1d043b980d5002641bc0d2807125c63ff2038c01320de06940ac956b00e243dc0a981e680e3004c8378007034a0c7428281e702aa442a009d10f038a3d4c880801321a20ac414e802b8002090a009d10f038a001c0158013055a2e7a009c04d000e1dbc0158295002601047fe910f037e40dc0e28f53000e06941e58071221612e488383e307ce0f848849111220a490401b8e9b0e8a593c12790a31e3a0aba038d10f038a001c0df90371ea644041f783eb07ca44248829107070a57ec671402b8056442c0b4804d221e44040e28f53037e40dc003823d0b5207cc3b78e6307de0fac8839109220a0e14671402ba21e06fc81b81c51ea602340208ffd0206440400381a500561d743b48a2121ee08dc01181f306e643ec903807f0fc500ae00984b700823ff425c91070056444488781c5000e023c1f19109248201c2047c04d0edd00ae1f388cd0b6e00aa009d10f037e40dc0e28f53011a01047fe8103034a023c88588a50eba1d1c0099109248202f2038d5a90e7a428a009c1a500823ff488781bf206e040c047910b114a1d743e981c51ea602340218007029a0f2c1f883e907c644148838037070a01c400985a91b2607f411d414da21e03dc0d280411ffa06fc81b8103011e442c0a59101038a3d4c00381ef0ede37ac86882b1053a0bf4445813982ea23f2047c0411ffa443c0df9101038a3d4c00381a502d204e40a680f7011d05360d2910f037e071409c8007029a013c3b7414da21e0714884924100823ff40df8f53034a441c0d083cf213a127c7d1413987de0fac1f281a0811f37ac04290d105620a74c16407f832a3bb203bc2030801001e03b83070702001c2429036800f001c83780411ffa040c2ac814d004a01fc09c816f011d0536003906f00823ff4081822f00fe443a047d4f103b101fe0d280411ffa01dc0a484b7025a1d7c3c1808f060e090403f807b010607142658f53220205349a082631782428c868829d045908be003906f00823ff4081855900ee0c1c12081a5045e442c8879297029a1af42798003154108be003906f00823ff4081855900ee090404181a529a61af40a6cffd02920c1c88092972bc22882003c139029a001c213910c800f0a3c7a980d500a201dc0a98139029a05bc04782410ab244240038025096e0bac8869025085a08bc24d8398800f442420482410a9e4434885842d220a0f5424d80071f450e663fc910b220613e2175c4b701aa4ca421b428fa9e204e2117c427085a4424274910482730534204816f00ee0694776813920de2fec0a9873711c104e61cc8eed029a01dc12081a51ea608bc83780411ffa052408181391ada1d742ce413980823ff40a480d300fe01ec041813922120f748888bc121a20bdcafe413982724414210910c827304e4434422f9ea63bb40a68409051d05360478077034a05347a982eb045e110c887422fa0de054c120807b221208bc05b87b91dd910de7fe84df221d0bae0a68f5300a201047fe810305d6525477642eb80ee10dc1759108886f034c018807700823ff40a48241034a08bc38e87570b3908be1ea822e829b023c03b8241034a52342228eed221200c48eb814d20de01047fe9101008605240818a210eba582c962822fa20a0f6c8868497221505360478445221252347768241221e07347fe885b2ba1023e0d2814d045e40dc21b906f00ee01047fe81030e861d743a385d11dda443404798251ea6596488445d1a21a08bc81b803100ee441c21b906f00823ff408187430eba05242e891d701a61dfa2e8c04704824b141e885d08e8701047fe81a50b3910de1179107008e01dc12081a502a610dc77690c90062036c3a1930922111d0e0d2824100ee441c1179037086e3bb488687430eff3d4c223910e8e87036c0188153008e529c3a2872d0e6a17461e6910b092e441221bc14d00f602da117d10d045e0534883807b297a10dc242906e886f3bb47fe8077060e069406d9297086e12e4885849b1f4647d4736443780ee3ff418381a5252e000485b422f808201dc183935320dd05368869107008e01dc12081a5045e3bb4018843720de01047fe8149029a44248eb83cf258a12143ae9037020616765109100829b01dc21b906f00823ff40a4822f1dda10248838421220a053406983991ea512160df910e886f08bc7768409220e01dc120815301b610dc8848421090a441221bd107008e06941e7891f29ce40dc3a095df07a71dfc7a9422f8812441c03b8427085a442488283d3045e41ba1e9d10700ee01047fe8149029a49041ccc1c5221d08be0a980e3029b0904242407780fe01ec04190f719f6098413490d1222216748378077045e0f4c21b9107029a1024886842d220a432c1c283990f861f34adf414da21209a41178261214601ec041807f19f64344886824100f652f481b85d102aa05343a145d181c600d4022871d0e82566c4564437a1ee09a41178261214600d403d808300fe33ec86880450b3a) (ReplayFast.packedGroup 6 0xa3e2cf87bb306a0eb2099ca59149204cc121422f81d236ba116c66b3069087e81c900103663d520ffc039096a267a0ecc67d0c29072e3718627096506661b58aa282d71e9426a9408807700ec5b88a4f02cb47f405ac003233100ee5278aff00761c3c05a8b6f06aa1a049c0885f0f3605945b48b39081a2c9a0b2caff149e02d45b783550e1e1a049c088592322066457f8a4f016a2dbc1aa870f0d024e04430925102ca2d2431284a304ea503c162844105563454b7582250b8a20e45b540b582ca550c5a4403b80722bfc5b78621149e0d5405a8b6902d600ea05aca4f016a2bfc5b7835502ca2d2499e88611c2207640e58b5e83b31b9c282865d0baa043c38f92b1164d072e1898b6e82d7293c40f85b12a020e4c108859116a902d657f8a4f016a05ac5b485b10866084459c8b150d4e09b41b486350e0e21bc3c491b12a022d520b5ca4f15fe02d401c870102d6218470881cb164d073e2ea854a839751642e281ab8976152a0cccb1525322ce20b5d33d16dd059657f816516de293c1a48b392cd64b44432949882cb00e49c9870e820b17ecaaa40b5869e2c9a03ac025149d01c69c88261064901061cd811c800f01c483780411ffa01d40039037036a4402003d10f221a01c483780411ffa05947d18145000e59c42ac9405020a441c05a80f72c7a157c22397531dda442c7a990f701a60f44411821b214502d6038906f00823ff40b28fa3028a001c2ac8183020a441c88483cf016a03a4a7889dd2ea63bb413a90f723ae0aac4118257214502d6038906f00823ff405a807482cb0414883807120de01047fe821f094a126c8849105221622d4733410580ea01c483780411ffa113c05acf530372440203ac07120de01047fe80752216052c0038559016a3e8c7bb8daf1dda03a47a9810521f60dcc94b97bd211640da082c559000e01c483780b51f463ddc7768341020a0654bde9036820b1564003807120de02d47d18f7723ce01c48378559000e0584a028390816b01c48378559000e01047fe80b521f60414776819d23ce291417190f72ea6481406880e91ea602243da825721a1041605a800700e241bc2ac83b906f502d6038906f00823ff407e80070ab250141b990f722024a5c51088cf0ebe1d743d789112146041403c82ff00e241bc1b98041252e3ff407e90f7220228843af87af1222428c77680b522121dfc038906f00823ff407e90f7220228843ae87470112034c3da89e321a20a5439e40b5800e01c4837837300824a5c87b8ffd01fa4404510875f0eba1d1c3ac874d0f7a01d4885814b016a3d4ca5f903713ba0a541b7831f030504163a3800700e241bc2ac897d280a4d8c0fd95b7221203a47768f53016b0224afb407580e241bc0208ffd000e15640b4910d00ea43dc0fd80e901de3d4c776849b1f4603f488087d9144101d62ac800700e241bc886849b1f4605a40208ffd03f625f41dc920506e603440748eed21f63d4c0ce808923ce3fd43da803921a21bcc6d44071816a40dc03a910b000e01c4a688ffc80e301d4885910d09363e8c0828eed01b601c40d58115912a41c2082d4f1221a3d4c05a903700ea442c0ed80071c5e523c08a811302ca0e0c08286cd0da60e8a0b2c0b5206e001c2ac910f291e04540098105816a40dcb1e910900ea442c2ac81ab221e125c88283d529d63ff424d8fa301aa485c25b84cb213a441a038c0b5206e01d4885910d093647d4038910e816b041406d80d50169041688680752216126c0d590f31f4502d64198eec80eb224c03a8007108e06ac2ac80b5020a3bb406d8165149e50cc52a84f31ffa05ac0988919206e484494b416b800e211c0d58c4282cb3e8c05a834100ea443c0d580070ab2293c52a84f3149a120c7f98ffd09c2059493e9319020240dc0c186030d2a149c6618a5682cb041477680db00ea001c42381ab2bd902d605a810580ea06ac0038559149e153c22e9108816b3bb406d80b5000e15640d58075149e153c884910f09e238bc0828a4d09761acc84a84830956110c275410580ea001c0d58559149e153c8849037221e04147d194331ffa12e42219106820b443c0d593190e961d0422394a71ea502d603a910f09e206ac00385591c5e293c00981830a9e0454b0a83352212027c3454075a21e13c40ed80070ab201d47768bfb03fe066c87d800300ff58b40094075a21a443c0389037204a609488494f11ea606ac2a783db08be102405a4071800e1564a478d13022a3e8c0cc90fb002b000c009c6910c15001e0388f530ffe01c47a980752212004c83780151dda036c003910b020a3ff40a381a502060634222910718864c1a03ac007221604147fe80711ea6004c83781a500ea40dc2e584b910ae443a03ac07107a5001e009906f000e44240828ffd034a051c03a877501c601fa03ad10d09361d340388f53002641bc88781cb206e4c647d1401580e220ca003c01320de04147fe80711ea6001c0d2801502ca05ac7d190f7220201d43ab87732d7e2172082c0710fbe3d4a038c071206e0414009906f221a126c7d1800101aa06940e784b7221e53ac8d78ffc839f04140389037039e43a47fe41cf820a004c837910d09363e8c07e800101aa06940a6927c8343310c41b410580e240dc009906f221a0414884963d1dda022488581550002069460d41058026))) (q (ReplayFast.packedGroup 6 0x31e1e380c689c30fd40e6845089ab182407683f488234a7419c837512810cc6165818882b3057c52c8159048604cc52b833110b2464426a422d8bae1ac49ce415982b21384529822d27ca2932116c13314ae0cc442c898326ba46ec52541598266295c0af8a59066221644c1872302de29040ac84e114a6479452386a71ab20b149ea8a492dd611ec23e86e704ea4a745288a4d08c62914333866f10420f1c29a822d2ee505662708a530266295c19888630e4a21644c188610fba116c236803b0aa213c4234846f08d6292c29a935d26b61044526847b07264d9c94783c71d7a12b40ac8dea89c304cc52b833110b246440af925314b1135694c8a4682672904522954314920b440af8133192e057c01c92ea89a74a542a542fb8d660bea0afc15f0a86293425a8a5709a613544ba8a4a89ab057c2a1853d096a5d1c2e28bef1fa5134e25a8a57148a0d4452041e38d02078a17dc691212a16bc475415fa41612d452b86e512be292c52a84ed0cf1044e0af934910ee00bc17d401b8036044a175c01b05d5131600d85168967006c395401980360062255c01b1031072e00d81ca8927006c2b744858036161a1c7c01b071d101e00d840682fb006c0be402f803600ba23ac01b1b11117e00d85dc88bb006c42844378036144220cc01b126d100e00d85c087d7006c2f143e180365d621d0c01b07410f7600d84748123006c04843d3803620221d2c01b07490f1600d851c875b006c516439b80361432057c01b015d0e6600d892a8313006c0c442138036084a1b0c01b1cb10d2600d8bc2868b006c6f442e9803636ea161c01b0e4d0a8600d8d9a84e3006c6ca421f80360b0a0c0c01b0a3d05fe00d8d9082e3006c41340958036363a042c01b243500b600d802c80df006c042406d803624ca035d3e729c901a62498180809f1fc4139404b89a62432024c1750989007e0dc8fd4803b15842b391848037007400d817f003e013c2b0855d00920f8446b4049803a006c027855d0092012c976404f878a007200fc01d0a6e0e6c00ec2e900d601a4424801b803e006c00e817f0301007e024804b2ea201ac036806900de013c00f8cc711c9007eba88399119e007c174804911920d54a4d88592322350c94c88d3281e232a027d1fd141e466400182e8809b009401d401f812a007c1ab86f90cce0ba4000835719320ce200fc049012a503c4a8804d0096007cbf7871107a626ac35b8a0102fe1834471401f85d2000451f8049012a503c4a888e306da18d4490804f009a007c0b885bf07ba5c142e28a2314022f8c4378e1128b2262a0b8c8e312420ba4034801b240e0134024804b07a620b44f580ab1d223abc0d98c991d7102561d680950072254410f8920812b0254490809502e205fe00082e882e30eb44a882e9003627441a48271003a05fc471817108321edc3c482a1105a27aa150c2e900d2006c903804d009202acb588e8d05323ae210fc2e9003627441a4801d06b200040bf88e302e20d8481e4095875a0ba404a88ed07d623fc47c891b11e65fbc1a2830b13f6245a04ac06d00d60c74174801d003600040bf812500d2013400f80490096481c10d821f0692025449888cf12b60d845148cc706ea228204ac2e900d2006c903806d00d60c7400e800102fe04943138095054207ea04ac2e9009a012c2018094843f01b4035831d05d2007400d800102fe012402588d3126a265c4e4896106ce0c2c10f43eb924e248447c803907d510b68c1974b22f50fc68f0870487d723fc176891a87cf1a94b7c43e5a1c20bdc88b43dd809e01341ee43e1809e012c6bd43dd8ba616fa1e9c951146208ac4d543cb84da3b621dcc2cf022d0eb602680492e390ba617488c3075a12d401c8da6875b0ba4aa188c2873714043ce42e985d2231c1cd88b724a621ac41693b1114d0e6e17488c7009e5e4c45d89950d02551c455439980921f9a174d7ef116e22641cc82e9045647f49b98a0f115622ec035804d00de22bc29084f321d90e66bf7804900da0b149cc43918c4216941744383a6be1bc21a7c6ab1361057e35794708227044c844817e818f516c1f9928f04ba1ae4b6484832e9e057c042834f08ae031c06489ba869f120cba7815f28b61ae4b6483f3251e0974237808485ff1ab408b420d8e8e3a6a0d5cb950696318a058c2ff194602c49b28c7c81632e8c0d58c71041a2cb454b817105fe328c05880ab08121b8c0c185f71d850bfe17f8ca5035631c49b98c6119120834596817706ba04a451d905085ff2a5c0d58c71069a0bfa0d5d54319462a5c1a78001165a000c9518ca50dfa06aa1a7ca0f152e000459680b1194a05cc3c38c05069e21ac93c91a30f1e31f21a7c63524d10c96647857685ff000495581aa85d71574395420d80022a5a0d5d265165904ee07480f508de01ec03e8431078e269a002d517000900a63249086800b550c2418695000a137422184490c4e1b8cb94820c800b150caa184830d2a1b8c01483a30baa138431386e300064bac0028fd68053189c24186950cde1be4014897d06ea501443a87fd1bc619d2014c6e30c4e001434a85430cde06acaa18029000604ec16282430a720a3e843917f20a104ce1a181328357120c3718505035613ac255868c805319bc2a18627090600a417580030a0a25e414742eb8c4e120c43f92eb0a0a) (q (ReplayFast.packedGroup 6 0x421c01881df03ba0e2c8b09211223e075c0cd8251048e43fc87381ff85521f820ebc3db07a2456c22291548337010c26c91a48323459403fc0712866050401d807f020e1c844d0407f820e52ec0c1849b00fe0cdc90884ee80ff126c908807e82bf00347ef819b200e4034908849b00fe403a0a0d7bd00e300ec0af838300e205040c886b30621064601d838302822fbc159414183220e0c01d814129e241340ff8bee828305040c88fd11f020514019804300e20e0c35e800d1d7e067481e837306ea40e481a825101ba075c07494f320921b7c1d49045083a40c417b922707b61114823441da432113c05043a9828a00cc02183d11cad075e0eb8191870601c401d815f083901c60a083830076057c006807128662e8440d94f10a8e07fc09f80790ce101c6006803b204607740ef86bd02be491c6638fd129e23afc5d08031209601c41d484290322111c24d901307b65bd2214c24d048e40b412b90308323010c913812909fa126cb7a40719fa2010c35e84a702c6126c24a84a508525bd4332904300e2413c1eb931f205a22a43fc4141807606440068141174250cc84381a7031a3ac2214c66f0cf506460a083830076057c0c8841d82b61a4426341918d7a00ec00681d701d236bc0fd975329e6050c9da84471dfe107402181911d4a3bbc780803303260f6c21483751dce094407284d910cd06460218031032a064406f84291f6a3e941ba83db1f3e4d1c12884d9825213f220ecf7503223ac20a0c141007653c4a02897d1146056c7eb4141807653c420e8547198e07fc09f887902811076a198f77198d0e0e0068003007600341598383083a151ca02897d02b6228c9da415f8dce057a20ec03b05660034a788ba1280a25f40ad960727e90e0e82694f127690acea1992471b5e03a482641ff807600340ff82b3000600e466384cf09b21a443c288ea856707fc1594327864e0dac1b38c46864f30441b68cd28567241400641ff833225f4a02869103ae137c0ad8de319f2131a0ebcfd700750666001800c82bf2fac6eb407581ce2412007c0030e2d003603a8ab3001e2b840ff800d23fa4dcc7ed815e80eb00340078ae123fa1c3c34087110d6e2b3435a8adb154601d454882cf06160664121836708fa595a0ccc00f15c22a8c8fe870f15220c2c16781ff253e01d438886b7159a04a40068a670c421a6413a82c505561e1c112862506062b6420e87a0801f01d400781990e1e2a44a3a800d10d64abc8df8a66801f003c55987010aae01d2007c31f001e1af403a8365034a00342ac8acd0d4a1c2443591b7255e0c9c5334075807601d42a2807515464664570848303ae090c163858715b608ac1c186b30d22197425d82b30dc10e0e006870f0d02333c683886b0b8a171c95793750705161e03a8aa323322b840eb82c709061a9c35c8a910b0e21b49878817238e1c3ca3395270181161e03a8aa323322b841638243199e471c38741d783ae4b2c01d41d780ea161c387803b0cba12ec0eb813506621f6a2c3d19921e1156638786b30c0a1a44241896f212a12ec46d831b0b8a2b6c263870c8aaf2b84551836b03fe2a44167855704860b14a078787086653c43148a67018a14d44a7455786d61a9c2ab945510da4c3c38a8067283a2b322abc2250456492c56d452d8d62175c9a44383988a2b02178c1f50fa90b9631684d280c3516c576400d83fe2b7a005c043049a0b94670800d00c21d440058df6851b1a041c192b30b8a0a3434f84f30d8a1bac42f8863022e4b6c178828a87071a044259279255e14b4964428d8c3e186456592f115d1057e2a7828d14da2aa431086f110b24794a10815e851b1a04377885923ca0a3403a8aa32842299a146c8630e4a21648f2885f102e1a0434f84f325661b142e283070aae090c98d8a5f0c420a34323845b07050a362e28681056a0a34388924f0422197c55396110b8e2a922abc2c525ca155c323454f9562153c56b855915aa2a842c38ad30d02299431087ad02bf5ce40af45878a9e47f456b456f8c6a090a2a7c54f15aa2ac42b78acf0d0e299446c8aa08adf2ac42b785e1288d15be312856f1062090a2b7cd6114c9156625a855882fb26dc0be455995ae153ebd2803915a515262b4838e8a570fec1fe87188203040407f852a8a8714dc2d045398a8a5a2a293c48705b60e8a269c3ff094512be8a684179f96067478a427f84fe5b1a08dc4af023612b2178c2f1257d044e20b8c21016e307c1218001161e044c27989db1815105e05b8c1f02261e3c60e951726de30a205bc417185202dca8b8c20816f105c61482430226153437186bd00060004587895f247204ec05b8daf03063cfa20bc41726e630aa20bc1130d361a049ed847b0486088458784171846499c42c91910a8a494c16080c72ef5105e121841729f24aaa20bd2532e020b02089c02b184e044c20ac515074b0f141d2851084e710541214113984e09cc01c8c29022630ac587916b1816515c43592af09a6499c6114273961e044c2e78c2a82274dcc60f86af0692308c13997470226105c60e4273983e09cc60e8349184600e420bc733185109ce2eb920b0a921b9431483ff0c7e275413984171081147e59082ed163d147612790e48a2f324c2924511890a15da146c34b04de0a32286c94108ea5d52276c537018d13a656484b51595) (ReplayFast.packedGroup 6 0x451c1ed80412016010c0ae814b031e3beca73874101be0444820808b036602f20c7c15d2296451c1ed80412016052c08890410086129489f803729e23d6c0d9808d01b21c743a080bc82bb452c8a381112082023c0b0804120160904252913f031e453c66e914102ba06468a68f5b02c707146c0415d83660caa088d7bd011d038604797bd01c103c62b4936281c3453404780f101c245048a584dd011e0584726829081c34104070913f0082402c0818889228e12dc08888a50eba1f4c4fa4111811e010480581a5036636bc0748f5a81e315748a5408f811e22248a3408f811e44fc070c4a52295023e278907b229a107404780412016051c1eb80e121f603c40ae8111222e058c0c8881d0732450499c84b9070a561caba9041081252f20c8d14f031f093c12490b304ae4382088c08f01e239341268247216643842dc821c81c341ec070815d04a2044488b415d89e2023c0ae914d08460104805907b028e010cacf87f907ae00dc10a81ad2282113c695411184a6092c12290b321c204449c8408fa296126c0c89339228e4534020900b011e12e406dc4432281023e0478efb03624104045907b0082402c0d38103031e24643ac876502f20c7c2a7408f9df606c4820907b0082402c0d3818f01b6051c04741b1a296126c0c89339094a44fc8a38efb229a01044dc8f5b1a56010480584432c42110caef8fbf228106460ae914d008206444dc800d1a5606a6000803a832305740c7800c82bb4534259914a81e7038c079914282a716ac87040f381b6035477d8f5b08ce5232020c041229902eec1291e2808f159c8a540418082070c4a48046811303bc5014047808e022477d80d301be1002059c4472285011e0238efb0113010405d914a808f02cc88b914702ae057407990410082056c0e180472282137c0a9961311ea03ec7d7844322860e2c207913f074e017cacb40478166445c8a3815707a200c40238089258a1d440ae90410082070ca5f94331f5d02260ae9041011603cc05991170082056c128825500be43ec8a7808905d2450a0aec55b008102ce02081c31c9a16cc33380b301e6043436094bb066d03ce02081c328663ebc82081f123c602ee07789fe816702cc7ad80410386056489e81b70ab64102059c04101d227fc8a540898e7e44fa020d07b050e010404480f3228e4ce41be95b1208244f4c0c80b3303205547ad808d036243ec13280f9098202ec14a829d2ca24382079c0f3039a2522079d4eb208241ec7ad81a929d6410483d841d229643cc24d8fae816707340ac4089811202cc0d2894881670224a75904101663ebc07f907b083a0a1cad040b3808255aa044c2870849017e88b824d01e5010683d841d050e12dc26784df228e45040aa804707a2559c7d78033008202cc77d808900be0152079c3a9216502268a383d1008e41ec0aa933901e64ce4223808881e7445c7d78033228e18f48a7970d04aa51ca059c041222e559c7d78033099e451c26f914107a2011c83d8155096e107414380b32672111c8a58f5b2c7a410407f81a921ae43ec31e970d264902ce7d7914707a241ec25b95a703d203ec07f81a5291e4102020c041032202cc97b9040816702ccab38faf099e451c26f914107a212dc1438854816701040ae95671f5e133c8a384df22820f44023907b083a0a1c99c80f322960e64213963d229e410407f80b3000e094cbce40b382ba03cc1cc914f1f5e02cc28e90b283230104267914709be45041e8907b02aa12dc20e82871c9a06940e481cd208244f47ad81e92296023499c84270362198c87d404182ba559c7d784cf228e137c8a083d1008e41ec0aa84b7083a0a1c14c81a503920734820913d1eb64c8c0f480ff03624ce487d819105d244fc8a7804121ca17349924299899e0a1c83d842926724e94820815903520a62214c287099e10968a5838f0019108e99c98252295107607180d50803450c14cc4471eb50a1eab3828708c2072497b41e78d7a000a0a9c3db015b110c8a140899eb641ec88b800703ce06940d48d2b229a410404490e105320434ad6914700620144128907b02a603848318bb12281022608695ad228e41ec0038089014600c412880e120c6450439a8739015a21f4bbb821c83cf0224051800702a603840f380bb0eea0a5414c92fb21c202b439e887c837b050c0a4806f222e09840de43a9a22e091c12a90e10b36453a1d3c04700a2113c8a041bd84b643840418171000e01eca02806d000244f414b8243056206f40e294f1254e466443e88868747165c7b2425d87a20f5c8a08389227d04468a7878b0406166412e8e4d01f610fc08890412016121c1d18c872afe10042d48db5228e45040eb8167034e41ea1c5c73b297d0e0e29794a285874714af894a12dcd0ace31686970756556c8e08d1108c5099e22582428413054457a40798c5a1a5c1d5955b074e5b9c03c845d30221ff203cc0791dea481a0efc42507d203cc41741dd884a52520ebd3070ec212e498641ad89f212dc026419b8712108c2008209087a0ed20c8c26507d203e4260417f84ce0b0a0afc56729e5050612c817e80ff050484380712866050403f803b032206b40af810703361acc87c9439089e523c749419b80762fbc0af41919a263ac20afc38b29e23c1203fc141286601c435e803b001a057c03f81910936))))) (q (q (q (ReplayFast.packedGroup 6 0x15e221914c8037006c8a6405587d2018a00dc047228e006c1ed80b28037012c023844f2282111c8a19339038a015404b89dd030649d400d938e80ab03a402391470082402c25c808b1f5e05140198043208253c477d805500ee020c1f68057229e033c011805f0e3a1f3411b8153076d017e06c805e80ef01540458faf0082402c44b80638482017c0b3806e80af0a54020900b01163ebc07e81450066010c1f6914f11f643ec1bb82a900be07ac89e40558082402c0458faf028a44fc207838a8097011c8a380412016012c8a684b92282113c0208f5b2016023c045804b00ae12dc8a68055009a0bac0f8961d1a05015604580411a562434259804c8097015c02391470082402c0458faf01fa012c02a931501760694045811529e245340748d030aba5d4a02ac0570096011c8a380412016022c7d781450066010c02a9117008e451c020900b01163ebc0a284f90fe61fd43ab874d20ca0c249d0404b808e451c020900b01163ebc07e814507b60f5c1ef83d104ba450c89f914f2282012c23a911700c604bc3ac874d00ee4cdc21d4077aa2a42942108d0280c701048058e4d05ee066c870405780ae011c8a380412016022c7d780fd028a3934ad3811d07b60f5c1ef83d10e96450c89f914f22821d5c832819b21c20bf489e4057808e451c020900b01163ebc07e8043229a12e48a080572b8202b202bc0412016022c7d780fd028a04743aa87fb008e451c25c9141229a018c27f805720f601dc0688e6c81b3094c1bb90fa81a30104805844f01773d6c047c1b9227901de186911706ee01da02bc0412016022c7d780fd011e5682023c0412016022c7d780fd00ae1534023907b01e602ecad08057008e022c48682eb229901de003824504a6092c870914f00ee42ca05dc04720f6023e020812d2015011e0238057a29a023c8a180412016022c7d781450066010c0688057017605a44ee81bf306e3d6c06c914b2bea060cb38940501ea550c0038535092e102489f83d5046e438412282b70e520e7443e40bb80ae034404791430082402c0458faf01fa0514019907b0176069469587e1022a001c227811d22821d444da8245049619ca05dc08f2286015c04580db117e53c47ad80bb0002060c2a5871110861abca6d93e681b7023c8a1907b01c6036a02bc08f22860104805808b1f5e410402b907b01c63fea02bd041011e450c0458faf02d2015c0a091e301de21220a0d0410082402c0458faf01fa051408e8e6d0e961d043b18159038a3d6c89e808d02960d6c77e40578082015c80540d18082402c0688169028206940a69041036660847ad414d828203440b4914b0082402cafa913d01d206e47ad414181a205040a681bf02b10536020900b01163ebc07e8145028204743a5874101a205a414a808f228641040a58f5b01d226920a5c0d91d350506068808b1f5e050482081f123c603bc000815e828303440b4808f228606fc0fd80e9029602ec7ad40d1811e450c020900b01163ebc07e814520f6038c7fd904102823d6c69580bb01a200040a5c1832802152a0a0c0412016022c7d7907b01c603f40a2811501a204b60d7913c822b022ca7888be8223000cacb40bb8082402c0458faf01fa051425b84cb025a45043ae83cf0761023e1f7808f01764104020900b01163ebc08a907b02d203dc0fd81a51fea044489e4115811e41048a598251df6022c7d78d7d08120e7a088c6bd07de03dc0b4806f00da0904020900b01163ebc0a291171d8e0bd4af040bba082022c7d780bb03e1023e0458111022a03dc04784b701163ebc020900b29e606947f94115811e12dc020900b01163ebc07e8145022a04b43ab877320f60504b5f8efa828358f48a54115808234ac070c4472299023e0458111011e0454070914c822b0fbc01c94d2822320fc02540e1888e0104805808b1f5e03f40a2907b1a561074068408fa29a111c020855f20f634ac047914a81b70104805808b022a3eba068c14d0239023e0458faf2c7a14d477d840914364c02045c02f02224102017c041201600bc02bc1b5227900be020900b0206023c045914301ee038402b80d12b8e15ac1f781bd00da04ac017837a81a3022c8a180412016451c98380bd81b64532017c08b2286023c020900b07de00bc0a083e480af1d7c3d78057228e023c045914301ee05841f7806f04820104805856b037a0384ae386bd00da445c18a82f52279015e047808b228603dc02b8f5b017a452a02bc0412016040c047808b22860234068805701a6035c77d90fb0296077489f414b8116450c047816105d2453c3af87af0eb20104805814b21c2058c8a083e302e2445c17b965282c716ac0eb414b811e022c8a180f702c2010480580431c9a3e2c12c83e322820e140eb871b0b5207f411c82a508365952068c08d0082402c0a5875d0e8e1d64081808f0116450c07b816100863a6c14a80d121f60ba48a795a92166097c03783e907c644fc8a08037070a075c422871b0b5243840fe823881a30104805814b0e8e023c045914301ee058402195c521c222e48a783df04a6567c6b6913f19be3bea045c0e10222410404580d1011e03d400380e91eb603bc77d80311112451c1ed8041201606cc08195c30e8a1d6cb27930704a609148a0815da29e4864870408b9112023c8a5808b032102f60b1914c8117) (ReplayFast.packedGroup 6 0xdf2012c2cb05920094026c5190a3601ba012c00b008a1b7c31e89c30c720b2c1648077006a18141628529001a0094026832700fe40aa03bc181071e204c36f4045859601b42f48045071a0dc403b83370cde24ba03bc37100ed0116165846b00d900d616482cb00721acc21b909506e201b418d85e907ba5854333803507c625fc00d84d106723cf49d240358d660b2c1648437212a0c6c1ee8667058a01b4bb291ff0bd258541b892bd04461fdc25b803900160e3419b80ad006a194401493392642017c1908369016d00d635e876d1fb644cc83b9135215e437489d815501c600d412780452da102b605693a5077a13aa056c00109a24ce400640778072023a02fc05f0dd202b41a883471751017e5db8cb50686318a005c07706ea006c005805f096a02fa02fc07700be0ddc8cc80af000501de03b80c2815b06ac62a407786ea006c00580d300ee02b2068c90301b20d4cbe7407786ee034407a805f1b5e0dd4069801b00160cf40598d4500ee0db406c938f254e03cc238841681b330641a9890281a7550c1ba801b0016192c3a78b9481a30004061c0d100160dd400d80bf94be2aac1a88a88815b36941a69660811731048b5400b86ea017c07a800b02c207ec92e80d106ea023a013c5fd0c5d002e06c837506ee006c013808b0bfa156c005819320660bcc81d400b80160ddc013808b0bfa156c1ba801b015a02fc95382c72a86510a05fd199037e51f2056c375004e02b400d408b804e0dd400d800b2f8600040458337015b030c1628243058e037a045c20b058a3cea013c00b004e06fc8b54027815a009c06c837500360ddc89182e30016022c82880ff129a1d2c3a0876300c6404417c80c322d6006c0d281c51ec202340bc8323017d030e25a84d0817f089415a80c324522a6a056c377001618bc031c1c322d5009e06c837500360ddc89182e3001603d4aaf8001004e18bc2ad924d243e5a1c52e402786ea5f0c12b833b037e587443d400b81b20dd41bb80bf004e557c02b801b224647ac808862f2f863cec154825706763d8485f961d1e0e01dcb4380d30015015e2ad80ac804f0b1406880bf06ee448c1ba801b00ae02fc06c80db05c6009c63a924f23fe505c16040278d4e009c87580630456524c94782c0804f0ad4112873d1e7648a485f802703fa09b49fa8219202252e408f40db81b20b8c0a78057017e038407e873d1e7642fc013824d27ea404406d87530f5e0c5c176932081fb0b8c0a790eb00c6091c115855b292641444a687530f5e0c5c176928f1941038692791ff21d608ac64f87a71655036e2ef895680af0344139805681a31a5406840bf86ea03d41bb80db01c202fc00d80fd0ab64fd4010810f019e0ce486d903b1eae0c8414e811281fb0ddc1ba80db01c202fc07e40afa8061abc05789de81fb1bd480240bf9e7647fcaaf924f095202fa070c3750036036c06c837701c20b9c8568257243e436c01382fd27ea4012079c4ef0cce19bc057c0af0db103861ba837701e61c04070897b2abe4a9c90f961d215a0a2477940f386ee0dd4079805f200a0bf486d82a91eae06e45989199280247f400181331eb103ee7f782891d65036e16280da81e7156ca4992a726e60386070836b06ba31d2070cb2106be2cc206dc0d901b60b8c02b40db85e60bd41ba80db2abe240c79d80f306ce038459840f398120386a3e855b1fed036e06d835b06ba2c2a06dc11306ce2c8206cc0d91f7a0ddc1798fa881b33e7406c805f01c2036c7de40e181ea056c42440db84ae036a06fc35b1579036e1ba801b01b2156c7c2832106ee3ea4be1833b1f2e0b8454540d99f7a3de41bb909280e74f9c03940d186ea1be2031c063202102f689191630d7e45b202fc05f2f7a0dd40fb812502120ce405d405f80be0dd405dd5bd011d017e16484ab0a260dd416281f703ea03d4aaf805f02fe12b41759199043602cc43d84af2825017e1bb937706ea557c16484ab0a2607dc10d8345071a0cdc02f92488167587492640ad86720b6c9fa408f89a2006a045d05103263ef203bcf07033a3ef2031c2f721d5017e175913123124be4058405786ea006a02ac23308be060436f402fa9e2416c0179168809705d44b3402fa476490c7898195005e058407480012ace049480c802101f60dcc0da80cf225e0a5417a81490271011e359906080830fcc5e0403381d20584092802105b651e4067401b803639340198f5b01a6035c77d81d521f500cea78801b1df6037c07091428037012c2a680412016022c7d780fd028a00cc08e8001229a000c00d84b717dd00ce02391470082402c00d84b9228201548a1914d07b6022c7d781450066010c7268751258a015c88b8823048e094412a90b321c243ec8a78203119a0e8c22482a50769015e020900b0086022c7d78033028a011c8a3805522860f6c3a892c5003612e48a084b700964ce41bb800704a609140ae401b808e451c00d8f5b0082402c0458faf01fa017c02b874a80bf0104805808b1f5e051407e8047228e012c2a6805522860f6c8a6801b1eb6047400186bd09f61fcc02bc757011e229202ac01b0082011c8a3900b00ae450425c8f5b01163ebc02f909d1a5603dc8a6804b0a9a03f40a2804300c6015489f89f50f9e1f343a687f3023a079c27d4063806651cc35e811080bf011c8a383d10179)) (q (ReplayFast.packedGroup 6 0x14bc02f806101b20034204834b022a0564b9c8af328fe0a344308ad724a2120c2a280b715de01e434e979115d216343e285ad2dee090a08ac26f069605dc8fb8e31065a49fc3278863140d03665388a6d14c25ce4340815914be28bc9b98a6480c3017c29991fd26420d6400d405f80be018408e80d914c2188403c8ab50d0e527cb9a82c681b3047403080d900f24cac08a87ea81b30364a808061023a188408a80d9023e2b3caa386890171047e37386910d66279c2ea80bf05b200b413d8462822b1a9c343949f286a0454163411d81b2018408e811f0dce01e4552868724ce551c42c8aa12322175492982d92e0e2a9a08fc05f1539047602f811c81b3018402f80d914be040c121811d81f22a72081c63515521a0476b97c681b3018406c92c114da1a0431484d304860b1c94c949f10de4cac92892f12f3e171458040d980c20364121929910d64abc933943d0d0201e457240d980be018431080d906d6056407c8102822b05bc600410395724f7c938854e81b35034a4f93d10d0e0b9457240618a66017c55d80f90a660454487886d0486018456a847d00f22b9c5558e8901710186299805f14de045406c8af11576243c43792511c221b9c20484b70baa2aac16c80b90bfe2b9c8d594590b8a1f141a7806081b318d4299852f001a22f446080d915aa2aac487886d102e038c081966d0171040e299890f10da205c2e286bf25e22b9c2be806081c7030405c40d98d36243c4379251030a1fbc392847d07ce49ec27994ab07fa0fec25f83f10aa60f3c0a3810301c627640bc87670f821d6c39683b30256172406c41158a66017c55d853301f20b1c55540f98c52134a02fc53300be29bc07c8115121e21ac8db966b15550456299805f057d03e6299831f09a1017e02f835f01f20d2c487886b255e043e03c8bfc81f30d7c16986a714d1017e18f8533143e056452f805f0722526406388590a9e4644ba19253154d031e352830e8173031c54580f9048604cc0638a8b022a2a6c08e80b9151e11f408786a527aa216437492670a6a0b9454940f9822a2a6c05c8a8f08fa043c35293d510b218d493d926d07f221bc54692510a662a649ef926701622a4c53b92f1152a17146c38a88818f045454d80b9151e11f435293d510b203e4546812f1532499c06340f9822a2a6c05c8a8f08fa4d6c93f8871246e2a2205cc115153602e42a2815901f22a2c0c18a1f000a2a6207cc0b90a8a056408e81151536043c3739543153214d41ff85750486047ca2740c780f22a4a05cc1151536047424180b7152a494c43591b724f202e40ac810f1512509c1b58a8b2a8614d403c8282817302e40638a95090602da063c11515362a243538137024e494c437886d24a24c3c06383af09c620d40a085c515160bb4169835f01620c04183813c818f045454d8a89018e0bb447b80b0818f045454d925310d649e4436930f151204d4ab38127034a22344488a8b018e033492b888308ae03e41498f8a818f1a9c12182c704560c1432d82d705aa145c48e40b9823a003408a8a9b018e2a543519253027221c45458725151205041d7964b09e2154422d84570172033412182c71a6a08ac2e282a3056a4cc20a0d25310de4944922834f044a220c12140c7878e031cb254139822a2a6c54482ed0cba02c208ec10f0a6204e4547811d151604540878a9b153214049f2838f152a1a8c0fa89c102b104e60878141016200e409c8a988283045454d93df0a622a6208ec133022a2a6c09c8a8f0fee02c40a08a93023a2a543418a88828304e41cd8a8e8273045454d93df2a8e02c434388f1152504ceaa18a98825f045454d8039098602c2087ce7f021e003408a8a9b2a2e2a6408e8a950c6204bc05887e50fee2a3425e8a8e825f545c54c868108da545c54c811d025e2a349b693f3151d04be314968b0706273208ed3e5151e08b4058936f0f1e2a32087c115153615340979253152a04cc54c890f021e02c4be393df151e15bc08a8a9b24a62a54ba1811c821f045454d91c7021e1a4a099c115153604bc9298a9514ba189c9189365016217dcbe3863504865dbc16285d32a1e162a097c11f13122a62096c7f12dd1047e43592af24ce498c54982b3151904760ac945715110456b9c9373151e1b94927804f151a12d48fe8a9926de02c2027c629009d044628582f0821f043c1638a88821f0334544835f281e2a2a07ec27109d503d60fb81f900160fac323404b8812012c0ed80f50096076c92186fb000203f207ad68912522342051c26f01b61e8c13c404b81ea028c055804a8213158c001404b8002416caa1804a8147423cbde80f5014603fc1ab8d0281ff00040c140fd86ae060a07ac409264e423a047c92d22e20f348ba407786b2023a01fcabd155a00fc57740458bae5e4c2218646806b116c2eb8646804b47f407a846901fa002c16582c9008a01dc16280f50c5200d449d80250c0a00e402686df07fe1fc40bd833105862fcc270845281fb0b2c00582c9008a01dc01a80f50a9618144af40f5804a002c16582c9008a01dc91640d58292208a004c0d5001103ce6a2944281d7002c19440e180020cf206fc68510a5036e1a1867681b31aac11340d385d614d2061c61109a902fe3738526810301f404040b7818e5492057c5650a9101fe03f837a815b03ac153407f8016) (q (ReplayFast.packedGroup 6 0x26e0f981ef001607d4031800106e60284045808d0f260d5c443930500de001c25b81a522d6406c8988e5101a6098c8c4408d86ae1e4c0d2862726e21a5437b841909360234197840a811b40447fa8fbc81170dcc03180a100021e4c25b81a5203645ac898808b02922ab4098875f0f7a2aac0d2835914be0c7c081836e81030ac404d87c880c7070400580810562018c0e181070055020604081bb03860dcc03181c1001606940038f6f20ba44c414d808d04a20aea04dc8b90b7502060e181670102059c03181bb0386002c0f9809b046e096c03f409b8e7a49646ae896881034f84a03807e80a70abc3088053055a1ae41e0809b010209c4272416da47e2ab20b3c07f038206ec00581ef254e0ac412d807700720c7201ac16719b200d466d8aa50072335c34d954318ba32bc3d987ea82cf05c459d803519b62a94b3c927f10c605da01ac03526e6331201ac16d19b2059c0bc8cdb154a1a9401a8cd70d024f5c9ec8001167500d60b68cd9154a136c0b3816d19b205e466d8aa500461a943f58c5d0002497c3448b3b0c624f5c66a803525bd05e60b68cd923fa335c340817f0b8a05e422d817b101a4abc36b8aa482ff05b466c932b1b3e059a0bdc16723fa5da466b4179a3fa335c0b68cd925764dbc65e416d807205c466b816709e605e459d4167999a059c59d84b71d99059e0b3951719b1059e0b38cdb02da47f466b416d8d0205b49b68cbc82db05b4403417988fa477c5524177a9361faa0b8c0011549059e0b38cd702e200e466c417182ce335c3fb8cc50fca32f423e935b24fe218c55297f318b9059ea8b8cd902ce1a0465e936d24c6331492993e519a905b60118aa482cf1f9466b82211549058e29b83c709da5c1c22b84e729de124a0aec623233d03b6373844101da128c1fa415b96122bec1b48af6820f394c7a582971ea102ce223844509cd01ee03d800b06e6006c05c86f90c4e143437f850905da0d0c52f407b820e002c00681db06e6001c00d815b00f6090413080b90d0a134404f80b3269a3a7c4428a6f0d364f5c2a9855509ea13dc95b415b8d7a4ad2083c701017707d40ac80bb2826054c1b9800b02ce041a05dc373003602ecaaf80b9013e3ef4173947b217d02ee1b980ba82ab3ef417390be82a7517c287414f8562099a0a6c1890c8d052e20f828e828b50cc46841418306061c82e41398b8a078a091d43327f503460b380d08237217c43691a681ff000405c40f18016001a069c2510db9026e13b809b055d0346091961d02465ef41b9800101e2002c28681230c8e034407f813918de1b4401c97bd000232cc23180d3023504e606881232f7a0dcc09c40ff8daa158400140d181fe002c8cc864704d2143415781232f7a0dcc068831c81e303c468140d18072006c00080d08273000c1758d0281a3038456180d11a8903fe091837301fe2772091c12301d20dcc09c801b0002134402b8fd701c1048e091813906e60502068c36b01a1050600084d101c2015c8e88fd682730dcc0008039063a56f4a02412386e6006a07fc00b01fe041e13a870300160c7401c8107055609d403b4107863a00e40838076821b495411b41078016557c11b823b04ea0abc07483bf00dd027e908866c80d30874101868f240655a49e94023804a008c08384c50005008e164800b004a041c00180230aee0d14000863b08e65954034800b03da3a9c1b88cb302da043404f81d880d3002c01281070006008c2bb847705960f841be82c9001600940838003004615dc1a281232a2e000423996550c760d6437380692485041e8c28023820e008c00580250272065a09ec5070a060252083c00b004a04e4b208a150047008c000800b09360e3c01d802502721efc00580250272041cc128f1520ba06348484107820e000465941078016126c1c780230352002c012813909361efc31d8107000201a204cc7e11359008e01181a5058a009409c87e1001626b2011c00b004a04e42a3813d034a002c0128139058a0b2c0678023004202640e585351bb6118a09ec00b098a0e3a09cc2eb000504de0128380825f573436d412b8ac24612093c3c50a2211e423b806c8033145400c411f81ca03747864061823e0184538411f80be047c3f583ab20a5047e02f811f246229bc343954724ce299442c91c72322494c535411fa582017c373812c80c31b94b9c9373024d017e08f80b90d12017c299812b041221644c1806115ae11f496485fb2a622ab2030c05f0256018408f80b914e226a42998209025e2bcc42f879b0d121b9c2ea82cd05b217fc5748821042e0e4c17781192b4904be42f88170f3604bc5748133881a2ab2097d2f10b8a59b4556412b823e02e4297800d23fa04ac8df8689025e1c4434c86b715520ee4569412fa37e217c3cd83510a5e0034060812f26e62a82097c40d01be08448e09373159d030642f881710c61a7c27980c1051504ae53687110d6e1ad452f8a6522f229ac23e80c10af6123a08fc53300be2bd40309739023e1b9c093c7110d6a013a08fc533023d0186093854f08fa14cc0308abb14de09bc0958159109a2aaa095c05f0a660184b9c8af4824f14cc030811f80be4dcc57a41158e264b0ca2540d9a3fa2ae2030c05f00c2036408a8ab90d0250f442f92db00be2af4b9c8159157214bc0068a9d1e5604769b9854e822b) (ReplayFast.packedGroup 6 0x3fa40be854f0aa620344059279232254e40d8c17f051a2bca092c04102c2042e03f810b0249053e02095c707de01b403f4041814a0dcc6d785eb093607140df800b029e01040038f6d22d2461c82d912f04aa41620a6c14d0f21057e068807e814b00040af812b29e5016e13e88d0806f00dc028c537230900de0009681291a2674a4a8005acaa423cb508007291a01442a6917d0aee001424f9173006e0f5402d912f014a3a7200cc0d101750016002801880ef001403b40e1800a0382079c00501e506be0028f58835b00149df41ab800a31320d4c00516c9069e0028b1a833b00145a0419b800a2bc20cbc0051a99064e0028b7c83230014537418f800a2aaa0c6c00515a906260028aba830f00145764185800a2b220c0c005170105fe0028af482f7001460c4179800a339a0bbc005169d05c60028b7a82db00146294167800a2cba0a4c00516b505060028cf2826300145834115800a2dd2087c00515cd041e0028534820b0c9c01d404182d20102081c005085d03ae017899a81b7150c94783c70a6e08d206bc00501362ebc06b8bb901d611b43188bb30bde036c5db82c50c8e17142eb85d90bb62ed4255869b0a2203fe278877881d7036c04d8baf01d646ec5d540eb81d62eb406b84bd177103ae00280d71772026c5d78bb70fee2ed4340869b01d61b1c5d540eb81362ebc8dd80db81ae2ee45c2863501b62bec1b680ff000a026c5d78bb7078a03aa07fc09b175e11b457d80d7177212142b98537175a28440b98a5e81b7001404d8baf01ae2ee45db81f508da1b0ca7f84f1080e2ed434d93df175a0e6c109932b0915035e8cc809b0a7a2eba04dc0d726e6026a06bc005176e2ee406d80ff10b2499c3f580d7175a01e45d5926324a65c045d940ff800a2edc57d89832cf2297a075cbb50442297a06dcbb901ae2eb40028483176e151405b8bb324a621ac93192af021e2eaa06bc00517722edcaa386891729026e5d680d701362eaa06bc005176e4dbc9b68bb50d0e0d243f5409b975a026c0028bb70ed6078a069c05328090016a8b8004814f02dc16040a38c460f2a050d459006901860308a62813747f45da40878af61aa203dc07b040d020e31a826d042e18742bc82cf0d4e0da4383886f10da21cc70891bd10524c3c485859328b246ac1c3978309020f641cb87c30a5608a41004081842e1f2c3cd938480f75534a87823080d3205c3cd966d2d32037a02fc35302b101761aa8b04805b10140164059859e1a14350812908fa1b2c3d09279020a20f2025c55b29a21f5201fc6ef0de2193432785f3113a0cb2018c03101560ae200fc459209a007c79b403d8f02400a01cc05f000b0014000804a800b012caa18183000a00e40414005800a550c034803f26ca00f2002c00500d2550c01f80590a3e01741858039000600fc20487010072162405591310f3e3c5202ec069007e0164aa1851f0d361c0401c8b33000a1ecc2c4405980b2266401f4059800a550c02e8cad081200e400181e1175202ac02c405d807e515c43592792396012e9b29543007e001401c805c800b00148f880050c5601a401f869b01721a141fc804b00f605644cc8a610c460b7c121976f058a5ca42e9800708b60b04318925310de1f7413f91bc80f700fc034869b01721a1402583f9000a00e4960862305be090cbb782c50ba60cba025c6570cb23bc2002c069007e550c02580b9007e545c380807b034a060c31380050102431410b899914c10206a8793130c810016002854a80f701a405c803f08121a6c01c81590c4e5c2c960821700f6090c1b191a080f70b14066829f0ffa02047718f45028607bc0538c1b22ed012e55a82ed154900fe025808700f6550c03480390d2a550455e80b914e20d0434282d10c4609bc1fc811502b2026c050854f2e0200fc57785c50af65dbc121863302d90286311935d0b46200c2bd87890d7500fe01c80692a8601ec043804b017229c4aa08341157a0b441fc826f022a056404d97012a86021c025803f04860b14197409b957a0b443428ae90af2168c2a780530f8e1714a2d9790811b4c3c181404b80f6012c046808700f61024aa18d0b0d2a000401d862700463254bcd8be7272a028c06d826f1aae104c3db408daa86000401c854d0306021c39887aa800b15140024087810e059425a408780f612d4025c5310095020e0b987aa80f701ec25a80392a2e02d203dd3652a2e1ba4274803900060004aa1877680d34d94aa1803900d229b455c8ac7096a2bcc1fc80b10c0222040c287b725a249fc03d887326ba2b94949854f2e022baa03dce112efe5164bc7824280d3550c01c9517000600040a04059a122525478a4053810601fc000807b00b2020c00d800b000e1e4c03181ef03e606940a7806919f60a0402981bf011a57ac0438257217e3fbc7a2902f0fc60a6c06b820d0ed1023612b934c80a7001c142814f260a3a649a68f070536080c12180532ad901ee02c80830f2607bc26481c503e600040f7806f04c2018c005930510fa01a6538807b14d90166041806303e601a40e2807f00b201b2034c6b30106006c0fa800b03de07cc03f8319000203fc21b814f00d2023401c805e811b39fc861831105ce3f2202fc05f0a69022e8b4829b1ed9020e2a281f303de002c0fa806306e60004050808b011a139c04d808301d5)))) (q (q (ReplayFast.packedGroup 6 0x1054007805d018d01ee055815880db01b40d38125030206741b480170262064c34d870710da1e6c987815902ce0384102840d02e25c7c08a406d8046056201ec1550035005e01e8515002e00f40b3806d0daa04c436786c9033a1b9c0928181004a0e04a7982dd0bc2503c2eb811500f6069c081973b17c901b6092806d0272049c8ca406d807a005c09c9409033a04940c08369034e09d40b380250866503c9b88647029e045410e81310192111c10b806d21520bd47f6404d8632013209cc5050079005e00b81a702ce05dc0ce8125030206bc353882a802f04e40b3803d0d9a1b4c0bb819d026204940c0835f002e10cc08a413982ee04940c0819d06be01fc1a081312cd64b4443992930a5a05c2093c515007b00f484a803d024e282c0928181033a0d7c1b48177034e1b9c13a814f1d9e175201ec127141604940c083a5007a54ac0ce835f06d205dc0d38139271e3b3c2a58c4a829f00941554139824e04940c0803d033a0da40d3835f02ee09d4505837105565a4cab6403d824e01fc0b384ef2c5a1b7c0d4812503020e94505819d06be0da40bb81a704ea4a74098833f026e002cbde961d00ca004c8e28be1007a2f6417a8c14824f049c09c96150dbe05640688691029e14441c79778829f04e436f815901a2049c01d846b005104e62f48127833a059c5058171024e42540d4812503021a8c36f929310da0b3c23e8e6f0bc20452093c1250302282c0b88307063601b40b382cf024e171496781a70272053c436930f1161053e092818114164a4c0b84139843e04940c08a0b02e218c482a886b236e032492a81312a1605da093c06d063611bc1b04125941e04760b2815881ff0bac001848d0025025e04b837881f329b49ef8a6481cb11ac8ec403f82ea5794917803e81b33dac84640bb80fe02ec1bf40878d12021a053c515024d01e603c800d014e145403c800d014e03e42a780d92a261af444f889b0a22076c0fa81f7001602ec54e813f02b204a48028a17000e26f40ab825101ca1d2207cc0d900f2003405395130a12142c3598537092602ec36d40d980f211b400640a780f200342368079001a03640fa853f014e2af40c48ab9092614047c740d9814e062455c868100f2003455e80ff155e187c9b6926327a2153c92993f9029e0b02053c0f900f301e455e80d90312047409c81252e8e029a092c11d024a4db40c4411d80f2047455e412580f22af40c486810d0e2ae41a48ab480f3049455c818900f22abca0888592322049455c869b03121a0438094750e0a494c31a82c10486053caa3854e829f5d0c0a98158824b062403c8aaf024a216493183f91306494c96482c1238e153a092c18900f22abc3f6814d156901e60c4854d00f22ad434392672a8e21642a7919124a60b041e38039139903fe3f28ab90d360624239974713aa17140058a610a22188407f40f9941e0032060c1f50249003e5698001032e003c1aa8bda801f065c007870f16c6008c75081731c56201c049400f96c6065c2a6800f19fa20ec0b28d4e801f1534007404f809e1c42007c0c11a9e013c00740c1832e1c04060814e809301245b1819717b60d5407c809302e62e74058404999fa2f6c0248196829f2d8c0a78d4e818321ac95780c0829f515c66440c1a9362f6a05ed279255e48f205ad3a52f764e8a04dd08f169645a2046c18b0295013e50786af017a013c357808d016a063a046c04f01360234357919900062a2455480c1237d013e0279198828303840ac41258002044e01c9184809f013c357800301721a24167808d0d32045c043d375237e0182027d73923321abc08986b72332023435a86af0dca013c00180b9030a061c1678685010d044e001819a82170c2c00180b8811b283c04686af017b06648cc408d8a9a1ad435786b72332000c046940f058a111c55080b915a62b445328e3d06162054567408d8d5e15348cc80030d6e2994357854d2332000c08586b50d6e1a64569854d04862b44550822b011a0d9c87594072e7608f46b880bc811b02e418582cf237e1e5c42f8ff30119042e2a686af0d6e4664001818c814f029c65440db81b6058a053c0a70126042c67a8141024a0c4c67640a7829e044c678812519da042c67a81410a8a1a1c35393db0d0611ec053414f968a042c67a836b0282049476e8cec8227042c67a814f2532044c06694571689033601280cd065e175c3e4414f824a33b4bae8140824b0494678814d804a5772092c141177618840858cf50d021a9c09285c50ba6179416086311a6a044c1628b9f168a0dac9e78355155d04960a08bbb0c42042c67a8681024a0b0431893432f8d04960a08681021633d4a2d95470125042e0858a0f19d5042e8fe8cf10216024c0a086812e722d146548bbb1e56179ca1e410bacfe5ce45a281070a822aba052c46d0a2101f66ae92a706760ce413d82db1bf90106020807d02c202940fc8520814b126c25080a51cfe16f2052c0410a2a126c0f986af0d25010624f80410ace15ac0858f09086a002c2b080a502c24dc4323806f04c64cb4531410b8082127c2b3856b0ac21194a78860f2c8e16d2020c04100160584092810b2b8e0532085c6e5021504966d780a50016053c09286e71d0a126c0e297630816393a0a7c14f1b5e029424880410016058429090a70f2a003427881db2d66) (q (ReplayFast.packedGroup 6 0xfe016801716862cc434482cf237e0bfc5b388611c221acc28292bd16622ddc5cc9458803700b400b801b0e5e056201dc0a101ad00b6021802d002e1a2401d86eb10b24644487806d0b06005c9ee847b008600b4036805f002e1a2401d86eb10b2464492989830e46551c0ac8801007e000c05b8b4680db017c00b806d007e0562036c0170d1200ec37588592322494caa3933b168d017e02f80168077005c2f785f100be01fa016c01700861a240ac942510b2260c8c8802d253201b40ac86e7002e551c3918b1302de00ea036c01700860564a128859232200b494c89830dce01b4391816f1aba2c5c01dc275281e118c01d406d802e010c0ac951d284901a601182ab0a0a3814ab7402d802e010c0ac942510b246444c188611c221a24aa3872324a605bc6ae86e701ae2cdc59e970728b601f413a85c500d24a74157945905b600b401a85950541019e183852c8087050400b806716524cf442c91910d0e010c058954724a62c948e38b2a80cf010c05884331616005c58f929910d64abc99e946d1652540459140438a3e005c0ac947f10b2464457c86bd00062c7c94c8b0b003601a4447925504ae53c4996403b820e00ba00bc03b002e029201dc167033a01b40a4807b10da205c9878017032618a40118043059e1a14185966d0b8a4bc4a9d81150076171c0f28171035250bc321822501da019ca078369034d01ee31480432532134c0d3406d87f201b408a861b081206740218131017a0da40d38167018a503c10b948d00f63b8a05ec13100da04542bc802300860674353919f0caa069a036c02300861894b8f8787035601b2056c6810d1202c2020c04101ad02960d68042812b008c76a40918a760442043c3f90c6a1c2c43592790a4a195c329815c810b05440bf407fa84602f442c886b13064732039c49902d501460c68129031d00f60288192804b003c9c18ac68047008c009800b098a0292011c02505920b2c01184c100fd008e039803d0046002c8c9815880e700f4048800b004a025409a9736804b0094266807e807b024409e800b017e00f42a28a3301ca025201ec00b06fa00f406380950286002c16582c9058a024409e80bf010a01cc2a69373096e008ca1c897f0cd219bc05681832abe0cdc90f89c506fa0e840ef80c90f32021a064ca2502b6006c07d8ff31e363aac8508f90818f024409e800b05960b24162808508d60ef44e294390cde37ca042c121018d01ce04880850a6e01ca042c091027a02fc01182c90596002c07280c709ce021400640c789820df205fc2c505961f84bfc964b078605f403b403d810a008c0489373058a090c05c813d2422006c03b80f32abe487c01e836d02b205f401c838909590216048813d05920b2c005851108e602bc03f83e30ae21304042927527f902b601c93c2810f421c7de90110776021c0d04091801601dc02780bf015a029404840ad8046002c05640bf804a0b24005898e815b0e3c01c409780fe004c1c04087a70e455a023d52b1ab501061b583671725008603180e927ea00840674027838e025a00ac667070213bc02380408027021c03481a5018202fc1b8800b018e004c7b3814b1456005406440138dce069405686090026464c6ae929d12923d24277844701a5004e37380ad29e207fc22380d30026036c97e8c8f004e270c66940db820e03fc4dc842b00c9004e55680271456004a069c00303322bcc05c8aad0616009c4a48be8819300e404d40c7817e031c001808700d2030455e8af302fe2ab453886812f2d021e03480bf06e2008c01282c50172090c1b6944f224621ac95780870336042c0c740c780160dc409b4069818e0b140128023056a0d0405c82430c6a135c382886f10da21ac3c492af010e066c0c8826d23f6043c312818f0d2e01a2063c0250046030405f819902b206c42a28ad68183013c03b40bf8046044a039c0230019014e0208053003a05a4282813b03f501360da901a80830104039804d003a05a40fd80e9280a002c03b8bef2d26043415880c6809b0104039801d009a02fc4df803921de01dc00580c128f20714121808b000d02fe1d68073803a01ca020c001008200745f7892480830074492869102d207ec07780e926c6010406480d30d6202fc22a8f7d07fe041c5e740d382d24d8c0fd80e912fa42f2064c1830191032e8b58f6f0372406a064c01d02d207ec07780411e7d031e98e8242809b01345078018809b05a402680f707de01bc18c804d07de534c07b816901a601ba02dc0e71fad00b6065802c809b05a4026944d00b6191a026c05300e607cc0264073a9a6002c9b8405b84d205a4a604043824a060201bcb5d230a4dbc29b8b66800b1a0401b869b02b250d40b788d1000a490a01bc00b006e181c90e9184806f39fc021843900ba00dc5ac86810256283c5ae95470ada024a021c0ef00e500de01b812b008500de2048159006e340cb9881f0806f102402d8f132e6200da02dc01b032a5ef482d4043a302002c00381db068251b443088630fba1dc47c497ad00b604640ac943320320344a4b81a3008622cc89780dd0579016e8c0854d07f251b442c89831f92040443087dd2f5a10248d1935d02de016cad3405d8fee1af4a89805c80a301743fb8b7f00a202bc24280f516e6499c42c919101b6494c5bc405d80ba10545bf405d82b2) (ReplayFast.packedGroup 6 0x1c006819b0012471cb498068801f002400280070182003c0bf400d8012001400380c102fe0034007c36b031d00360048007018205fc03b86e7032200340b7801b001e152c01c947510de00842318185010e090c015940f007618942c0403b804603144a7402b80ee53c4a07402180ee1b9c00380c102fe06441358275048618d4010810f0af218748de8025825a0612010c07704ea090c13d80090036001400381912e02061c05181852dd22734a7895eb0f19003e004800d02de006c0038077000a03040bf819108da14dc175818d001e00843048275048618d45c3886f004a043c969818701461fa40c24025800e06442bc861d237a1e3c0c24021800e03040bf869b0e12001c03b86e708c60614006816f0012006c29b818d08fa4e5c435400f800e0634060817f0d36002400285f90e0e21b4987818f0f5202e2006c6bd00ee1b9c00680230042009401c800f139a414c234846300d65e841de83c707565b52012c0230012140429b846d0a22006c4ee893e804301dc373827508c6003e003818507f203040bf869b27d9003605c8009000a001c0c68059031d002603b8d47000e03040bf8191031e00240cd80b9019a05341218083021d002600380c102fe00240c68039031e008c0c8853924ae061412182c7010d0026003818f001a13cc004886d102e038a004c023000e03040bf808524d9001e003800f00ce1c04010854b0225001e033805d068202e43448007078a00ac310800904865c643c780248013001c1e2802b0c4201740fc802100ee02e434483410046019c37391bb111e0f2401282572c324cb4318803b15a225d4562400780ee008c007800500c2090c3c3940f111e1894a788381018a029c01594e9000e4cb40049192804b0084012406180ce003c01080b90046001431a836d0702029c2c2802b2e2e1c1a02ec0670e02017201dc0230c42003c002807700ce5c7c05c80ad00f259ccb3a886104863844a07803b088e1dea007c02100fa299400783510171003e010807700c201f45328621001e008c03392572e32090a03ec06100ce02b4aa3406181721a240339547004202e434480671542299431083510cc20334121402b804203e4033402180ee019c030802b001a1fdc03f82430f0e185c0108859130601f4391407f80ce0014a27880f00fb05bc022c537003500ae03080050a9a00e405c807d008a00ac121404580ce018413a969309ae008c0348045230901f6344854d0072019c00286e7286e4f6c08d816f08f6196c00d802b0486503c13a92a708c6160494e83410b4e18943339675006a020406b402b80ce0db4b39802a80c302e4033807d09ae50dc0b7807f06820d4495380d700c20b1c658407f80ce01f426b868927b650dc291802300fe021631a92570485019e03b804f01162bbc0338af300465c7c5748a71017203cc042885f0f3604ca045c0670b5229c40458ae92f22163c05c408b8046189483e808510b2260c43080770c4a16a4011808b0486128c13a83f705562094939929c8117019c01c925114e22bcc34e80230c66028c56597a126b22732033c0b900ce2bbc04585c50bc22ba42c78a7080cf2ab405c82cf00465c7c5748a7100ce2832045caad01720b3c34486ab010a12ec08b8ad680ab09d40fb800b003207e436f80551c0a0aaa03ec0910dce00e417d402b99620182004c2eb001215dca759019211e051c15a854d1b561dd43a6877d00be3f22004c07d00ee111c00482b524aa00ac175808a80fb0014223856305d6026a004c4470ac60bac004809b0009002603d84470ac60bac0e4854d012a008c9088fa120da3d3c0048ff880f70004223856305d65a5cb77800528663d9a03cc0ad0dd901ce065800480df0db41b5817a80af06940a280ea809b0bac00d403d8bb617640374021815a1baa00fd29d0c1209d433f401b809a50cc00f849d20ba006c002401fa2d6007c5078011009a4174002803d0042006a01ec005007a01e2026d05d000a01348b54021804209d4036403d86ca1cc2008ce85003e1f54002803d01b2001401e8073002100f602b803d003e02bc6184057807a553c00f403d807a015c00f94090925015e03b844500f6521c01e401fa30a00e400f8057286600142a394f11209015e00f807700ae01dc00f940512fa378c029837300fa02943338410814b100c4be94051bc6002ca1981230962041c2158644803f001480b803d000a007c11794f11e7e00e2050c441278101f6a49809680f7184c13a80c308a101b62ad97bb27e9017e90897bd0701017601180ba808700147b394f1041e1c8201fc1a5120631941b38c08807b491c0e98004806f008c1bf402d935a001200dd16b036e3dba00bd4f12475001600d8a0f0036005c00288e702b200b45ae802300ba001c01e8681006e4dd4057848510c6191c07a81db003a1dc42e28b772f5e092c584949501560d5410b9497023e3c3c0cf839514b500b63c7801a800b006c00b805d007a1e3c0028023003611b432385c520fa189430b93c10f1e005c02e803d0d361a04003854d05d61214aa386eb0ef20564770845103ee07e4430885f023e0ebc6c68cdd2bae1f7492888170f6209042ed88350afe23745ab8b0302ae11fc768401b823a00b400b8b4316622c248df885f102e1e6c00d8341007e2dfc06f840d2cda08445bb85c52c6d))) (q (ReplayFast.packedGroup 5 0x6c0039825174250cc2238cc68013013c006801d004a001400480410c4200fc003800f020a4edc431877106821b9c008816f066a463423180128023003c006801d004a001c00c80110006025c01082db253a18241e94021800a001c9c893a300ea331a00ec03700330064007800d009e0094002801d00a6001c00186df0bc200fc00480410b8a163c01a836b06ce312200ec0d1000d00660068025003600144ee80cb004a156c00d400f804a008400e800f001a00649f781f916390066016804f0031008600e800f06e6001c0008005003626b40028373004e4e2200ec00f000e000400d8005001a00744ee80cb001e001c000801b001a156c00ec00501320e02007c00f001a001c17580010a6e001404680570912010a009cf1f2fb9003e29b81f5000a15740fb800d027e003c4ee92ec801f07dc0fa8537027e0014006805b0aba00140038fd7006648ea006c00d0016009413a800f016a007404b801300420112007c00d00160094002800f0026008401d8cc68043001c0059641004201ec19240218016012a009c00b05d60162007c00d0016004c04b92a7000e590404f8460801b00940028275001e0084006802b2f7a08fa015c02100a6001c0688025001e501413a802b00620aac3c396271d6a17b2018c025000e000c00d878724ea17b2015c02100a6001c0688025001e25f4a028275001a00ac001806101d253c40fd82ab0286095c3c380a10c4a00e405984450c6e3e6cb9a8053052a03c4216808f0092024c48a80a90156241c01840398862191c2db84508057008400380d100a60192010c05d001e0084012804f0a96001c00180252d2600e4015401d867e521a007c01d001e0086012801b24aa009c01e401d8a6e003c012804724aa014401d400f804a013c00e800f2d260154010400f83f207dc13a8025003659c41559185015e003a030c02500e50176003815f06fd016600d804b800a012c9c4405185d600940218006807b00949c480048077009413a801b253a001ca7882eb1d4e111c2e1851080731acc009850524aa0274013844f01f900ae0128275009e006c6ae92a7253a001c001854b0026199c3378505111e471c40240258002001a010c0072d26002c001810903ee07e4447800f8c8e00f4702400d80c601b2004c06f02da0d9c0bc4007801e001c006819b00121f940c280c102fe1fdc0c6847d26b649fc4389293045a061a004c007001a066c0048005018205fc03b86e7032200e4010824306da00ac8e38187252621bc05180248057001c060817f001200ac0024021800e002400280c102fe0084015c54b0036063c028833f06d64042010c07704ea) (q (ReplayFast.packedGroup 3 0x14c02f86df09de58742fa85d50d222fbc09790ff201e447c7dc91611e0a42ec8aa80dd07a20352008c02306fe008c00681a5089a0034199800f0006069402786e700220034011805f29e2001c004925a8023073c4b84003801e0024003800322d500360d2800d009a00447eb8013034a001c01980ea8027005c0034011801a069402281a528660024a49881b000d00360d28009009e1b9c003801b00e20784006854b2106001c0d2801b00061acc188802f133a02249cf400d800e069400d80030dce008c00680d1280a25f400a801f0822378c7eb400d834a006c003802300060024038800d026e0744014400d834a) (ReplayFast.packedGroup 1 0x7000201dc00281a52d26003493a80030022001c068800f12fa156c00580090dce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36800 : (runProg 6 (evenMask 217) (s36800,get4 s36800 0) p36800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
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
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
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
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h86 h90 h91 h95 h96 h103 h106 h109 h120 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s36800 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R Z7239 u95 95),(R u1 Z4 1)⟩,⟨Z833,Z4616,Z833,Z833⟩,⟨(R u117 Z1903 117),(R Z5201 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6362,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z3977 u78 78) u86 86),(R Z7456 u95 95),(R u68 Z172 68)⟩,⟨Z1087,(R Z4779 u78 78),Z1087,Z1087⟩,⟨(R u57 (R u45 Z2102 45) 57),(R Z5362 u90 90),(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u57 Z2947 57),(R Z6702 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4142 u86 86),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u1 Z396 1)⟩,⟨Z1364,(R Z4915 u86 86),Z1364,Z1364⟩,⟨(R u106 Z2269 106),Z5558,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3211,(R Z6851 u95 95),Z3211,Z3211⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4303 u90 90),(R (R (R Z7845 u46 46) u64 64) u128 128),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5056,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6018 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3503,(R Z7059 u95 95),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,Z7297,(R u65 Z28 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z4686,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1961,Z5228,Z1961,Z1961⟩,⟨(R u53 Z2762 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z225,(R Z3996 u78 78),Z7510,Z225⟩,⟨Z1153,(R (R Z4804 u78 78) u91 91),Z1153,Z1153⟩,⟨(R u106 Z2178 106),(R Z5411 u90 90),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3003 57),Z6737,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4184 u86 86),(R Z7703 u95 95),(R Z466 u42 42)⟩,⟨Z1450,(R Z4938 u90 90),Z1450,Z1450⟩,⟨Z2293,Z5674,Z2293,Z2293⟩,⟨Z3333,Z6903,Z3333,Z3333⟩⟩,⟨⟨(R Z677 u46 46),(R Z4346 u91 91),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u106 Z1743 106),(R (R Z5083 u86 86) u90 90),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2608,(R (R Z6098 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3574,(R Z7114 u46 46),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3839,(R (R Z7361 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z970,(R (R Z4733 u78 78) u86 86),Z970,Z970⟩,⟨(R u103 Z2007 103),Z5284,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R u120 (R Z2907 u119 119) 120) u128 128),(R (R Z6532 u64 64) u128 128),(R (R u120 (R Z2907 u119 119) 120) u128 128),(R (R u120 (R Z2907 u119 119) 120) u128 128)⟩⟩,⟨⟨(R Z306 u39 39),(R Z4043 u78 78),(R (R Z7545 u64 64) u128 128),(R Z306 u39 39)⟩,⟨(R u120 Z1215 120),(R Z4842 u78 78),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2213,(R Z5453 u91 91),Z2213,Z2213⟩,⟨(R Z3073 u64 64),(R Z6775 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z545 u91 91),Z4228,(R (R Z7753 u64 64) u128 128),(R Z545 u91 91)⟩,⟨Z1500,(R Z4964 u91 91),Z1500,Z1500⟩,⟨Z2437,Z5797,Z2437,Z2437⟩,⟨Z3382,(R Z6943 u47 47),Z3382,Z3382⟩⟩,⟨⟨Z736,Z4398,Z736,Z736⟩,⟨Z1799,(R Z5109 u86 86),Z1799,Z1799⟩,⟨Z2663,Z6194,Z2663,Z2663⟩,⟨Z3620,(R Z7148 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3877,Z7398,(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),(R (R Z4754 u78 78) u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z5324 u90 90) u91 91),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u121 Z2931 121),(R (R Z6650 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4114,(R (R Z7596 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1299,(R Z4888 u78 78),Z1299,Z1299⟩,⟨Z2234,(R Z5502 u91 91),Z2234,Z2234⟩,⟨(R Z3104 u128 128),(R Z6803 u47 47),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4260 u90 90),(R (R Z7788 u47 47) u95 95),(R u68 Z583 68)⟩,⟨Z1567,Z5024,Z1567,Z1567⟩,⟨Z2487,Z5856,Z2487,Z2487⟩,⟨Z3430,(R (R (R Z7008 u64 64) u95 95) u128 128),Z3430,Z3430⟩⟩,⟨⟨Z762,Z4494,Z762,Z762⟩,⟨(R u68 Z1848 68),(R Z5172 u86 86),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2703 120),Z6298,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3689,Z7197,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R Z7253 u46 46),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z4654,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,(R Z5207 u90 90),Z1924,Z1924⟩,⟨(R u117 Z2741 117),Z6378,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z3982 u78 78),(R (R Z7478 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1093,(R (R (R Z4784 u78 78) u90 90) u91 91),Z1093,Z1093⟩,⟨(R u121 Z2123 121),(R Z5387 u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2953 57),(R (R Z6712 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4156 u86 86),(R (R Z7677 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1396,(R Z4920 u86 86),Z1396,Z1396⟩,⟨Z2273,Z5570,Z2273,Z2273⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6859 u46 46),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4307 u90 90),(R (R (R Z7852 u47 47) u64 64) u128 128),(R Z651 u109 109)⟩,⟨(R u65 Z1689 65),(R Z5061 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,Z6034,Z2576,Z2576⟩,⟨Z3531,Z7072,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R (R Z7306 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z928,Z4697,Z928,Z928⟩,⟨Z1966,Z5233,Z1966,Z1966⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6478 u46 46),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z243,(R Z4014 u78 78),(R Z7519 u47 47),Z243⟩,⟨Z1161,(R (R Z4810 u78 78) u91 91),Z1161,Z1161⟩,⟨(R u106 Z2182 106),(R Z5419 u91 91),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3013 57),(R Z6745 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z512,(R Z4189 u90 90),(R Z7723 u46 46),Z512⟩,⟨(R Z1470 u61 61),(R Z4946 u90 90),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z5679,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3351,Z6910,Z3351,Z3351⟩⟩,⟨⟨Z707,(R Z4362 u91 91),Z707,Z707⟩,⟨(R u106 Z1752 106),(R (R Z5088 u86 86) u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2613,Z6114,Z2613,Z2613⟩,⟨Z3579,(R (R Z7127 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3858,(R Z7365 u95 95),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z980 4),(R Z4737 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2014 103),Z5302,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u57 Z2914 57),Z6562,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u103 Z317 103),(R Z4052 u86 86),(R Z7569 u95 95),(R u103 Z317 103)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R Z4847 u78 78),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2219,(R Z5478 u91 91),Z2219,Z2219⟩,⟨Z3086,Z6782,Z3086,Z3086⟩⟩,⟨⟨(R u4 Z554 4),Z4242,(R Z7764 u46 46),(R u4 Z554 4)⟩,⟨Z1508,Z4972,Z1508,Z1508⟩,⟨(R u103 Z2447 103),Z5805,(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨Z3390,(R Z6967 u46 46),Z3390,Z3390⟩⟩,⟨⟨Z744,Z4412,Z744,Z744⟩,⟨Z1815,(R Z5114 u86 86),Z1815,Z1815⟩,⟨Z2675,(R Z6222 u47 47),Z2675,Z2675⟩,⟨Z3637,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3881,(R (R Z7422 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u68 Z1016 68),(R (R Z4762 u78 78) u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u120 (R u103 Z2059 103) 120),(R Z5331 u90 90),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u121 Z2935 121),(R Z6662 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4120,(R Z7603 u95 95),(R u68 Z365 68)⟩,⟨Z1309,(R Z4893 u78 78),Z1309,Z1309⟩,⟨Z2238,Z5523,Z2238,Z2238⟩,⟨Z3158,Z6823,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z590 68),(R Z4280 u90 90),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u68 Z590 68)⟩,⟨Z1571,Z5036,Z1571,Z1571⟩,⟨Z2495,Z5868,Z2495,Z2495⟩,⟨Z3446,(R (R Z7030 u64 64) u128 128),Z3446,Z3446⟩⟩,⟨⟨Z780,Z4507,Z780,Z780⟩,⟨(R u68 Z1857 68),(R Z5178 u86 86),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2709 120),(R Z6314 u95 95),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3716,Z7202,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R (R (R Z7264 u64 64) u95 95) u128 128),(R u1 Z16 1)⟩,⟨Z864,Z4666,Z864,Z864⟩,⟨(R Z1945 u46 46),(R Z5215 u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2750 117),(R (R Z6400 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z3987 u78 78) u90 90),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1101,(R (R Z4792 u78 78) u90 90),Z1101,Z1101⟩,⟨(R u106 Z2166 106),(R Z5400 u90 90),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6718,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4166 u86 86),(R (R Z7687 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1410,Z4925,Z1410,Z1410⟩,⟨Z2278,Z5576,Z2278,Z2278⟩,⟨(R (R (R Z3259 u95 95) u119 119) u128 128),(R (R Z6878 u46 46) u47 47),(R (R (R Z3259 u95 95) u119 119) u128 128),(R (R (R Z3259 u95 95) u119 119) u128 128)⟩⟩,⟨⟨Z657,(R Z4311 u90 90),Z657,Z657⟩,⟨Z1706,(R Z5071 u86 86),Z1706,Z1706⟩,⟨Z2583,Z6050,Z2583,Z2583⟩,⟨Z3540,(R (R Z7081 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3806,(R Z7323 u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨Z941,Z4704,Z941,Z941⟩,⟨Z1970,Z5252,Z1970,Z1970⟩,⟨(R u53 Z2817 53),(R Z6498 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4025 u78 78),(R Z7528 u47 47),(R (R Z275 u78 78) u86 86)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z4817 u78 78),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u106 Z2186 106),(R Z5426 u91 91),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z3027 121),(R Z6755 u95 95),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z518,(R Z4196 u91 91),(R (R (R Z7731 u47 47) u64 64) u128 128),Z518⟩,⟨Z1478,(R Z4951 u90 90),Z1478,Z1478⟩,⟨(R u106 Z2386 106),Z5693,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3357,Z6919,Z3357,Z3357⟩⟩,⟨⟨Z713,Z4373,Z713,Z713⟩,⟨(R Z1787 u39 39),(R (R Z5096 u86 86) u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2639,Z6162,Z2639,Z2639⟩,⟨Z3589,(R Z7137 u95 95),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3862,(R (R (R Z7369 u64 64) u95 95) u128 128),(R u4 Z145 4)⟩,⟨(R u4 Z987 4),(R Z4745 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R u103 Z2024 103) u119 119),Z5311,(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,⟨(R u57 Z2920 57),(R (R Z6592 u47 47) u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z334,Z4066,(R (R Z7577 u64 64) u128 128),Z334⟩,⟨(R u57 Z1242 57),(R Z4871 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2223,(R Z5492 u91 91),Z2223,Z2223⟩,⟨Z3093,(R Z6789 u46 46),Z3093,Z3093⟩⟩,⟨⟨(R u4 Z561 4),Z4248,(R (R Z7772 u46 46) u95 95),(R u4 Z561 4)⟩,⟨Z1518,Z4978,Z1518,Z1518⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5816,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3417,(R Z6979 u47 47),Z3417,Z3417⟩⟩,⟨⟨Z753,Z4416,Z753,Z753⟩,⟨(R u4 Z1827 4),(R Z5135 u86 86),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2692 u56 56),(R (R Z6232 u64 64) u128 128),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3645,(R Z7179 u95 95),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3885,(R Z7435 u95 95),(R u68 Z164 68)⟩,⟨(R u53 Z1038 53),(R (R Z4767 u78 78) u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u120 Z2068 120),(R Z5337 u90 90),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2939 121),(R Z6678 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4126 u86 86) u90 90),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1344,(R Z4901 u78 78),Z1344,Z1344⟩,⟨Z2242,Z5529,Z2242,Z2242⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z6836 u47 47),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z602,(R Z4290 u90 90),(R (R Z7811 u64 64) u128 128),Z602⟩,⟨(R u96 Z1643 96),Z5041,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2503 u128 128),Z5966,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3456,(R (R Z7036 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨Z791,Z4594,Z791,Z791⟩,⟨(R u68 Z1863 68),(R Z5184 u86 86),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2724 53),(R Z6334 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3724,Z7217,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z885,Z4674,Z885,Z885⟩,⟨(R Z1950 u46 46),(R Z5220 u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2758 53),Z6422,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z3992 u78 78) u91 91),(R Z7492 u95 95),(R u65 Z213 65)⟩,⟨Z1135,(R (R Z4797 u78 78) u90 90),Z1135,Z1135⟩,⟨(R u106 Z2174 106),(R Z5406 u90 90),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2999,(R (R Z6730 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z440,(R Z4178 u86 86),(R Z7697 u95 95),Z440⟩,⟨(R u96 Z1438 96),Z4934,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u106 Z2282 106),Z5584,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3317,(R Z6897 u46 46),Z3317,Z3317⟩⟩,⟨⟨Z664,(R Z4322 u91 91),Z664,Z664⟩,⟨Z1735,(R (R Z5076 u86 86) u90 90),Z1735,Z1735⟩,⟨Z2601,Z6074,Z2601,Z2601⟩,⟨Z3563,(R Z7098 u95 95),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3830,(R Z7344 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨Z966,Z4726,Z966,Z966⟩,⟨Z1974,Z5279,Z1974,Z1974⟩,⟨(R u120 Z2898 120),Z6514,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z281,(R Z4038 u78 78),(R (R Z7535 u46 46) u95 95),Z281⟩,⟨(R Z1205 u56 56),(R Z4823 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2198,(R Z5445 u91 91),Z2198,Z2198⟩,⟨(R u121 Z3039 121),Z6766,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4217,(R (R Z7738 u47 47) u95 95),(R Z540 u91 91)⟩,⟨(R Z1496 u95 95),(R Z4959 u91 91),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2433,Z5705,Z2433,Z2433⟩,⟨Z3375,(R (R Z6931 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z722,Z4386,Z722,Z722⟩,⟨(R Z1791 u39 39),(R (R Z5101 u86 86) u91 91),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2659,Z6174,Z2659,Z2659⟩,⟨Z3595,(R (R Z7142 u47 47) u95 95),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3873,(R (R Z7392 u46 46) u47 47),(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),(R Z4750 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R u103 Z2029 103) u119 119),(R (R Z5318 u90 90) u91 91),(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,⟨(R u57 Z2927 57),(R (R Z6626 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4098,Z7586,(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R Z4883 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2228,(R Z5497 u91 91),Z2228,Z2228⟩,⟨(R Z3100 u128 128),Z6796,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4254 u90 90) u91 91),(R (R Z7783 u46 46) u95 95),(R u68 Z574 68)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),Z4999,(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨Z2481,Z5844,Z2481,Z2481⟩,⟨Z3424,(R Z6997 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R Z757 u95 95),Z4478,(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R u4 Z1834 4),(R Z5159 u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2698 120),Z6273,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3671,Z7189,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3926,(R Z7449 u46 46),(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),(R Z4772 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u120 Z2076 120),(R Z5357 u90 90),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2943 121),(R (R Z6688 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4132 u86 86) u91 91),(R Z7649 u47 47),(R u68 Z379 68)⟩,⟨Z1351,(R (R Z4905 u86 86) u90 90),Z1351,Z1351⟩,⟨(R Z2264 u42 42),Z5553,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3206 u128 128),(R Z6845 u47 47),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z620,(R Z4294 u90 90),(R (R (R Z7829 u46 46) u64 64) u128 128),Z620⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5048,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5990,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3472,(R (R Z7052 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u96 Z804 96),Z4604,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z5192 u86 86),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u53 Z2729 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3729,(R Z7234 u46 46),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,(R Z7245 u47 47),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),Z4618,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1907 117),(R Z5202 u90 90),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2738 117),(R Z6366 u95 95),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z3978 u78 78) u86 86),(R (R Z7457 u46 46) u95 95),(R u68 Z173 68)⟩,⟨Z1088,(R Z4781 u78 78),Z1088,Z1088⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5383 u90 90),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2948 57),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4144 u86 86),Z7662,(R u1 Z398 1)⟩,⟨Z1365,(R Z4916 u86 86),Z1365,Z1365⟩,⟨(R u106 Z2270 106),Z5566,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3229,(R (R Z6852 u46 46) u95 95),Z3229,Z3229⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4304 u90 90),(R (R (R Z7847 u47 47) u64 64) u128 128),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5057 u86 86) u90 90),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6025 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3505,(R Z7064 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3792,(R Z7298 u95 95),(R u65 Z29 65)⟩,⟨(R (R Z916 u86 86) u90 90),Z4688,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1962,Z5229,Z1962,Z1962⟩,⟨(R u53 Z2763 53),(R (R Z6448 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z228,(R Z4001 u78 78),(R (R Z7511 u64 64) u128 128),Z228⟩,⟨Z1154,(R (R Z4806 u78 78) u91 91),Z1154,Z1154⟩,⟨(R u106 Z2179 106),(R Z5415 u90 90),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z3010 57),Z6738,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4185 u86 86),(R (R (R Z7704 u64 64) u95 95) u128 128),(R u106 Z470 106)⟩,⟨Z1455,(R Z4940 u90 90),Z1455,Z1455⟩,⟨(R u45 Z2313 45),Z5675,(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨Z3335,Z6904,Z3335,Z3335⟩⟩,⟨⟨(R Z678 u46 46),(R Z4350 u91 91),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u106 Z1746 106),(R (R Z5085 u86 86) u90 90),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2609,(R (R Z6100 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3575,(R (R Z7117 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3840,(R Z7362 u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z973 4),(R Z4734 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2008 103),Z5295,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u120 (R Z2908 u119 119) 120),Z6538,(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩⟩,⟨⟨(R Z307 u39 39),(R Z4044 u78 78),(R (R (R Z7563 u46 46) u64 64) u128 128),(R Z307 u39 39)⟩,⟨(R u96 Z1216 96),(R Z4843 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2214 u47 47),(R Z5474 u91 91),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3074 u64 64),(R (R Z6778 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z546,Z4229,(R (R Z7758 u64 64) u128 128),Z546⟩,⟨Z1505,(R Z4965 u91 91),Z1505,Z1505⟩,⟨(R u103 Z2444 103),Z5799,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3384,(R (R Z6945 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z738,Z4400,Z738,Z738⟩,⟨(R u103 Z1802 103),(R Z5110 u86 86),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2665 u119 119),Z6206,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3632,Z7150,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3878,(R Z7402 u95 95),(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),(R (R Z4756 u78 78) u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z5325 u90 90) u91 91),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u121 Z2932 121),(R (R Z6652 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4116,(R Z7597 u95 95),(R u4 Z352 4)⟩,⟨Z1300,(R Z4889 u78 78),Z1300,Z1300⟩,⟨Z2235,(R Z5506 u91 91),Z2235,Z2235⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6805 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4265 u90 90),(R (R (R Z7790 u64 64) u95 95) u128 128),(R u68 Z586 68)⟩,⟨Z1568,Z5026,Z1568,Z1568⟩,⟨Z2489,Z5860,Z2489,Z2489⟩,⟨Z3441,(R (R Z7015 u64 64) u128 128),Z3441,Z3441⟩⟩,⟨⟨Z771,Z4502,Z771,Z771⟩,⟨(R u68 Z1851 68),(R Z5175 u86 86),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2704 120),Z6302,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3691,(R Z7198 u46 46),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3758,(R (R Z7256 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z4656,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,(R Z5208 u91 91),Z1928,Z1928⟩,⟨(R u117 Z2747 117),Z6382,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3984 u78 78),(R (R Z7482 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1097,(R (R Z4785 u78 78) u90 90),Z1097,Z1097⟩,⟨(R u121 Z2125 121),(R Z5388 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2955 57),Z6714,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4162 u86 86),(R (R Z7681 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1398,(R Z4921 u90 90),Z1398,Z1398⟩,⟨Z2274,Z5571,Z2274,Z2274⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z6868 u64 64) u128 128),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z653,(R Z4308 u90 90),Z653,Z653⟩,⟨(R u65 Z1692 65),(R Z5064 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2580,Z6038,Z2580,Z2580⟩,⟨Z3533,(R Z7073 u95 95),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,Z7307,(R u65 Z33 65)⟩,⟨Z935,Z4698,Z935,Z935⟩,⟨Z1967,Z5234,Z1967,Z1967⟩,⟨(R u117 Z2784 117),(R Z6482 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z248,(R Z4016 u78 78),Z7520,Z248⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z4811 u78 78) u91 91),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u106 Z2183 106),(R Z5422 u91 91),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z3014 57),(R (R Z6747 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z514,(R Z4190 u90 90),(R Z7724 u47 47),Z514⟩,⟨(R Z1471 u61 61),(R Z4947 u90 90),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z5690,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3352,(R Z6913 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z708,(R Z4364 u91 91),Z708,Z708⟩,⟨(R u106 Z1755 106),(R (R Z5090 u86 86) u91 91),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2623,Z6130,Z2623,Z2623⟩,⟨Z3583,(R Z7128 u95 95),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3859,(R (R Z7366 u46 46) u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z982 4),(R Z4739 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2016 103),Z5304,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u57 Z2916 57),(R (R Z6566 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u103 Z323 103),Z4056,(R Z7574 u46 46),(R u103 Z323 103)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z4848 u78 78),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2220,(R Z5479 u91 91),Z2220,Z2220⟩,⟨Z3087,Z6783,Z3087,Z3087⟩⟩,⟨⟨(R u4 Z555 4),Z4245,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1509,Z4974,Z1509,Z1509⟩,⟨(R Z2450 u109 109),Z5806,(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3412,(R Z6968 u47 47),Z3412,Z3412⟩⟩,⟨⟨Z746,Z4413,Z746,Z746⟩,⟨Z1818,(R Z5129 u86 86),Z1818,Z1818⟩,⟨Z2680,Z6226,Z2680,Z2680⟩,⟨Z3641,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3882,Z7428,(R u68 Z161 68)⟩,⟨Z1023,(R (R Z4763 u78 78) u86 86),Z1023,Z1023⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z5333 u90 90),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u121 Z2936 121),(R (R Z6670 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4122 u86 86),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u68 Z366 68)⟩,⟨Z1310,(R Z4895 u78 78),Z1310,Z1310⟩,⟨Z2239,Z5525,Z2239,Z2239⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z6825 u46 46),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4286 u90 90),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u68 Z592 68)⟩,⟨Z1572,Z5037,Z1572,Z1572⟩,⟨Z2498,Z5872,Z2498,Z2498⟩,⟨Z3451,(R (R Z7031 u46 46) u47 47),Z3451,Z3451⟩⟩,⟨⟨(R Z783 u32 32),Z4508,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u68 Z1859 68),(R Z5180 u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2710 120),Z6322,(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3718,(R Z7206 u95 95),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,(R (R Z7282 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z877,Z4668,Z877,Z877⟩,⟨(R Z1946 u46 46),(R Z5216 u91 91),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2751 117),Z6406,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z3988 u78 78) u90 90),(R (R Z7488 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1102,(R (R Z4793 u78 78) u90 90),Z1102,Z1102⟩,⟨(R u106 Z2167 106),(R Z5401 u90 90),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2977 121),(R Z6722 u95 95),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4169 u86 86),(R Z7688 u95 95),(R u65 Z430 65)⟩,⟨(R Z1415 u32 32),Z4928,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2279 106),Z5578,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R (R Z6880 u46 46) u64 64) u128 128),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z658,(R Z4312 u90 90),Z658,Z658⟩,⟨Z1712,(R Z5072 u86 86),Z1712,Z1712⟩,⟨Z2585,Z6054,Z2585,Z2585⟩,⟨Z3545,Z7082,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3808,(R (R Z7331 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z950,Z4706,Z950,Z950⟩,⟨Z1971,Z5256,Z1971,Z1971⟩,⟨(R u53 Z2819 53),Z6502,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4026 u78 78),(R (R Z7530 u64 64) u128 128),(R Z277 u86 86)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z4819 u78 78),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u106 Z2187 106),(R Z5428 u91 91),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z3028 121),(R (R Z6763 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z520,Z4198,(R Z7735 u95 95),Z520⟩,⟨Z1479,(R Z4952 u91 91),Z1479,Z1479⟩,⟨(R u106 Z2391 106),Z5697,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3359,(R Z6923 u95 95),Z3359,Z3359⟩⟩,⟨⟨Z716,Z4374,Z716,Z716⟩,⟨(R Z1788 u39 39),(R (R Z5097 u86 86) u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2647,(R (R Z6166 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3591,(R Z7139 u95 95),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3863,(R Z7373 u46 46),(R u4 Z146 4)⟩,⟨(R u4 Z989 4),(R Z4746 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R u103 Z2026 103) u119 119),Z5312,(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,⟨(R u57 Z2921 57),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4068,Z7578,(R u4 Z335 4)⟩,⟨(R u57 Z1248 57),(R Z4873 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,(R Z5493 u91 91),Z2224,Z2224⟩,⟨Z3094,(R (R Z6792 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u4 Z563 4),Z4250,(R (R Z7778 u46 46) u95 95),(R u4 Z563 4)⟩,⟨Z1519,Z4993,Z1519,Z1519⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5840,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3418,(R (R Z6981 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R Z754 u95 95),Z4417,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u4 Z1828 4),(R Z5136 u86 86),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2693 120),Z6234,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3647,(R Z7184 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3886,Z7439,(R u68 Z165 68)⟩,⟨(R u117 Z1062 117),(R (R Z4768 u78 78) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u120 Z2070 120),(R Z5338 u90 90),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2940 121),Z6682,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4128 u86 86) u90 90),(R Z7639 u46 46),(R u68 Z373 68)⟩,⟨Z1346,(R Z4902 u78 78),Z1346,Z1346⟩,⟨Z2248,Z5530,Z2248,Z2248⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z6838 u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u45 Z603 45),(R Z4291 u90 90),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u45 Z603 45)⟩,⟨(R u96 Z1644 96),Z5044,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2504 u128 128),Z5970,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3469,Z7038,Z3469,Z3469⟩⟩,⟨⟨(R u96 Z792 96),Z4596,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u68 Z1864 68),(R Z5186 u86 86),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2725 53),(R Z6338 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3725,(R Z7218 u95 95),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3782,(R (R (R Z7291 u47 47) u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R (R Z911 u86 86) u90 90),Z4682,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1954,(R Z5221 u91 91),Z1954,Z1954⟩,⟨(R u53 Z2759 53),Z6426,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z3993 u78 78),(R (R Z7500 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1137,(R (R Z4798 u78 78) u90 90),Z1137,Z1137⟩,⟨(R u106 Z2175 106),(R Z5407 u90 90),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3000 57),Z6732,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z461,(R Z4180 u86 86),(R Z7699 u95 95),Z461⟩,⟨(R u96 Z1439 96),Z4935,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2284 106),Z5585,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3319,(R (R Z6900 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z666,(R Z4334 u91 91),Z666,Z666⟩,⟨(R Z1736 u42 42),(R (R Z5079 u86 86) u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2602,Z6078,Z2602,Z2602⟩,⟨Z3566,Z7099,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3833,(R (R Z7352 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z967 u91 91),Z4729,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1976,Z5280,Z1976,Z1976⟩,⟨(R u120 Z2901 120),Z6526,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z302,(R Z4040 u78 78),(R (R Z7536 u47 47) u95 95),Z302⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4824 u78 78),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2204,(R Z5447 u91 91),Z2204,Z2204⟩,⟨(R Z3050 u91 91),Z6768,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z541,Z4218,(R Z7739 u95 95),Z541⟩,⟨(R Z1497 u95 95),(R Z4960 u91 91),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2434,Z5706,Z2434,Z2434⟩,⟨Z3376,(R Z6937 u95 95),Z3376,Z3376⟩⟩,⟨⟨Z732,Z4388,Z732,Z732⟩,⟨Z1793,(R Z5103 u86 86),Z1793,Z1793⟩,⟨(R Z2660 u119 119),Z6178,(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3596,(R Z7143 u95 95),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3874,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),(R (R Z4751 u78 78) u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2030,(R (R Z5320 u90 90) u91 91),Z2030,Z2030⟩,⟨(R u57 Z2928 57),(R (R Z6628 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4102,(R (R Z7587 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R Z4884 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2230,(R Z5498 u91 91),Z2230,Z2230⟩,⟨(R Z3101 u128 128),(R Z6797 u95 95),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4256 u90 90) u91 91),(R (R Z7784 u47 47) u95 95),(R u68 Z577 68)⟩,⟨Z1564,Z5000,Z1564,Z1564⟩,⟨Z2482,Z5850,Z2482,Z2482⟩,⟨Z3425,(R (R Z7000 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨Z758,Z4486,Z758,Z758⟩,⟨(R u4 Z1836 4),(R Z5162 u86 86),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2699 120),(R Z6284 u47 47),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3674,Z7191,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3966,(R (R Z7452 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),(R Z4775 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2083,(R Z5358 u90 90),Z2083,Z2083⟩,⟨(R u121 Z2944 121),(R (R Z6690 u46 46) u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z387,(R Z4133 u86 86),(R (R Z7651 u64 64) u128 128),Z387⟩,⟨Z1353,(R (R Z4906 u86 86) u91 91),Z1353,Z1353⟩,⟨(R Z2266 u42 42),Z5554,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3207 u128 128),(R (R Z6847 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z637,(R Z4296 u90 90),(R (R (R Z7831 u47 47) u64 64) u128 128),Z637⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5049,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6006,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3486,Z7053,Z3486,Z3486⟩⟩,⟨⟨(R Z806 u78 78),Z4610,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R (R Z5193 u90 90) u91 91),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u53 Z2731 53),(R (R Z6348 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3732,(R Z7235 u47 47),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3739,(R (R Z7247 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u65 Z843 65),Z4620,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5205 u90 90),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2739 117),Z6370,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z3979 u78 78) u86 86),(R (R Z7458 u47 47) u95 95),(R u68 Z174 68)⟩,⟨Z1090,(R Z4782 u78 78),Z1090,Z1090⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5384 u90 90),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2950 57),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4154 u86 86),(R (R Z7666 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1367,(R Z4918 u86 86),Z1367,Z1367⟩,⟨(R u106 Z2271 106),Z5567,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z6853 u47 47) u95 95),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4305 u90 90),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R (R Z649 u78 78) u109 109)⟩,⟨(R u1 Z1663 1),(R (R Z5058 u86 86) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6026 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3527,(R (R Z7067 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3795,(R Z7303 u46 46),(R u65 Z30 65)⟩,⟨Z917,Z4690,Z917,Z917⟩,⟨Z1963,Z5230,Z1963,Z1963⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6454,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z236,(R Z4002 u78 78),(R Z7513 u95 95),Z236⟩,⟨Z1156,(R (R Z4807 u78 78) u91 91),Z1156,Z1156⟩,⟨(R u106 Z2180 106),(R Z5416 u90 90),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3011 57),(R Z6739 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4186 u86 86),(R Z7715 u47 47),(R (R Z487 u78 78) u90 90)⟩,⟨Z1461,(R Z4943 u90 90),Z1461,Z1461⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z5677,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨Z3337,Z6907,Z3337,Z3337⟩⟩,⟨⟨Z705,(R Z4352 u91 91),Z705,Z705⟩,⟨(R u106 Z1749 106),(R (R Z5086 u86 86) u90 90),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2610,Z6106,Z2610,Z2610⟩,⟨Z3577,(R Z7119 u95 95),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3841,(R Z7363 u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4735 u78 78) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2010 103),Z5296,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R u120 (R Z2909 u119 119) 120) u128 128),Z6546,(R (R u120 (R Z2909 u119 119) 120) u128 128),(R (R u120 (R Z2909 u119 119) 120) u128 128)⟩⟩,⟨⟨Z315,(R Z4046 u78 78),(R (R (R Z7565 u47 47) u64 64) u128 128),Z315⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z4844 u78 78),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R Z2215 u47 47),(R Z5475 u91 91),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3075 u64 64),Z6779,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4230,(R Z7759 u46 46),(R u4 Z548 4)⟩,⟨Z1506,Z4967,Z1506,Z1506⟩,⟨(R u103 Z2445 103),Z5800,(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3385,(R (R Z6958 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z740,Z4402,Z740,Z740⟩,⟨Z1805,(R Z5112 u86 86),Z1805,Z1805⟩,⟨Z2666,Z6214,Z2666,Z2666⟩,⟨Z3633,(R (R Z7162 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3879,(R (R Z7410 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),(R (R Z4759 u78 78) u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2056 u56 56),(R (R Z5326 u90 90) u91 91),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2933 121),Z6654,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4118,(R (R Z7601 u46 46) u95 95),(R u4 Z353 4)⟩,⟨Z1302,(R Z4891 u78 78),Z1302,Z1302⟩,⟨Z2236,(R Z5507 u91 91),Z2236,Z2236⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6809 u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4266 u90 90),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u68 Z587 68)⟩,⟨Z1569,Z5027,Z1569,Z1569⟩,⟨Z2491,Z5861,Z2491,Z2491⟩,⟨Z3443,(R (R Z7021 u64 64) u128 128),Z3443,Z3443⟩⟩,⟨⟨Z773,Z4505,Z773,Z773⟩,⟨(R u68 Z1853 68),(R Z5176 u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2705 120),Z6306,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3692,(R Z7199 u47 47),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3759,(R (R Z7261 u46 46) u95 95),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),Z4662,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,(R Z5210 u91 91),Z1931,Z1931⟩,⟨(R u117 Z2748 117),Z6394,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z3985 u78 78) u90 90),(R (R Z7483 u46 46) u47 47),(R u1 Z186 1)⟩,⟨Z1098,(R (R Z4787 u78 78) u90 90),Z1098,Z1098⟩,⟨(R u106 Z2163 106),(R Z5389 u90 90),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2973 121),Z6715,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4164 u86 86),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1403,(R Z4922 u91 91),Z1403,Z1403⟩,⟨Z2275,Z5572,Z2275,Z2275⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z6873 u64 64) u128 128),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z654,(R Z4309 u90 90),Z654,Z654⟩,⟨(R u65 Z1700 65),(R Z5067 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,Z6042,Z2581,Z2581⟩,⟨Z3534,Z7077,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R Z7311 u95 95),(R u65 Z34 65)⟩,⟨Z938,Z4701,Z938,Z938⟩,⟨Z1968,Z5249,Z1968,Z1968⟩,⟨(R u117 Z2785 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z249,(R Z4023 u78 78),(R (R Z7521 u64 64) u128 128),Z249⟩,⟨(R Z1178 u119 119),(R (R Z4812 u78 78) u91 91),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R u106 Z2184 106),(R Z5424 u91 91),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z3015 57),Z6748,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z515,(R Z4192 u90 90),(R (R Z7726 u64 64) u128 128),Z515⟩,⟨(R Z1472 u61 61),(R Z4949 u90 90),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),Z5691,(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨Z3353,(R Z6914 u47 47),Z3353,Z3353⟩⟩,⟨⟨Z710,(R Z4366 u91 91),Z710,Z710⟩,⟨Z1761,(R (R Z5093 u86 86) u91 91),Z1761,Z1761⟩,⟨Z2634,Z6146,Z2634,Z2634⟩,⟨Z3585,(R Z7133 u46 46),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3860,(R (R Z7367 u47 47) u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z984 4),(R Z4742 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2018 103),Z5305,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u57 Z2917 57),(R (R Z6568 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u103 Z327 103),(R Z4062 u91 91),(R Z7575 u47 47),(R u103 Z327 103)⟩,⟨Z1235,(R Z4869 u78 78),Z1235,Z1235⟩,⟨Z2221,(R Z5488 u91 91),Z2221,Z2221⟩,⟨Z3088,(R Z6784 u95 95),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z557 4),Z4246,(R (R (R Z7767 u47 47) u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1510,Z4976,Z1510,Z1510⟩,⟨Z2454,Z5814,Z2454,Z2454⟩,⟨Z3413,(R (R Z6970 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z749,Z4414,Z749,Z749⟩,⟨(R u4 Z1822 4),(R Z5132 u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2681,(R (R Z6229 u64 64) u128 128),Z2681,Z2681⟩,⟨Z3642,Z7175,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3883,(R Z7430 u46 46),(R u68 Z162 68)⟩,⟨(R u53 Z1027 53),(R (R Z4765 u78 78) u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u120 (R u103 Z2064 103) 120),(R Z5334 u90 90),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u121 Z2937 121),(R (R Z6672 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4124 u86 86),(R (R Z7626 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1311,(R Z4896 u78 78),Z1311,Z1311⟩,⟨Z2240,Z5526,Z2240,Z2240⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z6828 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z595,(R Z4288 u90 90),(R (R (R Z7796 u64 64) u95 95) u128 128),Z595⟩,⟨Z1573,Z5039,Z1573,Z1573⟩,⟨(R Z2501 u128 128),Z5954,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3454,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨(R Z784 u32 32),Z4509,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1860 68),(R Z5181 u86 86),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2716,Z6326,Z2716,Z2716⟩,⟨Z3719,(R Z7212 u47 47),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R (R Z7286 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z879,Z4672,Z879,Z879⟩,⟨(R Z1948 u46 46),(R Z5217 u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R u117 Z2752 117) u119 119),Z6410,(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z3989 u78 78) u91 91),Z7490,(R u65 Z208 65)⟩,⟨Z1129,(R (R Z4794 u78 78) u90 90),Z1129,Z1129⟩,⟨(R u106 Z2169 106),(R Z5402 u90 90),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6725,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4170 u86 86),(R Z7693 u46 46),(R u65 Z431 65)⟩,⟨(R Z1419 u32 32),Z4930,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2280 106),Z5579,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R (R Z3261 u95 95) u119 119) u128 128),(R (R (R Z6882 u47 47) u64 64) u128 128),(R (R (R Z3261 u95 95) u119 119) u128 128),(R (R (R Z3261 u95 95) u119 119) u128 128)⟩⟩,⟨⟨Z660,(R Z4314 u91 91),Z660,Z660⟩,⟨Z1724,(R (R (R Z5073 u86 86) u90 90) u91 91),Z1724,Z1724⟩,⟨Z2598,Z6058,Z2598,Z2598⟩,⟨Z3547,(R Z7086 u95 95),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3809,(R Z7334 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨Z956,Z4708,Z956,Z956⟩,⟨Z1972,Z5257,Z1972,Z1972⟩,⟨(R u53 Z2821 53),Z6506,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4029 u78 78),(R Z7531 u95 95),(R (R Z279 u78 78) u86 86)⟩,⟨Z1182,(R Z4820 u78 78),Z1182,Z1182⟩,⟨(R u106 Z2188 106),(R Z5429 u91 91),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z3036 121),Z6764,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z526,Z4200,(R Z7736 u95 95),Z526⟩,⟨Z1481,(R Z4954 u91 91),Z1481,Z1481⟩,⟨(R (R Z2398 u78 78) u109 109),Z5699,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3372,(R Z6928 u46 46),Z3372,Z3372⟩⟩,⟨⟨Z717,Z4376,Z717,Z717⟩,⟨Z1789,(R (R Z5099 u86 86) u91 91),Z1789,Z1789⟩,⟨Z2648,(R (R Z6168 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3593,(R Z7140 u95 95),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3866,(R (R Z7387 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u4 Z990 4),(R Z4748 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R u103 Z2027 103) u119 119),(R (R Z5313 u90 90) u91 91),(R (R u103 Z2027 103) u119 119),(R (R u103 Z2027 103) u119 119)⟩,⟨(R u57 Z2922 57),(R (R (R Z6600 u64 64) u95 95) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4086,(R Z7579 u95 95),(R u4 Z339 4)⟩,⟨(R u57 Z1250 57),(R Z4874 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2225,(R Z5494 u91 91),Z2225,Z2225⟩,⟨Z3098,Z6793,Z3098,Z3098⟩⟩,⟨⟨(R u4 Z564 4),Z4252,(R (R Z7779 u47 47) u95 95),(R u4 Z564 4)⟩,⟨Z1520,Z4995,Z1520,Z1520⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5841,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3420,(R Z6983 u95 95),Z3420,Z3420⟩⟩,⟨⟨(R Z755 u95 95),Z4418,(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u4 Z1831 4),(R Z5137 u86 86),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2694,Z6254,Z2694,Z2694⟩,⟨Z3649,(R Z7185 u47 47),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3902 u86 86),(R (R Z7443 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u117 Z1064 117),(R (R Z4769 u78 78) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u120 Z2072 120),(R Z5339 u90 90),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2941 121),(R (R Z6685 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4129 u86 86) u91 91),Z7641,(R u68 Z377 68)⟩,⟨Z1347,(R Z4903 u78 78),Z1347,Z1347⟩,⟨Z2259,Z5531,Z2259,Z2259⟩,⟨Z3204,(R Z6839 u95 95),Z3204,Z3204⟩⟩,⟨⟨(R u45 Z609 45),(R Z4292 u90 90),(R (R Z7826 u64 64) u128 128),(R u45 Z609 45)⟩,⟨(R u96 Z1646 96),Z5045,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2505 u128 128),Z5974,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3470,(R Z7044 u95 95),Z3470,Z3470⟩⟩,⟨⟨(R u96 Z794 96),Z4598,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1865,(R Z5190 u86 86),Z1865,Z1865⟩,⟨(R u53 Z2726 53),(R Z6340 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3726,Z7225,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R (R Z7292 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z913 u86 86),Z4683,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1957,Z5223,Z1957,Z1957⟩,⟨(R u53 Z2760 53),Z6430,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3994 u78 78),Z7501,(R u65 Z218 65)⟩,⟨Z1146,(R (R Z4799 u78 78) u91 91),Z1146,Z1146⟩,⟨(R u106 Z2176 106),(R Z5409 u90 90),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3001 57),Z6733,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4181 u86 86),(R (R Z7701 u46 46) u95 95),(R Z462 u42 42)⟩,⟨(R (R Z1444 u90 90) u91 91),Z4936,(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2285,Z5586,Z2285,Z2285⟩,⟨Z3323,Z6901,Z3323,Z3323⟩⟩,⟨⟨Z669,(R Z4342 u91 91),Z669,Z669⟩,⟨(R Z1738 u42 42),(R (R Z5081 u86 86) u90 90),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2605,(R Z6086 u46 46),Z2605,Z2605⟩,⟨Z3568,(R (R Z7106 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3835,(R Z7353 u95 95),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z968 u91 91),Z4730,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u103 Z2004 103),Z5282,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 Z2904 120),(R (R Z6529 u64 64) u128 128),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R Z303 u39 39),(R Z4041 u78 78),(R Z7537 u95 95),(R Z303 u39 39)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z4825 u78 78),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2210 u47 47),(R Z5448 u91 91),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3052,Z6769,Z3052,Z3052⟩⟩,⟨⟨(R Z543 u91 91),Z4219,(R (R (R Z7740 u64 64) u95 95) u128 128),(R Z543 u91 91)⟩,⟨Z1498,(R Z4961 u91 91),Z1498,Z1498⟩,⟨(R u103 Z2435 103),Z5707,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3378,Z6940,Z3378,Z3378⟩⟩,⟨⟨Z733,Z4394,Z733,Z733⟩,⟨(R u103 Z1796 103),(R Z5106 u86 86),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2661 u119 119),Z6182,(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3611,(R (R (R Z7144 u64 64) u95 95) u128 128),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3875,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),(R (R (R Z4752 u78 78) u86 86) u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2041,(R (R Z5321 u90 90) u91 91),Z2041,Z2041⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z6642 u47 47),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z346 4),Z4103,(R Z7588 u95 95),(R u4 Z346 4)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z4886 u78 78),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2232,(R Z5500 u91 91),Z2232,Z2232⟩,⟨Z3102,Z6798,Z3102,Z3102⟩⟩,⟨⟨(R u68 Z580 68),(R Z4257 u90 90),(R (R (R Z7786 u64 64) u95 95) u128 128),(R u68 Z580 68)⟩,⟨Z1565,Z5001,Z1565,Z1565⟩,⟨Z2484,Z5851,Z2484,Z2484⟩,⟨Z3427,(R (R Z7005 u46 46) u95 95),Z3427,Z3427⟩⟩,⟨⟨Z759,Z4490,Z759,Z759⟩,⟨(R u4 Z1837 4),(R Z5163 u86 86),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2700,(R (R Z6290 u64 64) u128 128),Z2700,Z2700⟩,⟨Z3675,Z7192,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3967,(R Z7453 u95 95),(R u68 Z170 68)⟩,⟨(R Z1070 u86 86),(R Z4777 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z5360 u90 90),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u121 Z2945 121),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4134 u86 86),(R (R Z7656 u46 46) u95 95),(R u1 Z389 1)⟩,⟨Z1358,(R Z4907 u86 86),Z1358,Z1358⟩,⟨Z2267,Z5556,Z2267,Z2267⟩,⟨(R Z3208 u128 128),(R Z6848 u95 95),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z639,(R Z4301 u90 90),(R (R (R Z7839 u46 46) u64 64) u128 128),Z639⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5054,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6010,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3495,Z7057,Z3495,Z3495⟩⟩,⟨⟨Z811,Z4612,Z811,Z811⟩,⟨(R u53 (R u45 Z1891 45) 53),(R Z5194 u90 90),(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u53 Z2732 53),Z6350,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3733,(R (R Z7237 u64 64) u128 128),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3741,(R Z7248 u95 95),(R u1 Z11 1)⟩,⟨(R u65 Z845 65),Z4650,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5206 u90 90),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2740 117),Z6374,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z175,(R (R Z3980 u78 78) u86 86),(R (R (R Z7460 u64 64) u95 95) u128 128),Z175⟩,⟨Z1092,(R Z4783 u78 78),Z1092,Z1092⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5385 u90 90),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2951 57),(R (R Z6710 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4155 u86 86),(R (R Z7672 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1394,(R Z4919 u86 86),Z1394,Z1394⟩,⟨(R u106 Z2272 106),Z5569,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R Z6855 u64 64) u95 95) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4306 u90 90),(R (R (R Z7851 u46 46) u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨(R u1 Z1677 1),(R Z5059 u86 86),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2560,(R (R Z6028 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3530,Z7071,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3797,(R Z7304 u47 47),(R u65 Z31 65)⟩,⟨Z926,Z4692,Z926,Z926⟩,⟨Z1965,Z5232,Z1965,Z1965⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6470,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z238,(R Z4004 u78 78),(R Z7518 u46 46),Z238⟩,⟨Z1158,(R (R Z4808 u78 78) u91 91),Z1158,Z1158⟩,⟨(R u106 Z2181 106),(R Z5417 u90 90),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z3012 57),(R Z6744 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z493,(R Z4188 u86 86),(R (R Z7722 u64 64) u128 128),Z493⟩,⟨(R Z1469 u61 61),(R Z4945 u90 90),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z5678,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3341,(R Z6908 u95 95),Z3341,Z3341⟩⟩,⟨⟨Z706,(R Z4361 u91 91),Z706,Z706⟩,⟨Z1750,(R (R Z5087 u86 86) u90 90),Z1750,Z1750⟩,⟨Z2611,Z6110,Z2611,Z2611⟩,⟨Z3578,Z7123,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3854,(R Z7364 u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4736 u78 78) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2012 103),Z5297,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R (R u120 (R Z2910 u119 119) 120) u128 128),Z6550,(R (R u120 (R Z2910 u119 119) 120) u128 128),(R (R u120 (R Z2910 u119 119) 120) u128 128)⟩⟩,⟨⟨(R u103 Z316 103),(R Z4048 u78 78),Z7567,(R u103 Z316 103)⟩,⟨(R u120 Z1218 120),(R Z4846 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2217,(R Z5476 u91 91),Z2217,Z2217⟩,⟨(R Z3077 u64 64),Z6781,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4234,(R (R Z7762 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1507,Z4970,Z1507,Z1507⟩,⟨Z2446,Z5801,Z2446,Z2446⟩,⟨Z3386,Z6964,Z3386,Z3386⟩⟩,⟨⟨Z742,Z4404,Z742,Z742⟩,⟨(R u103 Z1808 103),(R Z5113 u86 86),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2668,(R Z6218 u46 46),Z2668,Z2668⟩,⟨Z3635,(R (R Z7167 u46 46) u47 47),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3880,(R Z7414 u95 95),(R u68 Z159 68)⟩,⟨(R u68 Z1015 68),(R (R Z4761 u78 78) u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2058 103),(R Z5328 u90 90),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u121 Z2934 121),(R Z6658 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4119,(R (R Z7602 u47 47) u95 95),(R u68 Z361 68)⟩,⟨Z1305,(R Z4892 u78 78),Z1305,Z1305⟩,⟨Z2237,(R Z5508 u91 91),Z2237,Z2237⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6820 u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4268 u90 90),(R (R Z7792 u46 46) u95 95),(R u68 Z589 68)⟩,⟨Z1570,Z5028,Z1570,Z1570⟩,⟨Z2493,Z5862,Z2493,Z2493⟩,⟨Z3445,(R (R Z7026 u64 64) u128 128),Z3445,Z3445⟩⟩,⟨⟨(R Z779 u32 32),Z4506,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u68 Z1854 68),(R Z5177 u86 86),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2706,Z6310,Z2706,Z2706⟩,⟨Z3696,(R (R Z7201 u64 64) u128 128),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R (R Z7262 u47 47) u95 95),(R u1 Z15 1)⟩,⟨Z859,Z4664,Z859,Z859⟩,⟨Z1937,(R Z5213 u91 91),Z1937,Z1937⟩,⟨(R u117 Z2749 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z3986 u78 78) u90 90),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1100,(R (R Z4790 u78 78) u90 90),Z1100,Z1100⟩,⟨(R u106 Z2164 106),(R Z5397 u90 90),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2974 121),Z6716,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4165 u86 86),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1409,Z4923,Z1409,Z1409⟩,⟨Z2276,Z5574,Z2276,Z2276⟩,⟨(R (R Z3258 u119 119) u128 128),(R (R Z6877 u64 64) u128 128),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨Z655,(R Z4310 u90 90),Z655,Z655⟩,⟨(R u65 Z1703 65),(R Z5070 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2582,Z6046,Z2582,Z2582⟩,⟨Z3539,(R Z7078 u46 46),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z35,Z3805,(R (R Z7319 u64 64) u128 128),Z35⟩,⟨Z940,Z4702,Z940,Z940⟩,⟨Z1969,Z5251,Z1969,Z1969⟩,⟨(R u117 Z2787 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z250,(R Z4024 u78 78),(R Z7522 u95 95),Z250⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z4814 u78 78),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u106 Z2185 106),(R Z5425 u91 91),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z3026 121),Z6751,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z517,(R Z4194 u91 91),(R (R (R Z7729 u46 46) u64 64) u128 128),Z517⟩,⟨(R Z1473 u61 61),(R Z4950 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u106 Z2385 106),Z5692,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3355,(R (R Z6916 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z711,(R Z4368 u91 91),Z711,Z711⟩,⟨Z1765,(R (R Z5095 u86 86) u91 91),Z1765,Z1765⟩,⟨Z2635,Z6150,Z2635,Z2635⟩,⟨Z3586,(R (R Z7136 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3861,(R Z7368 u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),(R Z4744 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2021 103),Z5310,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z2918 57),(R (R Z6588 u46 46) u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z328,(R Z4064 u91 91),Z7576,Z328⟩,⟨(R u57 Z1239 57),(R Z4870 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2222,(R Z5491 u91 91),Z2222,Z2222⟩,⟨Z3092,Z6787,Z3092,Z3092⟩⟩,⟨⟨(R u4 Z560 4),Z4247,(R (R Z7768 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1517,Z4977,Z1517,Z1517⟩,⟨Z2472,Z5815,Z2472,Z2472⟩,⟨Z3415,(R Z6978 u46 46),Z3415,Z3415⟩⟩,⟨⟨(R Z752 u95 95),Z4415,(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u4 Z1825 4),(R Z5133 u86 86),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2690,(R (R Z6230 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3644,Z7178,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3884,(R (R Z7433 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),(R (R Z4766 u78 78) u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u120 (R u103 Z2066 103) 120),(R Z5335 u90 90),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u121 Z2938 121),(R Z6674 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4125 u86 86) u90 90),(R (R Z7627 u46 46) u47 47),(R u68 Z371 68)⟩,⟨Z1313,(R Z4897 u78 78),Z1313,Z1313⟩,⟨Z2241,Z5527,Z2241,Z2241⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z6830 u95 95),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4289 u90 90),(R (R Z7802 u64 64) u128 128),Z599⟩,⟨(R Z1574 u32 32),Z5040,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2502,Z5958,Z2502,Z2502⟩,⟨Z3455,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R u96 Z790 96),Z4510,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u68 Z1862 68),(R Z5182 u86 86),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),Z6330,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3722,(R (R Z7214 u64 64) u128 128),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R (R Z7287 u46 46) u47 47),(R u65 Z21 65)⟩,⟨Z882,Z4673,Z882,Z882⟩,⟨(R Z1949 u46 46),(R Z5219 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2753,Z6418,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z3990 u78 78) u91 91),Z7491,(R u65 Z212 65)⟩,⟨Z1134,(R (R Z4796 u78 78) u90 90),Z1134,Z1134⟩,⟨(R u106 Z2173 106),(R Z5405 u90 90),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6727 u46 46),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z436,(R Z4172 u86 86),(R (R Z7696 u64 64) u128 128),Z436⟩,⟨(R Z1420 u32 32),Z4932,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2281 106),Z5580,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R Z3263 u95 95) u119 119),(R (R Z6883 u64 64) u128 128),(R (R Z3263 u95 95) u119 119),(R (R Z3263 u95 95) u119 119)⟩⟩,⟨⟨Z663,(R Z4316 u91 91),Z663,Z663⟩,⟨(R Z1734 u42 42),(R (R Z5074 u86 86) u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2599,Z6062,Z2599,Z2599⟩,⟨Z3550,(R (R Z7094 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3823,(R (R Z7342 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z964 u91 91),Z4722,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1973,Z5278,Z1973,Z1973⟩,⟨(R u120 Z2897 120),Z6510,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4032 u78 78),(R Z7533 u95 95),(R (R Z280 u78 78) u86 86)⟩,⟨(R Z1203 u32 32),(R Z4821 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2189,(R Z5430 u91 91),Z2189,Z2189⟩,⟨(R u121 Z3037 121),Z6765,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z532,Z4206,(R (R Z7737 u46 46) u95 95),Z532⟩,⟨(R Z1495 u95 95),(R Z4957 u91 91),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u103 Z2432 103),Z5701,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3373,(R Z6929 u47 47),Z3373,Z3373⟩⟩,⟨⟨Z719,Z4385,Z719,Z719⟩,⟨(R Z1790 u39 39),(R (R Z5100 u86 86) u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2649,Z6170,Z2649,Z2649⟩,⟨Z3594,(R (R Z7141 u46 46) u95 95),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3868,(R (R Z7391 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R u68 Z999 68),(R Z4749 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R u103 Z2028 103) u119 119),(R (R Z5315 u90 90) u91 91),(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,⟨(R u57 Z2926 57),Z6602,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4088,Z7580,(R u4 Z340 4)⟩,⟨(R u57 Z1251 57),(R Z4875 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2226,(R Z5496 u91 91),Z2226,Z2226⟩,⟨(R Z3099 u128 128),Z6795,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4253 u90 90) u91 91),(R (R (R Z7781 u64 64) u95 95) u128 128),(R u4 Z566 4)⟩,⟨(R u96 Z1530 96),Z4997,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2479 u47 47) u64 64),Z5842,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3422,(R (R Z6991 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R Z756 u95 95),Z4420,(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u4 Z1833 4),(R Z5158 u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2697 120),(R Z6260 u95 95),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3651,(R (R Z7187 u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3910 u90 90),(R Z7444 u95 95),(R u68 Z167 68)⟩,⟨(R u117 Z1065 117),(R Z4770 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u120 Z2073 120),(R Z5354 u90 90),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2942 121),(R (R Z6686 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4130 u86 86) u91 91),(R (R Z7642 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1349,(R Z4904 u86 86),Z1349,Z1349⟩,⟨Z2261,Z5552,Z2261,Z2261⟩,⟨(R Z3205 u128 128),(R Z6844 u46 46),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u45 Z615 45),(R Z4293 u90 90),(R (R Z7827 u46 46) u47 47),(R u45 Z615 45)⟩,⟨(R u96 Z1649 96),Z5046,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2506 u128 128),Z5986,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3471,Z7048,Z3471,Z3471⟩⟩,⟨⟨(R u96 Z803 96),Z4600,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1871,(R Z5191 u86 86),Z1871,Z1871⟩,⟨(R u53 Z2728 53),Z6342,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3727,(R (R Z7226 u64 64) u128 128),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3787,Z7296,(R u65 Z26 65)⟩,⟨(R Z914 u90 90),Z4685,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1959,Z5226,Z1959,Z1959⟩,⟨(R u53 Z2761 53),Z6442,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z3995 u78 78),(R Z7508 u46 46),(R u65 Z219 65)⟩,⟨Z1151,(R (R Z4801 u78 78) u91 91),Z1151,Z1151⟩,⟨(R u106 Z2177 106),(R Z5410 u90 90),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3002 57),Z6734,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4182 u86 86),(R (R Z7702 u47 47) u95 95),(R Z464 u42 42)⟩,⟨Z1447,(R (R Z4937 u90 90) u91 91),Z1447,Z1447⟩,⟨Z2287,Z5673,Z2287,Z2287⟩,⟨Z3331,Z6902,Z3331,Z3331⟩⟩,⟨⟨(R Z676 u46 46),(R Z4344 u91 91),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1739,(R (R Z5082 u86 86) u90 90),Z1739,Z1739⟩,⟨Z2607,Z6094,Z2607,Z2607⟩,⟨Z3570,(R Z7109 u95 95),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3837,(R Z7358 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z969 u91 91),Z4732,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u103 Z2005 103),Z5283,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R (R u120 (R Z2906 u119 119) 120) u128 128),(R (R Z6530 u64 64) u128 128),(R (R u120 (R Z2906 u119 119) 120) u128 128),(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4042 u78 78),(R (R (R Z7538 u64 64) u95 95) u128 128),(R Z304 u39 39)⟩,⟨(R u96 Z1213 96),(R Z4840 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2212 u47 47),(R Z5452 u91 91),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3072,(R Z6770 u95 95),Z3072,Z3072⟩⟩,⟨⟨(R Z544 u91 91),Z4220,(R (R Z7747 u64 64) u128 128),(R Z544 u91 91)⟩,⟨(R Z1499 u95 95),(R Z4963 u91 91),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u103 Z2436 103),Z5796,(R u103 Z2436 103),(R u103 Z2436 103)⟩,⟨Z3380,(R Z6942 u46 46),Z3380,Z3380⟩⟩,⟨⟨Z735,Z4396,Z735,Z735⟩,⟨(R u103 Z1797 103),(R Z5108 u86 86),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2662 u119 119),Z6190,(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3613,Z7145,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3876,(R (R Z7397 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2052 u39 39),(R (R Z5322 u90 90) u91 91),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z2930 121),Z6646,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4110,(R Z7593 u46 46),(R u4 Z347 4)⟩,⟨Z1289,(R Z4887 u78 78),Z1289,Z1289⟩,⟨Z2233,(R Z5501 u91 91),Z2233,Z2233⟩,⟨(R Z3103 u128 128),Z6801,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4258 u90 90),(R (R Z7787 u46 46) u95 95),(R u68 Z581 68)⟩,⟨Z1566,Z5022,Z1566,Z1566⟩,⟨Z2485,Z5852,Z2485,Z2485⟩,⟨Z3428,(R (R Z7006 u47 47) u95 95),Z3428,Z3428⟩⟩,⟨⟨Z760,Z4493,Z760,Z760⟩,⟨(R u4 Z1838 4),(R Z5164 u86 86),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2701,Z6294,Z2701,Z2701⟩,⟨Z3677,(R Z7193 u95 95),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3976 u78 78),(R Z7455 u95 95),(R u68 Z171 68)⟩,⟨Z1079,(R Z4778 u78 78),Z1079,Z1079⟩,⟨(R u57 (R u45 Z2100 45) 57),(R Z5361 u90 90),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨Z2946,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z392 1),(R Z4136 u86 86),(R (R Z7657 u47 47) u95 95),(R u1 Z392 1)⟩,⟨Z1363,(R Z4914 u86 86),Z1363,Z1363⟩,⟨(R Z2268 u42 42),Z5557,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3209,(R Z6850 u95 95),Z3209,Z3209⟩⟩,⟨⟨(R Z646 u78 78),(R Z4302 u90 90),(R (R (R Z7841 u47 47) u64 64) u128 128),(R Z646 u78 78)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5055,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6013 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3501,Z7058,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z814 1),Z4614,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5199 u90 90),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2735 53),Z6358,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3735,Z7238,Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36800 ok36800)
