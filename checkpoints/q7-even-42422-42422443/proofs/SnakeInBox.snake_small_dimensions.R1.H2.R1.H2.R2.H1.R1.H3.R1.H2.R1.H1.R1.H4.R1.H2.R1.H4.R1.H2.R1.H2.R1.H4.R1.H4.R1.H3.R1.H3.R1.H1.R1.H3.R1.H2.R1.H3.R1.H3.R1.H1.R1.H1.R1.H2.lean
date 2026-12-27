import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s22312 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1144027563976278094) (lf 90119) (lf 90119)) (node (lf 11879653543) (lf 1026943867054456916) (lf 11879653543) (lf 11879653543)) (lf 12396644407632502259728) (lf 208915598835820)) (node (node (lf 11476770955) (lf 837768490630152220) (lf 11476770955) (lf 11476770955)) (node (lf 12550824099) (lf 124807187529760) (lf 12550824099) (lf 12550824099)) (lf 139103322218701) (lf 3227941)) (node (node (lf 29139004465171) (lf 123151745450028) (lf 29139004465171) (lf 29139004465171)) (node (lf 17114325179) (lf 82472901722126) (lf 17114325179) (lf 17114325179)) (lf 1908965) (lf 3490145)) (node (node (lf 1279038238836817932) (lf 1026919677798547508) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15638077641) (lf 120957017243680) (lf 15638077641) (lf 15638077641)) (lf 130857723297968) (lf 139646903238684))) (node (node (node (lf 1335443) (lf 125358687952996) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 1035953272982913124) (lf 12550758563) (lf 12550758563)) (lf 6107603027) (lf 140204511707326)) (node (node (lf 918813498284261508) (lf 117661569237020) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12416606359) (lf 11811971120) (lf 12416606359) (lf 12416606359)) (lf 53332287299617) (lf 3309881)) (node (node (lf 118207768879251) (lf 1144039658134208556) (lf 118207768879251) (lf 118207768879251)) (node (lf 13356277955) (lf 990876590349172756) (lf 13356277955) (lf 13356277955)) (lf 109412288176133264657432618) (lf 3285391)) (node (node (lf 104463940632718) (lf 117660227108922) (lf 104463940632718) (lf 104463940632718)) (node (lf 14698504331) (lf 12617908272) (lf 14698504331) (lf 14698504331)) (lf 111830139851395718072385586) (lf 139646903238700))) (node (node (node (lf 581639) (lf 1144037459580928096) (lf 581639) (lf 581639)) (node (lf 91277957943850287122137102) (lf 1022408384273760268) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 118761685827734) (lf 3195149)) (node (node (lf 5435957263) (lf 139652339056668) (lf 5435957263) (lf 5435957263)) (node (lf 1515689) (lf 15235416144) (lf 1515689) (lf 1515689)) (lf 1876195) (lf 3342661)) (node (node (lf 5973155865) (lf 963882482120884270) (lf 5973155865) (lf 5973155865)) (node (lf 1026932878649892996) (lf 103364025892884) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 8389501005) (lf 3539325)) (node (node (lf 55528894308389) (lf 963883583645794380) (lf 55528894308389) (lf 55528894308389)) (node (lf 121510062301325) (lf 12752224318) (lf 121510062301325) (lf 121510062301325)) (lf 7852564533) (lf 117659824873524))) (node (node (node (lf 1253509) (lf 123151745122332) (lf 1253509) (lf 1253509)) (node (lf 8781505959233624260750) (lf 1022401787740766228) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 12765696389844703002698) (lf 3293463)) (node (node (lf 14027202705) (lf 1035926877187244076) (lf 14027202705) (lf 14027202705)) (node (lf 9224227824150619963546) (lf 990879888347234316) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 108203214782563847118798886) (lf 3424597)) (node (node (lf 10404224881745549475850) (lf 1144031964774252590) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 5973286983) (lf 87971265249306) (lf 5973286983) (lf 5973286983)) (lf 2089199) (lf 102263641554972)) (node (node (lf 15503532199) (lf 981902380336103502) (lf 15503532199) (lf 15503532199)) (node (lf 114912858300615) (lf 14765506622) (lf 114912858300615) (lf 114912858300615)) (lf 134155989614776) (lf 1144016568860000314)))) (node (node (node (node (lf 548875) (lf 123154228576340) (lf 548875) (lf 548875)) (node (lf 12416524453) (lf 1135033558256894036) (lf 12416524453) (lf 12416524453)) (lf 114912858316945) (lf 1139548161054703804)) (node (node (lf 13624270987) (lf 117659824193564) (lf 13624270987) (lf 13624270987)) (node (lf 11363716797751741530148) (lf 124805307940896) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 138553297944780) (lf 3260711)) (node (node (lf 83418980840614172431630340) (lf 119861129461804) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 17114325167) (lf 96766553096206) (lf 17114325167) (lf 17114325167)) (lf 15638241449) (lf 3457381)) (node (node (lf 12819112091) (lf 1035945574119817268) (lf 12819112091) (lf 12819112091)) (node (lf 6107537483) (lf 12617809956) (lf 6107537483) (lf 6107537483)) (lf 129757943038128) (lf 102263507337260))) (node (node (node (lf 1089541) (lf 138552827502716) (lf 1089541) (lf 1089541)) (node (lf 59926403915789) (lf 1144040763551629414) (lf 59926403915789) (lf 59926403915789)) (lf 14698569923) (lf 3195139)) (node (node (lf 9961448974183116652550) (lf 1144027563506122780) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12819259559) (lf 15235219512) (lf 12819259559) (lf 12819259559)) (lf 123709890961617) (lf 3473723)) (node (node (lf 14429642899) (lf 8043591159733843034158) (lf 14429642899) (lf 14429642899)) (node (lf 14161600707) (lf 846764700808249364) (lf 14161600707) (lf 14161600707)) (lf 1941675) (lf 3424627)) (node (node (lf 15100813465) (lf 981902378993926202) (lf 15100813465) (lf 15100813465)) (node (lf 44535388872717) (lf 108863462883376) (lf 44535388872717) (lf 44535388872717)) (lf 2056419) (lf 95666437783598))) (node (node (node (lf 1630343) (lf 1144039658604183652) (lf 1630343) (lf 1630343)) (node (lf 105015240155303) (lf 1022424876948422668) (lf 105015240155303) (lf 105015240155303)) (lf 12691792317210304249880) (lf 3211535)) (node (node (lf 3288604689) (lf 1135030259721961500) (lf 3288604689) (lf 3288604689)) (node (lf 1531963) (lf 1859804) (lf 1531963) (lf 1531963)) (lf 57731139018789) (lf 3342663)) (node (node (lf 14563877015) (lf 8486430111093989425198) (lf 14563877015) (lf 14563877015)) (node (lf 118211393167559) (lf 120956211937300) (lf 118211393167559) (lf 118211393167559)) (lf 2072813) (lf 3441023)) (node (node (lf 125906229436579) (lf 1008918473160163404) (lf 125906229436579) (lf 125906229436579)) (node (lf 8117504253868195217548) (lf 13289095238) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007221) (lf 1026919677798285319))) (node (node (node (lf 1384593) (lf 810743593928343580) (lf 1384593) (lf 1384593)) (node (lf 11879702673) (lf 1022424877485293588) (lf 11879702673) (lf 11879702673)) (lf 104576584825607806998102042) (lf 3277083)) (node (node (lf 1812127763) (lf 1035930175722176556) (lf 1812127763) (lf 1812127763)) (node (lf 12685099188) (lf 96766418878476) (lf 12685099188) (lf 12685099188)) (lf 1071984270166999238) (lf 3277145)) (node (node (lf 12550627467) (lf 8486529190285791756334) (lf 12550627467) (lf 12550627467)) (node (lf 7047028805) (lf 12617728026) (lf 7047028805) (lf 7047028805)) (lf 16040911055) (lf 8926167068)) (node (node (lf 8486285992611741450374) (lf 1135024767666978894) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405666967695) (lf 13288325190) (lf 131405666967695) (lf 131405666967695)) (lf 1007707) (lf 1008918475777507404)))) (node (node (node (node (lf 1204357) (lf 138547391594580) (lf 1204357) (lf 1204357)) (node (lf 15637881001) (lf 1026940576170016858) (lf 15637881001) (lf 15637881001)) (lf 123709085573265) (lf 69826975227999)) (node (node (lf 1155085) (lf 1135006070465789980) (lf 1155085) (lf 1155085)) (node (lf 103915996995749) (lf 1022424878559035428) (lf 103915996995749) (lf 103915996995749)) (lf 69825498701903) (lf 3457325)) (node (node (lf 810731505810817156) (lf 138552827412524) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228259873) (lf 12617629710) (lf 4228259873) (lf 4228259873)) (lf 893027) (lf 3424615)) (node (node (lf 10403111055) (lf 8486511179185817124916) (lf 10403111055) (lf 10403111055)) (node (lf 13893214411) (lf 120957285679140) (lf 13893214411) (lf 13893214411)) (lf 958515) (lf 14362386476))) (node (node (node (lf 565253) (lf 1026940570734198874) (lf 565253) (lf 565253)) (node (lf 1433647) (lf 9371981937213971415130) (lf 1433647) (lf 1433647)) (lf 12544308436063486623812) (lf 3514795)) (node (node (lf 11745222795) (lf 125351037141020) (lf 11745222795) (lf 11745222795)) (node (lf 104465954128022) (lf 124809066807384) (lf 104465954128022) (lf 104465954128022)) (lf 123709823844560) (lf 3375425)) (node (node (lf 2214797335) (lf 7600896323561772761134) (lf 2214797335) (lf 2214797335)) (node (lf 46734412161093) (lf 87970862596116) (lf 46734412161093) (lf 46734412161093)) (lf 1859787) (lf 3187075)) (node (node (lf 2617548835) (lf 1135024766324801594) (lf 2617548835) (lf 2617548835)) (node (lf 12249124497688531337228) (lf 14765391920) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1859763) (lf 1135002772535476270))) (node (node (node (lf 598033) (lf 1144052852743716988) (lf 598033) (lf 598033)) (node (lf 131404458762415) (lf 124803965763596) (lf 131404458762415) (lf 131404458762415)) (lf 15101272279) (lf 3178773)) (node (node (lf 10805715087) (lf 117659421491244) (lf 10805715087) (lf 10805715087)) (node (lf 11585104749883086422042) (lf 990873291277369356) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 130307766132901) (lf 3490125)) (node (node (lf 12416458905) (lf 981880382318870574) (lf 12416458905) (lf 12416458905)) (node (lf 127008023109831) (lf 96767089967126) (lf 127008023109831) (lf 127008023109831)) (lf 1957999) (lf 8925839388)) (node (node (lf 8412526037914533249156) (lf 1035945575730430028) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8707854109071898083468) (lf 120960776110168) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523800679) (lf 1144013270459334708))) (node (node (node (lf 1646761) (lf 95663149137948) (lf 1646761) (lf 1646761)) (node (lf 3959840803) (lf 15234924564) (lf 3959840803) (lf 3959840803)) (lf 1126020867820241098) (lf 3473693)) (node (node (lf 14161191059) (lf 1144026463994478636) (lf 14161191059) (lf 14161191059)) (node (lf 16912982196) (lf 12617613324) (lf 16912982196) (lf 16912982196)) (lf 1621353597059530792) (lf 3473755)) (node (node (lf 120409073868939) (lf 8486340042399976734772) (lf 120409073868939) (lf 120409073868939)) (node (lf 13490512069) (lf 96767761055776) (lf 13490512069) (lf 13490512069)) (lf 16040714415) (lf 14362402844)) (node (node (lf 3825541159) (lf 119861129461844) (lf 3825541159) (lf 3825541159)) (node (lf 1071971074416656526) (lf 14496284760) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 2056411) (lf 113258623828046)))) (node (node (node (node (lf 1204359) (lf 119861129814106) (lf 1204359) (lf 1204359)) (node (lf 3959808043) (lf 1026943874704900192) (lf 3959808043) (lf 3959808043)) (lf 15101206729) (lf 14093884496544902398014)) (node (node (lf 80999653353768227677749252) (lf 1035930175722176540) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9002857885867424759972) (lf 1022425978204897318) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1843297) (lf 3375413)) (node (node (lf 1252013892092182534) (lf 1026943867054456876) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 175926021586976) (lf 120955809284110) (lf 175926021586976) (lf 175926021586976)) (lf 909387) (lf 3391851)) (node (node (lf 87971266216078) (lf 963882482926190650) (lf 87971266216078) (lf 87971266216078)) (node (lf 13893198019) (lf 12617826342) (lf 13893198019) (lf 13893198019)) (lf 974899) (lf 125353251864620))) (node (node (node (lf 1613957) (lf 1144034161180262490) (lf 1613957) (lf 1613957)) (node (lf 91276186993368266130636814) (lf 1022399588180606988) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 119311441649815) (lf 3211529)) (node (node (lf 1187857) (lf 123159664394268) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 2056380) (lf 1515577) (lf 1515577)) (lf 123709555343520) (lf 3522881)) (node (node (lf 3825410069) (lf 8264979110216524578862) (lf 3825410069) (lf 3825410069)) (node (lf 97926681079912863791333380) (lf 96766955749396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1941613) (lf 3416479)) (node (node (lf 12013838499) (lf 8486511182484352008250) (lf 12013838499) (lf 12013838499)) (node (lf 121509793849541) (lf 12617973816) (lf 121509793849541) (lf 121509793849541)) (lf 8389566565) (lf 927840488210939956))) (node (node (node (lf 1253511) (lf 113254932512796) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715651750) (lf 1022425976594284558) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15101272265) (lf 3162391)) (node (node (lf 11879456909) (lf 117659824193580) (lf 11879456909) (lf 11879456909)) (node (lf 103916399583387) (lf 990876589812301836) (lf 103916399583387) (lf 103916399583387)) (lf 8707908163813707907236) (lf 3211601)) (node (node (lf 1269787) (lf 981902378188619822) (lf 1269787) (lf 1269787)) (node (lf 8486466157489772093574) (lf 10067099670) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 8523735119) (lf 95660598853639)) (node (node (lf 10847144904496058220550) (lf 9298167931624653324364) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 52232238784527) (lf 1540190) (lf 52232238784527) (lf 52232238784527)) (lf 15638143161) (lf 1026922978548154426))) (node (node (node (lf 1812045835) (lf 1026916379263352860) (lf 1812045835) (lf 1812045835)) (node (lf 12148170899) (lf 124809334964250) (lf 12148170899) (lf 12148170899)) (lf 1126020317460381850) (lf 3211553)) (node (node (lf 12013756563) (lf 1135020364117164076) (lf 12013756563) (lf 12013756563)) (node (lf 8523341871) (lf 14765096972) (lf 8523341871) (lf 8523341871)) (lf 15638257865) (lf 3342687)) (node (node (lf 15944730714125) (lf 9298086853637220974644) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027399365) (lf 12617777184) (lf 14027399365) (lf 14027399365)) (lf 15906709681) (lf 125353251864604)) (node (node (lf 3825606697) (lf 139652339056724) (lf 3825606697) (lf 3825606697)) (lf 44535523156041) (lf 1711436586065756268) (lf 1008919575154917454))))) (node (node (node (node (node (lf 155655) (lf 14362386516) (lf 155655) (lf 155655)) (node (lf 12416524455) (lf 1035951066443415636) (lf 12416524455) (lf 12416524455)) (lf 12396644407632368042000) (lf 139104664395965)) (node (node (lf 13624254603) (lf 918833285130780700) (lf 13624254603) (lf 13624254603)) (node (lf 12550824083) (lf 1022424878290599968) (lf 12550824083) (lf 12550824083)) (lf 123160135155916) (lf 3326245)) (node (node (lf 46732801187861) (lf 125351037141036) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819325103) (lf 87970459942926) (lf 12819325103) (lf 12819325103)) (lf 15638241481) (lf 3514795)) (node (node (lf 1279039888305586188) (lf 1144013269855010868) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15638143177) (lf 14765260832) (lf 15638143177) (lf 15638143177)) (lf 1071986469257216176) (lf 139647037456412))) (node (node (node (lf 1597587) (lf 126458199580774) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 1135032464785244260) (lf 12550758539) (lf 12550758539)) (lf 14698602707) (lf 17114808510)) (node (node (lf 112159649513604) (lf 981897974504865820) (lf 112159649513604) (lf 112159649513604)) (node (lf 12819308711) (lf 15235153968) (lf 12819308711) (lf 12819308711)) (lf 1585320401457315920) (lf 3359035)) (node (node (lf 1253527) (lf 1144040757645852716) (lf 1253527) (lf 1253527)) (node (lf 13624713411) (lf 693635712783958036) (lf 13624713411) (lf 13624713411)) (lf 1958125) (lf 3482023)) (node (node (lf 1318945) (lf 981886979388637242) (lf 1318945) (lf 1318945)) (node (lf 8043708269824413548682) (lf 104465416306736) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007267) (lf 139647037456428))) (node (node (node (lf 1171591) (lf 1144037459715145824) (lf 1171591) (lf 1171591)) (node (lf 97318524510375) (lf 1022413881831981068) (lf 97318524510375) (lf 97318524510375)) (lf 118211594469526) (lf 3244301)) (node (node (lf 2214731789) (lf 1008926169741606940) (lf 2214731789) (lf 2214731789)) (node (lf 1515673) (lf 124809335472216) (lf 1515673) (lf 1515673)) (lf 1892579) (lf 3162439)) (node (node (lf 10268893333) (lf 9371864819434403758126) (lf 10268893333) (lf 10268893333)) (node (lf 1630279) (lf 12617678868) (lf 1630279) (lf 1630279)) (lf 8389500973) (lf 3359103)) (node (node (lf 55528894341157) (lf 9298086866831360507980) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306155323533) (lf 120959433932868) (lf 130306155323533) (lf 130306155323533)) (lf 7852433461) (lf 981883683739484212))) (node (node (node (lf 1384581) (lf 125351036813340) (lf 1384581) (lf 1384581)) (node (lf 1450033) (lf 1022405086275698708) (lf 1450033) (lf 1450033)) (lf 12765696389844703002650) (lf 3326231)) (node (node (lf 1204243) (lf 1144013269854748716) (lf 1204243) (lf 1204243)) (node (lf 9224218816401005428890) (lf 720652912501719052) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 131407277777095) (lf 3490133)) (node (node (lf 10404368996933625331722) (lf 9371927869829187059758) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 7047028807) (lf 96767358402586) (lf 7047028807) (lf 7047028807)) (lf 1958095) (lf 112159112134684)) (node (node (lf 11745419427) (lf 1008923978100375630) (lf 11745419427) (lf 11745419427)) (node (lf 114912858300559) (lf 12751454270) (lf 114912858300559) (lf 114912858300559)) (lf 15571026104) (lf 1144016568994218042)))) (node (node (node (node (lf 286739) (lf 123154362794068) (lf 286739) (lf 286739)) (node (lf 15637749925) (lf 1144040757645852756) (lf 15637749925) (lf 15637749925)) (lf 123709085573321) (lf 1139548161054572732)) (node (node (lf 11476885643) (lf 981883680853491740) (lf 11476885643) (lf 11476885643)) (node (lf 11363716797751741530132) (lf 1044959918857977888) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 138553499295948) (lf 3309863)) (node (node (lf 83418980840616371656237060) (lf 123159664394284) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 2089151) (lf 101164599672846) (lf 2089151) (lf 2089151)) (lf 1908937) (lf 3506533)) (node (node (lf 10805764239) (lf 1135024765922148404) (lf 10805764239) (lf 10805764239)) (node (lf 6107553867) (lf 104464611000356) (lf 6107553867) (lf 6107553867)) (lf 974965) (lf 112159112134700))) (node (node (node (lf 106501) (lf 139652339114110) (lf 106501) (lf 106501)) (node (lf 11068532859376786292772) (lf 1144052858179534972) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 14698569875) (lf 3326211)) (node (node (lf 9961593089371192508422) (lf 14361985052) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12013854871) (lf 124807321976894) (lf 12013854871) (lf 12013854871)) (lf 123709890961569) (lf 3506491)) (node (node (lf 1761431) (lf 8264952088618760306734) (lf 1761431) (lf 1761431)) (node (lf 14161633475) (lf 7010483405318030360596) (lf 14161633475) (lf 14161633475)) (lf 1958115) (lf 3539315)) (node (node (lf 15100813457) (lf 1008923976758198330) (lf 15100813457) (lf 15100813457)) (node (lf 12249124497688531386436) (lf 114361021104176) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2056403) (lf 117659422203950))) (node (node (node (lf 139271) (lf 1144039658738401380) (lf 139271) (lf 139271)) (node (lf 97318524477583) (lf 1022425976460066828) (lf 97318524477583) (lf 97318524477583)) (lf 1549291054346862616) (lf 3244303)) (node (node (lf 5436088337) (lf 1144037459110920220) (lf 5436088337) (lf 5436088337)) (node (lf 11585104751532957909034) (lf 1859678) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 107598678076773038304280644) (lf 3375437)) (node (node (lf 10805780629) (lf 9298086850338686091310) (lf 10805780629) (lf 10805780629)) (node (lf 118211393151171) (lf 14765162516) (lf 118211393151171) (lf 118211393151171)) (lf 1941709) (lf 3473791)) (node (node (lf 125906229469349) (lf 1144026463994544204) (lf 125906229469349) (lf 125906229469349)) (node (lf 8707800064226900869260) (lf 120960239239248) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16980549861) (lf 1035926879268028468))) (node (node (node (lf 1646737) (lf 837765192095219740) (lf 1646737) (lf 1646737)) (node (lf 97318457376912) (lf 124809334915092) (lf 97318457376912) (lf 97318457376912)) (lf 121510733439179) (lf 3375389)) (node (node (lf 10134659219) (lf 117661435002924) (lf 10134659219) (lf 10134659219)) (node (lf 138551150198964) (lf 101164465455116) (lf 138551150198964) (lf 138551150198964)) (lf 1071984270166999206) (lf 3359067)) (node (node (lf 14698111115) (lf 9371972905825460846638) (lf 14698111115) (lf 14698111115)) (node (lf 5973352521) (lf 120956614590490) (lf 5973352521) (lf 5973352521)) (lf 16040911023) (lf 5637373959)) (node (node (lf 1384489) (lf 1144031966921736270) (lf 1384489) (lf 1384489)) (node (lf 113813078204559) (lf 118761215164496) (lf 113813078204559) (lf 113813078204559)) (lf 1007675) (lf 1026932874152804428)))) (node (node (node (node (lf 1335429) (lf 139646433132549) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1035947775424774234) (lf 1400875) (lf 1400875)) (lf 14027448465) (lf 69826975096895)) (node (node (lf 24740957888523) (lf 1144013269854748700) (lf 24740957888523) (lf 24740957888523)) (node (lf 103916265447589) (lf 1022431475628900388) (lf 103916265447589) (lf 103916265447589)) (lf 69825364451407) (lf 3522861)) (node (node (lf 98966046916740) (lf 139652339056684) (lf 98966046916740) (lf 98966046916740)) (node (lf 3825606689) (lf 107761669537806) (lf 3825606689) (lf 3825606689)) (lf 893003) (lf 3457383)) (node (node (lf 12819062935) (lf 9371954894725486215220) (lf 12819062935) (lf 12819062935)) (node (lf 13758980291) (lf 11006623780) (lf 13758980291) (lf 13758980291)) (lf 1007735) (lf 14362402860))) (node (node (node (lf 1155205) (lf 1026940570868416602) (lf 1155205) (lf 1155205)) (node (lf 26941189316623) (lf 9371972933313251541088) (lf 26941189316623) (lf 26941189316623)) (lf 12544308436063486623764) (lf 3547567)) (node (node (lf 13892706443) (lf 126450682986524) (lf 13892706443) (lf 13892706443)) (node (lf 101167016493206) (lf 15235514556) (lf 101167016493206) (lf 101167016493206)) (lf 1013430876934635680) (lf 3408193)) (node (node (lf 3825410071) (lf 837765193840148526) (lf 3825410071) (lf 3825410071)) (node (lf 55531042054213) (lf 846766899831537684) (lf 55531042054213) (lf 55531042054213)) (lf 1859755) (lf 3219847)) (node (node (lf 2885984291) (lf 1144031965579558970) (lf 2885984291) (lf 2885984291)) (node (lf 114912724082885) (lf 11811930160) (lf 114912724082885) (lf 114912724082885)) (lf 1728691) (lf 1144009971790233646))) (node (node (node (lf 598057) (lf 95660598984732) (lf 598057) (lf 598057)) (node (lf 131403519221903) (lf 1044959917515800588) (lf 131403519221903) (lf 131403519221903)) (lf 123709622509721) (lf 3195157)) (node (node (lf 11879456911) (lf 1026916379263352876) (lf 11879456911) (lf 11879456911)) (node (lf 94905178124557991190806554) (lf 666609716973174796) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 128108474179749) (lf 3457359)) (node (node (lf 14563942553) (lf 1008901980485746734) (lf 14563942553) (lf 14563942553)) (node (lf 7896134315035445444742) (lf 120958896750614) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8523735143) (lf 9060057116)) (node (node (lf 1026919682362613892) (lf 1135024767532761164) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1695823) (lf 14497054808) (lf 1695823) (lf 1695823)) (lf 16443580633) (lf 102263507550266))) (node (node (node (lf 7379454317793767374980) (lf 117659421491228) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1482931) (lf 124809334931478) (lf 1482931) (lf 1482931)) (lf 1126020867820241050) (lf 3490077)) (node (node (lf 10403111059) (lf 117661569237036) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 107761535320076) (lf 1564735) (lf 1564735)) (lf 15638257893) (lf 3490139)) (node (node (lf 981886983751221386) (lf 9371864822732938641460) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14027399367) (lf 101165807632416) (lf 14027399367) (lf 14027399367)) (lf 16040927409) (lf 119855827861532)) (node (node (lf 7046766631) (lf 123159664394324) (lf 7046766631) (lf 7046766631)) (node (lf 1071971074416623758) (lf 127558113624158) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2056379) (lf 117661569687630)))) (node (node (node (node (lf 1204363) (lf 119861129830490) (lf 1204363) (lf 1204363)) (node (lf 11745452195) (lf 1035951073959657568) (lf 11745452195) (lf 11745452195)) (lf 15101206673) (lf 14093884496544365527102)) (node (node (lf 81000833945388945089052676) (lf 117661435002908) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9002857885867424759956) (lf 124809335062566) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 53332690018385) (lf 3424565)) (node (node (lf 1252013892092182534) (lf 1135030259721961516) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 175925618933792) (lf 127552879132686) (lf 175925618933792) (lf 175925618933792)) (lf 909355) (lf 3457387)) (node (node (lf 104464343318678) (lf 8486421110491804434490) (lf 104464343318678) (lf 104464343318678)) (node (lf 14698537163) (lf 120957419896870) (lf 14698537163) (lf 14698537163)) (lf 811091) (lf 125353386082348))) (node (node (node (lf 122887) (lf 1026943869269082208) (lf 122887) (lf 122887)) (node (lf 91277957943850287122169894) (lf 1022401787203895308) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 118761685926086) (lf 3227913)) (node (node (lf 1140973581) (lf 125358687682588) (lf 1140973581) (lf 1140973581)) (node (lf 1405154423310975000) (lf 15235317828) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 1013430876934635680) (lf 3547567)) (node (node (lf 5972893717) (lf 8486340039101441851438) (lf 5972893717) (lf 5972893717)) (node (lf 918844288368394372) (lf 101165002326036) (lf 918844288368394372) (lf 918844288368394372)) (lf 8389501029) (lf 3441021)) (node (node (lf 12013887651) (lf 8486529196882861523002) (lf 12013887651) (lf 12013887651)) (node (lf 121510062301381) (lf 104465953177656) (lf 121510062301381) (lf 121510062301381)) (lf 8389566549) (lf 98964972666932))) (node (node (node (lf 1384583) (lf 5637505052) (lf 1384583) (lf 1384583)) (node (lf 8781442908838841073806) (lf 1022431474152505358) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 15101272217) (lf 3211543)) (node (node (lf 14026940557) (lf 981883680853491756) (lf 14026940557) (lf 14026940557)) (node (lf 105015911211163) (lf 693631314737446924) (lf 105015911211163) (lf 105015911211163)) (lf 9003074083391570215076) (lf 3244369)) (node (node (lf 50031738724379) (lf 1008923975952891950) (lf 50031738724379) (lf 50031738724379)) (node (lf 1646665) (lf 846764701210902554) (lf 1646665) (lf 1646665)) (lf 8523735087) (lf 95666571690012)) (node (node (lf 10847144907794660253702) (lf 117661569286222) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 52232104501263) (lf 15570796648) (lf 52232104501263) (lf 52232104501263)) (lf 16376463576) (lf 1035930177802911802))) (node (node (node (lf 1812062219) (lf 1035923578652311580) (lf 1812062219) (lf 1812062219)) (node (lf 1532083) (lf 15234973722) (lf 1532083) (lf 1532083)) (lf 123709890977997) (lf 3244321)) (node (node (lf 14161240211) (lf 1144027563506122796) (lf 14161240211) (lf 14161240211)) (node (lf 69823216705583) (lf 9396011020) (lf 69823216705583) (lf 69823216705583)) (lf 15638257833) (lf 3375457)) (node (node (lf 18143888187405) (lf 9371873829932193398836) (lf 18143888187405) (lf 18143888187405)) (node (lf 14564270277) (lf 104464342564896) (lf 14564270277) (lf 14564270277)) (lf 15906513073) (lf 126452897726492)) (node (node (lf 7046832169) (lf 1008926169741606996) (lf 7046832169) (lf 7046832169)) (lf 53331750412365) (lf 208915598884980) (lf 1026933973664432206))))) (node (node (node (node (node (lf 155659) (lf 14362402900) (lf 155659) (lf 155659)) (node (lf 15637749927) (lf 1135030259721961556) (lf 15637749927) (lf 15637749927)) (lf 123709085573325) (lf 139104127525053)) (node (node (lf 10403045515) (lf 927840484519739420) (lf 10403045515) (lf 10403045515)) (node (lf 1482805) (lf 1022435873407041568) (lf 1482805) (lf 1482805)) (lf 138553499295962) (lf 3162407)) (node (node (lf 83417800140907063963435012) (lf 126450682986540) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 140200551866543) (lf 90169483231246) (lf 140200551866543) (lf 140200551866543)) (lf 15638241449) (lf 3375461)) (node (node (lf 10805797015) (lf 981902378591273012) (lf 10805797015) (lf 10805797015)) (node (lf 1663051) (lf 10738188320) (lf 1663051) (lf 1663051)) (lf 130857723101360) (lf 95666437472300))) (node (node (node (lf 1597603) (lf 126458199597158) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 1144039664040001636) (lf 24741897609229) (lf 24741897609229)) (lf 14430134467) (lf 140204511707326)) (node (node (lf 112159850864772) (lf 1008919572671741980) (lf 112159850864772) (lf 112159850864772)) (node (lf 12819308695) (lf 11812167728) (lf 12819308695) (lf 12819308695)) (lf 1585320401457315872) (lf 3391803)) (node (node (lf 14429659287) (lf 7600869301964008489006) (lf 14429659287) (lf 14429659287)) (node (lf 14161584323) (lf 84672327663636) (lf 14161584323) (lf 14161584323)) (lf 1941731) (lf 3359091)) (node (node (lf 6509830173) (lf 1008908577555513402) (lf 6509830173) (lf 6509830173)) (node (lf 1679437) (lf 7969876242132420296752) (lf 1679437) (lf 1679437)) (lf 2007251) (lf 810743599364210734))) (node (node (node (lf 1237127) (lf 1035953267547095140) (lf 1237127) (lf 1237127)) (node (lf 105015240155307) (lf 124807187365900) (lf 105015240155307) (lf 105015240155307)) (lf 1777753) (lf 3260685)) (node (node (lf 3288473613) (lf 1144034160575987740) (lf 3288473613) (lf 3288473613)) (node (lf 12416622761) (lf 15235481688) (lf 12416622761) (lf 12416622761)) (lf 1859779) (lf 3211591)) (node (node (lf 10805780631) (lf 963883581632528430) (lf 10805780631) (lf 10805780631)) (node (lf 12027628456416746422278) (lf 104463537258516) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 7315497005) (lf 3383707)) (node (node (lf 88253503491431971867082756) (lf 9371873843126332932172) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 121509793800333) (lf 13154877508) (lf 121509793800333) (lf 121509793800333)) (lf 2072821) (lf 1008905281503756340))) (node (node (node (lf 1646725) (lf 126450682658844) (lf 1646725) (lf 1646725)) (node (lf 3288719405) (lf 1022407285298987028) (lf 3288719405) (lf 3288719405)) (lf 12765696389844702937114) (lf 3162395)) (node (node (lf 1543675923) (lf 117660226895916) (lf 1543675923) (lf 1543675923)) (node (lf 9224227823600260169882) (lf 87970325725196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 128108608413863) (lf 3178841)) (node (node (lf 12550627475) (lf 9298167915131978907694) (lf 12550627475) (lf 12550627475)) (node (lf 5436416069) (lf 101165404979226) (lf 5436416069) (lf 5436416069)) (lf 1958063) (lf 112159246352412)) (node (node (lf 15503515811) (lf 1026938376609890382) (lf 15503515811) (lf 15503515811)) (node (lf 131405666967751) (lf 127556100358206) (lf 131405666967751) (lf 131405666967751)) (lf 1024123) (lf 112159112200268)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353251864660) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 1144052852273938516) (lf 12416589993) (lf 12416589993)) (lf 14027448521) (lf 9335178535360133824700)) (node (node (lf 13624369291) (lf 1026919677798285340) (lf 13624369291) (lf 13624369291)) (node (lf 11363716796102272647188) (lf 15235022880) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 53332690034767) (lf 3375405)) (node (node (lf 810731505810817156) (lf 125358687682604) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228325425) (lf 120958896685070) (lf 4228325425) (lf 4228325425)) (lf 1908905) (lf 3359079)) (node (node (lf 12819112087) (lf 1144031965176905780) (lf 12819112087) (lf 12819112087)) (node (lf 6107521091) (lf 107763145932836) (lf 6107521091) (lf 6107521091)) (lf 958563) (lf 113258623778860))) (node (node (node (lf 172037) (lf 139652339130494) (lf 172037) (lf 172037)) (node (lf 11068532859376786292748) (lf 9371954915616207143002) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 981902380672499858) (lf 3416479)) (node (node (lf 9961593105863934074886) (lf 119852807913500) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12819161239) (lf 124807724630084) (lf 12819161239) (lf 12819161239)) (lf 123709890896033) (lf 3522875)) (node (node (lf 1253401) (lf 8486313017503677579310) (lf 1253401) (lf 1253401)) (node (lf 8338874188302428700867) (lf 990879888884105236) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1958091) (lf 3252619)) (node (node (lf 123156108083344) (lf 1026938375267713082) (lf 123156108083344) (lf 123156108083344)) (node (lf 12249124497688531386380) (lf 118759067680816) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2056371) (lf 117659422220334))) (node (node (node (lf 204817) (lf 1135033558861054054) (lf 204817) (lf 204817)) (node (lf 131403519221927) (lf 1022431474018287628) (lf 131403519221927) (lf 131403519221927)) (lf 12691792317210304249880) (lf 3260687)) (node (node (lf 5436219409) (lf 1144039658134208540) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751532957909018) (lf 15571116136) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 107598678076773038304280612) (lf 3440973)) (node (node (lf 12416393365) (lf 9371873826633658515502) (lf 12416393365) (lf 12416393365)) (node (lf 127007486173379) (lf 9932881940) (lf 127007486173379) (lf 127007486173379)) (lf 16980484325) (lf 3506559)) (node (node (lf 810740302977712260) (lf 981902380201885772) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8707854109071898132620) (lf 114361826525264) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16980549813) (lf 1135006071070359604))) (node (node (node (lf 1384601) (lf 918829986595848220) (lf 1384601) (lf 1384601)) (node (lf 3959857203) (lf 124804502634516) (lf 3959857203) (lf 3959857203)) (lf 121510733439131) (lf 3391773)) (node (node (lf 10403094675) (lf 1008918473160097836) (lf 10403094675) (lf 10403094675)) (node (lf 138551150198964) (lf 120958896668684) (lf 138551150198964) (lf 138551150198964)) (lf 1071983720075411622) (lf 3391835)) (node (node (lf 14698373275) (lf 9298194936729743179822) (lf 14698373275) (lf 14698373275)) (node (lf 7047094345) (lf 90170691190816) (lf 7047094345) (lf 7047094345)) (lf 17114718415) (lf 9060384796)) (node (node (lf 2751782949) (lf 9371927887421373104206) (lf 2751782949) (lf 2751782949)) (node (lf 1071971074416656582) (lf 13959413840) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2072827) (lf 1135019265209892940)))) (node (node (node (node (lf 1597573) (lf 139646903238740) (lf 1597573) (lf 1597573)) (node (lf 3154485291) (lf 1135026967227105370) (lf 3154485291) (lf 3154485291)) (lf 15101206733) (lf 14093884496544902529118)) (node (node (lf 24740957921293) (lf 117660226895900) (lf 24740957921293) (lf 24740957921293)) (node (lf 103916265447573) (lf 124809335046180) (lf 103916265447573) (lf 103916265447573)) (lf 1576312652513886286) (lf 3359023)) (node (node (lf 98966248267908) (lf 1026940568519524396) (lf 98966248267908) (lf 98966248267908)) (node (lf 175926021652528) (lf 108861181181966) (lf 175926021652528) (lf 175926021652528)) (lf 892971) (lf 3342697)) (node (node (lf 12819062927) (lf 9371972909123995729972) (lf 12819062927) (lf 12819062927)) (node (lf 14698520779) (lf 96768163708966) (lf 14698520779) (lf 14698520779)) (lf 974947) (lf 119855693643820))) (node (node (node (lf 1220741) (lf 1135026961791287386) (lf 1220741) (lf 1220741)) (node (lf 34637904994319) (lf 1022395190134030348) (lf 34637904994319) (lf 34637904994319)) (lf 12544308434414017740820) (lf 3383707)) (node (node (lf 13892968591) (lf 139646433132572) (lf 13892968591) (lf 13892968591)) (node (lf 104465954029718) (lf 16846127292) (lf 104465954029718) (lf 104465954029718)) (lf 123709823844512) (lf 3473729)) (node (node (lf 5972893719) (lf 963872586516086830) (lf 5972893719) (lf 5972893719)) (node (lf 55531042086981) (lf 90169885884436) (lf 55531042086981) (lf 55531042086981)) (lf 1663147) (lf 3375485)) (node (node (lf 11208532131) (lf 8486484160886587736122) (lf 11208532131) (lf 11208532131)) (node (lf 121510062301387) (lf 127555160834096) (lf 121510062301387) (lf 121510062301387)) (lf 1126034062429536434) (lf 837768495663366196))) (node (node (node (lf 79791760605869320014184452) (lf 102258474057756) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 96218744414351) (lf 15234859020) (lf 96218744414351) (lf 96218744414351)) (lf 14564384969) (lf 3227925)) (node (node (lf 14026940559) (lf 1144009971319816236) (lf 14026940559) (lf 14026940559)) (node (lf 105016045559963) (lf 81373255860236) (lf 105016045559963) (lf 105016045559963)) (lf 9003074085041039229124) (lf 3490127)) (node (node (lf 14564139161) (lf 1035923578652622894) (lf 14564139161) (lf 14564139161)) (node (lf 8486430125394151096454) (lf 12617695254) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449927759) (lf 95660598853637)) (node (node (lf 1368103) (lf 1144031966787518540) (lf 1368103) (lf 1368103)) (node (lf 52232238784583) (lf 14765490270) (lf 52232238784583) (lf 52232238784583)) (lf 16443580601) (lf 117660227510330))) (node (node (node (lf 1138699) (lf 981880382318559260) (lf 1138699) (lf 1138699)) (node (lf 12550840499) (lf 1022405086678351898) (lf 12550840499) (lf 12550840499)) (lf 1126020867820175514) (lf 3522845)) (node (node (lf 12013723795) (lf 1026933971449659436) (lf 12013723795) (lf 12013723795)) (node (lf 4228341807) (lf 118756651761676) (lf 4228341807) (lf 4228341807)) (lf 15638257893) (lf 3539291)) (node (node (lf 18143888236565) (lf 963883582035181620) (lf 18143888236565) (lf 18143888236565)) (node (lf 14564270279) (lf 120958896832544) (lf 14564270279) (lf 14564270279)) (lf 16040730801) (lf 123151744991239)) (node (node (lf 3825541157) (lf 126458199326804) (lf 3825541157) (lf 3825541157)) (node (lf 1071970524325265550) (lf 15570108510) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2072701) (lf 117661569704014)))) (node (node (node (node (lf 1335435) (lf 123159664697440) (lf 1335435) (lf 1335435)) (node (lf 12550791339) (lf 1135030265761988704) (lf 12550791339) (lf 12550791339)) (lf 8265082710607389065360) (lf 115457101795695841518534718)) (node (node (lf 81000834017446539126980612) (lf 1026932871938015260) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002839869819446395028) (lf 1022431476434206768) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 53332690018337) (lf 3473717)) (node (node (lf 152833727062022) (lf 1144037459110920236) (lf 152833727062022) (lf 152833727062022)) (node (lf 1597507) (lf 82473304375316) (lf 1597507) (lf 1597507)) (lf 811051) (lf 3506539)) (node (node (lf 104464343318670) (lf 963883582437834810) (lf 104464343318670) (lf 104464343318670)) (node (lf 13893197963) (lf 11140841510) (lf 13893197963) (lf 13893197963)) (lf 811059) (lf 126452763508780))) (node (node (node (lf 188423) (lf 1026943869403299936) (lf 188423) (lf 188423)) (node (lf 91277957880799342247591950) (lf 1022405085738827788) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 118761685926038) (lf 3260681)) (node (node (lf 2214731791) (lf 126458199326748) (lf 2214731791) (lf 2214731791)) (node (lf 12416622745) (lf 124809335324742) (lf 12416622745) (lf 12416622745)) (lf 827491) (lf 3195205)) (node (node (lf 3825475609) (lf 9297996778346138517550) (lf 3825475609) (lf 3825475609)) (node (lf 8412634141899923931268) (lf 855787293226024980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315693645) (lf 3473789)) (node (node (lf 8338730055520019054755) (lf 9298194943326812946490) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724033677) (lf 14765457464) (lf 114912724033677) (lf 114912724033677)) (lf 8389566517) (lf 98961684070407))) (node (node (node (lf 1646727) (lf 14361657372) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715651726) (lf 15234875406) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1008925627905540248) (lf 3227927)) (node (node (lf 11879587985) (lf 1008905279020367916) (lf 11879587985) (lf 11879587985)) (node (lf 9224227824150620029098) (lf 84671790792716) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 57731273252903) (lf 3260753)) (node (node (lf 50031738707987) (lf 1035945573717164078) (lf 50031738707987) (lf 50031738707987)) (node (lf 4899528773) (lf 990879889286758426) (lf 4899528773) (lf 4899528773)) (lf 7449731119) (lf 98964972404764)) (node (node (lf 11342766243) (lf 1008919572671791182) (lf 11342766243) (lf 11342766243)) (node (lf 100949364644900102929465414) (lf 107764890763326) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16376463544) (lf 1035930177937129530))) (node (node (node (lf 9597722763) (lf 1135002771930857500) (lf 9597722763) (lf 9597722763)) (node (lf 1466531) (lf 1022407286104293408) (lf 1466531) (lf 1466531)) (lf 139103322218715) (lf 3277089)) (node (node (lf 7748434236364146507923) (lf 14361985068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819325103) (lf 127552744914956) (lf 12819325103) (lf 12819325103)) (lf 15638257865) (lf 3408225)) (node (node (lf 1279039888305635348) (lf 117659824455732) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15638012101) (lf 114359947362336) (lf 15638012101) (lf 15638012101)) (lf 15638077617) (lf 138547391594524)) (node (node (lf 7046897705) (lf 1035947767908483156) (lf 7046897705) (lf 7046897705)) (lf 101553310987325458780586000) (lf 208915598884972) (lf 1135020364721520718))))) (node (node (node (node (node (lf 286731) (lf 119855693643860) (lf 286731) (lf 286731)) (node (lf 11879653541) (lf 1144037459110920276) (lf 11879653541) (lf 11879653541)) (lf 14027448525) (lf 1139548161054703836)) (node (node (lf 11476787339) (lf 98961684070428) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 124809335013408) (lf 31339638464533) (lf 31339638464533)) (lf 1135030266232520908) (lf 3227943)) (node (node (lf 83418980732527781374738436) (lf 139646433132588) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564847) (lf 91268994875406) (lf 1564847) (lf 1564847)) (lf 15638241481) (lf 3424613)) (node (node (lf 10805797007) (lf 1008923976355545140) (lf 10805797007) (lf 10805797007)) (node (lf 5302231115) (lf 96768029491236) (lf 5302231115) (lf 5302231115)) (lf 130857454665904) (lf 98964972404780))) (node (node (node (lf 7158066364012550996100) (lf 138552827486332) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 1135033564296872038) (lf 26941055082509) (lf 26941055082509)) (lf 14430134419) (lf 3187075)) (node (node (lf 1171471) (lf 1035941170838618140) (lf 1171471) (lf 1171471)) (node (lf 12416508055) (lf 16845766704) (lf 12416508055) (lf 12416508055)) (lf 1585320401457250336) (lf 3440955)) (node (node (lf 1237139) (lf 963869287981154350) (lf 1237139) (lf 1237139)) (node (lf 13624729795) (lf 6051252713483388846100) (lf 13624729795) (lf 13624729795)) (lf 1941707) (lf 3391859)) (node (node (lf 10625756950164750401552) (lf 1035930175722389562) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 42336231399437) (lf 107763951239216) (lf 42336231399437) (lf 42336231399437)) (lf 2007219) (lf 837765197128482862))) (node (node (node (lf 1368199) (lf 1135032459349426276) (lf 1368199) (lf 1368199)) (node (lf 97318524510351) (lf 1022421578413490188) (lf 97318524510351) (lf 97318524510351)) (lf 53332287332425) (lf 3162383)) (node (node (lf 5435957261) (lf 1035951066443415580) (lf 5435957261) (lf 5435957261)) (node (lf 12416622745) (lf 15235514462) (lf 12416622745) (lf 12416622745)) (lf 1859747) (lf 3260743)) (node (node (lf 12416393367) (lf 8265069182209072152622) (lf 12416393367) (lf 12416393367)) (node (lf 12027736542807803314182) (lf 107762072190996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1941733) (lf 3408255)) (node (node (lf 88255274414891845003001860) (lf 117661435068492) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8707854109071898132676) (lf 108864268386374) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007269) (lf 1026919680013271092))) (node (node (node (lf 1253521) (lf 139646432804892) (lf 1253521) (lf 1253521)) (node (lf 11879702697) (lf 124807187431444) (lf 11879702697) (lf 11879702697)) (lf 12765696388194831515674) (lf 3244315)) (node (node (lf 1812111379) (lf 1026922976333217836) (lf 1812111379) (lf 1812111379)) (node (lf 139100906021045) (lf 90169349013516) (lf 139100906021045) (lf 139100906021045)) (lf 131407143297191) (lf 3227993)) (node (node (lf 14698111123) (lf 9371954891426951331886) (lf 14698111123) (lf 14698111123)) (node (lf 5973286981) (lf 120958896783386) (lf 5973286981) (lf 5973286981)) (lf 17114718439) (lf 113258757996572)) (node (node (lf 15503581351) (lf 1035945575864647758) (lf 15503581351) (lf 15503581351)) (node (lf 114912858267791) (lf 13154107460) (lf 114912858267791) (lf 114912858267791)) (lf 1040507) (lf 117661435469900)))) (node (node (node (node (lf 1138821) (lf 126452763508820) (lf 1138821) (lf 1138821)) (node (lf 15637815465) (lf 1008926177660502106) (lf 15637815465) (lf 15637815465)) (lf 15101206735) (lf 2089087)) (node (node (lf 7453250302387237781643) (lf 1035926877187244060) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447603) (lf 124807187562532) (lf 103916265447603) (lf 103916265447603)) (lf 69825498701915) (lf 3440941)) (node (node (lf 83572884127876) (lf 126458199326764) (lf 83572884127876) (lf 83572884127876)) (node (lf 4228325409) (lf 103363623239694) (lf 4228325409) (lf 4228325409)) (lf 909421) (lf 3408231)) (node (node (lf 12819112079) (lf 9371927873127721943092) (lf 12819112079) (lf 12819112079)) (node (lf 6107521035) (lf 118758262374436) (lf 6107521035) (lf 6107521035)) (lf 958547) (lf 8926167084))) (node (node (node (lf 303109) (lf 1008926172224684122) (lf 303109) (lf 303109)) (node (lf 11068532857727317475340) (lf 9371972930014716657754) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 48933972254741) (lf 3449251)) (node (node (lf 13892722831) (lf 123151745450012) (lf 13892722831) (lf 13892722831)) (node (lf 104465954128038) (lf 124808529936464) (lf 104465954128038) (lf 104465954128038)) (lf 123709622460577) (lf 3350935)) (node (node (lf 1677910037) (lf 9371756733043346669614) (lf 1677910037) (lf 1677910037)) (node (lf 1613893) (lf 720657310548230164) (lf 1613893) (lf 1613893)) (lf 1958059) (lf 3449251)) (node (node (lf 1335331) (lf 1035945574522470458) (lf 1335331) (lf 1335331)) (node (lf 12249124496039062568972) (lf 120958090985520) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1859795) (lf 1026916381478387758))) (node (node (node (lf 335889) (lf 1135033558995271782) (lf 335889) (lf 335889)) (node (lf 105015240155279) (lf 124809334849548) (lf 105015240155279) (lf 105015240155279)) (lf 123709622509769) (lf 3326223)) (node (node (lf 9731956877) (lf 1144052852273938460) (lf 9731956877) (lf 9731956877)) (node (lf 11585104751532957843482) (lf 846758103201513484) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 107598678076771388835266596) (lf 3457357)) (node (node (lf 14563877013) (lf 117659421802542) (lf 14563877013) (lf 14563877013)) (node (lf 127008023044291) (lf 87970996813846) (lf 127008023044291) (lf 127008023044291)) (lf 16980484301) (lf 3539327)) (node (node (lf 1026913085091496068) (lf 1008923977966157900) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8707854107422429315212) (lf 13960183888) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443547829) (lf 1144013270325116980))) (node (node (node (lf 1646745) (lf 927837185984806940) (lf 1646745) (lf 1646745)) (node (lf 3557187603) (lf 1044959918052671508) (lf 3557187603) (lf 3557187603)) (lf 121510733373595) (lf 3440925)) (node (node (lf 12013707411) (lf 1026932871938015276) (lf 12013707411) (lf 12013707411)) (node (lf 16912982202) (lf 103363489021964) (lf 16912982202) (lf 16912982202)) (lf 1908841) (lf 3440987)) (node (node (lf 120409073868947) (lf 963872586918740020) (lf 120409073868947) (lf 120409073868947)) (node (lf 7047159881) (lf 91270202834976) (lf 7047159881) (lf 7047159881)) (lf 17114718383) (lf 14362386460)) (node (node (lf 3288670247) (lf 9298194954321929224270) (lf 3288670247) (lf 3288670247)) (node (lf 8781587041621250719886) (lf 120960775340120) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2089211) (lf 1144026464464650316)))) (node (node (node (node (lf 1138823) (lf 139646433132551) (lf 1138823) (lf 1138823)) (node (lf 3959791659) (lf 1144034166481862746) (lf 3959791659) (lf 3959791659)) (lf 14027432081) (lf 14093884496544902529086)) (node (node (lf 42334217805837) (lf 1008908577555300380) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915996881045) (lf 15235055652) (lf 103915996881045) (lf 103915996881045)) (lf 1576329145255452750) (lf 3457327)) (node (node (lf 1237015) (lf 1144034160575987756) (lf 1237015) (lf 1237015)) (node (lf 175926021652512) (lf 118756785979406) (lf 175926021652512) (lf 175926021652512)) (lf 909411) (lf 3359083)) (node (node (lf 12819030159) (lf 9372080995515052818484) (lf 12819030159) (lf 12819030159)) (node (lf 13758980235) (lf 101166210285606) (lf 13758980235) (lf 13758980235)) (lf 974931) (lf 123154228576300))) (node (node (node (lf 1351813) (lf 1144034161046044762) (lf 1351813) (lf 1351813)) (node (lf 34637770711055) (lf 1022398488668962828) (lf 34637770711055) (lf 34637770711055)) (lf 119311441748167) (lf 3178761)) (node (node (lf 7600842263877932630150) (lf 119861129461788) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 104465551376534) (lf 1859772) (lf 104465551376534) (lf 104465551376534)) (lf 123709823778976) (lf 3506497)) (node (node (lf 2214797333) (lf 8043618181331607306286) (lf 2214797333) (lf 2214797333)) (node (lf 97926090784102505085681668) (lf 7010555462912068419604) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9224444023323630321834) (lf 3391869)) (node (node (lf 11476967587) (lf 9298140900131284402234) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082829) (lf 120958897029176) (lf 114912724082829) (lf 114912724082829)) (lf 2007157) (lf 918833288956182580))) (node (node (node (lf 1187975) (lf 112155286667292) (lf 1187975) (lf 1187975)) (node (lf 7010555477762724118670) (lf 1022413881966198798) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 14564384921) (lf 3277077)) (node (node (lf 10805715085) (lf 927840484519739436) (lf 10805715085) (lf 10805715085)) (node (lf 103916399648923) (lf 846761401736445964) (lf 103916399648923) (lf 103916399648923)) (lf 9003074085041039229092) (lf 3178833)) (node (node (lf 7969822190145161576596) (lf 1144009971320127534) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8486466154191170060422) (lf 120956346155030) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449927727) (lf 95666437472284)) (node (node (lf 10846892702916925472774) (lf 9371927886321861476428) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 44535523106831) (lf 1802428) (lf 44535523106831) (lf 44535523106831)) (lf 16443449529) (lf 117660227526714))) (node (node (node (lf 1006739467) (lf 1008901980485435420) (lf 1006739467) (lf 1006739467)) (node (lf 12148170915) (lf 124807187480602) (lf 12148170915) (lf 12148170915)) (lf 9224362949183415074970) (lf 3178785)) (node (node (lf 14161207443) (lf 1035941170838618156) (lf 14161207443) (lf 14161207443)) (node (lf 8523341883) (lf 120955675066380) (lf 8523341883) (lf 8523341883)) (lf 1908967) (lf 3318163)) (node (node (lf 18143888236557) (lf 8486430114392524308532) (lf 18143888236557) (lf 18143888236557)) (node (lf 15638012103) (lf 103364831199264) (lf 15638012103) (lf 15638012103)) (lf 15906709713) (lf 123154362794012)) (node (node (lf 7046766629) (lf 138552827412564) (lf 7046766629) (lf 7046766629)) (lf 1712209) (lf 1711436586065756268) (lf 981897977390645326)))) (node (node (node (node (lf 1597579) (lf 123159664713824) (lf 1597579) (lf 1597579)) (node (lf 11745452171) (lf 1144037465016746080) (lf 11745452171) (lf 11745452171)) (lf 1728595) (lf 17114808558)) (node (node (lf 79174300680324) (lf 1144026463994478620) (lf 79174300680324) (lf 79174300680324)) (node (lf 12819308723) (lf 124809335144496) (lf 12819308723) (lf 12819308723)) (lf 53332689952801) (lf 3178809)) (node (node (lf 152833659912198) (lf 1135032458745249836) (lf 152833659912198) (lf 152833659912198)) (node (lf 4765294659) (lf 846761402273316884) (lf 4765294659) (lf 4765294659)) (lf 614443) (lf 3539307)) (node (node (lf 104464343285902) (lf 8486430117691059191866) (lf 104464343285902) (lf 104464343285902)) (node (lf 14698504387) (lf 101166881374256) (lf 14698504387) (lf 14698504387)) (lf 679987) (lf 138547391594540))) (node (node (node (lf 319495) (lf 1135030260326170720) (lf 319495) (lf 319495)) (node (lf 91277957943850287122169870) (lf 1022407284762116108) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 972895731106496662) (lf 3326217)) (node (node (lf 3288473615) (lf 138552827412508) (lf 3288473615) (lf 3288473615)) (node (lf 1515701) (lf 124809335406672) (lf 1515701) (lf 1515701)) (lf 843875) (lf 3227973)) (node (node (lf 5972959257) (lf 9371783754641110941742) (lf 5972959257) (lf 5972959257)) (node (lf 1026930679425286276) (lf 120958896734228) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7315693613) (lf 3506557)) (node (node (lf 1351717) (lf 9371981919621785370682) (lf 1351717) (lf 1351717)) (node (lf 130306960662733) (lf 12348801080) (lf 130306960662733) (lf 130306960662733)) (lf 7852564565) (lf 117659824857140))) (node (node (node (lf 1187973) (lf 119852807585820) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715618958) (lf 16845488142) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1794139) (lf 3277079)) (node (node (lf 14027071633) (lf 1026919677798285356) (lf 14027071633) (lf 14027071633)) (node (lf 9224227824150620029082) (lf 846764700271378444) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 108203214782563847118798918) (lf 3342673)) (node (node (lf 50031738707979) (lf 1135024765519495214) (lf 50031738707979) (lf 50031738707979)) (node (lf 5436416071) (lf 720660609083113498) (lf 5436416071) (lf 5436416071)) (lf 1958119) (lf 98965106622492)) (node (node (lf 11745435815) (lf 1144027563506171982) (lf 11745435815) (lf 11745435815)) (node (lf 100949364644900102929465358) (lf 120959030509630) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16376332472) (lf 1135009369605242938))) (node (node (node (lf 10403029131) (lf 1144009971319816220) (lf 10403029131) (lf 10403029131)) (node (lf 1466515) (lf 1022413883174158368) (lf 1466515) (lf 1466515)) (lf 139103053766861) (lf 3326241)) (node (node (lf 1220629) (lf 119852807913516) (lf 1220629) (lf 1220629)) (node (lf 1564859) (lf 81373390077966) (lf 1564859) (lf 1564859)) (lf 15638257833) (lf 3473761)) (node (node (lf 1279039888305635340) (lf 1008905279020630068) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14564335817) (lf 118757993938976) (lf 14564335817) (lf 14564335817)) (lf 130857723298000) (lf 138547525812252)) (node (node (lf 11342766245) (lf 1144034160575987796) (lf 11342766245) (lf 11342766245)) (lf 12396576851988690042896) (lf 1711436586065756268) (lf 1135020364855738446))))))
set_option maxRecDepth 524288 in
private def p22312 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x209c5c5884717bb171c28084d4971721342e884bd17161ec417c879f0a7e30225c5c307006e00e412e857d1a722f945ee84c9171534e617982f70fbe09ec6428c8d0dab0afc178461b8ab2179c27b84e909d60d0c1ee86d50e061d3430d82f903ce1ec269bc4910ab2179c6838d3719be186c42682f9098613dc2af84eb0f62160412185369a6f1d0c3a286fb094e06943be4d358e461c22313c03b0c4d34ce183826a89bf154c26f463b8e5a18ec02a467f8dbe069c357867e9a13100468480549a631c1c397873a9a5f051c0394d2d849207a2695cd131a22177a372c6e50cb31cc432c4d2988b601ca688c1511a211c9e39c87270b4134660d38d190cb9194e39986529a4f345c31c411b81ca046a692cd25091a123c4f54d25943e124c4f14c7189222782320cc710c81348e22d8d21883601ca68fc045008e0ada394c72f0e521682373c72d0dcd347633b86478e62191a68dc1a70dce3466396867a99fb33f450a46d98db2345e39986409a2b04ac1594d1382a6344606e80729a1f011402382b29a1b0dfc2ed4d079a0e2ae2685c6410e66196a419c48f142118f6419883100e5113622680550c7a1ba2684c63b0e5a1b6a683c5f305dd341602182608d031cb4340484b9092212c0394d0381aa01ca680c15500e533fe2d58451087933f624989e899f70d442298441028a12e267cc217059d316660385bb18b133de1678c4908d133d6211832906a533ce2a185fc99e30a0c1408c98860b17bc2b7830498931ab435d86f48dd731243754ce78bd2123c6734cef82aa0834676c0e100e533ae35d86ac8e271c8c3894c878a42321c3544ce984ca08fa673c2f70c3533961a884e899c71d0c35186178bce185c2cc82ca99c3312c39a46fd8e721bf266fc5d10aa6185223bc5310b5e11da64bc701192d337604b8335075d336e3a286b099b3099418c46658e62199266bc63d00a91a8637b86a08c6b18d43464cd58a9615fa38dc71b0a41334e2b0861e993717cc2d982810506326c23c462d8c5a1cda641c27b19191bb62f487430e8e18d431687350dda320c28985fc99a3087429b4ccf8e021cfc3798c96999b02d41f84ccb8e8a1baa64bc5e908ca118c28c8c969993179c30d4cc786a22fda662c5590c35330e2f2854304ca17f418c8c5b8e6e1ce435947018bca1d0c3a386350c5a1cd43768c5a8c6318c43804c198be63062660c22302d2324e17f8c92997f17cc13d82ff05bd32f62978cb499770be46074cb98256066a65bcc790d2932d62f983010c4932ce2f9816d181532c609582b6995f04ac2204cad873a0e6401345f78bce17dc6458cab8bce17442a986168c0316ec3004305860a1882184c3090c4132a610281ff09ad329e26184c703d11c5e31a87170a4117fe2ff8ca58a421cd43a287168de718c43794ca38a82328624985e7193e17dc39a86350dd61d0c61a4c9f89260e2c2ac85e70b16163c30a8c4708c1327639c86ec99370e7c0134c858be609ec6424c99872e0e4c0134c47988e1bb2388c7110e91325e2cb8614992b13142638026992717cc13d82e48d9f1c8c36746278c4e191c0554c918bce185a647c4c10b96153426b4c8d82560ac2645cc790e8532262d9844298ef179c63b47118e5e1c4238cc7190a4131de10a82f904ca187463b823a990f1c8c38d4c8585fe0b72641c5e908c2163c2fd4c81884604ac22146158bce185263fc6eb0e8a1b2a63ec4ab033d31ee3758c798e8a1cd234bc7230d2d31de34b87230e9518f6390863c98eb00dc0ff81b503a131ce06e81ac98e31ccc33c40f1884611ca077c0f101de16d2637c27505b931b613982b098d700d42e4811498d300d40a6807289cf130c273853698cf06d40e7429b8b920a6a632c047040601ca086c0ed0219318e076814d021931861ca853698bf01241bb8072813f00cc04f46c38e621b0a62ec6350e6a17fa62dc46308ca163c62cc5130bfd18be0e1862e98af17b42a685cb0c1131561c080728a2314442ff87350c6a1a8c39282cb0a3a1682288c5110a2a16841658c538e521cbc3534c2781d6044a60ec5f1184d18be19a85bf012e12f426787070c5e1b3634786cd183a147c1d74c5180ce117238ec6d10a4218c438e4c4f8ae20fd2626c16702d6009a606c4230be2303423c839f06a9312e3a286a298931d1437d4c478c5a1d1a622c12b03412fe65fc847898870fec2534c4185de2f025fec26517f930762a28c1c982f12f42e0853f182d30fe0818432987b04ac21e4c3b8336093c0cc4c398982135261bc65d0e5a192a61ac5e70ab20e2c30a859708c130ce17b8c1a8d731d3c18c86338c661ae2618c37b0bb530be13d85b4985b2ffc37d4c2b8be230a62118c27873611c2612c5f11819308e2de85430bf130862f386190c36162c28785f8982b0b342c88c14983f1d1c352c7390d49307604b822e983709b41654c1984f6087416e4c178386133a251c3fb0945305616785150bf1304e2f386eb0dda18d431687350e8e17dc28786149823191c39886d6981f179c30c87470c5a1bb41c485451812166c2304c0d8736302e21184789813179c2ad82150c2e14843a387198e721c62603c5e908421182602c32106e2171c19f4c0384ca156c17c83150c2e30063588bff8e8a1d0a5fec1a506312fee04b817e97f310a4215802697ef130c2b581e709d9) (q (ReplayFast.packedGroup 6 0x151431743e180920f82413c4c3104d341e2038d3e8dfb152c37e4cf58bda341a669c04919e917be2f78cd29ae7036404f4ca9898232a2605c5f1181503c62f880f098df17cc6374c6783fe319a631c03518c5043601a810c9ae301fc04f41e9808e07a21abc04906ad0d56024835486a701241a9435980920d62311c5ef0c45187e2f7861e8c4b17bc31241cf806e073a23ac5f108e911ce2f8847285cb17cc17244798be211e2238c5f108e1182e2f6860a814700cc05141bd898e06f2196c4c50659044e01a8112821f00d408740b7808602da276c4c309d9309e01a8c26814300cc05040a580660292088c0350221045601a811489af130426b44eb898613aa274c4c309d1073601b81cc83a700dc0e941d1806e074219ec03906790cee01c833a867f00e419f434180720d0216ec5f305b90b7e2f982de85c317cc17042e38be60b8a611c5e51845136626084d889b7130426d460d8bda1832304c5ed0c11181e2f686068c37151c30d44778be211da653c047194d301601c8c049ad70d5c26283290b6903f62da80fd1ad535be2998223044216d46b6c425084e009a6b5c5330a62023c64a442d96f20e8e5dc831317410cae19583a3003610b26b4c55309c10f861f0832706a9359e2d185da8e1b130c0f3870c9acb171c28085da9ac70b6c29b4d618a7e070c1154d5f84f60bfc6584ce58ac6130c27b8ce49a97352c6aec04908810fce0398c5f00860fca6adcbbf06262e126acc5d1144d355e0c784b896b70b0c5ad4d55943a12444f444d58b8e30c426a4b6596ca0c4c6a9cb6302ee2ba25b2cb3b02ea2d926a8c43d1a9f16942ef4d4d824a115c6a64d4b8882352c21e4d4d888210f41b98d4b86520d526a4c153035934a622c8d2895b305d40bd8ad89a8f158c1f94d4188b612e269fc56307220fc269dc45708812d6e16080728e872d240bd8af68e6f143416085dc8dfb158c20385848d470b0c09182b0881b158c285840d0afd17562f285d48c6b1bf439b46218bca2d6a2fcc6350d450c2615c85dc860b16e429d82eb8bca17e212cc4c30e19092669d80390c36092462987c6849309642f2853b0b7217e439a874518a61d0c1848621060a34ec3da82eb05ee09245e043098c4234ec6838c530aca0c243e7430598a6096468386211a760c146a0821d0bca00e430d87c70b7214ec2fc87350e8a1d0c124827b1a7d09261798cab0f96130c1244d4198a61f3a69dc2851a7635046a1c2eb156d34ee12c82850c42341c6a082eb0aca00e430d83091a8634ec42487d905ee2f0269dc0371a762e245e081c305ee1e2234ec69d0d231c8c3484d438b7a00e430d82f30492350c2de80370a7634ec2fb8b8903861e7269dc0371a761e826a1c8491a861e62124c56509ee13ac1248c5c9a8b2e245a1828717713506310821d050a341c6a04cdb8716301a53ac17914e9188612c8d070c42017c0318c5319b61f2c1358c5c99b7351462987a505f200e430d87c70b7214ec2fb469599b61a526a2cc5319a61f3a63cc563081e0fca614cc01062d17ee2f285fa9837086460d47b3966205e4572470d89ee209a310c62104b216f401c861b00be018c1358c5d0e1a1ebc3cc884505f2150c2fb470d8a7631e40e18285006e0bc45c446219a0e334c01c861b1092341c66982591a0e1c3402f803700c618843d9826b1851350e2a185f7108934f65988ae502f22d8269dc1c31711338e2b1840f0b0931e62de87850f3a0be42fb4c5d89ee30ce2af858098531e8413281c3170d1886180862096b717e456fcc7919c51b4e39186d295af0be417b87a68e1b1ecc3f082f50e1920fe41f8adf02f22d6a41fc17502f62b5a386c53b0b7a17943f087b3043209b416585d598ba1a8a21bc4370b690f7e0e18d3a84b300e430d88471a7a15941ef84f7109a341c41f8d370f3e14fc27784bd0b82133438283090baa1d1442882630d461c343a185e70ba2154c27081d518520964109821d18661f7a614c2f319551c262558c728d1f0a2438487230d3917563cf853f09de12f42ea8c290f9a170426687070e5e1a3c1158213042e1f7c6a0c27b05fa34fe17882dc8bab14fc27784bd0b4e16dc2ea84cd0e0a1c1c3a2872f0e1a1a3c115851b042e1f7c18282fd10a20abc2e881d509c134f669b80390c36211c1ef84ef0f6220fc3cf8d3b8b8212f429f8265042a13341158d398e0e1cbc3474d378f9a314e2e48c288ffb09943fe4b3398a6168241fcb3318521f3401c861b107e211a614c035006e09cc6144d278e8a1a52614c2bf05392cce01c861b108e1724599477d9a4e01521efc0390c36211c1ef85c910221f34599877c97cb158c207857e9717087417e8260906b017c031826a8efb20d43be4b338f9a20fe0e1879e8c4315843104835806a00dc08182f11665209e2af84ea87bf341c1ef8cd310a11ff610a823a8fdb06945c243df9a0e00e430d884707be1ff42b1857f081e101c41387ed10220cd401c8be6904f20fc2478835104e122c61443df87be12445c54bdd88a2176a1efc3df171720fc2ed8451104d0f7e1e98499171615941ef857e97171ec424c83d30bce177415c82f9198a1d0c3a286b107be1624131831487bf017c03283df0839186e2608bdc87bf20fc20387fd092215641fb80391a6e0e1429a852d0a62186c4268cdf0e961c8c36983df014e) (ReplayFast.packedGroup 6 0xa946a54c319a6a1bc2385c8711afe21b42a68879066a39dc3028c311789132e26583ab0da31b443854c3186820df46184e778a92181a739c20b03a516de73b85b71ce621f42a68c5710e2170c434850109ae0a4c67b4e7b857211142ef4e798bde21fa73bc8790b7e21c273ac217059539ce2dd88709ce32ffc6484e6f857e31b2736c50d049201ca735c5d30b690486010801b02423832734c0ef1cc5399e35e864e9ccb10bc1e8c0e502110f261e88527079119fe065867f07f9398e0a5810e9cc3196408c4e5f82f6041a72ec0e702ea041a72dc4a90b09396635e86629caf12845f84e5580e201b422e400b8232002c0eb4e5382a206b2728c06b0359393e291852d0799189e03d86269c9b03ac0874e4b81ae3522724ce05021e17240774e4786c618ea722c273055d32260958c891961390e2b581e709d500be0fa802f007a04cc66b4e418276046a71fc7f10926201a16bc3e7016d03e607c807f05ae05ca71ec0f90b6938ee072810683a309cc2da41b98372074271cc4a908b938de076810e85430a842da4e3587760cea719c07f014138c632c811a9c5f0c8450c84f5067d38b603b80ab0136345c3244e2b820a37e408c4e2984fe009a713c0e902c6046432e86668c2f2ffc62586169c4b16c41594e238b2a1674710cc911c3f307c1654e1d873611e270dc20703a11c0624787009c33383c3254e1789a60d0270ac42308792cce599871a9c2716641654e1180f602aa5d2c36b06ca2e92707c65d02311a5634a83149c1b35b421e46e38b7a1b8a705c5d119561c4426f4c038b6610f250cc371180520ce51288331431093e12780d304d5382629d85431219381e01c8033079530b66648c2d094d30be2f98c2e9c0b053c08a4e03991617f2700c27b1be137fe64585fa9bfb035c0524dfb8ad207942764df98ca6196a6fbc0cf014937d6081828a9be716ec6c24dc38a7a370a322c6450cad37c617e821d05c937be08184349bdb332c3354deb8b8a176a6f4cd6f05b9379e0f382b6813b1b6404e4de58a8217f26f1c5970a32118214dc2bf053537863a6873f1841377e2c582ea9b4711146d14ddd8b92372a6edc56906a213a26ecc1c30b821332169c6190a3616641694dd78b3218726eac55b19910a6e139829a9ba716ec2fd4dd18b9a18226e7c5c50bbd373613e81e89b970afc2ef4dc98b9e16d26e3c45f0909371621084629b870cd42674b6196f60b545b04dc1995a14da6dfc405072236a62b48da89b7b16f4175422b8a8608aa380c7010c3130362ae8c0c9b7716f42fd4db982b211926dbc0d7079536d613682d09b6715c429b4db1985a12926d7c081013d36b60a8807299f30e5467c4dab8e7e19cc0bf4da986a20fb26d2c3250675159e2b3861e982716ec3988c1308c21d1c6d24da797fe11846d2c5190c29368e27785da9b431bcc2314d9f820605f26cecc8b05d5366e0dc81cc8dc7040c21a82eb0dc61cfa6bfc4811afd13f622c84fd0bb536662178b4c8d830cdc36080549b2f15342e586069b2b0dd41bb85da89ab141c26a47278e4e1d1a6c9c33518ed36462e28cf70706177a2ffc3870bfd363e20884b89b1b07cc31d4d8b829a0442696cd2d08c9362613682cc983714f460d4c7798ee2fe26c3c747193a2fe26c2c54305d51cc664e862d0e61360e31486489b03046432c862a9aff153c3034d7d8a4e181a6bdc4ab0bc515be2b7861e8dd71bac2524d79899610c4371870a9aef120c3034d758a820baa6b4c54f08fe181a6a6cc7b0bf534b663d82ea9a47153c3044d118712118267cc47b08e117fe2f282190bfd33de2e285dc99e70e2c2304c7788621b843774c5989de132a61ac42308e1306e19a84ca982b0864169456d8ada187a606c2150df1300e190835697f30e2460347458bd633da288c5e50a211ce602c8d4c8e67106469147318bca3162397c5f117f11cb62f28c148e57179c60144d589821352392c55b18ed1c8e0248c0c8e43124c61a471f897e35a238dc5eb1835046e01e811a89bf12fc26f4715808e34b2383c20d1a211c0e2f58cf88dbb179467942cf8bd60b3a265c4bd099504160168104838f00bc0e341c5805e071219cc03106710cde0188336813b00ac04e40998056026204dc02b0135047e01e811e823b00f408e4119807a0462084c02d021102a601d80a8815700ec05540ad807602b20ecc03f03b1075e01f81d6821700b408541db807e076a083c02d020d0d1e0208346868b01041a246198bce1862270c4bf09c119b639c866c8c731d1431c46898e421a22322c7210c891936390864c8d8f1c8436e46bf8e421b1a35dc72d0d7d1a1e39686868cbb1cb432e46558e5a1952349c6bb0d2519d635d86748dc71c0c37146d18e061b42339c7030ce51be6391871a8d371cbc34d46e18e5e1b8237bc72f0e0d1abe35786f88d831abc36046df8d5e1c52364c6af0dbd1af635786c88d171bdc34546298e6618a2342c7330d7918fe39886848b431cac2d046398e4a1682290c71f0a41015631f80548c6f18e402a462b8c6e0152006c62b001918a6314800c8d5b1ab435d8d3f8e9e1872662c5e719890b2e2f582ca85a717ac16942cd8bd60b32168c5eb05a117f62f285fc8c3b179c30e44658bd21192234c5e908d111862f4846088c717a423144678bd2119a266c4bd0999133e25e84ce8c5f))) (q (ReplayFast.packedGroup 6 0x3b476e4e478082391a008c011003201ca77ac00f002e01ca635cc6b021d3bce1af83d507f93bc60888c6b98d603ba777c3c506751b06020831f0d813bb62088d289dd715a42754e5d826e3972631c29518c53ba604080830a6d383e0728e0e9dcf134c19e4ee587b202aa16ec1ff05b93b8e1eb80aa87ff033c04f43e98066035c039409d86ca03041d48077013a0ffa1f1c3e307d214da770c2f50e35094e17b82170c2d091e12382530a6d3b7e07382870209346609880e91a32046276ec14f021d31460358c50838f07b40d881c69db737e40834c5581c2315276cc03106ce335a71ac3791c693b5e03d80a89dab0afc6ed4ed3810a325252dc0bd14b53b46097811a9d9f29dc0bb8a449c6338c43154e51818601e404c4e1b8982131c70d4e4d80de39420a1c1431c993b360938c949d970f040504ec994ce05d453b4ec7829a38da526c0c301962932762c01b021d3b0e522817b14cd3b0600b805701413afe03e80b69d7b0c1c1304ebb99ae19f40d34eb98cbe046275bc6f90d520b4275ac189030a0ac2759c14b0229112608c86e508913ac607681128c8319040d34eaf82620462756c5af08793aae05783f09af314f419a8d789d532aec2178ac4950b2a0c2178a848ebf1304262833e8ebb1d743af80728eaf1d5c3ad80729d4f2b1456084a11519343e2d88d0e9d4b06b403681451d1f16c426184c705620acc18381e89d17017c03081ac9bb7053408a4db784da0b2a6ccc7470d4a0b326caca4f02f629aa686c18b0561328e26084c506f60cfa602c0db08392c6e285857e962f168c1c08d0c962b168c6ca4b1382d6059c64a481f8b5e01140248443103d2c2e3078d25141d2c1e5468aa906262a8a582c06903592c0637a8ceb05991f2624789aa855700f41558b008f7b148c294825c85570aac2e4803f160e0a9c58582ab00822c546138aff0f7a2c5c60285c70ba62c4c63a87c916351ef66138aff007e2c1c1538b0b05561ef42178ca316251ef601f8b070f7a0a1c58285c718e9328e1558041180a2c5252fc321067d1f26582828709921f22155c03f160e010458a8a5f194610e41ba804505560a9c2ee84e51ad533ee1cd83f0994700fc58382a70bbd326e27285da85bb06d40e642818502088416e4c7789b6082c61c410d829e04325f8c0d901c20f2a5dfc0df1b6d21e602280430341214e0b6858710a521b61ca847b08e90c26184887290a705b427c82e48b0f16cc64d44f98a6a0884111872e87e703746a44309977e21dc43c886f081e158c429887d0eae2fc42c3886d18ee1504184887b19f6376c1a884f909f6351c06883f28b0f103c2b187570a960e4468386fd17ca0fb410780d308a6317a184ce9710fe17445f88bbf10ee21e4437840f0ac6214c43e85b705d61cf43a087130c6631dc0d183090636357c13181d50b0e13bc38f4c77891212da5f8cbf110f33a5c43f887910f61744429887d18ee21d4609887098ef214c43e8e9710fe21e443d85d119462efc43b85b719f221b42a082eb0bee1cd41798bff19be31dc7474c138842304a651c41f084621d44388c138926304a43ccbbf10ee3a5c43f885310fa366421188751946328443685390a76105462c88789b33130c74b887f10a621f43ab875b0be636642da8e9b0e6a332c5ff872110ea05b464d4d999d2e21fc429887d0b4e3a6c39a8ccb17fe1c8443a82ff1d192efe5df887098ef169c7464bbf90a621f46e98e9710fe366439a8bff19be21ec6658ce510de336c662887505e609ec74648539cf2141c43b85491b32171430482e71cfe21ec66f87490dc21a6c4298e8b177e21c2429c86910a61404739887903862e4a5dfc86910a616dc5df8ea50c3614046b2832f18ee1114218859f05113a96434885310f2070c5c9820903a539fe12c8c5d1d46080473f4ea38abe13dc2bf46698c9a19a2750c5491ba30b9c6e84e9f8a923a762e286089d37374c43845898b12148c2c34e998a9610542bf4c7b98f6119a679cc9d19e53a5e18086229d2b17146b44c9b88f20e8464d4e9388a2108c21d4e91885210ac0b682e50442088c0134d9d9b3a3242747c7570eb617cc249887310ea108c659816d0a620e8464d85b49d1b32cc0b6853505c936666cc88729d1317146174d99891e124443a8bf190de108c7434be797ce36645f84be385fe2f8a26fc39518150c2626f84ef1d1a21e42e383089d0f05b470e44df8572137c28088790a763a1a26fc5b709be1c3c3168d8510a5137e15c85d10b6e137c74483430a7621e42e3861b065e21c42f084451ba61cec3708431084221d464088729d1b13bc745887d0a763a22745c2b919ed3a2615c8e878b6e17dc17982f710d609ec64688729d0b0e6c1f64e838a0e21f2740c16d197d141e2e285069cff03841354e7d9922146c1654c77837e070c26b887898b313cc2af857e88a706a422984b88e171c5c34645079afe21b44388507065e0cd430d88788a0f35fc4368e7708fa21d443884210b6e1c2c29e88790a0e31dc2228d648e171c2c73b847d10ea21c46bf886d0eae1d6c62c887308a217bc2ef85db10fe142c249886f081e338c38384b898b30e2421085b708c231dc37884451a6a16dc6b285db18b221e2283c7570eb621cc22885df0bb6141c73e887f092621bc5ad8d8f8356363a73ec5db09ea141c2ef856d0c46) (q (ReplayFast.packedGroup 6 0x14da7b5c4071ed53e6e7cd85369efb152c2038f7c9f07101c1c883ca9c5703940978e2a9b8b02347c146eb8dd637127e6c37b06811c7638e8f3689b700e401b84da9f97123466d4d938842364a116c5431b0a099410a822d0e793f2625f855507161be27e3c27b05fe324c0b48d1f02ca32527e2c21504ca3dea774cee901453f0e29885b49f830bfc4294fbf85e232fa6f6c47b1bd93ef62b484e884ef09dc2da4fbb8a3a16741654e1588a238527dcc1431cdd3ede62982f09f6b172415f85e08673132419c4fb386da18ea570c17915c13ec608187ce9f5f05b46494f71880a3dc2313c0c107fa189c36b4fad807e00ec1204fab870e1be22ffc5410aba17fa7d4c15b1efd3e9e023804909d91a260eb86890cbd3e9603881e8875b0e241d64435866a10d236cc6d907f93e8e0da81e89a3b34740d3464180f2030c0bb86409f43039c0824f9f861e05f27cec0ef022506f613e81bc9f37087c10d80269f330e6c6664f97860e379a7cac2f504320b3a7c9c2171ef6025c381831102fd3e4617a82191f093e3e37084349f0b056c7c28f8d98920b3a7c5c4230b693e262aa87169f0f15c41cd85369f0b056c7bb4f8381f605ca116c691045937b64368dfb189906067bb8ded03012ede5db8ddb167d3e061bd833a9eff10841c584669efb0e441e64c618a9631827bdc0970a8a08b27bccb3f15da05ec5ba45878a8a1be2106c20d04d50b8e27c858705c5133e2df8335099e3dde2108f758712119a7b9cee90141133e61884ce9ee30e446664f6f81b202927b6c5230a5a0f1a170c21d06060b8260cc2fd18313d9e1818f6680ab015436483fc869f01241a7802698ef050c14e44d7808a010c0cf437d98ee01c41be84d6995332a40f444d7839a135a63bc4db18ee0732500c54b0ac60e4468383ed07fe28041e54ccd8ae233327b5c3910a96341c1ff83cc9ed301fc0514f67843a31ba7b2c0af1a8d06f610d81e303793d8e13185889ec30e5423a4f5f88e611d421583a1004d3d760f281bc9bf710a41cf8470995b04ac1a88da9088637ec2138cac9ea3152c1ca8cf90b5e14da7a4c56307e13ade2f58eb69df7099410a8d6093931cd428d89c89ddf1144773c42318793b965fb8e4306a70ddc1a94ee3884633e2696c3891a59348620c8d209ceb09b473a4e0f825e383a736c50b1cd937a62f98de8866304dc19846c186ba1b0234fc1330d3d35be2f98d6e9ad701246b54e5f86d63d22711c1311cbd1f263e489a88243018409045178a2e388a6c9c5bf1b253b7e09c8ede9d7f03047714e6581823b92728c135023138b605d8e2c9c8b04d47324e2f86fa38ba6ffc3771ea10f961bb83e49b93033c77d4d9786fa3b9a65ac37b1ddd319e0bb8e5098b30afc7224c578a8e316261cc207039d1c7e2e8871e8e2b080438a486b861221aa1ffc07d07fd297e0a58e36855700ec1554a0186e2297a4fdc0cf1d7d0f861b983e093bb00dc63342798ae202d4130427784f209da4e4cc4b05951c962f78a0689e737fc648423f847e281c2b089010a8a272429f8a010a8628142e58d6913f6315c2b7895309e632d44d244f3915e240429f8a010982150c50285ed0a261454164815b05ea0ba416786ab0de6119c20f8dc8847f14e44808545139214fc5008543140a172c6cb84f3140622bc6b489fb098217b411f89a51eba277439289530aca087429b83b90c3513ce2798c59077630e2392c543140a15144e4853f1402172c6b489fb0926174439281d51abe27ca7aec9010a8a272429f8a010a8628142e58d6913f622bc11f89a5098217b429c85630dfa101c1c88f390afe0874282826b01a60fc211fc5130a1e145417b815b059e1aa435586970de6119424989dd1a0e1bf405380b504c608fc4a94e218a1e14547104f5b87821612680c20d1a013d6610381cc9eaf036c0524f5580e201ac2b2826a9ea7171c26b4f5189ca0d52056c3d901593d3e2b185831e9b149c1f84f4b88a2110270bc37d1c2d3d2624d83d907f93d1e0a0863a9e8b03646b84c11817601dc1ec849f1dca30441fe4f438a5e14d41fa4f4181be06b279fc0db078238ca191c32306753cf606f8d4898ab035405b44e3841e3152046c08d011614da1f2c4e307ca0d5213bc277004d38d61908e349e77035420e4f398ac60e442a5853682df1cbc0b780269e6f0e1c1d54f358b8a35fa799c4c5098616bc21d859386e60d5212fc6470cb202ac002811884af097c29782568a4316542c985209e6313d47214e918b663a42797c09f0791046e072811a9e5b062423a4e6186ca0c7c1ea83449c7704bc71d469f8576398434f4f2b86a63bac1ab4f2980ee3ca2582c06d16093ca605d809a9e070c7c7814f2787aa3c0a792c1b103ad3c8e018836519ad3c861ba80729dc701ec7714f1f8bae03ba320c6410135360601e8d809d97036c7654e5f82ea069a71ece470c96384207dc0fb1c790cc603b817b00a2345c329809b0662397a78ece59068d3c6e0ba8d189e33054c1f44f178036027a78ac1791e093c4e1be833e9e230ddc1ab4f0f878a0282786c0d701413c2e06b809e9b9309cc6e44f0986420dc419d4f07818e0ea404d4f0580f2026a781c35f06893b6e1088072823704bc76d811a9e0301dc05d80aa9dff14042a385809dfb0dd41a9429f853e16d277dc3031d7d3be61b283fc9def) (ReplayFast.packedGroup 6 0x11144b88c3f134d0d264d385bb1b0a23a213cc4a706320fdc131858483bb086c7c34021933e096c2b689bf00420bcc13c89b903ba266c4d38349136a123c6c38cc886931f743ed8279134e17c42118c2b184a3204589815902d60d2c44c848b1fd638a44b885b50206180c75841dd933e15b44df8279137207744d38349137a30d44da8899091e1fb21a4c56d137e008413c89b905e6096c1a489b5184a06546834349891e3324398874684f3077420781df88a212e20eec02105e615b44df812b04b606240c78c25136a077421e81df1372341c20783ac83bf107c2478cc90e8e32748078d07133507760108189184a26d40d182f30ada26fc12d844508a226e42478db1199100862b689bf02561f6c3ee8021191232c41a585b304fe09f4013843d016606840cf8159189a068c4da81dd08a226e20eec44503bd00862b689bf02561f6c3ee80210406077464685b304fe10f422184450696009c05981a1033e056462681a3136a11444dc81df891e1bac4d340218fba1f6c045812b194e07a400e802104fa09e46408441069211540ef43498256008400e8173033509e609582b10fba1f6c1a481df033e02bc5ad41df82560ac40a8807301a206840b985f108463b9c2eb85b4811704ac2b880b5060e31140cf83e104f2078c0ef857b1c1a32bc21e808b069216cc12e8707056115ee0a9807306ea114e1bf8d4684f30c1c6448cb104f20d2c10f8e2887c302d42b880df01ba3fe21d6c451075a3c2465743ad88a612c41d6899f07c217b423e89b50bde26fc24989a7159631ac5f343e19dce12221d6c4b10356114c3ed87dd075a0d2403983e1091230941cd81871e910f862b185491fa240321d6c4410316351a12dc55104b624ec2ad861f137d096e2b789bf0ab2267c12d89b5075a3e6212dd03908be096c1cec01d004205ca12dc25b0ade26fc2ac899f016a15443ed87dd060e04ac0cf903506920eb41f88535073a09746898e0c875b15bc4df8559133e1f743ed80b504b604ac183819f206a0d2481c8d07133615441fb840f08260f844dc8073075a054c12e857b1f35096e81c856f137e15644cf80b51a0e266c2a88267206e0fdc20789b9075a077c12d4c4f816a0e6c626834b189d0eb60ac856f137e15644cf80b50a32143c3ed87dd04363d0c474834b189a26d444c848f012e119463f83aca07315bc4df8559133e02d4622503784ce02d41f88f4f0a6a081412d50358882351c1bf8153082601ca005c65d0d0e002a819c077015140c62da80fb08da05ca817c5c50c0d40b65d68b39085e2e9a5ddc31117751b3604b85450d9940ae1c88407078d40a62a58df10b6233c47f05027880e158c66a4db3843a36ca810c54b204113ae64782dd09d53f862f98fe09fd717b47f5433986d20ce27c3c5f11f0d31862f88c609e93103c7a44e5f8182397a056c0c10159048602c81209be717c46f94dc38b7e370a7c1c54b1f053f1e2998fc6983716fc60d4f5d84fa3d726ecc53f1bb1409662f80730086351a347c53f1bb2070c34750238a961602727cfe301a6067a3a1c74317010f261bf841c872710541e683c91c9e0e4c7898e98a04310542c2501f880e0fb280ec5cd1afd406e2108a1689b7153426d4f37866a3cda80cc73d0d9e3cda80bc067083940567b480a30742302a809c0b5189d1c761c3871c9e6f0fec79b433d86420cf2670c48b19c1310e2488c429b83158c6e04449826a11227d5c5411f55404625e853d2021315e20a8c56a02317ac2ad82190df1402620784b699e740242498cf2824b01140928d2084b715c412d500f891e344212dc0b504b540362a48ce289471244251500b86a2110a804c559092618726bec47308ea16946be50058ab640127ffc47b1ffd401e293852d0b0140162ac894aa00710542c45001878216227ffc415096d3dee24584709ec738846ce4df389863e2a31cc421141d0a2e0818639051503c6211847901e20e542454c6f843237ca34cc2e718de14a46e8428b8d320a2a2c3c5eb042e161a61ac39508fe30d22c3c3870b0d023604681729403101c5004eb196863ac45b44d399a723582786c07f1e1918362a7860c8763025c19a853f1a6a1b3c3488c1b07623dec27783f71ec53ff662384629ff702d42b88ff9999a14d412e4ff798961c126f9c55d070e1c5a270c4ef09c11c0e3818df29feb16cc714839f08f13fce39d86e108653fc61788c189f1312fc7c445cf98320a040f441c98b9e072414e437d86fa136c0394e2984fa38a261bcc37015533861cd84748e0733843814291852216d27f7c37907d930a66148caa9fdb2ffc3464feb8b9a07427f4c48b17ad088e17c85a08397028c7b48223192507260e581c903d131161838c449aef17346bb4fe781ae394a7f2c16d1be139f62498cda8c1b11fc30645178bce145a4a3c39502da11fc23a474982da3efa394c0b51a0d16862ad8c908a3b156c4a342fd84f60bf47f08d1f1929145e28b85a10e5233ac3a48e7c8a2f147428b4cf399e61d1a7f1c19f0336021405b49478ab2251a279c55b05f213ca7f0c56519a13f7e5e98bc5085e2d0a7eec37708813f6e2d284429fb327ec0cc4fd7840209aa7cdc43d088216ac2d78427084a01247cd4bbd82062d2e5de8ddb16952e0e5c18b4b02f62be27eac5cd1ad13f4e0ad87449fa3083c2bf4fcf85b2)))) (q (q (ReplayFast.packedGroup 6 0x357c64182031a3e3a342f982e70b8a004c049824d001e1f3c3d08815044a212a126c035006e1e5441888070f8608960e181031669024e03085c500be00d401b803900ca1d443ae87690ef2070c2a48565166a181c54b8b8d0a6e0cd42178763171e0ed42ec857e801f09ec17f8d1f1abe320c101867118320b9c2e28013006a00e40958de7043a003c0ac8033006e17cc04987bb0f0e1f2c3e385d1044a14fc02f8033006e09342678ae70f6e05ec79a8e5316d90936210803300720ae41268af3085e132457a85d915f90936113809702f61edc18d8f350d621f1424789b8844b14fc2a984bf0bce0ae40ea8b3514e22d2c56a8b470c0a089c11284c916721c7c126870f0a6e0e1438c409384f60bfc68f8d5f1906080c3388c1905ce1714009812b1bce003c0ac80930cde1e3c2288103084210ca009c06100be004c2a6837c8127017c01a8033006e024c40681c3166a2b9c0bd809716da1f9479a8e52812708c401a8033006e0ae40818b350386211425f85d1051609bc56a8b1d01260254113811f1672197c125864d01522bfa3c5c9af0de11a562ad82f904ca1a543fe467185fe04ac0098d5f1906080c0f4805f19ca13dc7f18e5306a3114461e81a18b4a176a007c05f0026357c17f8c83040609ec0958df105ca07a40cd85351ca6066c02f800f034202dc1a88da9095e1102337cc530f0e1e3c01a82ff0ea2040c3378c8518322cf465e878505f21e82337c66f185e1e3c62987870ea2040c13d82ff1d1a1e540ac841f1abe075409582f108663cd43118f4b0bb61e2c3d08c9b09de3dd43ce86f10e261c7a219cc5305e21d4413d82ff1d1a1e543cb81a502fa19ac66586230866123c231466f85fe320c6af812b09823f1c4ee8799007200d462987870ea21e3c0818a6914ca132453785d91d59138613d82ff1d1a04ac24c8e6f08660bc42428bd68867357c17f812b1cde0b7447187a11f8e09ec64182b903aa347c2e28c2f1ade219c20f8c93034a241c0ac81690b86040c6b6817d1eba06f4338866f1246235438986e10d36155c2198df5088a166427085da9db7142c28680728dbf1b7c1f04e7788463882738c05d00b211726d8cccd1b62404a6fdcdfb189a3d7a274c4f709d133a610a8ce89c07150c17c8e030b4135f60b68d7c9c43011402484429b07360c0554e1f84fa16d2709c3d91c5937ce1888bc097a301247904bc397862cfc2178bd09bc31d1c35285f985ee39d2120cee10bf23bea11cc2410a3608e26ebc55b0b210a2e2f484210b860a2a6dac5c31be9187628d861c8e471c8c6f98c0b07423fd2388ccab0e221c7a6d8c37306ad09de2e485f10a620e8413b4dab8be23f0c23c4ca58ba218722eac15b1b69167625e853b194a0c122cdc5d505a116362cd858d0b2a16742884621842e0bdc2c8c6211b56164470f4dab9922162c3104da78de61d3437a8ceb11d1361e10581ce95cb025c5724cef8ab6336460e86b10b1639c266acdab184532c66658bff08ca118c28c85970c3932861cf832c851b170c081828c991715046de4c7f80fe009a637c55b05f2187260ac5f11f151ab62cf859705f61ab460a4c5b8b3e165c2c782f7139338847b189c905d5311e0cd8085033d30fe2e48037006a0a72204c4091d5530d66928a16983f0e4480f45618ac23352234c59f08d10b6e16d84f8983b361462d8cd8981b0ddc1aa49af897a26ba368c53d0da2306a603c5eb18dd2b7e2a58415072a11ec1e340818a5e152c0408d731eb526fe5d384c9170d26f6069824b1fad1c8e7738c8106ea1c8a4b6c84d011625b24ddc395189a302a4dccccb1b4d26d67e58c4707c126be29f8c0c934f15642ad8930933f0e6c7a4499b9c86257a4b8c73518962ffc474493b85f23752474c2f70fb922666458cc88da31b4479b43ad8a3e0eb23f6cc070de637823eeccc90c32146c70943eb8a6a0fac1304435884210d2375c39b1c3a06447a48d070dd51f6e2498cc48dff179c2ac83870df21aa43a58dd705951bae2458c1c8dbf1d1c64e8e7c8da7159463046cb8256402a341c39508f1180e0958a248b9b156c10c82fb0af72b7c6e9456d8a963f82278c2f7094b3244251cc8b1ba50fe61118c1f1f290f862ac84930c290f762808588875b08941d743ab87da0d261ba835684b7151c2808eff1aca13542bf8cef0bb907de1c08eda838b0e6c80941b3834a1292010c9af069226e422880211aca26ea010c349137217bc4df8021134e0eb40d985cd1afe266c44c88e9070e14f419a8097075e1b2c6658e7d136a11f473b41b3869226e44d389bd0a760eb414284bd0bde26fc2f3802104b6328418289b50e7a3b8c69a86cf1132266c60d8dc3070e3eac19a81f703660eac1d783f9012e071434186df09e10eb64d383ad069226e44de853b12e217bc4df8021194226d47718899133618bc47443ad92e2269c2e28349137217bc4df80210a9216fc6bf8607133611f419a8899136a040c2498bf908423e3c377434b89de37621a4c349137a008412d85ef137e12441d68445069626d461a899b070e0fec25186ff0da60f741a18c80875b3b9c4da834b934e00841a489bd0bde26fc24885c51f961bcc3a68cc505e604ac737854905d218221a4c02104b617bc4df849106921cec39a86e119962ffc66286150e420bcc2cb858b136a04ac7738e6f1132) (q (ReplayFast.packedGroup 6 0xa546ed42fd959a2aec2648a9682d305940b48c94851308442d18d2b0f1509be6ec8ff71ce907a626384c103d2168c39b81cf0a4a14ac29885b104de0a24687866f1b2217742ef81490d3a1d7c2be82fd1db62fc406c80d304d20fbc63b81e91b221d7c2d184c709821cdc0e786030b46177427785df0982181c291897312f6263422889830da21ad2303c5a30bba13bc2ef88f111f6244c22889070da22472291c3df03861e544a142fd8a6216c42608525006630fc42487a10f9e381c0e187950fdd0a2613784c7098207a42d18737039e1494303852b0a6216a415f82c30cda1c3c2bf8d67162e0384254884b1dea00441358c730fc60a2417e87cf0f02070c291428985861494295857f162e13042d1873701c2212c33682bf0572098c3b186950fc20a243e747638ec61f423f1c1e90a4a14ac2bf85a30c0e359c254884110861a52387c26f057e376c285875f0afa168c39b82c30f46176438747a381b23bd404f466d85860afc2d181e90e6e13043d087a312421a542be850b0bb21f8c695875f1d4e036448e866d022a219c5248a6902f62a0a137c1e90a4a14ac2c08585098e13042d18737039e181c1378d7f0836396c05285df058606343f1c7a10f463b6a137c1e90a4a14ac2c285a30c1209bc02f80df160e0afc7e382e88d6b2474519899307be259a137c1e90a4a14ac2c0850b0b461cdc30487e3160e0afc16182e91dea004404f8d8b04de21044218eda84df14942958581160e168c27784c709821cdc0e78a7104de06943c08fc684df09bc35a8906899f133c409c17b02ee29823f1ce531d491e565498a3f07522a423c5c52b0a4a16123b1c2890fc51c665228aad07522aba387c5310a4a0f2c5608a5515761c3c233cea914e107a623381e9057e350a387c3a913951ad651e8a7f044e29f2233c52504923f1a0f4c1e9160e119c55b44cf94ea298a233c66f0d6a16c42d18c7705e107a626184c7099e19bc233820103d22adc17781851c01133e26184c708ce1c3c10284ce8e1f14ac2928580899f133c0f446b58b46177426084c71b0d1ac62d185de8d3b130c262843906ad1a5629585250afe2c5c0708b5a8cdf16c426184c705621c54712466d9e6a241c19a88f0831b2a5c551822714a903f62d785b10b52168c0c6818901f9185626084c51e25173e26184c5181915360c78d0c8a47069453e44e18982131c61c44cf8a5614cc1838e8f03160972233c5b1055e109e0c682b2851309b42e082170386358434e8288871f03cc769426f8982131454585d91e262a12110cfb10f01080e2288dea82030374106409586fe340a049c00f04f60bfc68f82210b8a35bc7e385f31abe320c10186a304de3a3404a812b1cde3bc46178c93084a05a4213802703c6079411e84831e72024c080437d85f21744679409385720754746809306fa1a54496892512520c44495437d91ba238446b831111b5024e15c81d51d1a024c17c8695168a040c432886110b2217c188c5d11369024e10182c910d6040c5a2809304d60374727409396720c445988e5301be01ac04985888637040c0d2817c847b1524817422184420bfc0958e6f05e10886007827b05fe347c641812b197e32146f482210b4a175c21f4101812a003c7e382ff04f61a8c6af8c8304060ae40ea8d1f1d1a17146b78c2f1926107c212842702b205a401381e303ca09bc080823d05f21a5442d8905034a30a211ec95512a2154c2e8848f1ffa1852080c9010d2a254a04acd5f04f60bfc68f800f1f8e0df42e28c2f084a35bc6498169084e009c0f281e3035e056420f8e97190604ac73786a304060ae40ea8e8d04de133c4ff8a071306205c4098957141622d448381a504ca08542ab831b0d6a1acc34b8c9d0cda08f4233817f02fa0e2c1c7838d012a04046c144cf9abe0bfc6418203001e09ec351826f1a3e3f1c1be85c5185e10946b78c9302d2109c01381e3025639bc2f98ef105ba3a5c74682c90a92181c2418f39099e148c270854d132a28cc13580dd02060694598454d859209ec17f8e8d1d2e0df46af8d1f001e3f1c2e28c2f084a35bc6498169084e009c0f18c8304061a8c13785f30a92181c2418f39025639bc16e84cf0a463bc42708995124225ac081826516711386164827b05fe3a3474b837d1abe347c0078fc70b8a30bc2128d6f192605a4213802703c6320c10186a304de17cc2a4860709063ce40958e6f05ba133c2918ef109c2264c112891c89c30b2413d82ff1d1a3a5c1be8d5f1a3e003c7e385c5185e10946b78c9302d2109c01381e31906080c351826f0be6152430384831e7204ac73782dd099e148c0ac8ef109c20694112898f12f617a41c58fcb0de21bd44d786751b3e24ba291c8c510ce232c454886b119a17a41c5878b1f95133e2808c8e86fb0df474b800f05fe320c0958e6f04f61a8c6af820305723a341378a0d132e12145de88ce88670bc416f42d985e23212110c16502d2003c6af82ff1906080c16c8221069e173a1bec5f5001e0bfc641812b1cde09ec68f84330bae0df2219c5f5001e0bfc0958e6f04f6347c21e85a506fb0bc46f4428b8a463d32137c12b1e96114461e85a5084a176c62f8d8f1bfd003e338800f1f6e3062049c5d91a95004e01a8033006e2cd4573817b16d9003e17f827b0ce2087460c856f00c2017c01a803700ca) (ReplayFast.packedGroup 6 0x14cc030805f00c6019417281c3002200dc5c94225806a00dc11242e58b261f34299853f069616fc030805f00c60194172874b0e8e34d43678c9d079e1edc19a8dc3075a0ec43ae43cf869600cc01c83cf1e6a3e0c3e187c51f961ee22c9c533069616fc6c2873517fe0b96172806100be018c03280110e1a337c3e54533807214cc30d87c68a67164c29987988b27164c030805f00c6019438b88470ed21fac1e78f350c7a20ec3c085cb0fb11e06172848f069610842e182f704da369c28b8fcb104217443fd8cc710891da62c9871706961de401a80330206025c56a471789b619b22c9cc230e6a2ffc172806100be00e403180650c36004438685928db3308c6988c168d07151466e434b8d06314c031806100be019400882e50f7620443c78c230e7a1cd469a8bff19be203c7988e4306962032341c78f0d06314c3dd81c30db21f9401980370ed2025c57346d985ca200c3c786d90ab2154c3f88ce5101d1b661e7880301261f4c79a8809100e314c3dd82e51bc2339a341c4db101919b601c861b108d13662a384d8879f153c0198039072a11fc1e745cb801e20822c9ccdf108915be2a08d2c85cb15bc172456b9602118a1b8cb2d15c22d72110c7a1102a08843c084db10921f3c030805f006a00dc0e1862f0fde3cd442081ad034a2c9a172c78118a620543e7810300c2017c01a806300ca00445a641c5959e2ca40bb8b1e802307141b880730022200a12ec0b50ae20c1c12e82570a6a079c6d84015897a1c5c3468d608023005405a830706e201cc77a8011025631140cf868305ca06b200ac1c506e201cc2c98e3f06e201cc00a83070cda04ac2b58c810b960d52336c1c506e2200c0394593838a0dc4039856f10290716183837100e600542b781c5025619b42b586d90b960d5464085931002210424688368b27164c41784910fed1b66228856a8d3b16fc6bc4683801e05ca336c37100e6071400783071dea004405a8c450cda0b940b9466d838a0dc403980b5060e04ac745819e8b97390c0f385d90569164e24784930ff115ae095843d1a9616cc7cb41c586e201cc0e2856f04261f9a29ecd391bb1084e415803300723e0c10987f31032124456f881c838b0dc403981c50a6700e430d4213842620aa0e2c37100e600542b7853306ae20ac0e2853d016a20642478c79103914f60e2856f06e201cc41588190427124c3f941c58ade0dc403985331056179c00a8357038a1fcc4108823070e0cd429e879104263e243828c1718a61efa109c213042e3ebc3ea4533860e0054721856b17ee079c77283eb016a33342be825689cf17241398c1489b7172c26d4371809215bc1b88047060e322441644c9808e01142d982b6871f011c02185350a5a09821b8c04917ee011c021804506e20e3c1838257033e21e413187f50346124c412881b02da1f5c17b866e871f01240238045088616cc18382b686e3012402380430ae23d0c75e433d9e520f5c36c408986e20cf2043c0b7003e0074043808909ce3e941aa428382ca0a0c6f8434781823c8a172cc2b02563b9c05a8c7c81db122c3418484809f12b4729404b8c2a0cbc233400d80a2185406180bd0cda013c5268a350afa092c5298a410b26292c18f84dd001a28e40258a3b01d20d1c72c8eae809718542c98a4b063e03b451b8f1d1da10036061804f0cda29342be8a53017a28d41258a410b26292c26e804b00860e3c006404b8c2a13042618037108a132451f400d801a00d43f1804f018619b405e8a3504962904526857d14a6164c52584dd0c2a138451f84c9032e14ac29985b10982130c52382e5004202c4312885912d10036061804f147619b405e8a3504962904526857d14a6164c52584dd0086185426084c309c228fc264800d108a3b32006c04f018619b405e8a350496290451f81b10c2a29342be8a53146e039c2c98a4b09ba0c7c0258051006201d400686bd068d013e336804f0d3a236a026c04d00a22382027c0bd009e29722c9c3e70b25013e02780f30cda16c412588ce8b27130c2628592809f01f40278929032e2492494cecb14e5249603e8043006632540d181270335013e336807d008600cc64a84c7098230e40718ecb009d2386470811892470c7c1a2404f8cda092c026804f01722a5454d81b1124602dc11886898d120462491c04d00a218541e983e7157a046418f88e18cbe1afc1a2466d8192032c33688e1153a01f47658a9e8c8b030c72e864511e124761af8cd6920f05dc68c49058c6e345c478c1771e09238e53c817514d51f8e02287e291c303240618a4291bb010401f8a9891b7032c52d48d78b461782224c0e90891233e0ca82b68c2b2aec6518abb0c2a359a432c3611e8d217e02c81ac90b30bec0f44843895e3cf235ccc71161503ce02280f30d7119a6334816290630dac225443f8b5e0114024843e902f07c415d47e381d632523f0c5250b460a5430447d187823d5a3cacec5013d1d8e0a58f408e1f01b471b40ed808603b2384c90b012e273a35cc4c7098a00cc63f424b8402092c65346b580f2031404c44cb8a7a132a34ec07d1ae51a560f881d68cdf1ae4655466d817a032452b46078a6214945f883cb1dea35ca0b4c169008e14ac29983031a0a05a62d8816881db00d426384c5010a03b4013460382a61c22291c15118e505a60b48df0852b))) (q (ReplayFast.packedGroup 6 0x13ee38684fa8f9f008438689a68f97126424242d38932117c16984848637401466442d38f96117c24782d30f9e1264241874d063613ec247874d0c3a1adc3e9866b1292229c5fe88f68cd7409c37e820f04d6034c683431b88be126424185f3043a0c6c0b48f3886371c342478cb10cd6187424c8dc705ce1f4c4bb831b114d1f4e2478cc48f9f1d3430e802119921f36386855b134e339449a47cb8932117c74f84848c3b154c65242d3891e1d3435582d3091e1d34664456b8ad60b3c2cc861c8f8f3e347bf47c5871231ec6ba47c38dfa120a3dfc1ff1f4513ee2a48e7e87df104c75541e183c213ec41343eb841e0804413425d8ad2390c5fb81e7198e0d34183825d016a0fac2be83f0862b0e445f880d314320fba11cc0a7062a08e415c81d50566065c15747bb8e7a1b723dccddd05d11b3637086cc8efb06a40d580728d6b04ac6a54095818a07bc3be86b4801f003c04a4169801e05a207ec00f01f90a2600782888f6f003c76d4277801e09da3dac00f17a11c8e00787228f67003c6fd47b1801e26ea16dc00f05b51ebe0078c4e84b7003c12d47ab801e40a23d4c00f20491e9e0078dc0824b003c09247a5801e214a171c00f05c51e860078e288f3f003c626479d801e3fd23ccc00f1bd91e5e0078fc08f23003c7e3434f801e0d3a3c7c00f19591e360078d2082df003c0b74789801e34023c3c00f1dd91e160078e9089f3003c27c44e3801e138a3c0c00f16251de60078e0c8edf003c5ad4769801e34a23abc00f1a251c1e00787068e67003c3994751801e33c2397c00f19311c5e007872e8e2b003c63246f9801e317a013c00f004d01ce00780728def2bc41138b888db30b54176408b801e022a360cd4d08c51ab60d48d408a37145428d889905d51a3e007837f19d9179609981188a7b010429e453386d614ca117c5e5045d1a0602088648ce3126461a466d8b56092231ec5f31b650d1e01d83468c6f131c70f45718ab61ab2204c391081110d62df843487d715c41f54547825e151a30bc35d124507b60f68f248b9702f476b45c1817640ca14cc5c9053116b60a6814f0bc50ec62df83b08727152c1c9459d8be23d422c9c0310d8116460078383041e344a2bcce65093e34722a3c0e502090c961928f128a7b032c48e453b87520932199c12f01ca0ccc75c45338936017a274cb79061e2ee2165c62d0d4a09b46de85150595136e1738c1889b32fe46188c1a853b172414e44bd80f602f432886530c8e199433c8e1102c612340d343cf9a36112a1d3c4fb186507de00781f6867700ac48243338c9a1afc055800906890c9e1b28031019604f431b431d805602ec3154301874a0c7419d42c185820aba15ac00f0bb6353c1088dac85630ad46e682b085af02d42b88b8a84df21b46fb424d818623c2124c14f1c91090615f85c904f6277414e42298b82085c29e868f061a09ba112c00f0b5a33c46684221968605ec57841c7838e2dec1868b72838f0c4c5dd410b81aa0b5a070c5130bf9019600780731a02083c2ee4063801e03842718d010bb901862a385011ea5017e09d844b0dca3b4201cc3271e2100de1588715056500d600780451a5d00460bc8ede801f314c01b8035001e1f342f280110f4a00e430d84f70f8e09243e585b90a9615e42ab87b70f0e0854132822d0b3a0e9c5d34037801e00dc00887a5106a1e1c1328bb4806f003c00887a5006e00e4277805f0f8e20d43c38265137d017e01b803909b1003e01a800f002200e430d805f10a21ec442386230f3e090418087de80bf00d400785ef102a017c3f7854b0491017e007806300c2017c03280390c36212c1a587a0806b3a7c62982e91d2e314c0078220802b14fc00a40338ac6103c742402985f608647e9401382f22d8a007c22500260be412682150ab6099400782230e961a5c11d8fad19d21d3c3198011106a00d40198029006e00e45c38b39174e2ba4550872b063207d411480bb00ee04e40bd8c09074e026c32186550d0218ec0858333038d003e009800f1a6e174400980110a9239fc62987ca80270934112826505f2156c00780130ba20f3c2a484db002220d401b8e7f170e070c42243cf909a19b412c8efb03aa1a3469387fc802708941268011106a099417c800f0e56088c3a5874f0d2218cc77d83190cda136c0098778849b09340078e9f0f3d0936007824d0f3d004e01a81a30626004c1438b38849b314c3c3854909b60894008883505f240bc73f879d19561d1c64e86a50e361e243a883cf08fa40343c7824d1cfa1e321e7c75100c2017c01a80330f2e06b40d287b316c1089662980110f4a003c3d8806100be018c03287850eae1ea400884db044a1eba1d6c2fb075908be2a084bd03860f3c60b8c230e7a1a4411786f8879f1bdc39d8c22845f0e9c11742138abe13a2007c00f04261e3a1d6c2191bad003e2a1821300221ea42ad821505f216443e9800f1005084e1098c531ba61cf439a86911896004456b83ad0f4e1e9473a8784875b004456b855b075a086430b43ad8072186c3ec87b51df61e22109cdd30e6a2ffc10980110ce21eaa109cc530426003c3df42138ab600e430d860f001e0be41118cc90b2e084c41087e70a760cd4371876e86970cd436c42e588721172008cc5300c6018402f806500220b943c3834b006a1d440818b4c85cb) (q (ReplayFast.packedGroup 6 0x12362468491118921b646588a50926230a002cb71160602fc002486586c60cca431ce3317051ef618387bc90b3027c03481ce90a7230430e88b68757131426185310a560eaa3f7c8c10fde22e2428cb3f16ea05d45b3484f96d62d240ba8b80909b2bdc5b581771701212e7a28f78909313945b848478b4e0aca41ac0c1019a2c22062c0c5018e2eaa110c22116f11fe669e87f9106a2c92422c15508b921060bd8ae8800b2dc45818b4f000a2dba41fc17516d120be4178bb490772dc41878b9e906f05e4578483582f62b72417cb9509ba2ea2415c0d900c9209e069806490272cc41898b3a86e3204c1b844e5967205d45b1439789ca0aca047c397011d20962928531078d208e7648a80904311b4242481395b22c840bb8ad0899f133c51e8813146e05d451d46cb841e1b2a07dcecf150d023607d82d50119028679780a0903b0dd41ac481b842e3ada30cce1b040e366c2da41b9839a06e430c404d81d201321ccc3f106af351c1cc83568c33131c2da46138c261862365c0430d9514ee5b18ae90a762e9a40cc04700e51a7e074869e902b010c067807290230acc4ee84f50391203e3298326901b152c81546358c6a2632404c03d005a38c2403c6591da1200e1eb8ebf1cce185a400c0c70c5618ec32386431e020fec04d47fb972e07bc5cf423983fa3eca119c4210471071641f81c4800b08cc00247f982ee05d456a433387b60cca3fbcc511a9108d611a80048f430d7c1ea8332865b0cb43d047f396120f5c5d447f183ea07e45c3401380262ba23f7c48f116d1fae0b98ca1004d171e3868e7e84b7171c12d463d82d218f23f3c5c31bdd1f962e484c303a11f8e25a84b10fbf054406f81f6844b16c411242918b920a42007c043001d1f760db81cc8fb303a409ac36b026904e60fe802d0272391a3eac3c51c651f4e26989dc8f9f039475747cd82a611723e2c47d11711ea6307879b9216244c24789088df73d943d446cb81a601ca360c4d31ce51ae657b8b6b02f22d2235bc47d09691a26023820500e50d060448fef0681182e30586719a46120a208c42111f9102e208840b00e518d64c3848f130916fe2df85c31329187624988a08c33395c5f644cd8b7e1332309c49f093a2faa308cfdd0bb513ae27a84ea8b1f124437f458b9a4a1ae43388a2c84f3144c2c78460836706cc13c42778ac633ea0d9c1b31206247c13b85ef12420c1c2e688d284ef09dc47388630bde2484308891f0bda171417b89030b16237c174810315563e7459e461184ee239c2f7892105ee09dc2fa8c408b1739bc0a1856b98b2277413045518b920afc2ee42cf881e12e2166c21905f60b3a13cc8e704ef024c48641b384ee24542f789210366246479a88ef12060b3443141b384ee24542f7892105ee17142fa848f04f202a4318874f0c6606cc43142779d3e0b24174879b121a108c13b87811fd509de2118c0b05d20e7c13b44d9894e18d42fe42cd82b60bdc486879b1eee3e4437988d3059a124c04588f484c309cc15f829c845309b411441e783ce098216fc293039904d609a844b0dca39420c0c4230d95044626085c70b69002e2b585d104f617cc049879105fe1a8c4128111144e171461788bd121e1e1450981811c0232fc4ae82e70ab609940058ef113ea184c08189d1166e3cd46398a1b034a2caa0c0c5d10126044451388bd05fe20943c885c5185e1e14509890f0ad6165c0ac823914363cd475089d10016025c4fa8103030108e618b848f1b4104462e8809305fe15ac13d858b121e361439e87410d2e18cc0888e0112ba307413281a304720672088c58b012617444878d850e7a1a5c2b5811105fe17d42cb815902da284c1788551091e124c3e28c590c22286c4f389d103aa3dc43fe895c8223024c17f827b0d460b7c6428c19050205944ae890f09b222f460e822d022205ec59e4613842a0e247e285450d2614822b5c5d101260be42b58e0112b915ae2e8856b012622f4179827b1a3e17143c88c2f0f0a284c30985990b2e0be44ae8c190c320b9c005461982b2118c37786f50d3619d44fa85c19b6a040c7cf456b8c2609ec2e88093144e0be44ae8e011fca056450985518b16165c36044d9843a14a42e48e6f18b2050c65482408153123c18b861919921bcc6f1400b81262622003c4d91b46364a002c1ef0016192c0548005000e1a2218dc0bb1a3a1702130c56909da0d3405a830704c2087c10d87a1004e049c7cb431784f21d3439f848f18410b4e1b983e71e7509e6247874d198a0b4c13c848f0e9a18744f7870d06350b4e169831704f2154427b899a8aa30c5c13c848f0e9a356430c431784f2123c3a6861d19ca213c4b682d3891e1d346ea4279847a1f342b5860505a6123c3a6861d0d6e186466485970a3215442308ccb0df609e445980638b8a13dc62e8ea31f4e33dc2ed837f02aa018a0d9c1a5036639ec18b456b9d3e1f32166c74d0d560b342cf856a84f3069413c47cd891e1d3439f87cf0c3233242c5850f05d61f323e7c48f0e9a33243a6873f091e143c3e78ddf0c311f3e247874d0c3a0b4c50447cd8ab613dc4cd8ce50e1a40123e5c30718b10b4e3e582d302b2123c3a6861d0d561f7466487cf0f9a00823e7c49908be380433584828f970b4c0ac848f0e9a1874355845f0fba3314664855b0f961f3c27d8e011291) (ReplayFast.packedGroup 6 0xb9c74044cd872218f223bc2ff0f223a24264878488eb0bcc239c16d10f21e92218c005086211be3dc8e9e886326ac50e8431143d11ae4f18721141d10c60028ddd08d61c3419682f7086211bc28a850f0af608fa237c9c91b3a09b42a9899088d71ec42e6895a88a706fc26644318b762432076c0ed08e50b5e2c685fe83c71e9c0f182d687931e4474443a191c62a1a1b8ca87113229e21a0cb43107e2de2196c5d114350aa66a98b70849f273c7e2895a837709b42e08d8882cf0bdc6cc8cc880c717642a840058bde22e400287f7037639c46288e5500c6152413585651876052422e868f1635018e72a8c510376018c002823d090609ac39480050fee018c7a2858b02cd09165448a6d02f629420ddc063000a1fdc22281bb18a2121412289f30b16287431c824f1efa0dc44e780ff0a8220ea127ce55055205240cd824f03310aa672a8c510f6a114c4538df6848b21343ca884e8377018c00287f7088a121477b81bb13e6162c50e86390b76374c39d86e108620cbc30d880d10660cd44e741bb9e8a1d0a0b3cef70fd1018e45c8e5518a239c400287f702ce06ec1a082450ac638741cd8063085236c413542458fee00147388c511caa059c0dd83410a920cb41e485c5025a17c41d0846b04d6091415443a18be211e41d085270f3a39aa0ddc47308ee19b40dd4341891603b42a583950b5e19b41a085750ac615942b986130f120dec1e589fb08db067415281988683318427c82ef1b5e07120b3c5f1000a1fdc0b6816702d61e041a0823d08da11bc4b685491caa31446c8845d029209ac1228247033d0d0677b80050fee0d04470884a868317c43c0846d06820554245854b08de395462880050fee14b42748bc1048a09aa1a0c48b0a9639546288e71000a11743db868f1eaa15fa154c247033900163fb8005055217f422e814902aa06641a087ef11450d062fe845d029e0d0424186fd0b1625ac4aa4341909e0dc44ae858a855322e43fb80050bfa11740a4819903360d04196814f02aa0aa21a0c8b90bfa11740a78c51068206ee23b81ba868317f422e814f02aa122c37e842d11ce3724177432d88fe3d82154cd9108ba05240cc8df711cd06ee1b8850508e904b62d7892c800b1fdc002812d047a17f4241845d0dfa05544b4412d91723bdc62885fd08ba055443186fd12d1001645c878102d6059c0b685f11dee314473887f712ee08f42a48e950bfa11b42378e3308ba25b40968149065a158c77f85850b0214dc1a08e6b03761fac169819f0552259c4098004865b31746288e71079220742c483dd1cd63f3419649778fee05b42fe845d02aa25ce177842c8a5b05b42f8852c92db17142f68e5518a239c40aa845d0f6a40c41bd827d0fd5114e72a845290c7122c431496b8bb225a62c588a292cf21045b8481f853e067a3c0c81f0f01257637e8df692ab40040bc445398a211743da8452929300947ac492d8b621e046d5452d83a20bb2293c5270a5a15fa309c5a50bb914162f885270a5a0e547b9450383e207e45ca43f1805a00ac567437786ee184c49643778c262dfa1abc5050a0601ca191c3790645087e10f83771e9d087e2b183f11e9e13dc1ab408f843e023a496cb8509362df2495cdf317410dde1bb8d4692530d842254037804a00da0e8c5c903a124962dd85b90b7a2602403c8070ced0d2e1a588b490c3150c31047038e0621823d8c23f0f610b1616382c492471edc2ed492180de405a0fdc1fb19ad247e0df8060907b13dc7da480b817a347470847ed9ad61bea051c5270a5a1612041c3ff01463d5c04183f08fd32d3457d817b170905e63f48b2f15c605e45af47e98fd22c8c0bb8ad28fd305ec0ba8ada8f630eb44a944dd97d22fd426e8b9c87eb158c1fa45fd87060dfc2c445fb8bf616bc71085fc8ebf202c41e83350fd117f62fd85fd0e6314c43c08c0a8bfb1cc42fe84550bf61d7c29585310a4a168c22b84830fda219a2fec5fb0a62131c26285fd0f611fb65f880648f631214398cac90bf517f62fe8e770f6114663f687310a321d1c664491d808601246a341e583ca009a48cc2f90cdd09a60ad87c684cf099c1348072922b3394010490f90ce120a47bcee118923f2a26cc54107f613622fec4231ef517ee04988f684f317f413c85fa921b16f44bf4907833e0b540cc47278bce17443938cde90cf152443348f791ee0bba482c3b50b09240e2a083ac81c3316c17b848f0152369c3a384610c5a0382162c2c500e51c8664f85fb0e6a332c5ff872091ef17b412482e9102304ac40848f58e8e02a2408c2bf0aa220447374867a046161420b87b68697219c449889f069623322cac5590a8a085c73a86ff19d6165469f48278086209a128c4850799091612282510a6d0abe2d382ae8027004c59c48f180f615e2409c813062605ec575484190822ce2477c0f10909239e5b28d3c91c305b417748df81d23aba46dc0bd034d15e60658578867b0d7c19e40fd831e03f23d7c7af1849234e2f48fc8919f030c48343ef8ac60fba031c54900c50c7601d831c91530be467743d1825e0f42453c563183d0b7e10482de8677030c19d433d818e0cf2451cd5b176522660bb8a4e8f2b053c3ca483b8bfa16ec7f94809825e20220e3c1c710762e8a408c30704e62044130486d8a6214ac1f8448d90da1234454848f1145))))) (q (q (q (ReplayFast.packedGroup 6 0xb8e7dc8260851710542a583cc848325844ea8fc51225059600381650aea09046e989f084831cf438982ff0f2217cc62c85511bba09240ea824109de13d438f8a1282cb0a2c003857505fe09ec2198165131e27fc089810305e22d0a145c00705fe15d41788bc118320be44ac41a985160f840d48d5885af0be4664828b8e8e327473e89f684d30be466c40398ab60be41dc87fc805305b41714007800e00a40028037881e15248068be5123a083c5f2840f006e103473f86ad0f6e1bec01c83ee82b73bdc5b140078bde056c4d9815b005200142e28f3504d226743eb89a1133215242498e7d0de61d340918007004226b42e8825b18de159449a4269843626a20adc5ef02b508be3858fc482b700a4002832d0586056a10fc4bf0e4d06a65fb8ee506521f920adc21b0352087c4a6896312ae3ea40ad86f10dde1bd4348869b0cea33ac0dd892f203a23547c98942843f253c4ac89451cfa124c6d341a98436087c79a89f9035227547c8828b122d06a60d489c4843f3cd410d82fb043208bc10f8269139a2424145cfc50a8a118c346421f845e0bec10c821e845f0bec10c89db138e27c41c3815b092615c43a2421f93c23e144e0421b88fa08f20d4c9ed1f22277a05ac5c9043501965e98bc1179e0dac6ab81891622189c5b440338ed212e2014c029000a00dc1148032806f103c05a828b123a1ab410f840d04cd00ce0198489201206a40d5840f096224743db845917ca16243b780650516169c2a64033933e02bc019840f123a1ab43db8589041a09ac7eb85dd0c2601c41f58f2b0b4e1bac01b42298ac610242a5840f123a1ab4736902684370b142ef41678ad23e9c2e485511bba13f427f845b00e61df43c38409015e12dc67d8488805317bc002821b005208a451589b1045e056c67e89e90ab20e2c6d3846902cd08be28789b68453086c11482d7136508a6114815b0a1e27ac1c5882d0aca1c341618a2904b6263425f85551c1209b440d89128453143c10d89ed1072159438682c31462096c4c78555145e245c10b8229045e13bc74c89d685870c1c7378551028614042b54029858626c41618005043628ac50a815b19fa27a44af838b0ae200a2161c005058626cc161821b05af26a4390899c8587086c161896113d6285c10c815b05ea1f1c4fc42c384360b0c39089590b9a27c2161c4eb1289086e16182d7043511ae1fb84ca8437086c2b285f11052274c4fb825b14460cd430a846b0aa237740e884ef088a1292235ca23131618bc48842c385ae26c416b8a2b0be211ac16189d3070e20a44af89f708ea262c2e4855104e6377409684ef0a0211142da8a23094b107c34e447585f609b438d86a90d4e404434d8a23123e0a32161c46b0be21ffc4a589c311f20bbc7e2868d18963b84289897882af17ac13685c31665048e0f084f71d461e3439982c3024606a42d6815685af0b5c23a821b0aca26743eb89a113320e1c12d85bb0a8226b4175873d0d9e1a0c472447585ae26cc3eb89351342269c17c84a50b2e1744010846b0abe13dc4cc825b0aa215044d6847512dd144e2e482731bba0a6c096866d0b690b5e16b821b0a1e27542a089f90b760bac39e89eb0e1a28a425f85550b0e244a287c30705ee310210dc5650a960e5423d84150b3a0f3410d8daf00ae1e6216bc46b05ae25044b089450a82156431088d085af11ac28789f913d60b5c4ea450f920617344e344eb8b9a276a23ac3350dc50b5e2dd82d688d733e41ca847b082a3ffc2d285b3096206ac79687371a3e1da216bc2f505ad11966ee82490535118e62582f51f76301a002c5ef000910c66a6815b0862144c232443185d61cd4665815b08ca118c28f859f0b350cb61748e9e800b001445c424f890608f2002c005143d08b60b483030ada0e3c3d54081847a171475085f305fe09ec3c88c930d4621e429780811f3a219c6398178843b162c394866a83c716f42b740058862078c7508475045a00140f1824f086217cc1968169043a3ce42358a1c88eb08b40f185c9086211d4173860c88eb10c40f182751fca0014127832c8773075417f8c58845b00140f1824f086208b41dc82e71ece11d4507890b139e32ec4ad44758f52273c4ad850f1f890ee621881e3045a00141278275065a37c40ac83b9143a242c5078ccf0db90ee6002843103c608b42438275049e0cb46f88f690f52273c04b8af8865b28744858e0312b508b6002824f04ea3f94750822c849f20f4196422d82da338423a874b0e8e1a44316822d0dba1472116c91b1bca23b20f1c4310be6001411681e31d2a093c0b4821d050615b479c858b047a0ee44f9811317cd093e218822d03c63a54127895b05f22f8a127c58b1a0e229c2b183ff14023e0c2758a1883c708b42a484310be615ec12781690aca3ba42a481e30e122bea0f1c30302d23f841c78283043a17cc0f1858a849f1634507890b139e256c12782150a8a0e242ad82f90d261484607458d8a921ea44e7895b1f8a1a345ff85c7065a088a2bdc43108ee08b22bac2ff08e508b621882f10aea08b40b48283060615b4140838f0e5d08b62ba84310e92287448586dd0e6a332c2968987141e256c2de8c97115205dc116457588621d24178848717ad14764ec8fc512c911d628e8475192114b62c584851ed514560b4821d0da5143e7f6822289f3) (q (ReplayFast.packedGroup 6 0x12b40328eb307e200a40c38bb917422d545e98b43179e20d40fc80e506d60872032c4ab038a12ac2208049095a06ac24c81bd09120e9404882f3031e2f645888bcf07b20192092c50d024904a6094828d17722e8413a818904c902060f38080851b04a42164275804e23bc5eb4265861a2f02128cf3f044108ae47788508163135c058422997b2127c5e7421d826636020eec1dd1755079e2d285ab0b5e3e720f2c4511aa1078e2fd8d5083bb2ea45848ba710062d8a0e4c821087907160c480908227045408980671e2d060e261855f030506fe39881dd0f5d06f660587310a0906ee02483210f3d066e2f98fce8307024c6e2417f872e17820bec44100921de20b4c5a5087904a604b80268207135c08140b1988e02c2090c12b004d040e058812b188d02c61ce8779025205ca054c1c5012f024c176408f8256023c0cd40918256300c646408f82560c1c7ec40839d9e2a02040ce05087900de08a81131c0a0482014c02916d1009e2f78026805320dc5a14027805226340148037010606940138a17145636ec04085bd086226cc04789d50e7e18c425383f70ce61264178817e811f28ac1dc81e2810300dc0148a2b004e36ec39a8c4b142e02044d985d5042e244a040c0370106009c24c852d0052275401b8027142e28ac6dd873519963efc0ac8f7713f1009e014882d0f2e00dc0418029145636ec39f86730e6a312c39d869b034a12644d98ee112c209b441689f9020606ec146818302b206fc04880ed037a10a421587b3004e122c058808e805300a401b80830932020431a898b130a1bb43908cdf015225d44c482f904ba249a040c029006e020c040849112ea262c4be80970aea25ba04bcdd30e6a2ffc3e082f70b9a32ac49381e71311020601b8749005200dc4c5896f12fa25c46e94029806e020c0d2849905e200a4040848716ea37f45768bd5091e025a040c03705e23a0401480370106069424c81691b761cd462580810922079467081590456239417b8d88810300dc041802902d236ec39f86730e6a312c5ff85bd034a1264474899911ca13645fd808102b233820b4c1a5093205a46aa891119c205641154169834a12644e989b112220bdc115859502b233844f44029806e020c0d2849902d2123c014879b142a308c454873512b2312c7f885f90f9100a601b808305e206940be816d08e600a417082f30f2620a466187ac82fb00dc041816909220bc40d281c91b761cd439f8c4b0ce607940be89a10bf223f20bec5f1020605f40ac8e1d0b4a16bc7ce8b4283cb26742fc88f283930e5401b89f7020607920bfccbf190a0564294853502fe02441284169806e0bc45ec408193d226746dd82f70e6a146c6258db6806f020401b81c9000d02060b4898d02d20cb40d2849908ee285c11e848313f208a410e810313d6336c04086f4844b015c42f40818cea02040be4169865a0b44196822502d2251c27d866b130a25d44be8311131105a619681a5093205a42b683030aca09941c7875104e90896196822505a3126423b824e85870e6c743856308e606a42d782db0a6d089624c832d044a09944a3866b0b15099628a82410b15089611281a509f62e147598b4d020623f44a789f504ca2462112c1a5065a152424c81690ada0c0c2b2838f044a09d613a8b850d4631ca13ac549120a08f2120c54f099908be17c82691802168204bc909012e2732040c159010108ae115826d042e0b443558ceb0ce61d040bf82fb012e274a115c9991362025c66a4229a04e1434203854b1d46158c37e8315072218f413541e585e23ac45a181591c0a376c6a784788353010c02483f482cf0e0c22e4037802a08f400a8605000a120400381a9006e171c114822f04560e2c249824102ce39f437886f30d9e1d340f28cdf13a1079604b85450d060ebc197861b19be28820b3c015000a12044e38007002a00140d48481045e08ac1c585e713ea059c0f2894e8483124c1c5841108c21bbc37088fd11b223ac08187e7086a0cbc30d81b2845723cc4ed89c10bce0e244ba89e70c5e059c4f2822b128908be4e689e1121227c42f38387142626140b3862f12b22844115c169045508a648989f9203627544c6862f04522892115c61b0a023f8419185268453186c030832f037e1b343f341e582d23f841958e88839332142948e9c806f001401b8014835311f46be41678a8a12fc10a8557045d00560418005002a001c17f82750be61a8c62c8d1f0b9215446ee8167040a0e0c20587ec82cb11643c44083800a0054003840f0ac608a4356811505e2020c5a1883716d22f5c0b6848882473ef4775834d03c900560038e97002a28ac091800702ca00540e485f3035227a20e4c1231fe2001a091c01502ca28ac802845f19fa27a416b895e80731bcc3a68c6e802b005416180071fe200560b28007002a00e409189130f7625841c581e90bd226bc51282750be60bfc2a882bf1bba316427a82490391048e47d86dd0e7a253447d821504ca08aa01cc721128a23cc36e8cb7007100560b285e9000a048c4c689eb12c20e2c2ae89130a86308c13282150e7a234c00a86911452289462b82408247059400380050e4225d43fa89450b7a13cc2e889e7024614a416c43b982b23efa17dcc8b184623aa0b2c00702ca15d450a4165800e05942ba8a1684571a4411582ff037e) (ReplayFast.packedGroup 6 0x20c04088430069020e0408035012e0fcc3c54081806a027406e808301ba02043e88ab281bb00d404e814f01020dfc04b80a98bf6117204ec081013a02a44118f3f1565027604080dd013a036c6b883a081bb130c2628035012e17ec1a4852b0a6203742678159048a03ec30f81e9004e0014173848f01e6162c3e48a13202617441fc895881f7025c2428035012e17ec079c5a31ce204b206ec7d10101020e77b80828103009c2a88081006a176404b8615065e14c429280dd079603cc08985fb091605ec07d40f3806a02040a78383012e117206ec035029e0e0c29585250b4605ac4158584810300d42ec852b0b621494013829d009713842c24035812e00d402587630b46037404085e081bb168c2ef804b01e601ac02b828881030afc013404b8d6200d4763804b11ae00d40a1810c809700d40408295010500d62d8803500963ad401a852b0a4a03cc035805701be0374144858280971ac42d885a30b5e36ac0258035012e1854197852b0a62149426184c501e601ac02b80d101be2efc436848306aa1ae421d858b01fa1892079c0971ca5012e01a80970b463f9c2ef4035812e18542d78109006a027456180f3087a29ac5638a87085e12744f9403582e20534122852b0b46187c2ed85df162e0844025818f1d5a3ccc2098034831f15f40f480970a62009c00282c70922063c0d487f4831f025c29585a3025a243a025c5a30bb605c458b857d029a02a404b848b0dfa105c799804a82e305340548109012e185419785310982149475383cb09061d7c0b787b8829b042404b85af0fa203cc753843d0009042604b85af0b46133c1d087d11d4e0ffc2ed886d0b9e10ec00240a1885e0422040c2bf0101025e2928499029a114404b84ab031d025e2d885a30b5e025c0a68ef71b56381422880a10932185419785310a4a0dc425483cb09123744003414d82e2025c2d185db0bbe08440a6816b0f1905c604b85a30972177c09487e102f904a62d185df0bb616bc21f81bb0875025e564852b0a4a025c254857f012e12ac2ec8129160d05be29884c7098a05c40b740978b5e126429285a3012e176c2ef821102a2071401381ab1ba21be421d8006838b185419780a10a62149425683cb0b46177c2ed848902fa10fc74981bb962a0a2204bc4b9014202a424c85250b46176c58b857d19c6106c799804b012e3a84003404b8b46177c17882c5009620120bec499002902860be80a108a21264292818fa05e00520bec0a108a212642d1817d1afe00520bec0a10a5614947b78e5a814305f403f8615065e063c0dd80d71e1a105405041bb896a063e2d7817d01e610f424c81bb01ae063c00a41bb82fa3cfc25c417d893216bc2d185db0bbe08440be80d702a2063c37c843b002905f62d185b10b5e36ac25c817d01b60f040c78488836737746ed418f9e6a02920bec52b0b46176c25d85df070208442be80db20423b0463483a082f7168c77b8ec70bbd05ae00c8059021d05a617e818d036504a65468a7102ea05ec53d8f4514a904362d88e8f040a0aca078cdf907a102fe28187fa8163181417840a99d862a0204ecd95150d00a61b983c11809009e013809305d23a7c01380a9005211440d580b0805302fc013802901520ae47298523160a037c068812b01260bb408685f108463b9c64080f10bae18dc0dd8bd917422c445e78af1178a073437b83d9013904362428b5317962bb45ea8bb702522c3205fc027005202a406b8e5308a202c6095844102d210f40248611056902a604b802708a2025c05480270bf63a7a054c097004e11442fd8bd7004e025c22a80290bae11440aa84850be2108c73b87310152209c095881e8153009c01b809708a217ec1108027006e025c22885fb045600a42ec8f3f0b11025e01380a9025605a404b84b90afa176a054c029004e025c25c80bf00860354054820303ee04ac69d83e70e7215dc62e40a9817e025c01380a9032a02140c8817d1c2a02c417882808153009c01b8081015102fe04b84b9004e00a405f85c50d6e080c095846d088210f4756842507ca024c2f685491b8902fe04b8027021a04ac25a84b902d2110467f8e15087a067c7568bdd091210941f283bf076a358c6e24097804e025c05f80810389025e0138037010204340b585c5025610f40cf8423031e025a0b5c027025604340138037010207240cf86d91ef104362368028817f021405f4081804e020403f80bf8256024c773839d02f9025e3388f788103009c0498080812302fc11a408f8aca099c72d4029811e009c0908028811f009c0958029011e04340c48091191a16cc22180970312323413f827d07e6061c582812b02d60d3c08987bd0561025e013809700510436013808f044a00a404b85c50e45023e013812b011e04340f281e30441079604780270052025c74a8f68821b079c086843c811f009c01481c5011e309404b41c5804e00dc3fc418f85aa0ba2094ced107b201dc0608c36824311446e741138b8a3a742fd85de812f17142ef85fb0c1502061748113068100a6090802880cb032c7914029804e07940138097005201941f98027038a09d2032c065004e00a404b822101b208845eb8b4316f20d045aa8ed11c661f5479f865f074a2f141148bcf0d8e0d94065840280cb02040134029804e025c013812b17ae0a3401381290956))) (q (ReplayFast.packedGroup 6 0x21ac2f7887f05ee03ec01b88770bde21fc119887081f721ac2f7887f05ee00dc43b83170de603ec210887081f721cc435812b02be05742f7887f006e21dc24785b70eb21d544388fcb08c221bc1c68ce516b221ec08f821f0cb609c43144037893221cc07d8875036600da07dc87301f617bc43f8e83093221ac2db8c5b05ee00dc28b85c90ba209cc095887b08a2048207dc59910e639e4438886b1d061d6c60984f110de154c207878f10f500de43b80371dde21d201bc50706120bb422f803710fe188c17980fb09122f5a01bc87108be21ac28382f701f604ac01b84511e9612247848bc281f73a0c435886905961d1c13685b71dc621d443884210a2217bc43f85d10fb621ec6df886e81a738143f440a38b1217644514087810e13dc2af8e99014617d408640a3810e09640ea855f09ee3a6412d821319ea17d401c84890952114422c845b0c3e3a8c2c4853904c6099c4de82771dfa334c012815902fa1f9407d834b0e7a1cd4439855b0d2e312c17c82cd0476085442a408799ea17d424c80390952114422c845b0bde05f4043826701a6060c40e80a3074a11ec42981690206330417f8d7302120b8c3df8c58821317d41788b0f15de2f3419e8bc682070bbc5878bcd16ee2f1c5a0835f07ae04dc33f40a38bea043401c8459010e116c22885f502fa17bc05140d381a6209c4de8125032e1dbc42340a384ce33d42fa82ef0386028c30d806112923e02051c1090696249443982f90bee22f2043c5f5007211440be85ef08b612a42c480a30bb21edc1f78087021a040a043c47b010d040e01c84a90b12176408141838ac60e62092c0d3104e26f43b782ae820717d44b9408790a6228a01cc039033611f40438125116d021e0cd82cf0a9211f42f68499004e172475080070972106c20c82730256040c2208d4b030607840cc878d010e0af468a40398bde066c23781e30336120423e809303ca079c17f827b01263a842a485c509f635941e486a30016107c2ed892309de363c195818d0a0e00e4441885707be227201cc0391a2107967508481113e17146b281e4824b13ec0ef82030832103c0928d4a83cf0b3c30e41e58712176c27788b50b7e233419a846b0971078e6ee802683a309441a0419b8972106420d819b1bba1dbc3cb85e305da15f421641cf8366009a0e4c5c90bbe0a3c0c7419b89721054244400d801a066a0e2c00d086d070e0068464838300340e8408d801a02320ddc00d052106e600682a08367003427341a9801a09220c7c00d182906360068fe082ff0034630417b801a0f8a0bbc00d048d05c6006829e82df003478f4169801a31aa0a6c00d1cd103be00680ee825b003429b4129812622da079c2bf01e5048615f817f1e95040e18381031971044e2a58ea2821b1e5c2444025803e00941cf87168213150c2a0885681f70c1417585bd111903ce13982b281bb0034617409d8be60b0a04bc121022502560bb8e2c810704cc40b408187660c8a027c03b1001012e0158094806b04fc1e7400d8106003401a84af010100d604b8615065e20940278043010621b401a804b0eee1d9c3b283fb157d025e04b800d1086020a04bc083001a14ac29286030b09020e027843f006a1dc2040c04f044a0032027c097001a013c4218080809f1ac4006808101be013a040c081012d012e228804a81030204041800d095603ec01a85b10982131c7258b05039e0a6404e40838b46020c2ef409781022aca041c00d0b46176c094852b0c3e14c40068289162a0fb42d18035025a03ca040c00d0102210c04140818b46025c2ee8097010603f40258081001a12ac3018e4b0211025e041800d0a5614942c88584809700d4295861f0095020e6ee8082801b003455b404b875614c42d7847101b90036564800d01fa168c025814f052a3bdc04b800d0a5614c42d784a90c3e0eac23c814c81fb11442fd409788ba0e0c2ee404b8b4603f4025810d0afa1772025c04b0b4603f42ee404b801a03f41c185b100960a7404b810d0c2a0cbc29885251e8a0f2c0b485fb05d239c40b7848282d300342958531098613142d1845108b6187c1a4882707ea053423e82f0809714ac292804a812f00d407e800d021a130c26281690bf60d2404b8615151a2b0454b8a7114f62aa40fa880f1dbd05a6086820f001a0e0c30a832f0b46116c41386071ede18545468ac11596297452a8365075230420a6c03501e5043607e8b068213185419784c102d103f600680fd095217ec1bf884481fb003407dc5d90a5614942bf40f390a62b2a04bc09704962372006c6b11daa0032040c5af0b5213042d18209052606e2006cac901e600342d185db098e130479f857d1b0e00d4040400d959214942d1800d0c1203cc3e88035098e168c16f85db0afa0202006c00d09160e9407987d10daa18545408ab114ce29dc522842f0c8903ce753800d006a18541978467115d003600686b081bb214c563400d801a00d430a84c101ba051c20a8ead113622ec19a88aa81bb00d42d185db04221e3421f8770801b168c00685de813b185419785310a4a0f2c2608719151e227444181c310ad00360d9800c812f010401d8a58801b37743c5849909c200d430a8031065e13045628467151a2a5c53883670276221c3b588b1001a070422640838f220ba2040c615065e119c0c6885a806b) (q (ReplayFast.packedGroup 6 0x39547ed850d0bb9075e0f380ad16a204cc0f5818716122ecc05d831d07b6097a02ac03115d20e945d4804103ce0ae40f5806d0012068c09e80c300aa2eac1dd8ba706ba164c19d8b631c6e40b472a81b181fa10b202ac0c300562ea4020835f03ae0154026c49f176500c61d28ba90082079c0f583c1078a2eac5d38365006201345b8813d019606c40f4862b170e0f4c3f9863f041607fc4fd8b95105e08c40ed404d97520c7c0f380ad16a204cc0eb81e9106a061c0268b6283af2ea41ea8bb283632ea418f803106ca01040f381eb00da01a4038813d01960c9c31586850c7e0ce45da8689172a06c40f483d30fe627ec11881d683d301041b2803103d618ac3618f0283af07ac0eb41e7973e01a402d80710edd07965b888410552318c5d041c196a2202459c416b827e0dbc24e8eba828b03f442240eb80122c1206bc1a91671004e089801281432ce41ad837f06f20dcc5d68ba7205a2ea409d831f07b60d143628653020e043405040ad8012062c5848145035a02bc59c818516c6039c5d9800901ae037c5748013175602b4709845f17620e9424140af81d6398a056c18b161220d403d83d90cd202aa012c143167100265d8800916a202b45d684ab0952050c5d58b39004a21240c88b0908a205aa012c0ad175a12ac5b8800916a2050c59c813709522eac0658bb30932069c33b867d0d861b1c012844f08722ea41ea8f031e4e3bcc1808ba6804b00245a880ad175a12ac2548bab02862ce40b58b09032e0644424849916e2032c5b180e7026e069c33c8d17004a19f436386770cca2ecc31180af10a500962548bab09562dc40048b51008a0094137847b1f0214ea057cba316c62dc45d580cb07a63fec05980af006e0704574807905ea05820e0cdf71e1e0e9477c8ba682d72dc45d9800916a212640778b63032605ac0c0c007002a1a64013416b801203e65a881930382071a077c13702ea23c2056c00916a201142228039030a2d8c0048b51008a111401c84ad17562ecc24c818b161220d41ec807b0156192c37380ad167204ec41840ad8302002624c811700122ec40568bab095203bc01c804302be03e2077c009176202b45d584a90072057c3b840ad81de02b40048bb102d600e2077c0ef015907163da8ba881df38142e48aa701de3b72056c00916e2032c0988499167202b44208135900e069a056cb3900122dc40658499026a2eb478d80ad16c503e65d08907000d02b60048bb316e2032c0988499154e3b4432f86630cb21b1c32686af0cee069c5d081d517520ffc58483d9015a125c24a82f908be2e8c07c82d5004e001c2e481c483ab1e840f28ef2826b00241fb8445097100265d884ab175a00245b180e90932075409a8baa829b052c08a85c90299079658483a51bed07865d481df9e122e9a0e5ca5f167100265d88a5f167200245d381d5175612ac5d98bad06d6061c584883506663b445d4865f1e121b1c1d28e5e80130cbc52f8009205a12ac5d84009830e07545d581df03960d9424c8b09106a0ff436d86d70d76191c19b80090155077e0c38b0907b22eca0e5c3a50752072a0eac4ad1761072e7868ae88387032c05e8bab001e2c220e0c2a5054e06445d18b951612095c11b8036833703f4495418d9dee2ce20c0c14316a105960f982a31729036e06d83bd0149044e3e88bb081b315240c6403386a200cc285850d09ee11443be82cf09721ce43c6403388a2057a00fc01f0a16143428084151e6a00cc06c877d03be05f41c98087117d036602480451e6a3d2c06c40338226105425c80331e6a114406cc17d0ee100ce00f84150226143401984b90ba60364810850119ea17640b28f6d064a070406e82e90859059679a8415022612e422880870335044e00f850b0a1a1df400b8f0a803f1054801852702260a2c0c084150a4e044c1459003003e03642a5857f0aca05942d3826b041a3f5c21382c082cb176c0b285dc8303016402d805d0f45007e80184150a4e044c14584bb08b6116400f805b0f45007e8018415022612ec22c85270516152c1e380d90ed2081c7a9833f003e35ca089c113082a0602089c4ab204e10540898451103a11ec2b08f350932070c0438047002a1dec42984dc8387114479a819b8932005445f4181a006152c2bf8565097204046bd404f80ee00ec061802b009e3aea0b3c039096903c60788ed082bf01146ae41238246057c4d241238e4a048c11f83ad12a61c34501855310c22402091c12312fe28142a48e9d024a0012091c2850245057e049800482bb0b9c013412581fa3772091c027115d04867de80490245043614280268213043424c81090242274c7508027113504862fa810d0932005444d410f807212ca086c10d11d6226c01389cf02420bcc17b82f91332250413d8e01057e1a8c26d828303963f9475a810f139a121c24787428243226c0908cab13a20494359862d0dba13ec4e941259136048465589d1034a09a438689408243009c0d287470e9e18b431986dd04d2274c4a081210632098c2a484fb0aca16044e884ef0e2207543e5412185ee136c4cc410d8bde2752084c0071135040e1398ddd0aa21a8c0b34037820621f401b87351d3500de43580fb10ea17bc43f82f7006e21dc5ff8c4b195623a443d849110e60604437410381f621d408181b310e5040e184832c81f7) (ReplayFast.packedGroup 6 0x4c5b88bad027e00bc24e88db0cf61b9c418801316e200bc5d6813f093a236c33d86e70cf2345c33b864700522d8c5d880bd154a2a845d58f3f15d201dc04d809906363c042a282150aba1c741b3844a805f00a45b1802f16a22ecc0098b71176200240a188411e7e2eac24f803182560012017c02f173e00c45d68063004d00c60148b6300262dc45d8802f173e079479f8055175500be0098b710262009c5d8802916c602f401d80311dee2eb402a8bab17420a5c5c387f1005e197c08e402f805e3b641b08ba71c6a2ea202ac13109420dac027c11d0dca112a018c02916c60ae40098b710262009c1428bb100122ce4420802d1da201fc79f865b0cbe2eac32983d1006202fc0fe87f1176a35c40da885900d6019c269902d10221172018c03b0a7a01941a381e08053004c0148159014e0662014c14302b2004c5b88b39109204dc0738029097a2eca014c04f16a22ce4073801316e204dc0ac8849006202f400480291c22015432382a50cee2ecc21681a701de12745d58bad01420524054402980262dc459c813702b221240278b51017a002401481a7176603bc1ed849d17562ea45d6837302920b9202ac0131746071c11b82a7172900a659c801316e204dc0ac88491f42029c01482f3033900a60098159109201ec59c80e70cee19940b1838b0062058410c86791a2e15741e98b7100122a945508bb301de0f6c5d58ba9176200a4574824d18ce15146438e74809f004c5b8804f0cee196446f404f9672039c0098b71026e0564424803100f602f40d380410c96199c055816102c6013c32d86531cba23dc7d0404f8026237c5b8404180262dc432e88de8063004c5b885cb0c96197402a80310026010415381c680830ab4018c0a700620c1c12b4031972a004c5b885cb0c961a1c0f68b87006e05640098b71004e139414b8ba08037009c01b4013976602b45a8801100262eb40a9801b16c603a40188b090086034400787b500e62eac5d4837b174e398435e8663023d00c6053801b00262eb4018837f06f60dd40ee4031815a2d4400d8b6301d2004c5d6815300222a9c0188073108602e45d583d91c22192c32e81191da204cc59c8b9f02de398a018c01b015a2d445b180e90012012402b8ba907b6010432f80311ca62e7a020c64d0d7e3c0475f861715d22eac06d8ba68037072c0c38b0900362eac1ec883500262eb40568b51002204bc07287a1175201241ba8f1915d23864780401b83122e8c0c38b0900262eb40a9801101be0dfc3da881900e62e5412b823719121eb2009c0ad16a2004c5b1818703122c2400d814b02a22ce476885330cb6197c5d58d170c9a01040898ae88083002403b80bb1e020f4c49083a5013631b4013401b80262d8c52f801a802702b45a88041175602b45a880e91ca2196c32980df02b2111400481ad1ca61d8c5cf8013167238ec7158edf17622e848168285170e0eec70b89210ac602c42c0404189361f6200dc1891746061c58480ad16a211140088b3901ca14cc5d580df014201cc40c815f172a095c11b87ac80230024034806d035a076c0208b3903ce006c5d6814100222d8c0c48193032a2dc45a88bb317622c2424e80bd0a661f3c5d586591e7e19dc42081a6808300443878b62803701b40348009035a079c15c81b100123952008c0410022013c00d83c11761006e0388b090556079c09e8011009e05640f5806917560134044809f1762139400d83c500ca3b7404a404d809a2eaa04ac6e9175a2e94225408980f615e45d9407187fe0042032c3c1078a2eac0328ba68023013c1d281e705722ba400880eb16e20934321865d038e065c02ac8df16a100460208b0915d2013c1d28159002201c40048d53012a0f4c2a583a706b2137c2f7848d1765013e0ac801103ce07ac034807100122a9c04482ab161203ac5b8813d017a013c20e80a507a62ba41548f01176600ac405864b0c92127431d8bb1175a06a402a404f96e204f40ac81eb00d22eac06280a516e22ba4154804e818b0d940ef408980da01a40048089035a2dc2044c01100120b4c5d581e700da01a402d804d1bee05646a9813d00120b4c57480c500562eac32081a70eea0ea433d8239174e2ed41ab808880ab38d459c8ba701ce0cc2008c011008303ac5b84031815a17945a8401180e2016c034806d03d6079c5d48031022a2d8c02a8ae91aa6063458480c3005601045d9816b176a082c1ab8b8700220d841ae8bad1f9a2e9a008c0c3005604f45538ebb19ae127432b8bad0022035a0b5c1e70346010415c81eb154e0d8c0b58bad038e06a40cb81c0831b030c015813d001206345d5841d0f6e0f4c71e8bb4831b0d7c02740559762063408a806900b600243e881bd175600142508054831b00c40048482822b04540188ba900d238cc574818d16e2075c1b0835d06c62eb45d38bb50a123f320c6cae91766030c0158b5103ce07ac0f4819516120f6c780864b0cba1a043e7818d175907a60d181db83ce0ae40e3411583ce0ae40568193038d00c60188bb080ab39545d64031975201040f381eb00622ba4015805516e202b45a88133022a2eac062835f19ae075c32f8b6301d2179208ac1e700aa2dc40568b5100622ba41d28ba9057207ac036800907762e9c1ae831f03ae2d8c07485e50cb61a1419b81db205a0454142869e83b7)))) (q (q (ReplayFast.packedGroup 6 0x27e1b0836717920c845e24099895a2f5a025c1b71b0d00fe01f822700950106103804081170dfc71c404d8402010200ec0050126026401b88970bde232c00e88c3000a022c17b804d0a32048a04cc8970bde232c04585cd024500762f788cb000a108c00e80ed02da225c17b8005003a108c076816d112e056409187030115025e0d282f71859023e4668d9311690136026848c81170074464407f8fca390c5fb807f04ba0ca41a94035805600be2f788c08057225442e802b0116158c2f684fb1d3e22f4174855304a61c146ee855100b606a427788bb04c222ac29f8452805700ac2a588bf112a2174017856510c200d42a988a1117a101c00f84f704b222e42c180e1048605fc45b402b917e04240478037005622ec2dc8541112a0bdc2fb80958e1a22f2047c541075a2252015c541112a00ac44a808f10c22172047c5531e6222f2045c08f05ee228427d823d10ba22f425f85d1012a042480e847f011622e204ac2171142183c2a286ff0b1e1f14429408f85920cb2045c8b7136a22aa037c06f05d1021e04988c080df090433540659d4201bc0328087091e022c0914087810e022e01980271155021e11e84fb00de15240328483004e216c45985d119be1d1c64e808701f61cac15c80971155021e06c822d070a36e2037ce97004e22d2036c06d00de01a200dc933011624f400d87351ba5006e00d8935010e06cc49b408797fe332c0438939126624d42f7893f091e39f466f89151261022e00d89350113152415f8096810f1264043845103c600da043c007006d02162a48e9f01fa07246bb407f82563e5a032c07f00ca126401980071159019609188ad034a009c12788ff0bde27fc03f89a305ee13ec4fe85d10cde08bc13189510aca0c1c13986a300c901fe04989f0802f005c0874077802e059a039c017011d01c600b80868073005c01c406d802e02d2035c0170fbd01a600b892280cf005c1624065802e219a02ec0171055016e00b825a80b3005c3f14057802e1eda026c0170115012600b878c808f005c1f44045802e138a021c0170edd010600b87568077005c3834025802e01ca00cc1d117ad005e00b8019004d005e00b8307006e0c2c3c180410ec200ec3bf80490a92084c3bd84bf0ba21dc401d877f0b8a005c17985ed00b2015c02d805d012e0afc0b8876d004a1d72020c2ff002d0066023804501e5005e01d877f00b2015c26b81ad0032010400b8879043605ca020c03b0efe171426480dc8077010411285ef0f061ddc02180450076066426b877b02b20bcc2e885530e0232443b9874702da1a94316872d0ec10106024804318f21d9c023804500821d8417f827b056d01062f78783006a1d4a01dc049008e157c27640358ab22182017c54300570eb401b40298a8240643004025883e055a00ec0050bde048c465801d10ee17143bb85491d3e08f427d80fd118e176c2e8850b004a230c0df86b4804b117c24186df0e52229200ec5c505f23a7c27d80fd118e176c2778e0b068632ba009ce9f0a9214046b284d5028a33da008c0fd18a1003e01f8d8c80130024553801316e200a4584802516a200f4098800f175a0044574802b018600745d5802f16c602145d88bb3093a00ec169810b077e0ed41dd8565174e04b41b38255006a112c0f286e9017e335a01dc00f175a00945d9801316e212740048441000900be0098b7100222ba40078bad004a2d44467849d176500760078bad00262dc4012805516a1003e0098b71005e003c026401180520ffc584400f802600a45848011001e053c0aa8b9f038e2ce40128b5100522c240098b71001206545b188491762007416983a507822ba412680410c8500760148b0901aa00945a88011154e3b447158661050a0a1c3458b8705ba074c0e687dd172a140c00e81af03b21a54417823109a205ec05b402f804a2d440148b09002200bc5d5800f029e055459c8ed116722e7c0148b0900262dc432c86770076030c574807d1d962ec201dc02516a200a4584801316e20c3c7118ba3032a2d8a017c01316e200945a8813100522c2400880cb005e2ce45d9803b032a2e8c1878b9f02aa3b4432f86590d8e19dc0d38841019e07540e2403b804a2d44017801316e2032c5b188491a3100be5d9815b029e004c5b8802516a200bc4678ae8805f00945a880291612004c5b88011019e20543da837b17522e9c7308e5911bd00960128bb300262dc400480ff005e032c0618bab15d2036c01d8bad205a1274091403b80262dc40088149038500be0178029161206445b1801316e205d409b8bb3032e00440d381c7093a127c0a38bad001e2eaa017c01316e204dc07f802916122ecc0c88b630cf219ec32986e71cba00bc5d6902d093a2ec44948ba91e120e941e2864115d100be0148b0900262dc45d98197002200240a4800f1756127c0cd80048053004c5b8802916c6019c0178b51032624aa017cbb300ce004c5b8802916c600ec5d88ef7167204dc01780bd014e045c0cf8065100e17640d38bb5093e2eac4328ba91c6a2e9c1b481651011019e01d80fd005e00a45b1801301f22ecc08b8009000a00a45b1803b00262dc45d88ef7167200bc053849f120e2eac79f8ae900ce0f4c1ed8491175223042b3881c80cf3c04325865505d20a142a34065802610b201dc03b1765018e1dd84828077) (q (ReplayFast.packedGroup 6 0x45aa8003168604bc57880c7179e02640c38b69106e01e45eb811b1c4e3f7c22f8062801f003c0048bd300322f3c24d8bd880330064007849900122f4c0008b5500062d0c5ec849d16f22f5c06f808102360434078401980122f4c0078bd909362f3c06a849d16f200045aa800316860394097802d007a394432d865f0ca6006466b8023178a3f7c722810d020d008e1bc8022803300245e9800116aa000c5a180e5025e111c00c8106804707ac05881510049003e007801900122f4c0008b550006017c5a1401980122f4c0008b5500062d0c072812f00a60dac1b3836f013e2f3c5e28bdb003201ac5dc81190cc21a840118d450575008e6cb83bb17ad003e0048bd300022d540018b43001e1974720400f80062d0c0008b55025e19ec36d800f034e2de2007cbd7001e2f3c256801c801f008c0078b68804700245e980010fb22d52007c00917a6003c5e4836101521002007c00917a6000c5a1800f17ae3f7c0008b551e120e941e28af1004600bc5b480310c863ca4053403180022d540018e0f168500be0728f151a163942011c0090071003e0008b550006046c5a1400980022d540018b43025e003c24c802316f202bc09a800300460d041108f45005e008c5bc8009125610b40f782a3173100be007802316f202bc24c800116aa000c5a1812f005a00f40178b11008200645e7803117b20f646844041801e008c5bc80af093200045aa8003168604bc016803d00823aea017c00f005e01060188bcf09522f5a018c00f00462de4057849900022d540018b43025e0d7c1b28bc9178a0c8409a80230006088465a8bd6805f003c0118b79015e12640008b5500062d0c097802d007a3aec1ff822080470364007c00f00022d540018b4300460dec1ba8bc91da22f145e7865f0d7e39845ec4023801e2f3c0008b5500062d0c072812f005a00f401181190cc2197c3508031177200bc0418b99009a002406681f919ae0d7c5e48b05008d00c60008b5500062d0c097802d007a00ec2ec800917b603341b681fa805f0a140008b5500062d0c097802d007a2ee46a28041001203340fc8cd71e460db45e286c117b5008e0178b69001e2f3c5bc80cb00022d540018b4301ca04bc011822117b202d400280270232172422b865f00ba1b1c216892b0bb206545ed8b1106da0f642004023801e2f3c5bc8023003900be5bc8003168605d40078bcf019600045aa8d190047127c5ec400f801e210c5bc400f804600bc5b4800116aa003c5eb402f96d2000c5a180e117ad008e001802310860062011cf3d16f200bc018802315e100c61d2800116aa000c5a180e5025e046432f86bf0cb6345c55c80c31e52026c588807517ae0eec1da83bf178a00c462a819502ee24aa018c3d307ce185c5e4402f9d3e3fa2011cf3f17ad000e0018ab90299003e3e88af111be196c68b813100f2093471383a508be120a001cb7915722f64001849d03522f4a001c0cf00ee00045e98b5516f204c4002844117ae000c5e78e35178a0d9c027400380022d5402a8bd2800304ac03d8b7917b2000424f849d179e2f5c5e9814901150006095800500622f4c05e8149025600bc03d8b79015a0dd400085d91c5e174c0228bb9178a2f3c09e831306ca19fc5d083a900ba2bc2000c03117a601ec5bc80af015a0dd405e814917b615440508c27168600b409b81a70cee19e433d86471a2e194c01180ab06422f141b48bd71d76003c254800100060aac5cc8bcf1e0e04141538af11a8a07fc40a40ab825600bc77e8349024201d405980ab1621008e03d8b79168604dc2a8837502562ae401180e301ea03dc79581050222035c63a8d44815b00c45e98bc9018a2f3c5e4835f015902860fe81f3014102b603d8b79015e02f40a48459017e17642e98bb9027a0c4c0d38ba10cee1b2c02e8647015a2bc205fc07b16f215446138b43026e069c05f867a818b01ec5bc80af00622f4c0228bdb06c6031409b8b430aa2309a022c14900f601145bc40c580622f4c05e807b16f2069c33d814900f62de405f80458bb201141d140bf97b615446138b43005a04e400780a0815f032c0578bce817b04ac03d80c503260602018c07b088a01dc01840ad805e02b205bc0c3016e2bc2057c0c3017a02bc5788b11080a37da017c12b005e01ec06480bf17ad032603d802f07a62f6455c8bcf09720f541ec8bc916223bf40cb83291782035c274402f82560014095814300f62de45ec849f09222f3c00c802e815f2ae406480c3017a2e845788b111bee27ec1db83c302ed02860508bb880f704ac0c28b6901a22f4c5ec818b162202bc5a18bd701b603745e780df010201ec070c7d1106d01ee5a180e717a604ec03d81070ca219940b082c9006902067ef808106f20eec20e8f0907e9037624d800481b72f5c256849916d22f4c5888bcf06d603041ec8e110c9e1b2420040d181a203662558bd681af175c0dc40d18256049c0c280d11cc62d0a068ce4b16d232fc41b8034819f2ae40d4403980722f5a058cbb903ea02c45c4403980720072062c143068102fe2548038816f02f41ff8b10816b127c5eb8f3f179d02c65dc81f103fa2e643e98bda808f0dd43e6843916aa054c5ec8ab9008e1ed457880df01a22f3c58883d91e02192c32e8ed103522d0a056cf01162102a61eb80a7830e2c42050c2a71731) (ReplayFast.packedGroup 5 0x1d2c47982170762004c4f24021859212442ac83fb012e00aa00dc23d08fe0422001c4770006003c74f802b0846006a001ce95004e003401080290042000c3a68631004e00140d2800f188606cc08440038bda00340078027000a00a42488cdf1276000a014c1b31339008627c8026800b005c002400f802e003c002c0050039006e07e8c3c801f003c2f7801b0366230200dc4770659003e2f780271faa005c00d800f202a02947ab8c5106ed003e00d8027034a003c0848ae51225006e00b8e4d004e06cc3e68ddc801b006c006839b0bda15242b1805b025a15446ee804b0352098200dc2850a92027419640038036000c0104017847a171400480170bbd00961778000800b073c002401f802e178a006c0270019005e00b801f0356103c0a880570a4e3334012401f802e054400f8033005212b401680570342149c003802f091211e40b68034805f17140344007806612640be80071d3d00b60d580168053005c0d5801f014a00b400b81510bde08f4019817d00ae068476a84b1005211c420c804910a600ec38a820916922fbc5d78bf315ee2dac5cd8b9102760dbc01f402d802e05442f7823d006605f402b81a11daa06242588185030e00a4238841910a600ec38a8b4916ae2fbc58c8bdf175e2e6c09d8090802f005c20d8419008500a62588419096a016401d9006804b04042c4400988b2116c01984990bde00942a48e9f08fa13ec0398029005a002400388b7115622f401b88a108420df2014c02500524032016c853000f05740034029804a13ec2a484a908b2116c019802e8013009423e85ef095212ac222801f0012028c014802c805f060c3658be4805b2314047889e8053009423e8e9f0a921714255845b19ea007c01984991ede00a42b9816902f202340c04029803e3dbc255855101a5002622c80251d3e17142548cf5003e186c03083dd1b4a0022012c025095601c401988be804b00cc0be400d911200cc00688870bde224c0148025110900a600e8891005a220c014832f066a186c446402d91262244016888b072a0074449802f19662202017c49105ee128c662402d8e422242006c5ef0b8a222474f80fd0bb613bc6b2888d09f6223c443801d112617440068885136a1b444458d691105003674f823d0a9201bc2b184830736309400682e8804b2244672888f0ba2154c04984f11101008e6ee81a90ad500662e4806c801f00cc042400983761862001c27300fd00060078001016e2de2000c00f00022c4405d8af101822f3c3e88bd68003003c02880b900122f4c0008b55000600640c3807d1bee2da45ec8bd707823c3c5e78fdf0936112200cc00f0012))) (q (q (ReplayFast.packedGroup 3 0x2f82001c0030029004e00182ee8023000c45f400f80061212006c00305e1001601280038bde003474f80110026000c00b8005001e162c00c8d490bfa019c45140199bba0032009c0fd0031001600680110b921cdc69980048023003474f801700223772007c23d0006005c3e1400d804e00344558089001a000c032832c801b00342a785c50c12003c009800d0a9e374400b801d0b8a182427d8e9700de024c46088a1062222f2009c0030251003e1748125006900360018017049d00162f685510a02008a001c5c51d3e000c0c780fd0256300a001c4fb0006003c17b82c9000a003400b801b004200ac4ed89e71956) (ReplayFast.packedGroup 2 0x1d1c01b8cdf0129000600a80050dba000439a8bff05fe007c0028019006e0be411180090015006600285650031007e0028e97010e001200bc48f002d006e0498004803317cc02d8022802f003447a4015893200cc001885c801f003c55a401181260042006cc9d0c5a09e2000c00d0001002627b801f0012)) (q (ReplayFast.packedGroup 1 0x1404982ff0206009a002c013004e0a6c00380050be2003a002c02703523772000c005002200040028575003e007400d860f0fde22dc00b800d05f2) (ReplayFast.packedGroup 0 0x2009c2e480050932000c2288dca800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22312 : (runProg 6 (evenMask 217) (s22312,get4 s22312 0) p22312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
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
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h43 h46 h64 h78 h79 h86 h91 h96 h106 h111 h120 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s22312 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4550,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1002 68),(R Z5768 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R Z2055 u56 56),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,⟨⟨(R u65 Z207 65),(R Z4785 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1279 121),(R Z6310 u30 30),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2388,Z3491⟩,⟨⟨Z446,(R (R Z5150 u86 86) u106 106),Z446,Z446⟩,⟨(R u91 Z1592 91),(R (R Z6916 u64 64) u128 128),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u124 (R u120 Z2703 120) 124),Z3762⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5376 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u68 Z1863 68),(R (R Z7483 u46 46) u111 111),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R (R u120 Z2907 120) u128 128),(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4598 u43 43),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R Z5802 u43 43),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u57 Z2089 57),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R Z277 u86 86),(R (R Z4850 u43 43) u78 78),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u91 Z1370 91),(R (R Z6489 u64 64) u128 128),(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2472,Z3586⟩,⟨⟨Z523,(R Z5182 u86 86),Z523,Z523⟩,⟨(R u65 Z1689 65),(R Z7064 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2736 53),Z3823⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5542 u43 43) u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u117 Z1917 117),(R (R (R Z7651 u30 30) u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2929 57),(R Z4186 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4670,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1154,Z5978,Z1154,Z1154⟩,(R (R Z2240 u111 111) u123 123),Z3373⟩,⟨⟨(R u4 Z341 4),(R (R Z4875 u43 43) u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u124 (R u91 Z1429 91) 124),(R (R Z6670 u64 64) u128 128),(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,(R u121 (R u117 Z2538 117) 121),Z3641⟩,⟨⟨(R u4 Z566 4),(R Z5249 u43 43),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1764 u106 106),(R (R Z7134 u30 30) u111 111),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u53 Z2761 53),Z3879⟩,⟨⟨Z879,(R Z5654 u43 43),Z879,Z879⟩,⟨Z1965,(R (R (R Z7740 u30 30) u64 64) u128 128),Z1965,Z1965⟩,(R u57 Z2955 57),(R Z4280 u43 43)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4761 u78 78) u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1181,Z6106,Z1181,Z1181⟩,(R Z2316 u46 46),Z3428⟩,⟨⟨(R u68 Z379 68),(R Z5083 u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1497,(R Z6789 u46 46),Z1497,Z1497⟩,Z2635,Z3710⟩,⟨⟨(R Z620 u15 15),(R Z5284 u43 43),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u4 Z1827 4),(R (R Z7306 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u120 (R u117 Z2834 117) 120),(R Z3996 u78 78)⟩,⟨⟨(R u91 Z952 91),(R Z5717 u43 43),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z2004,(R (R (R Z7793 u46 46) u64 64) u128 128),Z2004,Z2004⟩,(R u124 (R Z3102 u123 123) 124),Z4418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4562 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),(R Z5781 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2060,(R Z3206 u128 128)⟩,⟨⟨(R u65 Z214 65),(R (R Z4790 u43 43) u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1310 u30 30),(R Z6338 u111 111),(R Z1310 u30 30),(R Z1310 u30 30)⟩,(R (R Z2399 u78 78) u106 106),Z3503⟩,⟨⟨Z464,(R (R Z5157 u43 43) u86 86),Z464,Z464⟩,⟨(R u91 Z1597 91),(R (R Z6981 u64 64) u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u124 Z2707 124),Z3780⟩,⟨⟨(R u79 Z734 79),(R Z5385 u43 43),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u53 Z1879 53),(R (R (R Z7530 u30 30) u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R (R u120 Z2911 120) u128 128),(R Z4134 u86 86)⟩⟩,⟨⟨⟨Z35,(R Z4616 u43 43),Z35,Z35⟩,⟨Z1095,(R Z5810 u43 43),Z1095,Z1095⟩,(R u121 Z2126 121),Z3319⟩,⟨⟨(R Z302 u15 15),(R Z4858 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u91 Z1378 91),(R (R Z6530 u64 64) u128 128),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2491,Z3594⟩,⟨⟨(R u79 Z532 79),Z5200,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u65 Z1700 65),(R Z7072 u30 30),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2741 117),Z3837⟩,⟨⟨(R u79 Z791 79),(R Z5551 u43 43),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1937,(R (R Z7672 u64 64) u128 128),Z1937,Z1937⟩,(R u121 Z2939 121),(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4690,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1160,Z5998,Z1160,Z1160⟩,(R Z2264 u43 43),Z3384⟩,⟨⟨(R u4 Z351 4),(R Z4887 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1447,(R (R (R Z6698 u46 46) u64 64) u128 128),Z1447,Z1447⟩,Z2576,Z3651⟩,⟨⟨(R u68 Z581 68),Z5263,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1796,(R (R Z7167 u46 46) u111 111),Z1796,Z1796⟩,(R u120 (R u117 Z2781 117) 120),Z3883⟩,⟨⟨Z899,(R Z5665 u106 106),Z899,Z899⟩,⟨Z1972,(R (R (R Z7753 u30 30) u64 64) u128 128),Z1972,Z1972⟩,(R u124 (R u121 Z2976 121) 124),Z4291⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4768 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u120 Z1218 120),Z6138,(R u120 Z1218 120),(R u120 Z1218 120)⟩,Z2321,Z3446⟩,⟨⟨(R u1 Z398 1),(R Z5110 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R Z6828 u64 64) u128 128),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,(R Z2660 u123 123),Z3729⟩,⟨⟨(R u79 Z639 79),Z5298,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u4 Z1834 4),(R (R (R Z7361 u30 30) u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2844 117),(R (R Z4010 u78 78) u106 106)⟩,⟨⟨Z966,(R Z5723 u43 43),Z966,Z966⟩,⟨Z2013,(R (R (R Z7831 u64 64) u111 111) u128 128),Z2013,Z2013⟩,(R u57 (R u53 Z3122 53) 57),Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4582 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),(R Z5790 u43 43),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2065,Z3228⟩,⟨⟨Z228,(R Z4797 u78 78),Z228,Z228⟩,⟨Z1319,Z6370,Z1319,Z1319⟩,Z2409,Z3531⟩,⟨⟨(R Z490 u106 106),(R (R Z5163 u43 43) u86 86),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1614 32),(R (R (R Z7000 u30 30) u64 64) u128 128),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u53 Z2722 53),Z3787⟩,⟨⟨(R u79 Z742 79),Z5398,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u117 Z1900 117),(R (R Z7561 u46 46) u111 111),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2918 57),(R (R Z4154 u43 43) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4626,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1129,Z5831,Z1129,Z1129⟩,(R Z2157 u46 46),Z3337⟩,⟨⟨(R u79 Z321 79),(R (R Z4862 u78 78) u106 106),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z6550 u30 30),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,(R (R Z2501 u111 111) u128 128),Z3614⟩,⟨⟨(R u4 Z551 4),Z5224,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1723,(R (R Z7081 u64 64) u128 128),Z1723,Z1723⟩,(R u117 Z2747 117),Z3866⟩,⟨⟨(R u1 Z814 1),(R Z5557 u43 43),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1950 u46 46),(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u121 Z2943 121),Z4246⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4730,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1164,(R Z6018 u111 111),Z1164,Z1164⟩,(R u124 Z2274 124),Z3412⟩,⟨⟨(R u68 Z365 68),(R (R Z5064 u43 43) u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1472 u30 30),(R Z6744 u46 46),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2599,Z3677⟩,⟨⟨(R u68 Z589 68),(R Z5269 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1808,(R (R Z7237 u64 64) u128 128),Z1808,Z1808⟩,Z2806,(R (R Z3978 u78 78) u86 86)⟩,⟨⟨Z914,(R Z5675 u43 43),Z914,Z914⟩,⟨Z1976,(R (R Z7759 u30 30) u46 46),Z1976,Z1976⟩,(R u57 Z3010 57),Z4312⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4774 u78 78) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1253 57),(R (R Z6166 u64 64) u128 128),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R Z2342 u111 111),Z3455⟩,⟨⟨(R u65 Z422 65),(R Z5137 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z6847 u30 30) u64 64) u128 128),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,(R (R Z2691 u56 56) u60 60),Z3738⟩,⟨⟨Z645,Z5335,Z645,Z645⟩,⟨(R u68 Z1848 68),(R (R Z7433 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2848 117),(R (R Z4016 u43 43) u78 78)⟩,⟨⟨(R u4 Z978 4),(R (R Z5753 u43 43) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2027 u111 111),(R (R (R Z7847 u64 64) u111 111) u128 128),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u121 (R u117 Z3148 117) 121),(R Z4514 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4590 u43 43),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),(R Z5796 u43 43),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u120 Z2073 120),(R Z3234 u64 64)⟩,⟨⟨Z249,(R Z4821 u78 78),Z249,Z249⟩,⟨Z1336,Z6422,Z1336,Z1336⟩,Z2454,Z3563⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z5172 u86 86),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z7031 u46 46) u111 111),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u53 Z2728 53),Z3803⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z5523 u43 43),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u117 Z1909 117),(R (R (R Z7596 u30 30) u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2922 57),(R Z4166 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4648,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1150,Z5962,Z1150,Z1150⟩,Z2224,Z3352⟩,⟨⟨Z334,(R (R Z4869 u43 43) u78 78),Z334,Z334⟩,⟨Z1394,(R (R (R Z6568 u30 30) u64 64) u128 128),Z1394,Z1394⟩,(R (R Z2505 u111 111) u128 128),Z3619⟩,⟨⟨(R u4 Z560 4),Z5228,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1735,(R (R Z7117 u64 64) u128 128),Z1735,Z1735⟩,Z2753,Z3875⟩,⟨⟨(R u65 Z845 65),Z5567,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1955,(R (R (R Z7696 u30 30) u64 64) u128 128),Z1955,Z1955⟩,(R u57 Z2951 57),Z4270⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4757 u78 78) u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1177,Z6074,Z1177,Z1177⟩,(R u124 Z2285 124),Z3422⟩,⟨⟨(R u68 Z372 68),(R (R Z5079 u43 43) u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1481,(R Z6775 u46 46),Z1481,Z1481⟩,Z2609,Z3690⟩,⟨⟨Z599,(R Z5277 u43 43),Z599,Z599⟩,⟨Z1816,(R (R (R Z7291 u64 64) u111 111) u128 128),Z1816,Z1816⟩,(R u53 Z2820 53),(R Z3983 u78 78)⟩,⟨⟨(R Z941 u27 27),Z5691,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1986,(R (R (R (R Z7767 u30 30) u64 64) u111 111) u128 128),Z1986,Z1986⟩,(R u124 Z3098 124),Z4398⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4778 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1271 121),(R Z6278 u46 46),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2347 u111 111),Z3470⟩,⟨⟨(R u65 Z430 65),(R Z5146 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1562 32),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u120 Z2698 120),Z3757⟩,⟨⟨Z657,Z5371,Z657,Z657⟩,⟨(R u68 Z1857 68),(R (R (R Z7452 u30 30) u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u120 Z2898 120),(R Z4026 u78 78)⟩,⟨⟨(R u4 Z987 4),(R (R Z5760 u43 43) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2031,(R (R Z3180 u30 30) u64 64),Z4526⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4554 u43 43) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1004 68),(R Z5769 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R Z2056 u56 56),Z3203⟩,⟨⟨(R u65 Z208 65),(R Z4787 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1280 121),Z6318,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2396 u78 78) u106 106),Z3496⟩,⟨⟨Z459,(R (R Z5151 u86 86) u106 106),Z459,Z459⟩,⟨(R u79 Z1593 79),(R (R Z6945 u64 64) u128 128),(R u79 Z1593 79),(R u79 Z1593 79)⟩,(R u120 Z2704 120),Z3763⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5381 u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u68 Z1864 68),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u120 Z2908 120),(R Z4048 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4602 u43 43),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),(R Z5805 u43 43),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u121 Z2121 121),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4851 u78 78),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u91 Z1372 91),(R (R Z6490 u64 64) u128 128),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R (R Z2475 u46 46) u64 64),Z3589⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z5186 u86 86),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u65 Z1692 65),(R Z7065 u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2737 117),Z3830⟩,⟨⟨Z758,(R Z5543 u106 106),Z758,Z758⟩,⟨Z1919,(R (R Z7659 u64 64) u128 128),Z1919,Z1919⟩,(R u121 Z2932 121),(R Z4188 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4672,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1156,Z5982,Z1156,Z1156⟩,(R (R Z2241 u111 111) u123 123),Z3375⟩,⟨⟨(R u4 Z345 4),(R Z4876 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u124 (R u91 Z1430 91) 124),(R Z6674 u46 46),(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,(R u121 (R u117 Z2544 117) 121),Z3642⟩,⟨⟨(R u68 Z574 68),Z5257,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1765,(R (R (R Z7136 u30 30) u64 64) u128 128),Z1765,Z1765⟩,(R u53 Z2762 53),Z3880⟩,⟨⟨Z882,Z5661,Z882,Z882⟩,⟨Z1966,(R (R Z7744 u30 30) u46 46),Z1966,Z1966⟩,(R u57 Z2956 57),Z4282⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4762 u78 78) u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1182,Z6110,Z1182,Z1182⟩,(R Z2318 u46 46),Z3430⟩,⟨⟨Z387,(R Z5087 u86 86),Z387,Z387⟩,⟨Z1498,(R Z6790 u111 111),Z1498,Z1498⟩,Z2645,Z3713⟩,⟨⟨(R Z621 u15 15),Z5291,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u4 Z1828 4),(R (R Z7342 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u120 (R u117 Z2835 117) 120),(R Z4002 u78 78)⟩,⟨⟨(R u91 Z954 91),(R Z5718 u43 43),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2007,(R (R (R Z7795 u64 64) u111 111) u128 128),Z2007,Z2007⟩,(R (R u124 (R Z3103 u123 123) 124) u128 128),Z4420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4564 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1012 68),(R Z5782 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2061,(R Z3207 u128 128)⟩,⟨⟨(R u65 Z218 65),(R Z4791 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1311 u30 30),Z6342,(R Z1311 u30 30),(R Z1311 u30 30)⟩,(R (R Z2400 u78 78) u106 106),Z3505⟩,⟨⟨Z466,(R (R Z5158 u43 43) u86 86),Z466,Z466⟩,⟨(R u91 (R u79 Z1598 79) 91),(R (R Z6991 u64 64) u128 128),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,(R u124 (R u120 Z2709 120) 124),Z3782⟩,⟨⟨(R u79 Z736 79),(R Z5388 u43 43),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u53 Z1885 53),(R (R Z7538 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2914 57),(R Z4142 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4618 u43 43),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1098 u30 30),(R Z5816 u43 43),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u121 Z2128 121),Z3327⟩,⟨⟨(R Z303 u15 15),(R (R (R Z4859 u43 43) u78 78) u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u91 Z1381 91),(R Z6534 u30 30),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2493,Z3595⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z5201,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u65 Z1703 65),Z7073,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2742 117),Z3841⟩,⟨⟨(R u79 Z793 79),(R Z5552 u43 43),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1945 u46 46),(R (R Z7677 u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z2940 121),(R Z4218 u43 43)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4692,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1161,Z6002,Z1161,Z1161⟩,(R (R Z2267 u43 43) u60 60),Z3385⟩,⟨⟨(R u4 Z352 4),(R Z4888 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1469 u30 30),(R (R (R Z6706 u64 64) u111 111) u128 128),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2581,Z3671⟩,⟨⟨(R u68 Z583 68),Z5266,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1802,(R (R (R Z7169 u46 46) u64 64) u128 128),Z1802,Z1802⟩,(R u120 (R u117 Z2782 117) 120),Z3884⟩,⟨⟨Z905,(R Z5671 u106 106),Z905,Z905⟩,⟨Z1973,(R (R Z7755 u30 30) u46 46),Z1973,Z1973⟩,(R u121 Z2977 121),Z4294⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4770 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z6154 u46 46),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,Z2326,Z3451⟩,⟨⟨(R u65 Z415 65),(R (R Z5129 u43 43) u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z6838 u64 64) u128 128),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,(R Z2661 u123 123),Z3733⟩,⟨⟨(R u79 Z640 79),Z5302,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u4 Z1836 4),(R (R Z7392 u46 46) u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2845 117),(R (R Z4011 u78 78) u106 106)⟩,⟨⟨Z970,(R Z5724 u43 43),Z970,Z970⟩,⟨Z2016,(R (R Z7836 u64 64) u128 128),Z2016,Z2016⟩,(R u57 (R u53 Z3123 53) 57),Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4585 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z5791 u43 43),Z1023,Z1023⟩,(R u120 Z2066 120),Z3230⟩,⟨⟨Z236,(R Z4798 u78 78),Z236,Z236⟩,⟨Z1325,Z6378,Z1325,Z1325⟩,Z2415,Z3534⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5164 u43 43) u86 86),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u32 Z1623 32),(R (R Z7015 u64 64) u128 128),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u53 Z2724 53),Z3789⟩,⟨⟨(R u79 Z743 79),Z5402,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u117 Z1903 117),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2919 57),(R (R Z4156 u43 43) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4628,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1135,Z5842,Z1135,Z1135⟩,(R Z2159 u46 46),Z3339⟩,⟨⟨(R u79 Z322 79),(R (R Z4863 u78 78) u106 106),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z6554 u30 30) u46 46),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,(R Z2502 u111 111),Z3615⟩,⟨⟨(R u4 Z554 4),(R Z5225 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1726,(R Z7085 u30 30),Z1726,Z1726⟩,(R u117 Z2748 117),Z3868⟩,⟨⟨(R u1 Z817 1),(R Z5558 u43 43),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1951,(R (R (R Z7686 u64 64) u111 111) u128 128),Z1951,Z1951⟩,(R u121 Z2944 121),Z4250⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4751 u78 78) u86 86),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1165,Z6022,Z1165,Z1165⟩,Z2275,Z3413⟩,⟨⟨(R u68 Z366 68),(R Z5067 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1473,(R Z6745 u111 111),Z1473,Z1473⟩,Z2602,Z3684⟩,⟨⟨(R u68 Z590 68),(R Z5270 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1813,(R (R Z7253 u30 30) u46 46),Z1813,Z1813⟩,(R u53 Z2817 53),(R (R Z3980 u78 78) u86 86)⟩,⟨⟨(R Z916 u86 86),(R Z5678 u43 43),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1977,(R (R (R Z7762 u30 30) u64 64) u128 128),Z1977,Z1977⟩,(R u124 Z3092 124),(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4775 u43 43) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z6218 u46 46),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R Z2344 u111 111),Z3456⟩,⟨⟨(R u65 Z424 65),(R (R Z5139 u43 43) u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R (R Z6862 u64 64) u128 128),Z1553,Z1553⟩,(R u120 Z2693 120),Z3739⟩,⟨⟨(R Z650 u78 78),Z5362,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u68 Z1851 68),(R (R Z7443 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u120 Z2892 120),(R Z4020 u78 78)⟩,⟨⟨(R u4 Z980 4),(R (R Z5754 u43 43) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2028 u111 111),(R (R Z7849 u46 46) u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u121 (R u117 Z3149 117) 121),(R Z4518 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4592 u43 43),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),(R Z5797 u43 43),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u120 Z2076 120),(R Z3235 u64 64)⟩,⟨⟨Z250,(R (R Z4840 u43 43) u78 78),Z250,Z250⟩,⟨Z1337,(R Z6434 u46 46),Z1337,Z1337⟩,Z2459,Z3566⟩,⟨⟨(R (R Z515 u15 15) u43 43),(R Z5176 u86 86),(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z7036 u64 64) u128 128),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,(R u53 Z2729 53),Z3806⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z5527,(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u117 Z1911 117),(R (R Z7627 u46 46) u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2926 57),(R Z4168 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4650,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1151,Z5966,Z1151,Z1151⟩,(R (R Z2236 u111 111) u123 123),Z3353⟩,⟨⟨(R u4 Z335 4),(R (R Z4870 u43 43) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1418 u27 27) u60 60),(R (R Z6626 u64 64) u128 128),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,(R Z2506 u128 128),Z3620⟩,⟨⟨(R u4 Z561 4),Z5230,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1760 u106 106),(R (R Z7127 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2758 53),Z3876⟩,⟨⟨(R u65 Z854 65),Z5572,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1961,(R (R Z7704 u64 64) u128 128),Z1961,Z1961⟩,(R u57 Z2952 57),(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4758 u78 78) u86 86) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1178,Z6078,Z1178,Z1178⟩,(R u124 Z2287 124),Z3424⟩,⟨⟨(R u68 Z373 68),(R Z5080 u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1487,(R Z6776 u111 111),Z1487,Z1487⟩,Z2611,Z3691⟩,⟨⟨Z609,(R Z5278 u43 43),Z609,Z609⟩,⟨Z1818,(R Z7297 u30 30),Z1818,Z1818⟩,(R u53 Z2821 53),(R Z3984 u78 78)⟩,⟨⟨(R Z942 u27 27),(R (R Z5708 u43 43) u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1995,(R (R (R Z7768 u30 30) u64 64) u128 128),Z1995,Z1995⟩,(R (R u124 (R Z3099 u123 123) 124) u128 128),Z4402⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4779 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z6290 u64 64) u128 128),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2376,Z3471⟩,⟨⟨(R u65 Z431 65),(R Z5147 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1568,(R (R (R Z6882 u64 64) u111 111) u128 128),Z1568,Z1568⟩,(R u120 Z2699 120),Z3758⟩,⟨⟨Z663,Z5372,Z663,Z663⟩,⟨(R u68 Z1859 68),(R (R Z7460 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u120 Z2901 120),(R Z4032 u78 78)⟩,⟨⟨(R u4 Z989 4),(R Z5761 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2032,(R (R (R Z3181 u30 30) u46 46) u64 64),Z4530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4556 u43 43) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1006 68),(R Z5772 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2058,Z3204⟩,⟨⟨(R u65 Z212 65),(R Z4788 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1288,Z6330,Z1288,Z1288⟩,(R (R Z2397 u78 78) u106 106),Z3498⟩,⟨⟨Z461,(R (R Z5152 u86 86) u106 106),Z461,Z461⟩,⟨Z1594,(R (R Z6958 u64 64) u128 128),Z1594,Z1594⟩,(R u120 Z2705 120),Z3775⟩,⟨⟨(R u79 Z732 79),(R Z5382 u43 43),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1871,(R (R (R Z7487 u64 64) u111 111) u128 128),Z1871,Z1871⟩,(R (R u120 Z2909 120) u128 128),(R Z4122 u86 86)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4604 u43 43),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R Z5806 u43 43),Z1082,Z1082⟩,(R u121 Z2123 121),(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4852 u78 78),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u91 Z1373 91),(R (R Z6491 u64 64) u128 128),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R (R Z2477 u46 46) u64 64),Z3591⟩,⟨⟨(R u79 Z526 79),Z5197,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u65 Z1694 65),(R (R Z7067 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2738 117),Z3833⟩,⟨⟨(R u32 Z774 32),(R Z5544 u106 106),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1924,Z7662,Z1924,Z1924⟩,(R u121 Z2933 121),Z4190⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4674,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1157,(R Z5990 u30 30),Z1157,Z1157⟩,Z2242,Z3376⟩,⟨⟨(R u4 Z346 4),(R Z4882 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u124 Z1435 124),(R (R Z6686 u64 64) u128 128),(R u124 Z1435 124),(R u124 Z1435 124)⟩,(R u121 (R u117 Z2550 117) 121),Z3644⟩,⟨⟨(R u68 Z577 68),(R Z5259 u43 43),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1787 u43 43),(R (R Z7144 u64 64) u128 128),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u53 Z2763 53),Z3881⟩,⟨⟨Z885,Z5662,Z885,Z885⟩,⟨Z1968,(R (R (R Z7747 u30 30) u64 64) u128 128),Z1968,Z1968⟩,(R u124 (R u121 Z2973 121) 124),Z4286⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4763 u78 78) u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u32 Z1184 32),Z6114,(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R Z2319 u46 46),Z3441⟩,⟨⟨(R u1 Z389 1),(R (R Z5106 u43 43) u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1499,(R (R Z6792 u64 64) u128 128),Z1499,Z1499⟩,Z2649,Z3725⟩,⟨⟨(R u79 Z637 79),Z5296,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u4 Z1831 4),(R (R Z7352 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u120 (R u117 Z2836 117) 120),(R Z4004 u78 78)⟩,⟨⟨(R u91 Z958 91),(R Z5719 u43 43),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2009,(R (R Z7796 u64 64) u128 128),Z2009,Z2009⟩,(R u57 (R u53 Z3110 53) 57),(R Z4474 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4566 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),(R Z5788 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u120 Z2062 120),Z3209⟩,⟨⟨(R u65 Z219 65),(R Z4793 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1313 u30 30),(R (R Z6346 u64 64) u128 128),(R Z1313 u30 30),(R Z1313 u30 30)⟩,Z2403,Z3527⟩,⟨⟨(R Z487 u78 78),(R (R Z5159 u43 43) u86 86),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1611 32),(R (R Z6997 u30 30) u46 46),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u124 (R u120 Z2710 120) 124),Z3784⟩,⟨⟨(R u79 Z737 79),(R Z5389 u43 43),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u53 Z1888 53),(R (R Z7545 u64 64) u128 128),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u57 Z2916 57),(R Z4146 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4620 u43 43),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1100 u30 30),Z5822,(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R Z2131 u106 106),Z3331⟩,⟨⟨(R Z306 u15 15),(R (R Z4860 u78 78) u106 106),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u91 Z1384 91),(R Z6538 u30 30),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2495,Z3596⟩,⟨⟨Z546,Z5203,Z546,Z546⟩,⟨Z1706,(R Z7078 u46 46),Z1706,Z1706⟩,(R u117 Z2744 117),Z3854⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5553 u43 43),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1948 u46 46),(R (R Z7681 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z2941 121),(R Z4220 u43 43)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4702,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1162,Z6006,Z1162,Z1162⟩,(R Z2268 u60 60),Z3386⟩,⟨⟨(R u4 Z353 4),(R Z4893 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1470 u30 30),(R (R Z6710 u64 64) u128 128),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2582,Z3674⟩,⟨⟨(R u68 Z586 68),Z5267,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1803,(R (R (R Z7171 u64 64) u111 111) u128 128),Z1803,Z1803⟩,(R u117 Z2784 117),Z3885⟩,⟨⟨(R Z911 u86 86),(R Z5672 u43 43),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1974,(R (R Z7756 u30 30) u111 111),Z1974,Z1974⟩,(R u121 Z2979 121),Z4306⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4772 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1242 57),(R Z6158 u111 111),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2328,Z3452⟩,⟨⟨(R u65 Z418 65),(R Z5131 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z6844 u30 30) u46 46),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R Z2665 u123 123),Z3735⟩,⟨⟨(R u79 Z641 79),Z5305,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u4 Z1837 4),(R (R Z7410 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2846 117),(R (R Z4012 u78 78) u106 106)⟩,⟨⟨(R u4 Z973 4),Z5731,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2024 u111 111),(R (R (R Z7841 u64 64) u111 111) u128 128),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u121 (R u117 Z3136 117) 121),Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4586 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1027 53),(R Z5794 u43 43),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u120 Z2070 120),(R Z3232 u64 64)⟩,⟨⟨Z242,(R (R Z4817 u43 43) u78 78),Z242,Z242⟩,⟨Z1326,(R Z6386 u46 46),Z1326,Z1326⟩,(R (R Z2423 u15 15) u43 43),Z3536⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5166 u86 86),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z7021 u64 64) u128 128),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,(R u53 Z2725 53),Z3800⟩,⟨⟨(R u79 Z745 79),Z5407,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u117 Z1905 117),(R (R Z7577 u64 64) u128 128),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2920 57),(R Z4158 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4642,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1137,Z5954,Z1137,Z1137⟩,(R Z2161 u46 46),Z3341⟩,⟨⟨(R u79 Z327 79),(R (R Z4867 u78 78) u106 106),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z6556 u30 30) u46 46),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,(R (R Z2503 u111 111) u128 128),Z3617⟩,⟨⟨(R u4 Z555 4),(R Z5226 u43 43),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1729,(R (R Z7094 u64 64) u128 128),Z1729,Z1729⟩,(R u117 Z2751 117),Z3873⟩,⟨⟨(R u65 Z840 65),Z5561,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1952,(R (R Z7687 u64 64) u128 128),Z1952,Z1952⟩,(R (R u121 Z2945 121) u123 123),Z4258⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4754 u78 78) u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1167,(R (R Z6026 u64 64) u128 128),Z1167,Z1167⟩,(R u124 Z2276 124),Z3415⟩,⟨⟨(R u68 Z367 68),(R Z5072 u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1476,(R (R Z6747 u64 64) u128 128),Z1476,Z1476⟩,Z2607,Z3686⟩,⟨⟨(R u68 Z592 68),(R Z5272 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1814,(R (R (R Z7256 u30 30) u64 64) u128 128),Z1814,Z1814⟩,(R u53 Z2818 53),(R Z3981 u78 78)⟩,⟨⟨Z917,(R Z5679 u43 43),Z917,Z917⟩,⟨Z1982,(R (R (R Z7763 u30 30) u46 46) u111 111),Z1982,Z1982⟩,(R u124 Z3093 124),(R Z4386 u43 43)⟩⟩,⟨⟨⟨Z175,(R Z4776 u78 78),Z175,Z175⟩,⟨(R u121 Z1268 121),Z6234,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2345 u111 111),Z3458⟩,⟨⟨(R u65 Z427 65),(R Z5142 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1555 32),(R (R Z6877 u64 64) u128 128),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u124 Z2694 124),Z3741⟩,⟨⟨Z653,(R Z5364 u43 43),Z653,Z653⟩,⟨(R u68 Z1853 68),(R (R Z7449 u30 30) u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u120 Z2895 120),(R Z4023 u78 78)⟩,⟨⟨(R u4 Z984 4),(R (R Z5756 u43 43) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2029 u111 111),(R (R (R Z7852 u64 64) u111 111) u128 128),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3158,(R Z4520 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4594 u43 43),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R Z5800 u43 43),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2078,Z3237⟩,⟨⟨Z251,(R Z4843 u78 78),Z251,Z251⟩,⟨Z1338,Z6470,Z1338,Z1338⟩,Z2461,Z3568⟩,⟨⟨(R (R (R Z518 u15 15) u27 27) u43 43),(R Z5177 u86 86),(R (R (R Z518 u15 15) u27 27) u43 43),(R (R (R Z518 u15 15) u27 27) u43 43)⟩,⟨Z1659,(R (R Z7052 u64 64) u128 128),Z1659,Z1659⟩,(R u53 Z2732 53),Z3808⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R Z5533 u43 43),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R u117 Z1913 117),(R (R (R Z7631 u64 64) u111 111) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2927 57),(R Z4170 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4652,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1152,Z5970,Z1152,Z1152⟩,(R (R Z2238 u111 111) u123 123),Z3355⟩,⟨⟨(R u4 Z339 4),(R (R Z4871 u43 43) u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1423 91),(R Z6638 u46 46),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u57 (R u53 Z2512 53) 57),Z3633⟩,⟨⟨(R u4 Z563 4),Z5233,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1761,(R Z7128 u30 30),Z1761,Z1761⟩,(R u53 Z2759 53),Z3877⟩,⟨⟨Z859,Z5579,Z859,Z859⟩,⟨Z1963,(R (R (R Z7729 u46 46) u64 64) u128 128),Z1963,Z1963⟩,(R u57 Z2953 57),(R Z4275 u106 106)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4759 u43 43) u78 78) u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1179,(R (R Z6098 u64 64) u128 128),Z1179,Z1179⟩,(R Z2290 u106 106),Z3425⟩,⟨⟨(R u68 Z377 68),(R Z5081 u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1495,(R (R Z6778 u64 64) u128 128),Z1495,Z1495⟩,Z2623,Z3692⟩,⟨⟨Z618,(R Z5280 u43 43),Z618,Z618⟩,⟨(R u4 Z1822 4),(R Z7303 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2822 53),(R Z3986 u78 78)⟩,⟨⟨(R u91 Z945 91),(R Z5710 u106 106),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1998,(R (R Z7775 u64 64) u128 128),Z1998,Z1998⟩,(R (R u124 (R Z3100 u123 123) 124) u128 128),Z4404⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4782 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6294,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2377,Z3472⟩,⟨⟨Z436,(R (R (R Z5148 u43 43) u86 86) u106 106),Z436,Z436⟩,⟨(R u91 Z1590 91),(R (R Z6883 u64 64) u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u124 Z2700 124),Z3759⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5373 u43 43) u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u68 Z1860 68),(R (R Z7478 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u120 Z2904 120),(R Z4042 u78 78)⟩,⟨⟨(R u4 Z990 4),(R Z5763 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2052,(R (R (R Z3182 u30 30) u46 46) u64 64),Z4546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4558 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1008 68),(R Z5773 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u120 Z2059 120),(R Z3205 u128 128)⟩,⟨⟨(R u65 Z213 65),(R (R Z4789 u78 78) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1302,(R Z6334 u46 46),Z1302,Z1302⟩,(R Z2398 u78 78),Z3501⟩,⟨⟨Z462,(R (R Z5156 u86 86) u106 106),Z462,Z462⟩,⟨(R u91 (R u79 Z1596 79) 91),(R (R Z6970 u64 64) u128 128),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,(R u124 Z2706 124),Z3778⟩,⟨⟨(R u79 Z733 79),(R Z5383 u43 43),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u53 Z1874 53),(R (R Z7511 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R (R u120 Z2910 120) u128 128),(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4614 u43 43),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R Z5809 u43 43),Z1088,Z1088⟩,(R u121 Z2125 121),Z3318⟩,⟨⟨Z281,(R Z4854 u78 78),Z281,Z281⟩,⟨(R u91 Z1375 91),(R (R Z6492 u64 64) u128 128),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R (R Z2478 u46 46) u64 64),Z3593⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z5199 u43 43),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u65 Z1698 65),Z7068,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2740 117),Z3835⟩,⟨⟨(R Z780 u15 15),(R Z5546 u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1931,(R (R Z7666 u64 64) u128 128),Z1931,Z1931⟩,(R u121 Z2934 121),Z4198⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4686,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1158,Z5994,Z1158,Z1158⟩,Z2253,Z3382⟩,⟨⟨(R u4 Z347 4),(R Z4884 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u124 Z1436 124),(R (R Z6690 u46 46) u111 111),(R u124 Z1436 124),(R u124 Z1436 124)⟩,(R u121 (R u117 Z2551 117) 121),Z3647⟩,⟨⟨(R u68 Z580 68),Z5261,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1789 u43 43),(R (R Z7151 u64 64) u128 128),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u120 (R u117 Z2780 117) 120),Z3882⟩,⟨⟨Z888,(R (R Z5663 u43 43) u106 106),Z888,Z888⟩,⟨Z1971,(R (R Z7751 u30 30) u111 111),Z1971,Z1971⟩,(R u124 (R u121 Z2974 121) 124),Z4290⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4767 u78 78) u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u120 Z1215 120),(R Z6130 u30 30),(R u120 Z1215 120),(R u120 Z1215 120)⟩,(R Z2320 u46 46),Z3445⟩,⟨⟨(R u1 Z392 1),(R Z5109 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1533,(R (R Z6805 u64 64) u128 128),Z1533,Z1533⟩,Z2658,Z3727⟩,⟨⟨(R u79 Z638 79),Z5297,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u4 Z1833 4),(R (R Z7358 u30 30) u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2843 117),(R Z4008 u78 78)⟩,⟨⟨(R u91 Z961 91),(R Z5720 u43 43),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2010,(R (R (R Z7816 u64 64) u111 111) u128 128),Z2010,Z2010⟩,(R u57 (R u53 Z3116 53) 57),(R Z4478 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4570 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1015 68),(R Z5789 u43 43),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u120 Z2064 120),Z3211⟩,⟨⟨Z225,(R Z4794 u78 78),Z225,Z225⟩,⟨Z1315,(R Z6362 u30 30),Z1315,Z1315⟩,Z2404,Z3530⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5160 u43 43) u86 86),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u32 Z1612 32),(R (R Z6998 u30 30) u111 111),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u53 Z2721 53),Z3786⟩,⟨⟨(R u79 Z739 79),Z5396,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u53 Z1891 53),(R (R Z7560 u64 64) u128 128),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z2917 57),(R (R Z4150 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4622,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1101 u30 30),Z5827,(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2151,Z3333⟩,⟨⟨(R u79 Z316 79),(R (R Z4861 u78 78) u106 106),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z6546 u30 30),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,Z2498,Z3613⟩,⟨⟨(R u4 Z548 4),Z5207,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1712,(R Z7079 u111 111),Z1712,Z1712⟩,(R u117 Z2745 117),Z3861⟩,⟨⟨Z811,(R Z5554 u43 43),Z811,Z811⟩,⟨(R Z1949 u46 46),(R (R Z7682 u46 46) u111 111),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z2942 121),Z4230⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4704,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1163,(R Z6014 u46 46),Z1163,Z1163⟩,Z2273,Z3390⟩,⟨⟨(R u68 Z361 68),(R Z4903 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1471 u30 30),(R Z6738 u30 30),(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2585,Z3675⟩,⟨⟨(R u68 Z587 68),(R (R Z5268 u43 43) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1805,(R (R Z7201 u64 64) u128 128),Z1805,Z1805⟩,(R u117 Z2787 117),Z3886⟩,⟨⟨(R Z913 u86 86),(R Z5673 u43 43),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1975,(R (R (R Z7758 u30 30) u64 64) u128 128),Z1975,Z1975⟩,(R u121 Z2981 121),Z4310⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4773 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1245 57),Z6162,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2330,Z3454⟩,⟨⟨(R u65 Z421 65),(R Z5132 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R Z6845 u30 30) u111 111),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,Z2666,Z3737⟩,⟨⟨Z644,(R Z5331 u43 43),Z644,Z644⟩,⟨(R u4 Z1838 4),(R (R Z7422 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2847 117),(R (R Z4014 u43 43) u78 78)⟩,⟨⟨(R u4 Z976 4),Z5745,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2026,(R (R Z7843 u46 46) u111 111),Z2026,Z2026⟩,(R u121 (R u117 Z3142 117) 121),Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4587 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),(R Z5795 u43 43),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u120 Z2072 120),(R Z3233 u64 64)⟩,⟨⟨Z248,(R Z4819 u78 78),Z248,Z248⟩,⟨Z1331,(R (R Z6398 u64 64) u128 128),Z1331,Z1331⟩,(R (R Z2426 u15 15) u43 43),Z3540⟩,⟨⟨Z493,(R Z5171 u86 86),Z493,Z493⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z7030 u64 64) u128 128),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,(R u53 Z2726 53),Z3801⟩,⟨⟨(R u79 Z748 79),Z5417,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u117 Z1907 117),(R (R Z7587 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2921 57),(R Z4162 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4646,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1146,Z5958,Z1146,Z1146⟩,Z2217,Z3351⟩,⟨⟨Z330,(R (R Z4868 u43 43) u78 78),Z330,Z330⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R (R Z6566 u30 30) u64 64) u128 128),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,(R (R Z2504 u111 111) u128 128),Z3618⟩,⟨⟨(R u4 Z557 4),Z5227,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1734,Z7109,Z1734,Z1734⟩,(R u117 Z2752 117),Z3874⟩,⟨⟨(R u65 Z843 65),Z5564,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1954,(R (R Z7693 u30 30) u46 46),Z1954,Z1954⟩,Z2946,Z4266⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4756 u78 78) u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1176,Z6054,Z1176,Z1176⟩,(R u124 Z2278 124),Z3417⟩,⟨⟨(R u68 Z371 68),(R Z5077 u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1479,(R Z6769 u30 30),Z1479,Z1479⟩,Z2608,Z3689⟩,⟨⟨Z595,(R Z5276 u106 106),Z595,Z595⟩,⟨Z1815,(R (R Z7287 u46 46) u111 111),Z1815,Z1815⟩,(R u53 Z2819 53),(R Z3982 u78 78)⟩,⟨⟨(R Z938 u27 27),Z5686,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1984,(R (R (R (R Z7765 u30 30) u46 46) u64 64) u128 128),Z1984,Z1984⟩,(R u124 Z3094 124),(R Z4388 u43 43)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4777 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1270 121),(R Z6254 u30 30),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2346,Z3469⟩,⟨⟨(R u65 Z428 65),(R Z5143 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1557 32),(R (R Z6878 u46 46) u111 111),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u124 (R u120 Z2697 120) 124),Z3756⟩,⟨⟨Z654,Z5368,Z654,Z654⟩,⟨(R u68 Z1854 68),(R (R Z7450 u30 30) u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u120 Z2897 120),(R Z4024 u78 78)⟩,⟨⟨(R u4 Z986 4),(R (R Z5759 u43 43) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2030,(R (R Z3179 u46 46) u64 64),Z4522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4596 u43 43),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1065 117),(R Z5801 u43 43),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2083,(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4848 u78 78),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u91 Z1368 91),(R Z6478 u46 46),(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2463,Z3581⟩,⟨⟨(R (R (R Z519 u15 15) u27 27) u43 43),(R Z5181 u86 86),(R (R (R Z519 u15 15) u27 27) u43 43),(R (R (R Z519 u15 15) u27 27) u43 43)⟩,⟨(R u1 Z1663 1),(R Z7058 u30 30),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2735 53),Z3809⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z5537,(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u117 Z1914 117),(R (R Z7642 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2928 57),(R Z4182 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4666,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1153,Z5974,Z1153,Z1153⟩,(R Z2239 u123 123),Z3359⟩,⟨⟨(R u4 Z340 4),(R (R Z4874 u43 43) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u124 (R u91 Z1424 91) 124),(R Z6658 u46 46),(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,(R u57 (R u53 Z2518 53) 57),Z3635⟩,⟨⟨(R u4 Z564 4),Z5234,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1762 u106 106),(R (R Z7133 u30 30) u46 46),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2760 53),Z3878⟩,⟨⟨Z864,Z5580,Z864,Z864⟩,⟨Z1964,(R (R (R Z7731 u64 64) u111 111) u128 128),Z1964,Z1964⟩,(R u57 Z2954 57),(R Z4278 u43 43)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4760 u78 78) u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1180,(R (R Z6100 u64 64) u128 128),Z1180,Z1180⟩,Z2295,Z3427⟩,⟨⟨(R u68 Z378 68),(R Z5082 u86 86),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1496,(R Z6783 u30 30),Z1496,Z1496⟩,Z2634,Z3696⟩,⟨⟨Z619,(R Z5283 u43 43),Z619,Z619⟩,⟨(R u4 Z1825 4),(R Z7304 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u120 (R u117 Z2833 117) 120),(R Z3988 u78 78)⟩,⟨⟨(R u91 Z948 91),(R Z5716 u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z2001,(R (R Z7791 u46 46) u111 111),Z2001,Z2001⟩,(R (R u124 (R Z3101 u123 123) 124) u128 128),Z4414⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4783 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6302,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2382,Z3475⟩,⟨⟨Z440,(R (R Z5149 u86 86) u106 106),Z440,Z440⟩,⟨(R u91 (R u79 Z1591 79) 91),(R (R Z6900 u64 64) u128 128),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,(R u124 Z2701 124),Z3761⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5375 u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u68 Z1862 68),(R (R Z7482 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R (R u120 Z2906 120) u128 128),(R Z4044 u78 78)⟩,⟨⟨(R u68 Z999 68),(R Z5767 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,(R Z2053 u56 56),(R (R Z3183 u30 30) u46 46),Z4548⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22312 ok22312)
