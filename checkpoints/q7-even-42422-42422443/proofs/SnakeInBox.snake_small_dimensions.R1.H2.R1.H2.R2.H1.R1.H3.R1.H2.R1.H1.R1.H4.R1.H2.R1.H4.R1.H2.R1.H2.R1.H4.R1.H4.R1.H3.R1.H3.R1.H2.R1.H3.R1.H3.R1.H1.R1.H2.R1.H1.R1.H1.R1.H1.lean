import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s17635 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 81373390077966) (lf 155659) (lf 155659)) (node (lf 12550824099) (lf 8191345275000580702288) (lf 12550824099) (lf 12550824099)) (lf 130307497435301) (lf 3375445)) (node (node (lf 1812111379) (lf 90169885884436) (lf 1812111379) (lf 1812111379)) (lf 8523341883) (lf 7315693613) (lf 98967589650476)) (node (node (lf 120957017735316) (lf 7231844337501482516506) (lf 120957017735316) (lf 120957017735316)) (lf 5436399631) (lf 1024117) (lf 126456320278586)) (node (node (lf 7046766629) (lf 101166210285606) (lf 7046766629) (lf 7046766629)) (lf 12691900403601495359512) (lf 1139548161054703836) (lf 16845635616))) (node (node (node (lf 1384601) (lf 7231817309306648477710) (lf 1384601) (lf 1384601)) (lf 101716973740181) (lf 1908841) (lf 3490139)) (node (node (lf 204823) (lf 122055723565076) (lf 204823) (lf 204823)) (lf 14161584323) (lf 16175194343) (lf 138550008840236)) (node (node (lf 6375563287) (lf 8560145018799807512602) (lf 6375563287) (lf 6375563287)) (lf 745555) (lf 8523800679) (lf 9371972930014716657754)) (node (node (lf 3020251171) (lf 118759067680816) (lf 3020251171) (lf 3020251171)) (lf 122610379350219) (lf 3416479) (lf 1859644))) (node (node (node (lf 1155085) (lf 7674593210272011567118) (lf 1155085) (lf 1155085)) (lf 11437512784544570687526) (lf 9150666052579048063176) (lf 3391851)) (node (node (lf 3825475609) (lf 7674566193072293806102) (lf 3825475609) (lf 3825475609)) (lf 1035945575462789314) (lf 1085498367919587536) (lf 136354072559706)) (node (node (lf 11476983971) (lf 999887084515196960) (lf 11476983971) (lf 11476983971)) (lf 5973254165) (lf 13872496543863466033208) (lf 1022438071088152588)) (node (node (lf 97318390292621) (lf 972881979022753852) (lf 97318390292621) (lf 97318390292621)) (lf 1826911) (lf 3277089) (lf 1022438076188426328))) (node (node (node (lf 5435957261) (lf 7674737325460087685134) (lf 5435957261) (lf 5435957261)) (lf 94905178115550791936065562) (lf 1941675) (lf 3424633)) (node (node (lf 14698111123) (lf 7969849206241004863510) (lf 14698111123) (lf 14698111123)) (lf 14027399365) (lf 2007251) (lf 139654889193596)) (node (node (lf 1026919682631049378) (lf 96768029491236) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 122610110881943) (lf 1007707) (lf 1022438071625023508)) (node (node (lf 11216124826914660876304) (lf 15570108476) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 17047478486) (lf 3391803) (lf 8191093036038052151308)))) (node (node (node (node (lf 1335435) (lf 675618013457858574) (lf 1335435) (lf 1335435)) (node (lf 31339638579237) (lf 122060286967896) (lf 31339638579237) (lf 31339638579237)) (lf 9003074083391570215076) (lf 3359063)) (node (node (lf 14161191059) (lf 8117396136133673811988) (lf 14161191059) (lf 14161191059)) (lf 12819308721) (lf 16175177957) (lf 138550008840236)) (node (node (lf 2214813719) (lf 90170288537626) (lf 2214813719) (lf 2214813719)) (lf 1504262754990161990) (lf 958517) (lf 8855464078357723643962)) (node (node (lf 11342766245) (lf 114360350015526) (lf 11342766245) (lf 11342766245)) (lf 119311374549144) (lf 14093884496544902398014) (lf 15235055652))) (node (node (node (lf 1138699) (lf 8191048001141289992206) (lf 1138699) (lf 1138699)) (lf 134702591025301) (lf 66528037642341) (lf 3375461)) (node (node (lf 117657945956498) (lf 693636810013884438) (lf 117657945956498) (lf 117657945956498)) (lf 1613893) (lf 1974385) (lf 131953475846196)) (node (node (lf 4228046863) (lf 114359544709146) (lf 4228046863) (lf 4228046863)) (lf 14698602707) (lf 974951) (lf 138553766936676)) (node (node (lf 12550758563) (lf 990893079265771576) (lf 12550758563) (lf 12550758563)) (lf 9224371956933029675210) (lf 3227913) (lf 1022435875420307518))) (node (node (node (lf 94567664820362) (lf 96766553096206) (lf 94567664820362) (lf 94567664820362)) (lf 11511308765289616048152) (lf 9150666052578913616040) (lf 3408241)) (node (node (lf 10805780631) (lf 90170020102166) (lf 10805780631) (lf 10805780631)) (lf 5436416071) (lf 1085498367650955440) (lf 2031736)) (node (node (lf 55528894308389) (lf 104464342564896) (lf 55528894308389) (lf 55528894308389)) (lf 1761367) (lf 136905775325369) (lf 1022401787338113038)) (node (node (lf 130304007577741) (lf 12751192124) (lf 130304007577741) (lf 130304007577741)) (lf 8523604059) (lf 3457325) (lf 14764761180))) (node (node (node (lf 9731956877) (lf 114358739402766) (lf 9731956877) (lf 9731956877)) (lf 1126004372998078618) (lf 1958059) (lf 3375485)) (node (node (lf 981886983751221386) (lf 107762206408726) (lf 981886983751221386) (lf 981886983751221386)) (lf 15638077641) (lf 2023635) (lf 117659824472116)) (node (node (lf 11275657378) (lf 882795691481989156) (lf 11275657378) (lf 11275657378)) (lf 122609976631447) (lf 2056411) (lf 1022405086409916438)) (node (node (lf 16174686381) (lf 8560262132181328658494) (lf 16174686381) (lf 16174686381)) (lf 1876195) (lf 3522875) (lf 96766418878476)))) (node (node (node (node (lf 1597603) (lf 7969669057857863204878) (lf 1597603) (lf 1597603)) (lf 33538930286629) (lf 108203214782563297027211302) (lf 3490135)) (node (node (lf 12013756563) (lf 9932603412) (lf 12013756563) (lf 12013756563)) (lf 104465954111648) (lf 15906676909) (lf 102266124582956)) (node (node (lf 2214780943) (lf 101165404979226) (lf 2214780943) (lf 2214780943)) (lf 16107839688) (lf 16980549861) (lf 131955757547606)) (node (node (lf 11879653541) (lf 127554489745446) (lf 11879653541) (lf 11879653541)) (lf 136354006106264) (lf 140203773386943) (lf 15235153968))) (node (node (node (lf 9597722763) (lf 720654009731645454) (lf 9597722763) (lf 9597722763)) (lf 1098979476296204436) (lf 132506789404901) (lf 3506533)) (node (node (lf 1253401) (lf 7969687076654419230742) (lf 1253401) (lf 1253401)) (lf 15302435010) (lf 111225344864161882050265136) (lf 1523770)) (node (node (lf 1318945) (lf 122056126218266) (lf 1318945) (lf 1318945)) (lf 14698569875) (lf 16712130775) (lf 139653412798566)) (node (node (lf 24741897609229) (lf 108863999754296) (lf 24741897609229) (lf 24741897609229)) (lf 9224371956382669815962) (lf 3244301) (lf 15235317828))) (node (node (node (lf 1179791) (lf 999877188910546958) (lf 1179791) (lf 1179791)) (lf 136901614280857) (lf 909411) (lf 3391859)) (node (node (lf 12416393365) (lf 96767089967126) (lf 12416393365) (lf 12416393365)) (lf 5973286981) (lf 974947) (lf 131956697071716)) (node (node (lf 10773348927599370633253) (lf 114359947362336) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 103367511432038939215151126) (lf 1121531563521933528) (lf 16845488142)) (node (node (lf 8707655931444491223180) (lf 13288128572) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 778327) (lf 3375413) (lf 15571116136))) (node (node (node (lf 10805715085) (lf 122055320911886) (lf 10805715085) (lf 10805715085)) (lf 33539064504365) (lf 1663147) (lf 3473789)) (node (node (lf 10403094669) (lf 114359276273686) (lf 10403094669) (lf 10403094669)) (lf 119860392116362) (lf 1859795) (lf 138550545711156)) (node (node (lf 15436406946) (lf 11006345252) (lf 15436406946) (lf 15436406946)) (lf 8191327264458147414166) (lf 14020088513050675347516) (lf 15234973722)) (node (node (lf 1080961228892078224) (lf 8191291225207982391364) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1876069) (lf 3350935) (lf 9395732492)))) (node (node (node (node (lf 1188989886728962064) (lf 82472901722126) (lf 1188989886728962064) (lf 1188989886728962064)) (lf 93091568025198314593337380) (lf 9076870068535266394310) (lf 3359067)) (node (node (lf 12147925139) (lf 8191291198819703324692) (lf 12147925139) (lf 12147925139)) (lf 12349472928) (lf 925807) (lf 119858310889516)) (node (node (lf 6375612431) (lf 7231979445490303877146) (lf 6375612431) (lf 6375612431)) (lf 131955422724240) (lf 8523817079) (lf 126458467762266)) (node (node (lf 15637815465) (lf 104465416306736) (lf 15637815465) (lf 15637815465)) (lf 12765696389844770185242) (lf 1148555359906676926) (lf 16845832248))) (node (node (node (lf 10403045515) (lf 8117288046444081840142) (lf 10403045515) (lf 10403045515)) (lf 3825524759) (lf 136904835899593) (lf 3506535)) (node (node (lf 5972893719) (lf 84672461881366) (lf 5972893719) (lf 5972893719)) (lf 118210990497987) (lf 132507057856721) (lf 1753174)) (node (node (lf 1335331) (lf 7674638256163890004000) (lf 1335331) (lf 1335331)) (lf 5973368853) (lf 2039929) (lf 9372081028500401651824)) (node (node (lf 33538393350157) (lf 120958627840056) (lf 33538393350157) (lf 33538393350157)) (lf 8389369947) (lf 3293461) (lf 1022435876628267088))) (node (node (node (lf 3288473615) (lf 8191210130727875624974) (lf 3288473615) (lf 3288473615)) (lf 1531963) (lf 1958125) (lf 3539315)) (node (node (lf 14564139161) (lf 999881586957058070) (lf 14564139161) (lf 14564139161)) (lf 13490512069) (lf 111830139851395718072385586) (lf 136354877866086)) (node (node (lf 125906229502117) (lf 122056528871456) (lf 125906229502117) (lf 125906229502117)) (lf 119311441748167) (lf 1121531562716496056) (lf 1022418280415428628)) (node (node (lf 1450033) (lf 14496235580) (lf 1450033) (lf 1450033)) (lf 139652943790294) (lf 3227961) (lf 8117243009348296425484))) (node (node (node (lf 14027071633) (lf 84672327663636) (lf 14027071633) (lf 14027071633)) (lf 1423171021246464044) (lf 8389533805) (lf 3408255)) (node (node (lf 14832378005) (lf 122055857782806) (lf 14832378005) (lf 14832378005)) (lf 6241689613) (lf 2007157) (lf 119859250413626)) (node (node (lf 3825541159) (lf 8191291207615796346916) (lf 3825541159) (lf 3825541159)) (lf 9076798001593970114710) (lf 1139548161054703836) (lf 1022424878290599968)) (node (node (lf 483379) (lf 127556503011396) (lf 483379) (lf 483379)) (lf 107598678076773038304280612) (lf 3457357) (lf 8191291194421656813580))))) (node (node (node (node (node (lf 286731) (lf 5682272792713718054926) (lf 286731) (lf 286731)) (node (lf 12550824083) (lf 120960238452816) (lf 12550824083) (lf 12550824083)) (lf 9003074085041039229124) (lf 3424597)) (node (node (lf 10134659219) (lf 8117315071340380995604) (lf 10134659219) (lf 10134659219)) (lf 1040447) (lf 1024109) (lf 119858310889516)) (node (node (lf 120957017735308) (lf 8117288053041151606810) (lf 120957017735308) (lf 120957017735308)) (lf 7449862225) (lf 8389566517) (lf 131953878499386)) (node (node (lf 3825606697) (lf 990883183661121574) (lf 3825606697) (lf 3825606697)) (lf 136903762043081) (lf 2089087) (lf 1022408385884373028))) (node (node (node (lf 1646745) (lf 7674539167076483022862) (lf 1646745) (lf 1646745)) (lf 99517816152213) (lf 62129454243941) (lf 3539291)) (node (node (lf 712727) (lf 127553281785876) (lf 712727) (lf 712727)) (lf 13624729795) (lf 17114734831) (lf 139649520484396)) (node (node (lf 4228079631) (lf 104463939911706) (lf 4228079631) (lf 4228079631)) (lf 680003) (lf 8523800663) (lf 9372081016405773746266)) (node (node (lf 3959791659) (lf 8191345257408394657840) (lf 3959791659) (lf 3959791659)) (lf 122610379350171) (lf 3514795) (lf 2056252))) (node (node (node (lf 1206988890464952330) (lf 91268994875406) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 11437512784544167936022) (lf 9150666052579048063144) (lf 3457387)) (node (node (lf 5972959257) (lf 8117288050842128351254) (lf 5972959257) (lf 5972959257)) (lf 126458200129735) (lf 1085498367919587504) (lf 1867876)) (node (node (lf 12013854883) (lf 10737909792) (lf 12013854883) (lf 12013854883)) (lf 6241689621) (lf 113643491687329514818043960) (lf 15234859020)) (node (node (lf 95119232770189) (lf 990896377800671292) (lf 95119232770189) (lf 95119232770189)) (lf 6376087639) (lf 3195173) (lf 14496325720))) (node (node (node (lf 3288604689) (lf 108861181181966) (lf 3288604689) (lf 3288604689)) (lf 94905178124557991190806554) (lf 1958115) (lf 3449251)) (node (node (lf 12550627467) (lf 8191210135125922136086) (lf 12550627467) (lf 12550627467)) (lf 14564270277) (lf 2007219) (lf 102266661453876)) (node (node (lf 1026919682631073957) (lf 8117396144929766834212) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 135804250415303) (lf 1007675) (lf 15234924564)) (node (node (lf 11879686313) (lf 8117450202418946539582) (lf 11879686313) (lf 11879686313)) (lf 827491) (lf 3440955) (lf 90169349013516)))) (node (node (node (node (lf 1597579) (lf 7010438366023221690382) (lf 1597579) (lf 1597579)) (node (lf 33538661834789) (lf 122060555403356) (lf 33538661834789) (lf 33538661834789)) (lf 57731273252903) (lf 3408215)) (node (node (lf 10403111059) (lf 101165002326036) (lf 10403111059) (lf 10403111059)) (lf 12819308705) (lf 16980517101) (lf 139649520484396)) (node (node (lf 2214813711) (lf 91269800181786) (lf 2214813711) (lf 2214813711)) (lf 1504262754990161934) (lf 16980582645) (lf 9371972912422530613306)) (node (node (lf 11879653543) (lf 8191345251910836518950) (lf 11879653543) (lf 11879653543)) (lf 136354006220952) (lf 14093884496544365527102) (lf 124805710315558))) (node (node (node (lf 1006739467) (lf 8559982882616152113166) (lf 1006739467) (lf 1006739467)) (lf 828761849185206420) (lf 66527500738633) (lf 3391845)) (node (node (lf 117657945956498) (lf 7010456384819777716246) (lf 117657945956498) (lf 117657945956498)) (lf 827461) (lf 62129856913489) (lf 136351522422836)) (node (node (lf 6375530511) (lf 118757591285786) (lf 6375530511) (lf 6375530511)) (lf 14430134467) (lf 974935) (lf 139653278580836)) (node (node (lf 12550758539) (lf 12348522552) (lf 12550758539) (lf 12550758539)) (lf 9224371956933029675162) (lf 3260681) (lf 990896378270679102))) (node (node (node (lf 122891) (lf 7674674275065304383502) (lf 122891) (lf 122891)) (lf 12416622761) (lf 909421) (lf 3457393)) (node (node (lf 12416393367) (lf 8117315072439892623382) (lf 12416393367) (lf 12416393367)) (lf 5973286983) (lf 1085497268139327664) (lf 2064508)) (node (node (lf 55528894341157) (lf 108862389141536) (lf 55528894341157) (lf 55528894341157)) (lf 48934106587207) (lf 136905641238745) (lf 1022405085873045518)) (node (node (lf 130303739076749) (lf 999906875724562492) (lf 130303739076749) (lf 130303739076749)) (lf 778331) (lf 3211569) (lf 15235514460))) (node (node (node (lf 10805715087) (lf 118756785979406) (lf 10805715087) (lf 10805715087)) (lf 1126004372998013082) (lf 1859787) (lf 3391869)) (node (node (lf 10805797013) (lf 108861718052886) (lf 10805797013) (lf 10805797013)) (lf 15638143177) (lf 2023603) (lf 119858847760436)) (node (node (lf 126455112851618) (lf 990882084149493796) (lf 126455112851618) (lf 126455112851618)) (lf 122609976533143) (lf 2056379) (lf 972859989528608790)) (node (node (lf 132503030833297) (lf 118760007204926) (lf 132503030833297) (lf 132503030833297)) (lf 1892579) (lf 3195197) (lf 8117396131735627300876)))) (node (node (node (node (lf 106663500726410) (lf 8117243010447808053262) (lf 106663500726410) (lf 106663500726410)) (lf 33538930286613) (lf 131407277777063) (lf 3211609)) (node (node (lf 14161240211) (lf 8191210134026410508308) (lf 14161240211) (lf 14161240211)) (lf 12752191664) (lf 16980484269) (lf 8412553061706957799468)) (node (node (lf 4228128791) (lf 855768595756974106) (lf 4228128791) (lf 4228128791)) (lf 14027391120) (lf 16980549813) (lf 138552827412566)) (node (node (lf 12416524453) (lf 101166881374256) (lf 12416524453) (lf 12416524453)) (lf 1794139) (lf 1148555360443678942) (lf 16845766704))) (node (node (node (lf 10403029131) (lf 7010483402019495477262) (lf 10403029131) (lf 10403029131)) (lf 4228325427) (lf 136905372803303) (lf 3359079)) (node (node (lf 1677910037) (lf 8117261029244364079126) (lf 1677910037) (lf 1677910037)) (lf 15302459589) (lf 132507192074449) (lf 125356808634426)) (node (node (lf 158331889188880) (lf 127553684439066) (lf 158331889188880) (lf 158331889188880)) (lf 981902380672499858) (lf 17114783975) (lf 138554572243056)) (node (node (lf 33538124898317) (lf 114361557975096) (lf 33538124898317) (lf 33538124898317)) (lf 1810525) (lf 3260685) (lf 16845930564))) (node (node (node (lf 1171594) (lf 9529950222) (lf 1171594) (lf 1171594)) (lf 16711622825) (lf 909355) (lf 3424627)) (node (node (lf 14563877013) (lf 101165136543766) (lf 14563877013) (lf 14563877013)) (lf 5973352521) (lf 974931) (lf 136354743648356)) (node (node (lf 99517413499043) (lf 118757993938976) (lf 99517413499043) (lf 99517413499043)) (lf 103367511405016791359471638) (lf 1121531563521933496) (lf 1022405086275698708)) (node (node (lf 1062946280693907596) (lf 999913472794427452) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 8523604055) (lf 3424565) (lf 7010402336126691033100))) (node (node (node (lf 11879456909) (lf 127552879132686) (lf 11879456909) (lf 11879456909)) (lf 68723570860085) (lf 9224444023323630321834) (lf 3506557)) (node (node (lf 14832328853) (lf 118757322850326) (lf 14832328853) (lf 14832328853)) (lf 6241787973) (lf 1859763) (lf 139650057355316)) (node (node (lf 1384489) (lf 8191210142822503530532) (lf 1384489) (lf 1384489)) (lf 9076798002144061571222) (lf 14020088513050675216444) (lf 16845586458)) (node (node (lf 1466419) (lf 114362363281476) (lf 1466419) (lf 1466419)) (lf 59930430971941) (lf 3547567) (lf 104463000387596)))) (node (node (node (node (lf 1253521) (lf 5903651735997144842254) (lf 1253521) (lf 1253521)) (lf 93091568025198314593337364) (lf 9076870068535266394278) (lf 3391835)) (node (node (lf 12147957909) (lf 114359142055956) (lf 12147957909) (lf 12147957909)) (lf 11880144581317108465731) (lf 8523735143) (lf 125355869110316)) (node (node (lf 6375858209) (lf 7674701303260138422298) (lf 6375858209) (lf 6375858209)) (lf 131955422724240) (lf 8121147495) (lf 131956025983066)) (node (node (lf 15637881001) (lf 107763951239216) (lf 15637881001) (lf 15637881001)) (lf 12765696388745191374874) (lf 9408965512754617893054) (lf 104460248924220))) (node (node (node (lf 11476787339) (lf 8191075022739054264334) (lf 11476787339) (lf 11476787339)) (lf 4228276263) (lf 136904835899561) (lf 3228009)) (node (node (lf 2214797333) (lf 720658407778156566) (lf 2214797333) (lf 2214797333)) (lf 127008023044291) (lf 132507057856689) (lf 131955757547606)) (node (node (lf 2617548835) (lf 96767761055776) (lf 2617548835) (lf 2617548835)) (lf 6241804357) (lf 66527500640313) (lf 1022395190134030348)) (node (node (lf 33538124849165) (lf 122058139484216) (lf 33538124849165) (lf 33538124849165)) (lf 1024093) (lf 3326229) (lf 1022438075651555408))) (node (node (node (lf 5435957263) (lf 8560145012202737745934) (lf 5435957263) (lf 5435957263)) (lf 34638710399003) (lf 1941731) (lf 3252619)) (node (node (lf 1269787) (lf 10066821142) (lf 1269787) (lf 1269787)) (lf 14027399367) (lf 2023669) (lf 136355548954736)) (node (node (lf 810742502202319010) (lf 127554087092256) (lf 810742502202319010) (lf 810742502202319010)) (lf 119311441748119) (lf 1121530463204868280) (lf 124804502355988)) (node (node (lf 1369121227708629008) (lf 999920069864292412) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 14967062742) (lf 3277113) (lf 82472767504396))) (node (node (node (lf 14027202705) (lf 87970862596116) (lf 14027202705) (lf 14027202705)) (lf 1564735) (lf 925805) (lf 3441023)) (node (node (lf 14832377997) (lf 127553416003606) (lf 14832377997) (lf 14832377997)) (lf 1495254456089575492) (lf 8121131109) (lf 9298140900131284402234)) (node (node (lf 7046766631) (lf 114360215797796) (lf 7046766631) (lf 7046766631)) (lf 1777753) (lf 139105000128748) (lf 1022431475360464928)) (node (node (lf 12550840499) (lf 114362497499206) (lf 12550840499) (lf 12550840499)) (lf 107598678076771388835266596) (lf 3490125) (lf 114358605185036))))) (node (node (node (node (node (lf 1161964990027153418) (lf 5903633721598635327502) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 837768498751226002) (lf 122059750096976) (lf 837768498751226002) (lf 837768498751226002)) (lf 9003074085041039229092) (lf 3473749)) (node (node (lf 10403094675) (lf 91269397528596) (lf 10403094675) (lf 10403094675)) (lf 17114325179) (lf 8389500973) (lf 1409068)) (node (node (lf 120956615032972) (lf 8191075029336124031002) (lf 120956615032972) (lf 120956615032972)) (lf 6376005647) (lf 958565) (lf 138550948364346)) (node (node (lf 7046832169) (lf 11140562982) (lf 7046832169) (lf 7046832169)) (lf 136903762043033) (lf 14093884496544902529118) (lf 1022418281489170468))) (node (node (node (lf 1646761) (lf 7969687072256372719630) (lf 1646761) (lf 1646761)) (lf 101716973625493) (lf 66527500755045) (lf 3318163)) (node (node (lf 118207768879251) (lf 5903651740395191353366) (lf 118207768879251) (lf 118207768879251)) (lf 14161600707) (lf 17114718439) (lf 119858847760436)) (node (node (lf 6375563279) (lf 7969930273233320935450) (lf 6375563279) (lf 6375563279)) (lf 679955) (lf 1040503) (lf 126459138850916)) (node (node (lf 11611234467) (lf 120958090969136) (lf 11611234467) (lf 11611234467)) (lf 122610245066907) (lf 3383707) (lf 936853182742134846))) (node (node (node (lf 11610988683) (lf 7010555459613533536270) (lf 11610988683) (lf 11610988683)) (lf 1515577) (lf 8855486620552901755048) (lf 3506539)) (node (node (lf 5973155865) (lf 8191075027137100775446) (lf 5973155865) (lf 5973155865)) (lf 1646665) (lf 8892402629997261095088) (lf 1884262)) (node (node (lf 8338730055520019054755) (lf 7231979448788838760480) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12544308438262711205956) (lf 13872496542763149099064) (lf 16845471756)) (node (node (lf 97318390243469) (lf 999903577189630012) (lf 97318390243469) (lf 97318390243469)) (lf 69825364451415) (lf 3227941) (lf 15235481688))) (node (node (node (lf 5436088337) (lf 7969930266636251168782) (lf 5436088337) (lf 5436088337)) (lf 105015911211163) (lf 2056431) (lf 3473785)) (node (node (lf 14698111115) (lf 8560145016600784257046) (lf 14698111115) (lf 14698111115)) (lf 15638012101) (lf 2056439) (lf 8412553066105004310580)) (node (node (lf 1368103) (lf 101166076067876) (lf 1368103) (lf 1368103)) (lf 119311441649815) (lf 2072827) (lf 16845537300)) (node (node (lf 132503030833321) (lf 8191291221909447508030) (lf 132503030833321) (lf 132503030833321)) (lf 843875) (lf 3473723) (lf 91268860657676)))) (node (node (node (node (lf 1335443) (lf 7231799294908138962958) (lf 1335443) (lf 1335443)) (node (lf 33538661834773) (lf 127558113624156) (lf 33538661834773) (lf 33538661834773)) (lf 108203214782563847118798918) (lf 3424599)) (node (node (lf 12013723795) (lf 990873288056471572) (lf 12013723795) (lf 12013723795)) (lf 12819243169) (lf 16175177901) (lf 98967589650476)) (node (node (lf 4228128795) (lf 7010555466210603302938) (lf 4228128795) (lf 4228128795)) (lf 925777) (lf 16712114405) (lf 119861129461846)) (node (node (lf 12416524455) (lf 120957419880486) (lf 12416524455) (lf 12416524455)) (lf 1117012018962432152) (lf 115457101795695841518534718) (lf 16845684774))) (node (node (node (lf 1812045835) (lf 84671925010446) (lf 1812045835) (lf 1812045835)) (lf 1098979476296319140) (lf 108807456308923179341512744) (lf 3424613)) (node (node (lf 14362542231) (lf 7231817313704694988822) (lf 14362542231) (lf 14362542231)) (lf 13423386818) (lf 62129454063665) (lf 138550545711156)) (node (node (lf 6375858199) (lf 8191345245313766752282) (lf 6375858199) (lf 6375858199)) (lf 14430134419) (lf 17114800375) (lf 131956831289446)) (node (node (lf 837764100167843978) (lf 104465953177656) (lf 837764100167843978) (lf 837764100167843978)) (lf 9224371956933029609626) (lf 3293449) (lf 12751495230))) (node (node (node (lf 9664848010) (lf 8117396132835138928654) (lf 9664848010) (lf 9664848010)) (lf 16711622837) (lf 893027) (lf 3482023)) (node (node (lf 14563877015) (lf 91269531746326) (lf 14563877015) (lf 14563877015)) (lf 7047028807) (lf 974965) (lf 2080894)) (node (node (lf 10773132750418941878306) (lf 7969930276531855818784) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 48934106488855) (lf 136905641107641) (lf 936826794463068174)) (node (node (lf 792728653582860428) (lf 1044942872669356092) (lf 792728653582860428) (lf 792728653582860428)) (lf 8523604059) (lf 3244337) (lf 16846127196))) (node (node (node (lf 11879456911) (lf 8191345238716696985614) (lf 11879456911) (lf 11879456911)) (lf 1126002723126591642) (lf 1859755) (lf 3416479)) (node (node (lf 10805797005) (lf 7969930271034297679894) (lf 10805797005) (lf 10805797005)) (lf 14698504387) (lf 2056403) (lf 125356405981236)) (node (node (lf 126455112851618) (lf 999889283538452516) (lf 126455112851618) (lf 126455112851618)) (lf 135804653068439) (lf 2072701) (lf 16845553686)) (node (node (lf 16174686377) (lf 120959030493246) (lf 16174686377) (lf 16174686377)) (lf 1859779) (lf 3244349) (lf 101164465455116)))) (node (node (node (node (lf 598033) (lf 8191029986742780477454) (lf 598033) (lf 598033)) (lf 31339638464533) (lf 128108608413863) (lf 3277145)) (node (node (lf 3556941843) (lf 104463537258516) (lf 3556941843) (lf 3556941843)) (lf 12752191648) (lf 7584211047) (lf 8855274919476792344620)) (node (node (lf 6375612439) (lf 999883785980313626) (lf 6375612439) (lf 6375612439)) (lf 131955422724240) (lf 16443547829) (lf 139652339056726)) (node (node (lf 15637749925) (lf 999895880608219184) (lf 15637749925) (lf 15637749925)) (lf 12765696389844770185298) (lf 1148555360443678910) (lf 124806918275128))) (node (node (node (lf 11476770955) (lf 7231844330904412749838) (lf 11476770955) (lf 11476770955)) (lf 4228325415) (lf 136904835915977) (lf 3408231)) (node (node (lf 2214797335) (lf 8191048005539336503318) (lf 2214797335) (lf 2214797335)) (lf 1630279) (lf 132507192074417) (lf 126456320278586)) (node (node (lf 1319065) (lf 90170691190816) (lf 1319065) (lf 1319065)) (lf 6241853523) (lf 17114783959) (lf 139654083887216)) (node (node (lf 33538393350181) (lf 118759604551736) (lf 33538393350181) (lf 33538393350181)) (lf 761947) (lf 3195157) (lf 1022435875957178438))) (node (node (node (lf 1140973581) (lf 7674701296663068655630) (lf 1140973581) (lf 1140973581)) (lf 16711622809) (lf 811051) (lf 3473779)) (node (node (lf 12416458905) (lf 855766396733718550) (lf 12416458905) (lf 12416458905)) (lf 7047094345) (lf 974899) (lf 138553766936676)) (node (node (lf 125905692565667) (lf 8191345248612301635616) (lf 125905692565667) (lf 125905692565667)) (lf 103367511432038389123694614) (lf 1121531563521802424) (lf 1022407285298987028)) (node (node (lf 1062944631225090188) (lf 13959299132) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1040479) (lf 3424567) (lf 78074720927756))) (node (node (node (lf 14026940557) (lf 7010438369321756573716) (lf 14026940557) (lf 14026940557)) (lf 68723570860077) (lf 1941613) (lf 3359103)) (node (node (lf 14832328845) (lf 8191345243114743496726) (lf 14832328845) (lf 14832328845)) (lf 5436383245) (lf 1728691) (lf 9298185932829023305780)) (node (node (lf 2751782949) (lf 104464611000356) (lf 2751782949) (lf 2751782949)) (lf 9076770979996205891734) (lf 114852565098911132447113276) (lf 1022413883174158368)) (node (node (lf 434227) (lf 8191345268403510935620) (lf 434227) (lf 434227)) (lf 57731139018789) (lf 3490115) (lf 8191237151226128269324)))) (node (node (node (node (lf 1384593) (lf 6493947546356924235790) (lf 1384593) (lf 1384593)) (lf 93091568025196665124454420) (lf 9076843046387410583718) (lf 3440987)) (node (node (lf 98966248267922) (lf 118757188632596) (lf 98966248267922) (lf 98966248267922)) (lf 13356277955) (lf 909415) (lf 126455380754476)) (node (node (lf 1812127759) (lf 7969849208440028119066) (lf 1812127759) (lf 1812127759)) (lf 1728595) (lf 8121147479) (lf 138553095848026)) (node (node (lf 8560118009301034123428) (lf 108863462883376) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12765696389844703002650) (lf 3227907) (lf 118753900298300))) (node (node (node (lf 13624270987) (lf 87970459942926) (lf 13624270987) (lf 13624270987)) (lf 4228276247) (lf 136905372803273) (lf 3309929)) (node (node (lf 3825410069) (lf 7010483406417541988374) (lf 3825410069) (lf 3825410069)) (lf 117661167575234) (lf 132507057660081) (lf 1785946)) (node (node (lf 11208532131) (lf 101165807632416) (lf 11208532131) (lf 11208532131)) (lf 6241853509) (lf 13872496543863466164312) (lf 1022405085738827788)) (node (node (lf 90673421238059478307651620) (lf 127555697705016) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 16980353243) (lf 3211553) (lf 13959454800))) (node (node (node (lf 2214731789) (lf 104463134605326) (lf 2214731789) (lf 2214731789)) (lf 33539064422427) (lf 2056429) (lf 3375481)) (node (node (lf 6107389979) (lf 7231979443291280621590) (lf 6107389979) (lf 6107389979)) (lf 14564270279) (lf 2056437) (lf 138554572243056)) (node (node (lf 1026915284316102818) (lf 7010510435711887654948) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 122610110881991) (lf 1024123) (lf 1022421578950361108)) (node (node (lf 1369155862660481064) (lf 14764703804) (lf 1369155862660481064) (lf 1369155862660481064)) (lf 139652943790294) (lf 3309881) (lf 84671790792716))) (node (node (node (lf 7674638256168252850316) (lf 8117306064141126238228) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 516155) (lf 8389501029) (lf 3473791)) (node (node (lf 14832279693) (lf 720660606801412122) (lf 14832279693) (lf 14832279693)) (lf 1495254456089477132) (lf 991349) (lf 9371927876426256826426)) (node (node (lf 3288670245) (lf 96768163708966) (lf 3288670245) (lf 3288670245)) (lf 8120901719) (lf 139105000128732) (lf 1022435873407041568)) (node (node (lf 12148170915) (lf 8191345269503022563398) (lf 12148170915) (lf 12148170915)) (lf 134705812644005) (lf 3440975) (lf 8191345237617185357836))))) (node (node (node (node (node (lf 1204363) (lf 6493929531958414721038) (lf 1204363) (lf 1204363)) (node (lf 1482805) (lf 8191345279398627213400) (lf 1482805) (lf 1482805)) (lf 9003056068993060733092) (lf 3490133)) (node (node (lf 12013707411) (lf 96766955749396) (lf 12013707411) (lf 12013707411)) (lf 17047216314) (lf 892973) (lf 125355869110316)) (node (node (lf 120957017686156) (lf 87971265249306) (lf 120957017686156) (lf 120957017686156)) (lf 6375923727) (lf 7852564533) (lf 139650460008506)) (node (node (lf 7046897705) (lf 104464745218086) (lf 7046897705) (lf 7046897705)) (lf 136354006221000) (lf 14093884496544902529086) (lf 124805576097828))) (node (node (node (lf 109962438312080) (lf 8117261024846317568014) (lf 109962438312080) (lf 109962438312080)) (lf 134702591025317) (lf 66528037642343) (lf 3514795)) (node (node (lf 10201784466) (lf 6493947550754970746902) (lf 10201784466) (lf 10201784466)) (lf 8338874188302428700867) (lf 139654084813030) (lf 1474612)) (node (node (lf 6375858203) (lf 8191291202118238208026) (lf 6375858203) (lf 6375858203)) (lf 6107619411) (lf 7986798679) (lf 131956697071716)) (node (node (lf 12550774955) (lf 122057602613296) (lf 12550774955) (lf 12550774955)) (lf 122610245001371) (lf 3211529) (lf 972881979761164350))) (node (node (node (lf 11611021453) (lf 7674638246268285353998) (lf 11611021453) (lf 11611021453)) (lf 8120639541) (lf 9150666052579047833768) (lf 3285391)) (node (node (lf 10268893333) (lf 87970996813846) (lf 10268893333) (lf 10268893333)) (lf 4899528773) (lf 1085498367919390896) (lf 1966192)) (node (node (lf 1351717) (lf 8191210140623480274976) (lf 1351717) (lf 1351717)) (lf 12544308438262308438036) (lf 136905775456473) (lf 1022399588314824718)) (node (node (lf 130304007577765) (lf 1044939574134423612) (lf 130304007577765) (lf 130304007577765)) (lf 6376087639) (lf 3260709) (lf 16846094424))) (node (node (node (lf 5436219409) (lf 8191291195521168441358) (lf 5436219409) (lf 5436219409)) (lf 1126004372998078634) (lf 1958091) (lf 3219847)) (node (node (lf 14698373275) (lf 104463671476246) (lf 14698373275) (lf 14698373275)) (lf 14564335817) (lf 2023651) (lf 8855274923874838855732)) (node (node (lf 6912532515) (lf 855774093315112996) (lf 6912532515) (lf 6912532515)) (lf 135804250415255) (lf 2089211) (lf 1022401787874983958)) (node (node (lf 11879686289) (lf 114361960628286) (lf 11879686289) (lf 11879686289)) (lf 811075) (lf 3506491) (lf 8191147079233580695564)))) (node (node (node (node (lf 1597587) (lf 7674521152677973508110) (lf 1597587) (lf 1597587)) (node (lf 29140480991253) (lf 127558247841886) (lf 29140480991253) (lf 29140480991253)) (lf 108203214782563847118798886) (lf 3473751)) (node (node (lf 14161207443) (lf 999880487445430292) (lf 14161207443) (lf 14161207443)) (lf 12416589985) (lf 16980484325) (lf 8412526040109193527340)) (node (node (lf 6375612443) (lf 96767358402586) (lf 6375612443) (lf 6375612443)) (lf 7583965257) (lf 16712114357) (lf 125358687682646)) (node (node (lf 15637749927) (lf 122056931524646) (lf 15637749927) (lf 15637749927)) (lf 1117012018962432152) (lf 140204310257855) (lf 1022435874480783408))) (node (node (node (lf 2885787659) (lf 6493974567954688507918) (lf 2885787659) (lf 2885787659)) (lf 1098979476296319124) (lf 108807751456828358694338600) (lf 3457381)) (node (node (lf 14362534034) (lf 7674539171474529533974) (lf 14362534034) (lf 14362534034)) (lf 125357748953282) (lf 13577312605488510992464) (lf 139650057355316)) (node (node (lf 6375858191) (lf 120956614574106) (lf 6375858191) (lf 6375858191)) (lf 14698569923) (lf 16712130791) (lf 138553901154406)) (node (node (lf 1417261) (lf 107764488110136) (lf 1417261) (lf 1417261)) (lf 9224362949183415074970) (lf 3195149) (lf 16845881406))) (node (node (node (lf 9664848010) (lf 101164599672846) (lf 9664848010) (lf 9664848010)) (lf 136901614280873) (lf 892971) (lf 3359091)) (node (node (lf 10805780629) (lf 7010555464011580047382) (lf 10805780629) (lf 10805780629)) (lf 5436416069) (lf 958515) (lf 126459138850916)) (node (node (lf 10773348923201055662114) (lf 8191291205416773091360) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 103367511432038939215151174) (lf 136904835801273) (lf 15234875406)) (node (node (lf 1062946280693907620) (lf 13153894460) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 8523604055) (lf 3309873) (lf 16846143582))) (node (node (node (lf 14026940559) (lf 120955809267726) (lf 14026940559) (lf 14026940559)) (lf 9224227823600260169882) (lf 2056363) (lf 3441021)) (node (node (lf 14832378011) (lf 8191291199919214952470) (lf 14832378011) (lf 14832378011)) (lf 14698504331) (lf 2056371) (lf 131953475846196)) (node (node (lf 15436415143) (lf 1044925280483246116) (lf 15436415143) (lf 15436415143)) (lf 9076798002144061571270) (lf 14020088513050675347548) (lf 1022405086678351898)) (node (node (lf 16174686353) (lf 127556100358206) (lf 16174686353) (lf 16174686353)) (lf 1859747) (lf 3277117) (lf 999876089398919180)))) (node (node (node (node (lf 598041) (lf 8559964868217642598414) (lf 598041) (lf 598041)) (lf 33538661720085) (lf 135805189808295) (lf 3342681)) (node (node (lf 1243022086067363858) (lf 108861583835156) (lf 1243022086067363858) (lf 1243022086067363858)) (lf 12752126112) (lf 8523751535) (lf 117659287601196)) (node (node (lf 4228128783) (lf 10335256602) (lf 4228128783) (lf 4228128783)) (lf 16107839632) (lf 2023543) (lf 125358956118106)) (node (node (lf 12416589993) (lf 11811651632) (lf 12416589993) (lf 12416589993)) (lf 104576584825608357357961242) (lf 1148555360443547838) (lf 15235219512))) (node (node (node (lf 13624254603) (lf 7674566188674247294990) (lf 13624254603) (lf 13624254603)) (lf 4228325399) (lf 136905372803301) (lf 3457383)) (node (node (lf 3825410071) (lf 8559982887014198624278) (lf 3825410071) (lf 3825410071)) (lf 6912925767) (lf 132507191877809) (lf 139650460008506)) (node (node (lf 1319057) (lf 91270202834976) (lf 1319057) (lf 1319057)) (lf 5973368901) (lf 16577781975) (lf 139654889193596)) (node (node (lf 26941055082509) (lf 8191345261806441168952) (lf 26941055082509) (lf 26941055082509)) (lf 8389369947) (lf 3277077) (lf 16845946950))) (node (node (node (lf 2214731791) (lf 7969849201842958352398) (lf 2214731791) (lf 2214731791)) (lf 1116994424494424216) (lf 13355992209000642658346) (lf 3506547)) (node (node (lf 14563942553) (lf 990874387568099350) (lf 14563942553) (lf 14563942553)) (lf 7047159881) (lf 811059) (lf 131956831289446)) (node (node (lf 125906229436579) (lf 120957017227296) (lf 125906229436579) (lf 125906229436579)) (lf 122610110882003) (lf 9187586568371679461560) (lf 1022413882368851988)) (node (node (lf 1062946280693858444) (lf 999917870841004092) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 140202699612375) (lf 3211577) (lf 81373255860236))) (node (node (node (lf 11879587985) (lf 82473304375316) (lf 11879587985) (lf 11879587985)) (lf 68723570810925) (lf 7584194661) (lf 3383707)) (node (node (lf 10805747853) (lf 120956346138646) (lf 10805747853) (lf 10805747853)) (lf 6241787917) (lf 9224480056518695862450) (lf 117660227125306)) (node (node (lf 3288670247) (lf 107763145932836) (lf 3288670247) (lf 3288670247)) (lf 9076798002144061472918) (lf 14020088509751603462204) (lf 124805307662368)) (node (node (lf 3959857203) (lf 120959433146436) (lf 3959857203) (lf 3959857203)) (lf 107598678076773038304280644) (lf 3375437) (lf 107761535320076)))) (node (node (node (node (lf 1646737) (lf 7010456380421731205134) (lf 1646737) (lf 1646737)) (lf 101716973740197) (lf 9076870067985174806694) (lf 3473755)) (node (node (lf 1237015) (lf 8191345242015231868948) (lf 1237015) (lf 1237015)) (lf 13624713411) (lf 1040495) (lf 131952938975276)) (node (node (lf 4228079639) (lf 8191210137324945391642) (lf 4228079639) (lf 4228079639)) (lf 712787) (lf 991351) (lf 139652607492186)) (node (node (lf 1400875) (lf 114361021104176) (lf 1400875) (lf 1400875)) (lf 122610379350227) (lf 3260675) (lf 124809065988156))) (node (node (node (lf 7453250302387237781643) (lf 90169483231246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4228177943) (lf 136905372803241) (lf 3359083)) (node (node (lf 5972893717) (lf 7231844335302459260950) (lf 5972893717) (lf 5972893717)) (lf 126457260597442) (lf 132506789224625) (lf 125358956118106)) (node (node (lf 12013838499) (lf 855771894291857440) (lf 12013838499) (lf 12013838499)) (lf 6241853461) (lf 13872496543863466164280) (lf 1022431474018287628)) (node (node (lf 97318390292645) (lf 936853181466918972) (lf 97318390292645) (lf 97318390292645)) (lf 16913244378) (lf 3244321) (lf 15235416144))) (node (node (node (lf 3288473613) (lf 107761669537806) (lf 3288473613) (lf 3288473613)) (lf 94905178124558541550665770) (lf 1941707) (lf 3408249)) (node (node (lf 12550627475) (lf 7674701301061115166742) (lf 12550627475) (lf 12550627475)) (lf 15638012103) (lf 2007267) (lf 138555109113976)) (node (node (lf 1026919682362613922) (lf 8191147092427720228900) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 135804653084887) (lf 1040507) (lf 1022435872601735188)) (node (node (lf 1369155862660448272) (lf 14898937916) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 17047478490) (lf 3359035) (lf 87970325725196))) (node (node (node (lf 1543675923) (lf 8191093040436098662420) (lf 1543675923) (lf 1543675923)) (lf 8523341883) (lf 893029) (lf 3506559)) (node (node (lf 87971266199692) (lf 7010483408616565243930) (lf 87971266199692) (lf 87971266199692)) (lf 6376005703) (lf 8389566565) (lf 125356808634426)) (node (node (lf 3825541157) (lf 8117396146029278461990) (lf 3825541157) (lf 3825541157)) (lf 8120901705) (lf 139105000063196) (lf 15235022880)) (node (node (lf 12148170899) (lf 122059079008326) (lf 12148170899) (lf 12148170899)) (lf 128108474179749) (lf 3490127) (lf 120955675049996))))))
set_option maxRecDepth 524288 in
private def p17635 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfb4153441f87d6107a202c3e90809101e1f48406883b0fac20e441b87d6106a20cc3eb083109a62b5826894531574514440987d210222bfc5650afd15e62b285788df7157437d47238aba1c8a2d4c4890b511f8e2b48a8c809b06e40da87e2807b013401d803d08e52b1e48589370216210a562c991095a2622561c46d035606a427b832b86560cb40094a7b88da11ac01f8a7a9583041c0808abf8066012255ec2a3057d2aee26f84e70aa11bee2b085630df52ae628684370aa106f6240814b03791c8e2b0855f0e452ade1e78712880714345168402956b14c41b984e10aa92ace298837106e60a9415f455b87921c722acc55909b6156a45fc32d117d240606680cb0aa922fe1c28374906b20d445f811d12012ac648188c3023a20e22d2c55d0b4913562ae84d4955f13841ad85548ba30f8c31485d107f2086421082450aa5087627f847d07c6157431485d10cd20fec10e83430ae915c62ae8570955714b431645c98c9a1722532c971112208544d545738aba15ca529c4330942130a26ac57114ca13522efc3c50b0916962d285de947b0d6427b497783d2075a3b6c469098d1d1651e84d88d272abc00c462f855625da316c4a30b2916a61f4850d086e100a272c64d0c5d137632d85a9003111be31686630cdd0f662378465098e1a4c2b4856709ca13740f785f314860f642aa46518cda194426c44ef8eda08e43c6446f88de13bc349874509ca13745558a430aa916d633385b48e8b1a4c23780750e8916be2d78a5303c11ece13986908e8b0fc43d98744955f1bd42d347cd8b7e04ca3d9c56905660efc3d982f90f992aae1f88569155601d415983bf0f9a1ecc17c8744955710fc2b48567004e0f661c283d90f9e159c5558aad87920f0c38a4aab8ad2159c554c71f079e1c32553c3b50e39175633185d495470efc0834a958a0e194e331865309b11bd633385ae8dcb035c03b802689df1a4c272846509ba130c260855315462a52237c69309ca119426e84ef08de10dc26184c1152a154a237c69308ca1bd42378197087e130a349c4e508ca137421e84c10d1f0b9c2a8446f89de17cc37a84ef08de11942b584c70e521e8c521807503a6093434786930dc91a3e139868e954b01e401346f589de139426e8553087e10f423280270be6131c03c82988d1f1bd413a80270be61a3c02381d289df13bc272856b09ba2a8c21b87a304aa15543cc80d701a608bc3b282130dea1b9414c827503d21a3a551c4e509ba1544550c0d90aa51a4e13b8692953f0aa41a241eb83d6009a2e2c65b0b892a7606c80268be707bc0f680268bd317a42f986229537159c29984a50b292a662b1827f0c7d090e295824284cf099c2ca460d8cc618322ffc6270bfd2a5e06c8a95832e2a4e03d802694db17cc2f446378c9a18da33ac56304fe29b22c3c56303f209f412f44d58cea177c2af858709aa097a548ca370cd12a3e0738a1c951b11ac27883ae8487028c121440d856e1032545c06d009d15ee245857a95130b94013426d8ad628441368a15040229fe1018a7e8b5716ac00c4a118ad611c40d481ab1421190e2df85d98cb617622eec6250bb9099e275826688af190c22b4a878946164a542c5350b2529f62b584f50402080c53e83b0942715ac1d584f504dd19ae2b583ad075611c450945a18b4219aa2d2c5a50cd215c230cc6770c31162e2af858a8b0315ac2c04a838946166231fc5250b110e2e04580ae84d715ac1354387870e008c1c54377890618fa1b8c37709d20dc231fc55f0ade29d4290c55f0a42126c2c3441187ca10422bbc4830a0215da310c5a50c7e115a2d1c5a30c412a062b5826c8c3719b430d4a7f85de29f61768012862f161418b861a94f70fb41f780128bf319342fc4a7986420ed41ca4a778abe161a52cc3e90922296253aca650ce929ce2348459039d29c6234846504cd1906320845694df115c30f864d0c8529b60fc825e94d703340534a69863e0d3a2c2c55f0b09299e30c8a658cee19a2054c05300a2001c00d80a894c7020c04e45ab8c8e16aa209c29d057d05ae209816a8463062409e815e845708ac27182308113062c0b440878112021c27b4a6183f6099a52fc4eb09ea0dba1afc35706be13da52ec0d1004d296e09e815c94b315ac0d3847294af06340134003800629560bf814c94a7199c2e54a5185b60c62527c2df004d29364ad84ad12a1292e144893a94930fac2b3853309ed170e33385c2948f062c0b74a458aca123c288857a9487094c12a80269483157c29282830b1928fe1748026889b11342ba86690b4a177c327825f08aa1362226c44d089e136412f8a3d8ca6198c2f14a3b80360e22322c5fb08ae168c3224a398a620e0c1b74a378cee177a51ac55f03f214941318a270b0d0c5e2d0867886230c4400f83168887110c1d84a1d8ad62872519c49303a5288e1f185070902288a518c3e908051606134826b09c611842c04a2f849a08ba2bec50b0aca0ef42be4a2d85c61542515c5650af928a6281848504ee15c2513c6790bc319b42f04a258aca15ea511c14b07f528862b58266943f157c30c861b0b4a168433486790ade112c2c24a1d834e09aa320c66d0c81286e2b08321076e0e5250cc29d05b214341574a178cee19d250ac3af142713d41364a11875e110e19783310025110622080250885) (ReplayFast.packedGroup 6 0x2f762b78bdb94ce0e525ecc3d70b352f5e05188f08c6712641f284270c652f5606580ac97a70a145aa4a7d87620bbc53e4bd186520dba2efc5230bbd1f3626e87cc979f12440e945cb80be076c02186f50b950ce653b845304bd086e2e986170ca6086c19c8540979b10c425084c09797128c54245ad88ae16b2150c2a1055a0a741b74bc989ca187a5e3c3f705f617ee2fd8630945b0acc1728a2c978b06540b14bc385ca0aca5e0c1f50b4d2efe06e8396977b068c12f464989d608b2315c62b0c912e1e5c3867a97772edc29f4bb988520fda5dbc62b0cbd02660ff8099045d2ed627485569767140c1398570968312445a0443f887e009a5d8c699076e1a822a3c54b0a8e13da5d7c0ab175b023c04684f6948311145208448897308040d48a80896712e425984729757089404e4ba98a2a10225d3c4a50b352e962238021071d0c6e03d831a9747006c1c74ba180ea0c625cfc4ad141d2e760518b7b11e52e6e22f8471039d2e6624985130af12e2e0bf80b70b5501a60348b8a8123024427b4b97827e057a5cac3ff0891000604b8001008500c60188069009d134626884d7172729dc5c8ca2704bd2e3e0c8815e971b0ffc1594b8b806201225c4c32906e52e1e30b853e970b112c53b4b838b4e197249cc05900ae24e2417c06500b620ba5c0c4850a0215c20a6c13b02992dde0e2815c96e72ddc1de8733090614045b9873507660a0c2928a7496ff14c42b581fb0a1e2a0423684f696fb138c5404b7b819202b25bcc06b00a12dde5b983de96eb04744194b7384ce0efc1d18b71850a2db25b7c31f16912db6134826b09d611a42ca4b6b88fe2d6a5b4c5b30b6d2d9e04580aa961f0dec5874b65892628925b1c14b0a0e0fe25b0c1f50ca5099e1428b2d04ce28925afc51b0ca52d762898a2496b70aac1fd4a758ade29d42c44b59849a0a1c14a4b5795862a0259fc515146129c62818485167d16662cb859909d629c25aac52d0b2d2d4e242856e948314bc20f4529893614a433d8a4096a314bc5a34b4f8a622d1a5a6c49f14812d2e2968b469693028c1a8c37d06a12cd60fc8b34968f143c1268554968b031c0534b4383f62a025a0c159080919fe292861d0b46194c33f845114812cfe13b85748a530f942948652967b07ec1344b3b834609d42c34b398b4e19a259bc02500420e4259ac1f50dcd28be2878a2e966711c40e94b31819a02b2597c18d02dd099e22c846104cd2cb626d84e314e21652595c1a914412ca600d831a964f07ec1174b258192029a591c5b50b3d2c860ac8b1f8922102258ec1a714412c6e0fd84f6963319e42d0856e962f11f427f856e80a700ec0294a61834e298250fc321143d0a8615082ac962b14cc2528592962714243294a1f8a020edc50f8394962309342a94b0f88421542586c00904091816155847f0a0a0c7c1a286050c02139430483f7069e2c2e21082b508312c260d380e715012c1e53a8570960b04fc0ad4b0381ce09b2580c29d05792bfe337860305560d1257ec4a50a660b74175841895f70af4008816895f3029c1ba4af7831e05a257ac61b0729123e24785110af12bce2808af187762aba319c40d0a7a18cc32e4aef849a1562576c5a10c15100e21c840295d7157c14081f70b1a194433c48bf855622fa574c50b146a0bac2aa4ae781162b9606580a695c7066c2224ae189f6109429f4adf834e2a0256ec19b088d173e2e7801895b700e402941df8032173c0ef4ad9884a198e23f8662917f0ed445f864a95af19e430d864a95ab299c2ba46678a6200841c285590cce1552569c03915152b4601c804e959f14b42c94ac98a22123c5644acd87ee2b2e1a286070c612b261de8578955f120c2b74a7980de0142525c83d0226206251ac50b0aa528560cc844492ef0c841ca48bf868a180c30e4677801e029a336c08b014d078600c85cf03c1199e28684448cc70aac1fb46618332111a32dc06d00a119661be853c8ba3141c2e8444d8aba1132221c5690885100e1f48402881b149c20642678ace099a32bc56b1429195613f8a34814b029445f464f89d22aba326c48d12ed18fe2af863e8c97158453c464785ce0c4a31dc28b14950fde1f183f68b13157c2c4440f87ca103a315c66d0c55169e33b85a68c6719dc31946098cee1822002c6470009171e32385c68b67191c2d9459d8cb61672313c65b0c750a6e313829a8c23189c30846078c4e181a2fdc6270bf5115e32684568c7b193432546178cc619822e9c6630ba5180e33186028be317c430b46258c4a18f22e7c6250b9d17ae33385ea89b3196426c45f58cae13622d6c65509b1169e32784d8853717d414d40198b5a00622cfc5a7003100162cf80048b3b16740024041855611fc28282fd008207540a383fa84bf158c12f42638ac6098a130c56304c115be2ae856e8aeb15742ba458d8abe16321ccc56107310e762b0839c872b15841ca43978ac20e5a1cdc56107350fe61f183f887f70f8c1fd4aab8ace2aaa316c5670c590f662b283d89507159c541457b8aca15ea543c567150d2a162b38a8482d7062c0b54a8d831205a2530c56b14c1296e0c48a5a8b2f159c2cb45958ace16522ccc5670b31164e2b385928b37159c2cd43ad8ad20eb21d5c569075509be2b5826e876315a41d843a98ad20ea21d7c569075d05161f78144854f)) (q (ReplayFast.packedGroup 6 0xc3427d862b095d32a62f48ba8994f0c8406e8ca599362ea2651c3e50a3617d2650c4a50a66106a64fc19f08ad3276042809c9937158c30e86230ca629b422a8262843713f410d4c9985c60ab25d4c3b5190129be1da8a6e8c23184407445dd9752177420243518a3a0d4264bc45d0bba2d0264ac00f01d1324e1da8c8c96c3147c5b04beb80e60122537ca6f190121462438456906303c411281cc85e320c445d812b12810a7e14f82f0907320e4461812b12a92026428880911b1214608a811110a129f65f58a7d1501323628282ab191a3202648c4e50bf201021cdc3b50735323e2d38628991b2f241fd4c8b85c60aba1cdc50508ee10a419082ab07ee2f241cd4ac1820e01cc5604c8982ae004a643c51d06fa1502642c0d301390aee15d8012990700941c64677804619da640c32107352ee66188a3105be111a509ca1308e20eb2319ca5f14d60de2223cbb9088e28c2308c00b066517d62b083210ca10d5627e8632845314ac1f282b7045217d411f861106a918de2048bb902b5104631b84108bbf177c19383c515eb2bd433c4c7f83d231f624684c698f725d40dd87f28c93136c324403b80762a0263cc10b10a5031e5ea80ad018e08ba63bcc7317fa0eac1d6833118eb0bbc0094c73865e0bb41d44c7183f62b7a637cc6f09ea0ea25cdc22b1736073407883ae98df0eb41d484e1065e08b40a98bfc8b0f15c45488586839f12340d381ce970f2e1c5fd4c6d89722b7c0ae4c6b891618b426d8a2498d314b42ca4c61960e19a42298c6098cf141c2148c62977b15fc515845909b616520dec27103792ede24085070852318c5db8b62960f2c1c53b45c988f2140c28c8bfb085219f433d867909ca185c2d083f90a7e08442b841d983ee09c45de41bd83ee068c12f85e50bc617242e98507029606f410c81d9048a0a4a631c2470a3e14fa114c3e5045110fe21e843e96af15ac5ab4b1988f22c6201bc0d1006d2d262958b488cff157c33f45298abe14a2561c56b15852e961758ba489a311442684b6f8a562dba45fc505117d199e011866698a307e46314c49894a31425f2c49717c9306e0cb8c4896e702f460d41e5891a0792570c3c116e50f9e28d8ae085370f9c14d4c6581ae089a110c1930441309e0638c26972b06545ca414d82ea053227dc47709f52eae0688baa881b12742064bf7811a29aa5e6c489179924e602d8938905f019c4174ba787aa2d32052c53101490b6616c8bf6964314cc5d3445d8a2a2c821ecc45d07b12a3609e8a8c88270b642094c63834609fc12f4c518a662fba58ccb1917c907fe0ff8c50950f14b45434c61946e097a5c9cc31083117a62f482608897112c2278b9298bf065c54e4c5d8322056a5bbc025003e07145bb800900912cfe29b841c829f056c59f815c827704ec0a74c5b8a1a101262cc06f15a12e361728b8c98af031426e431589520c5262ac0d700f22a223c2c1990f09202608c880898a701ec0cc84bf03e131460fe8012989f01bc1894aa581922a92626c5350c592c6e2b58b1a989701b401e464f89c213a42aa436f86e214c4327836e9893064c0e64ba3803e2e8a623cb1d0926138c2bc4c4583f628ba219c4330ab1310e33884e507f531061f683e9055d30fe19483d7075118ce293837d0c6530f62d586150701024604980908387070c2394c3b85ba009a61cc5490a9a021a60fc4a90621177617282ac8b7316e42ee824883af0bac60f41cd839a11840eb4c1f81ae307a61bc0010b7930d606c854f05d60e32619c2df057930c614e82d9055930be1718388985b066c013406b80d6013a615c4370912130a614c5bd0265309e04180aa844f0b9c1c7421f844e087c27b40018dea00025fcc2e717f1309614f82ae8453194431a84108443087c0af4037813a088411484f6806b00d401b847298470d846104bf383122fca610c0cd16cd307e0388026954f0eec5534c1d80ea00dc0244c1b8102085404b4b9585ca2e5260cc021004a0abc007809c982f00440af4b01811629aa51dc01f14751e5616c8b008f0b01ec51f47598012013a288c5130a22057a3aac7550f0a1e5410b87588efb1d4c05f877c982b084c05e80968ebf030c05d875e8a7716ac29d85db04912e3e01680428eb70fa41f78b8e8eab30543ad82110ea9305610982150f0d1cfe02e80650e7d304e26e859f0b6200062da80009823089460345cf85ba173a603c3e907de301a607c425084e1c9a606c4e709e20fac1f682bf06e9302e0ca815e959b11fc1558acc8f8b1ec41a087c48ef31de41a0877c8b9f0fac1f6835d058107960f2819b0985076e2e781da8d1f139c26f82e90d1d302616e8550980f064c0af4c058a0e0fd410c4c0387d20fac600c023004211125ffc2e9097e0c6a5fec0e501c2004a5fdc4970a3229da5a0c515168108160a1820497f301e41894bf7853a0aba5fac021014d105e5d680ae82db06340b64415882a105c2a84a63818e298a5f9c13d02b52fc60af8231032a106a595c20116552fbe20f8af708312ee62048195146113ee27d8bb8932b01e403d82968fdf1fbc4b681b713292fb60358ad094fb13d453e4beb88e206a40d5844297d30a145414bc785562f1a5f3c1e909852f962928a7697c700340af44cb8be613262658459099110361f2840c97c3142c2bd4bdf89ea0e7c1d28a1104dd) (ReplayFast.packedGroup 6 0x1a6c12ec51117f506f60258c6b037a1ac4646804a837b1ac412e8519009613f465b81bc84bb012c11ec3bd1a2107962458b5d03d20a5c14980d504ae064c53981e4847714e41c383e30f4e0df438742338c3a25da114c3d316dd012e025827d00961c142ae825d04521be419082331506156c62683c1047a1bdc1a8860b0c36286a119c04b0e0a097411486f90aba32d41ca42298ace147c2ae84fd0a7233541c386f7063e0df4114870319ae0fac59085330782028c5a4860b0c121974643862b048e08cc21486e30ca21bfc3b58515082d08a618f851f09fa2a0c54d83c10e02127415b8229169208ec208860e84bb1c1c141804b80961eac025870504ba3354383851f09fa0c8a025c25d00961b2a0b3c49f14ee214433e404b8a6e07e427e851f0096059c191c49515e1077624b8b1882cf1cd41888d048097147c27e804b0942059c24681e91a1231fc14989c30985059e68983bb0d39012e68984a906ee07a46848293133204dc5978051130e21740bb86cd0d8a0f5402581dd02ce14a42e68325064616721bbc3bb06ed14de29c8cd5070e27ac1be86b8886314dc25081d910a21bc41f184310e511a7635185f5955e12563348a17093e29da1bbc6a306ee1a7212ec4950df613f428f825d0e0a1be419083b70ab61c1c3d68b848ab70c8438284fd15361c045af861d072a313450d86f684bb147c24a84fd0f5a1e6c38e85f50cf2097439b855b153109763cd8a3f0e3a125437d8c4d04b928fe29c8713070e33fa3cdc7ad0a3e125437d84fd0d7a0c843cd49c3826a04dc0f28a3e892b32d40fc87ab189a12523d5c539070e33fc37b44318a2a1224218479b8ca619bc57845dd86721e6c658449583f2337a1cac32109fa1c1438183b708f215bc337866916be18643808a9f0729097628f84fd154e1eac3998d170642147c27e86530c3a0efc2ee847b0c96270c12e83c10b5a2c8424a872e8f570c8427e8bbf08f215bc33787ab0ca52efe19084fd15e219bc3348b5f0c322efc3964d1787ca1cbc5908d158782326a27dc4fd085213ea3d5c3bf0f55344e0d1827517022a4412f4cb589fa07e438286f90e060edc23c8cb50add2efe1908b2107822efa428c5630346214256cc4fd15b1289e513826299772c041bc4cb7879a326e19080dd19360e725c2c55d0ca2194c33c866f1709326e13e81f901ba326a29fc5a70c02197465d43f981b60f041d64209885211dc28c84fd0cfa19ec28884e50c2e0fe4104853e862f0f3418b4b83891e34443934b5b8e1e32dc39247a589520c4418687a48a2310a41f185190abe13f433e867b09ca185c27d8652850311fc5ad8663028e108453984c2837b291438b848b16ba1bac688857b050206f434c81e91a120a4c07d8c1b0c9a28cc0d285108937157c1f2849b0b59147628e84fd17053446245857e9a1f0ef42478d0d895e1caa683ca370c5132362458b5d148a15fc379872b07660ef438f80dd08fe32340a3814b0d4607a468480fb03990e6e35e8d0707361b0a5c1c3e308522e0a61fcbd908ce30fa685c6790bc20762684c1e9052d341e366862d0d8d341618689e68c831ca41f1847f0c81340e23481d2970b2e142b74d018dee2c2c3744cff86fa27aa63acc7318ea0ea267ec0e505de0ec267dc49f07aa1612630c48d03a52c2e140827303ee112c6308bb2869f14741be831f0c1a185c1a78b0b0c551e7627e831f06fa14743ce8652970309d45c043558e661c4c1aa872e99f30404083803301d132d63348619196933de01880fe99eb0c343994ced877633b231fc67b0c7d33ce61f846719a12e661de8b9899d7119c6754cf1861a1bba5e5c3d7179533be29a84f699db0f0453a4ceb86520f5c1d84ce988e20eba669c539070e334c37b4bd98a6a2f6264fcad70b112e4e275859a8ae713f438e85730dd501062fc84e507c611fc64f8040862f0c5c325443188622e4c5184ce797860acc17084c092ef0f244bb43398bc619ec19c44d188aa1342672c3d507961c7a671c8530232250a670c9d9139e0d04448455b8ab61cda66fc6f90e0a1c1c50fc519079a287a66ec2e30721336e16f837099b3039c59e4cd78dee0d543804cd58a6a0f5c2cb4cd386fa276210dc21b0cdd33461eb8a84996b32d437c4ccf85c20aca666c2ab0dfd332e06e8ba895ff1bfc57f8705162e1bfa664c2bb17dd2f0628f8bc0994b129420c4b83970618aa644c2e30565191632282fa953f0f0459045dd864232921cdc0dd0735151664485dc89a713f430186170a8a150421084d3153e28c2663c1cd01fa08aa45fc321117d3316068809c96bf0f945af4cbb8c5632ec1a2444d83f214042264b4385ae30f2561c5310a1e07ec5618b42998707fc27b4cc188720ab2226c31f089932fe18689e494370f0c50d4cbd876e32025dac4e1176932ee21082a91461155e27184eb0aad32e608e886c8a7b0cd42a0444d8a56113227dc53d066e13ea65bc4270c5532d61db8cb28ae732c4337857299670f2c4bb4cb18a3e07d410d451b81ce31c2207c495084e146c20740978102025a657c4270a3614fa255c30d05f5115e155850507c60ed423d84e50bf2115c33184ab05f532b617782ed03fe004c0a9822c8bf717ec655c3b505f918ae27e862a990f13f46434ca389fa328a32cc2ab09f518ae28e8658895f126421484770556))) (q (q (ReplayFast.packedGroup 6 0x7ce11d855d0a3e010427e853903e60e1c578866f0cd228dc19d81f90d722cec3ce82730d190cee34886e304ee334a14fc51f09fa08a468041f384f62bc43348a1719f62f2c0f9423b808214e411d81e9053e0e1c35c837d01462e74479831797aa0a6214fcbcb050d08ee1dd823b0aba15b428f804104f613f429c81f3094633441c38af10cde19a430b8a37053e07e459d8697063e0df43e185a6853f14e41c384fd0dee0c7c1be80a3190e2bfc47982450a2a026405741f38e0e07cc351423b8082160c14341f383f2344a0dec2bb083d012e1de8b02808301040de82670d9606f402085990082012c53081bd163a13ac316831704ce2cac1018a1d01b6038c19d834f02e20f0427a84e30a720f6c1df81f309222ee41bb829f14b208ec4f6898d014e08d406589b886ef111c518802305d62be20f9c4fd155e19bc33486170c320e640f9435585c20c621a7c3b70d790cee2528cc907b50c5e0208a8f009508ee25281710475012e02081bd04ce1b2c020831704d611a40de826909d6166c1e0826700962a9c27e84830ade0cec1908bda862f01040de82670d96036c18b833b0d4e1a1451486690c3232f219dc04b0d7907ce375871b18ce1c5a025c33b062e010459581bd04ce147c073826b04d21184234847109c607cc27a8bd9075e0ecc1a786370f2a31241aa855d00950d3e02081bd0676099c1a78729095e1cca1a7c1bd0082039c13484eb04d611a42cd83c109ea11c41d783b317b20cec18b84fd155e1b1c338866f09ca185c1a7837716b50d3e30b851f069e0e541c9cc670e1d0cee02081bd17d231345b8832381ce0f6a18bc041037a099c27e8cd9167a036c55383170d961a1419d8b52862f010466c86bc847727b447b823f131906f60de86cc8437006c0f841e5986232ec15041bd837a0c84191804104362cac28f84fd0a7207941c983b3047628741358269033e11a40d581f309d6080c3638685090e125c2ef849b0d723324362423b8642036c18b81f5079a08ea18bc6ef092e0c5a1c9c0410642147c2c080db05060f342c4867906a3186c1ce41e5965607942bd8d11148a138c0b0826901de03d4079828312921fcc44a89c912ea02ec02e813318f6085c61b41bd8646010410d81bd06a20ef435e4351988e160424780e70e2e1bac38d8bb70d3106f6020821b0af6138c0de43238082086c28f851319b215ec1418323066b0f3464f432385060cd438d421b84360c8c39b83b7064215841c9804109fa0d4437983bf15e219bc3e48b6087370f8c59c8b1686a30edc190839314c22cf435180db16a619a430c8ce5072d0cee5338ba88647086c50f86ca847719fc1cb421b84761af40208b2b19b2039c50e826b04d21184234847109c613ac31b8c3117de07cc0208a1d0a3e0c8c39b86f30d461cc42ae8247145209dc1f2821a864713d41d883c1075e0ecc020820309d6138c50e851f07360cec1a8423b808208ec38e871f0e2e06f419181fb0e361bac14185c884770104073826909ea147c27e823b0d990fde1c8837487cf168419c439b89c607cc28f855f00971ae4362831f07ca012a1cac6e90dda0df43024351893e161219dc63718620ca427e867b0cf2185c2d08339048e318c269842106f610141ba8bf502b50ce657886f08647010427a851f09fa157c191823b8abe039c11d826b0766067c238849f07620f042c286790b422abc3204323808207ec0f9851f09fa1c7438b86eb07c6091c191847d0e3210941f386650cbe13942d0865107ee0cec2b743238e2e0f8c02081fb0dd61c742758b2b09422fc4553857304ee1a640e7c1e9039d08ee0738ce904d506f613480e70d79012e1be84fd0a7d01060258a450d6207e428f8041037a13f429c823b06a20e1c19c872b0e4e1c3c54d837d08821c946078ca313d218d432f8323081d0ce611d83210d6207e428f8041037a158c27e83e30b4e18a419c8a9b06ef19641ca4339864207e427e85630a3e0f8c2d3862906710d4611d851f00821ac427e83510e5614d468a859686a308ec19086b103f213f42b1851f07c6169c3148393008206f419c853507350ce632c8734864708d42a1423b808206f402583230d7a1ac413e823a866f0c7c28e423b8082012c1de8bbd0e561ac40fc851f0ac613f419b823b0e2a0c7c6478658866f012c1de8041187e3432191c7350e360ef45de40418d6209fc19180410b0606f419acce506220f7c65f4323837a1b1a120cd0b17f501060258ac900810826123827f03f214642b1833909a232c2020c351048e1ac413f81bd09fa01041bb867d0cf6139430b8395041232bc392404180960ef40de86b103f209fc1a883f904e20c8c24982470a32158c27e804117f608245c3867b0842175430b8241190e15043d281650e1e194c59f8337066a30c44f140418e4e0f8c12385190ac613f41ea8b4d093e19f433d8aeb0082185c29e43f9848e09fc0fc85190ac617721a8c3511592012a1a8c6b104fe07e40de835104b90e563938ad90e590c96289827f03f214641de8b990af20c8c22f81a306490dde5fd85210e590976377825d0dd90d46358827f03f206f4025835117320c8a1a8c04b0a261ac413f81f90a32158c27e81a3077a15e422f8325063a0ca411d84d90ca229b433c826307f22a62192c27f03f20ea41d783c101b6289c2c443238d3e) (ReplayFast.packedGroup 6 0x166616e82be897f12fc02e80570e7629e439f44bf80ae00c43a7425f8a4a07e412f42e985d212fa2c6c2cd0b55162e16587cc8b0f066c52e458582ee06e42e544bf87d20fac25f45818596315a25fc4bf142914fe29f87b08aff12a422245198fa214643df457b81922d9a2bcc45b09be15e2160c3eb07da0b021c0c041070115d6016805f0085109621284230db515c62b8810902161d1a2b9c46308b6131c03c843e8a27139c1f483eb09be144c2a945718ed204743a5456f834605922b6c2e71485157e23e84ff18862c5a0b6c3eb07de05b22adc34d187915163bc87528a871f443d883f50f11150619d8d0703b114fe1f483ed056114f63e287628a6f1d9c3a481110edd14a627384df0aa907ae1f483ef032207ac0ae451f87de0fb428f45218f121e440db8742803b007c00e84448a3f2ff43f1451d85c6310228cc4ad0f2114560c8815c8a2715541758a14842b084c10a896a86330b9c18c451188c211a4261450f80821b2227ec97b036e1fea183c869060e27ea180ca0513fe0c0443844fb8a620e4226cc4eb0c6513560418b4487ef029c1fb446b81ce29f21e2c6790bc2068c138867486a3065c0f8425f878a0c9c12f835104c619e4229858c85830b6c160444d891e15a423582ef19850cbe242844c84530cbc198845f0451134e1908b1284c3169413044d18c8604ca267caf308de0d4a266c4d5099a133c5c844cd94ee133426a44af84ea3142250c27f17c9106e20f841b054630ca24fc19502b906a610081a904dd127646d811110a508a6177822885bf107c16f841a8937213c4698111127912560778298892712345f3448f8082143c364448b855619120f2c52b03c9121e19082ab076a0d1a240c2ab0bf60d4a22ec55f03f21d1433a444b88ee112a22ac4970b15114619083b717b911360d182750b0d112e1dd82ab15e619c42fc84aa8097149402542df85be0654224444781ba2ea45338af2888712ec239440f81d60a6217ec50d081d06c60d882fc881f128c296840e8863192c5e48352882307a4630440f891210dc6158ab90806130454b855287f300e407443e79286042c1e7c03110a50ef61748c2c873b21c408888f88283062c0a08168873702b4053853117590e56285857887272684443834113350df6101826e86ef0d3c15585fa82b3148c0ac43538a0a2daa1a7c5050cc50cee2408b62844304fc110433784960cda19cc53319490cde0ca822a866b320c12b432583e20a6218bc14102e10ad60c88298855b0b84156429f95ae1632140c25d07922bd212fc5e70b460c9c1e2839c84bb127c1e4858c82b3127c1e7858c809707e413f844b0ae2012c0ac41c7837e071c239424781120a62121c085190909061438d08847b069c5e7423b99d63342114c5150a8905662258b06809719a42298a370ce901060208159050a1b3428f804b04760102025c22902b2012c35e42298082056414286cd0452010428f823b84f60cd2114c6bd02b2010414286cd0d960564020851f04f613f411d8483045108ee1d985f48453039c676866a8413023405741f384e61a9a0b3c48d0985059612f8a910ae905660ac833b0d6205940b38a450e2e07cc257871a83e7291438b851f008213f4251848b16ba1bac67382470556273c4d7827105121a64261828108422eea0b2c1650d62059e0fc80410a3e09ec27e8ca682cb05940ac83bf154e1c6c188830d140505960ac833b0d6213f428f816502ce0f2c64d41e5878e326a0b3c539070e07e4020827b0e3a1c34689837d01461a645ce88f303d20c5a0b2c4a3150a0f0464d86bc82b305640b286cb077a124c2bf416582b205940b386b103ca1b1c36583bd159228ac2bf84db09c2144c22c845f0b260ebc1e080db03e612bc34d41f383f2010413d81a304c6178c30686170d4e2dbc1c941e58d960ef4679416782b208f4365416582b205940b3856303f207cc0f282090e6e1c5456483370e550826020827b17f6144433d860d04122b24114870e841308a438941e583e607e42b1851f09fa1ccc39a81e50e220ef418e82291706182c1f1865083e70ca40f281f31a1e1cda0f9c32903ca010413d849717f619f40f98ac90d422144188830d0f7907ce0fc804104f62fec28887290d360c94120825c83cb1ccc39a869f15920c9437782710411059e3818705159212bc37f416582b2147c020827b047a1c14350873702ca1c4c11483d30c1a18fa0b2c16707ca11443978a770cfa19e42f0843082b307cc29c823b06761ac40fc81e50d8e11e40b2834f1682056464b845d05ca0044197829d18922b743308cc71735059628f829f008209ec27e870f15e20c7c1be80a30cde1754306861704860d4c3158b5b02ca0ad4210853308390a7e1dd833883cb0ca429a83d719fa1b1c23c829f03ca0d3e353855d09fa091c1398bb30b0e19bc22a8cb083cb0ca45a08c9708ba0b9400882ed03ca110a19cc4790aba13f42b7839b0ce219bc272861709f50a7e27e86c315e211bc32c423b89fa2bc43348a370d622cec34241f3847615742b684fd0a7207cc24681e9069e0e1c14f84a30986108435c831f06fa18ac3e1865f0cba2f041f3429f808209ec14f87150de61c1c1dd827308990a7e28f804104f613f41bb856d0a3e13f4585829f15da0ce21bbc6f70776120c1e98a74869f2f2c19dc2870081)) (q (ReplayFast.packedGroup 6 0x142c51284590a5a2b3c1e086e6837b00fc3158681007e1a9401f86b717c206f439d86a9092e082e1e6829e837b00fc5f086ef007e29140de86ed07c6068c2b0803f0a16289423a84590a0a115c30f864b07822b3c37981f90b5906f601f86e28363058c5e282530ab100e60de80db007e142c512847514560ecc5228be10c560c7434686ef0dda06c439d80390de506c61f1849717520aac38084ab0c3e17e40d84039807200fc2858a2508b611642b2820a863b0c740dec50b145600e45228c8901b600fc51284590c560d641e08acf067606f41e683710d310d663158a4500720dec2858a2b0d6e0d6401f833b1912036c1d98be106e20e643118a6d03b222fc131873b0dfd0dc630d871686b31a1c45f8698827f04fc0b0433b82c6094c0c88494864f09c42e8420b8a5a2b3c04883db01d22c341af41bd8e761adc5228359037a09c40d181d90bca13940fb8ca90b961c820dec70b0b9a1bf201cc62b007206f418e86b7148a082c13383de863b00fc3754263864e1c9a0dec039037a160c1ef41bd97c2142c1888a2b01de00e41e08a45007e18ac0de825302c6095407a80db0d6e289423a845907661cec1b8852d18d22b6c2a88ae705120f6c210807d149e0dd418e83970c3e188c272863d14da105413187490d0d098e188833b088a098c3b3444589fa12c2131c1a304c6135c255433b966a0cec0d18262882b114c24c8b3504c60cea1b8c3df00710d6631586a2836b06d43f74327892e0a7e292829e836b0c9c0da81bb0fcd0c9e30287e08073142c51580ef0071082e34c871706e21be201cc50b144a11645678ce5148a142c1ac8a2508b615940de825507362f84188803f0c56094c0b18a2b01e6036c35b8461041614c43a78ab306e6290c20a84f501ea0514195803900fa0a2444989c512e6279410b8cf084172f842858311144a1164567803f14560ecc52284450e7e082c18687270e361cd438883990a0e0c9c33f43598a16289422c8acf0a16289422d8565037a09541cd8a45007e18ac1298163145603cc1ac437184e215021acc3710e8e2f8401f8359088b0c44678862f0dd10d663a38be106221cfc125c30d0d8d06f62858a4514562f8431585550ab214bc077829903e2285201fc24d0a162894230845f08b229145158be10132092c1168649045607f45a38ae9146a03cc04d80f901fa0e2414c82470332285452081bd149e01b401f424b849a142c5158a4517c218ac3b5822f013603e414c824b146a156429881f107110cce268824884972914315850b145609343b5822f01f2092c00882990322296c04c857d144a116c22c8be10aca11142a382eb06660d645204445849a142c515862b148a1dac11780f9053206445f08b5103e211123b5c4eb03fa127c51a476983760fd434341f1803e00940f84767861a1c0a3a9c90f125212b4499474f8a62336c2a846b78aca142c5158a2508b2116c23086b704f61d3c13580ef15a60a5412a839b022d1d3e2858a2508b209ec634860c8e970a0c36646b784f631a414b80ef04d6183613e82830d6d10d60b78a570a5e10d460484188a8307dc2a081d9084217942f1855909ca174c122860c8e9313941a74747955a2aa2226c02500420e220aec1fd02b90bb6176844c856b03bc49d424b82ba092c15a4745834e28ca39fc9d31132085c4bc47318e6205a239dc2670d991cc60c6818f0aa51cbe1558acb06a5083e0118b28841b13d4517420b841a082c107888e841b21fc106896c8c1307dc304472d845a07f40b4407f80fe3052384c3e90a1a13da373c663161e22fa319c49118b517260c285c88bd3034c617433b8dce1a5419d8708889f0edc3198c81089e17a201ac03500911c961428aaa8e3f04dc09a843e8e3301cc0f8470f810e3212349c54f053115d602f81770d2615d2278c7f1036e25c2276c56719dd105e27884e909da138420b470d85ce2a4a08bca4b0252045c46344d38ac2134a26cc4f509b106c622781b088a314042284309861a0c2220dc4670835121e282848686ef11fc1bb448188fe1202380c47f192502060408c148df707ec11645dd87ae1772372c48f164d1b6e2478b1a8d93123c60c4099891e0262117c48f045d12ae2b08a6e818f123c06344578ac2115a23dc47b09551ad617581990dc9195e07386568d3b23dc437811112ad1a6e47b811d10dd19d6085881283b705dc0ed466b89b613841ba46698a620dd2332c11702262052331c64b17920d3a330c3611661197e2478a628cbb032c05380ad06da2eb232cc1b90ae916b61908525092e16b2112c193044a2f8c5d54645859e0194060859e86131264184464392d22f144e6422d891e08b2320c50b0842108c2a8852f0d6918fe03d878518be154a31ac489086e316a319c501076e2b5465e462f814623ba2e8c1d9029628dc2e8462d92c21fa40dd89968c57142c5b2461b829618ba266c2750999185e24b82831631101e28684068c1f123c588428186420a02237ca7108de288a267c14b099d1176292845c8c1b3014511460987c62a52302c1b912bd17ee086810b10a917d6092811d1189178641d81211009177e47f8b751179177629a8b888adf12142b745d58a0a2b322e6c47f0296324a2e5c2ab1445172625682d503bd169623f8bc68b37139c278859b06e91676231845b087e130a2cdc2db1819) (ReplayFast.packedGroup 6 0xc14632820f006212a40768ba50d350c161078037159e12a41d280ed08ce03ec1d6868286030c1418383008813055420443a585ce2e82107c20f070d0cee4638959025620f218dc2e706350c8e02f8061133d083e01b8b55041e30841918ad309520c44146830d0a810c8e2548311041e2b6c1918c2106730a642a781ca86470c8c175820a864700dc5fc8039041e2b3c2338b550a5a0a2c2a984e101de0ea4328420f841e03fa05dc0bb0182222a107c037159e119c10784e107622d54146831d97f21a0a107c0ff006e2d54296820b05d61bfa0ecc33b03b2018e45c8115126100de33f806301e219fc03180d3006e12a4107838d05c603cc193403780c619fc04280d3013a123c29680f30ace00dc28e85cf063a0f6a01bc0630cfe159c29680850ae20c8c0b78036864b12744a1406380c60e1a0edc4b112b5072e32284b10a1612b42a041c395b6045a0a2c05700ba1f52031cc1f0952018c175854f089a28ec105832500c619fc2b384a905d60e24601820b0386153c0a2859107b60a641d381c0838719fc0e183a307b5070e03182eb0416041a0b7c3a50c2105162a7829480c71c2c2c88a3b089a1c0c018867f006600e4380852d0ace190434a8abf035e0f6c1d283a701c2147c19c81cb038605bc1538013034a051423984e30392154c322806314860b14125838f133e076c4c4470b8e0600c4380867f1846045a381c7010cfe0f6c1d181068a8315044a847018cfe03b4077845388a60c9a37fc28b0aa51bf649e88c7047224da377cc2706b11bb625689f28ae30e1c0698c850712123c17585528a6f15c429b40b5816a030446946e791f6234425688f089e312b44f7406380c613c235fc23f047226b235bc8e7119a08d446946b3849a08b2354c80f109608e4420467f94762cc402884a9063219fa325c64b115e208c094891a8c971aa4325880e8d53048c08e88de8cff092c33f469b8ea619fc2e584ad11f6047443946998aa6021c01b469585c60acc1c4850d15411a0e105803905d619461df86508cff21a4494811d11e119d634d892e89af19143a9810909ae12ac25688fa871f19d4443420f85ce083c1c74675914612b444d4651954e18be50189a5095a28322efc8350bbe042c084880c8acb1594317882d022222e2317c10b0212206204fc62f013e19d4558464b823e2152322ca4d1275190e496810911e90c7628f83a7063919061d183be883f107c624814314910576117815d045518f60ff822e863b03941d2831d09ed18be04f88b28c1731cc305433995fa0ce457d8ca08c5b036412b41d588b611b40ea41c183820724239462b88b611b40e9462388be2cca161c4591a05072e16e82c28387072c0e141db8176076a30dc1091231182e0058c948c0b2fac20a8b1e8beb044408c88ee8bcf047c47e45df90420444456451780ca177a031c0630a2d13c627885168bcb04240898115123d178640784ad102d151e4608547106d13c603384f08bbf0b3c3e645d18316009a255c4ab121d173651784eb168d16b62d6890d0252229a2e5c849121e047446845ad8246047446744ab927604244684117822e21744a4811111cd0dc60c384aa81d3002400680e886b30d6408b83708a77019429d4583826e0c622bec99f05ee26922b2c907107a047446345478256253a2a0c869022223c229dc05710d1145e49c882f108d142e424893b0222234227ec2bb054d135e49484d712a1111614c80d70889092e254824a89e3016441b44d7821223c2268cae701fd13360038048896323ec088887289570b5c29d44958b6a1912240c36b015d11d606484578132029a229c0d7185d111609b80268863159c2b483dc8447123c11184f6882b07145f543cd827a02221e4c0cd18750e660e28c5c872f080c26c4371915623fc088881e86b30d64091810d023e20121acc5df0216042440541d986760764084810f10290cee19d81d90bc10cee40d88a502562412193c32706761ffc17987f686770bd417b89f6864f27cc3fd82f914050c7615381fe860b0c0418282ff10c50b86316804d809a13c214fc07306a1097e06e825e81ab035403c83bc84cf0fa4248847284c7068c266421b80ea0b84189416b827a05ac17283ff14b630940e3420b81ae0e220ecc10b0be90086010821a837b0adc328860b14d106ce0518696813f027c55881090222209a0c7c06d004d00fe0c78026807315f40d98a450d7e082c0d981bd007200fc35b850b144a1184522862b03b21be425c8a8102c213ac516861a83b3052c0ec85e509ca0d4a105c62b0d0606ce10580390a16289423081b3150213ac37381b304ce3392105c1b30e761adc5f08a45079a098a0d9ca45053e1acc10586b7037a07642f385a3053e06cc2858a2508b228ac1d98a450e562b3c1e080dd07310a7e10581bd0d6e142c512847507c60a7c0fb81d9064e178c28b84d2853f082c0de814b0366142c512845908620f0456787068367082c2b081bd007e142c512847514560ecc5228be10c560a7c18e83e30a0e052c381849706420aac1a9872f090218a41bd8621036219040d9896f1786190a18ec20b053e291437f429f8d6e06f40ec85e70b46142c51583b312ed082e0de829f04160f240fb862b148a1a1c1f185250c96134c30e420b853e18ac5f08695092e1adc105429f8c561a8c3158a450d0e)))) (q (q (q (ReplayFast.packedGroup 6 0x231a0afc2c3039a188c52c815e83c30b4c0f0410d8e5204342f388ba8227261c35f88e6821b044c08688a88e5324fc46a810912251c9e16382d10f690dce61d837282f705ec2c6441b847e26020a2c14508361f7a390c4610ed913861b984db09ea2d5a26dc4db09c20dca38ec76106821f021b1c363147905c615d81708def0e141c180268d9f0884540469f832a056a213c42708521b3a32cc0d90711193617584728c7b17cc149424f891e093c2aa40cb81962eba319c50d0aa1094618f82508c5713ac2aa46098a5607e4329414382861cc222fc45f08ce13022d7c48f045e13a6275855288e71384274855285df11cc4cc415585de05544a34585841e23fc09688a4898b00ac2c2448396460202204c4091365106e0a28055107905be5ef83ae8127024c0b742238c56088c0e643ab8756106c470811d10ad106e08f812310210d361a68261023e2052204c7fb133e226c4ea833112510fe60ca81628757209448e812911610ea625e84b718950d360918260867b06e42d78658866302045b4865885df0554393426190b2247c08e88e284bf0b0c61581a4807f0b9401f424180be01643e940b9817202fc43a415582aa179445a811b115508a623084690989083e09081271179072e20a81c5001231720d9c4b70e410556086810911c5026e03981c1006902163b5808501362c0c3a3409b87c2026c0808103184e1cba04dc3e10136281c4aa80c302aa03c43fe805d026616f437a89550ffa017461388f513b6072c0d9864d03722b4c4d141cb8ffa06bc021802b15b621b20abc1a708210556083803107161272072c85911c604444a3409b810a2c0c553408587aa0f8404d8941010a24540ab81008137021408083e102aa0f84042810301ca1cfc287824d0136072c5d8820f04ea1cdc38e825f0e25072e1d683ab0c120bbc1148bb50092296c20d801c82af309c08488d881cb0f8404280e502022a9c0aacc27039503960818101075a0eac19880e50e761472072ca630e5d026e12685cd0ab20a6404d80e1887a17ca042c0e107c20394553850f049a02640428cf881cb03843a383e1154e276c503833d010a33e444f808b068223d44fa834d186227f2042c08507f21932070c3d501c20f84287824d048231cc0728c7703fe18f411680f102ae31cc158831105e5038612080e107c2036c39f831107aa274c3b38cf119ea1a7c0fb84830a060982070c3e10a1e055412680e10a3a31ba0aac3d502a90cf638986f704e61ba20aac24107c2143c6398c77067a14340aa8409198218ca19ecc7305620cf4399872907511cce18889f514021dbc66647298e520eec18f8712867b272c4ed833d13ad1ca61dd87350e261ca439987050a12148c1f1849715d51dbe678827319e909061208b590a1d09061f082410e7e0f543a5828713890f561ea83d10e291dae01c850e8ea71a8c13f86908d3f0c3434f44918ab215542868bc288131244204473f8ea61cfc13b87b28ea71bc4371874984ea1a3239fc6a104e21c1239dc24d0a1d009615982b1004a305a39ac3bb0de11cbe01881d88e4f241408f88c48e4312f40f486f88c9b309c24e41a583d2123432681d3183606940af441b8a5e106a1b8c0c506e11826116864909ea0bb41d742518ac61822127c251049d1c5e2ab822c8e17138427485508e0710fc2a8470187c20eaa37cc07500691bb602587148d3b20ec09488c48d37128c63e469591ea32e4496468391d623ec20588cc84c3068c130467f81a63372328c2eb05ce1322321c2ab0e4d18fe1eb8a868c23196c08b424f849e009a302c2371115165e29a8596893b20e424e88f5022221b22d6c5ad0c0a047c09188188c0b20b409488b88b5b2174473811d124513c62d684f08af315e42e7c5cf0f950cee5688307860e0cea1cec6050c890c1e183839c8c0b045437345cf8a3e2a9a178c80905e1097e13f825e827705d409d45c985ce18fa2b8c0670b9114762478cac89e32114403811f103912c649b88cd0222210a24ec1150232204a239c4f113cd10ee55387ca87530eec39b43a58a1a10ec2a9431d86860c7219cc43b17850c764fc86ed13350be65028b9f134d0bce1798a010ffa0bd44fa42f385f21fd417987f885f30bdc17c89f0862b2234444821110f9083e37c83b90e09058e0ae81628397072c321810f022a22ca0e5c903118604844aa406380c6241c463812112b1018e0318109021e23e2019c033070d00de6328326806700dc0198c270396083c07880f70629083e01b81cb0066309c107865b01f203cc0ec420f839600dc5aa852d0066083c1448103010a15c2107c28d16a9072e01b8acf0ace00cc23181cb01ee034c14c8305187202720e5c037159e118c29680330ace072c07c8299060a153438741cb8066034c0e5820f010a0274182c24d0531083e08181cb806603ac01b8acf08ce0eb418e40339662083c01981cb01ea0c1401b83158cb60762019c033070d0c1e08c8115103100ce01b8acf08b20e542338b15041e00c45aa81cb060a12a41838033050a0a24305831505d6152c50a8c990c090c5601b8acf08b20e54233852d0aa613841d48aa70d390c1e04f83ad154d072e0e582e7060e2e8c18a41cb806e083c1838305162a12a45d2803103950c1e10784a9074a083c0188339060b00dc182828d16aa0e1a182c037162a) (ReplayFast.packedGroup 6 0x7e00f813115ca0a6200fc08b121e042c4248083011e0234003800f02ea1e4c027801f003602b41b68393055e1c2428741758cc203344d3810f0cda243a06fc20301be2b7a0a7c3bb0aed03761758337004d02c642182391031024e049809f8a1e00e436540938a1e14b406e865b051a159c0498175091e2d2c1a681c70a1e05d45a580dd0126027c146865b051208ec0a78591016105d628780dd051a196c0e08174838f0e8c18341c18c7e334411d83d7094a12520bac50f01260a3406e809f0ace071c2c883a3045e13540ba81c101fd071e146850f0cb6124c1448b15150e291c188814f07160bc41398cf10d5217d42a3414f83b2105c1d8409f88ce0e845674093851a143c06e865b029e024c1d383bb051a027a058ca3b089a14b42b3848f0aa60bac1c480d30456071c17e802081270a3428780dd0cb60a142498289096633cc049822f082e0eba049c27319e60e2c0498b4b0ab2127c5ff81e9097d024e0a78cf301260e2c139852d0ace02c4247849f03d21302058c49b0a72154c048831b05d62ffc1c480b103ca12c437e81790a760cca0f2c18b0409053e6798acf08ce107c1d640dd8a1e00e436584930d7a037413d850f007207e4553850103ca053c35c868503ce078c37b844f169607ca259cce309660f5c4ef44c184e6196c18884bf99e21502259c94318f2245c1c58324893f09cc3a4434d869a29aa24ac33b060d0bf617e852d091e2d2c0ae855301a610fa0bac38b02e9124e14286b0891724dc4c7810f0232242c1078842884f0844371418b8316109a0bac0af02ea03fa242c71f0dfd120e572855688db0d34057446380662d2a22dc4d50ac9027e08181010062135404f442987060e1431e4427951a1cb208bc28f022d109621384250dae10a436c44278da6109c3684451891e14c41268b470aa60e1421f420f95a60a620eac11505f105560aa820f03a9073e308829682af055c07a81ce87d30fa42aa444387c611fc245443b81461a0a21ac5111501107e1c583068677022c3368ae50ccd018e19d806280df01bc259440980de110a1b1c06f06c5032e03780ca813701bc04d43a980de0ea20d9c06f0365070603781c087df01bc37c43ed80de1a620b5c06f02d500d6037803487d701bc38743e980de19720e3c06f038d0f2e03784ec873701bc1cd439580de1b6a048c06f0121087e037821e86bf01bc61c434d80de2eb201ec06f0079021e0378086867b01bc1af431b80de13da127c531049d0ba61e584508583118423484c0855314cc252841e853f0824137426382ee05f44ae41cf839e07a40d386cf053108be32d856483ab05540ea85850bca22aa107c11b0b090826271862a83d7036c1a6416f82de284a063c209018d0756087820e83a30e0c0e8418d831a10d20e9c48504c5074626d874e8327017c19e4175800e2faa037c06f0a1d05b605e8482829f09d42b7406f80de053c27384df02da035c2e4817500de05b406b814f00f2139c26f85530ae60c620bac06f029e01e42b6816c829f05d4037816d09ce137c0a786b50aa60a3c037414f80de03ec0a7846308b6131c07c83ef01f611b40e983e909e608bc0b0875501de33c4204414f88da116c0e9854f029e0a7a0b6c16d02eb116c1ca85ce82db01bc07c853c80df05b427384df0326154c03782eb0a2607440ba857883a313cc117822d01a607aa0bac16d0eb6139c26f81930aa60ba422d8a2500de0fbc1f681d101a60efc5fe817483a305b427384df0326154c03782eb0be6144a0c9c4df08b628942e7819300de153c60880fd03aa0a7a0c9c24d03a205b40c98ac0853f14fc1f487a10fa21d0c3b4878883a301bc0b6819701b21c340c9816d08b6137c0378a250a9e118c260829f0551064e0b6806f0a9e118c249831b00de118c0b6854f09261d6c3df8cf10f421d8c10b878882db074403784e709be154c0c982e708b6118c261846d174205b2154c3ef07da0efc5fe80fe8327116c23184c703a214640c9416d83a6053c0b641d18d2601ba0c9c53f07d2190a0bac53f0efe1efc3c487630ee21e5c0bf849516e505b6236845b03a214fc15483e90a4101be294819301a21cec03782c1020501be0c9816d01fa034427384df0aa205d41de808300de14da168c24d0e7d05d61de806f14f505b60c9853f08b605b40ba839501e2147c553872882eb064c079816d8a7e0b0439a82c1032630440ea845b09be289423684f315020b4425f824d02da1cfc3c587330f0e05d43e642c18326116c07e87e3072a10ea0c9c5450efe0fa427384df0aa20fac0c9868f15c612a417484bf0b3a03d4397846d08b60fbc0e9849f0f2209540b686870cda166c160872703bd16760c980ff0b3a0ba455d459d80ea09542ce83108a8b14fc28f845b072a2a9c38e419388c615141448c690e961afa0a7c53f0552116c1f78193029d151639e82d109ce2d1c0b68c070e62151239ec4bf0ef6019c3ba473b849a3272393c7270a7d1cd63bd82f50e791cce3bb80c30f3d151639787cd0a891cc629f86870f1e0d043ab42d18a7e0b3c16887b88e5f1d7c3be47298f760bd43a045458a7e0aa42a246bf8a7e1ea41a0875c8a7b14fc154853c8d6f0654116468782fa05dc3c14543870e0212290c5430a421a1a0dbc7f312ea06dc4cc4443896a110a311c6b7046e106a2f3c0b70182)) (q (ReplayFast.packedGroup 6 0x1a2a087c41b11a503160448a4716562a6c30640bf919206ec3ed40978032025c109803e812f08d411b828f051a025c3728b2b050602243578b6d038e233204bc27d0d61006600c80bf051e08d44454019910a0a3444a8a8d0032025c0e3887904b60a3c445828d028209ac1158427110102fe1468894812f0a3444a8877051e1812030c06111cd023e13482031649020e27a84eb06e61362030c239130d016621c855880ab029c056832d011a0f2a01fc059007e006602c801911b601844298055023a025c3f84061806201643d187f100c2017c0a4405980f2276404789d100b2224400c88db017e250c0848917064a2b4c00f80830082087205fc07913b20164448833f13ba0c0c04789d100f2276402c889119c2006446d8041043a047c0b5828b1391023e03c805918623382041c17702fa2614546897080f301e44ea80bf010602fc00c808e817f006446d8917017e04244a140bf922e006446d811d16f2214a047cadb064901e61738079122e006405f88da80f32fe462c807880b30164062808f13aa006446d811d14f2214a064c0f70bd20c9a047c05901f2277404782f70fe103160758916817f0474185409781da245a047c0f700b101e600c832480b3006446d894300b2006407989dd01e21fc41928c5905ee275202cc109122d00fe09d8942803300fc4a1801913be338c087808f122d00fe26a803f00b2275400c818700f2245c041c0ed01de1fc417b89dc80f3276444880bf0692275416983810c2616d437a8097018a081c07d8ce10a1e1fc4098853100c20a3c5c782e105420094200840280b3016401f80f9164a003c1568ce080b300fc26a80c4807f03243d1818706ca0d9c1ad89d1038e245c17f82e700f22a940b98b25001e0034003808d010607fc17a8891139e0b1c0e089ab017a065c146801f007e2dcc4b8834303120e444ee89850e1203ec0b087f1035e15d201fc01f058e16dc2d5803f00b20f3a0cbc9c9032e0a4a0e0c1c7122e00644ef828b0381065e0cb85d1135608d44c242ff8032277c0c3836513a20bfc4ea42f585c6322c38483908383049c4e44187819202ac2bd89170032277c003806b024a214a00cc6610f4600640c387f100aa018402f8853029327540a48996830f070407d80f7018b22444ec833f13b900664ec81c100321fc407b81c101f6277419f8890803300644e8836b184e1e546704019866e245c19189ab13b2031416581870b0216ac00c85b10b6e18945c781af09aa22446708b73012e25c41038b8d004a2fcc02089e107e22614205842e830f0c8c4d581c10192060c0c3816b132e278417a878513a90c8e0e0828b13920c8c42983370246245a19bc1c703810bd617a89ce86470704035800715c907060e0838b0382309c4a18917021633dc429416b935605fc0b589708383070426a836106da3384248850e83830704573891683830f9c26a84d08277017402b83cf0fe100fe4d585c70fe201e43d1801f00be060c0e085ab13c20b1c16589cf13b2035c62a803f032a26144b882e1027605341f8820714ca1b2433f85e90a620faa0b5c9ab0f4605e40c18187130a265c0b589e08617313c42942dd85ba0d74105430381de245a17dc2e704150a6e27d838884c30b9c1c4421d81660b2c2ad414987520c4204ac261005f00bc0928121101500be40f812b115500b6298848f049a10a42aa4005805a1bcc19083b50ed600140d38cb30556187c01785f9192211ec2468738800b0014383402f8556141c30f861d0b461394301867306a60d1c10b8576800b025430085f7000a08741fa86f302920fcc0fb802d035e141c19083b51956121c185834505f6018410b82d70b3e1bd45c78043005e32a210ec0950c520d4a0d0c1f704e6087204ac619199500b637986a30ed6133c39b400586421bcc28383e30ac20aac1da847f06ee198c1a785d50b4a18a431882d30c32181c5d48487061600b404a80050c2a0f1c1c0400580c216cc021830305fe188414d81a100090c2e19083b50556121c05f834485fb06ac071826a85e310a41c183850a9e290c4ca84ca837b0c7c1f2852703790b265cb8221032a11342ab4087810e02720d2c1e905260a5c07d81a481ab1c8406a8510856b021c66242af825222d208ac1151065090e0818243020d07fe24781ff063508be24c830d0615081649e8911021e26ea0f2c8e5023a216a0bac34d06ce2cc2040c1fb0d6501fe32f80fe803f007c49d808103ca172c53c801f127601fc07b87e901f215f203fc01f127602040f285cb00fe00c43f4407f910e007c49d808103ca2344487811f13320a2c4c9899700fe16dc00f893b010207942e588d1121e047c4cc828b132604844d3823912fa29e4546899f064625840ba8b8a83cb007c49d80ed0fd207944d2820505ee267a102c01f127608145fc89a0840b007c49d80eb110e079419f89a483cb007c15a41d9842616e403f41318a62155450c836e8103076426a8887026218ec4c98997038e243c0408b7b03ca0d844d085bb0be20dac4ce82cb069202f41c041e58192071c48780a7000e269c092806b109107660e3890f0192029c0038999026e048c0278848838f032433641c1830e163200fc01f0262142c56d84aa82eb0b4c16482cf134226744cd835d0f29007e00f89a70232043c424890f0262023e0458ae5041d) (ReplayFast.packedGroup 6 0x123c0058651060a035c14d848484df0f5c11d8b1506750996126808c84bf022425c828684b70ee4375412182fa090a041c6950242020a0b5c31f0a460f4c0b5417787c605da127c02300360e1412742578cb600c40e642558032007a11ecae706fa2b92038ca61183601c211bc9ad17aa239a023c047082104760058c2a806f04dc01b40cf926223e408e8870806f00dc1c380cf0ace14b4046824d0a9a0ad2067c38701f200dc067808d049a15242a680870ad210c43a38140846b0eec0e042318e360f0c388403781f203ac01b826d16e207963a383dd0281032600c871f007a10d201bc28701f203dc2f4803701f2018c18c80c88283085c505412b8c9a082a03ac0750ad90456095811482470bac54e411f8c9613c42568141024620ac08f85e0824704a409188b6828313c432584ad03ca0502098c76b026108963b58cf484431dac39f421d8ed6190210bc76b154d08563b58bb0841f1dac39141ff8ed61bc20f6c76b0e0907ae3b5871283a31dac36f41c18ed61b820d8c76b0db906b63b586a0832f1dac36a416f942206a40b78a7f04dd062e1018012831315a40434125925e282c092886e807300e418a41878ed62ada0c0c0f901d60eba0bec76b077d05de18f8505012d05ce4da89b9067e222a0b5c50915d5059e0e2871882bf004c19584fc812b07ac04a82af105104860908125102505762eb824882a707140c881b30e310526297841c828703bc30540b3816615c20a0c921123612b4486413b83a2290a093c0270b0e1ada03fc07f0a1d03ce07580f28227116c07f410f83361ada081c43f099100be017812d025e049c4014083904e04ac459401d950e2c5400e40719656057a01cc21512c6085c4d44025804a069c01c850f01da09ac540828b041100e6012803901ae01c40d380df01da29ac5408b3701060e1a01cc025034e00e40768a80809323d44c58239136d00e627a82030402012463a802517a600e4076803117ee33945538694809303ec012c46b004a1d141df4025821e0094121823d004a11ac09b81a718c20c640818ce519120bca012c1a7047a073401282210276069c11e81cd004a0884540874501ce089455140258532044c02481a7047a07341048a8101d603bc3728025064d04ee1458a208227069c630831081e703cc042410f80920c140248c4501d631c2024c113021e1b940d3804909d6103c5404113834e012427581cd047a08c4540810f02060a640e38bed003e04ec0738ce5022623e209dc03f0fda2604262884e822f23e44dd81138472263a024c1a718c208f40e682c3022e08c416f84410092044c26a813b141e23ec09089328277044c087840e822f044c081813b039901260d38c61058608f40e6856b0842045c16f8419046204f42478c71072a02441528048827731c40a9839501e603ac071832b0a85045e0d38c61047a1092089c1a718c208f40e682c3021e1b9411882df0882044c06f8117164a23ec4de82391321045e0e6823d0586069c630810f0dca08c416f842482270a64087c1cd047a1d140d38c1b04422884540810f0516039c551410f9062034412b410385860a145c98b1c8203002c28740e1928a186c46e405f80ce017c3fd40c38a5a18ca058cbc3199e1322052c3e30a0607dc2b1831f0b4e068203fc00b0609018e031871f00c62aac145800b09922fe42ac406380fe002c01c803f060a0a64031849f0d1209c4356407f8e4a1ac2031c2550946002c34d816700fe01d41de400b8016024c555403d89c613a2005c063001600e41df803d050e039c052403d807a0232055c27b011902961f08a7c813b138c0a140978ac61822047c289022d01fe126807e811b0234149407f83d2097a034c56b07350196058884e80c700640f7800b00ca01a4121807f02020f841c5806280ff07bc0f484cd190901a601e8019052a07b4032800b07b207a401c848f00d2309c06985e90be6038404785a908e60fb4160845f0c922ddc081820f050e0f8432b8aa7093901a60ae84370b5d019600c800b010901260718012807b07bc12a8289001607a400c803d00ca2afc0248069000e02ac1ac403d84aa09341ec809d06be001c027803c80cb07bc12a800b0072006403280ff16ce018a01ec08501e61bba005c3d903da07a40f780390032114429886f70016290c12a843d0e061c2c01e84bd096e0b6c1f78a390cd6298c032c0ff0c82041a01ec53103de07b437b800b04aa1c0c2718a43087a0a2455c81e908a206c41a4803900320b0451085390e960b444df893f1382259c4e380c300ca06045a1400b80320a540f781ed0dee1564219843d097612d4298855503d20f6400c800b156a0dbc143803d04ca00d403f403d957a1022005c2870016004607383de801707bc0f686f70ab210fc327800b050e02941048531150212e423881ab00261244153400b83da07bc37b855909760f6425a803d086610f40f4801906d60afc55e800b002210240d682650ac9023600c829480ef0ae41ba4019803213540758077051e0a3404685ad0eb20222047c7850e1a1562046c623022501860e3808e8033023400c828f051a025c01f810f031611d4030410f84261a9a062c0410d55025e046828f051a26b2046c28f051a025c01f80c5038e2c9404682691222096c35840c5851a0a3c04b80c5021d04c635786e104ee))) (q (q (ReplayFast.packedGroup 6 0x84c609800106fe0572005c0b500062a344218179038a1f5400c814503d206bc41e80c1007e002440082130002175c6098249059a0b1c29c8873172a217a004c4d5000f0024003811100060a2432d8a8d00c9002600c88c7000600240e287db00ba06bc05a85e70cb6206401580430dea30a2004c65b016a005400b88cd02f2006446380090fb601742f387cd01260a1c00c801500121f6c0018191051200a4005802711e223cc62982d711f500a600c830700f607bc2a082f7061e2b8447b40278322002c32388f0802f2a340014015803202d40018191002a00840f8818f04722a342584015803202d400181ef04722a3402884b080170b1416982d5059e009c47981db11d2034c1ff83f88013001c00180b50512030c0188009151a019400584ef02a5002e02b81110032179c466817911e22f341f884a90266145c2df88e90c4e0ffc47d82d5085a104c34140098a2a002420a40078032000c14483cd0df9000e05a82890032035c003800b002a005c00187df009e00a437e808900122faa027c019000e0a2405a80d70016005400b80030fbe01cc01f893504221e044a980a105a60b2c4a8894b183a01dc0378a50805302d400c800701ae002c00a801700061f7c03982c50f020334013807f0332254416a895a800724d40bf803f0422000c2eb80410491002e00c80070512002c116822b03fa091c26a86fc801702d400c80070512002c07182590175002e05a8019000e24d401f821103fe002c01f8019000e24d40dd87df0f02035c018883d00b601fc4a8400b81260a1c00c8007126a00fc0dd87df016a05fc0058b03007e24d4108817f03761f7c005825b12ad002e07a80fd120e05b443d4007801600a405d80b5007e08440ff800b007e02d410880e902fe001c05a80c10665001e01f80290126035c098800701ce287c02740078126097c003404f807e002c05a82110d4a00a6144822d03f602ea003c09305120a1c37d80290032044c00380d717d5001e00c8093050e06ac54084eb09c6001c0148565016a00fc0058211014e2404062402981260a1c12c80e9016a00fc005801900da00c4027802901ba06ec3ee80ff0212135405f40e98cb600640a280d70a76015c3a8807f836607c45d040038b861bd410881bb0006010a005c0d701d2196c41f8117003201fc00580b5007e13544408213018903a601080e9107e01b4569804f1212001c08480a7119103a608888c90cda042c48440d7816a0a2400c81af03c607a405d825904ae038c07480c100ae035c01f80f10426220426a811782222322078c057018209640d7803f04f217ac61440d7807e08440bf82790bda17642e284dd0492035c0a8814d058a14e4215813907e21124123899081d300fc41f821104f217b42e280d7029a04e4123884281c700fc49a821104f217b42e280d7029a04e4123893681bb084413c85ed0bde17142d9814d00861f9206bc21114a902ee0498286816b0a2405a87ed003224f405d80d70062213c085891118460a2405a87ed01ea03c40b940d7927a26ec102811901ad02d61448019016a02ee469893d093604245698910816b0a2401f8019127a017405a81330b7a1bd406e81bb12ca06440d785c1012613540b182870dca2a3462e8b05130200240068a8b109e02ec08c89ba817702bc3cc848106d20db44d8831b02f60ff44de40b58176135405a40dd971e010c488802b01af2b4c42740c38322059a03bc47108d2118404d404d80ee013435c4077809a2d541e08a9b00ee00cc36282b70186103431c85ff0611030e210842301861b0a03bcaab0d8d013603b86b104ca035c03b8cd50a5a16540468253039e00fc5bc8067003216b4161801f01d2127c0d6815b0099035e04f803f0ace14b45aa836107d2123c03b809183e61ac203bcb5500ee0d84296859508d22aac54d833b047a0a7a03bc07703862db203bc52d0b2a11a42b38b71026e2cb4595808d144202440718a4300aa13d403b8012807700ec02740bd85061a2a050c93d12a60dc44ad407983da09fc0e04037806e01540464037826e00dc02a837b01ae0e1c059805f0066018c296807904160bac57e855309f22cd40d8855d014101e61c3805f0a5a018c01980dd00aa0f042c9823108ce04ac1d8405f870e037402a805f01f611340eb84730e02079202fc0790032007c1c3853901ba00dc02a82fb04160b14175805f136626f448887ed030a12b40c9405f803e017c0c18117042602f412485ab0bb5045e00f8879071e064c3eb40dd81de03b417d845281af0a1406b8117024612e407780e701ba0502091c44d02d1045e14280d716f6015408b80dd850a0f8206bc3c108d61d1a059c05501ae03742d7405597f201541c3807901ae006402a803702460a2c2a6824d04a604dc61d818d02922dec00f84c9048a02cc0cd86e7047e2b120c6ca8d02d206345398b2b0441066e5bd8b2f0dae10ec35d40b3846e279c4f780b31129028635d81bd0dad01560cd824d0032048c145805480cf03b401885ac80ab007c24784c900aa087c3d789e713de0bbc0ba806705aa061447380a103bd087e247860d0ad62cf40fd833d06c62fb41804055891e035c2b38a9b0b2e14d42ca805506ae2de422c821f080a09f20cdc1370336094c59b427d884a27bc47d812910e5066e37b862c8247066c09b812284e3) (ReplayFast.packedGroup 6 0x8c126854d0a9230d43178c350cb200ac17183eb0035008e126803300aa30d400082430cb2072c17184070e9627b410b823507762c0c24b81eb03fe065c0f683e302d5006e18e8100801f07b4012801b183e003c5eb81ea801f07ac0518c1f006600b45bd8951015e003c0568023057a02a41c581eb01460f44017892907a2159c2fd810b0b1e08bc3a6886108da17f41a584f9012d00be477838b16f602a4493894f0216219a016cc1f11da0e2c5bd80a9124a25340858864804b009401380d0804b02d407a40219606143c0d38b0900de011c27580070182100c521401f81aa0c14016808b00be2bba00dc24b00c5006610b80828007004c1458001001a15ac00184b90032156401e847300be0e0c540853116fe11a40d3870902c2006c16e8419062e0674222401b8026000c1458019007a2a04006800100fe29f467280208033000c009828b026e04d400c81fb188a043c0408ac3024e31b401b80588033006c0018019026e04d4009828b14fa003401284d5005e00dc00f8209007500be2b5853109c2152c0434025820a00c410b8124803f0f545bd80ce8037000c00c8a7d02f900660098003003209b414580f90036000407d801f007e307c18689290ff6226c19889b28037004c14580030191006600683de8007071c009828b0002003400c80e701de04dc09a80eb01da000c00d83df19ca0094010869f15ee06d410a80488043156405082f8803303ac00c801305160034001800101ce03bc07681cd042e00e417086808033004c1458bed038e14e4000813d01de03b400c80e7042d006600f801900421fac426897f098a26a200cc7d90032235a010c183016e08e444181d91305006e04580cd0c8e156200cc813098a232a009c0130032143c00d801101ce03bc07580ed16563114046825300e2056c0db802e80270a5c00d800d01ce0f7c01080d50036010c580811b00262c72017c21513d90086569801b801a0bf400d806b00c200bc010816f07bd008617e801b00d6006403084f1026e09ac23082690406138c02b8b3d03522874008800d01f203ec1208021053a18dc09f81b7005e0f840b8835d0572098c1d583130172192c18681e08043006c03082fd00d600bc09a8137003209ac2388269040613d42758057001a0a9c010805b07c20b9408a83f6804309ac23882fd003609a427a8057054e04dc04e8020803709ac234846104d2080c50e856b00a603fc0188359014e006c01a405384d6135402983588043023406a80bb052d0046033827b012a09ec0338011143a2cf41348203001a09ec08c80bd022209dc08680a715ca0082008cadb04f60044573808c8023003413d80670022010a033c0ab003209ec006806100ce095401f82fd00e201ac05e81b90225046e573866d0043008414841198506070208bc4ad003d045619c8a8882271f5409487da82132b4c02140f582fa085c60f8a02808301040e886c108f20ba2072c0d500b9018e031850e81a301040e840bb851e0342021c04301c9025606a8296808703d4021880b023222f202dc11f017500be01780948027143c1018483014e0e2c5958a5f05fa080c006801300b60a8c0328a590125039608480e482230a0c35741098cca1a72081c707065e1a8a080c38f00b903f616181cd04ce302a07ac043023604bc40240f1832a15fa074c1c10de61a8c237872a81c7125c0e9868481af0024250402d805a035c5a740dd865232ec5e840278952009a06bc2710d8d035608086c681a712a41a84047808e1b1a064c0c90d8d034606a86c6819b040c36340b181621b1a016c02d0d8d018e03186c6818b0bc436340c3834a1b1a060c1570d8d02fe08e86c6817708a436340b589520892050c4a90b0502762548354804312a4010409389523002045c71f0d8d022631a86c680ff1444363407d95721b1a03dc5a90d8d01de52986c680e710dc363406f891a1b1a036c4890d8d019625484a680bb1324363405b8406080415d8396801b003428740578402062a028c0d10311013e275809c808704b408a402b8ad2085a014c26500020c12005c5310a1a02342aa83a50002002a013c04d050a0004296826f19e60ca41eb823b0bba2c541bc8adb0b32050c07a8299062201f409d4007800e0a6200bc24d0c9e06042e640158a460942006c2850099002e1c18444801305dc33d400780020232001c6e5050d000632d8003000e0f3405a803f01260a2400c8001002a0024143800d02ea2c040df8b7c80130064003800301260a2400484d5050e1b9400584b9073203fa005c0170032024c14380e719ca2562004c019007e02d400183cd00020a240608057021604640048027001605e456380170915009e4958a09002f024c00882868013001c00b800909aa227200bc0b5000e000c1e6817909aa2212004c0010232042c02b80b50182001c00488791142022c240858b112d00563c0878d0182015c085811902f21dcc3e78c230f8e002c3b28c2706d6162c3db400d819a29ac22b80148017084c3e6837f0665000605a8003000e006441e80010ea2064401f80930512005c26a828702c62004372821318ba002c0068a6b10d5005e0a281530a7500560068c5c80170dc443983ff0682217a000c0b5003220f406080070006064401f81af03ce07140a287d5151a210c0bc800b10c60f2443584d51002)) (q (ReplayFast.packedGroup 5 0x594338819f1921004e003844b0016000c000800707c607040f581ff092e05aa001c01d000e0fc428783290026000c0008259013e002c00382ab0e96141428783f10776077400f80248007000412c80030032088400385050016096402581028033002c0038003000209643a585050a1e007c07181028007002c2878531065200042b18007038206b40d18003003e0bb424b865501b60ebc05a83b30885000e00581ad038200040ff83c5174d0006287800b0032000400f80030042001c04f86a7099e1a12000c0070556039c53e83c116060ecc0088001004602040a3855f013d008e005800705560fc407484550cfa19e427285a115e607fc51181ac8027322415882b305b219dc33440018026000400180070556039c53e8b03074215a41f8851b01be2c2427184eb004600a42a88c8902ea321467b85de8053037c0d384b9178603f4022803102be177c049806880472c2427584e301be146c073801b015e0b242a881cd178600c42ef401980460064005874b01aa081c0f6800707e20eec05884cf05561a44012c2870186278a00cc00b0e0e001c0f684ff0031008e005800703da1b8c225801e800f143c04f80230d860074012800b01aa02fc044807300f6051c02e874b04360b0c01486cd0d0a1a9c28182770d7207d40ac867b0ba6086412280070ab100a603d80bf01aa01cc02e821b00da01dc20984650a1a14c403e8553018a0fac14580ff020e04841d180dc8047008c04f4027803a009628080188047002c00e85010032007a00ec00b0d9900661dd8616801f28dc0d0400b8016018a006c1770bc5002e01f800d001e002c013850e801700340118535091e159c2878b4b049a093c30780290736002c00e8b79016603e407580188047008c012804d0081009601183db0b1e0004006848f0ace00941b0835d06ae0aa42878305049a183c1c1813716f202cc00580f101f203ac07b82230cea0b8410a402596960102011c00d07ae003e231850e801b0034048800e803700dc00d4007806e001a00dc00701b2098400d8c3501c9006e1c3802301b2094c51d8c3b0a9a152400d803300aa30d40be856901960094000802b07460422015c001049a01442b480ff02aa07241cf83a101360c6c027814900c900962a4854d003605f42b480cb01b2098402a8c350056009417c402b80aa036400d82610a9215340be8569019630d41ce40238a9a152406c801b04c2015461a817d0ad2032c01186450dce0754012c21d09ad008e51d80d2801300245f2401b81b2006c1c682e3044e015461a83270046031c01881db0a82023c08b402381b20cd400dc055049a006c03a82428037) (ReplayFast.packedGroup 4 0x4f800b0012000c287801100020edc003801f000a14941404003801600041db80070012143c00f800500060f8c37181f50a4a134c1194009804e027a000c0010d79000e00086bd0016111c0e0852504b201e4000820f064207e4003850507c6194c33d825c8003002c0038009001a052c001800100261c540f5800f095d004e0058007001200340a580010346004c12c82070442141c1f1852b063e029422e81c0801b002c009800104b200241038221000e141c0d6804b0d450026005850f0026000c0008259000e003400f8017002a1a8c3a980090d2d005e005850f001a007c0018001000e070406b81ea802b002c0008275000e1414001801502ee1bb200ac66f1701003600580130006000400386f30dd207fc346800d095d004e009850f002e005407c820d0031005600580170766000412c874b0006004c06380150036001c15585050a1e09341f8801d028e08ac38b828701e62f0c070401d8016001c23b83fb0abe18a40e08187142e115200cc00b002e000c009850f049a026428e80ef07c20ec200bc00b0006006c009850f049a026428e8017010900560058013003e143a009c00b0006000412c8007002607040f581ff0a46005403c867b030e1622009c01300021a9c0fb82730016001c23e84ff00de00041dd814f0e96)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17635 : (runProg 6 (evenMask 217) (s17635,get4 s17635 0) p17635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h38 h48 h64 h78 h87 h91 h94 h96 h102 h103 h106 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4225 u23 23) u48 48) u87 87) u112 112)
  have u66 := (R (R (R (R Z4226 u23 23) u48 48) u87 87) u112 112)
  have u3 := (R (R (R (R Z4227 u23 23) u48 48) u87 87) u112 112)
  have u67 := (R (R (R (R Z4228 u23 23) u48 48) u87 87) u112 112)
  have u27 := (R (R (R (R (R Z5215 u23 23) u48 48) u87 87) u91 91) u112 112)
  have u39 := (R (R (R (R (R Z5261 u23 23) u48 48) u87 87) u103 103) u112 112)
  have u42 := (R (R (R (R (R Z5270 u23 23) u48 48) u87 87) u106 106) u112 112)
  have u37 := (R u53 (R u39 (R u38 Z1874 38) 39) 53)
  have good : Claims4 f s17635 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6900 u64 64) u128 128),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u121 Z1279 121),Z7837,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2605,Z3707⟩,⟨⟨(R u1 Z392 1),(R (R Z7094 u64 64) u128 128),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u15 Z1569 15),(R u53 Z2760 53),(R (R Z5057 u23 23) u87 87)⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z7299,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,(R u39 Z1984 39),(R u57 (R u42 Z2952 42) 57),(R (R Z5567 u48 48) u112 112)⟩,⟨⟨(R u4 Z986 4),(R (R Z7587 u64 64) u128 128),(R u4 Z986 4),(R u4 Z986 4)⟩,(R Z2267 u48 48),(R Z3209 u94 94),(R (R Z6348 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6924,(R u68 Z171 68),(R u68 Z171 68)⟩,Z1317,Z2666,Z3739⟩,⟨⟨(R u27 (R u15 Z499 15) 27),(R (R Z7171 u64 64) u128 128),(R u27 (R u15 Z499 15) 27),(R u27 (R u15 Z499 15) 27)⟩,(R u65 Z1694 65),(R u117 Z2833 117),(R (R Z5176 u48 48) u112 112)⟩,⟨⟨(R u15 Z718 15),Z7368,(R u15 Z718 15),(R u15 Z718 15)⟩,(R u57 (R u42 Z2089 42) 57),(R u57 Z3010 57),Z5827⟩,⟨⟨(R u53 Z1030 53),(R (R Z7681 u64 64) u128 128),(R u53 Z1030 53),(R u53 Z1030 53)⟩,Z2323,Z3331,(R (R (R Z6566 u64 64) u94 94) u128 128)⟩⟩,⟨⟨⟨Z228,Z6965,Z228,Z228⟩,(R u27 Z1363 27),Z2713,Z3803⟩,⟨⟨(R u4 Z563 4),Z7196,(R u4 Z563 4),(R u4 Z563 4)⟩,(R Z1815 u67 67),(R Z2906 u128 128),(R (R Z5289 u23 23) u87 87)⟩,⟨⟨(R u65 Z849 65),(R Z7450 u94 94),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u42 Z2151 42),(R Z3075 u64 64),Z6014⟩,⟨⟨Z1105,(R Z7736 u94 94),Z1105,Z1105⟩,Z2401,Z3472,Z6674⟩⟩,⟨⟨⟨(R u4 Z347 4),Z7016,(R u4 Z347 4),(R u4 Z347 4)⟩,Z1472,(R u117 Z2741 117),Z3860⟩,⟨⟨(R u78 Z632 78),Z7260,(R u78 Z632 78),(R u78 Z632 78)⟩,(R u68 Z1857 68),(R u121 Z2933 121),(R (R Z5312 u23 23) u87 87)⟩,⟨⟨(R Z915 u66 66),(R (R Z7511 u64 64) u128 128),(R Z915 u66 66),(R Z915 u66 66)⟩,Z2222,(R u57 (R u53 Z3122 53) 57),Z6154⟩,⟨⟨(R Z1208 u32 32),(R (R (R Z7768 u64 64) u94 94) u128 128),(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R (R (R Z2452 u79 79) u103 103) u112 112),Z3591,Z6803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6907 u94 94),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1290,(R (R Z7847 u64 64) u128 128),Z1290,Z1290⟩,Z2611,Z3716⟩,⟨⟨(R u65 Z422 65),Z7124,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u96 Z1637 96),(R u117 Z2780 117),(R (R Z5071 u23 23) u87 87)⟩,⟨⟨(R u15 Z706 15),(R (R Z7319 u64 64) u128 128),(R u15 Z706 15),(R u15 Z706 15)⟩,(R u39 (R Z1998 u37 37) 39),(R u57 (R u42 Z2956 42) 57),Z5573⟩,⟨⟨(R u68 Z999 68),(R (R Z7622 u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,(R (R Z2290 u106 106) u112 112),(R Z3234 u64 64),(R (R Z6398 u64 64) u128 128)⟩⟩,⟨⟨⟨Z175,Z6929,Z175,Z175⟩,Z1330,Z2677,Z3775⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z7178 u94 94),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,Z1712,Z2859,(R (R Z5204 u23 23) u87 87)⟩,⟨⟨(R u15 Z722 15),(R (R Z7387 u64 64) u128 128),(R u15 Z722 15),(R u15 Z722 15)⟩,(R u121 Z2121 121),(R u57 (R u27 Z3014 27) 57),(R (R Z5841 u48 48) u112 112)⟩,⟨⟨(R u117 Z1067 117),(R Z7693 u94 94),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2342,Z3353,Z6582⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u102 102),(R (R Z6981 u64 64) u128 128),(R (R Z277 u66 66) u102 102),(R (R Z277 u66 66) u102 102)⟩,(R Z1420 u32 32),Z2718,Z3827⟩,⟨⟨(R u68 Z577 68),(R (R Z7214 u64 64) u128 128),(R u68 Z577 68),(R u68 Z577 68)⟩,(R u4 Z1825 4),(R Z2910 u128 128),(R (R (R (R Z5295 u23 23) u48 48) u87 87) u112 112)⟩,⟨⟨Z879,(R (R Z7460 u64 64) u128 128),Z879,Z879⟩,Z2189,Z3088,Z6038⟩,⟨⟨Z1118,(R (R (R Z7740 u64 64) u94 94) u128 128),Z1118,Z1118⟩,(R u39 Z2415 39),Z3531,(R (R Z6697 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z361 68),(R (R Z7026 u64 64) u128 128),(R u68 Z361 68),(R u68 Z361 68)⟩,(R Z1496 u94 94),(R u117 Z2745 117),Z3873⟩,⟨⟨(R Z651 u79 79),(R (R Z7271 u64 64) u128 128),(R Z651 u79 79),(R Z651 u79 79)⟩,(R u68 Z1863 68),(R u121 Z2937 121),(R (R Z5383 u48 48) u112 112)⟩,⟨⟨(R (R (R Z964 u67 67) u87 87) u91 91),(R Z7523 u94 94),(R (R (R Z964 u67 67) u87 87) u91 91),(R (R (R Z964 u67 67) u87 87) u91 91)⟩,Z2228,(R u121 (R u117 Z3148 117) 121),Z6174⟩,⟨⟨(R u96 Z1223 96),Z7789,(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R u121 (R u117 Z2538 117) 121),Z3596,(R (R Z6828 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6912,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1299,Z2639,Z3722⟩,⟨⟨(R u65 Z430 65),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u96 (R Z1653 u94 94) 96),(R u117 Z2786 117),(R (R Z5108 u48 48) u112 112)⟩,⟨⟨(R u15 Z710 15),(R (R Z7352 u64 64) u128 128),(R u15 Z710 15),(R u15 Z710 15)⟩,(R (R (R Z2077 u102 102) u103 103) u112 112),(R u121 Z2977 121),(R (R Z5798 u48 48) u112 112)⟩,⟨⟨(R u68 Z1008 68),(R (R Z7632 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R (R Z2294 u106 106) u112 112),Z3257,(R (R Z6490 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z6936 u94 94),(R u65 Z202 65),(R u65 Z202 65)⟩,(R Z1340 u94 94),Z2693,Z3782⟩,⟨⟨Z546,Z7183,Z546,Z546⟩,(R (R (R Z1763 u66 66) u102 102) u106 106),Z2882,(R (R (R (R Z5228 u23 23) u48 48) u87 87) u112 112)⟩,⟨⟨Z758,(R (R Z7396 u64 64) u128 128),Z758,Z758⟩,(R u121 Z2128 121),(R u121 Z3028 121),(R (R Z5846 u48 48) u112 112)⟩,⟨⟨Z1082,(R (R Z7717 u64 64) u128 128),Z1082,Z1082⟩,Z2347,Z3375,(R (R Z6626 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R (R (R Z332 u67 67) u79 79) u87 87) u103 103),(R Z6998 u94 94),(R (R (R (R Z332 u67 67) u79 79) u87 87) u103 103),(R (R (R (R Z332 u67 67) u79 79) u87 87) u103 103)⟩,Z1436,(R u53 Z2726 53),Z3835⟩,⟨⟨(R u68 Z586 68),(R (R Z7237 u64 64) u128 128),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u4 Z1833 4),(R u57 Z2920 57),(R (R Z5299 u23 23) u87 87)⟩,⟨⟨(R Z890 u2 2),(R (R Z7478 u64 64) u128 128),(R Z890 u2 2),(R Z890 u2 2)⟩,Z2212,(R Z3099 u128 128),(R (R Z6100 u64 64) u128 128)⟩,⟨⟨Z1125,(R (R (R Z7753 u64 64) u94 94) u128 128),Z1125,Z1125⟩,(R u39 (R u15 Z2419 15) 39),Z3563,(R (R Z6710 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z371 68),(R (R Z7035 u64 64) u128 128),(R u68 Z371 68),(R u68 Z371 68)⟩,Z1505,(R u117 Z2751 117),Z3877⟩,⟨⟨(R u78 Z683 78),(R (R Z7282 u64 64) u128 128),(R u78 Z683 78),(R u78 Z683 78)⟩,(R (R Z1919 u102 102) u103 103),(R u121 Z2942 121),(R (R Z5401 u48 48) u112 112)⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z7530 u64 64) u94 94) u128 128),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,Z2237,(R Z3180 u64 64),(R (R Z6290 u64 64) u128 128)⟩,⟨⟨(R Z1231 u87 87),Z7805,(R Z1231 u87 87),(R Z1231 u87 87)⟩,Z2560,Z3613,(R (R (R Z6847 u64 64) u94 94) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z6916 u64 64) u128 128),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,Z1310,Z2660,Z3733⟩,⟨⟨(R u78 Z472 78),Z7160,(R u78 Z472 78),(R u78 Z472 78)⟩,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R u53 (R u39 Z2809 39) 53),(R (R Z5165 u48 48) u112 112)⟩,⟨⟨(R u15 Z714 15),Z7362,(R u15 Z714 15),(R u15 Z714 15)⟩,(R (R Z2081 u103 103) u112 112),(R u57 Z3000 57),(R (R Z5818 u48 48) u112 112)⟩,⟨⟨(R u68 Z1015 68),(R (R Z7659 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R Z2319 u37 37),(R Z3261 u128 128),(R (R Z6532 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6942,(R u65 Z212 65),(R u65 Z212 65)⟩,(R u27 Z1349 27),Z2706,Z3791⟩,⟨⟨(R u4 Z555 4),(R (R Z7187 u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1793,Z2897,(R (R (R (R Z5278 u23 23) u48 48) u87 87) u112 112)⟩,⟨⟨Z811,Z7428,Z811,Z811⟩,(R u42 Z2140 42),Z3052,Z5871⟩,⟨⟨Z1090,(R (R Z7729 u64 64) u128 128),Z1090,Z1090⟩,(R u38 Z2356 38),Z3418,Z6654⟩⟩,⟨⟨⟨(R u4 Z340 4),Z7006,(R u4 Z340 4),(R u4 Z340 4)⟩,Z1447,(R u117 Z2737 117),Z3841⟩,⟨⟨(R u68 Z592 68),(R Z7254 u94 94),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u68 Z1848 68),(R u57 Z2929 57),(R (R Z5304 u23 23) u87 87)⟩,⟨⟨Z908,(R (R Z7487 u64 64) u128 128),Z908,Z908⟩,Z2217,(R Z3103 u128 128),Z6126⟩,⟨⟨Z1182,(R (R (R Z7762 u64 64) u94 94) u128 128),Z1182,Z1182⟩,(R (R Z2448 u103 103) u112 112),Z3583,Z6760⟩⟩,⟨⟨⟨(R u68 Z378 68),(R (R Z7067 u64 64) u128 128),(R u68 Z378 68),(R u68 Z378 68)⟩,(R (R Z1521 u14 14) u32 32),(R u53 Z2755 53),Z3882⟩,⟨⟨(R u78 Z691 78),(R (R Z7291 u64 64) u128 128),(R u78 Z691 78),(R u78 Z691 78)⟩,(R u38 Z1942 38),Z2946,(R (R Z5559 u48 48) u112 112)⟩,⟨⟨(R u4 Z978 4),Z7554,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2241,(R Z3205 u128 128),Z6318⟩,⟨⟨(R u57 (R u27 Z1248 27) 57),(R (R Z7817 u64 64) u128 128),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,Z2582,Z3675,Z6871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6901,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u121 Z1280 121),(R (R Z7839 u64 64) u128 128),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2607,Z3710⟩,⟨⟨(R u65 Z415 65),Z7103,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u27 (R u15 Z1572 15) 27),(R u53 (R u38 Z2761 38) 53),(R (R Z5065 u23 23) u87 87)⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z7303,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,(R u39 Z1985 39),(R u57 Z2953 57),(R (R Z5568 u48 48) u112 112)⟩,⟨⟨(R u4 Z987 4),(R Z7593 u94 94),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2276,Z3211,Z6350⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6926,(R u68 Z172 68),(R u68 Z172 68)⟩,Z1322,Z2667,Z3741⟩,⟨⟨(R u27 (R u15 Z512 15) 27),(R (R Z7172 u64 64) u128 128),(R u27 (R u15 Z512 15) 27),(R u27 (R u15 Z512 15) 27)⟩,(R u65 Z1698 65),(R u117 Z2834 117),(R (R Z5177 u48 48) u112 112)⟩,⟨⟨(R u15 Z719 15),(R (R Z7369 u64 64) u128 128),(R u15 Z719 15),(R u15 Z719 15)⟩,(R u57 (R u42 Z2091 42) 57),(R u57 Z3011 57),Z5837⟩,⟨⟨(R u53 Z1032 53),Z7682,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2325,Z3337,(R (R (R Z6568 u64 64) u94 94) u128 128)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R (R Z6970 u64 64) u128 128),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,(R u27 Z1367 27),Z2714,Z3806⟩,⟨⟨(R u4 Z564 4),Z7198,(R u4 Z564 4),(R u4 Z564 4)⟩,(R (R Z1816 u67 67) u103 103),(R Z2907 u128 128),(R (R (R (R Z5292 u23 23) u48 48) u87 87) u112 112)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u42 Z2154 42),Z3076,(R (R Z6026 u64 64) u128 128)⟩,⟨⟨Z1108,(R Z7737 u94 94),Z1108,Z1108⟩,(R u39 Z2412 39),Z3489,(R (R Z6685 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z351 4),(R (R Z7021 u64 64) u128 128),(R u4 Z351 4),(R u4 Z351 4)⟩,Z1473,(R u117 Z2742 117),Z3861⟩,⟨⟨(R u78 Z633 78),Z7262,(R u78 Z633 78),(R u78 Z633 78)⟩,(R u68 Z1859 68),(R u121 Z2934 121),(R (R Z5333 u48 48) u112 112)⟩,⟨⟨(R Z916 u66 66),Z7518,(R Z916 u66 66),(R Z916 u66 66)⟩,Z2223,(R u57 (R u53 Z3123 53) 57),(R (R Z6166 u64 64) u128 128)⟩,⟨⟨(R u96 Z1219 96),Z7772,(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R u57 (R u53 Z2512 53) 57),Z3593,(R (R Z6805 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6908,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1293,(R (R Z7850 u64 64) u128 128),Z1293,Z1293⟩,Z2623,Z3718⟩,⟨⟨(R u65 Z424 65),(R (R Z7127 u64 64) u128 128),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u96 Z1638 96),(R u117 Z2781 117),(R (R Z5072 u23 23) u87 87)⟩,⟨⟨(R u15 Z707 15),(R (R Z7331 u64 64) u128 128),(R u15 Z707 15),(R u15 Z707 15)⟩,(R u39 (R Z2001 u37 37) 39),(R u121 Z2973 121),Z5576⟩,⟨⟨(R u68 Z1002 68),Z7627,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R (R Z2291 u106 106) u112 112),(R Z3235 u64 64),(R Z6410 u94 94)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6930,(R u1 Z176 1),(R u1 Z176 1)⟩,(R Z1335 u94 94),Z2680,Z3776⟩,⟨⟨(R (R Z543 u67 67) u91 91),Z7179,(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,(R u42 (R u38 Z1729 38) 42),Z2865,(R (R Z5205 u23 23) u87 87)⟩,⟨⟨(R u15 Z723 15),(R (R Z7391 u64 64) u128 128),(R u15 Z723 15),(R u15 Z723 15)⟩,(R u121 Z2123 121),(R u57 (R u27 Z3015 27) 57),(R (R Z5842 u48 48) u112 112)⟩,⟨⟨(R u117 Z1069 117),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2344,Z3355,Z6585⟩⟩,⟨⟨⟨(R u39 (R u15 Z296 15) 39),Z6986,(R u39 (R u15 Z296 15) 39),(R u39 (R u15 Z296 15) 39)⟩,(R u96 Z1431 96),(R u53 Z2721 53),Z3829⟩,⟨⟨(R u68 Z580 68),Z7223,(R u68 Z580 68),(R u68 Z580 68)⟩,(R u4 Z1827 4),(R Z2911 u128 128),(R (R (R (R Z5296 u23 23) u48 48) u87 87) u112 112)⟩,⟨⟨Z882,(R (R Z7473 u64 64) u128 128),Z882,Z882⟩,Z2191,Z3092,Z6042⟩,⟨⟨Z1121,(R Z7745 u94 94),Z1121,Z1121⟩,(R u39 (R u15 Z2416 15) 39),Z3546,(R (R Z6698 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z365 68),(R (R Z7030 u64 64) u128 128),(R u68 Z365 68),(R u68 Z365 68)⟩,(R Z1497 u94 94),(R u117 Z2747 117),Z3874⟩,⟨⟨(R u78 Z679 78),(R (R Z7277 u64 64) u128 128),(R u78 Z679 78),(R u78 Z679 78)⟩,(R u68 Z1864 68),(R u121 Z2938 121),(R (R Z5390 u48 48) u112 112)⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R Z7527 u94 94),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,Z2233,(R u121 (R u117 Z3149 117) 121),Z6213⟩,⟨⟨Z1224,(R (R Z7790 u64 64) u128 128),Z1224,Z1224⟩,(R u121 (R u117 Z2544 117) 121),Z3599,Z6835⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z6913,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,Z1300,Z2646,Z3726⟩,⟨⟨(R u65 Z431 65),Z7142,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R u117 Z2788 117),Z5109⟩,⟨⟨(R u15 Z711 15),(R Z7353 u94 94),(R u15 Z711 15),(R u15 Z711 15)⟩,(R (R (R Z2078 u102 102) u103 103) u112 112),(R u121 Z2979 121),(R (R Z5800 u48 48) u112 112)⟩,⟨⟨(R u68 Z1010 68),(R (R Z7642 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2295,(R Z3258 u128 128),(R (R Z6492 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6937,(R u65 Z206 65),(R u65 Z206 65)⟩,(R u27 Z1342 27),Z2697,Z3784⟩,⟨⟨(R u4 Z548 4),Z7184,(R u4 Z548 4),(R u4 Z548 4)⟩,(R (R (R Z1764 u66 66) u102 102) u106 106),Z2891,(R (R Z5229 u23 23) u87 87)⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z7397 u64 64) u128 128),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,(R Z2131 u106 106),(R u121 Z3036 121),(R (R Z5848 u48 48) u112 112)⟩,⟨⟨Z1084,(R (R Z7722 u64 64) u128 128),Z1084,Z1084⟩,Z2348,Z3376,(R (R Z6628 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R (R (R Z333 u67 67) u79 79) u87 87) u103 103),(R (R (R Z7000 u64 64) u94 94) u128 128),(R (R (R (R Z333 u67 67) u79 79) u87 87) u103 103),(R (R (R (R Z333 u67 67) u79 79) u87 87) u103 103)⟩,(R u96 Z1438 96),(R u53 Z2729 53),Z3837⟩,⟨⟨(R u68 Z587 68),(R (R Z7247 u64 64) u128 128),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u4 Z1836 4),(R u57 Z2921 57),(R (R Z5300 u23 23) u87 87)⟩,⟨⟨Z895,(R (R Z7482 u64 64) u128 128),Z895,Z895⟩,Z2213,(R Z3100 u128 128),Z6110⟩,⟨⟨(R Z1126 u94 94),(R Z7756 u94 94),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u15 Z2420 15),Z3566,Z6722⟩⟩,⟨⟨⟨(R u68 Z372 68),(R (R Z7036 u64 64) u128 128),(R u68 Z372 68),(R u68 Z372 68)⟩,Z1507,(R u117 Z2752 117),Z3878⟩,⟨⟨(R u78 Z685 78),(R (R Z7286 u64 64) u128 128),(R u78 Z685 78),(R u78 Z685 78)⟩,(R u38 Z1935 38),(R u121 Z2943 121),(R (R Z5402 u48 48) u112 112)⟩,⟨⟨Z970,Z7536,Z970,Z970⟩,Z2238,(R Z3181 u64 64),(R (R Z6292 u64 64) u128 128)⟩,⟨⟨Z1235,(R (R Z7807 u64 64) u128 128),Z1235,Z1235⟩,Z2573,Z3620,(R (R Z6855 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),Z6917,(R u68 Z168 68),(R u68 Z168 68)⟩,Z1311,Z2661,Z3735⟩,⟨⟨(R u78 Z478 78),(R (R Z7162 u64 64) u128 128),(R u78 Z478 78),(R u78 Z478 78)⟩,(R Z1680 u37 37),(R u53 Z2817 53),(R (R Z5172 u48 48) u112 112)⟩,⟨⟨(R u15 Z715 15),Z7364,(R u15 Z715 15),(R u15 Z715 15)⟩,(R (R Z2082 u102 102) u112 112),(R u57 Z3001 57),(R (R Z5819 u48 48) u112 112)⟩,⟨⟨(R u68 Z1016 68),(R (R Z7666 u64 64) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2320 u37 37),Z3263,(R Z6533 u94 94)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6943,(R u65 Z213 65),(R u65 Z213 65)⟩,(R u27 Z1352 27),Z2707,Z3795⟩,⟨⟨(R u4 Z557 4),(R Z7192 u94 94),(R u4 Z557 4),(R u4 Z557 4)⟩,Z1805,Z2898,(R (R Z5281 u23 23) u87 87)⟩,⟨⟨(R u1 Z814 1),(R (R Z7433 u64 64) u128 128),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u42 Z2141 42),Z3072,Z5954⟩,⟨⟨Z1093,(R (R Z7731 u64 64) u128 128),Z1093,Z1093⟩,(R u42 (R u38 Z2365 38) 42),Z3420,Z6658⟩⟩,⟨⟨⟨(R u4 Z341 4),Z7007,(R u4 Z341 4),(R u4 Z341 4)⟩,Z1450,(R u117 Z2738 117),Z3854⟩,⟨⟨Z599,(R (R (R Z7256 u64 64) u94 94) u128 128),Z599,Z599⟩,(R u68 Z1851 68),(R u121 Z2930 121),(R (R Z5307 u23 23) u87 87)⟩,⟨⟨(R Z911 u66 66),(R (R Z7488 u64 64) u128 128),(R Z911 u66 66),(R Z911 u66 66)⟩,Z2219,(R Z3104 u128 128),(R Z6130 u94 94)⟩,⟨⟨(R (R Z1203 u23 23) u32 32),(R Z7763 u94 94),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,(R (R (R Z2449 u79 79) u103 103) u112 112),Z3585,(R (R Z6763 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z379 68),(R (R Z7081 u64 64) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1553,(R u53 (R u38 Z2756 38) 53),Z3883⟩,⟨⟨(R u78 Z693 78),(R (R Z7292 u64 64) u128 128),(R u78 Z693 78),(R u78 Z693 78)⟩,(R u38 (R Z1945 u37 37) 38),(R u57 Z2948 57),Z5564⟩,⟨⟨(R u4 Z980 4),(R (R Z7556 u64 64) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2242,(R (R Z3206 u94 94) u128 128),Z6326⟩,⟨⟨(R u121 Z1268 121),(R (R Z7822 u64 64) u128 128),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2585,Z3677,(R (R Z6873 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z6902,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R Z1282 u91 91),(R (R Z7841 u64 64) u128 128),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2608,Z3712⟩,⟨⟨(R u65 Z418 65),(R (R Z7106 u64 64) u128 128),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u96 Z1583 96),(R u53 Z2762 53),(R (R (R (R Z5066 u23 23) u48 48) u87 87) u112 112)⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z7304,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,(R u39 Z1986 39),(R u57 (R u42 Z2954 42) 57),(R (R Z5570 u48 48) u112 112)⟩,⟨⟨(R u4 Z989 4),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2278,(R Z3232 u64 64),Z6358⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6927,(R u68 Z173 68),(R u68 Z173 68)⟩,Z1328,Z2668,Z3756⟩,⟨⟨Z523,Z7173,Z523,Z523⟩,(R u65 Z1700 65),(R u117 Z2843 117),(R (R Z5200 u23 23) u87 87)⟩,⟨⟨(R u15 Z720 15),Z7383,(R u15 Z720 15),(R u15 Z720 15)⟩,(R u57 (R u42 Z2093 42) 57),(R u57 (R u27 Z3012 27) 57),(R (R Z5838 u48 48) u112 112)⟩,⟨⟨(R u117 Z1056 117),(R (R Z7684 u64 64) u128 128),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2334,Z3341,Z6577⟩⟩,⟨⟨⟨(R u78 Z262 78),Z6973,(R u78 Z262 78),(R u78 Z262 78)⟩,Z1394,Z2715,Z3808⟩,⟨⟨(R u4 Z566 4),Z7199,(R u4 Z566 4),(R u4 Z566 4)⟩,Z1818,Z2908,(R (R (R (R Z5293 u23 23) u48 48) u87 87) u112 112)⟩,⟨⟨Z859,Z7453,Z859,Z859⟩,(R u42 Z2157 42),(R Z3078 u64 64),(R (R Z6028 u64 64) u128 128)⟩,⟨⟨Z1114,(R Z7738 u94 94),Z1114,Z1114⟩,Z2413,Z3491,(R (R Z6686 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z352 4),Z7022,(R u4 Z352 4),(R u4 Z352 4)⟩,Z1487,(R u117 Z2743 117),Z3862⟩,⟨⟨(R u78 Z634 78),Z7263,(R u78 Z634 78),(R u78 Z634 78)⟩,(R u68 Z1860 68),(R u121 Z2935 121),Z5334⟩,⟨⟨Z917,(R (R Z7521 u64 64) u128 128),Z917,Z917⟩,Z2224,(R u121 (R u117 Z3136 117) 121),(R (R Z6168 u64 64) u128 128)⟩,⟨⟨Z1221,Z7784,Z1221,Z1221⟩,(R u57 (R u53 Z2518 53) 57),Z3594,(R (R Z6817 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6909,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1294,(R (R Z7851 u64 64) u128 128),Z1294,Z1294⟩,Z2634,Z3719⟩,⟨⟨(R u65 Z427 65),(R Z7133 u94 94),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u96 Z1640 96),(R u117 Z2783 117),(R (R Z5081 u48 48) u112 112)⟩,⟨⟨(R u15 Z708 15),Z7334,(R u15 Z708 15),(R u15 Z708 15)⟩,(R u39 (R u38 Z2033 38) 39),(R u121 Z2974 121),(R (R Z5789 u48 48) u112 112)⟩,⟨⟨(R u68 Z1004 68),(R (R Z7629 u64 64) u128 128),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R Z2292 u106 106),Z3237,(R (R Z6448 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z6931 u64 64) u128 128),(R u1 Z180 1),(R u1 Z180 1)⟩,(R Z1336 u94 94),Z2689,Z3778⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u91 91),Z7180,(R (R (R Z544 u67 67) u79 79) u91 91),(R (R (R Z544 u67 67) u79 79) u91 91)⟩,(R (R (R Z1760 u66 66) u102 102) u106 106),Z2878,(R (R Z5206 u23 23) u87 87)⟩,⟨⟨(R u15 Z724 15),Z7392,(R u15 Z724 15),(R u15 Z724 15)⟩,(R u121 Z2125 121),(R u121 Z3026 121),(R (R Z5843 u48 48) u112 112)⟩,⟨⟨(R Z1070 u87 87),(R (R Z7704 u64 64) u128 128),(R Z1070 u87 87),(R Z1070 u87 87)⟩,Z2345,Z3357,(R (R Z6597 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R (R Z328 u67 67) u79 79) u87 87),Z6988,(R (R (R Z328 u67 67) u79 79) u87 87),(R (R (R Z328 u67 67) u79 79) u87 87)⟩,(R u96 Z1433 96),(R u53 Z2722 53),Z3830⟩,⟨⟨(R u68 Z581 68),(R (R Z7226 u64 64) u128 128),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u4 Z1828 4),(R u57 Z2914 57),(R (R (R (R Z5297 u23 23) u48 48) u87 87) u112 112)⟩,⟨⟨(R Z885 u2 2),Z7474,(R Z885 u2 2),(R Z885 u2 2)⟩,Z2198,Z3094,Z6077⟩,⟨⟨(R Z1123 u94 94),(R Z7746 u94 94),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u15 Z2417 15),Z3547,(R (R Z6700 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z366 68),Z7031,(R u68 Z366 68),(R u68 Z366 68)⟩,(R Z1498 u94 94),(R u117 Z2748 117),Z3875⟩,⟨⟨(R u78 Z680 78),Z7278,(R u78 Z680 78),(R u78 Z680 78)⟩,(R u117 Z1914 117),(R u121 Z2940 121),(R (R Z5397 u48 48) u112 112)⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R Z7528 u94 94),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,Z2234,Z3158,(R (R Z6232 u64 64) u128 128)⟩,⟨⟨(R u96 Z1226 96),(R (R Z7793 u64 64) u128 128),(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R u121 (R u117 Z2550 117) 121),Z3601,(R (R Z6838 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z6914,(R u4 Z154 4),(R u4 Z154 4)⟩,Z1302,Z2649,Z3729⟩,⟨⟨(R u42 Z450 42),(R (R Z7144 u64 64) u128 128),(R u42 Z450 42),(R u42 Z450 42)⟩,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R u53 Z2807 53),Z5111⟩,⟨⟨(R u15 Z712 15),(R Z7359 u94 94),(R u15 Z712 15),(R u15 Z712 15)⟩,(R (R Z2079 u102 102) u103 103),(R u121 Z2981 121),(R (R Z5801 u48 48) u112 112)⟩,⟨⟨(R u68 Z1012 68),(R Z7649 u94 94),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z2316 u37 37),(R Z3259 u128 128),(R Z6494 u94 94)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6938,(R u65 Z207 65),(R u65 Z207 65)⟩,(R u27 Z1346 27),Z2700,Z3786⟩,⟨⟨(R u4 Z551 4),Z7185,(R u4 Z551 4),(R u4 Z551 4)⟩,Z1765,Z2892,(R (R Z5230 u23 23) u87 87)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z7410 u64 64) u128 128),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,(R u42 Z2137 42),(R u121 Z3037 121),(R (R Z5849 u48 48) u112 112)⟩,⟨⟨Z1087,(R (R Z7726 u64 64) u128 128),Z1087,Z1087⟩,(R u42 (R u38 Z2353 38) 42),Z3413,Z6634⟩⟩,⟨⟨⟨(R u4 Z335 4),Z7003,(R u4 Z335 4),(R u4 Z335 4)⟩,(R u96 Z1439 96),(R u53 Z2732 53),Z3839⟩,⟨⟨(R u68 Z589 68),(R Z7248 u94 94),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u4 Z1837 4),(R u57 Z2922 57),(R (R Z5301 u23 23) u87 87)⟩,⟨⟨Z897,Z7483,Z897,Z897⟩,Z2215,(R Z3101 u128 128),Z6114⟩,⟨⟨(R Z1127 u94 94),(R (R (R Z7758 u64 64) u94 94) u128 128),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u39 (R u15 Z2421 15) 39),Z3575,(R (R Z6730 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z373 68),Z7044,(R u68 Z373 68),(R u68 Z373 68)⟩,Z1509,Z2753,Z3880⟩,⟨⟨(R u78 Z687 78),Z7287,(R u78 Z687 78),(R u78 Z687 78)⟩,(R u38 Z1937 38),(R u121 Z2944 121),Z5406⟩,⟨⟨(R u4 Z973 4),(R (R Z7538 u64 64) u128 128),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2239,Z3183,Z6302⟩,⟨⟨(R u57 (R u27 Z1239 27) 57),Z7812,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,Z2576,Z3629,Z6860⟩⟩⟩,⟨⟨⟨⟨(R u68 Z169 68),Z6920,(R u68 Z169 68),(R u68 Z169 68)⟩,Z1313,Z2663,Z3737⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R (R Z7166 u64 64) u128 128),(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,(R u65 Z1689 65),(R u53 (R u39 Z2818 39) 53),(R (R Z5173 u48 48) u112 112)⟩,⟨⟨(R u15 Z716 15),Z7365,(R u15 Z716 15),(R u15 Z716 15)⟩,Z2083,(R u57 Z3002 57),(R (R Z5821 u48 48) u112 112)⟩,⟨⟨Z1018,(R (R Z7672 u64 64) u128 128),Z1018,Z1018⟩,(R Z2321 u37 37),Z3321,(R Z6549 u94 94)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z6945 u64 64) u128 128),(R u65 Z214 65),(R u65 Z214 65)⟩,(R u27 Z1353 27),Z2709,Z3799⟩,⟨⟨(R u4 Z560 4),Z7193,(R u4 Z560 4),(R u4 Z560 4)⟩,(R (R Z1813 u67 67) u103 103),Z2901,(R (R (R (R Z5285 u23 23) u48 48) u87 87) u112 112)⟩,⟨⟨(R u65 Z840 65),(R (R Z7443 u64 64) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u42 Z2147 42),(R Z3073 u64 64),Z5970⟩,⟨⟨Z1098,(R (R Z7732 u64 64) u128 128),Z1098,Z1098⟩,(R u78 Z2384 78),Z3470,(R (R Z6669 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z7008 u64 64) u128 128),(R u4 Z345 4),(R u4 Z345 4)⟩,Z1455,(R u117 Z2739 117),Z3858⟩,⟨⟨(R u15 Z615 15),Z7257,(R u15 Z615 15),(R u15 Z615 15)⟩,(R u68 Z1853 68),(R u121 Z2931 121),(R (R Z5308 u23 23) u87 87)⟩,⟨⟨(R Z913 u66 66),Z7492,(R Z913 u66 66),(R Z913 u66 66)⟩,Z2220,(R u57 (R u53 Z3110 53) 57),Z6134⟩,⟨⟨(R (R Z1204 u23 23) u32 32),(R (R (R Z7765 u64 64) u94 94) u128 128),(R (R Z1204 u23 23) u32 32),(R (R Z1204 u23 23) u32 32)⟩,(R (R Z2450 u79 79) u112 112),Z3586,(R (R Z6778 u64 64) u128 128)⟩⟩,⟨⟨⟨Z384,Z7091,Z384,Z384⟩,(R u27 (R u15 Z1565 15) 27),(R u53 Z2758 53),Z3884⟩,⟨⟨(R u78 Z696 78),(R Z7297 u94 94),(R u78 Z696 78),(R u78 Z696 78)⟩,(R u38 (R Z1949 u37 37) 38),(R u57 (R u42 Z2949 42) 57),Z5565⟩,⟨⟨(R u4 Z982 4),(R (R Z7577 u64 64) u128 128),(R u4 Z982 4),(R u4 Z982 4)⟩,(R u42 Z2245 42),(R (R Z3207 u94 94) u128 128),Z6330⟩,⟨⟨(R u121 Z1270 121),Z7827,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2601,Z3683,Z6878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z6905,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1288,Z7843,Z1288,Z1288⟩,Z2610,Z3713⟩,⟨⟨(R u65 Z421 65),(R (R Z7117 u64 64) u128 128),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R (R Z1605 u79 79) u87 87) u91 91),(R u53 (R u38 Z2763 38) 53),(R (R Z5067 u23 23) u87 87)⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z7306 u64 64) u128 128),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,(R u39 Z1995 39),(R u57 Z2955 57),(R (R Z5571 u48 48) u112 112)⟩,⟨⟨(R u4 Z990 4),(R (R Z7604 u64 64) u128 128),(R u4 Z990 4),(R u4 Z990 4)⟩,(R (R Z2289 u106 106) u112 112),(R Z3233 u64 64),(R Z6362 u94 94)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z6928,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,Z1329,Z2671,Z3763⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),Z7176,(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,Z1706,(R (R Z2857 u87 87) u103 103),(R (R (R (R Z5201 u23 23) u48 48) u87 87) u112 112)⟩,⟨⟨(R u15 Z721 15),Z7385,(R u15 Z721 15),(R u15 Z721 15)⟩,(R u57 Z2095 57),(R u57 Z3013 57),(R (R Z5839 u48 48) u112 112)⟩,⟨⟨(R u117 Z1058 117),(R (R Z7686 u64 64) u128 128),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2336,Z3352,Z6581⟩⟩,⟨⟨⟨(R u78 Z268 78),Z6976,(R u78 Z268 78),(R u78 Z268 78)⟩,(R u27 Z1398 27),Z2717,Z3823⟩,⟨⟨(R u68 Z574 68),(R (R Z7201 u64 64) u128 128),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u4 Z1822 4),(R Z2909 u128 128),(R (R (R (R Z5294 u23 23) u48 48) u87 87) u112 112)⟩,⟨⟨Z864,Z7458,Z864,Z864⟩,(R u42 Z2161 42),Z3086,Z6034⟩,⟨⟨Z1115,(R Z7739 u94 94),Z1115,Z1115⟩,(R u15 Z2414 15),Z3493,(R (R Z6688 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z353 4),Z7024,(R u4 Z353 4),(R u4 Z353 4)⟩,(R Z1495 u94 94),(R u117 Z2744 117),Z3868⟩,⟨⟨(R u78 Z635 78),(R (R Z7264 u64 64) u128 128),(R u78 Z635 78),(R u78 Z635 78)⟩,(R u68 Z1862 68),(R u121 Z2936 121),Z5336⟩,⟨⟨(R u27 Z932 27),(R Z7522 u94 94),(R u27 Z932 27),(R u27 Z932 27)⟩,Z2225,(R u121 (R u117 Z3142 117) 121),Z6170⟩,⟨⟨(R u96 Z1222 96),(R (R Z7786 u64 64) u128 128),(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u57 (R u53 Z2524 53) 57),Z3595,Z6826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6911,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1296,(R (R Z7852 u64 64) u128 128),Z1296,Z1296⟩,Z2635,Z3721⟩,⟨⟨(R u65 Z428 65),(R Z7134 u94 94),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u96 Z1649 96),(R u117 Z2784 117),Z5082⟩,⟨⟨(R u15 Z709 15),(R (R Z7342 u64 64) u128 128),(R u15 Z709 15),(R u15 Z709 15)⟩,(R u38 Z2042 38),(R u121 Z2976 121),(R (R Z5796 u48 48) u112 112)⟩,⟨⟨(R u68 Z1006 68),(R (R Z7631 u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R Z2293 u112 112),Z3256,Z6474⟩⟩,⟨⟨⟨(R u1 Z181 1),Z6934,(R u1 Z181 1),(R u1 Z181 1)⟩,(R Z1337 u94 94),Z2690,Z3780⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u91 91),Z7182,(R (R (R Z545 u67 67) u79 79) u91 91),(R (R (R Z545 u67 67) u79 79) u91 91)⟩,(R (R Z1762 u66 66) u106 106),(R Z2880 u64 64),(R (R Z5207 u23 23) u87 87)⟩,⟨⟨(R u15 Z725 15),(R (R Z7394 u64 64) u128 128),(R u15 Z725 15),(R u15 Z725 15)⟩,(R u121 Z2126 121),(R u121 Z3027 121),(R (R Z5845 u48 48) u112 112)⟩,⟨⟨Z1076,(R (R Z7711 u64 64) u128 128),Z1076,Z1076⟩,Z2346,Z3373,(R (R Z6600 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R (R Z329 u67 67) u79 79) u103 103),(R (R Z6991 u64 64) u128 128),(R (R (R Z329 u67 67) u79 79) u103 103),(R (R (R Z329 u67 67) u79 79) u103 103)⟩,Z1435,(R u53 Z2725 53),Z3833⟩,⟨⟨(R u68 Z583 68),Z7229,(R u68 Z583 68),(R u68 Z583 68)⟩,(R u4 Z1831 4),(R u57 Z2918 57),(R (R Z5298 u23 23) u87 87)⟩,⟨⟨(R Z887 u2 2),Z7476,(R Z887 u2 2),(R Z887 u2 2)⟩,Z2210,Z3098,(R (R Z6098 u64 64) u128 128)⟩,⟨⟨(R Z1124 u94 94),(R (R (R Z7747 u64 64) u94 94) u128 128),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u39 Z2418 39),Z3550,(R (R Z6708 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z367 68),(R (R Z7033 u64 64) u128 128),(R u68 Z367 68),(R u68 Z367 68)⟩,Z1499,(R u117 Z2750 117),Z3876⟩,⟨⟨(R u78 Z682 78),Z7280,(R u78 Z682 78),(R u78 Z682 78)⟩,(R u117 Z1917 117),(R u121 Z2941 121),(R (R Z5399 u48 48) u112 112)⟩,⟨⟨(R (R (R Z968 u67 67) u87 87) u91 91),(R Z7529 u94 94),(R (R (R Z968 u67 67) u87 87) u91 91),(R (R (R Z968 u67 67) u87 87) u91 91)⟩,Z2236,(R Z3179 u64 64),Z6234⟩,⟨⟨(R u96 Z1228 96),(R (R Z7796 u64 64) u128 128),(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R u121 (R u117 Z2551 117) 121),Z3602,(R Z6845 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),Z6915,(R u4 Z156 4),(R u4 Z156 4)⟩,Z1305,Z2659,Z3732⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R (R Z7157 u64 64) u128 128),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R u53 Z2808 53),(R (R Z5158 u48 48) u112 112)⟩,⟨⟨(R u15 Z713 15),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u15 Z713 15),(R u15 Z713 15)⟩,(R (R (R Z2080 u102 102) u103 103) u112 112),Z2999,(R (R Z5817 u48 48) u112 112)⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2318,(R Z3260 u128 128),(R (R Z6530 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6940,(R u65 Z208 65),(R u65 Z208 65)⟩,(R u27 Z1347 27),Z2703,Z3789⟩,⟨⟨(R u4 Z554 4),Z7186,(R u4 Z554 4),(R u4 Z554 4)⟩,(R u39 Z1782 39),Z2895,(R (R Z5234 u23 23) u87 87)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z7422 u64 64) u128 128),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,(R u42 Z2138 42),(R u121 Z3039 121),(R (R Z5852 u48 48) u112 112)⟩,⟨⟨Z1088,Z7727,Z1088,Z1088⟩,(R u42 Z2354 42),Z3417,(R (R Z6652 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z7004,(R u4 Z339 4),(R u4 Z339 4)⟩,(R Z1444 u91 91),(R u53 (R Z2736 u37 37) 53),Z3840⟩,⟨⟨(R u68 Z590 68),(R Z7253 u94 94),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u4 Z1838 4),(R u57 Z2927 57),(R (R Z5303 u23 23) u87 87)⟩,⟨⟨Z899,(R (R Z7485 u64 64) u128 128),Z899,Z899⟩,Z2216,Z3102,Z6122⟩,⟨⟨(R Z1128 u94 94),(R Z7760 u94 94),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2439,Z3582,(R (R Z6747 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z377 68),(R (R Z7052 u64 64) u128 128),(R u68 Z377 68),(R u68 Z377 68)⟩,Z1518,(R u53 Z2754 53),Z3881⟩,⟨⟨(R u78 Z689 78),(R (R Z7289 u64 64) u128 128),(R u78 Z689 78),(R u78 Z689 78)⟩,(R u38 Z1939 38),(R u121 Z2945 121),(R (R Z5552 u48 48) u112 112)⟩,⟨⟨(R u4 Z976 4),(R (R Z7545 u64 64) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2240,(R Z3184 u64 64),(R Z6310 u94 94)⟩,⟨⟨(R u57 Z1242 57),(R (R Z7814 u64 64) u128 128),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2581,Z3671,(R (R Z6862 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z170 68),Z6923,(R u68 Z170 68),(R u68 Z170 68)⟩,Z1316,Z2665,Z3738⟩,⟨⟨Z493,Z7167,Z493,Z493⟩,(R u65 Z1692 65),(R u53 (R u39 Z2820 39) 53),(R (R Z5174 u48 48) u112 112)⟩,⟨⟨(R u15 Z717 15),Z7367,(R u15 Z717 15),(R u15 Z717 15)⟩,(R u57 (R u42 Z2086 42) 57),(R u57 (R u27 Z3003 27) 57),(R (R Z5822 u48 48) u112 112)⟩,⟨⟨Z1023,(R (R Z7677 u64 64) u128 128),Z1023,Z1023⟩,Z2322,Z3323,(R Z6550 u94 94)⟩⟩,⟨⟨⟨Z225,(R (R Z6958 u64 64) u128 128),Z225,Z225⟩,(R u27 Z1358 27),Z2710,Z3801⟩,⟨⟨(R u4 Z561 4),Z7194,(R u4 Z561 4),(R u4 Z561 4)⟩,(R (R Z1814 u67 67) u103 103),Z2904,(R (R Z5286 u23 23) u87 87)⟩,⟨⟨(R u65 Z845 65),(R Z7444 u94 94),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u42 Z2149 42),(R Z3074 u64 64),Z6006⟩,⟨⟨Z1103,(R Z7735 u94 94),Z1103,Z1103⟩,(R (R (R Z2395 u102 102) u106 106) u112 112),Z3471,(R (R Z6670 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z7015 u64 64) u128 128),(R u4 Z346 4),(R u4 Z346 4)⟩,Z1469,(R u117 Z2740 117),Z3859⟩,⟨⟨(R u78 Z631 78),Z7259,(R u78 Z631 78),(R u78 Z631 78)⟩,(R u68 Z1854 68),(R u121 Z2932 121),(R (R Z5310 u23 23) u87 87)⟩,⟨⟨(R Z914 u66 66),Z7509,(R Z914 u66 66),(R Z914 u66 66)⟩,Z2221,(R u57 (R u53 Z3116 53) 57),Z6150⟩,⟨⟨(R (R Z1207 u23 23) u32 32),(R (R (R Z7767 u64 64) u94 94) u128 128),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,(R (R (R Z2451 u79 79) u103 103) u112 112),Z3589,(R (R Z6792 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z7092,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u27 Z1566 27),(R u53 (R u38 Z2759 38) 53),Z3885⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z7298,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,(R u39 Z1982 39),(R u57 Z2951 57),(R (R Z5566 u48 48) u112 112)⟩,⟨⟨(R u4 Z984 4),Z7584,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u42 Z2256 42),(R (R Z3208 u94 94) u128 128),(R (R Z6346 u64 64) u128 128)⟩,⟨⟨(R u121 Z1271 121),(R (R Z7831 u64 64) u128 128),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2602,Z3686,(R (R Z6880 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17635 ok17635)
