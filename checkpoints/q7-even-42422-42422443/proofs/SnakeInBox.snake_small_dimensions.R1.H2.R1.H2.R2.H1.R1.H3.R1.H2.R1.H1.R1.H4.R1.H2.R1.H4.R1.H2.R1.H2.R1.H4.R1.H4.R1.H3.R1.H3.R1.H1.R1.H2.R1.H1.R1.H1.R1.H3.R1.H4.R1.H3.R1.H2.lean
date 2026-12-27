import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s37501 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211535) (lf 122060555845652) (lf 90117)) (node (lf 12013854883) (lf 1035930177802911802) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 9150503893848021368884) (lf 14161584323) (lf 14161584323)) (node (lf 123709890961569) (lf 1022431475360464928) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1384581) (lf 3342661) (lf 127553684439066) (lf 1384581)) (node (lf 12685025445) (lf 1026938369496236039) (lf 12685025445) (lf 12685025445)) (node (lf 13893198019) (lf 8855446063959214129210) (lf 13893198019) (lf 13893198019)) (node (lf 136904835915945) (lf 15235252284) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1204243) (lf 3408241) (lf 999907980068044838) (lf 1204243)) (node (lf 417811) (lf 963869282075574300) (lf 417811) (lf 417811)) (node (lf 114912858317001) (lf 1080987063388209236) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114734831) (lf 6936696424625011425292) (lf 17114734831) (lf 17114734831))) (node (node (lf 12550627467) (lf 139646903238684) (lf 114361960628286) (lf 12550627467)) (node (lf 34638710399019) (lf 8412526041208705155118) (lf 34638710399019) (lf 34638710399019)) (node (lf 9076770979996205891734) (lf 1022413881966198798) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974935) (lf 101164599672846) (lf 974935) (lf 974935)))) (node (node (node (lf 1204359) (lf 3326231) (lf 6936804516513626652694) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 1080976069681348684) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026930679425286276) (lf 9371909858729212428340) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859747) (lf 124809469263908) (lf 1859747) (lf 1859747))) (node (node (lf 9597722763) (lf 3375445) (lf 990896382364074016) (lf 9597722763)) (node (lf 26941189349415) (lf 1080987064797626464) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323533) (lf 963882476215369804) (lf 130306155323533) (lf 130306155323533)) (node (lf 892971) (lf 1044959921408114758) (lf 892971) (lf 892971))) (node (node (lf 46731190509587) (lf 3187075) (lf 103365904662576) (lf 46731190509587)) (node (lf 11363446580124630417428) (lf 927853678659469340) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8855446076609906966728) (lf 9371954913417183887446) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312605488510795824) (lf 990895281510252556) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805797007) (lf 1035923580733145134) (lf 999913479773749318) (lf 10805797007)) (node (lf 9224218816401005428890) (lf 918829987132964910) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103972048137830297449857048) (lf 1022418280415428628) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136905775456473) (lf 122060555796494) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1351813) (lf 3211559) (lf 114359276273686) (lf 1351813)) (node (lf 7046766629) (lf 1080977167783411719) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 7600977394952135344186) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273252903) (lf 15235072038) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9961448974183116652550) (lf 3391835) (lf 7674638258362913259556) (lf 9961448974183116652550)) (node (lf 96218744414351) (lf 1144039658738401380) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858300615) (lf 963883575726997582) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958059) (lf 16846094424) (lf 1958059) (lf 1958059))) (node (node (lf 14429659287) (lf 8925708295) (lf 103366441533496) (lf 14429659287)) (node (lf 9002857884217955877012) (lf 117653516222492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972369429) (lf 9372026976508780085344) (lf 48933972369429) (lf 48933972369429)) (node (lf 679987) (lf 990873291411587086) (lf 679987) (lf 679987))) (node (node (lf 14966513807) (lf 98964972666932) (lf 15571058792) (lf 14966513807)) (node (lf 8523341871) (lf 1116988373153251374) (lf 8523341871) (lf 8523341871)) (node (lf 23220273178) (lf 1022418280549646358) (lf 23220273178) (lf 23220273178)) (node (lf 25502253116) (lf 7674566191972782178324) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 204805) (lf 3227961) (lf 999895884634652698) (lf 204805)) (node (lf 3959775267) (lf 126450682986501) (lf 3959775267) (lf 3959775267)) (node (lf 14564270279) (lf 9371873833230728282170) (lf 14564270279) (lf 14564270279)) (node (lf 57731273498697) (lf 1022435875017654328) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3288473613) (lf 3506533) (lf 990888686185218086) (lf 3288473613)) (node (lf 11879702697) (lf 1144050653854679160) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092566125297806) (lf 9150611994532729618510) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974509) (lf 5682263784414951669772) (lf 1974509) (lf 1974509))) (node (node (lf 12416393367) (lf 113258757996572) (lf 108864268189756) (lf 12416393367)) (node (lf 11437512784544167936022) (lf 1117015860944044060) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 119311441748167) (lf 1022407284762116108) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 8560027918612425900046) (lf 1728691) (lf 1728691))) (node (node (lf 1297089471455625232) (lf 1144013269854748679) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819243169) (lf 8855473078959908634670) (lf 12819243169) (lf 12819243169)) (node (lf 17114587351) (lf 1022431474957811738) (lf 17114587351) (lf 17114587351)) (node (lf 3195139) (lf 101165002326036) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286727) (lf 3326223) (lf 6936669408524805292054) (lf 286727)) (node (lf 10773132748219717271556) (lf 1080966174076698682) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1613893) (lf 8486430114392524308532) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 1044959918857977888) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1646737) (lf 3342663) (lf 6936768493214165762080) (lf 1646737)) (node (lf 15906349233) (lf 1080981567239487574) (lf 15906349233) (lf 15906349233)) (node (lf 44535388872717) (lf 8855464078357723643962) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899561) (lf 138003474792510) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3422773267) (lf 3359091) (lf 990910676418101286) (lf 3422773267)) (node (lf 12550824099) (lf 1080962874132037660) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573321) (lf 1080989262411497556) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040911055) (lf 999887087601975308) (lf 16040911055) (lf 16040911055))) (node (node (lf 33537319477275) (lf 837765197128482862) (lf 14899724350) (lf 33537319477275)) (node (lf 34638576050203) (lf 9371756733043346669614) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348821) (lf 936826794463068174) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783975) (lf 103363622961166) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335435) (lf 3522845) (lf 7010609507207108591638) (lf 1335435)) (node (lf 783718705347707014) (lf 1144026464598868044) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 56630687948871) (lf 9150593965840568942644) (lf 56630687948871) (lf 56630687948871)) (node (lf 13134568226422340206628) (lf 1022418281623388198) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 10403045515) (lf 3490133) (lf 7674737335355692335136) (lf 10403045515)) (node (lf 34637904994319) (lf 1035953265466703877) (lf 34637904994319) (lf 34637904994319)) (node (lf 8117504253868195217548) (lf 1080976068271833164) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811083) (lf 120960238510160) (lf 811083) (lf 811083))) (node (node (lf 83418980840614172431630340) (lf 3416479) (lf 107763951239216) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 1026932871938015260) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855446076609906933904) (lf 9150621006130030886998) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132506789224625) (lf 104463000387596) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12819112087) (lf 1116988374160179246) (lf 14899789894) (lf 12819112087)) (node (lf 4094124085) (lf 927837186387722286) (lf 4094124085) (lf 4094124085)) (node (lf 136903762043081) (lf 1022435872601735188) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905641238713) (lf 5903633724897170210836) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 319495) (lf 3178801) (lf 14765178902) (lf 319495)) (node (lf 11342766245) (lf 1144027563506122757) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 8412634134196832010298) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777095) (lf 1022431476434206768) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11745239183) (lf 3539291) (lf 990893084097576996) (lf 11745239183)) (node (lf 8781442908838841073806) (lf 1117019159478976517) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967751) (lf 1080977167783460942) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056363) (lf 1859804) (lf 2056363) (lf 2056363))) (node (node (lf 1677910037) (lf 126452897726469) (lf 990906279579484216) (lf 1677910037)) (node (lf 3825623063) (lf 131948912214044) (lf 3825623063) (lf 3825623063)) (node (lf 12544182333624451366932) (lf 9371981942711529554020) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007267) (lf 5903633721598635327502) (lf 2007267) (lf 2007267))) (node (node (lf 999887088542466190) (lf 1008905281637974068) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1564847) (lf 8486466139891008454702) (lf 1564847) (lf 1564847)) (node (lf 1835229) (lf 1022435872735952918) (lf 1835229) (lf 1835229)) (node (lf 2089087) (lf 7231862348601457147924) (lf 2089087) (lf 2089087)))) (node (node (node (lf 335889) (lf 3391803) (lf 7674692296060883664922) (lf 335889)) (node (lf 1532075) (lf 131950321729620) (lf 1532075) (lf 1532075)) (node (lf 15638012101) (lf 1035930175722389562) (lf 15638012101) (lf 15638012101)) (node (lf 62129454227529) (lf 1044959920468590648) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5436219409) (lf 3457383) (lf 6936804525309719674918) (lf 5436219409)) (node (lf 1450153) (lf 95663149137948) (lf 1450153) (lf 1450153)) (node (lf 53331750412365) (lf 9371981930616901648462) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 6936642381429482881036) (lf 1957999) (lf 1957999))) (node (node (lf 14563877013) (lf 117656804573212) (lf 990910677894496316) (lf 14563877013)) (node (lf 8120639541) (lf 1117018059967332380) (lf 8120639541) (lf 8120639541)) (node (lf 122610110881943) (lf 1022425976460066828) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443547829) (lf 990883187016384526) (lf 16443547829) (lf 16443547829))) (node (node (lf 1319057) (lf 918836587625283642) (lf 1319057) (lf 1319057)) (node (lf 12416589985) (lf 9372062977818008420398) (lf 12416589985) (lf 12416589985)) (node (lf 53332287299617) (lf 1044959918455324698) (lf 53332287299617) (lf 53332287299617)) (node (lf 3547567) (lf 8560136008302017871892) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3277077) (lf 7305631311597431685142) (lf 548883)) (node (lf 12148088997) (lf 1144016568389681157) (lf 12148088997) (lf 12148088997)) (node (lf 97926090784102505085681668) (lf 963869282075836468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013430876934635680) (lf 1022408385884373028) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 7379454317793767374980) (lf 3359055) (lf 990893083829141536) (lf 7379454317793767374980)) (node (lf 15906349197) (lf 1117010363385823239) (lf 15906349197) (lf 15906349197)) (node (lf 12249124497688531337228) (lf 9150620990736868098106) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9150666052579048063144) (lf 15235268670) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14161191059) (lf 3506547) (lf 14899527718) (lf 14161191059)) (node (lf 33538661834773) (lf 927843783054671900) (lf 33538661834773) (lf 33538661834773)) (node (lf 132505178595473) (lf 1117019159478976596) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040714415) (lf 91268860657676) (lf 16040714415) (lf 16040714415))) (node (node (lf 18143888187405) (lf 95663149137925) (lf 8560181070686570725444) (lf 18143888187405)) (node (lf 11584825526706189451290) (lf 7896044228741662457902) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332287348761) (lf 1044959917650018318) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528440295513) (lf 999906878945787918) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1597603) (lf 3277089) (lf 990896381692985366) (lf 1597603)) (node (lf 1035923583015338118) (lf 1008919575289135182) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118211393167559) (lf 9150611980239078457396) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108474179749) (lf 1022425978204897318) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1155085) (lf 3473751) (lf 118757993938976) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 1080989263820882020) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898083468) (lf 8855401037858544992332) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958125) (lf 13959454800) (lf 1958125) (lf 1958125))) (node (node (lf 83572884127876) (lf 3539325) (lf 114361021104176) (lf 83572884127876)) (node (lf 101716973625493) (lf 113255335444508) (lf 101716973625493) (lf 101716973625493)) (node (lf 696403) (lf 9372062999808240975958) (lf 696403) (lf 696403)) (node (lf 1085498367919390896) (lf 990906276626694156) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14966841505) (lf 837768490630152197) (lf 14765654096) (lf 14966841505)) (node (lf 12685107381) (lf 8855364992568851546158) (lf 12685107381) (lf 12685107381)) (node (lf 1117015867454570696) (lf 1044959918052671508) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1121531563521933496) (lf 5903651739295679725588) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1368199) (lf 3375413) (lf 7674566195271317061658) (lf 1368199)) (node (lf 11879653541) (lf 117653516222471) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 9371864826031473524794) (lf 5436416069) (lf 5436416069)) (node (lf 135805189808295) (lf 1044959919931719728) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13892968591) (lf 3440993) (lf 990899681167441956) (lf 13892968591)) (node (lf 1450033) (lf 1144040757645852679) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 8412679181188222074958) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194661) (lf 2056414) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214797333) (lf 95666571690012) (lf 122060556140600) (lf 2214797333)) (node (lf 7986421783) (lf 1026938369496236060) (lf 7986421783) (lf 7986421783)) (node (lf 48934106587207) (lf 9372026979807314968678) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023651) (lf 990876589946519566) (lf 2023651) (lf 2023651))) (node (node (lf 999903581216882830) (lf 1035926877187244037) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 140200551866543) (lf 8412724199592309817390) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025162959) (lf 138003608682518) (lf 123710025162959) (lf 123710025162959)) (node (lf 210015244632126) (lf 6936768486617095995412) (lf 210015244632126) (lf 210015244632126)))) (node (node (node (lf 79791760605869320014184452) (lf 3522875) (lf 990896381961420826) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 136347495596039) (lf 11745452171) (lf 11745452171)) (node (lf 8560262142083443769540) (lf 8265105217603160948794) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751456828358694338600) (lf 1022425979681292348) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14026940559) (lf 3260777) (lf 8560118003799113007142) (lf 14026940559)) (node (lf 16174686353) (lf 1035923578652311580) (lf 16174686353) (lf 16174686353)) (node (lf 53331750395977) (lf 1008923970718318676) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584210991) (lf 999880490532110348) (lf 7584210991) (lf 7584210991))) (node (node (lf 7969822190145161576596) (lf 126450682527749) (lf 14765490236) (lf 7969822190145161576596)) (node (lf 12416622761) (lf 1144040757645852700) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631447) (lf 138003474382860) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147495) (lf 7674638246268285353998) (lf 8121147495) (lf 8121147495))) (node (node (lf 15100813457) (lf 102263507550266) (lf 15100813457) (lf 15100813457)) (node (lf 104466222547104) (lf 8264979113515059462196) (lf 104466222547104) (lf 104466222547104)) (node (lf 1585320401054597152) (lf 1022407286104293408) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227913) (lf 107762072190996) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 6936723451720333836310) (lf 1204357)) (node (lf 1368103) (lf 112155823800325) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 8265105214304626065460) (lf 125907840311491) (lf 125907840311491)) (node (lf 811043) (lf 1022424878559035428) (lf 811043) (lf 811043))) (node (node (lf 1812062219) (lf 3244369) (lf 990895282852429856) (lf 1812062219)) (node (lf 1062952877965000844) (lf 1144031962157006934) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 121510062301381) (lf 9372062984415078187066) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052578913616040) (lf 1022431477910601798) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 12013756563) (lf 3424633) (lf 8560118009296671146032) (lf 12013756563)) (node (lf 31339638464533) (lf 1026922976333217820) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556881) (lf 1144050653250650196) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129722499121) (lf 96766418878476) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10478020867438799962132) (lf 963865986829303854) (lf 990910678431367236) (lf 10478020867438799962132)) (node (lf 105015911276699) (lf 8855274920576303972398) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769369) (lf 1022401787740766228) (lf 66526963769369) (lf 66526963769369)) (node (lf 1693419988264484920) (lf 114358739402766) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 303109) (lf 3227941) (lf 999907978994302998) (lf 303109)) (node (lf 3825541159) (lf 1035941172919189582) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044291) (lf 9371981916323250487348) (lf 127008023044291) (lf 127008023044291)) (node (lf 8707908163813707907236) (lf 124809335062566) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13758472331) (lf 3227993) (lf 127554087092256) (lf 13758472331)) (node (lf 97318524477583) (lf 1117018059967332359) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920481182758551622) (lf 9150593979034708475980) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1941675) (lf 124809469689944) (lf 1941675) (lf 1941675))) (node (node (lf 1237015) (lf 3441023) (lf 14765391920) (lf 1237015)) (node (lf 6936804533563976614036) (lf 1035941170838618140) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134467) (lf 8855473106447699329120) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 1044956069225103372) (lf 974931) (lf 974931))) (node (node (lf 12819062927) (lf 927840488210939956) (lf 14765719640) (lf 12819062927)) (node (lf 1564735) (lf 1008901980485746734) (lf 1564735) (lf 1564735)) (node (lf 9150593986187843141784) (lf 1022401787874983958) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1121530463204868280) (lf 84672327663636) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 204807) (lf 3522869) (lf 90170288537626) (lf 204807)) (node (lf 15637815465) (lf 125351037140997) (lf 15637815465) (lf 15637815465)) (node (lf 7047094345) (lf 8412643141396086767674) (lf 7047094345) (lf 7047094345)) (node (lf 9076870067985174806694) (lf 1022421581366280248) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731791) (lf 3375461) (lf 14765293604) (lf 2214731791)) (node (lf 1369155862660448272) (lf 1144046255204073479) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 131405532684431) (lf 9371909873022863589454) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315693645) (lf 990869992742436876) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972959257) (lf 102258473926661) (lf 990896384243122236) (lf 5972959257)) (node (lf 4228177943) (lf 1144031961552699420) (lf 4228177943) (lf 4228177943)) (node (lf 103367511405016791359471638) (lf 1022398488668962828) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056403) (lf 7674566188674247294990) (lf 2056403) (lf 2056403))) (node (node (lf 1297054836503805968) (lf 1116991672560844852) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12819341489) (lf 9371954891426951331886) (lf 12819341489) (lf 12819341489)) (node (lf 15101321423) (lf 1022405086678351898) (lf 15101321423) (lf 15101321423)) (node (lf 1148555360443547838) (lf 6936804515414115024916) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1384583) (lf 3178821) (lf 118757591285786) (lf 1384583)) (node (lf 12685025451) (lf 139647037456468) (lf 12685025451) (lf 12685025451)) (node (lf 647243) (lf 9150548933142830039098) (lf 647243) (lf 647243)) (node (lf 136905372803303) (lf 138003474776124) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11879587985) (lf 3457387) (lf 103365233573926) (lf 11879587985)) (node (lf 434227) (lf 837768490630152220) (lf 434227) (lf 434227)) (node (lf 62128917192721) (lf 1117010363385823316) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523735119) (lf 6936669403027247153164) (lf 8523735119) (lf 8523735119))) (node (node (lf 3959644179) (lf 136347495137285) (lf 999906882167013438) (lf 3959644179)) (node (lf 16711622825) (lf 6862999539014284247086) (lf 16711622825) (lf 16711622825)) (node (lf 135804116066455) (lf 1022398488803180558) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 96766553096206) (lf 8523800663) (lf 8523800663))) (node (node (lf 3422855203) (lf 1026922976333217797) (lf 3422855203) (lf 3422855203)) (node (lf 4765294659) (lf 9371783757939645825076) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 1022420480244023328) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195149) (lf 999913476418306068) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155653) (lf 3244303) (lf 14765162516) (lf 155653)) (node (lf 8338730055520019054755) (lf 1035930175722176519) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 9371864822732938641460) (lf 13624729795) (lf 13624729795)) (node (lf 123709890896033) (lf 1022435873407041568) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1646725) (lf 3162439) (lf 90170691190816) (lf 1646725)) (node (lf 11879620749) (lf 1026938371845161046) (lf 11879620749) (lf 11879620749)) (node (lf 13893197963) (lf 9150593969139103825978) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803301) (lf 16845865020) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1543675923) (lf 3441009) (lf 108862791794726) (lf 1543675923)) (node (lf 12550840499) (lf 1008905279020367900) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573325) (lf 1117015860944044116) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194319) (lf 7010483400919983849484) (lf 16175194319) (lf 16175194319))) (node (node (lf 102264984453258) (lf 139646432673799) (lf 990910678028714046) (lf 102264984453258)) (node (lf 34638710399003) (lf 8486313017503677579310) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798002144061472918) (lf 1022418280012775438) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114800375) (lf 990895281644470286) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1335431) (lf 3162395) (lf 7674674279463350894614) (lf 1335431)) (node (lf 127004935774371) (lf 1117004865827602437) (lf 127004935774371) (lf 127004935774371)) (node (lf 1026932878448541828) (lf 8412724202890844700724) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 1044959919126413348) (lf 1876069) (lf 1876069))) (node (node (lf 10403029131) (lf 3391829) (lf 104464342564896) (lf 10403029131)) (node (lf 26941189349391) (lf 1117015861816655968) (lf 26941189349391) (lf 26941189349391)) (node (lf 121509793800333) (lf 1008918473160163404) (lf 121509793800333) (lf 121509793800333)) (node (lf 909411) (lf 15235334214) (lf 909411) (lf 909411))) (node (node (lf 46732801187861) (lf 3219847) (lf 990896383437815856) (lf 46732801187861)) (node (lf 11363464594523139899412) (lf 112155823800348) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8265082710607389065360) (lf 8486529212276024311894) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312604388730732592) (lf 103363488743436) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12819112091) (lf 1080959575597105157) (lf 114362497499206) (lf 12819112091)) (node (lf 9224227823600260169882) (lf 7896125293534955274286) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709622509769) (lf 1022420479438716948) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775456441) (lf 14765113358) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1613957) (lf 3408175) (lf 990910675344359446) (lf 1613957)) (node (lf 3825606697) (lf 1080977169327194190) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489772093574) (lf 918836584202731578) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798918) (lf 16845684774) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9961593089371192508422) (lf 3440987) (lf 990888686051000356) (lf 9961593089371192508422)) (node (lf 105015105872015) (lf 1080990361923141637) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609573945547) (lf 1008919572671791182) (lf 122609573945547) (lf 122609573945547)) (node (lf 1859787) (lf 15235530972) (lf 1859787) (lf 1859787))) (node (node (lf 14429642899) (lf 95666571689989) (lf 7674701319752812838968) (lf 14429642899)) (node (lf 9002857885867424645268) (lf 123151745450012) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972254741) (lf 9372063005305799114848) (lf 48933972254741) (lf 48933972254741)) (node (lf 1666396739890462770) (lf 999880490666328078) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14966841495) (lf 963869285229969460) (lf 15571075176) (lf 14966841495)) (node (lf 12819325103) (lf 1144009971320127534) (lf 12819325103) (lf 12819325103)) (node (lf 190221015138330) (lf 1022420479572934678) (lf 190221015138330) (lf 190221015138330)) (node (lf 3113020) (lf 990879888884105236) (lf 3113020) (lf 3113020)))) (node (node (node (lf 335877) (lf 3277113) (lf 96767358402586) (lf 335877)) (node (lf 3959775243) (lf 126452763508820) (lf 3959775243) (lf 3959775243)) (node (lf 15638012103) (lf 963872580610719802) (lf 15638012103) (lf 15638012103)) (node (lf 57731273498665) (lf 138003474743352) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5435957261) (lf 3359079) (lf 999895885439959078) (lf 5435957261)) (node (lf 132503030849705) (lf 810743593928343580) (lf 132503030849705) (lf 132503030849705)) (node (lf 8781650092566125265038) (lf 9371972923417646891086) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906676941) (lf 5903624713299868942348) (lf 15906676941) (lf 15906676941))) (node (node (lf 14563877015) (lf 5637373957) (lf 990906279847919676) (lf 14563877015)) (node (lf 1515577) (lf 1144037459110920220) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 1022408384273760268) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056518695862450) (lf 90169483231246) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10625756950164750401552) (lf 1144013270459334708) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12685090993) (lf 9371981913024715604014) (lf 12685090993) (lf 12685090993)) (node (lf 17114587343) (lf 1022435873004388378) (lf 17114587343) (lf 17114587343)) (node (lf 3416479) (lf 7010609506107596963860) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 3178773) (lf 990876590483390486) (lf 155659)) (node (lf 10773348921001831055364) (lf 1080966174210916410) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 55531042021443) (lf 8855364995867386429492) (lf 55531042021443) (lf 55531042021443)) (node (lf 1013431976714764448) (lf 10738229280) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1384601) (lf 3375437) (lf 7674638256163890004000) (lf 1384601)) (node (lf 15906250893) (lf 1080981567373705302) (lf 15906250893) (lf 15906250893)) (node (lf 12249124497688531386436) (lf 9150611983537613340730) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 136905372803273) (lf 138003609010238) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10134659219) (lf 3391859) (lf 118758396592166) (lf 10134659219)) (node (lf 12550824083) (lf 1116991671687872540) (lf 12550824083) (lf 12550824083)) (node (lf 132505178595529) (lf 1117018059967332436) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040911023) (lf 87970325725196) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944730714125) (lf 837765197262700590) (lf 127556100358206) (lf 15944730714125)) (node (lf 11584834534455804051498) (lf 7527109347266800336942) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526426882133) (lf 1022431474152505358) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783959) (lf 990896381156114446) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597579) (lf 3178785) (lf 990895282181341206) (lf 1597579)) (node (lf 8486285992611741450374) (lf 113258758045774) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98530627489893313900199942) (lf 9371954894725486215220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13134568224772871192612) (lf 1022420480646676518) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 11476885643) (lf 3359063) (lf 108862389141536) (lf 11476885643)) (node (lf 34637770743823) (lf 1035953267547095140) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707800064226900869260) (lf 1117004865827668044) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811051) (lf 124809335406672) (lf 811051) (lf 811051))) (node (node (lf 83418980840616371656237060) (lf 3441021) (lf 108863462883376) (lf 83418980840616371656237060)) (node (lf 103916265447589) (lf 1080976068271767580) (lf 103916265447589) (lf 103916265447589)) (node (lf 8855446076609772716176) (lf 9371981935014948159574) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085498367919587536) (lf 990899679556829196) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14966595735) (lf 1144009971319816197) (lf 127556637229126) (lf 14966595735)) (node (lf 4094124061) (lf 7896134300734210031662) (lf 4094124061) (lf 4094124061)) (node (lf 136903762043033) (lf 120956211978260) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905641107641) (lf 6789077440436839301140) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 581639) (lf 3244337) (lf 14899396630) (lf 581639)) (node (lf 11879653543) (lf 1144027563976278094) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 8486421110491804434490) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777063) (lf 124809335144496) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13892722831) (lf 3318163) (lf 8560118002699601379364) (lf 13892722831)) (node (lf 8781505959783715651726) (lf 1117019160351539302) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858267791) (lf 1117005965339295822) (lf 114912858267791) (lf 114912858267791)) (node (lf 1663147) (lf 2056412) (lf 1663147) (lf 1663147))) (node (node (lf 2214797335) (lf 136348368306183) (lf 114361557975096) (lf 2214797335)) (node (lf 4228325415) (lf 136347495596060) (lf 4228325415) (lf 4228325415)) (node (lf 1531270608053633044) (lf 9150666049822886068324) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007251) (lf 7305586271203111387150) (lf 2007251) (lf 2007251))) (node (node (lf 999903581619568790) (lf 1026919677798285317) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 17114325167) (lf 8855401021365870575662) (lf 17114325167) (lf 17114325167)) (node (lf 15034196172) (lf 124809334931478) (lf 15034196172) (lf 15034196172)) (node (lf 210015244697710) (lf 990882087907393556) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 598033) (lf 3440955) (lf 990895282449776666) (lf 598033)) (node (lf 1400971) (lf 131950455947348) (lf 1400971) (lf 1400971)) (node (lf 14564335817) (lf 1080966172667183162) (lf 14564335817) (lf 14564335817)) (node (lf 66527500738633) (lf 15235219512) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9731956877) (lf 3539303) (lf 7674674288259443916838) (lf 9731956877)) (node (lf 16174686377) (lf 963865983540641820) (lf 16174686377) (lf 16174686377)) (node (lf 62127843434573) (lf 9150666037728258162766) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211047) (lf 7010429357724455305228) (lf 7584211047) (lf 7584211047))) (node (node (lf 12416458905) (lf 123154362794012) (lf 999917877149237308) (lf 12416458905)) (node (lf 8120639529) (lf 1144039658134208540) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415303) (lf 1022431474018287628) (lf 135804250415303) (lf 135804250415303)) (node (lf 136355885383860) (lf 999890386271125518) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 15100813457) (lf 927843786745823290) (lf 15100813457) (lf 15100813457)) (node (lf 855787295642878112) (lf 7527109350565335220276) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 193520556769360) (lf 10335576090) (lf 193520556769360) (lf 193520556769360)) (node (lf 3383707) (lf 103364025614356) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 3293461) (lf 990879889018322966) (lf 548899)) (node (lf 15369314469) (lf 1144016568860000314) (lf 15369314469) (lf 15369314469)) (node (lf 97926681079912863791333380) (lf 1008905279020630068) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827491) (lf 1022413883442593828) (lf 827491) (lf 827491))) (node (node (lf 1138699) (lf 3408207) (lf 101165807632416) (lf 1138699)) (node (lf 846773498378748044) (lf 1117010364392734806) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 114912724082885) (lf 9371981919621785370682) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855486620552901755048) (lf 1022425980218163268) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10403111059) (lf 3252619) (lf 127554489745446) (lf 10403111059)) (node (lf 29140480991253) (lf 102260219002908) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556937) (lf 1144040757645852756) (lf 123709085556937) (lf 123709085556937)) (node (lf 9372026984762097385646) (lf 7674638245168773726220) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 33537319477269) (lf 95666437783598) (lf 108864805060676) (lf 33537319477269)) (node (lf 11584834533905444192282) (lf 8264979110216524578862) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526426882073) (lf 15234875406) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528440164409) (lf 107761669537806) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 7158066364012550996100) (lf 3293473) (lf 104463671476246) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1026933971449659397) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 9371972909123995729972) (lf 127008023060679) (lf 127008023060679)) (node (lf 134705543946405) (lf 936839988602601510) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 9887580933094851559428) (lf 3490135) (lf 122060555943968) (lf 9887580933094851559428)) (node (lf 97318524510375) (lf 1080989262411497479) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695823) (lf 9150548943038434689100) (lf 1695823) (lf 1695823)) (node (lf 1941731) (lf 15235416144) (lf 1941731) (lf 1941731))) (node (node (lf 810731505810817156) (lf 3359103) (lf 990910677089189936) (lf 810731505810817156)) (node (lf 134702591025317) (lf 963883575726948380) (lf 134702591025317) (lf 134702591025317)) (node (lf 712787) (lf 8855464099248444571744) (lf 712787) (lf 712787)) (node (lf 1085498367650955440) (lf 114358605185036) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10403111055) (lf 837768495663366196) (lf 14899871824) (lf 10403111055)) (node (lf 1548475) (lf 9150512897748741242926) (lf 1548475) (lf 1548475)) (node (lf 1008925627905540248) (lf 9932922900) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1121531563521802424) (lf 6936669407425293664276) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1630343) (lf 3424565) (lf 990879889286758426) (lf 1630343)) (node (lf 12416524453) (lf 123154228576340) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 927843783457488954) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394310) (lf 15235153968) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7600842263877932630150) (lf 3473761) (lf 8560181053094384680996) (lf 7600842263877932630150)) (node (lf 62125695688721) (lf 1144040758250029158) (lf 62125695688721) (lf 62125695688721)) (node (lf 122609439695047) (lf 8486466157483194499150) (lf 122609439695047) (lf 122609439695047)) (node (lf 925805) (lf 15571116136) (lf 925805) (lf 925805))) (node (node (lf 3825410069) (lf 98959536390149) (lf 14765457464) (lf 3825410069)) (node (lf 4228276263) (lf 1035945568885194780) (lf 4228276263) (lf 4228276263)) (node (lf 48934106488855) (lf 9372063008604333998182) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 999883789201260558) (lf 2023635) (lf 2023635))) (node (node (lf 1318945) (lf 1035926879268028468) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 8486511175887282241582) (lf 17114325179) (lf 17114325179)) (node (lf 140202833862871) (lf 1044959918186889238) (lf 140202833862871) (lf 140202833862871)) (node (lf 1720444884563640382) (lf 990888684977258516) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1106053) (lf 3309885) (lf 104463939911706) (lf 1106053)) (node (lf 12550758563) (lf 139646433132549) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 8412679170193105797178) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 1022431477239513148) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10805715085) (lf 3309929) (lf 101166210285606) (lf 10805715085)) (node (lf 16174686377) (lf 1080959575597105180) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192781) (lf 1026938369496236116) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735143) (lf 81373255860236) (lf 8523735143) (lf 8523735143))) (node (node (lf 1269787) (lf 126452897726492) (lf 1044957171957956668) (lf 1269787)) (node (lf 12416622745) (lf 1117024657037197340) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 124809469067276) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 990888684574605326) (lf 8121147479) (lf 8121147479))) (node (node (lf 1335331) (lf 102263641767994) (lf 1335331) (lf 1335331)) (node (lf 104465954111648) (lf 8486340042399976734772) (lf 104465954111648) (lf 104465954111648)) (node (lf 123710025212121) (lf 1022408385615937568) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260681) (lf 8560181044298291658772) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335429) (lf 3227927) (lf 7674593214670058078230) (lf 1335429)) (node (lf 6912548903) (lf 1026932874152804428) (lf 6912548903) (lf 6912548903)) (node (lf 125907840344261) (lf 8486466143189543338036) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876195) (lf 1022425978070679588) (lf 1876195) (lf 1876195))) (node (node (lf 2885804043) (lf 3260753) (lf 999902482107170848) (lf 2885804043)) (node (lf 1062952877562298508) (lf 1026943869403299936) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 130306155323589) (lf 927853679062138956) (lf 130306155323589) (lf 130306155323589)) (node (lf 909421) (lf 1022435875957178438) (lf 909421) (lf 909421))) (node (node (lf 14161240211) (lf 3449251) (lf 101166881374256) (lf 14161240211)) (node (lf 33538661720085) (lf 1080966172666970140) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178579089) (lf 8486511197877514797142) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129454063665) (lf 990893082486964236) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10478020865789331144716) (lf 1008901983103090734) (lf 122060556238916) (lf 10478020865789331144716)) (node (lf 9224227824150620029098) (lf 9150422825756193669166) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103971162662587912732344344) (lf 1022405086275698708) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1693419988264353848) (lf 990910674807488526) (lf 1693419988264353848) (lf 1693419988264353848)))) (node (node (node (lf 565253) (lf 3260709) (lf 108861718052886) (lf 565253)) (node (lf 7046766631) (lf 1035941173053407310) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 9150666023434607001652) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003056068993060733092) (lf 124809469280294) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13758505101) (lf 3277145) (lf 7674593222366639472676) (lf 13758505101)) (node (lf 131403519221927) (lf 1144039658134208517) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364581849158054887438) (lf 9371981929517390020684) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1958115) (lf 1044959922616074328) (lf 1958115) (lf 1958115))) (node (node (lf 5838675991) (lf 3473791) (lf 14899609648) (lf 5838675991)) (node (lf 9002857885867424759972) (lf 1080977167783411740) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 9150621011627589025888) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 14765096972) (lf 974899) (lf 974899))) (node (node (lf 14966546575) (lf 927840484519739399) (lf 14899937368) (lf 14966546575)) (node (lf 4228341807) (lf 1026916379263664174) (lf 4228341807) (lf 4228341807)) (node (lf 1117015867454455960) (lf 1022405086409916438) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2089211) (lf 6789122476433113088020) (lf 2089211) (lf 2089211)))) (node (node (node (lf 335879) (lf 3424567) (lf 6936723453919357091866) (lf 335879)) (node (lf 15637881001) (lf 125353251864660) (lf 15637881001) (lf 15637881001)) (node (lf 7047159881) (lf 8486430117691059191866) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 1022424879901212728) (lf 1908841) (lf 1908841))) (node (node (lf 3288473615) (lf 3391845) (lf 14899511332) (lf 3288473615)) (node (lf 1450159) (lf 1144046255808168048) (lf 1450159) (lf 1450159)) (node (lf 8781650092566125297862) (lf 8855446074954330406990) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 893005) (lf 999877191997177868) (lf 893005) (lf 893005))) (node (node (lf 5973155865) (lf 102263641554972) (lf 999903583497863228) (lf 5973155865)) (node (lf 11437512784544570687526) (lf 1026943867054456860) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 12618104419557713690646) (lf 1022399588180606988) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2056371) (lf 990879888481452046) (lf 2056371) (lf 2056371))) (node (node (lf 10625756950164750401552) (lf 1116991671687872519) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12819341473) (lf 8855464071760653877294) (lf 12819341473) (lf 12819341473)) (node (lf 17114603743) (lf 1022418280818081818) (lf 17114603743) (lf 17114603743)) (node (lf 1148555359906676926) (lf 990893083023835156) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1646727) (lf 3195205) (lf 122060555894810) (lf 1646727)) (node (lf 11879669901) (lf 1008923970718318599) (lf 11879669901) (lf 11879669901)) (node (lf 13893214411) (lf 9371909862027747311674) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404873) (lf 124809469460540) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14027071633) (lf 3539307) (lf 7674701309857208188966) (lf 14027071633)) (node (lf 3959857203) (lf 918833285130780700) (lf 3959857203) (lf 3959857203)) (node (lf 101553310987325458780586000) (lf 1144031961552699476) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735087) (lf 990876589812301836) (lf 8523735087) (lf 8523735087))) (node (node (lf 3959644171) (lf 136347495137287) (lf 990900782423916606) (lf 3959644171)) (node (lf 16711622809) (lf 7600869301964008489006) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571270) (lf 1022399588314824718) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1040503) (lf 7674674275065304383502) (lf 1040503) (lf 1040503))) (node (node (lf 11208532131) (lf 1026922978548154426) (lf 11208532131) (lf 11208532131)) (node (lf 5570601027) (lf 7600977391653600460852) (lf 5570601027) (lf 5570601027)) (node (lf 123710025179297) (lf 1022421579755667488) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244301) (lf 114359142055956) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 548869) (lf 3260687) (lf 14899380244) (lf 548869)) (node (lf 1351717) (lf 1035930177937129530) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 7896134304032744914996) (lf 14161600707) (lf 14161600707)) (node (lf 123709622460577) (lf 124809335013408) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1253521) (lf 3211591) (lf 990883188224344096) (lf 1253521)) (node (lf 15906250917) (lf 1035945568885194757) (lf 15906250917) (lf 15906250917)) (node (lf 1679437) (lf 9371954898024021098554) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 1022431477373730878) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1812111379) (lf 3457393) (lf 990906278371524646) (lf 1812111379)) (node (lf 12148170915) (lf 1026919677798285340) (lf 12148170915) (lf 12148170915)) (node (lf 132505178595533) (lf 1144037459110920276) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194287) (lf 7674566187574735667212) (lf 16175194287) (lf 16175194287))) (node (node (lf 18143888236565) (lf 139647037456412) (lf 118760007204926) (lf 18143888236565)) (node (lf 33539064422427) (lf 8855247898978539700270) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076798001593970114710) (lf 1022420479036063758) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 999902480899211278) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597575) (lf 3375389) (lf 990893083158052886) (lf 1597575)) (node (lf 127005338443943) (lf 1144026463994478597) (lf 127005338443943) (lf 127005338443943)) (node (lf 1026932878649892996) (lf 8486511179185817124916) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731139018789) (lf 15235055652) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11476770955) (lf 3424597) (lf 990899680899006496) (lf 11476770955)) (node (lf 34637904994343) (lf 1117015860944044039) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960629901) (lf 1026932871938080844) (lf 130306960629901) (lf 130306960629901)) (node (lf 909387) (lf 16845946950) (lf 909387) (lf 909387))) (node (node (lf 83417800140907063963435012) (lf 3375485) (lf 104465416306736) (lf 83417800140907063963435012)) (node (lf 101716973740197) (lf 963882476215304220) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855378520966094717072) (lf 9150611998930776129622) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507191877809) (lf 990896381021896716) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14966595739) (lf 1080959577006932014) (lf 999917877820325958) (lf 14966595739)) (node (lf 1548349) (lf 8265060175009817395246) (lf 1548349) (lf 1548349)) (node (lf 136904298930391) (lf 1022425976996937748) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775325369) (lf 14899331086) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 122887) (lf 3457327) (lf 118757322850326) (lf 122887)) (node (lf 7046832169) (lf 1117005965339246597) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489704943750) (lf 7896125300132025040954) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798886) (lf 1022418282294476848) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9961593105863934074886) (lf 3473755) (lf 999895885305741348) (lf 9961593105863934074886)) (node (lf 7010555477762724118670) (lf 1080990363332509798) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858300559) (lf 1026933971449708622) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859755) (lf 127558584336488) (lf 1859755) (lf 1859755))) (node (node (lf 963853893275631750) (lf 113258757996549) (lf 7969849224932702535736) (lf 963853893275631750)) (node (lf 4228325427) (lf 125351037141020) (lf 4228325427) (lf 4228325427)) (node (lf 1531272257522516036) (lf 8855473108646722584676) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023669) (lf 8559955861018387841038) (lf 2023669) (lf 2023669))) (node (node (lf 14966841487) (lf 963869285364187188) (lf 14966841487) (lf 14966841487)) (node (lf 1564859) (lf 8265105211006091182126) (lf 1564859) (lf 1564859)) (node (lf 15034196172) (lf 1022425977131155478) (lf 15034196172) (lf 15034196172)) (node (lf 25502253116) (lf 999887088138846228) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 598021) (lf 3309881) (lf 990893083426488346) (lf 598021)) (node (lf 1433771) (lf 126452897726548) (lf 1433771) (lf 1433771)) (node (lf 14027399365) (lf 1008908577555513402) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642343) (lf 124809469427768) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288604689) (lf 3408231) (lf 8560081975002093977638) (lf 3288604689)) (node (lf 11879702673) (lf 837765192095219740) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092016033906830) (lf 8855473096552094679118) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941733) (lf 6051198665889813790732) (lf 1941733) (lf 1941733))) (node (node (lf 10805780629) (lf 5637373959) (lf 999913479102660668) (lf 10805780629)) (node (lf 3825639465) (lf 1035953265466703900) (lf 3825639465) (lf 3825639465)) (node (lf 122610110881991) (lf 1022418279878557708) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712114405) (lf 7305658328797149446158) (lf 16712114405) (lf 16712114405))) (node (node (lf 1319065) (lf 918836583665713157) (lf 1319065) (lf 1319065)) (node (lf 12685090977) (lf 9150666020136072118318) (lf 12685090977) (lf 12685090977)) (node (lf 1144037465621446862) (lf 124809334964250) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3482023) (lf 7674692292762348781588) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548875) (lf 3195157) (lf 84672461881366) (lf 548875)) (node (lf 88255274414891845003001860) (lf 1116994971095728186) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55530505183301) (lf 9150512901047276126260) (lf 55530505183301) (lf 55530505183301)) (node (lf 1013431976714698912) (lf 15235022880) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1646745) (lf 3457357) (lf 990888685782564896) (lf 1646745)) (node (lf 12684927117) (lf 1117010363385823237) (lf 12684927117) (lf 12684927117)) (node (lf 12249124497688531386380) (lf 9371972912422530613306) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 136905372803241) (lf 1044959920871243838) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403094675) (lf 3424627) (lf 122060555993126) (lf 10403094675)) (node (lf 837768498751226002) (lf 1144013269854748700) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 132506252353743) (lf 1144039658134208596) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718415) (lf 990882087370522636) (lf 17114718415) (lf 17114718415))) (node (node (lf 33537051025429) (lf 918829990421299246) (lf 990900782826569796) (lf 33537051025429)) (node (lf 11584834534455804051482) (lf 7600896323561772761134) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332287348809) (lf 1022435872199081998) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781975) (lf 8560145012202737745934) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335443) (lf 3211553) (lf 103364159832086) (lf 1335443)) (node (lf 1035920284480454790) (lf 963883579015348302) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217785703672605851654) (lf 8486529193584326639668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132933) (lf 1022421580158320678) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 13624369291) (lf 3408215) (lf 114359947362336) (lf 13624369291)) (node (lf 34637770711055) (lf 1035953267681312868) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132620) (lf 1144026463994544204) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 614443) (lf 124809469624400) (lf 614443) (lf 614443))) (node (node (lf 99516071190675) (lf 3473789) (lf 990906279042613296) (lf 99516071190675)) (node (lf 103916265447573) (lf 1117004865827602460) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 9150666042126304673878) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587504) (lf 990900779068473356) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12819112079) (lf 1144009971790233646) (lf 999917878491414608) (lf 12819112079)) (node (lf 4094074909) (lf 8265069182209072152622) (lf 4094074909) (lf 4094074909)) (node (lf 136904298930377) (lf 124809334915092) (lf 136904298930377) (lf 136904298930377)) (node (lf 136904835801273) (lf 990874391325884436) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1171591) (lf 3260721) (lf 127553416003606) (lf 1171591)) (node (lf 12416524455) (lf 1144027564110495822) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 8855355991966666555450) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 138003474677808) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 113811198713999) (lf 3375457) (lf 990895283120865316) (lf 113811198713999)) (node (lf 8781505959783715618958) (lf 1144040757645852677) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131406606508239) (lf 1144027563506171982) (lf 131406606508239) (lf 131406606508239)) (node (lf 9224444023323630321834) (lf 127558584352872) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3825410071) (lf 139647037456389) (lf 990910677626060856) (lf 3825410071)) (node (lf 4228325399) (lf 139646433132572) (lf 4228325399) (lf 4228325399)) (node (lf 1531272257522401300) (lf 9372026978707803340900) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007219) (lf 999881590177972238) (lf 2007219) (lf 2007219))) (node (node (lf 999903581619568782) (lf 1026919680013271092) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 2089151) (lf 9150548926545760272430) (lf 2089151) (lf 2089151)) (node (lf 1810636) (lf 138003474464790) (lf 1810636) (lf 1810636)) (node (lf 1720444884563640382) (lf 90169885884436) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 335897) (lf 3473723) (lf 999902481704517658) (lf 335897)) (node (lf 11745452195) (lf 136347495596037) (lf 11745452195) (lf 11745452195)) (node (lf 15638077641) (lf 1116994970223018042) (lf 15638077641) (lf 15638077641)) (node (lf 66527500738601) (lf 16845832248) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10805715087) (lf 3178857) (lf 7969822193439333613606) (lf 10805715087)) (node (lf 1450129) (lf 1008901980485435420) (lf 1450129) (lf 1450129)) (node (lf 62127843434569) (lf 9372026966613175435342) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523751535) (lf 7231790286609372577804) (lf 8523751535) (lf 8523751535))) (node (node (lf 14563942553) (lf 125351036682245) (lf 118759872987196) (lf 14563942553)) (node (lf 8120639513) (lf 1080990361923141660) (lf 8120639513) (lf 8120639513)) (node (lf 119311441649815) (lf 1022435872064864268) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 8560036925811680657422) (lf 2023543) (lf 2023543))) (node (node (lf 1843361) (lf 927843786880041018) (lf 1843361) (lf 1843361)) (node (lf 104466222612656) (lf 7600896326860307644468) (lf 104466222612656) (lf 104466222612656)) (node (lf 193520556769312) (lf 15234973722) (lf 193520556769312) (lf 193520556769312)) (node (lf 3178761) (lf 990896381558767636) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326229) (lf 87970996813846) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 1144016568389681159) (lf 15369412773) (lf 15369412773)) (node (lf 97926681115941660810297348) (lf 1080962874132299828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843875) (lf 1022418281489170468) (lf 843875) (lf 843875))) (node (node (lf 1006739467) (lf 3440975) (lf 7010609512704666730528) (lf 1006739467)) (node (lf 1062952877965000868) (lf 1144031961552699397) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 114912724082829) (lf 9150666026733141884986) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150634525732254580904) (lf 1022431477776384068) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12013723795) (lf 3375481) (lf 990893084902883376) (lf 12013723795)) (node (lf 33538930286629) (lf 963872580610506780) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178579145) (lf 1117024657037197396) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 990888684440387596) (lf 1974385) (lf 1974385))) (node (node (lf 33537319477261) (lf 95666572001326) (lf 999913479639531588) (lf 33537319477261)) (node (lf 103916399648923) (lf 8412553062806469427246) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526963769429) (lf 16845488142) (lf 66526963769429) (lf 66526963769429)) (node (lf 66527500640313) (lf 990900779202691086) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 106501) (lf 3178789) (lf 107762206408726) (lf 106501)) (node (lf 2751782949) (lf 1026933973664432206) (lf 2751782949) (lf 2751782949)) (node (lf 118211393151171) (lf 8855473082258443518004) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074085041039229124) (lf 1022431475763118118) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 81000833945388945089052676) (lf 3178841) (lf 14765260832) (lf 81000833945388945089052676)) (node (lf 97318524510351) (lf 1080989263955099748) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523106831) (lf 9371909871923351961676) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056429) (lf 120960775381080) (lf 2056429) (lf 2056429))) (node (node (lf 98966046916740) (lf 3383707) (lf 118759067680816) (lf 98966046916740)) (node (lf 134702591025301) (lf 1008919572671741980) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839151171) (lf 9150612004428334268512) (lf 5839151171) (lf 5839151171)) (node (lf 1085497268139327664) (lf 118756651761676) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12819062935) (lf 918833285130780677) (lf 127557308317776) (lf 12819062935)) (node (lf 12685107381) (lf 9371873826633658515502) (lf 12685107381) (lf 12685107381)) (node (lf 1117015867454570648) (lf 15234924564) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 9187586568371679461560) (lf 7674539170375017906196) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 57349) (lf 3473717) (lf 999887088541499418) (lf 57349)) (node (lf 15637749925) (lf 123151745449991) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 7896134307331279798330) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394278) (lf 16845766704) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187857) (lf 3490145) (lf 990906278237306916) (lf 1187857)) (node (lf 1369121227842846736) (lf 1144046255204073477) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 131406606491847) (lf 8855401038958056620110) (lf 131406606491847) (lf 131406606491847)) (node (lf 7584194637) (lf 5903597691702104670220) (lf 7584194637) (lf 7584194637))) (node (node (lf 5972893717) (lf 98964972404764) (lf 14899675192) (lf 5972893717)) (node (lf 4228276247) (lf 1080981565829988380) (lf 4228276247) (lf 4228276247)) (node (lf 12618104419557713788998) (lf 9372063014101892137072) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023603) (lf 84671925010446) (lf 2023603) (lf 2023603))) (node (node (lf 53328528777241) (lf 1080962874132037637) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114325167) (lf 8855446057362144362542) (lf 17114325167) (lf 17114325167)) (node (lf 15101321431) (lf 15234940950) (lf 15101321431) (lf 15101321431)) (node (lf 1148555360443678942) (lf 999895884231999508) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1187975) (lf 3350935) (lf 990906277566218266) (lf 1187975)) (node (lf 12550758539) (lf 139646903238740) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 8486466146488078221370) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404901) (lf 1022435875286089788) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11879456909) (lf 3359083) (lf 7010609516003201613862) (lf 11879456909)) (node (lf 16174686353) (lf 1116988373152940060) (lf 16174686353) (lf 16174686353)) (node (lf 53331750395921) (lf 1035945568885194836) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449927759) (lf 82472767504396) (lf 7449927759) (lf 7449927759))) (node (node (lf 32437539397643) (lf 131950321729564) (lf 14899707964) (lf 32437539397643)) (node (lf 16711622837) (lf 1144046255204073500) (lf 16711622837) (lf 16711622837)) (node (lf 122609976533143) (lf 1044959917515800588) (lf 122609976533143) (lf 122609976533143)) (node (lf 991351) (lf 999895883829346318) (lf 991351) (lf 991351))) (node (node (lf 2617548835) (lf 963872583899070522) (lf 2617548835) (lf 2617548835)) (node (lf 103366442483872) (lf 8855274923874838855732) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025212113) (lf 1022413883174158368) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293449) (lf 108861583835156) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 91269531746326) (lf 1597573)) (node (lf 3154436131) (lf 1035940071326973957) (lf 3154436131) (lf 3154436131)) (node (lf 918844288368394372) (lf 8855401024664405458996) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892579) (lf 1022431475628900388) (lf 1892579) (lf 1892579))) (node (node (lf 2885902347) (lf 3293521) (lf 8560136014899087638560) (lf 2885902347)) (node (lf 1062952877964951692) (lf 1035951066443415557) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 114912724033677) (lf 7896134317226884448332) (lf 114912724033677) (lf 114912724033677)) (node (lf 893027) (lf 124809335324742) (lf 893027) (lf 893027))) (node (node (lf 7748434236364146507923) (lf 3473785) (lf 990895283926171696) (lf 7748434236364146507923)) (node (lf 11363464596172608782372) (lf 1116994970222805020) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 132506252353737) (lf 8855446079352376918102) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510992464) (lf 101164465455116) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10478020867438799912972) (lf 1026916381478387758) (lf 14765555780) (lf 10478020867438799912972)) (node (lf 9224227824150620029082) (lf 9371783754641110941742) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103972048106303450790821912) (lf 1022407285298987028) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 13872496543862660726840) (lf 999917874062229518) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1155205) (lf 3309861) (lf 990906277297782806) (lf 1155205)) (node (lf 3288670245) (lf 1080977167783411717) (lf 3288670245) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 9372026952319524274228) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074083391570215076) (lf 138003608813606) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 918813498284261508) (lf 3342681) (lf 91270471270436) (lf 918813498284261508)) (node (lf 105015240155279) (lf 1144039658604183652) (lf 105015240155279) (lf 105015240155279)) (node (lf 12322920481182758551566) (lf 9372026965513663807564) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2056431) (lf 14496325720) (lf 2056431) (lf 2056431))) (node (node (lf 10256777027746147745798) (lf 3506559) (lf 7010609525898806263864) (lf 10256777027746147745798)) (node (lf 9002857885867424759956) (lf 1117005965339246620) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117661905731730) (lf 9371981940512506298464) (lf 117661905731730) (lf 117661905731730)) (node (lf 811091) (lf 14899314700) (lf 811091) (lf 811091))) (node (node (lf 14966841499) (lf 927840488345157684) (lf 127558248792168) (lf 14966841499)) (node (lf 8523341883) (lf 1035923578652622894) (lf 8523341883) (lf 8523341883)) (node (lf 23220338762) (lf 1022407285433204758) (lf 23220338762) (lf 23220338762)) (node (lf 2056379) (lf 6936696429023057936404) (lf 2056379) (lf 2056379)))) (node (node (node (lf 598023) (lf 3473719) (lf 91269800181786) (lf 598023)) (node (lf 1400875) (lf 125351037140999) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 8855364999165921312826) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243941) (lf 1022425979412856888) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5435957263) (lf 3424613) (lf 127554355527716) (lf 5435957263)) (node (lf 11879702673) (lf 1144050653250650117) (lf 11879702673) (lf 11879702673)) (node (lf 8191291231262545068174) (lf 9150593980134220103758) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177957) (lf 78074720927756) (lf 16175177957) (lf 16175177957))) (node (node (lf 10268893333) (lf 112155286536197) (lf 104466221613116) (lf 10268893333)) (node (lf 11437512784544570687510) (lf 1035951066443415580) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 12618104419007622332438) (lf 1022401787203895308) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859795) (lf 87970459942926) (lf 1859795) (lf 1859795))) (node (node (lf 1297089471455658008) (lf 1144013269854748677) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 12819308721) (lf 9150611976940543574062) (lf 12819308721) (lf 12819308721)) (node (lf 140202699579599) (lf 1022420479841370138) (lf 140202699579599) (lf 140202699579599)) (node (lf 9408965512754617893054) (lf 999900282278576148) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1187973) (lf 3260741) (lf 14765211674) (lf 1187973)) (node (lf 11476967565) (lf 1008923973335646294) (lf 11476967565) (lf 11476967565)) (node (lf 13758980291) (lf 8412724206189379584058) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404841) (lf 1044959920737026108) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14027202705) (lf 3285391) (lf 990896382766727206) (lf 14027202705)) (node (lf 483379) (lf 927840484519739420) (lf 483379) (lf 483379)) (node (lf 101553901283135817486237712) (lf 1026943867054456916) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7449731119) (lf 84671790792716) (lf 7449731119) (lf 7449731119))) (node (node (lf 10404224881745549475850) (lf 136348502523932) (lf 108864402407486) (lf 10404224881745549475850)) (node (lf 1116994424494424216) (lf 7896017207143898185774) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8191327264458147414166) (lf 1022405085873045518) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798679) (lf 999900281875922958) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013838499) (lf 1026922978682372154) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 918833285667848244) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 1022424878290599968) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326221) (lf 999917874464882708) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90119) (lf 3293455) (lf 127553281785876) (lf 90119)) (node (lf 55528894308389) (lf 1080966172666970117) (lf 55528894308389) (lf 55528894308389)) (node (lf 8338874188302428700867) (lf 8265069185507607035956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714764496) (lf 124809469231136) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1384593) (lf 3260743) (lf 91270202834976) (lf 1384593)) (node (lf 12685025421) (lf 1035945571099918422) (lf 12685025421) (lf 12685025421)) (node (lf 44535388921925) (lf 8486529196882861523002) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835899593) (lf 124809335259198) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1812127763) (lf 3482023) (lf 114360350015526) (lf 1812127763)) (node (lf 12148170899) (lf 1035926877187244060) (lf 12148170899) (lf 12148170899)) (node (lf 114912858316945) (lf 1035953265466703956) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718439) (lf 990879888347234316) (lf 17114718439) (lf 17114718439))) (node (node (lf 18143888236557) (lf 810743599364210734) (lf 14765506622) (lf 18143888236557)) (node (lf 34638576115739) (lf 9150395804158429397038) (lf 34638576115739) (lf 34638576115739)) (node (lf 1777753) (lf 1022425976594284558) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 8560136005003482988558) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1204363) (lf 3490077) (lf 101165136543766) (lf 1204363)) (node (lf 127005338427555) (lf 1144026464464650316) (lf 127005338427555) (lf 127005338427555)) (node (lf 1630279) (lf 8855446060660679245876) (lf 1630279) (lf 1630279)) (node (lf 13134568226422340206660) (lf 1022413883576811558) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 13624254603) (lf 3473749) (lf 107762877497376) (lf 13624254603)) (node (lf 26941189316623) (lf 1144037459715145824) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 1035940071327039564) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909355) (lf 1022435876628267088) (lf 909355) (lf 909355))) (node (node (lf 83418980732527781374738436) (lf 3391869) (lf 7674728336952530599984) (lf 83418980732527781374738436)) (node (lf 101716973740181) (lf 1008918473160097820) (lf 101716973740181) (lf 101716973740181)) (node (lf 8855446076609906966672) (lf 9371972927815693402198) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057660081) (lf 999903580276637708) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805764239) (lf 1116988374025961518) (lf 14765572166) (lf 10805764239)) (node (lf 33539064504349) (lf 9371864819434403758126) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709622509721) (lf 1022431474555158548) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905641238745) (lf 127552879132686) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 188423) (lf 3522863) (lf 122060555862038) (lf 188423)) (node (lf 7046897705) (lf 1117005966346223694) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 8265060181606887161914) (lf 1646665) (lf 1646665)) (node (lf 108203214782563297027211302) (lf 1022420481317765168) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9961593105863866925062) (lf 3490139) (lf 8560081973902582349860) (lf 9961593105863866925062)) (node (lf 8781505959783715651750) (lf 1080990363466727526) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609573945543) (lf 1035941170838667342) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056395) (lf 1802339) (lf 2056395) (lf 2056395))) (node (node (lf 1253401) (lf 9060384773) (lf 104465953177656) (lf 1253401)) (node (lf 3825623079) (lf 126450682986524) (lf 3825623079) (lf 3825623079)) (node (lf 1531272257522515988) (lf 9150621013826612281444) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056437) (lf 81373390077966) (lf 2056437) (lf 2056437))) (node (node (lf 855771900466610318) (lf 1008905281503756340) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 17114325179) (lf 8412679163596036030510) (lf 17114325179) (lf 17114325179)) (node (lf 15034196172) (lf 1022431474689376278) (lf 15034196172) (lf 15034196172)) (node (lf 25502253116) (lf 87970862596116) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 204817) (lf 3359035) (lf 101165404979226) (lf 204817)) (node (lf 1400995) (lf 131948912214021) (lf 1400995) (lf 1400995)) (node (lf 14564270277) (lf 1026922976333430842) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642341) (lf 138003608961080) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5436088337) (lf 3424615) (lf 96768163708966) (lf 5436088337)) (node (lf 16174686383) (lf 927837185984806940) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 9150621001731984375886) (lf 1712209) (lf 1712209)) (node (lf 1941709) (lf 6789068428839538032652) (lf 1941709) (lf 1941709))) (node (node (lf 12416393365) (lf 9060384796) (lf 114361826410556) (lf 12416393365)) (node (lf 3825639449) (lf 1080989262411497500) (lf 3825639449) (lf 3825639449)) (node (lf 135804653084887) (lf 1022420478901846028) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712114357) (lf 7674593210272011567118) (lf 16712114357) (lf 16712114357))) (node (node (lf 15100813465) (lf 918836587491065914) (lf 15100813465) (lf 15100813465)) (node (lf 12685025441) (lf 9372026949020989390894) (lf 12685025441) (lf 12685025441)) (node (lf 1843297) (lf 124809469181978) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 990895282047123476) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3227925) (lf 6789122477532624715798) (lf 286739)) (node (lf 12148056227) (lf 1116994971229945914) (lf 12148056227) (lf 12148056227)) (node (lf 55531042086981) (lf 9371873829932193398836) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976446263456) (lf 16845635616) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1646761) (lf 3490125) (lf 96767761055776) (lf 1646761)) (node (lf 15906152589) (lf 1117010364258517078) (lf 15906152589) (lf 15906152589)) (node (lf 12249124496039062568972) (lf 8855473085556978401338) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9150666052579048063176) (lf 12751495230) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12013707411) (lf 3473779) (lf 14765309990) (lf 12013707411)) (node (lf 1482805) (lf 918836583665713180) (lf 1482805) (lf 1482805)) (node (lf 123709085573265) (lf 1080990361923141716) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114718383) (lf 990883186882166796) (lf 17114718383) (lf 17114718383))) (node (node (lf 33537051025421) (lf 927837189676056622) (lf 999907982081310788) (lf 33537051025421)) (node (lf 11584834534455803985946) (lf 837765193840148526) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 66526963769431) (lf 124809334865934) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 104463134605326) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597587) (lf 3244321) (lf 7674701301061115166742) (lf 1597587)) (node (lf 1035923583082487942) (lf 1008919575154917454) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217821732469624815622) (lf 8855464075059188760628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134705812644005) (lf 1022424878693253158) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 990910676015448096) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 1080989262411497477) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 8486466156383682871372) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13355938164704931299370) (lf 1044959922079203408) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 810731505810817156) (lf 3506557) (lf 8560226095687728234544) (lf 810731505810817156)) (node (lf 134702859493557) (lf 1144026463994478620) (lf 134702859493557) (lf 134702859493557)) (node (lf 5839167571) (lf 9372026971011221946454) (lf 5839167571) (lf 5839167571)) (node (lf 8892402629997261095088) (lf 108861046964236) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14966595727) (lf 1144009971924451374) (lf 122060556337232) (lf 14966595727)) (node (lf 1423171021246464028) (lf 8486430111093989425198) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 136904298930329) (lf 124809469132820) (lf 136904298930329) (lf 136904298930329)) (node (lf 1121531563521933528) (lf 82473304375316) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1237127) (lf 3309873) (lf 6936696432321592819738) (lf 1237127)) (node (lf 15637749927) (lf 117653516222469) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 9150503897146556252218) (lf 7047028807) (lf 7047028807)) (node (lf 131407143297191) (lf 124809469362224) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13892706443) (lf 3408225) (lf 103365099356196) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 1144040758115811430) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609573945487) (lf 8265105228598277226574) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941613) (lf 1859806) (lf 1941613) (lf 1941613))) (node (node (lf 5972893719) (lf 95666437472284) (lf 118759604551736) (lf 5972893719)) (node (lf 3825524759) (lf 1008923970718318620) (lf 3825524759) (lf 3825524759)) (node (lf 1761367) (lf 9372063007504822370404) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 82472901722126) (lf 2056439) (lf 2056439))) (node (node (lf 999903581619536014) (lf 1026919677798285319) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 12819325103) (lf 9371909855430677545006) (lf 12819325103) (lf 12819325103)) (node (lf 15034196172) (lf 124809469149206) (lf 15034196172) (lf 15034196172)) (node (lf 210015244697662) (lf 91269397528596) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 598057) (lf 3506491) (lf 103364428267546) (lf 598057)) (node (lf 12550791339) (lf 136348368306260) (lf 12550791339) (lf 12550791339)) (node (lf 15638143177) (lf 1144016568389894202) (lf 15638143177) (lf 15638143177)) (node (lf 108807456308923179341512744) (lf 1022421581634715708) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11879456911) (lf 3228009) (lf 999900283486535718) (lf 11879456911)) (node (lf 1974449) (lf 1026916379263352860) (lf 1974449) (lf 1974449)) (node (lf 62128917192783) (lf 9372062995410194464846) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 990873291277369356) (lf 7584211023) (lf 7584211023))) (node (node (lf 14564139161) (lf 125353386082332) (lf 122060556173372) (lf 14564139161)) (node (lf 11511308765289616048152) (lf 1117019159478976540) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804250415255) (lf 124809334849548) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523817079) (lf 91268994875406) (lf 8523817079) (lf 8523817079))) (node (node (lf 15100813465) (lf 102260219002885) (lf 15100813465) (lf 15100813465)) (node (lf 104466222612640) (lf 7896044232040197341236) (lf 104466222612640) (lf 104466222612640)) (node (lf 193520556703776) (lf 16845586458) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211529) (lf 104463537258516) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 90170020102166) (lf 1138821)) (node (lf 8412526037914533249156) (lf 1144016568994218042) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 112713432342723) (lf 1144013269855010868) (lf 112713432342723) (lf 112713432342723)) (node (lf 811075) (lf 1022420480512458788) (lf 811075) (lf 811075))) (node (node (lf 1812045835) (lf 3457359) (lf 7674692299359418548256) (lf 1812045835)) (node (lf 1062946280492531852) (lf 1144031961552699399) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 121509793849485) (lf 9372026955618059157562) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150666052579047833768) (lf 15235317828) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14161207443) (lf 3408249) (lf 999900284157624368) (lf 14161207443)) (node (lf 33538930286613) (lf 1008908577555300380) (lf 33538930286613) (lf 33538930286613)) (node (lf 132506252353741) (lf 1144046255204073556) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722695761) (lf 999895883695128588) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 33537050976269) (lf 963865986695086126) (lf 114362363281476) (lf 33537050976269)) (node (lf 103916399583387) (lf 8486340039101441851438) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426865689) (lf 1022399588717477908) (lf 66526426865689) (lf 66526426865689)) (node (lf 1693419988264484952) (lf 108861181181966) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 172037) (lf 3195173) (lf 990900779739562006) (lf 172037)) (node (lf 3288670247) (lf 1035941170838618117) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 9150620987438333214772) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003074085041039229092) (lf 1022435873809694758) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 9887797112474236461060) (lf 3211609) (lf 14899478560) (lf 9887797112474236461060)) (node (lf 105015240155303) (lf 1117018060839911524) (lf 105015240155303) (lf 105015240155303)) (node (lf 43435743043599) (lf 8412724216084984234060) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941707) (lf 124809335472216) (lf 1941707) (lf 1941707))) (node (node (lf 98966248267908) (lf 3408255) (lf 122060556075056) (lf 98966248267908)) (node (lf 134702322458773) (lf 1026933971449659420) (lf 134702322458773) (lf 134702322458773)) (node (lf 679955) (lf 9371972933313251541088) (lf 679955) (lf 679955)) (node (lf 974947) (lf 122060555780108) (lf 974947) (lf 974947))) (node (node (lf 14966546583) (lf 927840484519739397) (lf 122060556402776) (lf 14966546583)) (node (lf 1548469) (lf 963865983540953134) (lf 1548469) (lf 1548469)) (node (lf 1117012018962432152) (lf 16845537300) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1121531562716496056) (lf 990876590349172756) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 139271) (lf 3506485) (lf 87971265249306) (lf 139271)) (node (lf 12416589993) (lf 123154362794068) (lf 12416589993) (lf 12416589993)) (node (lf 5973352521) (lf 8265069188806141919290) (lf 5973352521) (lf 5973352521)) (node (lf 9076843046387410583718) (lf 1022420481854636088) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1140973581) (lf 3514795) (lf 122060555976740) (lf 1140973581)) (node (lf 11216124826914795094032) (lf 1144046255673950320) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122609439662223) (lf 9150548944137946316878) (lf 122609439662223) (lf 122609439662223)) (node (lf 893029) (lf 6493893502061884063756) (lf 893029) (lf 893029))) (node (node (lf 3825475609) (lf 98965106622492) (lf 7674701321951836094524) (lf 3825475609)) (node (lf 3422871575) (lf 1117010363385823260) (lf 3422871575) (lf 3422871575)) (node (lf 12618104419557713788950) (lf 1022395190134030348) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056419) (lf 6493974567954688507918) (lf 2056419) (lf 2056419))) (node (node (lf 53328528777233) (lf 1080962875541815348) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819341497) (lf 9150593962542034059310) (lf 12819341497) (lf 12819341497)) (node (lf 140202833862863) (lf 16845553686) (lf 140202833862863) (lf 140202833862863)) (node (lf 1148555360443678910) (lf 96766955749396) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1253511) (lf 3547567) (lf 114359544709146) (lf 1253511)) (node (lf 11879669925) (lf 139646433132551) (lf 11879669925) (lf 11879669925)) (node (lf 630859) (lf 8855401027962940342330) (lf 630859) (lf 630859)) (node (lf 136904835916005) (lf 124809335242812) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14026940557) (lf 3391851) (lf 990895283255083046) (lf 14026940557)) (node (lf 1466419) (lf 1144009971319816220) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 1080981565829988436) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449927727) (lf 5903651734897633214476) (lf 7449927727) (lf 7449927727))) (node (node (lf 3959660571) (lf 131950455947292) (lf 127555966140476) (lf 3959660571)) (node (lf 136901614280873) (lf 1144050653250650140) (lf 136901614280873) (lf 136901614280873)) (node (lf 135804653068439) (lf 15234859020) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800679) (lf 8560081961807954444302) (lf 8523800679) (lf 8523800679))) (node (node (lf 2885984291) (lf 1008908580172857402) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 9150422829054728552500) (lf 1597507) (lf 1597507)) (node (lf 123710025212065) (lf 1022418281220735008) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326217) (lf 990906277163565076) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3293463) (lf 96767089967126) (lf 1138823)) (node (lf 6912598055) (lf 1035940073407561804) (lf 6912598055) (lf 6912598055)) (node (lf 8412634141899923931268) (lf 9150548929844295155764) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859779) (lf 1022435873675477028) (lf 1859779) (lf 1859779))) (node (node (lf 5033385995) (lf 3342673) (lf 103364830920736) (lf 5033385995)) (node (lf 1433647) (lf 1035951068658057312) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 9150512914241415659596) (lf 121510062301325) (lf 121510062301325)) (node (lf 893003) (lf 124809469542470) (lf 893003) (lf 893003))) (node (node (lf 1220629) (lf 3506553) (lf 999902483180912688) (lf 1220629)) (node (lf 11363464596172608782356) (lf 1144016568389681180) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 132506252353681) (lf 9150593984532266614870) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510992432) (lf 7010609501709550452748) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805797015) (lf 1035923578652311557) (lf 127556503011396) (lf 10805797015)) (node (lf 9224227824150619963546) (lf 7600977388355065577518) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 103972048137830297584074776) (lf 1022408384810631188) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1693419987324829752) (lf 118756785979406) (lf 1693419987324829752) (lf 1693419987324829752)))) (node (node (node (lf 1220741) (lf 3162407) (lf 999913476552523798) (lf 1220741)) (node (lf 3825541157) (lf 1080977169192976462) (lf 3825541157) (lf 3825541157)) (node (lf 8486430125394151096454) (lf 9372062981116543303732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 1044959919260631078) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3359067) (lf 6789194542823244169252) (lf 1171471)) (node (lf 131403519221903) (lf 1144039658134208519) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322920480632667160590) (lf 9372062994310682837068) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1958091) (lf 15235481688) (lf 1958091) (lf 1958091))) (node (node (lf 118207768879251) (lf 3539327) (lf 990895284463042616) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 1144027563506122780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972369477) (lf 9150666047623862812768) (lf 48933972369477) (lf 48933972369477)) (node (lf 811059) (lf 127552744914956) (lf 811059) (lf 811059))) (node (node (lf 12819030159) (lf 98961684070405) (lf 1818844) (lf 12819030159)) (node (lf 69823216705583) (lf 1080959575597416494) (lf 69823216705583) (lf 69823216705583)) (node (lf 23220338714) (lf 1022408384944848918) (lf 23220338714) (lf 23220338714)) (node (lf 3113068) (lf 7010483405318030360596) (lf 3113068) (lf 3113068)))) (node (node (node (lf 139269) (lf 3522871) (lf 990888685379911706) (lf 139269)) (node (lf 3959808043) (lf 125353386082388) (lf 3959808043) (lf 3959808043)) (node (lf 14027399367) (lf 9150512904345811009594) (lf 14027399367) (lf 14027399367)) (node (lf 66527500755045) (lf 1022431476971077688) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214731789) (lf 3457381) (lf 6789194543922755797030) (lf 2214731789)) (node (lf 16174686383) (lf 1144050653720461432) (lf 16174686383) (lf 16174686383)) (node (lf 8781587041621250719886) (lf 9371954909019137376334) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175177933) (lf 5534689831825006821388) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805780631) (lf 112159246352412) (lf 107764756545596) (lf 10805780631)) (node (lf 11437512781245633052694) (lf 1080987063388209180) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 122610110882003) (lf 1022405085738827788) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 999889286759481358) (lf 1859763) (lf 1859763))) (node (node (lf 1297089471455658000) (lf 1144013270325116980) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 12819308705) (lf 9371972905825460846638) (lf 12819308705) (lf 12819308705)) (node (lf 14967038159) (lf 1022425977399590938) (lf 14967038159) (lf 14967038159)) (node (lf 3162371) (lf 8560117993903508357140) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1253509) (lf 3293509) (lf 14899429402) (lf 1253509)) (node (lf 12684976269) (lf 1026938369496236037) (lf 12684976269) (lf 12684976269)) (node (lf 13758980235) (lf 8486511182484352008250) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915977) (lf 12617277500) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7674638256168252850316) (lf 3375473) (lf 104464745218086) (lf 7674638256168252850316)) (node (lf 417827) (lf 98961684070428) (lf 417827) (lf 417827)) (node (lf 101553901350691461164236816) (lf 1035951066443415636) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194343) (lf 6493974566855176880140) (lf 16175194343) (lf 16175194343))) (node (node (lf 12550627475) (lf 139646432673797) (lf 990906279982137406) (lf 12550627475)) (node (lf 1531963) (lf 8264952088618760306734) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 1022408384407977998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974951) (lf 8560117990604973473806) (lf 974951) (lf 974951))) (node (node (lf 11476983971) (lf 1035930175722176517) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 8855355988668131672116) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961617) (lf 1022425977802244128) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162383) (lf 118757188632596) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p37501 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb6c163533585b60b2a999c85d2663241c47451d18bb64742997c43b0ca524ce49988670f9a4cb639d838aa657233c2f65329a40a2492993c929119d4c962148ea29123249449a8890a4f7185493d53238eee1bcc3e553218852190a98fc17325471fac951531d8cba1c7a98dc50509bd4c6623d84a6a62f11a4048531588f24c4e97e85c0a62311e4987c5330b79208e4908822a61b20c4985c7f300e12186489886090cb232c43253098a66155a983c7bd07a21f6a982c6df0e554c0e43487caa6031d541cd52ff8dda1f2a97ec17323cd4bee382873091f323e435752f98e021f5297bc78b0fa94bd621491a88fc71f8c49352f388ee472a978c6db25154bbe3de826f07860e7a976c26f0d994bae184830b08fe1b32974c0d109c14b9e3f592a325134a2445f52e5926a22fa951c5c10b7e1a9495152e3919e17ba46ac7010fb523063bd87ce8fd724cc49b87eb0fc6249446092e28fcf1f9c46a486380e2218c1b752e38b824b8634f87bea5bf1bb494a52dd8b9646fa2dac36305a20faa2d8c5b1011a16d296dc7bd07a61f7294fc7bd253d160e3de878b078e1f622bec5830ea615f296cc6fb0ef60f043e652d78e061b3296ac483090200ca969c7bf108e4b463bb86f30f99191e30a8646a59f1874384843b0f1a1962966c47b25194b2e1e887d6a593093c1248636a58f1874310822a91eb1fac47a86aea58b175430752c38f8e4b063578925126a23d295fc2e707e14af63709247052a0b7c11548c78fce231a95dc6db25714aa695488c0a5731efc95bc9250fd622fc49991eea56b149c2de52b392522302958c77b255f1b4c37692ada5161f2a23fc47f08fa00ca293c52711814aae13487bd079e0e6a954c52725294a9e32e8644a54b49f449c52a38e721f2a950c61f0c4200ca94fc3c507454a763bc87caa53724b4446c90711194a663e29297924a1fac49992958ef61f2a949c7eb12661f32948c71f251f249c494890091ff471c47f528d8dce48f2945c93325131fac49287bea50f1bb43e652858f8a24943f589330f953ca68518fef03223ca2941c20104614a06068826f079e0b2a93fc61b0dca48f2434c7c3108f49a449948438da61efa3f2c6c10d7a211a25bc61510d221b43f187e51086239447c82b1096e191a423c3b3073512de25b86ae8fd31fa4423527d9236239a47bc8f70d5d49ee2148646916323a448388b0a4f31b0435882d1052949963e99265055d49de35788c5120e23e28ebd1d70fa549d635086ad0e420a8c25e527384be0bf41c952718a5e1552937c8bf126a222a936c9370f9549ae45f9269926a2492933c9071089499642289071275498e114870b0459498602882290e1648a2431c8630fe723f43f9464b87fa10fa15dc0510c960aec1154343808209240fd821686730ce43a68342856f014412582b70451497e0a88105024a077492ec80d24b7248c416525981be0762088c111021e1d8a92bc3030735495601f8767026d494e2af85670ec542a622684572151494601f8167012148ce32684632465493e30e864f0d99493619e83390ece1da412a8694a497014c201847b08794926028826504ce08aa923c24b04920a52922c6e30dbe1a4a921c4d3080610f2920c691247e110c22084c707fa129a91fc45d08be129a348c4d30d2148f63de82690d9948ee384923988f61b32919c051246548de028824d012104be086812ea46b04340b3812ea46708b40188440a463117c2638528a45f014c2318090a45b42e438d90aca45702f43738294906f248c41b522580a24892914c24900a207ec1165227856e001a912c22d00360242003c051049608ba000c00d000e0004038842b0fda220e4908882a4471eec3c19218a443144c048521f8fd624943e3521d90ce21bc3f587e7124a231c2e0921b8d3e1f1a90cc70f07961f5a90bc3910e82170a90ac37906f60242909c46d0121484690787c7124a1fac433890907161aac3a1520f8d3a1a843a1838b241b243448d886aa417042c09a5209810a16ca903c71109c9481649a8866a4070bf43bd83932403478c3e651e9a3d217aa8ffc9351199149e3f189368a4314840448526a3fb13a423a848ca3f710d401951f989d217ba8e2cb6d238a05cc0bb8c8f23cf0f148efc7bd04d20ecc1cf51c59aa22db48e28c8f07560ef48ef51d7a3c60e3a8e2cd5116da47143f5892523ce475a8e2c933117e1dec3e787cb07721a948e285c102ee323a8fbc303068147d62c485eaa3e7186c31a51f19036244c40151ef8df211e43e587390b7947b61ba833ca3d7119c3d751e9a38e23328ebd1e90f86475c3de82690741475e3df86cf0dae475c6a251e9860630d43e183ad16d9479e1d287c2a3cb1f4434d87c0a3bf477c3f589250f85478e49b91e1925221a28efc86712660e3439d87cea3bb0bec1c551db8d421f028ecc4690d2d475e13491d7074a0e645b683ad186a1da410a829507ba0cea8ebc7bd074a0e6c1818b6d075a30d28eac8bf11821fac3f18925126e474e3df869b0f9547163de87cb238a1a9437d85c117c205cc13783a291ef24a447b51d18f760f343ed51cf85fa0e428e6c3090459472e29885bca3930ff422e87650841471e49a8932a38b1dec1848ac70f9e1f2c1dc83c10dd21be45f08ce504de034416782cb049608b2348c40308891a3e347808f0d21) (ReplayFast.packedGroup 6 0x186c31d46578c3a195a32ac61d0ca9194e30e8652842f010410b441f8086107a20ec0430839108e02184228843010c2104425808610921cdc7bd07350e763de839c873f1ef41cf43a18f7a0e8231cc61b0c7118f630d863ca79f01049e753618dba4d829ccc6e127314b1e02892c6a393010c8e454038dae4b4a3efc7df00291fc603887f11226212c16c5401876e0fd29ffc071024a20343f753fda2261c6c88353fb843e199488953f98882187c2028762a7ef1d8c08e80aea7eb14e429d8032a7e7427c8b385e922d902be36280aea4b7055401d925a815f1b0c05792a0a7e31bcc32253ef84ca03c407b82c927db48a414b44c18982100c21f53eb8e921d443d753e9809a014416453e78eca1a0c3d7532f8f0e1c0c30e8679265d4f96029857c8fa71bdc3bb87d2a7c718843628217052d0bc61788510a37b44441538fa4a3373e3c15390fea1af46f486b8625233518d63b291eb0c694f863c3857f0e961eca3dcc1410b561e1c2be857f08be101421f47b78f6e1d143dc53df9c7a18429eecf251fda064485053db88c2119c2034e3d8b5a38f29ecc18503223bea9ebc70308f613829eac5ab0af94f462e68610a79f01e40118216a79318440d28606a78b3d4c7a1818b1db54e9638185050e61144638185110e614e6e381868b0a161caa039d39900e521c6438887727351f1e3e38867924a24d4433817707214c9e8e388d880e700fc020939500e5211630a86f70efe4f42039c999278a010c9b093cd108a4efc0398987139a26cc4ef86d7209f097c4744073933221149e6807291d30efc9e44073a77e4f14021936100e626744fd8abd05de4e141df86fb2752196c8ee8aab10da18543bb890711d24f42039d3bf278a00f4039801b0082020436b8229275e4c9c4c489ad13420bbc14b83bd0de609748275327a78a4c9c1dd83c114254c9e0398081003608a49d793c5007a01049d24927a64e249a9dec1ed07e521169e293cd00864d84039801b01020ee411493af277a261c4e689b313a6184c36b825f05fa0e2c10f877f0dee21b425b8907108a26e29ded3cd279d211642288e90e060abc9de8644a79f01cc040801b04524ebc1dc93c500864d849e7899d13f62aac8ee82ef0c2a087c3bf86f710da4e14483865b11d219129e7c2f907724f1401e80410dae4f3c4c482ef052e4f4e12e93a2a79f01cc040801b04524ebc1dc93c5007a01041e693a5a74a0bbc14b825d0df61b5c82793cea7a3087c32253cfa5a628029e6c03d00820e949e5c2ef05394f2637d904ea78f1d2c2b187b2a74b010c9b093a515794f16020803d27814f0e36b87c0a75f18749d753c185de09a414b53bf8f064e1a9dec65b05a21cb29ddd0cf1fd60c648a053b988f2472a9dbc18b1bb14ed601f80411b46385c18c8e56a7671c0c28684e2a763208c0be51dd84be47729d7c6790f0a4dfa13cc2790d994eb67e38f0b0316415a9d5c7030a1a1cc29d4c679274f1bfc39652698a6616fa827c7c1126749a44994897920e225a780cef91e02062c8274ef9830a064477c53a58dae284c4d6825f05f64e8e1c5921fa43e219a92dc54324b54e862b08762a73f0c343b1539d84be0eec1c5539b927e4b429ccc03d00820b7c1328296a72f214418e539586ea4e4e1db8338a7231b04398538fa4ce21b2906d20d0e854e3611a8e3ea7170ad415e83a29cdb01c473680b6a7131c0c286872aa70f1c043eb5385807a010439686c1052d4e0e1778296a7031c049af537f8dfe19529bec5e125f122fe45f8935119a17aa9bdc7870b4a1eba9bcc70505ce1cb29b0c61b26c14da649b91e10715239e473891b11294d863b286830c6926664cc803d00824d8436493690e520a5a46fc90711bd4da635e9368a6ef176430753758de6190a44dc1e1113623f4418536b92261fc40384899913201c24ccc6bd13324da61778730a6a701c49a98208a6bb237448d892aa6b305840484ec18aca15b40e74ea583c24dac2cf4e55916a205e49088169c7b16bc0484dd1a6622312485c92912161d0a4ccd36126ba38f43a787471ba21ecc39489992429390e0ed8dd7a6d2206a4cccec11caa1d643a786c90d7a013c026805100a6375c6ca8e4305923a942c082a70aa6266292dd25b024e22de45b880d9246203292dc4530b4139b69b287ee9ccf20bc0f14dd19ba238f628f851b26b1201e42788cb100d37463d6868d1cda17e49b9804f1ba238f41a78e669c7b014471e4e6da6b2141492d8051009e39b46eb834f1c854d5e081813ca4b71eec04885ab26ad1fe692d87f8a6e716bc9b8c51f0121216e48d885a921b246c48687429173244c45c536f90561ffe49087fea6db076c9b5c8b926d3244c4175367a66221b2458c77d0aaa22c4321536592461fe29b1c16d01f202429b0c6bd26bf0bbc396535d8e9e1af43a3868b0e564d6e23587aea6b3171476553578bca3b429aac8a10a8d4d4e41b87ee8fe7168403887f3117522663f8891311314d461f1872c9073244c41c4ac1957a2b04048534f81e202429a6c16f01214d2e17a82f301214d2616f870505954b8697091caa68f0c2c184847ea5971eec38792caa68b21c443b88c8a6871eec3c487070fad4d061de88c0a3ff47fc45f533f84c20822980d3010fad22be48d88aea67b05bc12b933b81fa024290bc177242d4ce643b8870a66f)) (q (ReplayFast.packedGroup 6 0x53ae3fa8924a9d34b942e054e7a61a0762a72c08f011616eaa71c21f21fd53863ba9448a9bf18543bf945ca9bb109c2ad54db85f22fd28f6c76723d95366299853119ed535e90e838ca9ab0eac64054d3875a0eac5fa54d1849a08baa67c7450e9a1f5ca66c6c10735532e93585c0a993021429554c786060cf2a62c21529871b9431e54c1878e52baa5fd42724d64bcaa5ec7110d9952ee134839aa9730c0c3b1489988b2091c27ec89909f952de463893d0f9d52d63b792aca9671f8c3df54b18dae1efaa57c269295152b61078294a93b14c4a4e54938f0a524aa55c43b09b552a61d89256a94f100420e54a58f121c1c3ea54a38a661de4956d1d50b7a1a7c35292aca93b50c48ea85bd126e5272a50c3750f61527e46788cd23a71f8c8e391d2a93b1a943e5549b884e1552a4cc65b0f5d525e014830ca92b196c2138652a92719dca415491918e16faa41c6530cae1ac438592c9290608a2a47c65b0b0e1e5aa46c8470f81522e3858652a913048c1d6854b0f82521e454892ea90b1e1433b87af0f62161c1bc8555084e194c32b86b124c6520e0fd8636a9030ff421e547fa84e13a4a09d413125d51f63df892525ca16f2a36c773288e162c8e58427118651b4329547b8b5a19fc3d75479849e08a2a3bc6d7251151d61d687c0a8e7104443a8070a8e3118423187aea8df238c48a546d91ba196c3cb546ba16242ac2a99014a8d31a1c31a54678dc6106c8f95465921624daa31c3a50f81518613782cea8bf0d8c19d545d918e1d0aa2dc7e3122d516623a92c2a8af143c307545582de16eaa29c1f12429514612d8692a89f197c3cc544d84b61a5aa25c589265750c499554498b2a50c448b879a84db0b2c166826d0459511e299858b239651162aa9443915e230a427c84f0fdd51060b38132a87f09bc1cd543da8661702a1dc7ef109e0b5a9e0c6d9278150e610a833aa86f24dc95992f2a67f4cfc8e15435a066154c8c25433a4d61f02a18d2b30fc64b82a17c8170fc150b613286cc85cb0b941708090a857161c3db542987961c3c3ed54278db61efaa12c78b2431508e93587c2a83f097ca0f54218db64a24a08541f87561f04a0ed329071d503623c940d2395506e44b88c4a8331c3497b54178b1e46eaa0ac5950bd5504e3f385eaa82314cc23b85bca81f1c342eb87d4a81b231444b84bca587097c1d592c2a8170964349540988f216f29abc2ed26ad4fc62a293ef914a230a9f1c5950f2d4f2e42782d8a78f1b6c96953c1881e189a9c5c58f0f2d4df612f8392a6eb1e0c9b9c70d0fa9225644a88af0aa9137635f84dca6af0ba4048533fa2aa1e548dd532187fa1102980c8f711c94af63ef87e0a4eb162c3cb44b78dfa12da736c0351cd949ce37e927485bb0b749f7525f8c364f8a3dcc0770f7122c630a88b0a48314749b9521788ee485a915c0512579480e0c2925e9df300f491546358c3618d249ac77d264124a63dd930092471b4c945492180a6490248dc3bd2405246630a93f092271d4c9e349118f7a4e2a487c1931df124260239356920f18549ba49058f764df247ec6e1279523ee37093c091e300e499f48ef877649ca313c6130c4d049601b81248c871854321420b8072082a106c0390419082601c8208882700ec20944118076104220ac03b082902ce01a80b2816b00d405a40b7806a02da09ec047027904a601b81288183011406040c3808a030a063c045018d031602280c484430124110412b806e04aa093c037024d10b6025842c885f012c217442b809610aa322c6150c89228e49488a291b724a446d47f5926a1fd2471c93511c522ae49a88aa90fb23f443e483b91fa20ea46bc8fd11e1213647e884c900b23f4402488791fa221a43bc91311dd206e489881a901f244c407485f90ee217a42cc87710b120a643b88289167235c45948a991ae22a2447c8d7111d209e46b882691f3241c47c48f3920e241246ec91b1231214e48d8852914b246c45248819236237243ac875110122f643a88bc913f21d444f488990ea2222465c8cb11e521ce4658872909f232c427483d919620f200ac923002921ee491887a8fbf24843ef483f924220fa3a1c9110e851fde48787428feb24243a146af91f61aba038c7f700e11fbe3fa80708fdb1fbc03847e18fda01c200ac7e10029501e20786d9091e02c414d82050c55475e1df86fb02ee097c8eb52a78dd6185495346298c2618a2315c6130c55130602984c085e31b8417853db8c3e4f6a9dfc7bb277d4e1e3dd9386a6ff18749bf53d78a0a4f5a9d2c6df27494d26132934891ab1eec46a52f98f764be2983c70f260d4bde3dd92f6a507014494142bb84960aea930c24924c1498e0289262a593186c964464b80a6192a940c7112501501637c929ca4af1ef492b469180a61a42921c053248548d601f9234a467093c919412f807e04ba90cc7bb243108a6028822884570144115422d80a208b2118c051046111060298440888b014c222443f80a610fa21ec0530879110e02984428fb31eec3ec47d78f761f5a3edc7bb0fb51f563dd87d48fbb1eec3ee422f80a208ba8e6c05123990e8e3de83a2817b00f405e42038c42080a203c61f080d04d601f8134826300fc09840d3809a034a32cc61d0cb1482e01f920a828b013c0a24133807e04ca09bc03f026d18de30d86368c77) (q (ReplayFast.packedGroup 6 0x51f6b3e8aeb0a661b4ca3e957115ea1b4cb3e8aeb25622bdc23c8ae70e1a561c3c48af10cca0f1cb428aed2d0f175c3ed56858ee6163cb41c7bf2d03516c3cb5587a5622bdc23c8ae70e1a55c457a967d15d61dcc36985332b0e2bb42c787bf125622bc46e95ad0f2e109c32d86650ca62bc2ac3c47915ce1c342eb92daaae31b4cb3e8aeb25622bdc1d995710d521e0c29987bf124a4b942df81732b0e2b8cb3fc2f90f021fd2ab8d2b115ee1e0cb3783b32cfa2bac29992b115ee1b0435d870d0e0e2b9c57886150efa55c417b890d11865022ab8c7830f7a1d8c1d0876702e62b8c2e19571118559f69588af70bc24ac457b878b0fb24ac41e38af691c7238c492567b925a23cc38e5679878e5492b3bc43b0f1a15ea733d36b1ccd59d63338796ace75274574523b8c3a48eab38c70d2cdf0f1c3eb566d927223743cb566ba38e4c8ab34c3b70675599e46e8902accb19d437f872aacc7079cb30c5a70c1d597e38092f6acbb174ca52565b91f21fdab2cd58f0f99595e2eb9374acab07aca2b565391be23128f5c42508d247aab28c2f90fe9593e44b84b8ac9b50cca04564ba4d616fab24c3630b0e1ecab23c4291161591696481fb0451590e2ec860cac830a5414d82ed01794c662819318a8bf24ec49c88df11ba18a43cc820528bd58fe3aa833aac7b1b4c3e2563b860647dc19d8167026158e610a86e50529236e46d8900ac6f56bc49c56338cce18a4b198798ac6b199c313563391b6245ab18c3ab0f894c9e9938628ac5f0ea43e0562d91fe1f2ab15c47b2c531b9c25356278c824702a81c6e52a05217e1de8b8e86c3211410f88eb10be0d82b12c68d00e60242b11c5210a5603c42724115822a045cac9c7a70f421d8a09fc02d004e04fcac9562186320822b0fc1452c3b045c08a8762ac3711ec388942c901322244045619844e585e38582c6ac2b150c258c103025112a635886bf0955129625886b70951125e25284970d99584e22483f9024e57bc208561182ca04c2110c6410441583e0b0960d849a0df291cc421083a1b8c91c560b8c5a126c20f56098d721b2c2565607805a00a40c15605866204caaf3c7ad08de1a5431e87ad2bce580e36e8694ac031da431e524588c619349229239087d2086444882089c7150c1fc841089bb137427155ff8e0e1f72afec5e923751ff620888750ff957ee07e852aabf302142dc55f7893e14aaafac0f70a5157ce2318442abe31ac435f84aca85b1b9ca1655ef90ea2052af6c16d0b7157ae38d91c2abd3023c0438528abcf1eb434b55e58da64a42af1c44f26d5578635b86cb0529577e24a84a10d99577611f8039008e053498555db8996034aaecc49d01ee00ac05e55d78232028c1ca8182abab4cc43fb55d38c621082ae8c1190ec5573e0818126ab9b07f410b55cb8bfe16caae4c255005a044419b862f042d571e1248228ab8b049400580b2ab8715b40a255c18a9e16caadfc10d026156f63d6837cab77131c2ba843cab73028c05e483f907e20d2409c83d102556de1fe93210cee1082400c095018602d49b28800ab6b0494abe813ca6d34da43e655b3814a03dc05e51fb828647eaad8c251042d4a4694887beaaf74b54abd481b829656740838803103604f298bc043262d56be46e8798ab5b1dcc2c78554ab571a6c3e655a98fea2452ad3c7812b4b0bf490855a3a6ba189aad0c237046a4302acfc0db01b2422aacec0990185566e07380dd1ead566601b803b00723f22acbc4571d5d1fbe3f788cb0ce55656a2d87c2ab274fd42bf55918eaa1d842bf532188ba4c82ac7c8dd127156360fa8208ab1747cca339320ab13196c3db55878f7a0c0c3b383a10d8a1d8aac2c169026d560e134839ea8cb184ca32558186160e82abfc589024614bc2a3557d901a2062abdc7090d9955e637d87ccaaef214c18f557585f255ce091831eaae30be4a7c556f87a209bc9658755074555b61ce839f0eaa1b043eb556b8db254faab4c477091d558e9859562aacf1bec5ea55658ede1f3aab1c8bb0b395586aaf8cf70b2a34b2aafc58f0b123452aaec6db0f89556e49e892f0fa21a6c3df555998ba13a462654998b0e5262aabc76f2a65499637d9264aaab1c243c6843b0ca5554e0918b74aaa30ea48ee554f85b60edc1f8554d876652eaaa5c65b0c5155263b8890caa8f1a841c854f3a9e60e42aa2c2650531550e13282caaa8314c42df553f881e18aaa9ec215068154ee23c86fd097d54e61ca8762aa6f149c2e05535a5aa1b32a1cc769287154ce3df88470f9d535e1d5817729ad54c629894b4aa5f1694a8c54cd8fb21f6c3aa94ccaa5b140ca95c47b29571c24a5555298dc61da48f954938eca524aa93c6a90b791f961e387d90fb61d543f255258f061f62a91c0a10065495e1e383b10fb61b0492b54858eca5212a90c6fb17c1547e3c29508a9df0f0ca77551d8786546e16d83f0aa331e1ca84551784d20fbc1f8839b06f64d5c3a6947aaa2b1dec3ba8d54aa271e0ca8455118b16155aa6dc2fd29b5543e2c58544aa1b162c984550b8db650caa84c76706ea1ecaa83c6c1295154168ea92a2aa07085431b5501a54a2112a7fc78d0ca953f63bf9333843e2114999835aa9f71deca4e54f98c2a1dfc48654f786060e72a7ac7eb0f9d53ce35685c0a9e309d41cf54ef84de52a2a76c3ad0f85) (ReplayFast.packedGroup 6 0x365ab76c185020a496ab75ced32a07186c30e9502add3059409b56e79a16197468856e5827a39542cd56cf821a04d2a81d5032d9e5b8e332866716c95b8632e8c3aadbf1ffc06056dd8c36188452856db804e02f26fec6251bf95b660a5813cadaf012c0238dc4adab03943f84cf58c36187467a865f19e55b4e3a8875d0c3a187c2c0857f098e10fab68ced31d7e1e5473551e3a3c64772b67c61b0c3a5b365b6865f16cd5b2e30e862104595b2635685c2ad8f186c3108255042d5b169f78546ad873a5c2a18ebead83186c30f8420ad7f01f404380f701fa497ab5ec61d0c3e159422056bb854e50eab5cd365016525564aa895701215ade4a7895101215ad675f8eb30bd23832b59c49908ca107ab07c2eb04b61cb2afbc53329f1570e1a78dba939f00fc4e755bb9c4636c418c8e68aa07186c30e947196d22dcc32e8b6ea6b7059c09b4f9f8c3618745a48b470cba2d127aac46501ee12742954e5b8c36187403d80790d2521c61df887123b936566b781911b592ae670a86251cb52a965ae865d16bd2a4607b95f694f74dac02d484f909e0b52538c0f70a4529763a8874908da4d6a52ac7510e9251c2528c253042d276e74f8eb90aa6373a4e7c10d01464a824a5c61b0c3a02340458692928311e42e0467188da1ca4328c0fd0a51193e376876f0f9918fe3b4950280ab011c02a8f4e8c671ac435c82ca8af3080418645738dca47ca08bc1632b8501661fe842080ab012c7cb811700b201247b7804b1f2e01549198fa70ae63e7c319808d011e11740a28f93005a044c085822d1eaa3d1c2bc854314e229443ca858f1f022954b0781ed061e480c7ae46338ae63e7c0258f9700923dbc9198fa70c6605140af815d02c23d1c7c087b70f2a29c454885430b123e4c7d18aa507fa520420e85d90932183a319c05900963e5c017802d021611047a385790c661da42108f930a8629c452e87950c4a3e041998f628c6701640248f6f2c1e3e043ca8a7113b6150c18c8f931ec618cc210457980963e5c0248f6f0c9e1d143b391c90eca5aac7c98f630a86189452e457380963e5c0248f6f24663e9c02c816308c205142db810b0ece47243d587651e8e3e4c7c083431ec60c6431289ce80b301247b7804b1f2e36546c9805902c615b42308145005e5874328844080b3012c7cb811700923dbc2b9824d049e1edc7c08f9f1f4e1e5453880591eba2a440f6858914f515ce6c98d9500963e5c0248f6f00b23d740af85791f0215cc0a2802d2c3a1944116457380923dbc0af804b1f2e36546c98573040208b40cf96ad08663d54b0781e907ca0c9c91b8f891e8e06344a0457980b23d740f480591eba057c0248f6f00963e5c6ca8d930af208b401682010ae605122bccf9f00923dbc0258f97009e36546c9864d0ca25ab47d3961d0f2a05144a58433012115ce2b985790ec5016602c804b1f2e045e2ba8fa480bb20b4406812480b33e7c0248f6f00963e5c55c863f0c9a1944b5680591f4d016e41781e080b3364c6ca961d2b7601247b7804b1f2e015c02c805d00b6045c7c0879514e20514046815d1e8e07842a1882f1f2621dc1fe86710c46108208bc1612c1e051418381170ec52ae67cf80491ede012c7cb93211f265acc91492331ec618ec7d3862514ba2a042c58ab8ad6748ccb5981610f6d5ace0a29233005a1edcb58c24d045929ee7cf80491ede012c7cb8a7b14aa162c55296ad26423e4c2a18f472d5f042c0ae8144ad5b193432887aeab7701247b7804b1f2e36546c985e70bd23e647d2845f098e56ec2ba9243088600bc018864d0c9e05140458085045248c429186df0e5a0acca3e55ad8a6656b2b55c2170686095432a4273861209cc1cd56a98cb251e432956a78c7a09548f94b9f89e613bc5cf56a58dc6106431e56a38dce0a6ab50c169025d59be3c1966ead3f03ec07e83f0ad1f03d407e84aaa8fb1c9c39286cc95e3013c02681d08c6b51f457986352d2e2bdc578968f15d55a7629985c2ad2f0f1c46a56958c1e07bc0f896910d165a4e39983e90f6d5a4690a80910d1a1edab39c5cd0c1952ae3bd87cc95e32bc4574532788f61414a554af1ad2653ec57b4aef805a085a31ad69115d651f4579894f12a259cc57a863515de5a44575967315ea1e1cb4a8af728fa2bcc37086d72d2e2bc430e86ff265e19e4b4d8653247a2b9c2739327084e11cc37c83a5097222443e05697ace62bd436b82692d2a2bdca3e8af30de64c8c3bb928512760e9446f93272d2d5a6e37f86790e554c9ea3e8af30dc209a4b4a8af7264e1d341cd83b90dae4b4c578969985de4ea2993c4e728fa2bcc37082692d222bac3c3969515ee1b5cb4c87af0cb619e43948af1052a4c8c1029326ad33161c2d28aed2827504c3df46358f0e1b743b2868327ce18dc3d886350b56094c04883b305de09a414c80f70e6559ceb4a8af70ede59cab4bc6e10dae0bbc14a954b8e660814aa5532b8b2a4caab4ad69115d65a4e3c5947d15e61c04b375691a8fa2bccb478af70bb60f4c2f18aed15ce14cca0488c3115e14cc9df934315ea2bc421495acad1f1de4b39550baa165042b46c5332b0d1cd69a587338e6a1ac4399568b8dbe145c39556898c2a24d2ab8c7552a9951f6a3e852d2ae22b9cb3ec6d32b0f1efc9359408aae351f43a992b12ce22bda8ffd1ff2829)))) (q (q (ReplayFast.packedGroup 6 0x340436b8cfd0d9e0bbc9248d050e021cb433a8cff0db6328c9d28cc30cb61a7434d9331126a33c4482c78b120949263698d0105de4924c068c65301e0bf4c08877b2c8960461dc83bf17721c1413282c6b01f0eac5a1580d8da6340417786d719fa1a6c367826907660a5410a8c1316860eb43bd9302a7db0f349c35345a68a0e42975c5270f99492636786d30dae1b6c6808cfd1946186c17792eb1a0a1eec380872d0e62093c33a92492bbe4fb2b22c69b0d424da2975c6d719fa1b4c68086cf25d6603c68186830eca5fe49bc9644a5d71b3c52b8a5307820ef45dc8c65301a1ef4137875f0da61b6c6808ca30e0a4baac07c77b0d361f3410c893b12724cc442d980f18260be41b4835ab01f086434d86d30dae340467e863f0cb619d43228cfeb01b0ee41de954d18c9602e2f095feb01311bc2dd534d84ae4d32c03c56f02893b860b38ee0b00b115c07487e0b007117c2638442af4b11a4bd24ee19dc25da2ba4c03b0096053cbfe973710062074060800b2e9160063c68656afff023c0468229005a0512bfec047029e4daabfdc23b0c4a07d410557f98eca18dabfbc5df0af95fd62d2857cafe71c4426f57f18dc21cbabf7c131026e0844bb657ed8d821b2c27257eb81ee127cadc57b982d25ee4098484d8d621b0414a462d909a20c224dc49b0c5a1092bf4c0f101a5484e12c9212815702b405586ccafcf03ec29557e58c92132421f57ad81ee5eb2bf1c3050065571e0fd95c6afc3133c0788522afbf1c0c23d86df0d99122e36d847709155f763c59386a9731ef4a5c57db860a0c1c96a57d988ea122abebd28f0e415f56a3a82f929d55f4e3a587530f65244e2be8787122615eaafcc45f087d0b3604495f8858b0b3436082c4999f176c2f08cceafa3178c62b57cf8cca33fabe6c303076247b2be5c6790f6d5f2649688df0c5546b61d3838ca34b1b4cb17491b84be246a7cecf9d235a12d48d255cf8292573abe3d30b1176167abe2c6dd0c6d5f0e4019734814f10f40538440aba3046cae857c1812a035c05a57bf84fa1b32009c01304155ef61fc9782af77577c05e57b9804200640b4846b01215ede2308090aeab0264baa57b5830e00d4073976782965d9abd9c7a50f560442bd8c04b1ccd5ebe22f84cb087922de09388b70b395eb624e80bcae0f03dcb8357ab830a076a14ec16d0b750a4e14986b905395ea6410842eaf4f0c3c09457a58c621a52bd1c1912b8b078cae2882cab7b05bcade57a18c9a08b202ec05d03b55e7e6eb81e0af3b062cbc3579b88d21082bccc46308815e5e2b98216af2b128c05e579382de1eb423785b6af2303cc05e525d824a49740ec578f87fa117420e578d893a148abc5c4670b655e26071848901695e1e04b80b4af0b1e2c2ee974aaf07112c2154e438296390c09e578184b60242432c865103d5dfe35b84e4aefb025406b80c2aef71a0c36e872caef3118421e577782260512bbac0a101d602f2bb9c70d0fb55dc60518ef8aedf0434b9e55e38096578abb6c01900420242bb5c017003e0242bb4c11102610c9619983250ec557169b295c4aecf011ca73576588d603ec291441f87fe107abb1c90b11ca191a92ac13324aa0442bb0c4a308395d7e3c3878508815d7602583f928e55d6e1928216866b04cc19383350ec55d662878e3c814f1c2432a40a5814a029c366575788d6058c2b485b2aba711a4ae95755896a030ab8ec0372e395d4e01b815508ae5c72582cb1907522c12ba8c3f90c8210b2ba7c03d01e60242262c4c509a21b32ba6c44907f210ac208887b11095d2e38687dca8331774a0c42bf8dba4e2215ac2b5057e1b32ba4c55302795d1e082831902495d16045808d0c9a1a5a317c62f06855d0e0448087084200c410b574188861114044973f8056034ab9ec169026148260449208841b08d40fa820c800b221c9858005085529ee0728a7aae77076c92e8126ae73117426b9480a42703f490957378076114c985573581320302770c33526b5243e4878ee103123ba26b3cd67032a06246ae57338d8a186c3109723017a021c07a9731842e0a52b97c5531ba55cb605492a0954b2a945ad481b81b2206ab95cde30bd23782b91c6c52e455ca62f48e60ae4f5c3470a8e5706363682b92c0d91b155c8e14d971705313e7e2a18f9eae43366c0aa8e02ae0b1994683538d8912038c05b4c31862e054c0924c2f8c3618746168c310cca30ba711d705271a388aac6c31b2b195c7e0ac81511b515c769858811024d359e6ee81871acd5c6e020803d05355c46362875f0c3618843a48299052a273cb88571981be025c05957178c361884ad8571582d216eab89c0e901b6362ab88c33d042d5c3e0ae810b02615b86b708c36ae1b5c346d183151b395c3618b83191c2d5c2e0458211026d5c2607880a12e0f127c05e5705848208ec7084e19807600e470c535383ea4d4ab81d703032606246cc57039b4606146ee412b82561fb2b80c0df01ce35aaae2c80d2b8904ae406812aadff128c2114cf599ea33e2b33d6671ace06446d156678326599ab7ec01f00ea02f2b7dc2952df30cc4b6e56f79d5e17a475d56f58142034ab79d2470459599e0ca8d589ca3599c38f4e279c4e394411b8e3e9c4f091411d8e26ad7b1184b5e4eb99d5a17a475c56f19b5217a46d356ef8e5251426cbcda50aa6) (q (ReplayFast.packedGroup 6 0x629e30a8479314d643e85a900303223ceac86c5e10fb14a2694493b8b2174b946675909a772315ac83c78b0bc24b6a667d3b9199d61fe36f850530fd6416bc28c56999f178c66759038a0a640623d84aa996f1efca5886db196d0f561ea974b8bc65d2ac4dc0ab31353bde0cb8ef6b0af10e4b5451ff89de47fc9dc5831b0620be4309877530ad63fe48a96518eea5942c7ec7070ca556a63b995a924e910962338424b1f723cc46958f98bc657fac7bc043008218f2c44c52f311162de0c298b6b1eb14bca8858f383f60a5ac78ccbf313a2ddaaa4c6152a9163be2c598eda4ea636ec6d85448f23229430993c1081e24343c88544b1d71f0c42cc859126163a61418338b1cb196cc725893924a4b94c38853112562294496888d312655a2c6ac2fd31a9639e22d97c6a5d3176497458e58c7e2daac71c52f3121635629798d4b1c3189420958df8c7e3232c6ec12313bd636e32d840923e54ba628192e8b1b31e1432954598db61bf4a2c58d78dfa23e2c6ac7812421634e0bb9874b1a31e5c29f9634b19f4814972853102ee6292c66c1850a8d632e02880530cb163263658296b18f62fc4ce55a58eea5692246c4770919631632d863f1915630e37586650ee21912c60c8df314162fe3728638b17b1a9424658bb807600d424858b98dc647ca5f9cc870c7e2fcac5bc10502a20172c5ac0370076152ac59c6650ee21e62c58cb8d172255545cb58918c2a6242088c11102694e7e0178031273d62be27597d8b15b4cc4b3258ab8ee2190ac54c6ff2fe1629e37a88f4b14b170c356838eaa1f14bca8758a3911e215ac50c40f2c69627e0518182b13b05dcc3852758ee649d2c4dd5d103051a66046808b0d316266275871cb12f21acc4ac5c30d522432c30c26530c261749308294b127062c2a558918efa2432728c6d10cce3944c18588f8c2a1dc4c2a588d8cb618fac20c3053081622e38387890ca962262c58546b10f230c464890d26721aac1c9588588ce1072c20c267308162062009880b107010401e8292aa231dcca885881a98a18fc234841cb0ff11ec256553d8ed254f2c3ecfe71e42064484c587b832e4262c3cc1672b7d61de1348303076a0e82c3ac53120bf11e42e14fd3843e51ba78acfd320be062c78a5653881e594cc38c53130e161ce0918fe6ac671b44b19587188ee170ac37c0a501795906b2080a30535236e46d871eaca7594c31552e988f64ba2c36c6b10d7e129ac35c7850ca90ffe1ff841c88bb1d9433b94930c6e18ec22e83fd0dc61072c34c7730b161e6a78dcfdb20ca062c78d586782d204ca21cc053087200cac32c24d0455618e3328d48b0c30a64bba82c4b0bf14c42e1585d85325dd4aa1585b809e01340e75553aaa630f2c2cd2c9045551be3b886eb0cca1914a378798b0af245cc2ac5311215476631b91d90c79614e34f85c291671e0430a84292ec61d0c1ac88b30ab961462ec80d103994ba638892e8b09f09bc1e783a28d5f11dc35788f92672231490b52b5a53a14cc95a584d85de612e370873090bb097c17e821f06b60abc933885cac7f1d14b1f54ad84ce52b2c24c0cb09b9611e32d82d10e65611636b8628a99711dca6594b0b08700c42029814b083083c10152218a324882c1fc6e1307b09a414a583b84b61a62c1ccc6b02ee2d22c1bc7830fad60d632f8844b067099437086ccb063199cc0f55b18dce5a8cad88298a87b11dca1e582f8de21bec68b582d8d621d143eb582b8db21b44654558fab1e193ac14d48d0f994dc628e9370b04f58bc9949550b04b1974422582383da0f241f8582186c60fb2b82c6672e09607e1b487750f315d262269748aec71854bb156258d165892922c24f248955ee30e957ab0271b4cc09581d8da66042c0dc74d2a995cee0a8973a916f055445b575d88925d7219ac16706695c463599710800b012c00254478ee6511a9fcc05327f1390e0838e42b0331dbc94257ab82965eaab99c6b32e6504fe03f813eabcf096caf343618efe0d82ac5c6e32b15497e359925ea40700dc90158158e0e6052c05c6ed29555d1e0a99746aeab0374baa575188aa5d42ac6c2352b19583e370960e9003035c40044e3889a138ab0ac14f2c29088611d8220ac4308fcb1056638baa598ab2ac5d92ca956de23495b6a8f71e14a3d551d87665472a27c771289d601e23385b6afcb1e24c0557a582c6601abd0c2552f49126e236849aac1711b4b05576588c65f92badc2532eb55d5e2fc9756ab7b096cade5761849e5e82b91c4672ec15c663029764ad7f1accb5f56358da258d2b6fc6b32e455a260c39718ac0b059cb0256658dea5a22acfc6dd2cc9566e06e959e923303a4acd49098eee2462483c149121121263bb890685af036c16b96df10912b9631a8ae480ab011402a405988ba0162b7ac0eb2de9605e23396c0abff1e24aff54c58ed25312a40c45d2901130622f84c093331ad44cc526183f64982325c45d0c9560563c496a8b0274a2ca5557e3860e5f8ac08d48d2955551616f9544b01f4ce449887c2b01b1e0c97c52498d0a519a67ec1770b8124d6bc7865290db231c2e047f78da634049248d050e021fdc632826907660f1c49447f7926a21b436b8cfd0da6340417792491a0a1c04bbd8d030d9e1cb433a8cff0ee21a74350980f05fa1fdc1c583b92fba14cc67849358da6) (ReplayFast.packedGroup 6 0x1b7c97d59af84ee0a1436659ad831e3c2acd2d9a50f3166ae32d8732b00b1c7c38e98050f2d66a61fa82b707dd669e28b8732b3471854aea8844b3431754cd099a30a2e169c2e6860ab34b196c9b88732b3470bcc9b899a18baa598c30785a32695667e382984cb0470b9cc1159818392072c1e496f492371bec48d552d8ba254b22dac6d30f7e24ac46e87990b6a579217fc61905fe1fd221cd3f508fe10e4019596f8d920b2ac4bc6e308fe625c019585187926142c68c76931dd625e20c84a6b10f237430998d083bf077c1e295310eea077c1dc83cd190a2d8c17e83938a6205dcc4398970725645608f8338b1db1b5c9d158d1b1a22432c0ec215298a128c14958158dfe1e3433a8652ac8b211ca585335ac8a4cd29bfc123074e0c7a99ad8290d4e4e8a949c6ff32de19d43c682b726fd49fe370872c999f1bfccb746a38a62660434e86a325261efa65bc6ed3039272697293b883bf077c1d9991503be53340ef99150b92477c134827303764cd40db999f322a1784298878f0b62077c8ef818104d2553418581bb266a17240b982f70e9a52bc139877524fe1adcb8d89c9006611fc2018cb7302a333c2c58eb531d927264b589c93297549ca76527f83be55348ef81730ebe49fc9468cb6a66b1c3c99a4cb7b29632daccfc70704626662ccec6a925ca617accdc25724a166668c3904906b2443accbc30306820434b1d5991a56614c42e186a930a9655e1b983712696024428d8730b22b077ca9894af322953ae30994eb2961651e1b482f9075a55cac93c613324d647e21a8406b23b013c02681c6b22b2d8c615836905f253b409183ad2aef55dc495590bb23a1f2ac76c58b31d95f4616d97d0a90747ccbc79482b1eb1e2cc8658618ede5b2629882fd326112462738490ac1f0b6cc30551184a62134b07486b843e21ac42d835aaa1b19943ba927d11ba630c1a58798a9bf177c0689998a92b11d438e94950971077ec8f950d29be077cb649511284a1e3c2d882fd0eea645449598f50a5e162c48685c91d695b26bf295ff0e0e1e242f199470da61efc4958925329a642aa6fc2fd0eea077c3c788d526865f7429885b1199e162c2f185310b923ad448688c3277216fc0bb8b34915b14c4a1888ad122e5b22667cd1b29be333ab64c7750b1661a41a6855683bf1dd41de96c883bb077403381dead935b2429882fd1256249448692e50d52655cc2f58f59256237449693311a363474c61834b31e96456ca799910c2a2d72459c6f51165642636e867526f15b26ca78b62aa230eec5ea8bd30da61efc496892b26622374ccb550db23e1dd4c8a85312a1a1c04b6497dd06aa0d1463895110b1622b445592b3122a4ee4979879d18ae311c32d93058a0a4c12a86d9150eea5434c8459998e22555421d92072fda137423d82cb08da0b9cafd5997b1660d2cc61599582826022cc9d1e10fc6476c1c55991969e2d7c5ae86652b51663e33288ef26ce2112cc6d4b3122d65be36e996eb31711b429159898dda604acc3c25f32d95f461329638ad9314c43ba934318fe5524461990911aa4ee4be8439382ee5b241c95931a68264c449c86a3121964262988c810da664163df95279256249448692e52a4d634633398d0aa1b0bf464086d30f7e24ac49288dd25ca5434c348c712f0a6422a86c2fd19021b4c3df892525ca24b49988741068e0d24c618c7f0f125434a049904b30b5b3c09a830b073964ce37c99330f99660e10f98c2b303242c4868937125656aa3edc70d0bc61f6acbfc76f25fd65f64548546a53b49a4293929cb2f71bb494e597985de4e92055c0ab030564c63e58939326224daad4c52f2b5165de7f596cf20dd63be29798eeaf23028cbc8597585f60c8ac76c7f511422454c7659739146239297dc2e725f565c617d876f26d30efc37d825f26d14fbe2a393ef0b7954fe36c953f2782081432d884d0e5922c62c588b0af3f0394bcf596f8cea1cb2cb6c6fd08ea23d2c6bc47931ad65ae17783f0a41b1f0434f985e8f2714c409182fb02ee0e9c3c985c30d5a1aa49068390b2d30b9c162596781a2073acb2c24729cd658e3608298b2c31b8414b595f925622942a355abab561efa21cc43932bb1064203595b8df21f2aa47d555291e59dacacc6e10531191e3798646b2af05dc5b15955877e55e2c39c3ad30e55076a0e87c2b2a70becca8c25f07211e4e17d88c31192231c45288532672151c18f83910f261aac3a1550d92562494972950d0e0e57fcca68cceaa1b24ac457892d26625432ca7c3ab0f8565363b9858b0a5e22bc46e8555292a49d2c8dc3a93235652e9359540b2931b4447c594799b6347423c946cb1eb61a4c598d1aaa1b5434c6198f51a35543669c8d1d0ee25432ca2c2d12bc1650e8b691770f2a4502ca0c78b0ec564fe30a86f5258164f640280c0b277010401f8340b27310ec3c687092d5124d637f8934b26f19d4aaa49358cea24d48f95935881e624ac2ec2650dc20b7cc2e59338a4e4ee2c98c90d325f4acca93592d8e061414397591d8df66472949d293124964ae2939408856302fc15859298246400ac93d855126d64963769828b2471bb4c0c5921839e072c05480d2b23f17248c3591d8df22eb2c8dd80f23b9646638292ecb22f45b48af85431fd56456a988c84b0671c14c19591388c615f2c88c74b0b09))) (q (ReplayFast.packedGroup 6 0x643464985d504e2280450287bf124a4b940f692b918b6034438892e930a2073c6258173028211dc2e1873d11ea097416582e50a1210c426e42e3b21a0b8c64951fb924a471c96c42e3a5164b62138c271191e1bb43788c93284a2e5a138c6e904e22e5c37d8c930bc24bda138c2712c0e0b8c1388173284a324c37c8c5b01a21ba4352822d0ef6099416785c1077252da171c27102e6509464986f918b6034437486a505c6099416583b90b824acc49b88c084e3509464986f918b61ba45008a050bbe034417383c905960b140e881ff04e247ecbf65919849607fc1598228a6a71e0c3ee4235846a4d4a894d1351fae150c894590982ca04bac82c8110251247ecbe88569147162c48b891f2566228c3f39541311206142f65301a6022112c81c58f28fd52f613794bcb17b62f438e58fd868e5522c70d84526ba52c2c6dc70504ca0b7ccda829890f31b7c43c58d188ee23e2a88c2eb2a2161ee3de9918afb31154c7057d1832261ea09fc077027d5d6e1db97d0ab531de4ce046478eee191aad2c6df320507f60fe975aaa2f48bc048804d09b9526e1d995168c330dc430c53818cb6197c3298d50a57f197c6a64ebdb24203bc0e74eb58db25f62435c2fd10d64e72705c3f50e620dc4cef4b29828a009c08980d303992bee3c686ff2aaa1cb4395865305ea10cc2914abf87924afa540c46b0a45232e29895270f821a7434f890d1186472a464c78931f912b628b84ad094a57c423e979b2d1521e628b87308d57230c464890d26721aac1c8466f8a0a136a30cc255067117c632d985489f30234c8241758e1e4742090c53102ea382c3ba878f05fa048427c81df0b621654cfb8ebd121a242c4958917329e1efc9f186cf0da6196c9c08b0889f304840ba877505fa13e44958abf121913e6a13994f0f861efc1d486d315f62c24209c51705ff1c04c2641218eea0bf4a7581751c161e3c17f81df0b62165459486ab0c2a1a7430b86191d6a1efc2e7892b124a24bc24288a5115e237490287e7316a151c2a293e30f36102422a865b06da0dac209887f10f221ec465866f2a520484cfc81790fda2d940eb84f90be104865a88a8102412ca6a75890d121624ac48b994f0f7e4f8c36786d30cb6636c9c08b6685ff05d4705877505fa0bfc55fc69d0d521efc49292e523950bfea75890d12161fd449589171142653c3df86cf0da62afcad4865b31a21b4c59482ff16cd2afe5a8963916a927862d885c9237123b612883f487271c048e842ff8e025a2a0bcc789293663f20bac53102f21c54a7a877505fa0e4cad294eb33ee64244958925114a237448694f9240a0bfcc5a85470a8a1e6c3cb86ab0c2e102422a836b0cb619bc47681750dba47cc3b48b0d13c204820bacb6b157e04861d58121072205d43ef5909a84e653c59755a582f2382ca7a877505fa162c5ac94eb329e0eac693892b2b4a53e41dd8d2b32122f3a1c9c39333ee1dd417e94eb02f253d4cce8b0d2c722daa1c9c1791c1653d43ba82fd0b2a162c0ef8b5933620e4c5e75a03a5664c3ac6dc7690b2a636a2dac6f10b6967e602580470ab13b1e763890cb34b229446e98eeaf5b6694a58563985de0edca6282152c72213447e826b2f5a6132becc40f2fb119d633a8638b34b197ccff59378fbe6012903c0d1240d5f6627497d8b20b0214292588f919e17aa705d90d1c15615637784ef0e39382ea7a877505fa14c4a75999d16d605e436e8e0b03be61543b499f90d3a6412705d99d1302261429894eb16d607b4cd08ccf16e2623caa4891712561f0c1d283a907ea6694586417985fa1dd4cce94f50a6225fc4c18b750da61efc4958925121a4b9417f86a90c2e617c0bd8179002a20b470585c91d8d382e2f381ed1c1561562ca8775161a0da43cd891725666154c4793b90c262dc459f993716d568061dd8b8887270eec1c9599d82ee14c4ca7892b124a667448659ffa8b64f8acfed4b111c660d2cfdc3cd2fc964363c583cd321967e62ca853131b76154c6d59f78eea0da41d49595ab2a1e6a9cec2fd2739636e3fa89171142636c9f159f58ba6597aadac1032b6967ce12f838ab38f1e34ce359f184ce08a2cf7c4ef0e41676e376871cb39b037ca735861831a151aa99d9ef2fe12ca636d86d7165153d6cf899ed339a0eacced83bd0eea0dfca7a98612a6660e49a086d712762d14998863f2fa2196c33a8ae9108a2d1acf8d9cd07520eacc308afeab57245c48a87e3238e56aacf7c4e70bd554d63819534b3db0ef4cc459eb85b60f241f556e5829e5b928d6c1772359382e0ee8e0ab3d3196cbf859a586c60dc41b999a4b3cf1bfcc2659e585de1b849d556778bbe59dab21c50d2c8550dea1b87ccb25764acce059e38686333c91459e18db218a267ec47919f9677e1b99370b3bb54dcce055b38dc20bbc149884d052a56ccc2659db874a6732cecc0d107920b6c3889542b3af163c2f5585183da6142ceac3c92779674e132870505be0b1acd8c517336167461e482c6b39f1b2c16459cd8eea4cd2ce5c6652cc9537e1e494deb393205cb6c59c788761612ce2c7032609670e3709378b12b05dcc4a59c18df21f32cdfd84d0e5a19f49b859bd8792072a99ac2fd077a4cd2cddcfeb1f8e06240ca8fb92b723bcacdcc265059166de35b86bf0e5966d6bba82c8b367021c042837cb363) (q (ReplayFast.packedGroup 6 0xebc36b84911a060edcc4987490e8e09f4bef9a1919b9689e4e48924b1270bbc36f8295307e09946418b6112662f5a248c3af0dae09d43b39a271a0632e4207989305de68a43ee87c10cb624b446f888d2ad6081447e884d01621244bf85a298ece689cd0f8b610756320ca7792d917ad624e3b39a271a060ebc65c840f0dae518cc498b60b44f0edc13a81ed0ed1689613482988ed31da43b3874b0e921d1c3a286e105de620c1fa832506e20dccd06884d26e2147439698cb0d29688e1de8b9aaa7f1b8417783b72a7d0cbe0f6832eb4430edcaa5c2ef2a966832d0fc9370fc652c41d7532da5b22bd23e8c17308e6617a3e7c7d10f9e1a9c9965a1d84be635ad0dcd0704e9382e37082ef076e382ad0cd4332771685e2ed92f8b42b1a543995a138a62103c2a55a0d8dc2213439859318cba5792c78c4270cba2122c69c3b72bc1352e368840f1a96509a13ac2750ece634ca7d8d14b1a709d4c66c3af315b52c449291c725bd5b263bd96c8b14f1de4a4e578187826622b3ed27727714d06463893d26814cd6a778c6ca4bb13bc3df892723e9352e94d98ae95c30edc14947dda7824d743e04275875e1da43b387450dae09d41e6974b17ba1f7468a8ccb1a0652c4ac3892d0a6623cc67c985533f64dd23eec767075e1d141e6974b15c21b5c29887dd2b0e33aa679d8ad11891f76298874517ba0f34ba583af0dae1d9c18794b1125a24ac492892f11be23cc45292e50fce33cc66e87dd0bc2550466b8589289647d42a398cd01ce351e0828d0b82a249723eec3af0ece1d143ee95ff0d621afc3748ce70cba189c684c71d0812139c5024cf3875e327e2988c8b8dae561a570c74517ba17143a283cd2e962f74290876715c234546558ccb09d646bca1085e119f12b861d7876728ee4bcc9dc8c9e84eb0ebc3b38d551a3252c4496892525ca09d464c98f10ece355468c83af296224b413a8c99124a4b945708cef31a62dda570c7671aaa34641d794b1125a09d464c8531075e52c449587670e960bf4a7594f90f02354c69885df2a5a59da13ad3310ece2b8456f83af0dae184c3a6874529de0ec41e2839b04e60e745f4825d0d8209d40bf98d7006660946778d53157f10dcb54432f87920cbc55f4bdd879a5e021d7c7670ed20ebc6858cf319160bf42988d4717ba352c68499311a9d34261d787690ece351c5ee8d0b079214c43a28d089a970ebc3b487670e8a1dec90c8d4e9a8f1d9c3b483af1a961dec3bf87811a9e351ccfd8d249a971d9c1d7876919e6322c1dd8d0b0a620bf43a286a31a9e0f34684d74b270e3384b3e8d4a99e70ebc3b487671a1652bc1e394fb1a9d319e3bd9334875f0ebc3b48cf31a1a53d4cda8c6699e7533c3b483af1a0e34243698745341a2eec633825f079a5d2c6798cc49a0f1d149f64cf38f7e249497298a72622341cbf28cf2b41b1da41d79a0d0e8a4862d06da0d1a1968461e59386b41b53d4a778c66a91f1d2ca475705824231621d7d531075d470e0b9926a875f470cb8283af294967e63a2946d329a1a7c49587be875f0ebc0ef85db2e09665649387c2acef5554b3b9995338d5c163b49705078a67e2935d87124d6509acfcc769295e5c12499c6fb04be0efc1d58933329d677e02580490c8d495e01b803b0a99470e8e183c5295e470e8e1876924ae54c46a452578ee25274b8251c3875e077c8e891c3075e176c0ef51c38ed21d9c380868f24ae677ccfc866523854b86b878338875f04841d7932a90e70f1ca5486c10fb90ebe2ca830f2862233ca0a80e7075d20ce1d8839c875f14c41d7892b124a229497285472a8205440c29a0c875f14c43e192e1118622942a3819302a207641d788731065683ea2d9426b41b14c44958925114a4b942a3954123960414092809f27634ec440554cf878e0ec4a675a0b88da1a52d04c6df30f5681e38787d6865f0cbc17393bcb3430ec4cd083f0b40b1c14173872eb3f3048445659f78ee21b4c3329682b3bf048464459c18da6630c47187beb36b0f14a5752eba5d649a2c09c3d32f03176c3ec56378ede58dccbf570582423232b73cd091a2a197c6875375ae0a5b9a63fc76518fd4cf6341873298ff1c043c18c7e9927136c648c4610881323e177995898ff1b74341977b27ce51a4395933d0f6131d625a904098b711b4bc04bf388ee4ad2501c70d23a127fe2f19374915b22b463f827118ea27fc2c48c6893ff316c649827118ea1de44ff92af191d27fe4568c7f18b6324c1388c750ef2280c4ff949f0bd617b40739813122a2494a588c87336a32443cb879b0f86196c22c824702ae2fcc1d694e6b36b139cccec68332fb0bbc399581398b6324c1388c750ef24b948e387cb0d4a4c3a62dc8ad18fe09c463a98131922163c62d869f0da6323c380984d09ce22fc9874c5b8f7e249497283cd32fa1f6c62d597d84e24c4463a541389de1b4ca0958138f0609c463a83cd2a4a4e1c2f18c8f18b65b16369968ca5ef0f349df48ada5ee324c2ed88ad192252de1e69524915b4bdc64985db079a09c463a9189115a31a297bc27118ea1de4a4e8c68a55311e437c92b498971dbc3e54b97a772048c29896c484e331a45cb990d192609c495493b8972f31a462d941929f6324a502c5c9094d280623584dc85c7323c36982e30772323cc868c9304e2604a171c2e3172e) (ReplayFast.packedGroup 6 0x9d436b88f3132a333408488df0c4e1034cf0933114ee29cc309830f0e3e1c74074823d090e23e40fb8835106e220c3f6859319f65ef447498ab1a25164e3b985930f2d2656377899491d309d43ba88e8942b1bfcb5447df88c610fa3cfc7710dee190a3c8c6e12a8907de11e81f7041119ae3b897ac8b6b1b5cad194b08b2f17248df4545a66a077c36b87bf125a24ac46f88a511ba61149f1879f040a1ce41b199150a8d14160228f9a813b0ebc08486d704ea02743df892d11be61141029335125623743cf8363114a1e5c39c8547023e4e4a245c4790dfa4b0a205d24d27810d1e4959426813b0ebca9f827502421dd404e8109092249d43cb87990b0e0d8c0f681f918f6175430582e38c1e145c2e641f987620f141f7409d8212124413a83af013a54fc3ba812127c61e6464b81df06c60ec41e29676813b0ebca9f83af17820ebca5883af02121b5c4408629040a09d4b1a840b007649f424585050baa5e8424886130e961d14496892511e64b943ba8797310e1e642c3859703f20d8cb45857f02420c041a398c30a8a0b8c6288a152a5a3184377847930ea601447c809d0fbd15161d892e08a0b0ebc36b8275266a1efc49588dd0eea59d2245c3af0dae042413a87750916077ccff87be891709d4248848b33421dd408494ef07620f140f685b5179d122e1d78275021254fc93a410989220ebc13a85050212624ca6583af04ea12442828109312652fc0b9987718de05dc5a641098cda197c335830f19762b445668d13081e14c436b942724d624b4495993511be22344528791091655a4d0985450212038c0aa93fe8a0b0ebc36b82750cbe199c32d84910c261d1467c8505238a345c6a094b1125a24ac49288af25ca4ee4cfc8ced2702555421395ad1a5d141667c85048fa30bbcaf0928c8a0b0ebc13a865f0cb612443a285051a26341437f8653084e52c44958925115e4b94ad68cfb2aaa333423c85c102e661dc6378cfd1699141613a83af0dae197c32d84910e924cd429881210f7e24ac49288a525ca15149dc84090a0a33a463086ff0fa1141636f87490e8e1c0c28297df2b4a09ec3974cf98cb667a467c8275075e199c2488d17024266d464b59f98e121c2c6768be730ea68740b99877192d1f46c3b87d1251967a61d782750cbe1244689947733d24ee467459e9875e09d432f84910cce65e46a859c58242325acdfd0b1032a3cd2cd0c12118f5516ea2d87c0b1271244c508cad04ea624c0908c50b1430ebc3a286d731420f34bf2974b19426336b468c9ab1430ebc36b870704ea52942f085e3251267e464e5893b0ee05ccc4983af28ee1244aa08cacb127624cc5045598ab2196c21388c8b1430ebc3a683c72962249497298a102e620cac50c5bf0b8214cc23c8ca12f0a326ac4cc3a50739624e1d782750e8a1c1ca58892b124a65349729671320e4ee464e558f8ede563cb3a58398b9a590abd0d8a1249b4d74a1351d5b31231aa634d4f518c92656333989889232654634924d04ea1dbc1d794b123aa24948e3997f0f961be437d97a1092253bcc1c92a2af4365e4cd88ba8ad1719b411f9844acef07b41f7553f91b2245a44dc89b09fd523e2ea857a8a4f4ee4293995a932b4934a478c69065e2654a9f8bb728422e82a9fc6fb04ea1dbca9f83ae932b523c634832f04ea1dbc1d789950df654feb2287ca932b07b44ca899329ea2e3c1e299a098d309d43b783af0ece1d2c9269677296224948e393230f961be437d968b29de54fc3b494f518d15a2e5d48769177959de92682750ede0ebca588925238e1f2c37d94a3176e53bca7a8c62aa7f09d43b787cb0df253d4629548fa49a633413a876f1952509c49291c70f961244a7794f518d54cd62ca81dea49b54c413a4cf98dfe5a2a5e0c92b2961281637c86fb171923a62e8948e91c31bfc3709883337d23663f194b089231bb437d8bbe866753bc31a4275875e0ccc13a84912962223e49292e50fa705dc951449189221f4c19983af296224948e38767111e4b645e0488f8ece4cd23e9c3af29622494972874d078a20cc0b9954089231d9c19994fb18d909d63a6876706660ebc13a93c3124a4b94248888f0fa65b245a5488fa63e613a3e9c76716391da62ef967684eb09d4248c3af0dae0ccc3df8925238e1d9c99643378ef22d5a13ac2750e0a0ebc36b83370f7e24b444688df074a1d9c3a4874705ce1b84c19826508e6578414c9407040a2cb4c22849533d10cde3b38b4a86670ebc36b87bf04ea686c3b38337197e1b7c68c83330bce2494972849108124ee4677850508f62812248c7673436346449688df075e1b5c313865b124a4b9413a8337197e67149dc8cee866f1d9cd0d94bf1a310cce3b39a1b066634641d78337197e103c6a182750dae1b8417783b72a7e4eac470888119de223c4958b7708ea123c3e083ab0162689464c43378ece686c1998d4304ea34641d786d70a2e65e46779a2113922362199c491343e23a413a8517075e1b5c3b3874d0e961d14cd882ef076e61343b48733344265e4d0698830d7e1bfc0f881ef11b20ccc19b82112f42493491792e507da58a423783b90bee15ec67c8bb30fa6339a67cd5a9277233e2474c76711d22d841d599b5190523a63b38275075e1b5c24883b705de1b7cc49829904ba09a41328c8311d22f5ac49c76704ea))))) (q (q (q (ReplayFast.packedGroup 6 0x477a641c479261e37443b34c29aa8234525ebc3cb0ab12f0631082311c751f4637b87d096c3551ca3a4ae1877a635225fc4792622506c25f4ad1875a4c0a53bc1911e3d265616883a5304123c62df85c10a6611e4696978519d523a6299905e90ff117c22047678efa1d9a435c77f10d521b6298890c8af318743c6843b0e12671c3b186592c3a15e23edc483019e1392245c6133291121e30986d725824f0a1fdc3fb1906121c61483a905f62d840bb980f07f6320c1c886ad09151e7e90f8390891721b43cf448790fe2d841fd8c8307560edc1e684871a6a5d6c2e48bd707764562243c3fb19060eac30986d7090e1f6c66e8d1f091650945eb47db8a661e7c46383fb19064c4466e87db2b4d121e1e683fb19065064ba58d1f0eda121a46cc61d0c361a5243fcb6107f6320c3cf88c710fe2f5c0bb894133b2337243fc3fb190624cc6a14839a84e4d74ab54835877a602a3cfc92f07f6320c41a88391a6a5d6c61482fb0752476c43783fb19061e7c1c8484b8db21f0241cc92f07f6320c5b086d72c6120d65eb83fb190621bc3cf88ee8fb70ee43ed47d187764e7410f938f055d1e7e0bb8b608ab309942ac476988fa68223b3c6f524f51a9e3bb92848cdf048c191466b826a5b3cac045938db651d22acc70f266d0fee5b085591a861dec1fd8c29075a1f0c49291c732b64b6466e99d917ad15661fd8c2905f20eb41e987c31256249497285592ce233749888d1f2fca34eca7c85311a0515663c587891a3e57dc69d454584d214de1e2839a89230ed4c3b83032a7a61e4a1c43fb87f634fca5783b9078e66246a1440d814600ca1fdc40d0dc20ed41fd8cb930ee09a4b2082151a6a05cc10286d92ca6340a206c7011a861bfc69d87770e063374a5783b930ee05cc23c99dc87f752bc1fd83c71a850fee3bd94af07720fec30e861b1a76500c69a43fba95e61dc1dc817304d21ef4bef928d19ba11cccee43af8e821ce41df920126f90d2699a8d430b1234c2197c1cb0152073a13ac09d008200fc19f4261813a0cec770834083ef0eacc6741098ee61e6c3cb83490ab1027613a8261013a0ebc29787730b1652c4a75892b115e23742ab834930d10276130809d04ea0ebc3a2810903ee077c3358121065e09c6cfd827087ab11ec337432f8bc221ca084c32f04c209d408483d504c209d41d7866703ee0edc2a243d5824231da004c23d05aa212c41c936b001208221b6c049046909861978261075e09d404e810918d652c449686d70c261dd417e94eb29b25094a0c8bbf343a3322197cd070139098e1d593a284c3098404e874507aa09d413183af0cce1b5ca58892d11e66154b42809d04c250946604263875e09d433394b1125a237cc22820504c607dc04e82610e1e1d243a3961b285a330c37795e505a2634a131c1f71946098413a83af0dae02743a294b1125a23cc4ca83d51985098613a81f7075e1b5c084861304c2098c6328cc31772097c378832f194652c423b92c0865f11ec37886670dae52c449688df11e61b9c684963484c70ebc13a810903ee098433386d7013a098c62996852832318a131c3af04ea04240fb82610cce1b5c04e87670e960cbca58892d1256237c99888f311ba58d439182630e3a13cc5d098a1194e5d343cf432f875e09d408481f704c2199c36b86130ece1d2c37385c9296224b449588df11e62374b1a87230812098c38e84e7094e11cc23d88f904be2ea2131c6eb0de22ef45d48769176d098633386d704c20cbcc2a42618dae184c6328bb909162d0a0fbc09d0e8a2f72084d4cf013b0ebc248809d0dae042413a81f7169a098413193c3125a237c3139845124a481449588dd0c260c3c3ba87990f2e5a2c229836d178653bc63782fd121a0fec208887f107a23c40bb91ce86db09d41d78491013a04240fb8cad169a098413193c3125a237cc228205124a48149988749273a60d46378d1307621bfc3e84263874a0eac63782ef04c660fa130c3af04c20cbe46c890084c302742488b4d04c20eac63794ef178660bc13481f7195a1b9c1d28d17075e1b5c084871f05a20a54131c20531c1098604e8491075e04249e1892d11be611410286d70c4e2494902892b11ba23cc68b8b4d03ee32b453b8a7304ea184c3a487750f325a2c1308c6f29de0ec45e1982f065e651438f426191ba1dd43cc836d02ee0bf41c8890d0d4e098c130853707f664da197cd17305e4e7438f8c6f076e49e494641f7881a07dc1d78491013a09d42c98d13065e67f45e1459383ee103404e84910dfe29e453a81ed1c151036248809d021209d43b3874b1a0a509c49588dd0b2613a4666872319f61da468987710922027413a81091a0a509c49588dd0e4633ec2c984e9199a0ebc27a86d7125a237c313874b090a177c2e2840d14ee29cc3a287970f32161c0ad85e92d161f843ff94cb2b3a3e842bf81a721651c8e3b9938a8b270ebca13892d111a1b5c246810903ee12142c985cf2272470439491b08b2702c408483af284e24b446f99e1040a0b4457041f7875e124404e86d70212345c0fb8d05284e13cc49688df111a23cccf08723317a081416880b115c107de1d78491013a1b5c13a8d17296224b449588dd11e6265466681f70dd6344c4748cfb305e2f0c1d78275092202743b994ef18de121e17e853329d507de248809d075e) (ReplayFast.packedGroup 6 0x5f24a584e1b8c3a1884b584e199d26189470d4d9d9c3e150c6ce4ad39c8219047514a99865a4d6a3efced31d2e1894712455182fe0604950421baa8a0dd4b638e2504361874310825b045a15441eb95450f5a186c3ef945108da4cdc1f283752d8e29540418e5b1aa6252c98b925f026e183c70c85e70f1e188430f93d1090a02e40198e2d022606ec6ea8a991c6a3924ad08ad295332464729823d153138b675f8e971c1a2b666da96ed1bd92b4e7538e011d323a546d380e502b2150cbae4a999d7e39047488ea31d2e364c15297488aa3086caa283752d8e08d636286b30529086e3ef8e5b1aa6096c4a593172a8a0dd4b638e190c361874a288a5508da111c99b85e70f5a1e3c310822d0cb61b143af83dd07d20f8c1cd8a99043638dc71a8e311c2238b46f98e2b0096056407382db046a0d4ed008bf8846b0ea41d68c8d040e399a10dc61b0c3a0d4c6a4821b0da608d21a9c6d106a6086c11a43538ebe1b141cd861d187222b41d48e6f05b60eec5f142358092179c375877f06a6190c74c8e9b1c3637fc472815901ce1f8c733947504690d4e10f875f0d8a0e6c1a982db173a0ea45c44353809239bc1a985509533186c30e8d5115b2353461e94db192e0ea436b8e2b1ce2086c2a847dfaa8a1eb435987df2aa62a641bd82f52c492a663a886bb0d861d7430e804f009a014c56984df0b0229349928a98959f06f41d047dfaa8a1a2c99b87ad0c3a188412d822d0d761acc39893ab0fbe551c567861d009e2b4c4d796d3043e2a6471b8dbf0aa638c2567d54506ea551c34593370d761acc398851f0c3a188412d822d24a2485456789ad14ea087c98c8d9eaa8f4cdc35d86b32a8a1cc428f86c527d20decb125337aad21aecaa386c50c3a188412d822d266d554e30d861d08da5bbaaa3d5450f5a1874310825b045a186cab4837506f655dcaa9846d28a25604aa395a71d21551e4d69546ab4f186c30e846d28a21ca4ad1c2a51ca5560630e862104b608b472055778ebe187469e8bd9043e38b41dd954d190955a6aa286c50d660dd41ee83d72d8e0a52aa9d54506ea5b1c3d686c50d665ad41f283e90529551e4d796bf2d21551630e861b0d1e096c97086bb30994ede9db953f8322061c6cc553d84b223629a8c6bb0d664d42a8ac6c50d660bbc14a47dd8dae1f72a67d6c31b69516ea2d8798a997093c11553b7a76e366aa3fc24b258d384e11f82431c2550b63a887490f650b6612180e505b1506e71486411cb938be70886251c5d37f66fe8df085d70b7c17592c6a7ff186c30e93fea8071bc43758be2a7ff30cc32e8c38a7831bac3778ce88aa339cc73a85e71bf2039c0ac87c12f8e24ac2a89890a7670bec1d4831ca71f093c9634d538c36187404480870d251f7e30e861f0fbd353e30e8d4f0cce19746a94d4f8c361874c318d4ea7171c6c72940af821602ba9c0c7b308de502a9bec1132e594d3e3a8861b0c3a1d24347824f0f664d062378692a19b0c5c18c90cca63711ac2945279a4f20fea98cd8dd13014bd6aa98d16a5c311b446c52c38d721b0439652c18ba61f6295ad79f120d49ee5b88b770cca2dd293cc1df1a0949ae3b78526a4a711ac9a7524d8da64ae2323d323254a191a900c1df07f547bea1185bea35b42d48dc85e9236146a63d5925294a7077c529505faaee1f027d2c6db0cca59eca134f9b8d161a340484d1fa16a06440c390032b7e41f24fec6b12efd27a67d2804d00a6347c4fe89f713d23e6c7d089ec9f4b27f44fb85ff1a3e46fa7cdc50309b927a67cd8a0b13d227f44fb8d1f00ea014c026807b1f4a27b426e85ff237d3e9625984eb0a4a46ca7cdc9fd13ee347c7d28f9b142d3e964f4804d00a6347c4fe89f727664aec4f64fa1a36646a425a8fa49f37013402993b313da34b4b2f88ad25ea27d269dc7870b7527f67cd89e91a3e014c026858713fa27b426e847b09ce13942f5870d0e12233469d8a1693fb179c68f80530b0e11e47d085eb09de282c82f8a170df24ad495c89f50dae27f4c0a88ad0eee52744f9505f80ee01ecc0685ba9f4311e4029804f119e233495991c728124c3c8f7852d13ea285c3c585849f37347c029804d0b0e3e6c26e947f13d93e6e2c384e7311e3c7e3f194269a7759ac4564d1f9a76347c6e8c07b00ee16ca69dcd3b0bbe27b26aac70300a6013423d931a9a7f4acc9dc4d3b9a7634fc68f89f70b0e256ca098a0b26c210244f989c911422334492854d0bda064c3e14d3b9a3e34ea6a1c6f9189534fe4fe8c9f13e534ee03b807b0b7534d632e88ac9a5b1c1c3c498ca9a3f347c2ec89ec9a3f176c2ea8a17255227d268ac67931b1344e1d6963c9a130eb4a7688590645341e23081170ada00bc21e4d03849a08a267cc04f00a61612675ca43147e00ca66ec6d70eca353265cc6e72631325605e86e1014930ee02997b6985303d407e960897cb66cc1f54833860620ca5b9c2432da923c661488f1078e2f9464a48f19972325447888c7125e2dcca7694af187532e647888c7125e653c5b948f1985232e464a83c7194623c46144cb998522dcc0bb8cfd19d62f94bc292691a592f965b983ab02ee30a41e58be5243a4e72614ccdd16e632e464a81771851337665c8c952682355265dc2fb235932e665c8d55118224dc95992fd185132e61dc8ca31aaa5454a824ca382e6)) (q (ReplayFast.packedGroup 6 0x5f046b54e478c361874394940a8e5f109c33180bf0d761b0c27384df1c8e3a5c213861b0c3e5e6c30e8b390c362cdc35d86b31c123a4c32e8b3b19761cba723c6c3084e1aec05f84e709be198c74b8e471d921d4435d875d302e128c9a88b21270617dc2bd87d51666528c057538389ce2cd4a9e84f31675391e3318427017e139c72353819d6e154c6e54e478d861aec26f8e46a15314bc2a54e478c362cdc36b861d16721b143598e47074a1f0449688df0c4e18ac32e820527062cea723c61b166e1b143598e470535338632e872b1675198e74b93810cc633847028df78c36187cb7f4ce19bb2011405f87510d761b0c30d861f0e92357c01a93b701ae063cc0b8e051bf2380c92893f7153242a470084df1bfe108cbcd8df70f6a12d42428e0902b61e546704663a7023a5c30d861f29b63b24c0b925127ee198ca91979b2a7a554c740818f1aed554e3a8874915320f9c3d99547ada223c4aa2ced327163acaa91ce97017e3b249fb86632a8a1b0c92886bb09be1d44aa385f70362548aaa3cdaf031635caaa2d3f7302e1d443ae857b035616029fbc61b00b1198e6ae80d7006a3a5c76492511bc2011405f86bb0d86137c6ef84b50cc65b0474b80430ea21d743af87570e9201ec9fb81ab1bcd198e6ef92511bc2605c6f184570ea21d7430d861d0c3e108cbcd970f090a37a42c08db9029e154c668866319a554f635d86b30e55536ea6d8e971d9217dc25185caaa471f5c2f254db9d2e186c30f96ff1d854ffe35d861b0d661874347953d0e614e069c08ecea76b013c089840ca71f1194b605381834a38329a8c61b0c3e5e6a670c61b0c3a339c67086638cba198c27e5325821a5b040468130a5c31d443ae92bf809e014c2c05227820e04f2746c04d2a4539c61f2942c9cdf0aa416b4e6b82164a8272bc49f0b952f8e0268be29c8f0814716487f8c3a187c43f4e2b8b364cd42cf440d8c42187c01e840c8413092c15c92c6801f20b441b880d02a608fc18c8125001e08226eec2452bc5370e12d87ad25c10bae3af874905020cf4b8b421b8d761acc175821b271e1cb210dc21b0d664de497d824f25c1086e3a887491c36086a6a7c7510e924d3c3d846618cbe1974478421b85861ec2057c21b1cd602bc1a5861d0c42353c05783b90436198476986bb0d8a186c30e82c3058e0b9c69a868e9b830d646e04d8584aa0a521b3c2ef1a6902be057836707b23a4269ac7510c3618743a493810f6132ee30e8621049608b246dd3251bed0d9e1b383c90cc2236a5f1c03f0c42187c054810d0065236e35d86c5058e0b0c746466184361d4435987490cb64de43d892be86cf02bc1d28d350c362f7c36b83b707662e245ce8af7243e32ea164c18520bd0b0e30e8621049e08b2057cd3517c6236c73780af0ebe1b141d0821b1cae4d4416193b50aa10b0e10d82c30ebe4aac5c442c38ebe1b141d08e5726a209d42a840af8436395c9a886bb0d8a1d7c30e87490586370c1b3827506760cf4914810b036a06a40df92a11bba37e46c280af0126055c06c82c901822e743ff8177088320ac0ec436786ce0f245c440af8ebe1d2413a833b067a0a0c05742c386ce086c72b875f0c3618743108749008e0d3c0a68e2b045a08c41619227245208cc1278d851c8e0cec73e80db13ba30cc9ff866128750d9e30e862106ce38ac1e4823086cf086c72b8367061e186c310834f1b861104a6d808b02ba085cb864441861e086c72b861b0c3a188430f810b2e1a5b1c10b8e7d011e190473881430881536e0da81a9037e37746fc8d8501b25cd43ff882b03b204ccb815351809e0144a6d48db91b634d43af93512556500e9e88bf907562c329e8c3ad07522c7a9a8cb89075a2bda46dcd3504361d7c3a4833b26a2236a6e9cdbf1ba619046e253378d761b14ce848db8c3a1d2410d875f067648a410286bb0d8a084446d9711074267445ce83ab15ed236e30d861d05a20b6c1778bdf17ce4cdc36b940311b54d4630e92290d761b1402689af05b60b22992d5c31be5236e46d984497c7187469a8be3264a0f2473753258c3a1d7c9559351115934d669a83c527a134d6992861d0c420a7c1188d351c81536e6e1834f1c554f463af954ca6a30eac5b853258c3a4c9430d821f1a92097c17e86d704c62dc2992c61d0c420a7c6a7c2311c8134d6456821f1739086e10d8ed326a2086c35d86c50d6634d46a74d5186ea5b7414a4d35a64a34d49a883630d8a1d7c30e82d107ba0e6c1778d51192e1dfc37b83bb10b94c9669a9351264a05bc10d86bb0ebe1acc3a493d104ae536c1ba993b257e1cac9bc82f508d626bc04854db84ae4c940b7837d29b60b6c5f354db8d664c9410d86bb0e564de417a807308d626bc90a53d18d664d4410d86bb0d8a353e30d86210e5a4afc1bc83752e6134d66a7837527fe188430d8379042e4d44362875f0c3a08d41ee839b27a20ea469a8c8ca7a33a049a8c21b1da6386c9af83d707c6086c9a893371c82568c74853378c3618745f18be70cba2f7a992c21b0ea21d243d7933726494d7e35d86c507c60f5c163533784361acc35d935ea64b4afc7694e959d2a3a62749ce931bfd4afe6a7861b0c3a23c495f8d50a4bf497c22d84591d4d497eacb8ebaa4a3186c30f96b29d2b3abc3208e349d2737cc3208e0895a72b4c7694e2d8dae) (q (ReplayFast.packedGroup 6 0x13ec01e8e6b0382321c6d780a100da1894026803d25420404104820d06360a1c73d4c87850e5c0a106c067024a204441d820d1c752f8e27d87fb1da505ee331804d007a0284950810109f61fec14184b3099e132c5f1401580da00ec0fa817b00292f8e3af84fb0412015c036803b0d8a186c30e8e3b1c42379c6e78e9f1d9a07d41fc86250c825d4444281bf002a0e8c0bd8c868ff711b4723466381425c1c331471787f210aa331c4fb0412035471c866301a60af41ac8e868cc7133c76144fb81ca394a036ce97302e01b2211c44b261502d6227930a80db3a5c30d861f2f361c5c05a806d1d7608ec70d8e3680db02d438b84fb00d9078e71382831c4501b605a81e30476108c38b8e971d92494433187fb1c6a17a403647fb9c361c5a036c06d00d2386c6cf8d631c465b7418797a283c7108c05a806d00d21c5c74b8ec924a2198cb7b8db103c65b74187832b1cfa064c3fd95c51ae91fee38b80b509f7078c1418e1b1c4d108e05a87172df2078e70d8e22816b1c5c74b8ec924a2497c331861b0c3e02d475381e32dfe059c6b695bf1bc65ed4b878dc883c702d4b208e9b09f6198c74b8ec924a23a9c0738ebb0c36187cb8f8da9006e578c41784230946078c6b644fb9d2e3b24928866303a65ad205ace971d9249443318be30cc602d438b8e971d92494492f96411b421fec0ac861b0c3e13ec01b87ed26ca108c74b8ec924a2198c2f48eb902b212142518d6b03225894be081bb1b1513ee33180b50bd21c5c74b8ec924a2497cb208da102b20d8c30d861f2de25bfc0b384231d2a376c6b584850fda4d946f440b59d2e186c30f94db1d2e3b24928866317c63b2474b925124be1c5cb2080b51b42198c0ac836309f637dc6ed8d770fda4d946f48d791b4a61e46ef4d79a4a235e40b395bf1bd935e66d38d99096a35e40dd8dae9bef37dc74b44fb9d923a5c928925f0e2e59046d0866302b2186c30f803726d620bc0f196ff1aed078e331819103c502d66d0866302b20d8c74b92510086186c30f96c1084601ec04684a32e02376c3f6807126ca227c27d8e991ad637a474a8de1032202d4be080011b16154c9be8dc69bd3061cbc34ddb806e00e401a96351ab1368670d8e309b1b06146d04be381aa565cb8080a12f291fee74b861b00b2198c74b8ec924a23abc07396f702b2497c750804b0ff635d401a8be31ccd1fee74b8df71d911c5e74b8ec90c36187c6c687fb0e2e5bfc6ba4da1820a5c7238bce971d9236343fd87510e921ed433195a124a2497c30d861f0846016424284a31ad235b46b58d6500961e542f480e71b425c3c6ac80370e2d36866b4804b1ada1d443ae85811ab6154c54697c69b1b1b14359861d0c4236341228247048208ec7228e151c520a04b794d8d846618743108e69047208b471f47fb9b1a198cad08e971d92494492f87fb17c6198c06f80351d2e186c02c97b11d412f8e3318e970322061c6d893251bd11fee3318e970ff62f8c0c881871b424c946ed4be39d2e3b2492887fb1b1a198c06f80352b42497c9fb97b11cb91fee6c6866301be00d43a887490f6a568474b8ec924a2497c30d861f1cc239b46d496c10846016404684851d3656fcaf18de30ff6061c5f14e6d8cc6037c01a8e970c361e54736818700b2494430d861f2d82108c04684851d2a1c5c02596d72e1e369238bc0710fe6227c27f84fb0e2e4a2274acda72b7e3782736c7951cda198a730cd8d0cc6037c01a87510e921ed4ad08e971d92494492f819127ee39843ca8e6d92f6399a730ce6d1d35363633195a11d2e3b24928925f0c365bdc6c696f11d2a398473680591d3539b612386630322037c74b804b0c36187c21184851cd93a563318e971d924944b7b8d8d2de2064475c80df006a1d443a487b52b42497c021875d0c3a17a472f8795048e5894b208e990096578c3f687fb101a594c2c493512d82362c03d808f26fa5b2c2c08e951a51594eae781b71b8d59069fb8e96ac4b198c0c88e971d92494406f972b2c4a4fdc74c5625812e00d430d861f2bc61feca6d80b49b1b198c06f80352b423a5c76492510c36187cb60842300b2023424295bf2e56025c0c380b50ff63634af18e9b0bd23a626c6d625048e5ca205bc7f9016d2f8e05a97c1012e36345f18de2ac6b3584b7c8d64ac4b091c1208e5f2df23872b0ecde5030a36b2ae1cde5031239da735c04f1cd556d60f195a78c5a0b52ad1c15902963722718c04b009238c2ad0c15902ae3982963c233258e388aacbc0e72e49560635d86c32dea071426d4e599d765cbc7504dc19c52370472c5577a9ea2c52a91c6c50d6654f414c4c2f8c3a30bca9186610cce30d2ab4c1072dc9536e24284228cc7198c70694db1b25554e2fb8ecea7174e2c769553d8c42187c02680a100661d743af81a703420472a91c61d2dc230baa6dc1af1d9d502e026934a8e5f1cacb7546638cc61cbc74b96c108ca1874259864b0c3e186cbcd940b302e1d443a4953d0f5e540aa05ceaf096a3a829c7c1492b69370e35d86b31b860fa43965383ae4e255a16bc09505ad33865698a868e5f198c3978e97271e3a5c30d861f2f3602fc35d86c32706137c75086bb0c361acc30e8b3919c22cda9c1c6bb0d861acc30e864b09c25af439593eb2dd51cbe74b872f271e3aca9a8c61b0c3e108c75584850946) (ReplayFast.packedGroup 6 0x1e6a205c2bd163e1be42058b1d0eca2c6494b94b08817082499a8b128627555445642bd84122c5c15e8b1b16260c4c58884ef27724b94466840b282a2c72205c76506cf327c58c4313862627fc58e431384122c4c15e8b1b0e8a4cd436999f70f7e22b449593730e1a1774ca68b14857b1d143809a1115ca027457c82f904122c5c5898531041a2c7437082ef27521cb4456865b04eb1dfccd1420d86d25382104c74504122f7458f420982f62c743b28b131632082464f8b10841305ec58e820916361d9458c8b13013a2be43a58745041a629ca588b15125a1694a9685d1266222b4c78857a841b2c3c20788390816509c32d865d125622b44529555162a1de429790a9062653aa104c17b163a1d9458c86130dae2c4ccf28b110df24ee423c9a19118a0e9446f888d11f20974370954b280e145c587417baa622c4a035c50d309901a61b4963680cf465425a918e80af082403382bd0412015c0b6806708d613ec21787510eba16ec2d98367041a05ec13a405789f610bc033820900ae1d443af874900d221fc3318eb71d3a4e0441082830ff60cec3da8ec52dd201ac67a4821841213ec331806700ae035410686b30d8a0a5401e95232eea0594b8597ef2d964cdc28096f48cc713ec1048057050e392c06d8d8f035e3b0a27dc0671cae015a217c0670412015c21786031cad10be1048057007a1b1435983e507d20a54b7c953d041b392c06d8d8e80cf082402b8067085e083427d859b807a54f2217c06d08121b0c35984a72eea3aac06e8d8e841b019c104805700da10243a886bb0eba1d7c3a4820d05060cfc2e486010bee15fc3ea80af07ce5c9ca6794a318210836033820900ae00f4a9e842e80cf08243af8749041a5ba4b3480570412083403380d5004e1acc361806d081202f425387510d76186c30e87490506172430085f710f21ecc34796d111e24e2c756406782ca1d7c3a48067026610bc14183e7067508361048057041a019c27dc3e9085f5c4c6c080dd1c910836b7c820900ae0354362802707ca0fa477c420b8ede56ac3cc4067807a188430f8e8c80af35dc02b80e101ae360400a8df5035e393a02bc06700ae01a443f8d7701ae005403684090c3618743fd820b19760fa46dd8d7d1c0638246f98e931bfe0d642a98dfb1a4637f40dc96f9276e2d4a105c0151976236c1058dd5069e3902105ccbb07c23702034c7510eba01a42c0406b80da186c6ce8543266a36c46cb86251a49019e0358d7680af35dc0718eb300ce35dc07080d701aa11ac104816d00ae3604026817b041614a4217820d0102005cb65933701a510be3a8875d2bda09d60d78584841b1aec3598f9b0e59082e02b8d7701c2035c6c084cf1c9d015e10480671aee035c02b817b1b25015e1f4820b0ff632ec6e98057041a36446c386411afd015e65d875f0c36010401f8275085e015ca0d89cd07ce5c32217ce3f069e39a2105c7fb0ebe186c30e8cbb07d2082c1068041007e2aac13a89d32b7601b420486251c5e2ae41a78dbc841b01343fd816d08d61d443ae874926c61ec4af685852816133caf4420b9af635fc1a78d828413005470640679aee0054033806b0c0a17fc702406b81c63aca033cd7701c61d443ae80670b0215fc2e88c871d65019e6bb801504160834035820900ce36ec3018dca8413380c3018eb680d701b420486c30d6612bc3018e0c80cf179c07080d7002a019c035806d0c36187415e8d7d1bea37fc3fd820907f2154c749842f195e348c441840f116a166a15ec6031d9108366bb80e3002a380475585f71d59082e6bb80d701c6187430f887f088a362c26b8eac80d3117cb69401580d601b406f80d909f60054b808d570ff608246ba8d6302f635a41fc864100d2356c15e8d5d020e082c106842f10425b62106c17b1ad2153c2a98d731ada17e423581690b65082e00a80df00d2356c035970101b2355c27d82091ac61fec6ba817b1ad21904105806d07f2013406a8d59041a154c6b6846b269a0d3c6b242bd837635ca106d7a9120d082e036861b0c3a010455586251ac101a600a80df01b2355c0e08d72802b13ec073806d081218743a4803d05060054acb82871c3a013405082091ce638d403486251d5e082c15e8de1041a39ac0df8da71d0a0c6c901834b0382397caf38eb8857b0a0c70e89cf2b1a369a106c0e7002a371c27d806d0506387403486251d5e565c1048e35009a00f405092a101aa1d743af811d041a0d64742420d84b200f43a8875d0c3a187c15e9581038a5e6491781690afd082e073801509f60a0c70e9597041238d4026803d01424a84080828700ce20ec408820b1b8e0d641a78e8507ba397a105ce73007a082a034c0e709f60a0c00a8e1d2b2e082471a804d007a02849508101050e39cc033820d1d0a01a441d881106b2371c105d3b51cd65c0c6d3831b024901a60fa80690415083627d83dd002a039c27d9597041238d41438e730c360a0c70e875f0c3a1d2472f833b062a30b41a5821f1d0a0af45c0401581b200546c9417b8996321a00ac0152fd606ec761405780da102470c86411c5d0056026803d01424a8427d82090ff60a0c02b80d50ebe198c0bd80d3053e24445f18c87002a08347124015820201b430e8db91b7a36fc6e28dd303ea0fe411088ad002a2102643c61d0c3e57e2106cbe30142)))) (q (q (ReplayFast.packedGroup 6 0x279c1d98ac11b4a457a352c5e30d4a261c38688fb0da6265c1e682cf26a6269c5518a0c932f23ec12e82cf0082010c040808325b6641c3a2876d0f121e0c54786971596269c299863b0c2a0be410f890b156e239495346a5932e1a944a7c2d1007a01044a749978f1e261c47d825d00fe00fc02080430102020c1be83cd2e9663e43a2876d0d2e18ec6ad8d6d06d21b4c6bc963293271b4c5514987930e09744ff88f10e1a23ec03f808101060f34a0c91d106fa2a2455085b906d2163c8a2498784ba0ee4bc28a890d4a0b3c4d282a513fe23c438688fb00fe006c040808323a208a41be8aa10b720da4aaf90ec8d4b0f3438696870082010cba587450f06020c12e80810f121a5c31d97851aca294c12e87bf1256249497286a511e22a245588da92d091a9647d825d0d4a57946b69375151e2b2c17c98e28d4b0b3c35286f1261e265a42ec77f10b923ee12e89d700e6277c03e801d010623ec4c389c71326270c1e6974b268614a44dc843d13a613bc21491a2932701ccc8689de930f23ec0398bdd13bd23ee12e89d7059e261c03989df0036020404187890f0608ac4e989d90d2e4fea34ac2cf003600740418da684bb365c6cc83b304ba23ec6cc83a50d2a0b3c4d38a0d156e4e749b38d868d2b0be41b487750d2a0b3c020804314b627c44c986dd1b2618e41dd8a630cb64cca34ac775059e010402181211ab6262436e8d930c7222b4298865b3345097647d86231b320e9403982cf007a0104040808305f227044d689890dae1b841779385052e1a5412e934307724e8a6e5c073059e26b432d865f311626824e0c8fb00e627045098dc98dae2a8e1dd98269383188c04080830dc20bbc9c2869513671e249f648fb807a01046cb89d911f627044d945658aca16ca529ca531545371e167801b010208a4c4547d184be1f42534ca0911e204845344d6d9b5235b24e0c1211381371675a926f2771370610f876680cf019c7c84dbd8f062f726dcc783342d36a6333865f1589369e3838789294a174c21e96a89b4b01cc513840f14e9367e23c967c9b3b0bec9b44d918752413a537c03d008209a41d996a280e74ac4039494f87660a4a33ac4f3236101ce5378d9d007a010403983a511f901ce4a786fb0cea01cc36d9810929f19d403982cf130e1b8436d803d008223ec17793cd13120a5c17d93d28ceb1b8403986db059e00f40208675077e261c1d4962f05de249414b92e5240a097490b894e8ceb0b3c01e8041078223ec4c44073a9f629bc03982cf007a01044c983bf11f627c2039c6e1059e010402180730dae264c52d86390cea196c531950125a101ce039928b1b2101ce3b780729a2b1bfc68a4a6fa9f629a2039c6e100e629ba6cec3b71b3300f402088fc9b2f1b840394d938dba19d26c8c2cf007a010cabc87cd131a1be4ad2898e9b170efcaa84d878082010c36e86390cea196c4228aca9afb00fc020809d076247da33ac041008619d2167cd7d059d360e17c8d689b0300fc9c9463d8eca18f26bfcfc51ff217a47fe4d7b813a528231ec04100861b8c31e4d238dda1c7a4f3c0410086348a167c2cf13ce01040218d2314b527360c381851de50b3e16789cd074a4f0a167c925238e0b3c9cc8a69106a35ea6adca5b024227ea4f3cd7f059e279c6ad94f513e1279e6ad89e7074a27324f3cd7f007a01046c0826527320b6c50482972c7a1b9c372892d13ce63044fd4d81859e53d46bfca6f1afb53ec1674d7b9ab627c26bccd6b1fbd2fce3768bf29aeb00f40218f3f233e12248da4d73924a471ccbf4d6d8cca2aaa6b5c31b0632516a6b4c6131219322e2998c8a9acb1b3c36b86d331ee2ac26b1c5332c99358629986d32c99356e1d989cc8ab31b6ca1e42cf859e488c2ac4d578da649722acc5591301348e3b294c28ab3348c53a826513be048c01f803d0082010c16d8ff1052e1b9437385591579348e1678c87807e01049ca4559881e289a167c2cf0ab2321a67acee91f7a061c7d9455980fe01f4040808307964d0c9128558995f1df42c4842924e10f463b8866527c50b3e65793072ade020438783d104de006c0dd82cf268608b2657cadf14ea53bc4ef8369010201fc1be83c304de00fc4c093191fba0ecc01f803d1dce0e7c7ec81a5032a3eea643ca7515be04845094c2d887e16125f1c04100861b8cc7b86390eca1a5a5c0da0f24e92ae699a99f6939b0b6cc4149118da64b4a46dc051009a1b2c35f82ce919b0fe403888892b8210aa009c62500265f6241dc0f1107522d612784630c9a1a4a43fd5a703c121060bf830b309d20ee22f84cb0a49204e078845f09965cfc21f4663ac42204cba345dda4c6550c1144367ab0a0274bb442bd9bae0762104d201168501a61b38b1100d22c6c3818209126e20ec3f1865b284e4c14587420984120af458f8663163a1dbc2ee8b1506ce2c443e593230df622b4a6f8ae49077082458b82bd163e198c58e876f107324e446e93e3162501a615e8b1f0cc62c7404e8af9107222b433280689073177458a83671622555432d82bd163e198c58e809d00d22be2331c8390cc62c6a41ccb130bba2c541b38b11057a2c7c99788ad10431ddca4e4663857a2c7c3b298ad1631177615e840ba9462c7a1b3c40b163a1d941b38b128817102c15e8b1f013a2be43b784fb9a8624e4217c8dd06d2) (q (ReplayFast.packedGroup 6 0x4ebc30e899927525a6c01e9919249651f233ec67d274d201600b92148857005c62d400d900a221c061800d085510561fc84490829239e129833115de581242ec4292b591f6e04480870d2d1e763b986ef0852199435fc6430d4b239c25c4659802e07bc9a543cf81a21c441e79460844f005c388878d0876196490387db044e4b549fa81430b091a5606f8de88d27114422c91908cf700dc01a8ee286cf05a41b3463d8dde23cc44b84eb292918e623a86ef0971189e15482a721f914fe7b98f69054a3e2a25dc2db2a860b14930884c896f005c3ad934725d9121e7f581911e4511ce015802f03050b3e04e83b506750a8e0c39258853703c4aed426388a6104212ec14f029a453200dc187003501760aa80e70bd2064c02e422b813a0c1c1a04083829e04f2040c4f309d6315a03fc86f2672231c498921b0b8501f600b8091269a09643d84073802e03f4909934d0f61019e36e86832ff1010600b804f26b100fea19985e807b1b7c37f85150cf61caa00dc03501be5d9a00bc01700360bdc04e83b73275006e03f803f0dae01cc167801b135a0eec12f93a30756260200dc01b00fa0e9400b809d32761d5401e804100ce0f743eb801d8d621b0414d401b80fe00fc9e18925240a007449588dd00fa0d8c04082cf003608a49ce87751b961e6200ec01d059e4e744d3407f80fe52c401f407f845600745068775059e26240398a1300fa0d8c040801b045200fc36b8613125a24ac46f933111ba2434c1a88ad3116196c313879d0a7e27c203ec01700823602021c3bb04c500fe1158017008600fca6289fa807f005c03982cf00fe01f401f803d00360104021808101060974a628ac1076e019c114833911fa0b441dd836306ea60ec558988b0de22174555425d802e0b3c02194c5133908ae6be801680cf005c1db9882803b321c00b4019890e3e9a00bc067129e23ec167803f00820064151934304ba08ac2398017131a2684369801d134e1dc48038d6b21b908ae02080430c7660b431c401784ba006c04082cf129e0a8c9a1822b090e005a12ec94f05464d0c12e8081010625d43494487a3160ab48894473929e0a8c9a1801900ce09746b68473003a2b2c32e8ab6803b0a8c4a786a504ba0072239ca1f0cba286a00bc2a3002e01f416786a501a63e3400d8081059e253c15193430456005c03e86a501a623ec01f80411eda3d847a282a506360c647bb8f8707c63dfa151c3cd129d006600c825d054611cc558894f0cb6371c6d488f100ce2884352801d80fa00f402180832a4a60dc35886bf095212bc2fa852880330b3c12e89a5129e0a8c32d8dc7158a087c3bf847315621b5c00d801700321a9400e8ceb11f60ee41e38a0904be12dcaa842a384ba11cc55886d70036005c00c86a5003a33ac16789a5129e23ec03f808101060a8c34a822b087e1a4c562848711e212ec54485d306fa087c1b490ee897723ec01f80412cca10a44728ff321a61f8c18d87c0890f253c6de82a384ba11cc558801b002e0064352801d19d60b3c4d286fd00fa020c29482a288e7019c12e8a21129e0204041863d17c64d0c1e38a688547010c01e806704ba288416789a511f629bc3738a0909560ea412f8473090d019e352806704ba28fc15184f3145e253c34a84bb0d4a09744a7869512eb010402180810106279c37286970c7112ee35280671472097451f807d0106121429280810d2628d432e8d7485471a9403386db11f60974167898f00fa020c2428525129e005c069801b01020a8c1689883074a0ecc4f582fb04be4e8c1dc82a9054a4d0c4c342a385463c7c48042a380ce1a94167898f04ba28fc37886db0e41019e167825d00ce269427586ef0db611d403e80830d4a1214292894f0036010404084bb284e24b444b88f309721c74213865b0546232411589a10c8242ea25dc043232d0a8e16780410086196c31298c680cf253c12e82a3097613a455089750772265c03385d328422a22033c07d0106097435284850a4a253c00b82cf01a600f400e80432bfe10fc03384891db5265e1dc894f0d4a0b3c00d801d0102020c25a82ad0bb657fc115843f220125d6151825d097613a455086db129e23ec01e8043304e28242ed83d31e4e12248bc44bb84ba01f404186a5090a149400b82cf01a63e64151825d0db601f404186a5090a149425d82ab1d6265b449294268977097436d807d01061a942428525129e23ecc138a0907a625d41d683b322ad0a8e36a87bf09d61b5437e847500fa020c12e86a5090a14944a78017059e034c00d8081125a249444b88f30e421c7432d82a309763624213996d11920a844c3c22b1ecd0a8e27586d5059e006c04082a3054e65b41148e32929f01cc47d825d15ae1a945258987124a29d490286d300fe01f401f80410102020c4a7899715be26e4513863d1582260498c8531291218947e649b980e6352c4f38abc932f01cc02080430cb6199cc5f8abc929f01cc16789ad0de257944a78a1305f60ea412f839102ee26024c3c07304ba2b5c47d8d1313011a9603982cf0d4a26b44c38a1304be23ec1d482fb04ba2b5c369898110cf219cb174987929e01cc352898714de289a4c3c07304ba1a9456b82cf135a1bc447d807f00fa0204041898715be0ecc134971b0dca39445604987890a01cc03f807d008602040418981075a) (ReplayFast.packedGroup 6 0x7e450843219b7a00e401b836306ea277417c832110a214cc3fa43878a5e00ec01b87f510a222841ab942b0a910d5e01c803706c60dd419089dc819b253434486870cb61bac01d80370b0e16bc2d28a7515ae29cc54a852f0a921df445393310c8a190c10c8427108a26ac38882e5019a673cbf942bf87660fba032cdbd157625341098ad480c7142440240618eca16943c387af0f661a1c344837b00c2014c15f8a4a80c31694bfa96550081017e2478a09068e017c03080630eee01921aac7650d06669c9248a690b5e222a032c945255e084c51e4063868e123c504805f00c20d54031848f0de61ddc30a80650a6225c445088a525ca471c3fa892b239655043e682f70d3e05cc1c383b90f8262645034065891e1ddc03292fe86ab0d1c2478a0900be0184031877714ce4bfc49b92b30fc61b4c4b142bf9542515a031c683057d01865198a590c2a1ddc379806100c6019649c88a512e1018e97f8aaf0a1a07b49bb4061807600dc2c385a514fe14bc2a488a1238e22ac3fa87cd06aa155a02fca0900be272452c405f891e0d1c34284290de61ddca02893b2662190c32d8939115e225c323852d0eca282401a80371042157402f863900c228644a386e328ce562c8f98f2f1fea12744eb91a30e3644ac172899080c322bc297835731c5017e2f3805f00c201940318673134621dc46b882f117621541ac81e103da0f24851455d868e123c21486f30eee501449d93310c86196c36e93791286084a1abc3570ab9215603080650aba156c29785a090430f0451746858a5a2084527452d8b4a1e1ca9793e70eca1ecc1b187af0cb614b449193228a5b1bcc3bb8615007200dc4ea82f90642215442893310fea190c2968427291d0d1e2478347151a64345118adc8cb31b742e8850d27124eac34286592cc229a24e4c9c912e1288e4108a6c868f29b41a38a45143a27264e488a0868f29b41a38a230a0625c4452892b314e210c56e82ff11e10d1e5368a1d114a0d1a50ec03b006e42a24f7c517159526fe1bd8379154230c430849638f82258c1d5947513de26fcc3b952f02e649a45274a09807200ec71649d18a2e65f24cfc039006e0ea4cba49718a6262d23b4d1e71159123e4b88769115a123c01c803b006e38b4554975b13a2252617d8d088ed3123c16d8949007200dc1d994ef078650fc97789d1097609cc17b830b0152068401983eb06c60c84429892b284e28743b48ac31a2625c2247cd6d15861b4c4cf8ac9091e2a746de8a6e891f35b4561848f146e2824566990d150a355c5304a099ada28224cfcd6d133e2b34504cac30da628224cfcd6d15861b4c2478a37133e1bf41e68d7517ba27ac3aa876d150a5534456825f05fa0eec23c85331d1e596a6bac84312562294530933524ad35b601c803b006e25c47168aa92c72274417c8d0894df2b34504c48f257228da109c2ef00ce1a0c109873314de2f8c445c37b0f6d123e01a803b091e222c50e86db1ad9222e50499791585123e01a803b1aea287436d8477091e222c9728d7912e118ae01c803b0c5535e61d683ab13a222b4c3b81730b8135d65048ac30e0600ec036897107564b344564a09941235e450e4a098e2a28246ba88ac941300ec03687bd1412586c4cf4a09941224ec23d803b00da4a3438692d91599282646f847b0da600ec03680390c562aa43718a09133e48f4248870d13a22b344b88d7d875a0f0465b4d798da600d401d8477091e223449694269aeb2b0c3698d79243e35d26bcc3ab12e135d69ce99d9133d35b623b87c52536123a44ac77d08521bd423c8533112a12e200bc01724a5154600b85509ad7005c7cd4c3b802e30ea63fc01718fd1cd600b87349acb005c7054d5b802e545a6a5c0172a6910e600b8438990f005cc2b4c69802e625a62dc01732ad30c600b922097c7005c9b84bc1802e5f6a577c0172fc52b7e00b934c95af005cbac4acb802e5a52562c01724252af600b9690956f005cabd4ab1802e526a555c01727e90b9600b82e49543005ca294a8f802e4d5a544c01727bd29d600b8e3c94df005c9204a69802e4d2a531c01725a911fe00b847e94b7005c9504a53802e48da525c017245d00ce00b80328123005c0484a1b8df6286a517c21f145d233622488cc947f0f04d114a39b1fe607a51ac7bb328128be3b392a52b51289e11794d1049e1eda510c01708d64cea470c2ef11c1108e02584228547055c15140138482004a1b6c03906d9287e0ef8c6894371de49754a138dc2636a506cf9f00d9089e2ef82268c7313ac31c4a098f7a52f24fdc61d17810ebe37d83ae90d70eec43549a18292268247dc10511f51c5e2248716859f0c0c16749f18f06604a4f5c78b25811da630f876893cf14e4c8f49df813a531a4ecc09d29710cee04e833a868302741a0433d813a0cf23b5c09d0ed5275e0b381690f6d274e17783b3307d271e04e945e895b1b7c25649c3ad8248e24e0c09d332d26e617d937e926b1b7449a49ad813a58ea4d3c6d5315d269600b846f04b24d8a4d0c103024918be04e862e8847039c211499d875650724cbc7e323c20becb1786a10715263e8fd9426931b1e34c6549898e8a1d2c2c0498782b2055c3cd49818aa63e724bad039096a40fa423c843108e65ea4a7c1f50cc523ee0c68c30867f027419f4887a6da38aa01ec6df1a2a))) (q (ReplayFast.packedGroup 6 0xa5605f83031aea2c544488b1d0eea0a5458d87550b1e486458f997b127220e445788dd2a1a196c3cd88ad069a5374a454d75860602fc4488b1d0eea0a5458d9425255e2c7a0b8c14102e1224618180bf052a2c6c3699223163e1bb41ba83b90eaa1d343d8865b11220b4494848f7a9662402448d223163e1dec1f683a525090a5605f83030772256c3aa9387163e0f0457283b71ae902fe3aa80bf24320a521c0c4ef0dde11e425c889110850a5605f829507021d5447b4d799206615247bcbdd07724e1cba598f507762bcc5768ae715ea2bac1c4c58f28250e063aa874d29410a5605f83b90eaa0a541c08bdd06ea544c2378acd076e0fba1c0c3b9064b1784a9242958eaa0eec14a812124322ba214ad21915e902fe1db83bd052a2d8c1dd8af707720c946bc8b7533b25d6c25d8b3f16d602fc0d781a10dde13bc30986d108f212f444988f707020e248364d79877a0eec57b8985077235d618283070ebe1d6c370983308fe583a192c3bd07762bdc1dc951a852b0ef41dc81ed076e0eec57b8d75165e1d843af87550eb6099437382db052a0c941f54d75877a0eec57b83b903da0edc24287610ebe1d543ad82db07d60c9425d9775052535c61ba83ee957b16b455e4d6d8eaa681a193c3272469356e2999445262134fe2d292c48baf175cbb949ab9356350a684c47f251910ae0b580fb085512de3af84b6964f540496c4017809a005a56ec10708ae55a499a87fc95af091c01b81532bc51ca635e86c709bd18c636186bb09bd149625195b888d303dc232978c883f03f4394846d0a490aee0fd82bb00a211a431899af08fe107a56ac553020622da566c16d0b652b2eabf948729d92b26ae3824f10ed247e17d8123123e19ba561c58923d265ea55ec5af05ca675255dc20104592abe0c290049553060cc8e438784be0e1a550c5e920ed2a76c248d5a82e307940b84a8581de0242524d5d1149129fe197818294ef424c8a785e9229529ce79b907b03164002537c47b0e12137a536caf103a2072c076809094cf0144127809094c340140c290b694b30be413a48a1acfe2282524d4970305291637886ef0dd62eba51bc197032a3f124cec1b903420fc2284c50f0a1202424a6c94d1e0642540cb8fbe929b26740c9894c946757f48d94a2f97aa13ac5d64a2589e613a459d4a2396be2c9c2758b34943b0dd4b1f833906ce542250cc3c115c928462fb917494130204aac8c808103020462384ef1881281e83190770e3642024fcc18315e127963c399130f5d27764ee8c8507762f624eec3bd07822e4a4ebc1d30bd90d6e3bd835a93ab11243f849cbaed65db40c149c9811e022c2d949b98d3e17023f7c62508aa1fba4dac2f917d526c617c8bf8935724f43f391f8934f0ea463349a3874e36724cfc1e503d235aa4ceca771fc5123623b86d509e612342e0499783da26462ea860a92e3161ccfb496d90da230a0f7c1f103de25b46b585ad0c0a1cd24b6c1f103de2af46b5851d2d25258e1e6934292bb087c64149278bde249c3e24959ac9e23124a9c1931e152206185817f073918a644088dd0c521e641028363067525367df81951dd525261b487750f35251e9dc8b3e928b0234a64494384aa096c19f48d7a8423142455d3611919229e26385e491331bcc3769520884311a4200842086a70d4c1de83c116f1222e13299f090ef0cec182822890b3127420e40a5814a5eea42ac14f089a154c71547fd829e167c72a8082891b17bc0c3848c8feb0ea44cb471181ce1e6c3cb8987113110c637784ef08611b66bc484890ff91a16a48955a8ce71ce48f7464b8dca5fe2323c1692f15190e1f68251067518e63c286770eca1ec2315c741071915764508851024626e4b248546807f11e401f98750d424d122abc1771339152608f8363067914b606581e9039d10d68f8977c886317acc7d871c870f50440bb9344868f07a40f28090864700d401c803b006e3f2c77284a31f91066e1e395072cdd017e02f83b3074a00e401b8347076e066c4ac89b1070e51d4495885305f20c8a1c3c48f006a1b5c36989f9070e281a0cdc3b7074a066c4a998eb133d066e1d2817703350e1ecbc999d26c21a0c24c852c833700d401b819b104a20a4902893123b6473a1abc6d3291a65ea1a3c3b70b960d5c1d28431068e0e1a218c48f007601b401a80370eca1b942ab854923e618dc914828d1e1e35c47778f390c82275c7969255264210c421a975e8a9300e42a44557891e00d401c852d0a93152414690d88a9300d401c803b1e1a18c4795452d8dca1d948f986370c9648a41468f2d1e1e190479c4347868e14b21c3c96d070e27e2296c6d90c550e1e4e5859310b2267a1abc039006e25744da894913c90d1e9ae93c286431e0c3d941f98d0618fa0f5cef51e6a154c79741e788ca1492066c1e703d60242032d665254a5012031c6f32c8d01860f685d92caa018c307405f868e2824247803b00be01940f68dbd157625343b281f90d12033454a85a50f0e54bc2ea87b313ba0184307837b149230c417c8a2506ae628c4d340cd9b7a1d940fc80cd0da6196c5398dbd03da0c8452485d9143a183c45384e70a062234c5d8a248643599469f88e4819b196c01d80370b0e03345398a490a5e5994cb9854883f336f40f686150efe4dec54a832114e60e1c17c82fd13ba) (q (ReplayFast.packedGroup 6 0x1c54904931b13fe16c2007c00f21b13dee804835920b53dde0c2819320dd3dc6373827f0d9902062d88783010248647b88a5b079a16c43c187d70b923ddc6e9986c9dff17245174e979dd6281c74b81851dfd3dde2d887830fae071c0b185b308ce1724c364f718b621e0c04083cd0fae3db62e495f09daf0edc76b4df781ca37da7b4c18b031a3c8a7b3c6e705313d960c88efc9ec30a1c1f94f598296055c8134f57a09a407c38d90409c171c6c8c549199232382a445c88b2b8e0a5a7a5c359069e451a7a4d033203a0d2c8134f4586ea0cea79cc5c5145d20061f883ef01ea2b7a313c8011e7502062ed8715241214ac2d880810c4e27fc2e38f39079a288c1f7956d20ea458c8bf837507063ac45898b111aae2c5279cc5c7241202043138eb52eea02f401383cd07de071c0b781448103189c38a85fb0b62482429589ff079a1714ab6918722e241f48d8838301013cd68b8907d031e3cea798c7ad145d3cb619d81329e5742d4793d171031241f203ec0f500f93c7e0c481851fd13c4e01382db01a53c3e78c8f3f0e363cca786c07b00ee16e2781cf031fad189e3138f078bb616c2781d0070e363fea313cf030c4d3c161f18d349e0717cc2e74e3d82963cec71e8fa29cd7090ca7346278c4e1e0c3dd8894945f46c489c871b2381225676483668a5711ac29546278c4e176c4ff85c70e2a14847728a232361189e1f385db0b8a2b3423787830faa1c1c0d881af13921c544ff85212432161c1f287b1013a08bc313853f051a28bc44a90d51cd63fda780c0ef00f93bfe7eb871b200d3bbe8568ffb030a41da776ceef211d243e48790b49dcb400c85a818520f93a5e5038eeb030a3fea340c6810121189e38a852103560f9c74b8eed145e14fe313853f1dca448a77bd91d151d3bbe7eb818520c53bb67fb8f31031641d2775d22d211d3ba681e9149069e441275cc6eb0dde2ce275aceb51d723c840c3906a9d73062475c4abba4522aec19f4ee7808e40da253c6b30d86129a257c6b30d8612ba746ce8d2139361e13988811b0d3b9615690e0823b1d7c3ae811c9dc72bbc19e44e1abc2138276dc27300653b5e19e83390ebe0a3a76ac75f335d3b160c88a229bf7011c6fd4ec38096011c8084d5d811202142db4279851209e2487d3d91f6e061c77746d982de0df2008c90f00221b6477b8fb09ab34edc6af953f1ab206146ae4eb9832a3bea75ad0991e0e063c82940b7816e4962758cb0307522c5a756cb1d07522c2a750cd671c09189e313853e90c7091c0ab88629d3f092c55d4e9b84f60a2c3664e979446395274ac3cd03953a4eb1480bc9d1f3f940c290689d1b422438d90969d0f1ac4cb14e859d0e3a147e14e87b0fa06540c98eee9d0b5f447834e278e2a3a1270ece1d1c4d288e38a8a23144a13bc5904e85adc651c2221c461088539eebbb81ce9a93184c30a8d4897071bb49e0489597062dec44a8b7c9ce7408489e835921d10a3e14797be8d6f1adcc644e6d82c65dda735c31922913986369967b2c7936360a88d8c9cbf012c02480451ec938ee01b803b006a3bb2071d7972b9a38ea070c0e301c137ee0258dfa9c4f389c7d4814d1f753976119822f1b51038e07280e281c3038c07480e11e091a4e22586929cab39548a1902f069e43ea72ace5520460d2c80d4e55869a0d648754a5b8bc65bd2220c0990881047608e8a5a9ca3187c9cf4e358076039c71a4e4f81ca039c897491981ca2462705ce0b1231392607380d91ef5391e07295b49c3b054470e4e0b81d2382a053d797006207ec0534e3d812a4964b5c882c9c7718843b14e39847e091c8634e3588a2399a716c0471c5938ce028824b012138b60228f48825700dc0954bc197824f6a713c15302a205248074a85809a2a12108c21106e20ce2710ce21236a113c8d14e2188b2112c8d540e381c6037c0738f1281c73bfc071908a974b2e947ab80d71dfd38760ab814b1f55386602680eb01212466acd89191ee12e9606f80d91dad155629987810aa92e7e23785b8945f1c545cf8a2f1749382e06d8f589bff009c0a24dfd82a207626fdc0451e9537de06d80e11da937a60b097768883030c3ff84409bcf0694bf640b5809602d26f1c0f70a553786372876523e5377e483957d2b9d376e01d94729baf154c5434dd382da5e2a321c3710c85372e35986c30955202625a975510121c5a194c09d06521d8a15bc2b7210d371e6e39115047a43226e3c23f0486430a6d4cda91b8e091411b90f09b8f36a486f823b223136a611c8247048643926d3d0f3046e446a6d2c1fb056d36660ec936f01811056af784149b2f30ec237948a9b27092c1144d8997de30841df8b7c9b0f53c40194d81a4023402487c011032a243a5d4ccc71996660c5d44cf58f1a1602625d53718950f3e1e2827285c34a049558227079e0b848e646d9831a063c77140119e0233d2005d25b0a86002c00886d8891346c479d848923391f563ea81b10fad35d67bc84b5225535b6a7a8b74917f163c45f931091230484598429586060a5458f877b017e0bdc3518b1288172c9c4564295879a35b45728303017e0c1414a8707115a08c4a7142958eaa1f5a05fc303077202fc14a8ae50782102c58f4839843e6702205c7552e962c44c7a9343162a25744564295817e0c0c6ba8b15052a2c5c3aa8bdd0815) (ReplayFast.packedGroup 6 0x201e3a88f6c8ff305fc7cc471985fa26c2056c0ad0305017e3c7805e8deb1b4cc2a44b1829212c2375c0f31f791afe1218e3884230edc108459b88ca216223ec47d32b90f5638183d4890312044f341098e8204222bcc785156101ce23580728adb177c2bc400980720022276c6df18b5132e37a86be894b1bac7d242cb8f1a321a163c817120d082670591808037061c6b7400f801e2a64007816f058e003c00d804d0b52201407887ad1dfd006e00783e50036003c0b7820900363cc4007401b801e05bc38a846b059603dc7aa8de3092a57d452989e70bbe006c05195d7051a09fc10183d70843073cc2d811300650b2e007816f08d616ec3d587a500360b2c210804f036a158c804990f230e3b2c7648a4888430f5c0e742cb836e38f200dc3d720d1003e007816900360b1ec0485bb08d628ba00dc719001f003c00d88070036003c817854f1dca42d4801907d145e0b2c7d58105301207640b1882b3392412200dc2c700361c542358de3092a29b4afa42c7801e006c8178715058e201c3fc42c788d657d42dd816d0949003e00d87150b5216ac3c3800f01e60f6c27681af034e166c70c977508420a4413f84cb1dfe58acc368a67058e5bd2265cd5d099613143ac858489db003c00d83db01e616ac2d484ed1dfe299c8a991870696443a276c00f00360f6c81785ab0b521e3c38a8f551bc6357425084b30bbe2bc40e8974f0ada08ccbf684f72476017c44a900322a644e47d191a710ca4672007c01b205e373427685a90b56386477290b5145e400c8a982cb1f56095400781d889db40bc6e68ee5123242d4807882b0ffe01548d8900322a644e47d588cd006e090c27694e69b9b16a400d87151bc61254afa87f914db13447658ec91ee11fe600d902f0ff1233683e959d1f451fe614687f92169225602580451f2921960a980db11991fe67b98ee5201e400c0079152894b177c81e81c885970394073912c80371294165801b02d23ce4c0487198f0e14ae7658894895f012c77344a58596006c0b4854f094a119cb6085bb0f0e12ba165c01b205e1c5423582cb2fce14ac29080f10bbe5c3c0e444f78d7a1b1c27242cb803611ac0b4854f0b761e1c16584af8f1e05a4b87958502620c3c0808e4d06ce3734731814d027a090c432836e8863657c3e242cbb02e12ba151c1af237d0826c048a2e803740fc3fc902f0546006c7d4980902da3b1200dc4a508ce16ec0b68163121e082485a91b122a644e479d907d209213dc121801a85471fe481790230b5616a415187f9205e129416581ad035e069c2108a6c85970a8c1f981c5237d0a8e3fc902f0596408c24284a50546119c14e42cb8ff240bc81187f9145e57c48178485054616a4b0485ab0b0e0f6c0f482cb14ce14fc517865b236244e47d386270e3210c457646898eca1a243d85023a3623e9c51147f9a05e40fc3fc44218f0e40943d88689084240e23fcc71520ea408c290848505472e9483e90b52006454c79d979d0ff20a8a83ac46b20db03ec2945069838e15a40e6505b8e8a6442826ca67058d3fee8028ffb22a940be8df81a5205d40fe2ef91bea07b177c0a0856d140216ea81cc0590b0940de1fd8a1f24f140be0de83f2900f05b4c048efe85ab036c062880705a910d679d90031f46412421a89069c7b2e9471e50258f0e1d2c8e485849c7b643c71e90b4a04703c498d50218bbe137280dc5670ade073a524c763017e2922808c7bd2a7140263de9008a01f37f40ec81571fb540261ca85510ec53ff623787a10b6d3fee18c90da9ff3454c824834d230d3fde3a8874f1ee13fce8d995eb22753fc68259155069a4622313c6271f453dce06c80e51ee528fe51f8ff1077632627f8ca3f17d123fe94388ff1a453fa690581ca9927187c30e86c30d76324a316c62d03c13f8e35886b9058d3d463698f509fbf447c8b9871b22c93f760ab814b20493f6636999229f97571c118830506753f267f38fdb062a3f2a7e2c6ed0ef658b43904f5196c62bb458b8d91160539367268e4b06cd3d06440883302653b667a08ed903163d427e1c02903fe3be27dfd0b51e76061c83e4fbdadb658427ddc0a3021a060a7dbc37507e93e7e1e683f29abb11ac30295f4965303740748f7881033e7c04094290b6235741e685d703da64840b18b28890f121c84f4f65879a5dca74cce991dd527369d689cd1eca3ee26fbcef503223eba5d2cdf717493ece904931a9de706540c98ef29c7b38f48244fb182a2052c7d74fab82a2055c7f04fa98e2a148479c4fa7a0fa400c0c58f3a9d8b1c542908ec49f3f0204a5b480184ae1b62040c8012ede02027cecaef06813cfe0de83f09e0f3cfc85c8191200d20064008f069d333c3c0c88f029003176c4004e3580da399c71a84491d313e6e0b785b29003200438a920913fe4c6a7c8c0d901be3b727b6c74912961ec2400cf6d10021eb404081bd034a3d867b083ee8a7b610c29e4f6d8f0602040de87d71eda172c7c84f1983223c627ccc181061200ca7c8c783010206f40d285e30fae57c4762480181023e440de87830fae3e647b68dd10b923bfcc36828708ce20027ccc0811f324824adc4f998bc63e442e28ec49e6742b479981911ff53b1685a8f3b23623b148014f91834a02027c6d0931f0f40541a790868103176c0404f7fa77214c49f840818102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12cc21a84851c7a3a143134e3d8bca10d40de91ad099a0fc413d8ecb2bbd10d68d68e3d0bca12cc0dd88a7237241248d38553086938f666e91ac9493154c5244e3b82b2052c82140b781be02da006d0b523723e8c82491a702b203640ec8553001a20c271ccd0d1636319c5ba4a1594462852280c5070a0220126e4d171216a065479d4d6da16a064c8014a81950223c26a6d57716ad34669e883ab17f13436a698b0907522c6a66ec0f72b7132f61778fb698fb4f44586440788ca117c2034c33ae66028cb6f4c238a6614c46784bc38dda4a721a4c34919f6163c2c48d1884bb3f7412e901284c30984859451b8a36145404847ef84821fba5cbc267006509868d785e9236d083e1078260888303642204b61b0ee06f4a574ac18db63642540d9c51a2d29e637092d694d7223c5bb4a65a9ea048468b4a5f8d8a1d7c2a8929e945728ac47846b58d6a12a4c4d4a2b9ada2c6a514d07f1e7a062c8024a2586866054914462dabbe1cc216cc2d901ca18b23eecfed20e2062c792445585de0f2422a83c90fb928565128b2a93ab1e3450a49099a8253d464048aba9ea2c5a454cf47054e3f3a42bc6ff10ad223e4248b4c90e30f140e548578d4e6852424c121163d20a635d86b327fe1caa412c70130951f7613299c30e0a413239cc44b08a24632353c46f08d61cca337c3c10eee64ca000c449096a0002021c0430b923b22322c53127dd15368d39627221d010e2a682ef0085153602185ab0b52003c2a68a6b151d153602183a507ce0f642d585a90a9a05cc77b4625b0b62a3a2a6c53123dd115638280c92a85109636f992c861b4f0c36b9a1d12590b5e02781c883ef4adc3e14043b21a0ecc021419985520b5a021c3b703ee16a43c38199061a109437093a90b9e26641b3800f00861ccc961872d0e062a045389719010e035407882970686085c71d8031087e397c89c919d200647047d190b5221e091422a81512d750c364cc876526c2529c7289884808706640fb85cf00861e1c4cc83670b56003c34184250f5a1b849d483a50f8644e48ce900322a624b402f815304864cc4633865b13d222b46b599df109203544ea41f78332010c0fb83b70b560e9418687333386139c2a685871c71164e57f8b13168e21c4574454d982631945dc87f71b210c3636f93a9274a1a0c4128a2b14be164c53241f7876e066436f93a9274a010c4cc85ab0b520e9432287333386146c0fb83e506f20f5c402976d00460c348d4985a83ef1a9c3c385870f621d942738e3913ba15340fb8bd1175a1b5cd0c41f784be07dc61182fd31d907de09181f68a9b22b45f88c7d1726048c17c821f278624b44959331114a214c484854d0c4a19ba353c5ab0b521a9c1b18379100a5adc4f4886b12e51a9e3c387b118ce01a2322c1990dbe4ea49d280430b560e94341882513d21914344c88f0f8519164b0896f12e6164e37c86d70d4d10761df99f3267224fc3bd995480870ecc1db8787033226641b383a50086173c322841d0d061eb42c98d0d18de29e460b93c3133e0bec49283f3240a0ee41e499f31785107637085a90e664b0c3968703150229c4b8c8087121e0a5c239841d26c2581c10b45938b0e164c37093a90b5616a432d87ad0d1207a41f983b907921c64cc9992911ca30e44228b888d131a0c346865b1ad62b043ee8a288b2731445fc8593024624ac452854d0812103c45540438b0e0e942d485ab033219143708787008631bc53c8c17104a1ccc9bc851b1786201404886891b923432021d3a50dc21e1c39c8829104a1ccc9bc851b100a0244344871910ae30cc5c486d704be010a42bc857172e2ed242bc123077607da414ca4d172e278a39cd3a517f22e5c63046458dc216ac2d48b4d163e2c3439c8645165d209637086831ad6146c05d984d09521b04ba182968e734ea45b886150db61f0449287390e5a4de43818af7330e2cfa39cc65b0d061f745b54645930a1e1c322873326f2146c57b880501221a246e48b6a8c8b26143418d6b16d6146c36b92fb07172a8c57b41998766066432283b70715191600783a50b0e345c65e8b750db61f044958925114a4b94c4e8531192e151c1d892f483330ecc1db81990717003c1d295850716319c635438b98ce2fd458d81230b92400a0fbc1f70a624d520ccc3b3001e2dd43c38c9702ee0edc5ba8d17074a4bd461e838b03a60bec0cc8825105248144988b608abb1a84a3a438b85f60e942c3838b0aba0fcc1b187ab2ae6417c42b86d7115235342a68409317115761eb8e3d19ba1ec21c5c2fb0cb61e9c3d683f30772664c4728e3d0d421a6c36b838b1a9a481431c855d0792471439c8be7043e191271ec3b9304e0f245f34e39b32a17aa556cad315592ac65588fe08323064485b4c2d809a3c0240dcfa3209241f440d90b48cab19546164e0b8da6413a6f1c34d1fc1003e00783e307b2165c2b48dcd8b923fe2557caaf2759064680281911e7936a636997d72c79369e8cd82a505523dba6aec44b14911ad635a86c70955321e59f8b3d29ea2c42007c5c9001d2abe557907e98b7090c6d34ab183223c72536cf191fad2026853880921552926483800d1039279e12082471b520d0c85f400180aa4dac00087e11006220c06187171f2526c67fa81911e5d23360099126912b052c0ec4865820e5b6242cd4d11f95) (ReplayFast.packedGroup 6 0x18fc72f438d876e3c6471d8e971dca2a4455740cf819606e4067839d071a0fd40b78379241216cc61d8a00871b032c1e2817307720e941db82899dba0a24369873b324a1c62144cedd0da609e63e28925238e48141c68c8530163202067cfb3019e05bc06583c5073a0fd41d28ff31db9033e06583c50792033c1eb83751cc60a22067c0cb078a0f241ce8279019e0fd2197ca071dd6061c78740cf819e0edcac2427984f2032c1e283c9073a06e41fa83a512320edcb508e1d065e18e43c29209139216cc61d844708ce37ec329865724c2566435f936b105e07847758edc865f387448c8e5d088620846fd8f031dd600dc0f08e2126190a267ef8f1884f3032c1e283c9073a06d4b5783f5019f0ee41d283b71c763a5c68e8d4117aa309c6408cdb23c656a2065c0cb05de033c3d680cb04f20e740b18f6102d20fbc144996707660edc71d89dd1e510a261ce88b284f3033c1ce80cb08de1e843d38c2d01a339ec0e640cf81960bbc4cd80cb073a616c067846b01fa57ec402847b01a2058c0b481cf32ce134413c828914be4a32144c9dd1926393419c875b1da909e678282790e8e1d3c3d840d1819e11ac065839d0c49033e4cd80cb073a616c144816f0f4a1eac1ba8d3307c630b406880cf065e253644082732a9a298c77b8032865f277464942898512479c7368ff08513266c065839d30b60a240b181690396659c4ee832f1926393419c863f0eb604641828283050a09dc55b894d15490cbe4ee8287076e3ca471d42899336032c1ce828903960734b5780d115da0fba144c99b01960e74c2d8e6d065e073ccb389dd0b6656fc23382891926393477187611781324e731915a85130a1c1db82891c7664046e14aed850e0edc5768e3a9337032c1ce899b039607340b1814501de3c4a576c5c9121d266e065839d1cda22ce16d8ebc81970e7406586c78f5a0fca065c39d15da05bc3d287ab06f234cc00b88b30196324c61d899b0396587c35e86c709b5266e06780d107e20ecc4cd4dc3aeea173c9ee4d33839a37a40e748b3873a161c39988b3039604e47f98d1d1a82336c3bc931128864c22459caed0e660dd40b98ff31a3a350466d8c270ef214cc93482f93256230c45988af1ad234e4a428d3295db0e741f949e796c62bb448d8b16933727740c18e8b2ba10e762d88dcf0f5a05b40f483df07d20de461d863b073a1a9c4cc8733336e4b0c6e18d15100a005c53c899a8c77279ca92439d9b9e0de41ba83e907be0f943d587ad159a37446e9846b0c76069477f839f073a361c3658ef69dff11ac7318eff1db918ee79882732f2e172431d8a2f21ae34ca798ce631fbe3b726e7ca31078a3cc2410cd1d1a822f5466d8821238927ee7328dcf069e27ea798ca3107c23cc43538acc9e633ac451883cd159a11bc77f8b5f29aa3b72797c2a9055a438a78bd0611e2e062c7ea4f2588de2b3278ccd4116be34746408bd50ef2475a780c09d067a1d543d84ef78ec24f6a518ca310b2d266e02882c513353b9e17783ec9d6311ac56649e78b0e02042f192f726863ac235fc6bf13ce432c11e91189dbb350468e8d0115c23202762c17719090826104912494631724762499b953e29f45538a311042266a762c1ab1ff13ac668e8cdb1a7238f63be8dcb8852356a681ccc10b2a335a665cd03335131b67c880d71eb92dfe177927e88c7118cba28a6693cf09144f34add80da10246e54a339996163c66044d389a628ca042c08d010a14a2550cc6d0b1e318a519cca10b2a32ca4e3caa120ad215651990b687ff11941ff4097812e026476e462f813239ba313ce8705261e44370927f0c5e0d0c0fd8ccf30b104960aa812489a7163c2c48caa801b3b2400691be886f09a4647428f82ee41aa049c667138d0036049800d23ce0a3c2f281c133b2277456e428f812600342f284b3051e41ac8b490991f06056406c81e126de5672147c00d018a0eac115cc7129463212062cb6329462d3a049c1bb036e00340de84bb01261ef41e78b61110206042f2803314c603141f882e9045208ac87b8359205508ae11583c11c7a2d8a115caed075a2dfa062c4b3230642848188f8b01b205640f0882b105e1ffc45c977d018a2154792917b09aa10dc74d82310a7d030e1e08a1a812700340de84bb13ba460c85090311f16456406c81591cc60784415882f0ffe22e442a917b0bca06f474484b309a61354bbe80c32c0e11cc79280930066189c147822a9cc73ac41d583ad17e12b7626781c509ae45fc8389183206245ec2a98adc9c170eac7054e5f969e2c5c5af8b5b0a661de417e946532f539460ac9044954b2d8c5528aed164e2d72726d1ed206d38f61d68c2a9c773d445af4e398752382a453c58916ad206e5a5858f1681142e71d81d8898738f48c1400da37e46b440d81c307de05842f288a709861334b5780fd001a3cac12b80410a1605144408027005e3b2c27382d1335e3e7471c86d322e23f1463e40bf817e0cf26a3c0d9062e351a453c81b03860fc240dd1bf001a206c0e385e5099e46b240dd1ad0bca229c0e284b3001a206c8dc90490aa6469a71ed04306b24422006c00d036e46fa006d1bf001a46b221ac3ab17320f0464b400d886a189c2f281bb037a229c25983ef2d3e0fc4ccd84471b920032313c1bd021a028c0c194af2d9d10d68df85e50376)) (q (ReplayFast.packedGroup 6 0x301c63d83ab1a5e18ec66c847902ee53a2603cc0718ee335460cc3ab03ed301e36988a1257231525f8c21508b92f6617e878115d92f560c490b6978b528c5e28c612d8a325a5e2c3ab05fa2f063c087c315db2494972892b0a6662524cac12119991aae29981770d5623a248ed423262110c66078ccd19da33bc369852f0246162c218430d8c260c32481ca8f07e5190e1d683ab17d903161db8d70814f1e143b294930cee117431c947b2902094c0534067818a281c0cd80670c8612dc5af86d3166a4a245a1464383362cd45a780c5162e190c4818b5d079a4efc1fd82fd0a664c44aa488c2920726cc0624643818a0f340cd8643169e03140338b5f0da62d7459a89032a26398cd0c8b4292071b4c37783fb33961994472927d26621f8c481891d0f821c7c4ca98b2940f178c7b2464392c603120cdca070336031457687550f062f041d2864307a652ea321c3a50e02398c1e6864305de2dfcb1c9a0b30950f56ad2932107a92f065e0819b00ce12da5e0c0c503362f042f18bc3879a23525e0c7c3124a4b945e0879f18e12f06972879f2622315a576c19b27da0312503c0c51366066a4dcd20525ca05dc315c62b31491e7e0bb89b90c2d066e0cd879f1b0127260ef8d008f3f066c1fd81df018a2bb41e98cf10fee14cc421968d1256330c46e98f919fe1e7cce0419b818a2bb41e987832ce2066c68e8d0119b64ee44618a071a7252bcc7182f9184d066e57680c503362f0436980c50f0659c41e980672446272432d981b0f5d2f060628a078e0e59ba4e4ca07183227244719474940f2f0446288c7266224bca3a8a06978314cc2de93110d520fac6034aed95da0fec0ef8c651a020eacb1e892525ca48140bb8c230b87170c35691ce8f3f63f4c5946178f82249497281770b8216fc35687410f3d14d630b853512192bb657680c500ce544a576ce630b921f0c4958aed18e22fc4299878105f23b1a576ce630f862bb41fd81df182605dc5e04aed818a398c91187c3124a4b9457681771846614a5e0c925240a4b9417c94f295db0bf40bb87c70f3e2f14356969c8f8f097c3e3486d85f221b2115c70930d5031611580c4955f0f2425d4aa58eaa1eca536c6ab0b850fae3c097d484570fac1158a6d336a30aa536c3eb1a4214cc3c082f932952986370826923ce0bbc1d98a610531298e23c9277262112de1e294af13a60bbc1d9954d07e20fb43aa81e52a2207f49f3837c87d708ac1f583c50f7a019c13486e12a9a479c17783b30ebe05cc3bd829914c25f7c25b990b126e4acc95144b78e0a4fa425b4a618b965bf4bc8800c90db1f3449c8937325e21b21f5c22b336a0fac68e8c19146f1bb436983ad25310fae1f598a71a010fae11583eb23cd18f636a863c940f3094b328c06940310a426549e785f61aaa474c17711d127265e288451a350e3617387672cca086432d8fe326f108ae11588b30719254e382895293370814be2495385be5dea484c90907f50e361d5838c9247248ccbf491f8fc61542459c3ab18cd22863bd86ed0f9621861d5886890af14bcaea463b924a58f2268d6810f850e7642b8730871b3b1469087c30a66592a033c0670b61032e0cb895280cf019c1e6863a80cf03142688d21071a032c1ce85870b92341429788b300ce32145b08c2b2b0a048c6d588a10a8d019e297886100cd22ce2978d4123ce32142a88861925622942a381231e560edc615406787564f0c69b806703f2081448f8c2a90431e0417e890c89a3032c26885e50b921c0c1c6839d0dc248244cc939b0b6605a44878f2b050e4e9464a961d1c09006e702801b1bc91eaeb818df88f4b3fac84f818520dd1346268838d073a17241e288330e77561477244d1819617941c684d08c4b172477244d18b920e74cec8f2b074a0edc78c86251cc61cec26887cb0ef231c239dc9370fc658f2363c1692b0a04c41db8027017a3ad235fc7552c3d18963769566844b0894b0b44d182ee1afa1c6c0c5019606f41ce85e5071a1c0c312438d819605cc1c68d411a0a5504463892f0aa2321436984d08aa30eacb1e438d871a032c6e8855102fe17242f2976f241206f40b9839d076609cc7428a632b724a3437487eb25290e362e480cb0bca5dbc0de839d02e6676435f83a51cc63a141ba838c8d7f0b6478c438d874a398cc74838c8c4b0bbc3638b7e89a351d45b08c2a87d705cc5e1438d874a398c1ba83ea85b31b4c97340cba96e032a144ca6120fd09e6536908e819f35b48b840cb81960bbc1ce80cb0d4e374490488050b66051c38a85c9226e454416c90b28197032c1e283c907720e7406783dd07b20a2413c80c5071a05a409883070b920cec1418eb484f3398c13c428987b20f741dc878f02e606e40da89e705125dbc19c828309a228dc78481931de11346187836e8513398c144438db1d200421b7d09f22823e247ac80d903c220bc430836f047208fc87c95c7219d033e1ce80cf0f5a0fd406583c507920ee41d283b704f33c6471d86d304f21f147628925238e602a13cc6d304f21f1439d8925238e4a1c5ec941f1909033e06583c507920ee41ce80cf071a13447db958489a318942e48f2b09a118967318e3b00223cac2e78edd0512127c74681851e3e3f4438d8fe4871b272490480cf01960f141e4839d074a172478c8a2f08d65ee41c644d196c6) (q (ReplayFast.packedGroup 6 0x1c0c370997905de1444bbd93a91a92084c63d8bcf196a12fc695421396fe1a340578999192a1b841778d191116179c2e584372272443c15082a50426235a2aec2f11a3267642ae8c7b18422f3c697825f0da60bec433455d85e2676468c86b70da658f449292e50aba05dc29985bd17f20fae35483ea8d6f325c5f386afa73a05dc90e455da5ca49a221bd50b174d0e46815913f069e43da1b7d21d118e0e44497855c85e309a43de80af0d5e0e9403f82f123ce05cc93488c7125e0dba178c70305e25f7c370986f086d1abe1d980610bce16fe2e4917086df0eb44218c3c80ff0eb46104061807e66d4053803f00ce0f142ec81ed30b601841b7807e80c30f142ec81ed30b60ecc1f783f100c20bb42d68ade80ff01fc307436f878a479c1d9818106de0fbc1f8894d15bd01fe281807e8aa317fc065450f8f02360a053c067007e029c2ed87e4886307b41e2840481875dd41a186b6814f029c01f806703da5472053c03f336a00fc03380c303da0f1420280a7184234bc1d686d30f822494972931519b1029e1e28533014e4c4446384312d8a30f2218d54d05ee1e0428740a7981e33b41d686d328ea24ac2188c0f0f020be4a7c8d6919d2029c67140c3807e019c0f683c50186154420281ed078a0ecc8f3954d07de05cc17b83631282230c4638853125e24f42df92d916f916fe1d694752ae61b4c67b4551878a07b42a8840519a915466028d7d1755030e95480c28a1f24bca3a869d0e85030e1e281ed080a1de429991e702e616fc463893d25fe030c5d84405876665aa193c4052ef101fe1e283b323ce52ec1f883ef03020c9c17680bd00fd0dbe1768be48197643cb508fbe818b427c791818720dd01fecdd80cb090d01ae79d9171032e400a01fc067007e280c01f807f0e0601ac033407f807e1abc0628c971a5e0eac0bb853300fe4e74cec8be6818b1abc033803f03da154463d878118de03149748b9d0de20dbc1d68bf90dce027450b86d3108624b449588f3114a23742878c990b1663bcb3a8c8c8b870edc5478fb686df1b4c3e0892b11ba214c452878106de32642c599472a1e49d4b3a8bf90812196ca948c8c86df1b4c3e0892b125a23cc3788a1706de143e1db850e818b31bc0f68c51018a0e941d68bf933b22e743788a170da6210c49688f30a1e3264bd08b81311a3232287cfb706ea0b4417482ed0e3e29d4ac440c598a231bc36987c1124a4b94062985102e661c21b7c8530a5e1e045fc87192aea35a4c718363191a18e445640c598de1b4c3e08c511256214c2978781018a3264bd08b81328e323432d863f17f103160f685d9018a05cc2e6860d0c163b9428786c6818b1e3c0f685c3061e0edc062837520de06e40da836e8b8731bc5fc97d5024637acb678db28aa30eac2e18551124a48149ce873e8f270584b0f473fb3b22f3a357c03f00ce1abc39f879333b22e623c9cc770f0207b42ec86fb078231ac2978a1b0f9a50dc49c8937189a229495987e30a0616f4307869f0b0e61843e0473f877a1dec17e83ab29b24842357c067007e22843578c6333120f045c892e930a2470c62246af83da1bb42ec835717aa4a7225fc25f0dee1aba1c7c92505f605dc902995084270eac299817700fe0e3a01fc067097e0e4c25f8067007e608c17399b10792084a39bd4f519ad084e1db87050dc20994ce995432eea678c14b403f80ce12fc01f82130e6e2e7463d8c61142e326498888c5266224741d681ed17f23594b1c86ff191a60d44564737a94631e43b7949d18c51ab6156953a84270eac10981770d5a2f3c66c8d3108f20c34693873728b21e4c65a47378e7a1cdc39f8a6c8f27145cacf8d2b0ee258e4610879319f51ab65e286ac90df30e417799ab2cc91ab62998177075633bc3b98bd927861f04671869f2c725a744f38c0e84270eac0fb94a312662eaa01fc067097e00fc3568c7b18c24c44463892f03da084c1d283ad197a2fe2109ca172786084c64646ad807e1ab462a8b910ef60f04c95853118c51ab601f877903da1ab429993113256231c1dc892f078221bc5ca93c3074a65aa437c98b04251f4637f867916fd1ab63bc8a05171a14cc1e087cd127624dc9339331256650442de8c410d5a145c01e88ad043e2114c2382ae807f0eac45987d119b205dc17e803f19f51f463e883ab02ee23a490e88c7125e4f0c9ce89af04262f7a3e8cbb502ee23bc0bb83ab10de4ce44638931241a3332357c6db0d5d1db64348d428d572654677463b812229a433e462b976a53d45d944bf80ce18ec25f862b18ee36f4421892d26621aac0ba8b908d5731e463b85db294a1aaa315cdbd0c561db40ba8bca8edb097c1dd85568c57176c0ba94a5148a176ca5281750da602041d581ed0c1e139c3b687c3125a249447992e5240a1c743328bc902ee0eec315476d979a1f4469446abb30622b225fc0670c76176c3558dbd02ea5294456876d02ea176ca528a45079a52944568aed08521b4c30a84bf3396238e4718842897f2e6c53184bf05564622576cc5f10722e323b6cc5d12ba2e62387c7650f5d1aae033863b075647445ee870f0eda2bb417e86ab18451f463e8886b05a20d8c7cf4c2385fa0eac5d8853307764842576c3ab0da61f0417e8aec980f07dc6694bc5875624722e1c3ab0a6605dcb1e807f124a4b942e1463b978a) (ReplayFast.packedGroup 6 0x2494972894102e633f404d878927da0e3a04dc479075a1bbc3698d1309de0e04a09964d124e24b44928e611b521cf43a081d703aa225c47992e5048a23e425e894124e6026c06082c910061e5454695e280bf084c053807f079a030c1ab983726861ba402f92f7074f53b449292e5128233f40b9838fa3ce31da02fc78f075a1b4c2778381124e36a402581d305a20e3c02f83f0871f0eb437786d309de504c9448da91cc2249c22d824503ae0754ab14357875a0f349a18cd305f21dfc4658cc0868b179c2e58521235909be88398032205030e06183a729d9030e03f8213075a029ca76892b124a237497280c304de0d143cf843718bd0d1697b879f18b90bde32d8427119222b2137c6d329da2494972853307d64c3a061d4ed124a4b9497e926880ff084c03f80c3180a30841378c1917dd09be03f82130186301461086f9138a0bdc60e91e7091a05cc1378c1e85ef01fc10980c3180a493461040c3a946084c053807f01860d141ab8c3f0ee6163ca098c3d0dbe0bdc68c8bf90f8624ac492892f11ba48143f3838f273a2e2217bcc3f0ee60f141d387bf2a9a1a7417b853328ba4c421d3c92525ca4c421abc0a7068a0d5c61e86df074e2fe4ca7892f0fce24b49988c1723ea139cb4d886e874f0d5c61e89e309190d5e6ab8c16868b121460789b713761de41a28c0b06ae30342c7949f0bd617b4388891723a624521abc55917da190c3444345b2f60d5c49b83a50c864acc1e2931f2b05030e10980a700fe030c1a2842d280a24ec49b893d111a1f8c3f3842518021db442383ab17fe0e9c5f5442d9806640c61f4345981e26dc4dd8bfb181a1de436d94270b1e555c4958925293e17ac2f688af11ba471c27a84f103aa1c8c3cd9323048e1f841a2834d110614d4216855a8187528c06144258db61342061cc030db6157423a89e3015e10944cc848d01860bbc3708d1917f22e249d487c504be64fc61c44259806157405384e90bce1794212455da946303a2acc9bd091913468fe955d032a47e21c7c5eb0f2e139c32d9a0484df11e4625407f842601fc1c7826f09a253b449291c70ab21cdc62a44d1a9da24949728c7b19fa3362137c0a729da24948e384d10aba156499183c5145a335c6698a5f0ede65fc3e58cd50df61b7c5d5987b04de2104173961908fd157605384d1075a07dc05383a7193a179c66a85210b9619d2268ccd929da13446978d311256214c1d682f906d20c7410289d289a3179c1a4941288ab0b9c1e483f303ca11521c7d4a3071d0e9e1e2840486df196c37a407f80fe0e9c1b7821329da24948e384d10ab31be494a44d1875a319c62a436fa94601fe1d382131a3201fc63d8cd905f605dc1b78cfc871b0f241c643af88123782061c2ef07921c149a499d330665dec06143a784260ebca5180a70bce0eb42f281f7014e0eb4a768925238e4c8c60385e725be0e9c66a440584d20ecc20295832f22323a246c3c504d20ecc20282ef096e323c1f681e50d4e0de4ba744258a42172c8d743af842601fc66c847929da2494972931280ff01fc10994ed12562494972931119d20be4afb407f8426029c1c7807f19b20ebc3e88d2e875f53b449292e5125a23cc54a8a970f1e1bbc36984ef1cc2504c390892708b609140eb81d5261622ec9dc859c874f00f496e438f842653b449292e52622029ca76892b114a55fc6664387a9a62fd45c282d9b01e4e7216ac5332a4d084e5038212859b163ccfb421385aa0b64381821333b20b346aa838f29460e1c1d3876f075e05dca8243a798f22f3417d83bf29ad0e3e52f92cc859b676403085e7059a528c1c3838f0ede0ebc1d389a302ee15645d143af891a2e42166d1e7076630cc166438f98f232cc5608bcc85ab02bc16c821300c2179c17799d9059a346416a84250cb60ebc6108c7b179e0e3ca7643af9a3213441d78c3e89a3346426882fb1781134664c83af8ee6163c26842d580c2179c05782cd1a32676416a8c21196a31ec5e786db05f61f1a16ac0610bce02bc1668d1933b20bbc16a950b18050b56030870329da24ac49788dd0fce0b542c787230cb654ca16accbf05aa3262166c7030f7a09a49668a610766323c1668c94870f2fbc5be8d8902ee0ebc34242d98aba084c2de99d929460e1c16c8923183d0b6649182d88b7b16f42ae46b78da6185a25fc58f13c10e1e4788c1d0ede0e1a21bc58f12910e1e63b89a317950b664788c791c722f3216ac2fb074e0e1c5f4421385aa65e410984bf05b10bc688b90c506323f5216cd9d905b230745e583ad29da1bec43489252606230490286730772328c17842d9b3b20b6451b843685b3479c0b982d8897f084c16a806133b21adccec86e70f7a09a48f3923b02e612fa35bc6b70d8e0eb41d58b788d8f0d5c5c28acb177d1ade3bc86fb0f9624dc3f186b71086534a35bc7790df64c0a354c7e30f85123637d8ad085ab018424685e70b961c0c25986e133b261341778b7f27364ea4346822f237e44e488797e1046e3e8c15382d4842f0f3c10b4687a22245541a7904a891b084c03086870d5212346868cb118ee05dc2ac448d908624b4492892f111a4b943f387d3091a3112354d4a304251a1e10985bda3ce05cc3bd9504897f226494e443797de382c5be42f19796362c63b42a18eca1a1ca33421385e20184cec8d190aba)))) (q (q (ReplayFast.packedGroup 6 0x10de82b88091eb90e1e24f85cc8143017c042811107ea0a241c395851c3a14142e68437039201344e6827f3302028426c811d092e36dc6f781851c1d14160e4890f0c1a66042819774886f416c2d385a30392179c4e68ee51dda0a3414899812eea38642ff8323096654ac24284a304665a9c777868f01d21a4c74b84fd11363b0a1c3c05f07e60f240428111039215f4305860f0b9a127c409878d068b04fc4e642978f1a204a12ec437070d04462cb808587e602140de805f0baa1892042c3f3038a070c02f85df0baa0fd4144854f02220a5c3c78787008617243d987650b021edc09b813504ba1d1c3a48059116a0214ae487c70ab224648d68ee91b8e1414228845723310a5e02f83f3037a17541e283f5074a0f24144990d052e56141a285c91f7d0d161a2808b026d0d4e3898ff6868b177c1a280bb04fe175408881c306a648c431dc5c9235904463a587590ea61d740884353868a33d42c08713045e1d3c3a8849710050a2614483530c76067c313476d80a607a40f28a4b068e117c399462b8c562e3239dcda7224a439c1568f788e6f1db48a8463b86a63fc41a98289034a189e17783f288ab1e1cbe98580800340ec81a8f4f000241021a9c2ef07920a241e2845506a511a62d293e088ab1b84b03867c86a70a240da81bd0d0d0a26177828906a606bc23491be86a7189c1f6805f05120794c86863b08aa1cdc9a487dd23ce0a341a9473785120794313863b08aa11a438a873688ab1b8439d937925f611b422a47378e6e3c6a3fcc08f0a451f761448627035611a47fc473b826600b433ec67d045118ee31384690e7618ec0e8920b14e51f1635c93908e77017c31383ed321a18ec0e8920b23ce0a3416283528c770a2423481ab1005189e14483db0c76189c23487c5051118ee1e4828907b611a431d95b32b8e1f1231dc73b07920a241ed846903d2079436f85150f8a0144ae3863b1f8608c23e2c1a910051cee1e4828907b606a423481e90e661b1c4014353a3123fec1a9446985120b8e0f685c8852f27743fc4289851211a48df4289852e56142348288852f11a41f9805f052e013c17185c913de1732171c46905c60fcc02f846907ea0f1414b920b0772273402f83a5321a395c42a87f8852f1b841e481c90afa172430793ab0536204cb7a802904d61e3494986ff2d560a5a234c7dd0e760fcc1e4884108d25f2c513446987e60f2442095c70fba07140e1805f0bbe17541fa83a5078a0ee438a990d0a9e1fe437091ad10ce11a43e2888b0cfb19f411848679b8e09743e3886700aa46e48ce913908a65b52433d08d1c5a404c85790a51eb6414c083808308a6036ca1748418fba0fcc0e18803a092443c1a791528ff30fec3e18925238e26e4ab28c848fbb017c2ea85c8871f03d41c747db9db6060a3e9ce73069a0d2c80c47c7807600e4868438f871e61ba3e2c1ff31e51e5632694ca8edb411c1a7910c8ed340040cb8f36833344fc88e8f831e42090c0cc4745a8f262a41184743849a1772052c0f701491cfe3c3813e8e6f1f7478a8ed9048618bc73780951df51c6611b862e82f305e48b546c7a8f2571c7e14045808a1b1a388c57d0afe1e3421f46b595ba404435a46c7855250ea355d20b00211a1690596cf03911a063a2874b0afd19fe89f8fdb031a41922dec2650b7a0a5a33ac7f92a9914160f0882f1d4a14149b5456b8ad64e8231ec1432f4a158c804989e8ab34214809834f212100d63ca98e6800700dc01a8003027a3b7a231c4630c9a1f6a25fc4bf0ab116f6aa192610589021e118822f0052021c06944e1909a138202dc8b900b516763558c608abb16ac2d480908ab719fc34045599d1e425a293cd671bf11346268954c89eb01e403b837c89e307ec7e144d183fa60f225fc4bf0312064c7da44bfa0a206347e0443791e210b4a76892b124a214c9029953328e31aa216cb9902422efa212c3fb03be2ee209fc137026a561409f43eb88ae167a1d3c45f0a510e3e13d8496871b059492a436f8e0a61721abc5e522e90b3693e869f1af1084e3bd852683af10a468841d5a9ea310a060c4ef33ad029e38387890c7901fe2c48a3280bf084c053807f00be030460283cd03aa306c0eb8c1f059230749f68755059a1f0c1d5954d17dd0b3649292e5128233f40b991e717dd0b263328843251e1bd20ebd2f7183a1b4c9448c1083ab1e249f68c1d0702210c213892d119223cc1b740c180be01fc10980a70182075498888c51186231c44b9331115e24bc0eb82c9059a0d5c2c785e713c10d5e61b838d1b822e1a166c8f110ba30d2164c4790dde13bc45f84b9085230da0ebd22325ee210c5c28dc1186907561e687070f1234b4c1b93ed08f20754478946d1829075698888c7125e231430e86d309de58f431e9631117e0e946008bf704e622046844179a2ca17a484d40c18426029c02f807f0bce030460592f7097e3032061c7232d0a245c34f9a028183029c0608c090bce0204061922316f63024513821f0b92443a061c2cd181903061e687070f1260dc9f68c0d18161dcc2c786d30a66210cb42892b0cb622bc0bc409b92da4ee202fc07f0426030c1ab80a700be026c1d694ed1256249442988dd25ca2504a048cfd02e61d0406081d5074e4fb43a2876923ce0da4c0f944f063a196c4cd8c7283ab479c63c40c1a9da) (q (ReplayFast.packedGroup 6 0x41e216bc029003e009c1358d4a822343fc7a5903281ff1e9407f81111f8d0a6e046808f06f907f63a6857303f909e6232852284cf127c290425d91e255844e441cd893e29c20d9c24f33e1066639996030e61031623480c4827f48fc21f411783324562042c0b908f6125c26f826700a600ca000c505010a0002065cd87030200ca02fc76f2cb21e6a000c05f0a0a000439f813f0b4a010c067800100be04fc2d285c88003000406580e126b6045c0d98ee4822f0004282813f065e032c070860d26b605bc00b824d039a6662070c117027e0004400832f0bfe4d6c2f3816f2b7a0df411985cd090a3a6407082791e0e3ccc22c84ff2796227208bc13f00be0004400832f0bfe032c9ad85a30bce64340b7858706c6153c16b8e192eea096c12984850946045c1f883a50766097474b8eeb1e0606cc0a88581103e206440b883d10f620ac0f080e501ce393c46690c084bb23c4540876f2b29045e00080cb00be04fc400832f0b4605bc70c825b05ae4d6c0dc83c507ae0d12065c13f022e032c08b855902e6000409f816f00be14141be825310020cbc2d199b314a656f427a935b0bfe1ccc74c829b07e2073c80d8ec1058a0e942b1825d03020e5c80483950b9a1dac101847d0841045e000813f02de017c282837d04a6200419795bd09ea4d6c08b860d0aa2337424e98bf0ed60d4c0e6c3d7019d045e09f805f00021414400832f0bfe07340b784f5336656f41be852504a662fc3b5811706a70fc431e81ce822f000409f816f06fa094c02f850510020cbc2ff95bd0b4666cc52981cd02e6179c1e283d7036a11cc42684e129fe10fc48c800126b6141402f854f1f42045c3218fb106a50736000813f0a0a20049ad81cd2b7a0f141eb8733068b3a5ca6987a4865f000409f816f29ca0df209fc0010a0a0e1c09f923503210a6e1eb8296827f017c1c385050536273490599bd027d0a6e1c3805f0a0a0a6c3c3834485370e1c4e683870ab2017cc8685050002482ca208167039615f4438802706fa0f741e4825b05360cbc3998855121115662828001039a07241eb86aa870f14142ac860f070e182a2acc5050b2d15460e683d71e5502d611d80b48a0b14140dd81b7037a0694000923500be17542e480cf07c60eccb0387433331141602f80010aa217541f285050009154602f85d50c4a14169ad8000868b0d1402f44d986b243ca234c469335a415a234c189032a3bf2231cacf073510de21b8463050e4502231cab1212510de84981931fc104fe2ea813e86a7427c890902d256a65da16bd77533624e94b7a4291afd60a5a13fc7d31ce640a41a790f482e3244c52587b681ff3ddc0c6905680030a440f680ff0002017c13f96cf05ae0f64143985b321e05c42d185a7151d05c6b67817103da0f64c2d860f1206144c2e642d783da0fbc06783c5052e03d4bf582e92cc6183c2d189ca852f0b1c243427f852207b407f8001052e0f647f4827e852f0a440f680ff0002017c1f783c9027e273477283872cc6183c17485a31c320b5c547413fa41604dc3429585027e598c14b857c858f3bcc78581971f8d0a4607f859685133e446368f0a84ff0a1c4e6413d94fe072a088c1891f7103fe02f85d5000203fc1f381a52dd2001207fc05f0baa00042e490b501fe0fbc08896cf1ec2643a088c2871f7d03fe1ec81bd1e4d02861468a28800b172401a400180020014042c1ed0b2d00d6801907d031a45c2002c001036206ac0f68dcc800718cc2de400187e60a2402f854f010a04442f380a1036a06e423496cf1c3a00045d280050afa09e407f81e11056205c00180551bee241c7f08fff069e090c01a8fcf08c6401a07fc05f0a9e0a2408885e707e602840da81b9010a11a4b678001000a15f413c8ba51c3a19ec71690b11f1a424c2318243006a42e2002c0050002154408840058222021430783f3014206e400080ff00be598c0028c3b04662e940da82892d9e387423481730bce0f141fa83a50792153c13c825d09b221fc74c81e11bee118c41582c711510016042811100be183c2d183f3014206e400080ff2cc62e940da82892d9e387423481730bce0fd41d283c9078a153c13c8fa1022e3ccc12e81e113623a64418844b14ce316c002400187e602840da805f0512021408896cf0bce0f141fa83c9321a153c13f829100025fac66e8503092a144c239989f020214ec1a98585087e387489c843701ca07844158817027a412221bcf8d1c1e493a1a9c78d06a500061f983c507ea02840da808502225b3c70e81b90bce183c3068919086e078441588170002017cb31828d0a9e015428285590b99160678189071ead15662f3854f094602ec191989f18760404119813d14f640d42289040800304441f980a10372179c48c81b500be0214b678e1d078a0fd4146843703c220ac40b860d0c1e168cb3185cd0a9e128c05d8323200a272c4838233000114167eb8907203d10de042811100be0fcc05081b505125b3c23481b902e60fd41d283c9078a153c21b84d99f1a09742318eea886f246408bd0ad1f8e42ac7ae90151f423572050c111010a0fcc1fa805f01421cfc08b84688143044404283f307ea017c050920b022f06fc0a08143009e179c2a789cd1dca3bb414683870c1e3bbc08b85a30b9a015425180bb0646024411984371f5629ec22584512325) (ReplayFast.packedGroup 6 0x54e73482391c7d002e0a9823500161d7c1a9833b05061b146478d3486a708d40058d3502a65c5ca8a42eb80da102430d861d0fbe2ab2005c00b094e3b2411a862102a61d7c175834105061874b5886b30e92002c12b87ad02de006c03684090ea21b0c1d1968f095601cc61d835287470e8c2e743538c3a2b4c4b942eb80161eb40a982352e2e006c03684090ebe186c1ee954d1d021f7c582423582a60fd41ba81532dba08d210dc7510d76186c359861d0e921cc433d87b0831755140c5415382a63b220c5c06d0c362d245b3840f1655054e00580430ea21d240a9816915320e8c0c540438b4a010a0c5c5b308de1ec20a9c00b02a617fc2e4415388921d443a487b100161124237815300da102436186b3050e12ac0c5806d08121b0c35982870956172a0c5cd350016006c036861b0b5e0d4c5344153801611240a986bb0c361acc30e82eb04aa1cc49a0415388de1aec3598731031600544a5821b0892353c005801b0c3a187c2f385a50be63244718806d0076381c7328daf02a638d2224c3a30c3a187c005804319221eb4071801b00da102430d8e1b15a61f7c5b243a380160cae2f98ece81c701b420487510eba1d5c30d874904a60cac071400b9d92002c2e44015802a38040748df48017002ca16436d80da00ec71187ed2f8e20dc70f8e372ff63aea005c00b06f6139c00d87510c361acc30e87490f5e297432d87fb04b651449d5851717c625cc970896912c2257c3be842908ea132a1a9c96f12ce103c4af400b8e921d4400587b2828f1754b57400b8b7a002a03ece2506da3902005c5e700fa002a095ce751cfa28346d1407da7d61aec30d86b30c3a0d4c9da812b05061cc403e9450825704ac2f3875f0682051a1a9c78f0bce38340368ad91d7d0b0e036803b0fda399c41b8d9b1be656346f8418b8316384c11e8e1482cf568c0b3420780da11442298ea682ab5c7cb90412b8ea21d243d983e30255002e0368ebf08a6006c3c7806d1d7e3acc6da800b1aed051e00d878f00da00ec204861b1d7e533c7068e251b6a114c0aa8aff12ca2d1400a82070fe504ae3a487510f661ebc00d86bb0c361acc30e873128a2111c52a8da1028e0c3c196832b058601b42048ebf299e3acc7298db502aa03a4318812a828f1d443a487b326b61d443a487af0d761acc3988e5b0f660e9400d83d71c3660dc9af80af14be01b4204861d299e164a03eca55088e006c3c7806d08123afca678ea31b6a2b546ea401b80fa0d4c000801b06ea1d4435d86c50e92051c3d8899f0ff6013c9f483ed036227ea1a9c07d0d760d4c1f4984d1a690d4e35986bb0e6200041ba81478036149c3a8875f0c3618743a486850f61006e293807d0036010c75885270036010c03e87510e92051c79287b0828f1aec03e87510d66149c00d83e70e621f54021861d0c3e324431087ad2d62551456991c480fb149c0a383530c860d4c0a3807d0a4e006c72b976f0c490d4e0a3852702d201f4235801b0437010c2d9414780fa051c0cb86332fd639dc70281931b59051e293801b00fa11ac02183a31f360d4c14684e31c9601b430e861f19223a7422485b302c65b5c02b814700da00ec4038715043618f43f84643aede063a253c3752b0901f6000807d0ea21d24a50407d8c86149c00d806d08121b0c359807d0956194c02185cf094e3a82329c5270c8605a4237801b0b6501f6293816908de1eb400d87510d761d7c30d86b30c3a1d2432985850b6601f402187310d0b0cec33dc2552681194eac285268c87149c3d686bb0ebe186c359861d0002250c19f934105d61cc231ec63103151896ae18e048b7b0dd49ad45278ea2542400043a3803617220c5ce131c89004e41b887b0025006e00d8ece82cf380c0a78dba825f01240238dbe8037062c293812f0be616f400d412f8ea21d243d9862502ce0e8ca84812e8c4b1d443a48527031601b4204875d0d66065c1a98d590bea1ad42e645278c4a149c31e95852ede61da31ec527094e0e8a293c5270be63b22293c52707471b14312875f07421d243a887b307ae0e8a293c7490ea21ecc31286c50ebe190c1cd83dd0316149c32180a32e0e1d443a487af0ebe18f48f696c68c870ecc312463d8d761b1435987311aa63be2319c7ab2e0637640c68d9a8c6308f411b8e108a4f1d4435d861b0c3a1d243d786110f6611b43fd8cdd10f251420c7cd670a4e357c0c78dd88c4b179c2ea803e8b7b0d4c253c7510e925dbcc3c87b2831701b420487510e9217dc2fd85fd27d61ecc253825b02d616f40c580f30dd65e44bba8a4b0c6237947558eb71b5a3a746c78543096a05dc629418b8bf61d243a887b30bee17f49e4818b06ea5ba22dec6c50ebe0f941ef839a831737946b7818b1b5906ce0d995c72c7e194a2a8c5c90aa116160108077026116061cb8f2a8ae703dc24f8c948aa30e5c79582ef0aa100362d8800c8ab34cd45504551872e3cfa282c3fb1536197c54f44e3850e0d4a270c07b00f2236226cc35927f912c6b0a95ef09c5128e36d9556893b46042f49184892f55f4258447d85e6146a234cf49069a136221fc14d02ae4052210c09d0d7d0e5e1db800080ff01fc68141198eb6046405543958d76545417796c724fd0a9e15390f2870f0f1cab84197acce357c6fc81971b350d4e6ca8e04868b03ec918432f938e))) (q (ReplayFast.packedGroup 6 0x10662ea8b770a622d643b9858b03fa176459f8d5b0852679c5b8440d969a065e0cb8b4a86ab04bc1ca85cd0c1e103420c847506aa66c429885d90ef6124c1a4992a89272c445738b3705fa649ccaa44758baa14c423a8b1b16aa1de42ec8b3b077a64aa23ac6d3314e4ae42ec8b328833103458f841916ea1b7c1aa99b12d362dac6a48af716e21b5c12f86f708ea2d642ec8a63167d11d6a8c85d118fa118ed0c8b3e88331b4c2ec8448881b2d34589841916921b7c1aa99b12d362d145748b470c261b5c1df86fb0eee1f3449d9a1d0819106636992b9081b1764598412f8c1e0e542068531025e12dc0fec1fd255a17540a341fd96ea1764369958708c504be24685cd072a103430785d52a3a18d4a7d853116ea2d642ec83c50da61e0459f827534324ee458683a51186360c09783ef23ce19d4aa68b6b0c9610640fe4463967a52d459f4449a5122cfa206c60f169a17642ea8b3125522d02204c6d3106a086a1ffc6df2d350e8ecda83a3277216721d1c6d318de0eac30b439585d6183a1b6c6d30db62caa1a9d4f516590d261de8a18866f528c5aa432b88f21e72175c5e70baa0182161c3b113bd0a1e67993108503063cc954275876235c2065c273019508eecda8000846b0f14c3b83b103021f6a10dcc992572317a103c5db0c1d078e2f3806083c34b2c31a4197a9ea2c4a0c7c3bd1639062e5328c6a82cf20d4a8688ac82ab09144274153963a0efc57a41478ede0cda097c65b05f209d45b886771b062daa095c74d154904760a581e08203364c33e40e39b261d12070c5e70691006e046801a802b16a400a40af89260ffa03ec159110d01ce1e28f4080db03646cc405d80721fba00dc08f1b2d005634089e4802722ac1fd400b9d92004c00a875d0ea201cc300800b00f657b467c81a500ba0e5c00081b130ee3a0474889e9070637b200ac013002a006c036407380264b8400584e100a60144027861d1d7e37545698dd71d4501b600584e100a6013c3a8875d0c36187467c8f0d13b62a4c5418a870cbe3b3200dc05d0026007c00d970700d90176009800b0c3618744be896f12e60174a5887710cbe161cb40406d802601dc03a807900f61b143af8397031e118c4e5405da5c2002c2708053009e186c30e896912fa25bc4b9865f1cb1006e00a800b0026138403d80e3072e01b4b8a805d003501b600584e100a6013c30d861d25c25ad453e85051cb10056005801309c2014c028804f0ea21d7430e801519f201b42ff89db19c101b600980150eba1d4467c807700f6002c2db860e802b002c00984e100a6014403d85f30bea20a4036954500e60bac7698e8105060054a8140738bea002c00984e10be601ec414806d2a8a014c028828105d501b6970800b09c2014c027861b0c3a2a2c55a8ac70cc2396202bc0fd00ad01763af8001032e0a0c1a0405788d62b7a00dc01b1e7e18ca00dc00b0d761acc39696ea8027172400985f51d9d004e19595530025005670681951aed004e057801b0c1e051c00d8015040e179c005806d00761d4435d875f0eae1acc30e874900ae059c02e828301ea01cc19d8cbb025e01f439596d102a61fb409b8135011a009c05e836d090a153c9fc8e592a0630bc00983ad1c2d01f600593ff011a04da039c0150036273c00586bb0d6601cc39596eb1c1a3a040c48dec80e7005400d805d26b60c3c30d86210506059c02b86c5040e002c30e868f245601f202ec6c50d665bec039401b802a006c3af93b50c660174141834101c2038e00586bb0d661cba070c61b001618741ca868e80bb002c03686bb0c361acc30e87310d1e540caa28ebb1b62150c5a4401b802a006c20681010bce017414180e30d761acc395875f05060d0402b8155040e002c16d947f258e038409782c30255038e3af834100ae0554103800b0d8a186c30e86210d1e038c915972700f90176005806d08121aec30d86b30c3a1cc4039868f2a8a0474b6e830f00ba533c005861b0c3a5b9a02ec00b0c3a186c35d86b30e621a3c73e8ebb1c123abc02e8db0823b028c00586c50ebe0d04cd98ef880370054362875f0c660e8408e800b0d761d7c359801b05060d040c5872f01c7002c9ff808d01c5062e3af834100165c9c57c8aff02422c2a071c25900160df200dc0b90035005600a80af95ba173200dc00b0d76186c359861d0e621a3c0c5401580360052039c00b0d76186c359861d0e621a3caa3401b80161aec30d86b30c3a0a1c398868f2a8a23c454c96d0802b1734143848502aa081c2f3800b00da102435d861b0d661874398868f2a8a23c4b6880e31c36078c00a8049156638bc71f40158016187430d86bb0d661cc43479545002a01b401d8071113e13fc759400b846a002c03980212c22006c3af861b047647b49e7938280e702bc005835302da08ec07d846b012208d435987510d8a1d240398d850f6102be1a9800b0ea21d241d180af134a1ec2057c23506a60e8c00d87510d761d7c359861d0e921ec410d873107da196c19d934f2b0a4cdcb9383cd160e2b8c59380ae8747002c1f487ad0d761acc395801b00da102430d954516ce0dd4b6e87de86a71d243a887b30477002c1f482350d8a1acc6a842358ea21d2411d82350f6108ee11d846f1d92010c005816d0c0216ca11dce71001508d61f2800a82a7054c123823b1c51) (q (ReplayFast.packedGroup 6 0x78c4e8865b0a2e0ffc04684db12d225cc4b089850e82018a26dc96912e6259c2e18960825f04bc30844af951229d409743778f6e0fa4308414d8ac6158429c853b0abe1d642d487870b5630b42d2854f0966136c365847b138617148d89139234e467482484af0e7203a438b803b110a22249b28693046601c40a4814d2006454c1bb98668d2716ac2d4804d1c32157479d80ed1a3e4e3202dc05b1c551a3e154806c8c3311bc30c80908d0b17148d846819ede0d3c7a7467d8b4a174c305442d885a23c233dc5a5010119d6045860a8b5b092c2d6466190aa077e0ef83fa871f0a2c1c741df83be16f224bc497120d197e02793e48ca711e4322463d8bc2019a2dec5bd18ca08ec5a145bd8c7a34142de99ed1a01192e04095128c7b192c2de8d010c7a304ca8983fb00ce194ccfd97ce8ca716f468087f7284a2ee437899fb19fe0b5c23c94191985192e2de8d01321a02022dec5bd1a0a190ec8680668b7b1f241bf903700ce190c31e8c13013a295c3c387b10f661a342ae81e90b79190e31e8375182518f6187863c8bbb1df42ee46338baa17842ef8cdf0c860fec68285312772230c17e94f91a7a18cc5f88c9f1a6d190e2ea85e103be34141bf8a1e8c7b00045a1463380022d8a318c30f000118b631685e700c22c92304c08b0c1118b659280010b9618b462283ab076e45bc07186b7196118b611d8b248c3f0e5c07145dd88521854299847912165d8cb2d88930d5a483a2e1c6150efa215cb3245af96de04845a344a38852163c6ad436f822e2bdc57296c915d1045e1b7990d13fe2b9c1e6811686df187c57a411795d64efcb628af281c7164c0d886e1000206940d782eb0e2a07a417794ad0946038c1b787030b9639e431684b7022d0dbe177836f0e2a170c837915d1f12448438c90f889470bbc38085e3104a662c93f40e3875600042c981b106de16bc0d294f705d6038c31883fb13ba311c2518c8481c700042c981b1035e069417585df0b960bbc1b794f70c5a038c29f8b910367528c5ce40e38e061b84a5685dd01c6216492384c7036518c600086e105de52b42c981e903620dbc2d781a529ee06bc0e982eb0b9618c42e1853e8c6318ac5cd8b8b13562e72316d5b3066200d22e1c5dd0ff2038a147c593036200040d294f7035e0bac1778051058a172c29f828f1315045e2e581168b5f00042c981b10b5d16de00085af86ea3b9a2d6d5c710ed164e17585508af30dd42de452d8dde23d2147c3ab051d127e04e878706ea54243d885ab1ad509ae1358b96857f17cc0454275811616940f185c30102127c2d785ad0be6164c31a92b1169a09d4bbb91e684eb078c1e28275161a0be45ac878110e205cccc888e5057e15e42db42bf878a14b440282be8c4b629c5a445c3893e023404585a50be659e40f183c50b262dd45aa8b490c6a09d43bd83490a5e1bec4368b088b2716bc2d283c90b2603422cec34915ee0eec58f45938b5a2af40648804893f022c2d785ad151e023404585af0b5a16942ff85f31b7a078c2e1859d093e0ee42c9449f893e662463e449f996e127a2cecb7516362d545a48d0d15c1164e1f987ad1fe502360468679011617fc2d685af0e69023604585af0b5a17fc53487350f5a0fd41d9808b0be617fc2d285ad0b5e29a439a865b0f5a0fd41d283f307724cf43e2980d13321734cd8849303c6127c2c9859d011a2baa103c6e1040d186e3b286770dca520a27cc65d14b10d4e3c38aab08e90c4ec8685db0c1e05d450384f9079a034405497e91bfe3a52186c50d26ed0a4632d8665062505161a98b0e816f0a4407f408b825e17d405b8bc3025e022c05b408d96662c541868b508117186c0ba85f5294a179ca5b83cd321a175c01f808d01e25fa4c90802701160512046c5e7007e17d406881cf0117023404581610d2e0fbc30e83a5267e2c7457a83bb0c4902a605497e88c4b2c74c6a8b4a8c432244588461f95d20484572461d96ae2d040908b148c3717d43f246178efa28022dec2ef280116de5ac8b3f1b822dc22ced5a9127624dc99887e32cca4f0c5b2459396662cc4c6a8b10893f2d645a698d5163d061e1ee83e3073502de0c3812f0bea1734242849f216e46ec79e8159016d0b5e30a825f2601002e00582d68ae7002c2b940a58016029208cc00b0231021600580848843002c210456b801615aa1c7c00b071d0e36005838c8a87002c3c9432980160ca2107c00b041d149e0058e9a8a0b002c53c44ff801618b2271c00b1a110aee00582ba8157002c05544e180162872265c00b335d13160058a3486cf002c1b344b780163252255c00b3065129e0058ee08927002cbef44758016276220cc00b09890ad600582b48813002cae8433580160cd21d1c00b2f6504560058114872b002cac943558016491210dc00b2bbd081e005923c83fb002c366418b80161d8a0c3c12f09ce173424c85030a2e061c11d85e70002018404e952f03fa1dbc103949d0315081e3698843257224b447999db0cb6199cc5c97051989064636999da830f04bc2e685f5030e145c28185e700020184a978a811086249497283a2830f127c85b81911e7a061c0ca907f22ea0ec4b6741fd91e210243698937123e086a0a3c37106e62f8a097c207025e0e542e68355081a183c2988419296a07f4cd885d502a6051c2ec992b1679) (ReplayFast.packedGroup 6 0xa3e2fd8601237d093e12781ed0b25093e127814d00020a3c553835707f653d4cda89f686af05342c9828f00c200041ba9519008616dc0d882c0851f05342c980010042007c147835707b60ec44fc4357851e164c1278051009a0d5c1c883e907be0b142548af11b4e05cc4d789a90ede54121c8c357051e053477383c507220eac283439193d2283c32f941713e909fe027805104fd0d5e0a6859300020dd41ab81a31dcd0d5e0a6800106ea014c68a828f049e61dc57883c907221edc32d83570756285c205898a86af0534147800106ea0d5a1c8c14d051e0004c3b837513d20eac1abc391029a00041ba82c1049e172c6aa835687230144027839085831e1c67c85850ec20cf2147c14d0b26093c0d281b10c920a3c6aa85e5029a0b04000802300a62754c3b824f0a120eac0bb906e8a13014450b8509072a43fa2dbc5b7029919262e4859307ca17d6028804f1005164e2fa814d0b2601d403b807900f6272c1e2855130b51906029804d1f4117d62c9814d00ee01d403c807b05d6616c1e289ca8b270534027804d0b260722127c393178634b40a68551072e17840d2824f140e17d43208395115a27d464189ec8c830534028804f07560bf40bb8f7b29ad17d6b4b814d000261dc2ed81a50aa116e60a58e508adb014c028804f0ac740748818553221514261e0898a8a0f0144027902d09ef43e41a791408907014c02688db2fe51206026807100a6013c63a903a8797460425a917c872b22b410f898a85cf0134038805300a2440c25a91068183210c49787e701822a1c1648a2c8183163c06099f714750b06028804d32d109b64c091a0829b05344c2826d12ee1b4c160817325cd0b068f3895b029a261413699ed12ed09b60a6898504da25cc3bb949d12cd09b60a689850dfe2634a518968829b0f346968973029a25dc127836f043e1c049df97dd23a225a44be807700a201ec4b585b90b1e442a127c7011a5a013403c82e7079609b20a6c051029a2f5c4a8414d829a25f469689730cca01e438a807b0d2e014410f9112829b1c54696897300ea014403d814d12d6488c1b7821f049e256cb37870d12c214a42779106849f34b44b9922306de087c02883bb079a43fa0a6c9f112b619ec3c1807700ea01e403d92232a120dbc4c98954822b1bbccf7408d8f126532019c76f2cda193a00bc509011a671c0b1955530121e3438498cb2aaa11bc967824f011a671c0b180910cf21e9c2fa98490a0e005c8f5962309ee12042418115072a062c01983090ad90236aaa846f259e093c3c6870931960234c0480910086053407e801701ee27f4bf68298811b158c046952b25b902369ea808d264e4b72046c7590e96555496787090d32251423d86e309ca07f4160808c829b1d2c0a684dc8a13555423792cf049e1e3438498cb0b4e142454e460fb10253120c5c09d15de062a2fac43b292517763c082d48b87196cc5842b185fa0eec12f86f1331e1994cc1821f02e60d8447581390fd20ac40e845aba66a229a2b2c4432be61eba27ac25f0bb913ce2fb82be89d30004585449d893a428a20ac41d06dd0fe61d883031e890f5e23085f30ac90c4620a812680e30c441eb8f8900e23d740c985851e8d01c60388f8100a23dbc0278f4f07be0fe2188c31107ae3e22188c07700e23e040298f9700a23dbc0278f4f004213a409989571e8e0c6c1888f63279e0ea44ad84f529260d644b98f8f0c8253f41e1836e89d301c47c080511ede013c7a7830f06b23e3c1ee83df09523d7407285851e8e040c68543d780e23e040288f6f009e3d3c1eb83f986b23e3a038c051009e1a0202ec5e707f200ec025824100e2222443a97d909e613a402e97830f1e153c2d844d58c921354af942bd857a241a02dc4570336153c02d45a9901a20b46fe456180020dba2afc00116e9149e0fd97608a3f064c68544a98952172489c44db8f0e1ecc8e48912895b02741298a510eca0df2254d1390a4e12a480f804f0b0e12b404544a9a27212a489885f5227512a628f84db095244e42c2808a8a3f147c89c44dba272136c293d1350a3f17cc89d44db9fae12a484780e709ce44e42f3858708ae183c26d90630376022c7bc8053225635d452444db8b0e3f5c08180e72f5606144158e432e761ffc2a785532252136c89544038056100c749451d811e08cc21e83f71bb5136eb9c94811ef22ca4259959c88131024c4f44ad8bee44ea254d13b0bee44e20e6c4c72901002eb838a91039a1b8400543ff8206577418c990487ab043405194af03050dde12d8a4a819b25d47a6408d8e124b3c0fe92c933e101962d2878700ca4dec3a592bf0f6e0234399851d0a3e2012046c08d0b4a01943db82570f0e4dec3a592bf06f6022c5f18376811b169403287b707d2169403287330bfa0232032c5d500ca1a2c34686790b4a0334186860f0f722f8a032c5a50baa197a031c51713a21a3434580630b4a34fc2ea865f0199018e97b806313a21a2c346865b0a2e0ffc4cc81e309520f5403280bb14e912a628b83d500ca0334097406592e625844c2806512d10f5623d87030a4e4e92046c65f03dd018e28b83ff00c666c497b808d03de27443418517004a5e6c254984c811b145c097860f1aaa0bac4b3897312c22614337836e80c7274434184ad0a2e0ffc2c385a50f4218042f992f907aa))))) (q (q (q (ReplayFast.packedGroup 6 0x84e0cc8ca90fa232ac109878d046a4fb46564235a9ea310c3c684750a7214ec11a424f87562c8a109cca1013a528c6568789126a329436b98cd0fa21e24a0785bd0b621714105c4d3237101360f787330c220bd4179804c8333000459141538cf6544a02fc1ed321a02040454033a9820002012c0330b4a161c012805f02a606645bb8b750da667dc5b88051089106662e9858282a710c4012405fa9f600ca012c0252cba16945358051190e084c01940518ba2005a012c0330b4e168c2d285870bce0144cfa802500be054c14f99b10e0a06641198a6b0eea051423b820b0bfe18142fc91370c8a42cc0a88e4684171ccc97d865b0d9e5a0a0ccc0850331054e02f80510b4e168ccfa80330b4a054c127850d0a6229ac3ba83493256321a0a9c15304150a062d385a3004a174428693a52ce5082e02f80510b4e168c01299f5006616940f693bd077229ac3ba8531325618849d2983882a7196c02f805133ea16941b18a6b0692082a02fc0510b4a2dbc2d299f516ee1ddc02f80330a6207b42e6964305022cf202fc5a533ea2ddc2d385a3004a00cccd893a502a664cc59e40518b4a01445b785a511e2017cc868b7680bf063c4884051806601440908b1a80a3161c02899f7115901462d289710b5d00ce2d28587169600cc5a685d333ea2d24a5299f7168d00ce2d28b4b00a21dbc2d385a30b0e013c0198b490dc24eac59886f90f9a24e449b88dd0fc61e5c32d87330a2e509c59140338dda563c019805f168a196c31f836915fd01462d28b4b0ede169c2d18587032e0d24028928129de2cc427d8afe802f10ec00b44d9a1b2571c887418b82b2558a002c005031512be00284f2893f001430c448d800a12ba15fc005057d120e002867485c30014170412f800a04ba240c0050c1111fe002849e84d700141354353800a0d4a0a3c005028d022e002808a84eb001413a40cb800a032a02bc00500ad08d6002823488fb001423e442b800a10aa006c005001911ee002855a887300142ae4347800a0d1a205c00509190f2e0028500872b001428d4391800a3e721acc00509c507be00281ee86af00144cf42e7800a1962172c005137d0b060028a20844f0014113427f800a2692136c00511c1093e00287348413001463f4183800a35920a6c005087103360028c68818300142764091800a30c2042c00517c501ee0028aee80f3001456f4077800a2b1203ac005262d01c60028ab680a700145554051800a0b92027c005151d01360028a74804b00145344023800a11fa010c0050121007e4028005800a05340308021004634b402680530306007c26e800501820094a5b8a92804b01340298183003e13740028d2d01820014040804d00a6060c00f84dd004a52dc5234025803e060c029804d009e13bc13680cc8047008402680530306007c26e8005004628b44238a4c8047007c0c18640804301340298183003e13741278074803f007c0d8814d058200040c1824f00a2013c03d80231a5a178c01083e506ea0fa4a26807109523d5c26c8208804301dc2e4802080470534160824f00462b6c4598a0a8047007c0d88051009a021401183e9058a12a46d389af124626a2011c085003e074c0a6800500ee066c369802500f2008c1d581c789de249a042c14d00ee007c0e98001000a066c1ba86d3004a01e41d59631124e249427791c7106a293203cc01f03620b040a6800500ee066c0c18051009e01e44f640258042007c0d882c100ee00140c18053009a120c2e5847b14de137c374802513ea27a41ca856c804b007c0d8814d00a201341d5963104fe24941f391c709524a546d389ae8043007c0d8804f1ff1007e160801f037a0d5a00fc04f009a071c0a6800500ee066c0c180510042007c1ec83dd01fe141c7c6973d03120cba00fc14d000a01dc00f804d0002060c02985e50e52008401283b701fe031479583f52dfa0cc44268084803f0b04010801f079a2aa2160c14d16c2000203cc4ef1ca901de175814c800b00140f6804d000a175402781c90722616a002c14d072e001203acfa11485001600282c1029a01dc03a807900f616144e580fe80e301340a680710306093c0298a0b14860eac8b384b522c10b0616083030a890b06000814c800b053416085e1000206940d88183009a014c81082e72a32010c2c2800485cf0134038818300a6008c173848106b20f2a011c24f0042007c011802519d629344918a468583053403b8075000201e403d82c1034652bc4e542c18cbe01dc0a6800100f62bc41ef83db058216ea1abc07700ea0134027807900f6272c0e3418383060d5c0a682eb03da616a0c1c24f029a01dc03a807900f614a42058a0703062b6c50583ab139613940bb86730d364c0a0c1c07500f6093c294840b140e139c029804f030627a450b89f72fee27d456189f2830705341d5840b0da6008400f818309cb01d403d824f0a520d5c273814d15e264742ef81d3124e066a205c3b3049e01d403d852906ae13940a6840b016d13960a68053009a0004a548de71065102e1ab8077004252bc09940b7816e033a1abc3570723008400f83c503050d5e1ab824f00a6007c026807b072241b4bf383df036211ec1f083db09ca17d4b838e8687230d5c0a68053009e179c2fe86050afa01821abc14d000205341db8f2b029a0edc00f97070189) (q (ReplayFast.packedGroup 6 0x1dec2ef8b350df249b403380130bbe2cd423c92b3239616f2009c0130816077a009cbc316c62c5c00983bd162e0bf43bd80670b7a14c4c959211166a398c37082ef0a2211fa138c5872a11017ec86805e814f029c14c8b4d04e21b549444299a57609c2140c1ed0905054e2ed8066814f12142e694bf0502029c6de8b4a814f054c13894bf094a509c5a380a712590a0624287150a42054c8d84271a97e2cc20a9c485144613ac1388b3f0bb613ac1388b3f02a61f94588415389d609c459f942906de529459c84851446264c57e883902a62cf2138d42709d609c46b98b3c84e313ac5f98b33090a288c27385a503da04ba135c38f099a099a058c0b116d5047e08f8b4d0bce1e3c2a785b1130625fc2c787730d3e1b4c5ba85c905de030ca259447289244cc0ab844f16e5047e5a6852f0b1e1dcc3df892b114a23742a3879b023e0d8c1358b0d05862122135c58f0f7e24ac3b9842e83f306cc3e182fd0bb906ce30e81b316b207e497b8b5483f307e45a781b316b2017e040805e83f307e45ab86d303662d645038b3307020b24421842716a624b446488f30be107e636981b316b2020458a81f906de544c5518b0083f3488c5ac41b383662d5458a826b0dbe0bbc6a6997927522ccc5a986f90eee1f2c49b87e303f2269c58041f983f252c45a8426b83662d54316827106de09ac36d8d4d05be0994370870525f64ea44cc8b53014a1ddc379829902460e941db834330520ee4ce9427183662d5458a83bf0dc20bbcabb8b5727524f1c5a9426b8db606cc5aa8b1504d61a0c6a6426b8dba09ac9bc836e84d7364431f8b0080bf176c0f6805f0c15032e44080ca836767b458a419d8c06022a091c2df04ca6582058c001024602c40d9826b18fa1b5cd0c9979167d048e00086d7036602c413582690f7a14c42499587167d02c60d9831304d61b9c18682f50502188c1388269076619ac1e795b1016202ec09185c930e61ef4298863516ea210c27c892516e24b9491d9409167d048e1d982690f7a1b5c373853102460eb431a8b7509f22dc491d8b3f2772230c2878b590b4a14dc3a6812b28f6007a091c3b304d21ef437385310f8224ac497882702460be4a7c8b712476118a091c123033a3f9c0e98274864f045459f43138abe06cc17a983100022dda186c28104e209ac373862307860ecc16d84d107d90bd60008b0c85cf11e4296428180020dfc5868b750da231f43e0892525ca0e2c0d999d9128d09ae13581b284e3000458f426b84e2103c298826b0502231446188c711be2294497956b0a960c6c4254281a5e609c60008b2e84d7300c60b947725e506ce0008b4c807b0dbc138826b172600f408b8b910b1e17b40e982811256237439182e7172a199c5cc8551178606ca173c26b172600f413881171722163c2f6828112562374391865b0c7e1582140c26b03a600f42b081170f1e509c42194b10f862e2c5cc8b95074a15441778bc3303a0032138c26b172600f42b081171722234446788dd0fc61c8ca58865b0c7e2e52135c5e70692045e2a7803d022e2e64369826b17262e3c3df8ab91256249446e91c704e22e743b78d430b864f8a138c03d022e2e645c7826b157209c2135cb8f007a09ac08b8b990da61efc49291c705ea193a135cb8f173a1e2ca078b8d022e2e643699288822f045c5c9826b172a1b5ccfa8b9d25722e340f68281061909ae01e8117172667d45ce8b8f24d60b9c5c6411784d62e7408b892525ca2e3c9dc8326822f00f43e187bf0d3e2e3c2ca932b0c8a064c08b403d973600f41894349807e0dba01ec03d13fe2e3201ed2f7171e689c01e8b93173219ec3c1950916f21b4ca3a8116807b2e3c9dc88c7125e00f44218b98807b2e3c1048b951b8a2e2cc0693b9118622bc2f0803d172232bc4564327a8322e3217ac3130f1e0ee417a842523fe2e34bc28b91064e63e445643278f1e10941e888a3022d0c4e1358b9c85eb2e3c1dc85310bae4d0c4f58a45171a22b45c884290cca22c2135d4fb171d093e2ea8482846b2c449dc8b128427077c2d5881a80e3084c135807084271c2455f420b96fe11b4c264199833232b4105990d0c59082e0ea8199195a153c0408715041606646568a071936075438a85bd0a4213bc342420b83da0c4a0ccc19904162e840ea94ef33da310a105c199041608d465581d50da6084c32d829f05ea310c127904e85eb02743c283750f6a1ef418183f908ea571c11586570ad60c9a11ac1d50426196c3338ca50c7e0662109c21318860efccc481d48427084c10581d50e2a0ec4181877b25b224e42488ca5305618a465583f9040a1e1496c893b11be611430d8ca4842707545fe92d9126e1f8c6898b228417329c593820b17fa084c1d68b228427329c0ea86d30eee1bb41e098288417329c0ea865d194a082c2488c42841707543698ca71b222ff4105865b0cba08d2105cb27194d07560ea8393195a0d245d0820b0426329c10f83c121fe001ca6893bc83ab0e4c65682f519560f140ea439399520e4c10543499952082c382834923a232b21a4c2f5195632a4a7a8c430786101217acca9041601942f380611645082e1058ca9081632a41058213194e310c97b8cad26462184591420b995616f4654820b195a084c65387712a0a05cc8f381d484170f342e297dd0b62082a11ac63f1949) (ReplayFast.packedGroup 6 0x203c45c97fd024a167c17c8a392ca20dac120939681d700bc7f58039205a052441780eb03b6427a075c10b22e1025e020916d005e3fac8b88039205a040c04b8125061e03ac085ca11002503ae020810a812f01048b6802f00ba02d4c8b8feb22e25e3c24c916708ae00e48168149006e011c4088815261622f4715859f012e022a05ac039205a00bc6ef8fea80bb01048b68039205a00bc7f581030292011c2a791750aa6458402b812710220174ba9973700df03ac8b3405d807240b40178feb0206052402b8127102a22f4020916d0aa6458403785a100ba427c04bc36b22820fa405a405d80ae00e4816802f1fd6040cb9d4057808245b401c902d0aa645842a7802f322e162c02b809707f5015e02e9174808300e4816802f1fd6040c0a48e7f0b7e179c0ae909f0082015c0fa973b03b620ac4168817101a241c4d0854f0a5e0be41b2967f22822144bc9831d048245da0fac5bf02ba00bc067811d895e45d205ac4a9046e091411e90f922ee149c86740578b7e057484f80410bce00e4816802f1fd6052401b804700ae02dc8b380b526d620bc08e40578b7e057484f80410bce00e4816802f1fd6052401b80471cce02d402b9166816b16fc0ae909f0082179c01c902d005e3fac0a4844b08b211448b0917722be0ff40fa81db1056205c483854f016907d60ae802f090e5c8c06741e7806e5c74985800110225e9a005d06f005e3fac741800b006907362d4812682c345dc91990f882bb45c40abc6010b9104de0d79174805f45d401781370b7d05460b2860102a104de2fb917081d707348af402fa2ea00bc02ec4af22e100be09b906f01d601748b69175213e00e48168e8322e2004c9f98e571e46055c2a7855304264584c0184c708be1e1421e84a70f6600bc04e813482af219440c93650d2a12142e34137a2ea61e40de83ee81d745d417585be80bb45d484f8039205a011c741816900ba04dc098976f06ce45c4187802f004e03142b38ffd0be60f5cb9197070b6245dc710915f0f1e0e8c049803b10c6450202ed17500ba17cc8b8405d802645c484f809302d245d401c902d0296011c74183d722c2055c2d986470b620a64223846f22be459c8bb803b00ba433c07599652281055e8ba8e830ace0d9a0a8c2b106cd03ae1d19604816b00e48169793246613da020c0e70082459a04bd48126424724adb96ad0455024e06f838b1e45015e2ff91708083039406f80d9008244847918f890a0603aa020ce8301ca037c06c91211e463e24bba96f5092a128415a4039807245d2005c00b1ed100e60d5909f03ea00e404b805722da4fcc04981b7038641bc8ae81c102b23e2404c868f2242095c07e804100da0a7c15697ff21f1024e0e183ee80af07040db906f213e07d47c48099016a45840ab8feb02a2024c0e1915d0d1e448402b9167096a1102049c0b522c206dc8378f8902c607d404981c322b902d60b180970bce00e423085b2812f00e484f828b03ea02d48b081b720de025c0e08f8902ba05440f3415d83b620ac3ff959d0966341a05ac0b52282025c0db906f02ae3fac84f8151006e058c025828b03ea62dc0ed93bb105620bc3ff8ad72eae45dc8b3846f04aa112cbaa80211cd63e240779120816b025c0db906f02ae3fac84f8151006e058c01c828b03ea076c41588310ffe5d5cbc9916722ee5d5421180b5048a3e2411990f922422a1415c97fe82af00e4b5740938132427c8a08157088201b434784b5055a44848b3809321f1025e01c96af213e0a2c0fa8feb036e41bcc5b830f021501f68a0823f0576433a01cc07d00723fac01b909f05160504110407d812e15a48b6857522c2113484f81590a9e0a2c0fa81b7038607042ef85d520de45747c4807d22e202649f982670d1e0bbc890409782c200e47f5856922da15d48b0844d0096427c0ac854f051607d40db81c303821754837915d1f12025c03e81050d1e4fcc890825900ee457cc8b91770622363433688b6821745c404582c28073042c2b885771d06427c1458039066a057201cce830072433c194920a851703640e08f8882bb0574110d1410ad245b42ba9161089a012c84f81590a9e07d42ea807d1cd64fcc890807729ce091c8bb41f5ae1e06dc07f41e7ad5e3faa075c0eb1d060a0c13d828b219e1064b7a841f053e0b7c15c917703ce20ec87c915f22c207d4bfd883f04410e2e07380d922e2459cb848f888577450474182390486091c87c912122ee0aec01795d286930c1c19d431386e223b419d430d88d6181456642c1abb2166a158cd3b0b6507fe1fe97652c165d8432681ff098207f212cc25708ca03f4020407584b201d214cc46b2b95024e12582c08027019c17a85e105320dbc0498b1700262d7ca5b99fb079a0fec1588b5c85330a6417ac2f506de0b0c186975b16b50c360098b5f16c6024c58b964510690bd60498b1716c60efc17e877b0d4616f2161c093162e004c5af86d31cc60b0c1b78643209e2d8a161c2990126398c58b8c6716c50a66a1280668127004c5af809325622d8a049c0930c7a59e2049c3fb0eea004c5af86d307660a6418194ef298252bc248836f16c60ee45ad86f101261f3214cc3fb00262d7c581836905320dbc7e98b5d05862d8c1e3863d2bfd0b0e009978116bd0a661d983c305b64bbc4ce84ba8027004c31e8b6300ce))) (q (ReplayFast.packedGroup 6 0x1e040888a0715fa045c1b792190f061e2427484a3160d045ec868b01140e2bf44d9895d160d044638091d10025042e2d2828082070ecc04b40f9878e55c40f040eb8f061c3a025c3b706ea025c17783f5035202744cc829f06ae06c43db87b11e021a9c3c2815110b21cda024c04b0092440a074c0070ed902fe1e980be81bb12bc2e440d78eb61082063c5ff0339025e1f6800707dd020e21c817080fb0eac3cf402f8d023e02003c3e707d20f84003802f00020b6c2d6970f003501ce1d5811680d745541a59110805f001c1f383e907c200bc0cf9909018e006a017c02f000e05941f3807300d60fa41f082db0b3a16b404b406b800e05941f483e1241604cc00d802d010500be1f09343000e05941f383e931ea5abc00d824b045a3a7c914802d1e59006e2348110800f006c1f383e907c200bc035800708d2067c03e818d20ba0d2c833407d87c20fa4035800708d2067c8ef807c817f53340d2956c80fb0fa41f3806b017e00bc00d83e101d24d0c16d82ef06de34341dd806915f222b403e8317043e51bc756400780d60f9c1f0991901ae03741cd800701d30b6c2ce40dd8402020a06bc3e707d20004063c2db0b5901ae1f0806b034a4622035c0d700360f9c01783e907c2451c18b81ed00d641cc08288fb10161ffc41180e920660d449c7854f000e462401781af1f1e02640be8385018d001e1f0934305b6001a063c21905a2179425980c7053e499406e40e987c2024a06ec5ad1619035e1f483e1012f0444049c1ab2311020e16d8d9280fb1e0c190827f0f61006e00d809307d20d2c7f0401b9f9e01f41f383e907c2006c0418fee803703e40af8e33049606ac00085ad067a2aec3ad87550ec21084219801b0af5020e04183e7005e01f40cf8fb907060fa47f083e132320e7c19c8fcd062a2be2049c3e11fdd020e16d95c680fb0f847f78faf07d2378a037c121161d01ae839818d1fdd017605381448013199c37686d70ede52c42da98e12bca5a0c496892b124a114c47988dd238e06443cc87cd01d2056c18a83c10011015e1cb82a31e55001603d8005041e014a022c74f0eb215fa020c78700861eca01cc0432a3100de2378a66806b002c0178093213d00be0058e83026e3e2406e80d701b6459c791912122ea17f48b8838f0e4a09aa005c037228200d4020916d00ba1624005917527e601147c48039205a00bc7f5810307d212a40d281b1010641bc8ae881d01320aa4c9e4037805e010402e9917006a45b42c4800b22ce115c01c902d1fd6040c0a48037008e0d8c03e80570fc1017601c902d005e3fac081814900ba01048b68039205a01ac2a991610a9e002c8b3917508ae00bc7f58149006e011c7418811261601bc8a083ff0472090c12390cf21f244848bb81fb0c9a1e5426a82850d220acc0fe406f807240b4023802f1fd600dc0a4804122da002c8b3845710224c2c035855322c2153c01a93f307d212a4122823702c101ae020916d007240b40178feb020601ac02b880a80d700e4816802f1fd60524081805d824e18c40944057902e020a005d175006a179c01c902d005e3fac081814900d6002c84f80b70399002e01a85e700ba01ac02b916108be01048b68039205a00bc7f581030292011c74180fb068a148c36f84850016153c2c69481087a600c921915f07ee1bfc28e8ddb082207f4010887502d620548a0812904864eec13b9120801700d42f3806b007240b40178feb1bbe00d42f3805722c2117c0d2800a80af017401a85e7008245b401c902d005e3fac0818149008e11342a9917500d6079c03780fb00ae457c04b80eb090a18c425840eb81c6148204bc04122da00e48168553089a00bc7f58103029222dcb098311090a19b4cc5917680df00bc7f58039205a02dc6ef406b808200bcc8b91710932173a02ec0451f1201048b68039205a00bc7f584b300d60174524916080d701048b6844d22c201762639174808b01148ba405788ca01aa022c0350082015c8b0805d008901ae119807d02d6008202ec04122da00e4816855301e2133c0d785e7008200bc7f58039205a02dc8b88ddf322e126413c4057806a179c020802f1fd600e481684d700ae01740d793f301e2117c29191710932645c6ef405d80ae135c2f3804122da00e4816802f1fd6040c0a4854f0b125ce48af8127102221f402280f108be5ebc29183f7090a098a02bc04100ae01160d793f2806b00bc02e809722ea011401a81af037603fa02bc02f016e06ec2fe845f00150116020916d007240b42a9916122ea153c22b845300dd00d60178feb007240b40a4809700ae3e2402e854f008245d4075804522820ffc867916d0aa6458401b80471d06066c25785fd006a01ac079979105061b9c13e84a9124248ec121834f29021fcc87c840330da0d54ca140eb805e033c15f819a808b01048b68039205a025c2a9916122ea153c02e802f1fd6052401b816b033612bc2fe806b22ce03cc1ef837722ba0fa48bb84a90e360914022409780ba01048b68039205a00bc7f58103012e5b9402e8097008245b401c902d005e3fac08191710ffa047499a40b5848a12a204bc04122da00bc22b845308b611348b3915f22ee458405b842b228200e48168e83069e07fc87c405d808245b401c902d005e3fac0818149006e39fc02e80b50a82025c8b0844d01d6) (q (ReplayFast.packedGroup 6 0x2bc2d280770c5902be0578c510da61efc49291c703da120c2ea997b0c5902be36996570cf61e0c620950917d668641d68b0e80ef179c2a7803f161d0166635953111e100ee021803b237100de01b81f1241100de0f6803700ee059402c85b10f7602ba02cc059000e01dc2d880b50f7a3b442e481af03b6167474440d5823e2dda05ac03700ee0594057c09706ea0e8c099403780ee01641f285970b920c340d781a5000e058401b84a91f46461c8e0907d22a628bc123862e80ef06c42cb405983da000400585c900b20f7c1e4807680b3016404b81ed00020dd42d840779006571c02c83492c2101b61ba809680b307b42e4805900160f6c7fc4059865a000202ac46f02de0082023c13900a900ee02a85e70f0e542400a8001235a46fc2ef87872a12053c02381390a9e42d401d86710952039428582bd1056400c40b92272d9e41f201dc7870f6e1ebc8e089892392116c22f919d003e00ec06a80fd016a539a02ad049028605040d68787132e542400a8001237242d40ac8059235a46fc0db81c30bbe07042ba907d230e01547d191a701321134347806d09520a7c156807705de443c8e085212b8e04cc19181ba80b3005485a91b902b206b43c3878f2092153c0d4882f1172167c1f5845b089a114c8d891c1234e467424d80af0aea136cbc783fd00b20f2c33b813e835b41240d680151322077a0d6c00b2372179c0a091ad237e42d40db81c30bbe07042ba815920fa461c02a8fa3234e02642268581216a1a3c2548671238206b4036829f055a194488784652b8e1f1c0ddc0d900da539c14f82ad048213620d6d0b50aa21a3c03684a9053e0ab4179867108fa1c9c8878afb045d06a6a84800103b9069e7d6818d201500de0b6803682a7054c7e4419f908624b447988970da613bcac392730e7a635a0cec705333e086c3c841639642029c59d412782c6073a047c4ef097a12e404797c2820b04149d8812683270944ae6408d8ee60e24a6c94091b962d244618b6d0e0e02320c5d22914250606c3b818106a500160188029000905f60c5809682f30dfc025940282ab0564226815482ef2d24053819882bb4ee40ae406f80de2cb20b5c6d716cd054623c842912b25a720a2c0c704cd036e000801281af05bc3d68b9e8143179c2e4409382f212fc0ce8193031a4152047c1151bba6152039c3c110bd01aebb781312e1e0c1c0e483131509017650a8012802f01740b58a2a802b01ac039809707920f140d881a3001607b4003801501260284ae3885915920a4c4268877067658fc19c83490446005c5bf808f0eb61d842bf82cb20da054405c91b120fa05dc50440a1801601cc1718802812701ac0398097079206c40d6800709520dbc04991bc802b002c035801500e6025c1e483c5035a00d400384a90002056c1b780931d5a0da4153802e812701ac039809707920f140d88015321a07b400381e92b8e0a4c42686c709e22dfc1188229145664e4047906d1fe501ce00a806b000e07940f483df012601cc000960d02c101ce01a94af0976028439d807302c102860e68742812707b42e482a2802b01ac00581e9012606b40d78097002a007a049c78700d600d400581ed03ca07a405083df0362005404185c91006299c1248d7b0126056a050c78700d600d40f6800703ca07a404b837506f200040ad843902c205142e480939d9643641c6831b200501ae0f683db07ca28c2005c00b034e06a400381bb058a024c0cf81ab02fa0dbc000987700d601cc01a406b837606ac04983e500d5002e0d381a9000e06ec162809303560794005817d06de000406b96af06820f9419f400b834e06a400381bb058a024c0cf81ab2d5e05f41b7800130ee00f40f0800b1e2e41841468383223d002e1b796af014200f4005838320fd002e06d800a83c33d4c9e28383051a3e120ddc1bb076e06ac0dd83e502b6482c0f092291ff5078600381a7035206ac04981bb07ca482c0f0870b2a8507860ad80012b8e0dbc0f082a905e107867be8f4306323d7a0edc6bd32dd06ee0dd81a9000e07a40e68229049a025a0e6d5c709e20a4a0ddc1a7035212ea049c1a9012501462e8843b00a213742be81a7090106762738d7e8323065485b418b86e60dc4010417d9e5e3dac1528f7482e3120c42a806680bb0174515416b814e2cba0b0c2c50e760dba0afc245046e444a0aec6d308f21bbc37a84ef022a4c4425e84b90bd617bc12280db089e062a0adc0010221055e24b86311bbd054e86690c9063644fa095c15b04d2055c0a9812b01e65dc4bc883c504e652bc04b8a510542007a095c39f07420f7c0954153a3ce056c07982692ee2054c0b583df04a652bc1be415784d214dc0ab815b23ce0c0c184830b01e609a41cc979103425dc41ac84bb24c2000429f836e82b709a47b385cd237d054e1e280968293389cb6688f0828b0d0c0fd84ad24525ab4a494137828a2cba094c3d53211021603281e2809b07bc032837b06f201340429793025d01361bd80850099049603185cc823b0ec401a40178876005cbfb411783da022a088c111161a1dec0888b0d293a2bfa088c111140e2bf2088d90d02222c2404081170026054c1404117822e0dbcc868b0102222c2427786ef12c62c1c23c84290d4a370208bd90d1602044458484ef24321e0c3c484e906562c1a088d90d1602) (ReplayFast.packedGroup 6 0x5e416c401b80362dc431c8b6b00ca52c200dc8e30da6006c1b78aa3108a6094c72811080370b6ccec83c907e62cfc00587670432006a006c00d00120ef44d3811100960234cc486248097003400489a70222012ccf6862480970edc4cc804b06de09940ce408d876e012c04695b303160dba006c009014a0dbc091891b05fa00340f680af077e1de437d87cd126e018c3fa8111076e1f8c49c885b127623cc12f854f09520fd41b1837306ba0d6c09d8107046e087c10e8b6f04da28ac36982d3013e676c273812f300e52c4a6280c0813f25e44bd865b0c7e2da424586690a6a027c95e4123a9ea0022057c009014a0dbc1df87790df61f3449b80630fea04443f1893b11e60b441778a2b0da6348c32d863f0245003605782ef00261de400480a506de0efc37d87cd127a1f9c49b87e300c6153c3fa8111076e084c4eb94b1284e0034060981d026d048ea5880c1a9ea2da2057c063108e28aa053c0090222367468681591d59029600480a5029e04441db8aaf0792553c0d79188814b0ef4004408d8f0a0132031c009140e018c046878324320dbc1e6983726861ba40528b3b16da04fc71e8271022102962a7864b02220bec1d491a51ac22ce43be82d4811b0f340318a070a9e009c00980a511e22cec2c7808c814b009c0099343140e00243698eb9014a2cf45b784ef0c2a05446b1838514c50296369802700264d0c50387730b1e059c3e0892b11ba1e5c3328b391aae2d1a031c0a50e02018c8e885cb0a9e048a052c7010a9e00241e681f9074a0ea404b811104160302037c6d302d5018e3c1804da5ee0024026836f0b3a012cc8d8110809b01340d9806f00c635ea037c70505de2664ce1868b0d1a19e4370999f0956029416e84c1144a007c21c99b91226070422a406386ae15e2026d2f7009a018c5b5800929624bdc032c0af1255018e97b82ef00121d944a98683199e0dbc3d88d7b16e20d8ca01886a809b153c026800905de269c08895090d4e2b342bc404d8012019403181b303de049417792f7009a0fd41d2806f03322b84597406f83de0bbc092804d07ea0e94a85400980de004c00481a9163e36e4034c00903522c7c037801302f6057413a81ad00d22c6c053808100ee0c84097851305c905ee03780130012057413a81ad1622019433e8b1b249a2c7a0aec06f03da004a028c78508f61ec2004c06f00262c740048b0f0db6057458f876f02f606ec2868b1b0dda014494241bb80de004c0f6817b0bb2057458f8481004a528c0d94197804a093a0bdc15d163e002458792bb16210576037801300bf0f340134009963a01bc02f8009163e065c503816680132c7402f817b16360564088829500122c6458981c716220e94037801302ba531431f9439083651320bdc06f02f6004a004c06f002606ec02f80091639071e0378013249a06ee0bd8b1a80bf01bc0dd806f0026071c02f8b1e838f3f6458e41bb80262c6c0cb817b163d01be03781ad8352281c58f406f83522c7c0d68b1d00de1b4c36b8b1b04122c62037c06f162106b658881a9163e030c0d9878b27da06a458f8b1b33f60b2445641a9a9f62c4a0bdc06302f62c720cbcb1b0826004a0b3c6d31086249497282350c42059697284792812170439e838505cd01be9448b1280a31e3c38a8051014e01bc0bb405180a21e3c0908197140e29aa028c6d302b2044404e83a5052a2c3c58994272f4224b44958925163223cc45288dd238e05940d980510c1e13120b2d8890a9261a2028cb1f0ede1bb43e688dd05224f8cced82f509ce01440b3415daa5a629c0d9415987520564456815d12464f420aeca0733f62c44b6281b282b31b4c1b4998d3165053e3fa893707521f3c99491e4806700040198397336a057401e4033829e000416883b7079a0fc40a7803300be0fec00083b7140e074c0ac815d875600d20acc6d318be13bc2f788d3119e23cc3f19855296263120a7c001336a28fccc48c9904be155a0a1d32d16ed049e1d889c11065021e5ab8087006631e41d581270d5e2f32093c087140e335c63c83ab000233f4463975b125e4f0c69240a98da6071a043cd31010e22cc63c40878002021c49b87e32962124469240879a624b64a778bcc804f05d42f389eb0bb61f641c3803f11aa4d0c2eb805f03da120c01385ff08860dbc5b6821f16763e840439110804f120c3068027024e0342013c0a92fd2072c01397a4827f0ea417d84f482670fc40d0873a824716c410991b8823f0f1caa640a58e0a1b84132999f014a048a05ac04b066500163de83b5000902be17e8b4d0a5e214c057882131c6184c5b88b6b0cee11743b282050f620d8c9d98d7b022102be3c28b7105fa638a038c01306ea1e3c1db809d0dae184c4c1897f296224b44958925125e225c99888f3115e4b943f3815d167e02bcc708205059e3d14b1f8349163e1d6c18299d906de097c378884531a22dc459786e700e102be32d865d16e21e1438495550f6a63645ac8587084e155203bc07718a21deca4e819880ef02d43168533140e310405785db188e5024463892f0186313c03b8c4d041252c462440c38a66502446188af018656b442e82f6816b1784057cbc3189a281c3698c41321a5a34316407780ee311c3699223007a02bc325941903324a2462040af9086067c62094190c5a26d42ee40778332)))) (q (q (ReplayFast.packedGroup 6 0x56441d3833b0992132a02dd76f000206f4a8c8660807b0f6401a83dd000e424c01e843722a606240ca90671e3a06e40da97eb2ede3d6453b914b025e392402d914e807b0f7401e81bd22a900f61ee8063007a409a031c3dd20ce0f1400390930296018c0e28f8101b207644158817001a2192031c3dd22a900f60e191548063033c6e48fbb1e55007600e8031006a0eac5358a2b0ef61b4c16d836f25166552018c01d05a200c45408c990da6210c16d892d007a23cc378871f0083196c33398de8063007401a806900820274168806311e20ba416d82ed086a10b437d92d9131e24ec49c893700ee499c3f186e70f7e52c401886a1191209ec05c82af0c6e58048ec99a52d4a086403a8c7700f60e44101812d0299018e4218925238e0b6c96c803c80830074637809f05b601ca018c01d000e372414b80c5006a5c3cc3c976f01ba66fc19d808b2b2209740ef83ab01c215644238c78803b26b44e0834907ba20ca00cc027277e0c9400c801d0102007c0248375006100769df8325003200743c19509006300045aa401d8f0654241929a072a4a4d0c00e8a270002018c0d78160803b009c020809706f61e0cd03934305a2006419287d70e1a1ba4358804f28d2019c00e819f19a664c4668401d979264c45e34019806200740508065064a1e0cd0395252686289c00c821f221643fc2c885890aa60eec80e96af036e06ac0e08fcf20ba421c7b781850131018e08183f0803300c43c19a072686289c031801d014201941929525011a02240188783340e4d0c5138063003a028403283250fae1c34360952530065d0499095f30aca1cec6f087b700321d3400381870cba12741dd8c58811b13bc10f826e80c700c400e80a100ca1e0cd039343144e018c2c4821f2215018e0188783340e4d0c513801d00ca1f5c38693bf00c602242148cc88113087c881406380621e0cd039343144e028403283250fae1c343609525277e600cba095f30aca1cec3db874d000e061c24e83bb18d500c60138325003e01243c19a0706f21eb43eb870d003a009c9a1822f0886041a00ec325004e007400f803101ae012604b804107e500c6192801d0f061f5c3869343277e020467285871a1e327c7bf83af1a8900760188065064a1e0cd03952526861eec00e80490952289c39d81af07e61ea40318543054a03e2031c7a90a86289c2b140498f0602843eb870d004e19c4003808c803b03ac3db87830f5e00c49a1848f0142019419287d7340e54949df837b06f2289c024801d09521cec0af8063004203b4078849d054a442c88385e9210d018e52d87830f5e02743db8447000202bc0e0946b03d616e4ce6401d813a1d343609343004e001c0208187115a013c00e91ad00c64d6c05b401d804e010401a874d0d82061c003870d0112007447382c700c502260448145093a11c41c18525065d00c60508065064a1e0c3eb870d340e54949a198032e821114af980310f6e619439d800701ba46b2050c0270c85019619287830fae1c34d039343004e036c040806517a62eb4143865b0cba03ac5e84065864a036c0408783340e4d0c03281050142196c32e80eb1aae2eea082cd57177902862778617059a5992032c783340e028401e832501b61f5c3869343175e01943258b7a81f350d48be40658efa0bec03240a18142000407c40db8f061f5c3869a07277e4d0c5f08bb119162f6c71e82870eca5262036c03900d9035620386508163005403540a7a2b23fb40c6907080830bbc08280a70162165c1cb812300820354690863301b503561d2963d125a23cc08286d305a20c9a020c54f00ce041402080a7072e0352091c5970bbe01040538397020a048c5ac80d501b7036c64241238b2e177c1cb837f00d502c61cb810516e9029e02080b1076623c43b7839705b60edc053836e8163165c0208397074a040c37685df0da6606495c8b3c808301041db80b0820f17242a640b18002056c17c83a507660b6c20a8068808304142cb804101b632143198066808304141f180410c720edc00080b08083041402083b70abd010636981050b2e0b4408381150082048c6718b83263a33a2091c5df0205041e083890080830f8c3b280410205041e3f186d328c50416c86810387660e5c03540db8762036a07dc3c5000e04ac0d291de803f030403583c5003e040a060c28f0b62000401b81e90182007c00083b7012d02fe7d080be8183007c0b683db093e3c0200fc1ed02da007c07d846b00420de400f846b0539007e00a801f0b6102fe39d862a80ef0eac03b401f817e0f7c00381e9003e02941f286a700d6119c4408273019600ac08285cb017a1224060410580461724b1440c1965618b44238b2e817f16c4057c0a507ca02fc03540a586ea0002050c3750762025a04cc099020900160c087870009027e8ea8c6e811b02848d6407180c201ae00681b28097000400383d907ba01acc7482968037002400681b3111e2ddca9782fd003616741db836f0de20dd43c386d300e22dac31f821517e250e432d833916e21d6c3b0836105ae0d9c09c84790afe177c59f401b801a06cc4478b772a5e5d6c0388b6a801b00340318a6b001a018c3c0800905fa006c1ba811100962dd4032c2d52349012e0048063001a006c026804b0f46670c1b7401b80362dd4025836f33860f241ab86268097) (q (ReplayFast.packedGroup 6 0x117c2be85c9008d005e00b80128007013c16d99d90792000c00bc5c904c1000e06880650192000a007c00100d6041c058815b074a0024c86800d022a0dbc13282db33b20f2464380172c7a1bbc49291c7001e0094240851309ce14640858e610282008411280b3295653d40c7400f8026003c024810510a9003608a836f07920024006804d013208643e1892b10a6216c17d8c6716ee04843ba836906be055c18f411580120a7c2ce91dd267224c4b1e804d00120a7c2ce91dd267224fc0a1997114d50136026806a8217072c09e847302361c42083c0350002056c1d48008820b0a6ccd98064809b1e1c0264103944e1a1a00ec0150039040636988f70229001630f8004816b02d4002404d809a001207ed699000902160428004802f1c5400b40fb8416001207cc207000903d62bc800481e3051c00240e381c60012077ccbd000903b6177800481d715cc00240e98aa20012073c39d00090386080800481bf03a400240ddb2b2001206dc8d500090366647800481af141400240d5872a0012069c6a70009006600c800481a31c54afa40cd86ae0012025c04b0009032ecdb80048187274c00240b985fe0012059c71524f502be25b8004815b060c00240a1ac72001204fd51100090266ce98004812b61fc002408d89260012044d7f10009020e482800480fb23f4002407ba7ae001203cd3a5000901de4cc800480eb4d2400240738d060012037c701000901b6370800480d31b7c00240678d1a0012032c7150a51018e28a800480bb1cc40024023870e486401194c10ac100e6a5992e280470a7ca6083c7023e0ecc9a191df2506000409983b30045007e1ef801f0f65007601c801c80ab0ecc07d404f8baa042a025c2ef2585011612d805480331b7c27f4005803208ec0028b48803300640028c6a8033006402585d5008a042c51583ab00c9012e00c85e700e1011602f8018807b01141f84019807a643400c403d8032001468b803d03ee1aa4664893725b24c8c0258bbe807b001401e8c6b0ef60e94027995b25b233241708bbe809f0e9400283c504e622043f592f102e607541cf86c106b100f60028c6707562d2200cc01900ce01740358a07007a23c4031804f00cb508c03e406380c631da027c03d11e2281c1d5804f00c7030c62e405d80320f3401e838700ba61dca77887308ea049c06e817f0b6209740db853d2452130a02ec00500022d2200cc01929462d54000804f0d12047463b404f80020eaccda8c768033345c002c0050bce013c1e6801911e24cd45039431265652fc46789170bd6039c3ba820d28921e5c4c3836b08b201745208a3d09f90176a1888cf0bd6039c29893b90ca6561c46188c70d3a243449783010a3e1f0a027d4fb0abe66d464b8b75009e24acca7404f809e34bc29783b7336a325c5ba83ab1cfe2082027d9b5192e2dd41d5804f06ea0edc00a82d933d62f9a00ec06d003a3eda027d9b51501012e11391c4805f00bc1fa4005800a012c027405983da065c035405180460fc2027c05f16ea07b40cb8336809700140008061336a0004a9788f100be2a04a7a8058800b077c009819b0c8600046a080051166320201ec3cd003100ae0f6824e8047007402280270b9200740258881019609cc1778045140e009c0278023005603543b094ba8057007402582731102013c01180cb005601141c380270c86001c0669629082e100423a803d02220144134839b0326054c03c91ac80a3007407a8c292be224a2027c045140e0b6c1778163003a009c290805d1d5245fc1b6836f0dfa05dc6cf82ab2819012e022801d31ea01aa022c2db000e01140cb85c906de011400e91870b3a00748c3800704e6032c665802b221e0ab47d180ef207e034a022c02f003a001c03587bd04e6011416d954d19961d343aa85433331011600385c9011605bc06382bf003a095c06880ef091a66d436c403d803a66d4cc2402f803a025a016c09d2a3e05a4028401d803a00b46d28251008a0f341ee83b905a20f140e182ed05de01ac0a08083009e00bc10a8a2b00de006c3bd88ff0cb605242199800805f00b40e1801d07ba0f6402283c500d6050412882ed010600d41e68009280653d4756402d80c6007414182db000e00f402283dd005a0a240258283112a01a4416936501660254ae3802e805b0074141806500e6037c0164073803a001c1ee804a80cb06e4031801d05060b6c022803d07ba001c025806500d30d3cae38f1080cb225441693652d120d3cae3905c80c700741418007007a10fc02290151dea037c0ec882d26ca02ccb448095201a06e47a7404b9b4a3e32016c1c51e79007601682ef037a436c00e804a805b0bbc016801d87b20f7419d875b003900b601e83d9006a0f7400380630096405c1a790bd335200b40ad8317026a3f32025c03d07b2012c01a4063808a00f41ec8007037e482c031905721063f1c331894f03e60ada031c035009641647b18d471f99012e18a815a808b00041ec8007008a031414183d907ba0cec3ad82ef003b0f34270801c808b001c02285e7037a018424185a70b46012a022c3d907ba001c022829705060ce4000405b83223cf2022c045007a0f6401a83dd079200040de81b50b5a46fc003976f02e25fac79e81951f0d011608682ef07b20f74003976f00b603f41e280ad000206f40da80450afa) (ReplayFast.packedGroup 5 0x8c241846b0002027406385a7005a00dcbb7990f019e0a340518cdd2bae0b040198017308232e404884730812627c02989430d7a044c32a40378a563b92019c46b2ede643c06795d7006d00b600f82eb0046120c063856f005a00ca01bc0f714a60cfa019c01f05d600c602b81c8805b007c17580230906031cbb7800f019d008e0f6801f872e00b400f8043006a00b450383ab0062007c016802303be210c49787e7004e074c01c8c528063007c0ef8843125e1f9c01381d309de17ba016c027003e00042cb8397034a06c40d7803529ee00c4254809706c600b425d80328063001c013402f801e3d9a016c84312460eac49580410eea56ba013c5c9002e0e5c018401f801e007c052802e803f029400f80272e1e000400a81e903620f2401b802d0205009e0528096803f00041ba802f0002027401a801f034a1724be691ed0eb61d542048768803f000404e85c9004e0f7c19e8755002a007a013c035014e00041ba800b0cfe0d340d34025816e18ea00ec1e9000a06c4031817c8037003c14b4013805e034ca2a400980261f240048017009a1deca4e840c80270024009801b010601aa00dc0230027004c00b8a6a8027002402680b500362dc4009807300ce003c10b80c28037002403680fc802700243bf861501da032c025804d016a044417c807701ae2cfc04d8b4c8013011c004801b002a0f1402780130b9200ec028401b803a002600b800900b2177c2cb40098006002400d86d325720092004c0092832009a00ec01d0005011e00b806a807b000c08c80ab021a0cf201cd3350bd9009e02180470102008c01c802703be01fc09088431256237445799f71982331c3b9810905a900e602186d3008e11e4377803d053e05d40ef96c5282613bc08091ff2966293c42180392b0e16644498901124a03943a092e5240a059404794f2807b0204011804903be009e01e802680935b140cf91ff176d00f62f385db007e00f42414047808667eca12805f03be011c8ff82c9033e2ef2023c843125a4cc40908ba8808764344b18a070da6008c0438071008611e43779289296613bc44981d70971010e0438ce718be1df436987bf05fa0b5201ec3c70161005ecda8001002d00964918b3c802f008c00783c500aa00f2007c3b70766000a006c06d01da0edc050802f013e03c4073812e800700040ad806b0012041c1d2990d0006177c2ea8013001a003c00b89a70011005e1d2897f13061b4c59f86a90dde13bc05483812826240438e872101ca0552007c2fb083a067c59f400d80d664341d2800c800700040ad806b020e02c4c8683a5022a0dbc006800f0086013c0098003002e))) (q (ReplayFast.packedGroup 4 0xf2003c375003d001600c801b01d2016c01a4001803600140008007001a07b40024007800a006c0424005802e006c008800f01b2000400280e30b96002a002c01b000a084400b81e501aa02e40088007011a172401591be800f1ef400186bd002e001400d8211000d005e002800f01fd004600b80110d961b0400d80f901ea000a00bc0050d961b0400d80f90039004600d80ed0d961b043648005002e003c001801d015a3cac00880e903be03ac76b85cb0126022405d8044803b000c108801b0d82001e07d8346800b00140038117000e00143008019803602140068000800f1724002c0210046009c0038015237e00142f2800701e6006c3dd806f003a02bc35c8018800b006c03c80048017002c079801b2eea02f40e8806d001e2abc01483df01c2200a013c1ed0047009c175970f006100867df81ed004246fc00d8095004600ae00a85e48047006c034801d80360e5c03780070002007402e40219f7e005401080572d5e07441ed8f348043006c002401f819a1eda00dc01f05d6007c2f380610042007c01196630002006cadf8131021e07b401581c90b46003c1898e1901890086b87801b803e07b400d801f0476000c2f3803f005a022c2d185cd0046598c05d8211004100b6011801f0c1a0a3c3034023803e179c030801f05d6) (q (ReplayFast.packedGroup 2 0x3eec00240038036001c00180ef03be03b40098024800f00040d0801b034a002c03d80690006005406080070346036c0f280ed00ea003ca56800d0252084411480d501be02fa006c00f0036002c03480ed000200bc74386c9003a0434055400b8036000c07680012f2201b4007807d01ba3a1c364801d0662) (ReplayFast.packedGroup 0 0x90476003c00380010032000a000c0070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37501 : (runProg 6 (evenMask 217) (s37501,get4 s37501 0) p37501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h45 h46 h47 h58 h62 h64 h78 h79 h86 h91 h96 h106 h109 h126 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have good : Claims4 f s37501 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3384,(R (R Z7167 u46 46) u47 47),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z4402,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),Z5360,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2493,Z6326,Z2493,Z2493⟩⟩,⟨⟨(R u68 Z166 68),Z3641,(R (R Z7397 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u86 Z1113 86),Z4599,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u117 Z1909 117),Z5568,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2701,(R (R Z6566 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨Z387,Z3827,(R Z7615 u47 47),Z387⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z4790 u78 78),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2057,(R Z5770 u106 106),Z2057,Z2057⟩,⟨(R u117 Z2834 117),Z6783,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4046 u78 78),(R (R Z7786 u64 64) u128 128),(R u79 Z639 79)⟩,⟨Z1449,Z5202,Z1449,Z1449⟩,⟨Z2239,Z6054,Z2239,Z2239⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6991 u64 64) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3430,Z7238,(R u65 Z25 65)⟩,⟨Z940,Z4498,Z940,Z940⟩,⟨(R Z1762 u106 106),Z5389,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6390 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3707,(R Z7457 u46 46),(R u65 Z202 65)⟩,⟨Z1130,Z4658,Z1130,Z1130⟩,⟨Z1966,(R Z5663 u106 106),Z1966,Z1966⟩,⟨(R u53 Z2725 53),Z6646,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z447,Z3866,(R (R Z7651 u64 64) u128 128),Z447⟩,⟨(R Z1312 u58 58),(R Z4838 u78 78),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2077,Z5801,Z2077,Z2077⟩,⟨(R Z2883 u64 64),(R Z6844 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u79 Z733 79),Z4234,(R Z7820 u47 47),(R u79 Z733 79)⟩,⟨Z1498,(R Z5248 u106 106),Z1498,Z1498⟩,⟨Z2268,Z6126,Z2268,Z2268⟩,⟨Z3086,(R (R Z7031 u46 46) u47 47),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3500,(R (R Z7282 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),Z4539,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1815,Z5521,Z1815,Z1815⟩,⟨Z2623,(R (R Z6446 u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨(R Z302 u15 15),Z3735,Z7506,(R Z302 u15 15)⟩,⟨Z1167,Z4692,Z1167,Z1167⟩,⟨Z2004,(R Z5708 u106 106),Z2004,Z2004⟩,⟨(R u117 Z2745 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u79 Z526 79),(R Z3895 u78 78),(R (R Z7696 u64 64) u128 128),(R u79 Z526 79)⟩,⟨Z1339,(R (R Z4859 u78 78) u106 106),Z1339,Z1339⟩,⟨Z2140,Z5849,Z2140,Z2140⟩,⟨(R u57 Z2928 57),(R Z6897 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4274 u106 106),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u79 Z749 79)⟩,⟨(R u27 Z1571 27),(R Z5274 u106 106),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z6190,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z7076,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3583,(R Z7340 u47 47),(R u4 Z149 4)⟩,⟨(R u53 Z1041 53),(R Z4569 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1853 68),Z5541,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2669,Z6514,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z346 4),Z3782,(R Z7574 u46 46),(R u4 Z346 4)⟩,⟨(R u96 Z1213 96),Z4728,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2027,Z5740,Z2027,Z2027⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6732,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4008 u78 78),(R (R Z7753 u64 64) u128 128),(R u68 Z580 68)⟩,⟨(R u27 Z1367 27),(R Z4886 u78 78),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2217,Z5974,Z2217,Z2217⟩,⟨(R u121 Z2944 121),Z6957,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4311,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1640 96),Z5303,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u79 Z2446 79),Z6270,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3319,(R (R Z7127 u64 64) u128 128),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3390,Z7178,(R u1 Z10 1)⟩,⟨(R Z885 u22 22),Z4406,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1712,Z5368,Z1712,Z1712⟩,⟨Z2502,Z6342,Z2502,Z2502⟩⟩,⟨⟨(R u68 Z170 68),Z3651,Z7424,(R u68 Z170 68)⟩,⟨(R u86 Z1117 86),Z4606,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1937,Z5573,Z1937,Z1937⟩,⟨Z2707,(R Z6588 u46 46),Z2707,Z2707⟩⟩,⟨⟨(R u1 Z404 1),Z3833,(R Z7623 u46 46),(R u1 Z404 1)⟩,⟨(R u121 Z1279 121),(R Z4795 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2061,(R Z5775 u106 106),Z2061,Z2061⟩,⟨(R u117 Z2844 117),(R Z6790 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z655,Z4198,(R (R (R Z7795 u47 47) u64 64) u128 128),Z655⟩,⟨Z1461,Z5207,Z1461,Z1461⟩,⟨Z2243,Z6077,Z2243,Z2243⟩,⟨(R u121 Z3036 121),(R (R Z7000 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3458,Z7248,(R u65 Z29 65)⟩,⟨(R Z964 u91 91),Z4512,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1782,Z5400,Z1782,Z1782⟩,⟨(R Z2582 u58 58),Z6406,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u65 Z212 65),Z3713,Z7468,(R u65 Z212 65)⟩,⟨Z1137,Z4673,Z1137,Z1137⟩,⟨Z1972,(R Z5668 u106 106),Z1972,Z1972⟩,⟨(R u53 Z2731 53),(R Z6657 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z464,Z3875,(R (R Z7666 u64 64) u128 128),Z464⟩,⟨Z1322,(R Z4843 u78 78),Z1322,Z1322⟩,⟨Z2081,Z5808,Z2081,Z2081⟩,⟨Z2904,(R (R Z6855 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u79 Z737 79),Z4244,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u79 Z737 79)⟩,⟨(R u62 Z1507 62),(R Z5258 u106 106),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2276,Z6150,Z2276,Z2276⟩,⟨Z3093,Z7038,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3545,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),Z4549,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),Z5526,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2645,Z6470,Z2645,Z2645⟩⟩,⟨⟨(R u79 Z315 79),Z3741,(R Z7518 u46 46),(R u79 Z315 79)⟩,⟨Z1178,Z4697,Z1178,Z1178⟩,⟨Z2009,(R Z5713 u106 106),Z2009,Z2009⟩,⟨(R u117 Z2750 117),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3954,(R Z7719 u46 46),(R u4 Z548 4)⟩,⟨(R u27 Z1344 27),(R (R Z4864 u78 78) u106 106),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R Z2160 u58 58),Z5856,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2932 121),Z6902,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z753 79),Z4288,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5280,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u109 109) u126 126),Z6214,(R (R (R (R Z2397 u78 78) u106 106) u109 109) u126 126),(R (R (R (R Z2397 u78 78) u106 106) u109 109) u126 126)⟩,⟨Z3211,Z7087,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3591,Z7356,(R u4 Z153 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4574 u106 106),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u68 Z1860 68),(R Z5546 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2678,Z6526,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z353 4),Z3789,Z7578,(R u4 Z353 4)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R Z4774 u78 78) u106 106),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2032,Z5746,Z2032,Z2032⟩,⟨Z2806,Z6738,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z587 68),(R Z4016 u78 78),(R Z7759 u46 46),(R u68 Z587 68)⟩,⟨(R u27 Z1398 27),(R Z4891 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2222,Z6002,Z2222,Z2222⟩,⟨(R u121 Z2981 121),(R Z6967 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4376,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u96 Z1649 96),Z5311,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2472,Z6286,Z2472,Z2472⟩,⟨Z3339,Z7135,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3417,Z7195,(R u1 Z16 1)⟩,⟨(R u86 Z901 86),Z4417,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1734,(R Z5373 u106 106),Z1734,Z1734⟩,⟨(R Z2506 u128 128),Z6350,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u68 Z174 68),Z3680,(R Z7440 u46 46),(R u68 Z174 68)⟩,⟨(R u86 Z1122 86),Z4611,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z1950 u46 46),Z5578,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2714,(R (R Z6598 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u65 Z422 65),Z3840,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1294,(R Z4815 u78 78),Z1294,Z1294⟩,⟨Z2066,(R Z5780 u106 106),Z2066,Z2066⟩,⟨(R u117 Z2848 117),(R (R Z6817 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z663,(R Z4213 u106 106),Z7801,Z663⟩,⟨(R Z1472 u61 61),Z5226,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2249,Z6094,Z2249,Z2249⟩,⟨Z3060,(R Z7013 u47 47),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3472,(R Z7261 u46 46),(R u65 Z33 65)⟩,⟨(R Z969 u91 91),Z4528,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1796,Z5405,Z1796,Z1796⟩,⟨Z2602,Z6422,Z2602,Z2602⟩⟩,⟨⟨Z228,Z3721,(R (R Z7482 u64 64) u128 128),Z228⟩,⟨Z1155,Z4678,Z1155,Z1155⟩,⟨Z1976,Z5676,Z1976,Z1976⟩,⟨(R u117 Z2737 117),(R (R Z6669 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3879,(R (R Z7677 u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨Z1328,(R (R Z4849 u78 78) u106 106),Z1328,Z1328⟩,⟨(R u57 (R u45 Z2089 45) 57),Z5815,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,⟨(R Z2909 u128 128),(R Z6870 u46 46),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u79 Z741 79),Z4257,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u79 Z741 79)⟩,⟨(R u96 Z1527 96),Z5264,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2289 u106 106),Z6162,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3100 u128 128),Z7053,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3563,Z7301,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4555 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),Z5531,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2659,Z6486,Z2659,Z2659⟩⟩,⟨⟨(R u79 Z327 79),Z3760,(R Z7542 u46 46),(R u79 Z327 79)⟩,⟨Z1182,Z4707,Z1182,Z1182⟩,⟨Z2013,Z5719,Z2013,Z2013⟩,⟨(R u53 Z2754 53),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z3984 u78 78),(R (R Z7727 u46 46) u47 47),(R u4 Z557 4)⟩,⟨(R u27 Z1351 27),(R Z4870 u78 78),(R u27 Z1351 27),(R u27 Z1351 27)⟩,⟨Z2191,Z5865,Z2191,Z2191⟩,⟨(R u121 Z2936 121),(R Z6928 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z757 79),Z4293,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1594,Z5292,Z1594,Z1594⟩,⟨Z2432,(R Z6224 u47 47),Z2432,Z2432⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7108,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3596,(R Z7366 u46 46),(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),(R Z4579 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1865,Z5552,Z1865,Z1865⟩,⟨Z2690,Z6542,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z367 68),Z3797,Z7586,(R u68 Z367 68)⟩,⟨(R u86 Z1224 86),(R Z4779 u78 78),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2041,(R Z5754 u106 106),Z2041,Z2041⟩,⟨(R u53 Z2810 53),(R Z6745 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z595,(R Z4029 u78 78),(R (R (R Z7765 u46 46) u64 64) u128 128),Z595⟩,⟨(R u96 Z1431 96),(R Z4897 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2228,(R Z6016 u46 46),Z2228,Z2228⟩,⟨(R u57 Z3001 57),Z6976,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4382 u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5333,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6294,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3353,(R (R Z7151 u64 64) u128 128),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,Z7217,(R u65 Z21 65)⟩,⟨Z917,(R Z4473 u106 106),Z917,Z917⟩,⟨Z1744,Z5383,Z1744,Z1744⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6370,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z186 1),Z3691,(R Z7449 u46 46),(R u1 Z186 1)⟩,⟨(R u86 Z1126 86),Z4620,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1961,Z5585,Z1961,Z1961⟩,⟨Z2718,Z6630,Z2718,Z2718⟩⟩,⟨⟨(R u65 Z430 65),Z3860,Z7641,(R u65 Z430 65)⟩,⟨Z1302,(R Z4820 u78 78),Z1302,Z1302⟩,⟨Z2071,(R Z5787 u106 106),Z2071,Z2071⟩,⟨Z2875,(R (R Z6828 u64 64) u128 128),Z2875,Z2875⟩⟩,⟨⟨(R Z675 u46 46),Z4220,(R Z7808 u46 46),(R Z675 u46 46)⟩,⟨Z1485,Z5231,Z1485,Z1485⟩,⟨Z2261,Z6106,Z2261,Z2261⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R Z7026 u64 64) u128 128),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3491,(R Z7275 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),Z4534,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1805,Z5411,Z1805,Z1805⟩,⟨Z2609,(R Z6434 u46 46),Z2609,Z2609⟩⟩,⟨⟨(R u86 Z264 86),Z3727,(R (R Z7488 u64 64) u128 128),(R u86 Z264 86)⟩,⟨Z1161,Z4683,Z1161,Z1161⟩,⟨(R Z1998 u47 47),Z5690,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2741 117),(R Z6678 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z493,Z3883,(R (R (R Z7684 u46 46) u64 64) u128 128),Z493⟩,⟨Z1335,(R Z4854 u78 78),Z1335,Z1335⟩,⟨(R u121 Z2123 121),Z5843,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2921 57),(R Z6879 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z745 79),Z4270,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u79 Z745 79)⟩,⟨Z1553,(R Z5270 u106 106),Z1553,Z1553⟩,⟨Z2293,Z6170,Z2293,Z2293⟩,⟨(R Z3104 u128 128),(R (R Z7067 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3570,(R (R Z7319 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u68 Z1015 68),(R Z4565 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),Z5536,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2665,Z6498,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z339 4),Z3775,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R (R Z1208 u22 22) u32 32),Z4719,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2022,Z5724,Z2022,Z2022⟩,⟨(R u53 Z2759 53),(R Z6727 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z3993 u78 78),(R Z7737 u46 46),(R u4 Z564 4)⟩,⟨(R u27 Z1358 27),(R Z4875 u78 78),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2213,Z5958,Z2213,Z2213⟩,⟨(R u121 Z2940 121),Z6940,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4302,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1634 96),Z5297,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u79 Z2436 79),Z6234,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R Z3260 u128 128),Z7118,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3632,(R (R Z7391 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u86 Z1104 86),(R Z4588 u106 106),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z5556,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨Z2697,(R Z6556 u46 46),Z2697,Z2697⟩⟩,⟨⟨(R u68 Z377 68),Z3806,(R (R Z7596 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z4785 u78 78),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2050,(R Z5758 u106 106),Z2050,Z2050⟩,⟨(R u53 Z2820 53),Z6769,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u45 Z618 45),(R Z4037 u78 78),(R Z7773 u47 47),(R u45 Z618 45)⟩,⟨(R u96 Z1438 96),Z5194,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2235,Z6030,Z2235,Z2235⟩,⟨(R u57 Z3011 57),(R (R Z6981 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z819 1),Z4397,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1663 1),Z5339,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,Z6310,Z2485,Z2485⟩,⟨Z3373,(R Z7160 u47 47),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3385,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z859,Z4403,Z859,Z859⟩,⟨(R u65 Z1698 65),Z5362,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2495,Z6330,Z2495,Z2495⟩⟩,⟨⟨(R u68 Z167 68),Z3642,(R (R Z7410 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u86 Z1114 86),Z4600,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u117 Z1913 117),Z5569,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2703,(R (R Z6568 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨(R u1 Z389 1),Z3828,(R (R Z7617 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R Z4792 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2058,(R Z5771 u106 106),Z2058,Z2058⟩,⟨(R u117 Z2835 117),Z6784,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4047 u78 78),(R Z7787 u46 46),(R (R Z650 u78 78) u109 109)⟩,⟨Z1450,Z5203,Z1450,Z1450⟩,⟨Z2240,Z6058,Z2240,Z2240⟩,⟨(R u121 Z3026 121),(R Z6997 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3441,Z7242,(R u65 Z26 65)⟩,⟨Z947,Z4501,Z947,Z947⟩,⟨(R Z1763 u106 106),Z5397,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2560,Z6394,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z206 65),Z3708,(R (R Z7460 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1132,Z4662,Z1132,Z1132⟩,⟨Z1968,(R Z5665 u106 106),Z1968,Z1968⟩,⟨(R u53 Z2726 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z459,Z3868,(R Z7656 u46 46),Z459⟩,⟨(R Z1313 u58 58),(R (R Z4839 u78 78) u106 106),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2078,Z5802,Z2078,Z2078⟩,⟨(R Z2885 u64 64),(R (R Z6847 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u79 Z734 79),Z4237,(R (R Z7822 u64 64) u128 128),(R u79 Z734 79)⟩,⟨Z1499,Z5249,Z1499,Z1499⟩,⟨Z2273,Z6130,Z2273,Z2273⟩,⟨Z3087,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3538,(R Z7283 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),Z4540,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1816,(R Z5522 u106 106),Z1816,Z1816⟩,⟨Z2634,(R (R Z6448 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R Z303 u15 15),Z3737,(R Z7508 u46 46),(R Z303 u15 15)⟩,⟨Z1172,Z4693,Z1172,Z1172⟩,⟨Z2005,(R Z5710 u106 106),Z2005,Z2005⟩,⟨(R u117 Z2747 117),(R (R Z6690 u46 46) u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u79 Z532 79),Z3906,Z7699,(R u79 Z532 79)⟩,⟨Z1340,(R (R Z4861 u78 78) u106 106),Z1340,Z1340⟩,⟨Z2151,Z5851,Z2151,Z2151⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z6898 u47 47),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u79 Z750 79),Z4278,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u79 Z750 79)⟩,⟨(R u96 Z1581 96),(R Z5276 u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z6194,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R Z7078 u46 46),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3585,(R (R Z7342 u64 64) u128 128),(R u4 Z150 4)⟩,⟨(R u53 Z1043 53),(R Z4570 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1854 68),(R Z5542 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2670,(R Z6520 u46 46),Z2670,Z2670⟩⟩,⟨⟨(R u4 Z347 4),Z3784,(R Z7575 u47 47),(R u4 Z347 4)⟩,⟨Z1215,(R Z4768 u78 78),Z1215,Z1215⟩,⟨Z2028,Z5742,Z2028,Z2028⟩,⟨(R u117 Z2785 117),Z6733,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4009 u78 78) u106 106),(R Z7755 u46 46),(R u68 Z581 68)⟩,⟨Z1394,(R Z4888 u78 78),Z1394,Z1394⟩,⟨Z2219,Z5978,Z2219,Z2219⟩,⟨(R u121 Z2945 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z784 u32 32),Z4312,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1643 96),Z5306,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u79 Z2447 79),Z6274,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3331,Z7128,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,(R Z7184 u46 46),(R u1 Z12 1)⟩,⟨(R Z887 u22 22),Z4408,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1720,Z5369,Z1720,Z1720⟩,⟨(R Z2503 u128 128),(R (R Z6345 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u68 Z171 68),Z3671,Z7428,(R u68 Z171 68)⟩,⟨(R u86 Z1118 86),Z4608,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z1945 u46 46),Z5574,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2709,(R Z6592 u47 47),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z415 65),Z3835,(R (R Z7626 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R Z4796 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2062,(R Z5776 u106 106),Z2062,Z2062⟩,⟨(R u117 Z2845 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z657,Z4200,(R (R Z7796 u64 64) u128 128),Z657⟩,⟨(R Z1469 u61 61),Z5223,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2245,Z6078,Z2245,Z2245⟩,⟨(R u121 Z3037 121),(R Z7005 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3469,(R Z7253 u46 46),(R u65 Z30 65)⟩,⟨Z966,(R Z4516 u106 106),Z966,Z966⟩,⟨Z1787,Z5402,Z1787,Z1787⟩,⟨(R Z2585 u58 58),Z6410,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u65 Z218 65),Z3716,(R (R Z7473 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1143,Z4674,Z1143,Z1143⟩,⟨Z1973,(R Z5669 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2732 53),(R Z6658 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z466,Z3876,(R (R Z7672 u64 64) u128 128),Z466⟩,⟨Z1325,(R Z4845 u78 78),Z1325,Z1325⟩,⟨Z2082,Z5810,Z2082,Z2082⟩,⟨(R Z2906 u128 128),(R Z6859 u46 46),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u79 Z738 79),Z4249,(R (R Z7832 u64 64) u128 128),(R u79 Z738 79)⟩,⟨(R u62 Z1510 62),Z5259,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2278,(R Z6153 u46 46),Z2278,Z2278⟩,⟨Z3094,Z7042,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3547,(R (R (R Z7291 u47 47) u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),Z4550,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),Z5527,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2646,(R Z6478 u46 46),Z2646,Z2646⟩⟩,⟨⟨(R u79 Z316 79),Z3756,Z7520,(R u79 Z316 79)⟩,⟨Z1179,Z4698,Z1179,Z1179⟩,⟨Z2010,(R Z5714 u106 106),Z2010,Z2010⟩,⟨(R u117 Z2751 117),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3963,(R (R Z7722 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R u27 Z1346 27),(R (R Z4865 u78 78) u106 106),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5857,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2933 121),Z6910,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z754 79),Z4289,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u96 Z1588 96),Z5281,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u126 126),(R Z6218 u46 46),(R (R (R Z2398 u78 78) u109 109) u126 126),(R (R (R Z2398 u78 78) u109 109) u126 126)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7091 u46 46),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3593,(R Z7358 u46 46),(R u4 Z154 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4576 u106 106),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u68 Z1862 68),(R Z5547 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2680,(R (R Z6530 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u68 Z361 68),Z3792,Z7582,(R u68 Z361 68)⟩,⟨(R u86 Z1221 86),(R Z4775 u78 78),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2033,Z5747,Z2033,Z2033⟩,⟨(R u53 Z2807 53),Z6739,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4024 u78 78),(R Z7760 u47 47),(R u68 Z589 68)⟩,⟨(R u27 Z1403 27),(R Z4893 u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2223,Z6006,Z2223,Z2223⟩,⟨(R (R Z2998 u106 106) u126 126),(R Z6968 u47 47),(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z793 79),Z4378,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u96 Z1653 96),Z5328,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6289 u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3341,(R (R Z7136 u64 64) u128 128),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3418,(R Z7198 u46 46),(R u1 Z17 1)⟩,⟨(R u86 Z903 86),Z4418,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1735,(R Z5375 u106 106),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6354,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z175,Z3682,(R (R Z7443 u64 64) u128 128),Z175⟩,⟨(R u86 Z1123 86),Z4612,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1951,Z5580,Z1951,Z1951⟩,⟨Z2715,Z6602,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z424 65),Z3854,(R (R Z7632 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1296,(R (R Z4816 u78 78) u106 106),Z1296,Z1296⟩,⟨Z2067,(R Z5782 u106 106),Z2067,Z2067⟩,⟨Z2857,Z6823,Z2857,Z2857⟩⟩,⟨⟨Z664,(R Z4214 u106 106),(R (R Z7802 u64 64) u128 128),Z664⟩,⟨(R Z1473 u61 61),Z5228,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2252,(R (R Z6098 u64 64) u128 128),Z2252,Z2252⟩,⟨Z3062,(R (R Z7015 u64 64) u128 128),Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3473,(R (R Z7264 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z970,Z4529,Z970,Z970⟩,⟨Z1799,Z5407,Z1799,Z1799⟩,⟨Z2606,Z6425,Z2606,Z2606⟩⟩,⟨⟨(R Z249 u22 22),Z3722,(R (R Z7483 u46 46) u47 47),(R Z249 u22 22)⟩,⟨Z1156,Z4679,Z1156,Z1156⟩,⟨Z1977,Z5677,Z1977,Z1977⟩,⟨(R u117 Z2738 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3880,(R Z7678 u46 46),(R Z490 u106 106)⟩,⟨Z1329,(R Z4850 u78 78),Z1329,Z1329⟩,⟨(R u57 (R u45 Z2095 45) 57),Z5839,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R Z2910 u128 128),(R (R Z6873 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u79 Z742 79),Z4258,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u79 Z742 79)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5265,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R Z2290 u106 106),(R (R Z6165 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3101 u128 128),Z7058,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3566,(R Z7303 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4562 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),(R Z5532 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2660,(R (R Z6490 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨Z330,Z3761,Z7550,Z330⟩,⟨Z1192,Z4708,Z1192,Z1192⟩,⟨Z2014,Z5720,Z2014,Z2014⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R Z6710 u64 64) u128 128),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3985 u78 78),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R u27 Z1352 27),(R Z4871 u78 78),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2198,Z5867,Z2198,Z2198⟩,⟨(R u121 Z2937 121),(R Z6929 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z758,Z4294,Z758,Z758⟩,⟨(R u79 Z1595 79),Z5293,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2433,Z6226,Z2433,Z2433⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7114 u46 46),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3603,(R (R Z7369 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u117 Z1067 117),(R Z4585 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,Z5553,Z1871,Z1871⟩,⟨Z2692,Z6546,Z2692,Z2692⟩⟩,⟨⟨(R u68 Z371 68),Z3799,(R (R Z7587 u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u96 Z1226 96),(R Z4780 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2044,(R Z5755 u106 106),Z2044,Z2044⟩,⟨(R u53 Z2817 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z599,(R Z4032 u78 78),(R Z7766 u47 47),Z599⟩,⟨(R u96 Z1432 96),(R Z4898 u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2230,(R Z6018 u47 47),Z2230,Z2230⟩,⟨(R u57 Z3002 57),(R Z6978 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z811,(R Z4384 u106 106),Z811,Z811⟩,⟨(R (R u96 Z1657 96) u128 128),Z5335,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2481,Z6298,Z2481,Z2481⟩,⟨Z3355,Z7156,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3425,Z7221,(R u65 Z22 65)⟩,⟨(R u27 Z926 27),Z4490,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1750,Z5385,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6374,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z187 1),Z3692,(R Z7450 u47 47),(R u1 Z187 1)⟩,⟨(R u86 Z1127 86),Z4652,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1962,(R Z5653 u106 106),Z1962,Z1962⟩,⟨(R u53 Z2721 53),Z6634,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3861,(R (R Z7642 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1305,(R Z4822 u78 78),Z1305,Z1305⟩,⟨Z2072,Z5797,Z2072,Z2072⟩,⟨Z2878,(R Z6835 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R Z677 u46 46),Z4228,(R (R Z7812 u46 46) u47 47),(R Z677 u46 46)⟩,⟨Z1495,Z5232,Z1495,Z1495⟩,⟨Z2264,Z6110,Z2264,Z2264⟩,⟨(R (R Z3075 u58 58) u64 64),(R Z7027 u46 46),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3493,(R (R Z7277 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),Z4536,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1808,Z5412,Z1808,Z1808⟩,⟨Z2610,(R Z6438 u47 47),Z2610,Z2610⟩⟩,⟨⟨(R u86 Z270 86),Z3729,Z7495,(R u86 Z270 86)⟩,⟨Z1162,Z4689,Z1162,Z1162⟩,⟨Z2000,Z5701,Z2000,Z2000⟩,⟨(R u117 Z2742 117),Z6682,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u27 Z503 27),Z3884,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u27 Z503 27)⟩,⟨Z1336,(R Z4855 u78 78),Z1336,Z1336⟩,⟨(R u121 Z2125 121),Z5844,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z746 79),Z4271,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u79 Z746 79)⟩,⟨(R u27 Z1564 27),(R Z5271 u106 106),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2294 u106 106),Z6174,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7071,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3575,Z7322,(R u4 Z146 4)⟩,⟨(R u68 Z1016 68),(R Z4566 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),Z5537,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2666,Z6502,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z340 4),Z3776,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z4720,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2024,Z5734,Z2024,Z2024⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z6728 u47 47),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u4 Z566 4),(R Z3996 u78 78),(R Z7738 u47 47),(R u4 Z566 4)⟩,⟨(R u27 Z1363 27),(R Z4883 u78 78),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2214 u47 47),Z5962,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2941 121),(R Z6942 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z780 u15 15),Z4303,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u96 Z1635 96),Z5299,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u79 Z2437 79),Z6250,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R Z3261 u128 128),(R Z7124 u46 46),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3633,(R (R Z7392 u46 46) u47 47),(R u68 Z163 68)⟩,⟨(R u86 Z1105 86),Z4595,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u117 Z1900 117),Z5558,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2698,(R Z6558 u47 47),Z2698,Z2698⟩⟩,⟨⟨(R u68 Z378 68),Z3809,Z7599,(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),(R Z4787 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2052,(R Z5760 u106 106),Z2052,Z2052⟩,⟨(R u53 Z2821 53),(R Z6775 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u45 Z619 45),(R Z4039 u78 78),(R Z7778 u46 46),(R u45 Z619 45)⟩,⟨(R u96 Z1439 96),Z5197,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2236,Z6034,Z2236,Z2236⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6986,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4398,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1668 1),Z5352,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2487,Z6314,Z2487,Z2487⟩,⟨Z3375,(R (R Z7162 u64 64) u128 128),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3386,(R (R (R Z7171 u47 47) u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z864,Z4404,Z864,Z864⟩,⟨(R u65 Z1700 65),Z5364,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2498,(R Z6334 u46 46),Z2498,Z2498⟩⟩,⟨⟨(R u68 Z168 68),Z3644,(R Z7419 u46 46),(R u68 Z168 68)⟩,⟨(R u86 Z1115 86),Z4601,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1924,Z5571,Z1924,Z1924⟩,⟨Z2704,Z6578,Z2704,Z2704⟩⟩,⟨⟨(R u1 Z392 1),Z3829,(R Z7619 u46 46),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R Z4793 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2059,(R Z5773 u106 106),Z2059,Z2059⟩,⟨(R u117 Z2836 117),Z6787,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z653,(R Z4048 u78 78),(R (R Z7790 u64 64) u128 128),Z653⟩,⟨Z1455,Z5204,Z1455,Z1455⟩,⟨Z2241,Z6062,Z2241,Z2241⟩,⟨(R u121 Z3027 121),(R Z6998 u47 47),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3451,(R Z7244 u46 46),(R u65 Z27 65)⟩,⟨Z950,Z4509,Z950,Z950⟩,⟨(R Z1764 u106 106),Z5398,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2576,(R (R Z6398 u64 64) u128 128),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z207 65),Z3710,(R Z7464 u46 46),(R u65 Z207 65)⟩,⟨Z1134,Z4663,Z1134,Z1134⟩,⟨Z1970,(R Z5666 u106 106),Z1970,Z1970⟩,⟨(R u53 Z2728 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z461,Z3873,(R (R Z7659 u64 64) u128 128),Z461⟩,⟨Z1316,(R Z4840 u78 78),Z1316,Z1316⟩,⟨Z2079,Z5804,Z2079,Z2079⟩,⟨Z2895,(R Z6852 u46 46),Z2895,Z2895⟩⟩,⟨⟨(R u79 Z735 79),Z4238,(R Z7824 u47 47),(R u79 Z735 79)⟩,⟨Z1500,Z5251,Z1500,Z1500⟩,⟨Z2274,Z6142,Z2274,Z2274⟩,⟨Z3088,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3540,(R (R Z7286 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),Z4541,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1817,Z5523,Z1817,Z1817⟩,⟨Z2635,Z6450,Z2635,Z2635⟩⟩,⟨⟨(R Z306 u15 15),Z3738,(R Z7509 u47 47),(R Z306 u15 15)⟩,⟨Z1176,Z4694,Z1176,Z1176⟩,⟨Z2007,(R Z5711 u106 106),Z2007,Z2007⟩,⟨(R u117 Z2748 117),(R Z6694 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3930,Z7700,(R Z543 u91 91)⟩,⟨(R u27 Z1342 27),(R (R Z4862 u78 78) u106 106),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5853,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2930 121),Z6899,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z751 79),Z4280,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5278,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R (R (R Z2395 u106 106) u109 109) u126 126),Z6206,(R (R (R Z2395 u106 106) u109 109) u126 126),(R (R (R Z2395 u106 106) u109 109) u126 126)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7079 u47 47),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3586,(R Z7349 u46 46),(R u4 Z151 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4572 u106 106),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u68 Z1857 68),(R Z5544 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2671,(R Z6522 u47 47),Z2671,Z2671⟩⟩,⟨⟨(R u4 Z351 4),Z3786,Z7576,(R u4 Z351 4)⟩,⟨(R u96 Z1216 96),(R Z4770 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2029,Z5743,Z2029,Z2029⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6734,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4011 u78 78) u106 106),(R Z7756 u47 47),(R u68 Z583 68)⟩,⟨(R u27 Z1396 27),(R Z4889 u78 78),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2220,Z5986,Z2220,Z2220⟩,⟨(R u121 Z2974 121),Z6964,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4373,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u96 Z1644 96),Z5307,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2448 u109 109),(R Z6278 u46 46),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3335,Z7131,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3413,(R (R Z7187 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z888,Z4410,Z888,Z888⟩,⟨Z1724,Z5370,Z1724,Z1724⟩,⟨(R Z2504 u128 128),(R (R Z6346 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u68 Z172 68),Z3675,(R Z7430 u46 46),(R u68 Z172 68)⟩,⟨(R u86 Z1119 86),Z4609,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z1948 u46 46),Z5576,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2710,Z6594,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z418 65),Z3837,(R (R Z7627 u46 46) u47 47),(R u65 Z418 65)⟩,⟨(R Z1282 u91 91),(R Z4798 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2064,(R Z5778 u106 106),Z2064,Z2064⟩,⟨(R u117 Z2846 117),(R Z6802 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z658,Z4206,(R Z7799 u46 46),Z658⟩,⟨(R Z1470 u61 61),Z5224,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2247,Z6082,Z2247,Z2247⟩,⟨(R u121 Z3039 121),Z7007,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3470,(R (R Z7256 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R Z967 u91 91),Z4520,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1788,Z5403,Z1788,Z1788⟩,⟨Z2598,Z6414,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z219 65),Z3718,(R (R Z7478 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1146,Z4676,Z1146,Z1146⟩,⟨Z1974,(R Z5671 u106 106),Z1974,Z1974⟩,⟨(R u53 Z2735 53),(R Z6662 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z469,Z3877,(R Z7674 u46 46),Z469⟩,⟨Z1326,(R Z4846 u78 78),Z1326,Z1326⟩,⟨Z2083,Z5811,Z2083,Z2083⟩,⟨(R Z2907 u128 128),(R Z6865 u46 46),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u79 Z739 79),Z4250,(R Z7834 u47 47),(R u79 Z739 79)⟩,⟨(R u62 Z1519 62),Z5261,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2285,(R Z6154 u46 46),Z2285,Z2285⟩,⟨Z3098,(R Z7049 u46 46),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3548,(R (R Z7292 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),Z4552,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),Z5528,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2649,(R Z6480 u46 46),Z2649,Z2649⟩⟩,⟨⟨Z317,Z3758,(R Z7527 u46 46),Z317⟩,⟨Z1180,Z4705,Z1180,Z1180⟩,⟨Z2011,(R Z5716 u106 106),Z2011,Z2011⟩,⟨(R u117 Z2752 117),(R Z6702 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3970,(R Z7723 u46 46),(R u4 Z554 4)⟩,⟨(R u27 Z1347 27),(R (R Z4867 u78 78) u106 106),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5859,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2934 121),(R Z6914 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z755 79),Z4290,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5282,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R (R (R (R Z2399 u78 78) u106 106) u109 109) u126 126),(R Z6220 u46 46),(R (R (R (R Z2399 u78 78) u106 106) u109 109) u126 126),(R (R (R (R Z2399 u78 78) u106 106) u109 109) u126 126)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7094 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3594,(R Z7359 u47 47),(R u4 Z155 4)⟩,⟨(R u117 Z1062 117),(R Z4577 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1863 68),(R Z5548 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2681,(R (R Z6532 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z365 68),Z3793,Z7583,(R u68 Z365 68)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z4777 u78 78),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2036,Z5749,Z2036,Z2036⟩,⟨(R u53 Z2808 53),Z6740,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4025 u78 78),(R (R Z7762 u64 64) u128 128),(R u68 Z590 68)⟩,⟨(R u27 Z1404 27),(R Z4894 u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2224,Z6010,Z2224,Z2224⟩,⟨Z2999,Z6969,Z2999,Z2999⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4380,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5329,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z6290 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3351,(R Z7141 u46 46),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3420,(R (R Z7201 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u86 Z908 86),Z4419,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1736,(R Z5378 u106 106),Z1736,Z1736⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6358,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z176 1),Z3683,Z7444,(R u1 Z176 1)⟩,⟨(R u86 Z1124 86),Z4617,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1954,Z5581,Z1954,Z1954⟩,⟨Z2716,Z6606,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z427 65),Z3858,(R Z7639 u46 46),(R u65 Z427 65)⟩,⟨Z1299,(R Z4817 u78 78),Z1299,Z1299⟩,⟨Z2068,(R Z5783 u106 106),Z2068,Z2068⟩,⟨Z2859,(R Z6825 u46 46),Z2859,Z2859⟩⟩,⟨⟨Z666,(R Z4216 u106 106),(R Z7805 u47 47),Z666⟩,⟨Z1479,Z5229,Z1479,Z1479⟩,⟨Z2254,(R (R Z6100 u64 64) u128 128),Z2254,Z2254⟩,⟨Z3072,(R Z7018 u46 46),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3488,(R (R Z7271 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),Z4530,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1802,Z5408,Z1802,Z1802⟩,⟨Z2607,Z6426,Z2607,Z2607⟩⟩,⟨⟨Z250,Z3725,(R (R (R Z7485 u46 46) u64 64) u128 128),Z250⟩,⟨Z1158,Z4680,Z1158,Z1158⟩,⟨Z1984,Z5679,Z1984,Z1984⟩,⟨(R u117 Z2739 117),(R Z6673 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3881,(R (R Z7681 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨Z1330,(R Z4852 u78 78),Z1330,Z1330⟩,⟨(R u57 Z2097 57),Z5840,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2911 u128 128),(R (R Z6877 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u79 Z743 79),Z4265,(R (R Z7842 u64 64) u128 128),(R u79 Z743 79)⟩,⟨(R u86 Z1531 86),Z5267,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R Z2291 u106 106),(R (R Z6166 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3102,Z7062,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3568,(R Z7304 u47 47),(R u4 Z143 4)⟩,⟨(R u68 Z1012 68),(R Z4563 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),Z5533,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2661,(R (R Z6492 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨Z334,Z3762,(R Z7553 u46 46),Z334⟩,⟨(R (R Z1203 u22 22) u32 32),Z4717,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2020,Z5721,Z2020,Z2020⟩,⟨(R u53 Z2756 53),Z6716,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z3986 u78 78),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R u27 Z1353 27),(R Z4872 u78 78),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R Z2210 u47 47),Z5870,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2938 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z771,Z4297,Z771,Z771⟩,⟨(R u79 Z1599 79),Z5294,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u79 Z2434 79),(R (R Z6230 u64 64) u128 128),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R Z3258 u128 128),(R Z7115 u47 47),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3613,(R Z7384 u46 46),(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),(R Z4586 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),Z5554,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2693,Z6550,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z372 68),Z3801,Z7588,(R u68 Z372 68)⟩,⟨(R u96 Z1228 96),(R Z4781 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2045,(R Z5756 u106 106),Z2045,Z2045⟩,⟨(R u53 Z2818 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z607,(R Z4034 u78 78),(R (R (R Z7767 u47 47) u64 64) u128 128),Z607⟩,⟨(R u96 Z1433 96),(R Z4900 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2233,Z6022,Z2233,Z2233⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6979 u47 47),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4388,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5336,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2482,Z6302,Z2482,Z2482⟩,⟨Z3357,(R (R Z7157 u64 64) u128 128),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,(R (R Z7226 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u27 Z928 27),Z4493,(R u27 Z928 27),(R u27 Z928 27)⟩,⟨(R Z1760 u106 106),Z5386,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6378,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z192 1),Z3694,Z7451,(R u1 Z192 1)⟩,⟨(R u86 Z1128 86),Z4653,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1963,Z5654,Z1963,Z1963⟩,⟨(R u53 Z2722 53),(R Z6638 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z436,Z3862,(R Z7648 u46 46),Z436⟩,⟨(R Z1310 u58 58),(R Z4823 u78 78),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2073,Z5798,Z2073,Z2073⟩,⟨(R Z2880 u64 64),(R (R Z6838 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z678 u46 46),Z4230,(R (R (R Z7814 u46 46) u64 64) u128 128),(R Z678 u46 46)⟩,⟨Z1496,Z5234,Z1496,Z1496⟩,⟨Z2266,Z6114,Z2266,Z2266⟩,⟨(R Z3076 u58 58),(R Z7028 u47 47),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3495,(R Z7279 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),Z4537,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1813,Z5414,Z1813,Z1813⟩,⟨Z2611,(R Z6440 u47 47),Z2611,Z2611⟩⟩,⟨⟨(R Z276 u78 78),Z3732,(R (R Z7500 u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1163,Z4690,Z1163,Z1163⟩,⟨(R Z2001 u47 47),Z5704,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2743 117),(R (R Z6685 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3885,Z7688,(R Z515 u15 15)⟩,⟨Z1337,(R Z4856 u78 78),Z1337,Z1337⟩,⟨(R (R Z2131 u106 106) u109 109),Z5846,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2926 57),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z747 79),Z4272,(R (R Z7849 u46 46) u47 47),(R u79 Z747 79)⟩,⟨(R u27 Z1566 27),(R Z5272 u106 106),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z6178,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7072,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3577,(R (R Z7331 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1023,(R Z4567 u106 106),Z1023,Z1023⟩,⟨(R u68 Z1848 68),Z5538,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2667,Z6506,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z341 4),Z3778,(R (R Z7566 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R u86 Z1211 86),Z4725,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2025,Z5735,Z2025,Z2025⟩,⟨(R u117 Z2780 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4001 u78 78),(R (R Z7740 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R u27 Z1364 27),(R Z4884 u78 78),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2215 u47 47),Z5966,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2942 121),(R (R Z6945 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4309,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u96 Z1637 96),Z5300,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2444,Z6254,Z2444,Z2444⟩,⟨Z3263,(R Z7125 u47 47),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3637,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u86 Z1108 86),Z4596,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u117 Z1903 117),Z5566,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2699,Z6562,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z379 68),Z3823,(R Z7601 u46 46),(R u68 Z379 68)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z4788 u78 78),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2053,(R Z5768 u106 106),Z2053,Z2053⟩,⟨(R u53 Z2822 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4040 u78 78),(R (R Z7781 u64 64) u128 128),(R Z620 u15 15)⟩,⟨(R Z1444 u91 91),Z5199,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2237,Z6042,Z2237,Z2237⟩,⟨(R u57 Z3013 57),(R Z6989 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4400,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R Z5353 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,Z6318,Z2489,Z2489⟩,⟨Z3380,(R Z7164 u47 47),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3388,(R (R Z7172 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z879,Z4405,Z879,Z879⟩,⟨Z1706,Z5366,Z1706,Z1706⟩,⟨(R Z2501 u128 128),(R Z6338 u47 47),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u68 Z169 68),Z3647,(R (R Z7422 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u86 Z1116 86),Z4604,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1925,Z5572,Z1925,Z1925⟩,⟨Z2706,(R Z6586 u46 46),Z2706,Z2706⟩⟩,⟨⟨(R u1 Z398 1),Z3830,(R (R Z7622 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),(R Z4794 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2060,(R Z5774 u106 106),Z2060,Z2060⟩,⟨(R u117 Z2843 117),(R Z6789 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z654,Z4190,(R (R (R Z7793 u46 46) u64 64) u128 128),Z654⟩,⟨Z1459,Z5205,Z1459,Z1459⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨(R u121 Z3028 121),Z6999,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3456,(R (R Z7247 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z956,Z4510,Z956,Z956⟩,⟨Z1765,Z5399,Z1765,Z1765⟩,⟨(R Z2581 u58 58),Z6402,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u65 Z208 65),Z3712,(R (R Z7467 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1135,Z4672,Z1135,Z1135⟩,⟨Z1971,(R Z5667 u106 106),Z1971,Z1971⟩,⟨(R u53 Z2729 53),Z6654,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z462,Z3874,Z7661,Z462⟩,⟨Z1317,(R Z4842 u78 78),Z1317,Z1317⟩,⟨Z2080,Z5806,Z2080,Z2080⟩,⟨Z2901,(R Z6853 u47 47),Z2901,Z2901⟩⟩,⟨⟨(R u79 Z736 79),Z4242,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u79 Z736 79)⟩,⟨Z1506,Z5257,Z1506,Z1506⟩,⟨Z2275,Z6146,Z2275,Z2275⟩,⟨Z3092,(R (R Z7036 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3543,(R (R Z7287 u46 46) u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),Z4544,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1818,Z5525,Z1818,Z1818⟩,⟨Z2639,Z6454,Z2639,Z2639⟩⟩,⟨⟨(R Z307 u15 15),Z3739,Z7510,(R Z307 u15 15)⟩,⟨Z1177,Z4696,Z1177,Z1177⟩,⟨Z2008,(R Z5712 u106 106),Z2008,Z2008⟩,⟨(R u117 Z2749 117),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z546,(R Z3934 u106 106),(R (R Z7704 u64 64) u128 128),Z546⟩,⟨(R u27 Z1343 27),(R (R Z4863 u78 78) u106 106),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5854,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2931 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z752 79),Z4286,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u96 Z1583 96),Z5279,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z6210,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R (R Z7081 u64 64) u128 128),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3589,(R (R Z7352 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4573 u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u68 Z1859 68),(R Z5545 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2677,(R Z6524 u47 47),Z2677,Z2677⟩⟩,⟨⟨(R u4 Z352 4),Z3787,(R (R Z7577 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R u96 Z1217 96),(R Z4773 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2030,Z5744,Z2030,Z2030⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6737,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4012 u78 78) u106 106),(R (R Z7758 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u27 Z1397 27),(R Z4890 u78 78),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2221,Z5990,Z2221,Z2221⟩,⟨(R u121 Z2976 121),Z6965,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u79 Z791 79),Z4374,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u96 Z1646 96),Z5309,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2454,(R Z6282 u47 47),Z2454,Z2454⟩,⟨Z3337,(R Z7133 u46 46),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3415,Z7191,(R u1 Z15 1)⟩,⟨(R u86 Z895 86),Z4412,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1729,Z5372,Z1729,Z1729⟩,⟨(R Z2505 u128 128),(R (R Z6348 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u68 Z173 68),Z3677,(R (R Z7433 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u86 Z1121 86),Z4610,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z1949 u46 46),Z5577,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2713,(R (R Z6597 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨(R u65 Z421 65),Z3839,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1288,(R Z4814 u78 78),Z1288,Z1288⟩,⟨Z2065,(R Z5779 u106 106),Z2065,Z2065⟩,⟨(R u117 Z2847 117),(R Z6814 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z660,Z4210,(R Z7800 u47 47),Z660⟩,⟨(R Z1471 u61 61),(R Z5225 u106 106),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2248,(R Z6086 u46 46),Z2248,Z2248⟩,⟨Z3052,(R (R Z7008 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3471,Z7259,(R u65 Z32 65)⟩,⟨(R Z968 u91 91),Z4526,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1789,Z5404,Z1789,Z1789⟩,⟨Z2601,Z6418,Z2601,Z2601⟩⟩,⟨⟨Z225,Z3719,(R Z7479 u46 46),Z225⟩,⟨Z1151,Z4677,Z1151,Z1151⟩,⟨Z1975,Z5675,Z1975,Z1975⟩,⟨(R (R u53 Z2736 53) u61 61),Z6666,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R Z487 u78 78),Z3878,Z7676,(R Z487 u78 78)⟩,⟨Z1327,(R Z4848 u78 78),Z1327,Z1327⟩,⟨(R u57 Z2086 57),Z5813,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2908,(R (R Z6868 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u79 Z740 79),Z4252,(R (R Z7837 u46 46) u47 47),(R u79 Z740 79)⟩,⟨(R (R Z1521 u22 22) u32 32),Z5263,(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨Z2287,(R Z6158 u47 47),Z2287,Z2287⟩,⟨(R Z3099 u128 128),(R (R Z7052 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3550,Z7297,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4553 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),Z5529,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2658,(R Z6482 u47 47),Z2658,Z2658⟩⟩,⟨⟨(R u79 Z322 79),Z3759,(R (R Z7530 u64 64) u128 128),(R u79 Z322 79)⟩,⟨Z1181,Z4706,Z1181,Z1181⟩,⟨Z2012,Z5718,Z2012,Z2012⟩,⟨Z2753,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z555 4),(R Z3982 u78 78),(R (R Z7726 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R u27 Z1349 27),(R Z4869 u78 78),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2189,Z5861,Z2189,Z2189⟩,⟨(R u121 Z2935 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z756 79),Z4291,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u79 Z1593 79),Z5284,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z6222 u47 47),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7106 u64 64) u128 128),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3595,(R (R Z7361 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u117 Z1064 117),(R Z4578 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1864 68),(R Z5550 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2689,Z6534,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z366 68),Z3795,(R Z7585 u47 47),(R u68 Z366 68)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z4778 u78 78),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2038,Z5751,Z2038,Z2038⟩,⟨(R u53 Z2809 53),(R Z6744 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4028 u78 78),(R (R Z7763 u46 46) u47 47),(R u68 Z592 68)⟩,⟨(R Z1420 u32 32),(R Z4895 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2225,(R Z6014 u46 46),Z2225,Z2225⟩,⟨(R u57 Z3000 57),(R (R Z6970 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4381 u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5331,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6292 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3352,(R (R Z7144 u64 64) u128 128),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,(R (R Z7214 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z914,Z4420,Z914,Z914⟩,⟨Z1739,(R Z5381 u106 106),Z1739,Z1739⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6362,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z180 1),Z3684,Z7447,(R u1 Z180 1)⟩,⟨(R u86 Z1125 86),Z4619,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1959,Z5583,Z1959,Z1959⟩,⟨Z2717,(R (R Z6626 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u65 Z428 65),Z3859,(R Z7640 u47 47),(R u65 Z428 65)⟩,⟨Z1300,(R Z4819 u78 78),Z1300,Z1300⟩,⟨Z2070,(R Z5785 u106 106),Z2070,Z2070⟩,⟨Z2871,(R Z6826 u47 47),Z2871,Z2871⟩⟩,⟨⟨Z669,Z4218,(R (R Z7807 u64 64) u128 128),Z669⟩,⟨Z1481,Z5230,Z1481,Z1481⟩,⟨Z2258,Z6102,Z2258,Z2258⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z7021 u64 64) u128 128),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3489,(R Z7274 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),Z4533,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,Z5409,Z1803,Z1803⟩,⟨Z2608,Z6430,Z2608,Z2608⟩⟩,⟨⟨(R Z254 u22 22),Z3726,(R (R (R Z7487 u47 47) u64 64) u128 128),(R Z254 u22 22)⟩,⟨Z1160,Z4682,Z1160,Z1160⟩,⟨Z1990,Z5687,Z1990,Z1990⟩,⟨(R u117 Z2740 117),(R Z6674 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3882,(R (R Z7682 u46 46) u47 47),(R (R Z492 u78 78) u106 106)⟩,⟨Z1334,(R Z4853 u78 78),Z1334,Z1334⟩,⟨(R u57 (R u45 Z2102 45) 57),Z5842,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u57 Z2920 57),(R (R Z6878 u46 46) u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z744 79),Z4269,(R (R Z7843 u46 46) u47 47),(R u79 Z744 79)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z5268 u106 106),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R Z2292 u106 106),(R (R Z6168 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3103 u128 128),(R Z7064 u46 46),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3569,(R (R Z7306 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u68 Z1013 68),(R Z4564 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),Z5535,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2663,Z6494,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z335 4),Z3763,(R (R Z7561 u46 46) u47 47),(R u4 Z335 4)⟩,⟨(R Z1207 u32 32),Z4718,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2021,Z5722,Z2021,Z2021⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6719,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u4 Z563 4),(R Z3988 u78 78),Z7735,(R u4 Z563 4)⟩,⟨(R u27 Z1355 27),(R Z4873 u78 78),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R Z2212 u47 47),Z5954,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2939 121),Z6934,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z773,Z4298,Z773,Z773⟩,⟨(R u96 Z1633 96),Z5295,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2435,(R (R Z6232 u64 64) u128 128),Z2435,Z2435⟩,⟨(R Z3259 u128 128),(R (R Z7117 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3620,(R (R Z7387 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u86 Z1103 86),(R Z4587 u106 106),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5555,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2694,(R Z6554 u46 46),Z2694,Z2694⟩⟩,⟨⟨(R u68 Z373 68),Z3803,(R Z7593 u46 46),(R u68 Z373 68)⟩,⟨Z1235,(R Z4783 u78 78),Z1235,Z1235⟩,⟨Z2047,(R Z5757 u106 106),Z2047,Z2047⟩,⟨(R u53 Z2819 53),Z6764,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u45 Z609 45),(R Z4036 u78 78),(R (R Z7768 u64 64) u128 128),(R u45 Z609 45)⟩,⟨Z1435,(R Z4902 u78 78),Z1435,Z1435⟩,⟨Z2234,(R (R Z6026 u64 64) u128 128),Z2234,Z2234⟩,⟨(R u57 Z3010 57),Z6980,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4396,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,Z5337,Z1659,Z1659⟩,⟨Z2484,Z6306,Z2484,Z2484⟩,⟨Z3359,(R Z7159 u46 46),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3428,(R (R Z7237 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u27 Z935 27),Z4494,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1761,Z5387,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6382,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z193 1),Z3696,(R (R Z7452 u64 64) u128 128),(R u1 Z193 1)⟩,⟨Z1129,Z4656,Z1129,Z1129⟩,⟨Z1965,Z5660,Z1965,Z1965⟩,⟨(R u53 Z2724 53),(R Z6642 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z440,Z3863,(R Z7649 u47 47),Z440⟩,⟨(R Z1311 u58 58),(R Z4825 u78 78),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2076,Z5799,Z2076,Z2076⟩,⟨(R Z2881 u64 64),Z6839,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 Z732 79),Z4233,(R (R Z7817 u64 64) u128 128),(R u79 Z732 79)⟩,⟨Z1497,Z5247,Z1497,Z1497⟩,⟨Z2267,Z6118,Z2267,Z2267⟩,⟨(R (R Z3078 u58 58) u64 64),(R (R Z7030 u64 64) u128 128),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3498,(R Z7280 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),Z4538,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1814,Z5416,Z1814,Z1814⟩,⟨Z2613,Z6442,Z2613,Z2613⟩⟩,⟨⟨Z281,Z3733,Z7501,Z281⟩,⟨Z1165,Z4691,Z1165,Z1165⟩,⟨(R Z2003 u47 47),Z5706,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2744 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z523,Z3886,(R Z7693 u46 46),Z523⟩,⟨Z1338,(R Z4858 u78 78),Z1338,Z1338⟩,⟨Z2138,Z5847,Z2138,Z2138⟩,⟨(R u57 Z2927 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4273 u106 106),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u79 Z748 79)⟩,⟨Z1568,(R Z5273 u106 106),Z1568,Z1568⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z6182,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),Z7073,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3579,(R Z7339 u46 46),(R u4 Z148 4)⟩,⟨(R u53 Z1038 53),(R Z4568 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1851 68),Z5539,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2668,Z6510,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z345 4),Z3780,Z7567,(R u4 Z345 4)⟩,⟨(R u86 Z1212 86),Z4726,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2026,Z5737,Z2026,Z2026⟩,⟨(R u117 Z2782 117),Z6731,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4004 u78 78),(R (R Z7747 u64 64) u128 128),(R u68 Z577 68)⟩,⟨(R u27 Z1365 27),(R Z4885 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2216,Z5970,Z2216,Z2216⟩,⟨(R u121 Z2943 121),(R Z6956 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4310,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u96 Z1638 96),Z5302,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u79 Z2445 79),Z6266,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3317,Z7126,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3639,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u86 Z1110 86),Z4597,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u117 Z1907 117),Z5567,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2700,(R (R Z6565 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨Z384,Z3826,(R (R Z7604 u64 64) u128 128),Z384⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R Z4789 u78 78) u106 106),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2056,(R Z5769 u106 106),Z2056,Z2056⟩,⟨(R u117 Z2833 117),Z6781,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4045 u78 78),(R Z7783 u46 46),(R u79 Z637 79)⟩,⟨Z1447,Z5201,Z1447,Z1447⟩,⟨Z2238,Z6050,Z2238,Z2238⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6990,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4401,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z5359,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2491,Z6322,Z2491,Z2491⟩,⟨Z3382,(R (R Z7166 u64 64) u128 128),Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37501 ok37501)
