import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s30132 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342681) (lf 990906279042613296) (lf 155653)) (node (lf 99517413499043) (lf 9371954890327439704108) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023044291) (lf 15301804132) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608659657) (lf 7010483402019495477262) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1646761) (lf 95661404307463) (lf 1646761) (lf 1646761)) (node (lf 97318390292645) (lf 1144013269854961716) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920481182758551566) (lf 1022424877619511318) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 811091) (lf 6936804515414115024916) (lf 811091) (lf 811091))) (node (node (lf 3422740499) (lf 17046741118) (lf 3422740499) (lf 3422740499)) (node (lf 93091568025198314593337380) (lf 17046683702) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526426882133) (lf 1022424880169648188) (lf 66526426882133) (lf 66526426882133)) (node (lf 1711436586065690684) (lf 990906277297782806) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14631026826) (lf 138546787581980) (lf 14631026826) (lf 14631026826)) (node (lf 34638576148511) (lf 1144031961552699470) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321425) (lf 8559964867118130970636) (lf 15101321425) (lf 15101321425)) (node (lf 3162407) (lf 999917875270189088) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1138823) (lf 3359079) (lf 7969849227131725791292) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 9371756733043346669614) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047159881) (lf 1022405085738827788) (lf 7047159881) (lf 7047159881)) (node (lf 811051) (lf 7305739393590442262542) (lf 811051) (lf 811051))) (node (node (lf 81000833945388945089052676) (lf 442373) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 8486511179185817124916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123159329702032) (lf 972865487086747680) (lf 123159329702032) (lf 123159329702032)) (node (lf 1728691) (lf 999903580813508628) (lf 1728691) (lf 1728691))) (node (node (lf 83418980732527781374738436) (lf 98959939239964) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424645268) (lf 14362001466) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311374549144) (lf 1022431477776384068) (lf 119311374549144) (lf 119311374549144)) (node (lf 17114587327) (lf 6936723457217891975200) (lf 17114587327) (lf 17114587327))) (node (node (lf 12819112095) (lf 1144001175227105310) (lf 12819112095) (lf 12819112095)) (node (lf 12819308721) (lf 117655797940308) (lf 12819308721) (lf 12819308721)) (node (lf 843875) (lf 6936768482219049484300) (lf 843875) (lf 843875)) (node (lf 3178809) (lf 7674692301558441803812) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1351813) (lf 3375481) (lf 999913479236878398) (lf 1351813)) (node (lf 3825541157) (lf 123156980039726) (lf 3825541157) (lf 3825541157)) (node (lf 6107553867) (lf 1022407284896333838) (lf 6107553867) (lf 6107553867)) (node (lf 9224444023323630321834) (lf 6789077440436839301140) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 96217938911371) (lf 1105998) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105872015) (lf 5234966582) (lf 105015105872015) (lf 105015105872015)) (node (lf 48933972254741) (lf 1044959919126413348) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 7010483406417541988374) (lf 2023543) (lf 2023543))) (node (node (lf 711652314142883974) (lf 1035940071326973980) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11511025036863824265240) (lf 1144052852273938490) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 139103053766861) (lf 120960775381080) (lf 139103053766861) (lf 139103053766861)) (node (lf 3293449) (lf 7674674284960909033504) (lf 3293449) (lf 3293449))) (node (node (lf 53328528793625) (lf 810742494550982700) (lf 53328528793625) (lf 53328528793625)) (node (lf 5033730115) (lf 9371927891819419615318) (lf 5033730115) (lf 5033730115)) (node (lf 134705543946405) (lf 8560136003903971360780) (lf 134705543946405) (lf 134705543946405)) (node (lf 3195205) (lf 7674692302657953431590) (lf 3195205) (lf 3195205)))) (node (node (node (lf 335897) (lf 3441023) (lf 122060556337232) (lf 335897)) (node (lf 3959791659) (lf 1144013269854765108) (lf 3959791659) (lf 3959791659)) (node (lf 121509793849485) (lf 1022413882368851988) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927759) (lf 990879888884105236) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436219409) (lf 15033171973) (lf 5436219409) (lf 5436219409)) (node (lf 797232803100295312) (lf 688182) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804250415303) (lf 1022431476434206768) (lf 135804250415303) (lf 135804250415303)) (node (lf 66527500640313) (lf 7674638250666331865110) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10268893333) (lf 14362001436) (lf 10268893333) (lf 10268893333)) (node (lf 33539064438813) (lf 13691191372) (lf 33539064438813) (lf 33539064438813)) (node (lf 1008928926708973726) (lf 990869992742436876) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3211543) (lf 8560145022098342395936) (lf 3211543) (lf 3211543))) (node (node (lf 3422871587) (lf 94566053527596) (lf 3422871587) (lf 3422871587)) (node (lf 918844288368394372) (lf 9371972930014716657754) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143297191) (lf 6936642382528994508814) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260753) (lf 7305757426680649449520) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 155655) (lf 3473755) (lf 999917876343930928) (lf 155655)) (node (lf 125905692598437) (lf 9371981911925203976236) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575462789254) (lf 138553901154406) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1049465172316979368) (lf 990879888481452046) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9597722763) (lf 1144009971790233646) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059277) (lf 98964100251700) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523155985) (lf 124809334931478) (lf 44535523155985) (lf 44535523155985)) (node (lf 2056437) (lf 999900282278576148) (lf 2056437) (lf 2056437))) (node (node (lf 14161191059) (lf 810742494416699420) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447589) (lf 963882476215304250) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769429) (lf 1022435875286089788) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980484317) (lf 1044957169407819798) (lf 16980484317) (lf 16980484317))) (node (node (lf 33537319477261) (lf 9371729702649489375262) (lf 33537319477261) (lf 33537319477261)) (node (lf 69823216705567) (lf 15301640270) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305049) (lf 7010483400919983849484) (lf 15101305049) (lf 15101305049)) (node (lf 3309863) (lf 1044957170078908448) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3309929) (lf 7969930291925018607676) (lf 1335435)) (node (lf 127005338427555) (lf 95665565122606) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012103) (lf 1022418279878557708) (lf 15638012103) (lf 15638012103)) (node (lf 1941731) (lf 990896381156114446) (lf 1941731) (lf 1941731))) (node (node (lf 774698310208405636) (lf 138546787041285) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1433647) (lf 125356405981236) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 124809469231136) (lf 6107603027) (lf 6107603027)) (node (lf 8121131109) (lf 990900779605344276) (lf 8121131109) (lf 8121131109))) (node (node (lf 83572884127876) (lf 1035926877187244060) (lf 83572884127876) (lf 83572884127876)) (node (lf 31339772698647) (lf 1135026961187029050) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558312547387064394) (lf 1044959921273897028) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2072801) (lf 8560036935707285307424) (lf 2072801) (lf 2072801))) (node (node (lf 122606352326799) (lf 9298185920734395400222) (lf 122606352326799) (lf 122606352326799)) (node (lf 1564833) (lf 1035951066443415636) (lf 1564833) (lf 1564833)) (node (lf 1859779) (lf 999895883695128588) (lf 1859779) (lf 1859779)) (node (lf 3359035) (lf 7674701308757696561188) (lf 3359035) (lf 3359035)))) (node (node (node (lf 319495) (lf 3187075) (lf 122060556189758) (lf 319495)) (node (lf 7046897705) (lf 9298194936729743179822) (lf 7046897705) (lf 7046897705)) (node (lf 14698504387) (lf 1022420479036063758) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 990874391325884436) (lf 7315693613) (lf 7315693613))) (node (node (lf 783713206245908614) (lf 1089620) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8781442908838841073806) (lf 8053538870) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308436063486509076) (lf 1022421580158320678) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121147447) (lf 990879889018322966) (lf 8121147447) (lf 8121147447))) (node (node (lf 963857191810515078) (lf 123151745400860) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12416622761) (lf 1035940071327039564) (lf 12416622761) (lf 12416622761)) (node (lf 1135030266232520908) (lf 122060287205464) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3260685) (lf 7010609512704666730528) (lf 3260685) (lf 3260685))) (node (node (lf 10625473221738958618640) (lf 7896017206044386557996) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14161600707) (lf 1026938370838528086) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 8560145011103226118156) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342661) (lf 990896382766727206) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1187975) (lf 98959536390151) (lf 1044957173837004888) (lf 1187975)) (node (lf 11745468587) (lf 12080070708) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323533) (lf 1022424877485293588) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449731119) (lf 7231862348601457147924) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940559) (lf 1144039658134208519) (lf 14026940559) (lf 14026940559)) (node (lf 3959873587) (lf 14630469686) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 1044959919931719728) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496542763149099064) (lf 999900282412793878) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10805780629) (lf 1144034160575987740) (lf 10805780629) (lf 10805780629)) (node (lf 68723570810925) (lf 119852807913550) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 6493920523659648335884) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 999906880153747488) (lf 3326231) (lf 3326231))) (node (node (lf 12013854883) (lf 112161729380396) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878649892996) (lf 139652607492186) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076843046387410583718) (lf 7969660050658608447502) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424597) (lf 999902483180912688) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286731) (lf 3375457) (lf 999902483717783608) (lf 286731)) (node (lf 8412526037914533249156) (lf 1135001672419835948) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416071) (lf 17046683768) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 6789149494732342476814) (lf 909421) (lf 909421))) (node (node (lf 1171595) (lf 98961281417221) (lf 1171595) (lf 1171595)) (node (lf 103915728511117) (lf 963869284357554228) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396644407632502259728) (lf 1022408385615937568) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056439) (lf 7674692292762348781588) (lf 2056439) (lf 2056439))) (node (node (lf 1466515) (lf 94566053412892) (lf 1466515) (lf 1466515)) (node (lf 134702591025301) (lf 119852807864378) (lf 134702591025301) (lf 134702591025301)) (node (lf 103972048106303450790821912) (lf 1022424880303865918) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2089087) (lf 6936714450018637217824) (lf 2089087) (lf 2089087))) (node (node (lf 34636831121431) (lf 10603642910) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216607263) (lf 16912449614) (lf 69823216607263) (lf 69823216607263)) (node (lf 15101304993) (lf 8560009903114404757516) (lf 15101304993) (lf 15101304993)) (node (lf 3211569) (lf 7674638258362913259556) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597603) (lf 3285391) (lf 990910677894496316) (lf 1597603)) (node (lf 1035923583082487942) (lf 95665565155374) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564335817) (lf 1022431474018287628) (lf 14564335817) (lf 14564335817)) (node (lf 1958115) (lf 990900779202691086) (lf 1958115) (lf 1958115))) (node (node (lf 918828891648401540) (lf 1089594) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 61026184060967) (lf 9298194940028278063156) (lf 61026184060967) (lf 61026184060967)) (node (lf 5839151123) (lf 1022418281489170468) (lf 5839151123) (lf 5839151123)) (node (lf 8389566549) (lf 999917874464882708) (lf 8389566549) (lf 8389566549))) (node (node (lf 47832447049751) (lf 1144013269854748700) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730988573316399126) (lf 1144037459110920250) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14967087323) (lf 124809469542470) (lf 14967087323) (lf 14967087323)) (node (lf 3293443) (lf 7231916398394055458848) (lf 3293443) (lf 3293443))) (node (node (lf 12819095695) (lf 138549069316126) (lf 12819095695) (lf 12819095695)) (node (lf 1548465) (lf 15435874388) (lf 1548465) (lf 1548465)) (node (lf 64328208785445) (lf 990893082486964236) (lf 64328208785445) (lf 64328208785445)) (node (lf 3506491) (lf 6936768496512700645414) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1368199) (lf 3416479) (lf 7969930296323065118788) (lf 1368199)) (node (lf 15637749927) (lf 139649654702126) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 1022435872199081998) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484325) (lf 6125039689778361270292) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214731791) (lf 1035945571099918422) (lf 2214731791) (lf 2214731791)) (node (lf 11215841098488869093392) (lf 1008918473160097846) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104419557713788950) (lf 1022435873809694758) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986798679) (lf 6936723451720333836310) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410071) (lf 117653516222492) (lf 3825410071) (lf 3825410071)) (node (lf 11585104751533025091634) (lf 117661435084876) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140202833862875) (lf 127558584336488) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293455) (lf 990895282852429856) (lf 3293455) (lf 3293455))) (node (node (lf 10805829785) (lf 9371756731943835041836) (lf 10805829785) (lf 10805829785)) (node (lf 55531042054213) (lf 138552827412566) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 7969930265536739541004) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293511) (lf 990910676418101286) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1187973) (lf 8053293063) (lf 1187973) (lf 1187973)) (node (lf 11745452171) (lf 112162266251316) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132676) (lf 124809334915092) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139654017630382) (lf 7010510426915794632724) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 11879587985) (lf 983045) (lf 11879587985) (lf 11879587985)) (node (lf 98968060313746) (lf 1035953265466703926) (lf 98968060313746) (lf 98968060313746)) (node (lf 9076798002144061571270) (lf 1022425979412856888) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007675) (lf 999902481436082198) (lf 1007675) (lf 1007675))) (node (node (lf 14563942553) (lf 15301640220) (lf 14563942553) (lf 14563942553)) (node (lf 11658900734476825231388) (lf 138546787287118) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 193520556703776) (lf 7231790286609372577804) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211553) (lf 990900780410650656) (lf 3211553) (lf 3211553))) (node (node (lf 55528357404707) (lf 11543412780) (lf 55528357404707) (lf 55528357404707)) (node (lf 47834057990211) (lf 15033368672) (lf 47834057990211) (lf 47834057990211)) (node (lf 57731273498697) (lf 7305586271203111387150) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424599) (lf 7305793455477668479024) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548899) (lf 3514795) (lf 999913478834225208) (lf 548899)) (node (lf 56628540153895) (lf 810743594331045934) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973286981) (lf 124807724097604) (lf 5973286981) (lf 5973286981)) (node (lf 909411) (lf 990883187016384526) (lf 909411) (lf 909411))) (node (node (lf 1155085) (lf 12080021511) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 8412697181293080428596) (lf 130303739076749) (lf 130303739076749)) (node (lf 123159329734856) (lf 1022421579755667488) (lf 123159329734856) (lf 123159329734856)) (node (lf 2056419) (lf 8560136008302017871892) (lf 2056419) (lf 2056419))) (node (node (lf 29139004497941) (lf 11677319196) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759972) (lf 117653516222522) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509721) (lf 120959030550590) (lf 123709622509721) (lf 123709622509721)) (node (lf 1720444884832075838) (lf 999889287967440928) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1288063580436160526) (lf 112160789856286) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 140200551768223) (lf 1008923970718318676) (lf 140200551768223) (lf 140200551768223)) (node (lf 15101206689) (lf 999889286625263628) (lf 15101206689) (lf 15101206689)) (node (lf 3375413) (lf 7674674287159932289060) (lf 3375413) (lf 3375413)))) (node (node (node (lf 303109) (lf 3424627) (lf 1044956072446328892) (lf 303109)) (node (lf 3288670247) (lf 11677581358) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 1044959917515800588) (lf 5302231115) (lf 5302231115)) (node (lf 1859787) (lf 8560226076996030562318) (lf 1859787) (lf 1859787))) (node (node (lf 81604190059559036492267526) (lf 117656804573262) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015240155303) (lf 139650057355316) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698569923) (lf 1022431475628900388) (lf 14698569923) (lf 14698569923)) (node (lf 16980549861) (lf 6125039690877872898070) (lf 16980549861) (lf 16980549861))) (node (node (lf 84023517546408279848181766) (lf 475164) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 66524279136297) (lf 983098) (lf 66524279136297) (lf 66524279136297)) (node (lf 14967070923) (lf 120960238510160) (lf 14967070923) (lf 14967070923)) (node (lf 3178761) (lf 999895885037305888) (lf 3178761) (lf 3178761))) (node (node (lf 122608365592727) (lf 783720896786710572) (lf 122608365592727) (lf 122608365592727)) (node (lf 1515681) (lf 139646433427540) (lf 1515681) (lf 1515681)) (node (lf 130307766132901) (lf 7674692288364302270476) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309885) (lf 7674674288259443916838) (lf 3309885) (lf 3309885)))) (node (node (node (lf 204807) (lf 3539325) (lf 999917877820325958) (lf 204807)) (node (lf 12416589993) (lf 98961281433652) (lf 12416589993) (lf 12416589993)) (node (lf 12249124497688531337228) (lf 1022399588717477908) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16980484269) (lf 7010483405318030360596) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288473613) (lf 117656804851798) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 639030) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748167) (lf 1022418282294476848) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783959) (lf 990883187553255446) (lf 17114783959) (lf 17114783959))) (node (node (lf 5972893717) (lf 138546787287068) (lf 5972893717) (lf 5972893717)) (node (lf 1548349) (lf 9371954907919625748556) (lf 1548349) (lf 1548349)) (node (lf 122610245099679) (lf 6493893502061884063756) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277077) (lf 7305766425083811184672) (lf 3277077) (lf 3277077))) (node (node (lf 1008894837821472912) (lf 1144008871808253996) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 97926681115941660810297348) (lf 9298167939321234718810) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777063) (lf 1044956069225103372) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490125) (lf 999900284157624368) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1384593) (lf 810742494416699399) (lf 1384593) (lf 1384593)) (node (lf 33538393350157) (lf 963869282075787316) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854107422429315212) (lf 1022408384944848918) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958515) (lf 7010555462912068419604) (lf 958515) (lf 958515))) (node (node (lf 1204243) (lf 16912449541) (lf 1204243) (lf 1204243)) (node (lf 33538930286629) (lf 126451891093558) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061472918) (lf 124809335210040) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 999903580947726358) (lf 2072701) (lf 2072701))) (node (node (lf 14698143883) (lf 1144040757645852700) (lf 14698143883) (lf 14698143883)) (node (lf 139100905971885) (lf 1026938369496236110) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025212065) (lf 6493929530858903093260) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195173) (lf 990906277968871456) (lf 3195173) (lf 3195173))) (node (node (lf 88255274378863047984037892) (lf 8265123224305089069100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 126459138850916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738601) (lf 6125039686479826386958) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211609) (lf 7674737344151785357360) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 999913478297354288) (lf 286725)) (node (lf 125905692565667) (lf 125355869110316) (lf 125905692565667) (lf 125905692565667)) (node (lf 963880284776317062) (lf 138553766936676) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108608659625) (lf 7305631307199385174030) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7379454317793767374980) (lf 11678031918) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390292621) (lf 1008905279020630068) (lf 97318390292621) (lf 97318390292621)) (node (lf 12322920480632667160590) (lf 1022425977131155478) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 811059) (lf 7674674278363839266836) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 17046757502) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 138546787582006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106603545) (lf 1022425979681292348) (lf 48934106603545) (lf 48934106603545)) (node (lf 14020088513050675347516) (lf 999913476552523798) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14630928522) (lf 1144052852273938460) (lf 14630928522) (lf 14630928522)) (node (lf 69823216705591) (lf 14630469710) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025113761) (lf 6493974566855176880140) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211559) (lf 8560262115688654241824) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204359) (lf 3424615) (lf 990896384243122236) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 95663149203502) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13490512069) (lf 1022407284762116108) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 999900281875922958) (lf 614443) (lf 614443))) (node (node (lf 81000834017453136398098436) (lf 1089590) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8707709976289488486540) (lf 123157382692916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229187940496) (lf 1022435873407041568) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9224480056518695862450) (lf 8560145015501272629268) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83418980840614172431630340) (lf 98961684070428) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772796951) (lf 1144031961552699450) (lf 31339772796951) (lf 31339772796951)) (node (lf 1008925627905540248) (lf 1022435875822960708) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9408965512754617893054) (lf 7010510433512864399392) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14966595743) (lf 117658348077086) (lf 14966595743) (lf 14966595743)) (node (lf 12819308705) (lf 1144031961552699476) (lf 12819308705) (lf 12819308705)) (node (lf 811075) (lf 7010555458514021908492) (lf 811075) (lf 811075)) (node (lf 3227961) (lf 7969840206738331500580) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1613957) (lf 3408249) (lf 8560226103384309628990) (lf 1613957)) (node (lf 7046766629) (lf 125356003328046) (lf 7046766629) (lf 7046766629)) (node (lf 13758980291) (lf 1022408384407977998) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 6936651393026784149524) (lf 1941613) (lf 1941613))) (node (node (lf 6420178585566483398790) (lf 123151745449989) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384938639) (lf 5637619766) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308436063486623812) (lf 1022413883576811558) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523817079) (lf 7231844335302459260950) (lf 8523817079) (lf 8523817079))) (node (node (lf 7895918115861830975622) (lf 13690830876) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94300641405253634983526424) (lf 13690847308) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 139103322218701) (lf 124809335472216) (lf 139103322218701) (lf 139103322218701)) (node (lf 3326217) (lf 7969822190140798730272) (lf 3326217) (lf 3326217))) (node (node (lf 53328528793617) (lf 810742494819418156) (lf 53328528793617) (lf 53328528793617)) (node (lf 13356277955) (lf 123159664394326) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 7674701295563557027852) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227973) (lf 7969840207837843128358) (lf 3227973) (lf 3227973)))) (node (node (node (lf 598041) (lf 3473791) (lf 1044956073788506192) (lf 598041)) (node (lf 3959808043) (lf 98961281466420) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301381) (lf 1022418280415428628) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927727) (lf 999887088138846228) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956877) (lf 15033171975) (lf 9731956877) (lf 9731956877)) (node (lf 1466419) (lf 14362001462) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 1022435874480783408) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466164312) (lf 6936804516513626652694) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805780631) (lf 1144031961552699420) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860077) (lf 138552156323916) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918371161194654) (lf 5534689831825006821388) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3227927) (lf 7305793446681575456800) (lf 3227927) (lf 3227927))) (node (node (lf 11208532131) (lf 1135001672419328044) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 126458467762266) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805189808295) (lf 7010429358823966933006) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342673) (lf 7674692308155511570480) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286727) (lf 3490139) (lf 7010609525898806263864) (lf 286727)) (node (lf 125906229502117) (lf 11543707692) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575395639430) (lf 139653412798566) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1049465172316979368) (lf 999887087736193038) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1155211) (lf 1144009971319816199) (lf 1155211) (lf 1155211)) (node (lf 103915728511141) (lf 1135006070466052148) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750412361) (lf 124809469149206) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007267) (lf 8560117993903508357140) (lf 2007267) (lf 2007267))) (node (node (lf 1237139) (lf 94561892663324) (lf 1237139) (lf 1237139)) (node (lf 134702859493557) (lf 1008918473160097850) (lf 134702859493557) (lf 134702859493557)) (node (lf 66526426865737) (lf 124809335242812) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980484285) (lf 6125057710773940551712) (lf 16980484285) (lf 16980484285))) (node (node (lf 33537050976269) (lf 98966650126366) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638307647519) (lf 1144039658134208590) (lf 34638307647519) (lf 34638307647519)) (node (lf 123709890961569) (lf 7674566187574735667212) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457325) (lf 8560036937906308562980) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3359083) (lf 990906279847919676) (lf 1597579)) (node (lf 783718705347707014) (lf 1144009971319881774) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027399365) (lf 1022420478901846028) (lf 14027399365) (lf 14027399365)) (node (lf 2056429) (lf 999903580410855438) (lf 2056429) (lf 2056429))) (node (node (lf 918813498284261508) (lf 139647037456438) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189349415) (lf 1026919679140855860) (lf 26941189349415) (lf 26941189349415)) (node (lf 5704933443) (lf 1044959918857977888) (lf 5704933443) (lf 5704933443)) (node (lf 8121131093) (lf 990906277163565076) (lf 8121131093) (lf 8121131093))) (node (node (lf 98966046916740) (lf 12080021532) (lf 98966046916740) (lf 98966046916740)) (node (lf 34638307680295) (lf 1144034160575987770) (lf 34638307680295) (lf 34638307680295)) (node (lf 190223699632210) (lf 1022431477910601798) (lf 190223699632210) (lf 190223699632210)) (node (lf 17047716064) (lf 6789194540624220913696) (lf 17047716064) (lf 17047716064))) (node (node (lf 10671546511) (lf 9371972897029367824414) (lf 10671546511) (lf 10671546511)) (node (lf 12685090993) (lf 15033172052) (lf 12685090993) (lf 12685090993)) (node (lf 1859747) (lf 6936804511016068513804) (lf 1859747) (lf 1859747)) (node (lf 3391803) (lf 990906278237306916) (lf 3391803) (lf 3391803)))) (node (node (node (lf 581639) (lf 3219847) (lf 7674737355146901635140) (lf 581639)) (node (lf 11342766245) (lf 9371981913024715604014) (lf 11342766245) (lf 11342766245)) (node (lf 14698504331) (lf 1022424877082640398) (lf 14698504331) (lf 14698504331)) (node (lf 8389501005) (lf 999881590580625428) (lf 8389501005) (lf 8389501005))) (node (node (lf 783713206178758790) (lf 688135) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781505959783715651726) (lf 138546787074102) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761367) (lf 1022424878693253158) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 999887088273063958) (lf 8523800679) (lf 8523800679))) (node (node (lf 1253401) (lf 125351037091868) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 13690896460) (lf 12416622745) (lf 12416622745)) (node (lf 138553297944780) (lf 1044959922616074328) (lf 138553297944780) (lf 138553297944780)) (node (lf 3293453) (lf 7231970441589584003104) (lf 3293453) (lf 3293453))) (node (node (lf 87046200935750735069642768) (lf 98967589650476) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8338874188302428700867) (lf 126458199326806) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 7674737324360576057356) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162439) (lf 999907980068044838) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253511) (lf 123151744991239) (lf 1253511) (lf 1253511)) (node (lf 11611234467) (lf 1135006070465839156) (lf 11611234467) (lf 11611234467)) (node (lf 130306960629957) (lf 1022425976996937748) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718439) (lf 7674584206371291693076) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715085) (lf 15435874309) (lf 10805715085) (lf 10805715085)) (node (lf 3691405331) (lf 15033172022) (lf 3691405331) (lf 3691405331)) (node (lf 135804653068487) (lf 1022420481854636088) (lf 135804653068487) (lf 135804653068487)) (node (lf 1024123) (lf 7010609507207108591638) (lf 1024123) (lf 1024123))) (node (node (lf 12416393365) (lf 15033171996) (lf 12416393365) (lf 12416393365)) (node (lf 68723570810909) (lf 123151745450062) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332287299617) (lf 6789068428839538032652) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408159) (lf 8560172043696106668064) (lf 3408159) (lf 3408159))) (node (node (lf 12013887651) (lf 918828890037256236) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 1135026961187274842) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 990873291411587086) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490133) (lf 8560136023695180660784) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548875) (lf 3408225) (lf 7674701319752812838968) (lf 548875)) (node (lf 8412526040113556504708) (lf 1144008871808794668) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286983) (lf 139654889193596) (lf 5973286983) (lf 5973286983)) (node (lf 893027) (lf 6936723447322287325198) (lf 893027) (lf 893027))) (node (node (lf 11476787339) (lf 98961281417223) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577741) (lf 9298122882434240004148) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396644407632368042000) (lf 1022413883174158368) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023651) (lf 7969840197942238478356) (lf 2023651) (lf 2023651))) (node (node (lf 1728659) (lf 1135001672419213340) (lf 1728659) (lf 1728659)) (node (lf 103915996881045) (lf 639034) (lf 103915996881045) (lf 103915996881045)) (node (lf 103972048137830297584074776) (lf 1022431477373730878) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1720444884832141422) (lf 7010501426313609642016) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 34636831121423) (lf 86866653560862) (lf 34636831121423) (lf 34636831121423)) (node (lf 12819226783) (lf 17046683726) (lf 12819226783) (lf 12819226783)) (node (lf 15101272273) (lf 6789140486433576091660) (lf 15101272273) (lf 15101272273)) (node (lf 3244337) (lf 990888686051000356) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 999917877149237308) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 1135002771930955822) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638077641) (lf 1022435872064864268) (lf 15638077641) (lf 15638077641)) (node (lf 2056431) (lf 8560181040999756775438) (lf 2056431) (lf 2056431))) (node (node (lf 25840603766799) (lf 475143) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637904994319) (lf 9371981916323250487348) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698602707) (lf 1022420480512458788) (lf 14698602707) (lf 14698602707)) (node (lf 8389566517) (lf 122060555845652) (lf 8389566517) (lf 8389566517))) (node (node (lf 84022336846697872777953286) (lf 123151745204252) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1515577) (lf 15301640250) (lf 1515577) (lf 1515577)) (node (lf 14832853203) (lf 1044959921408114758) (lf 14832853203) (lf 14832853203)) (node (lf 3416479) (lf 7674638256163890004000) (lf 3416479) (lf 3416479))) (node (node (lf 14966579343) (lf 139648580960286) (lf 14966579343) (lf 14966579343)) (node (lf 1548449) (lf 983124) (lf 1548449) (lf 1548449)) (node (lf 107598678076773038304280644) (lf 999900281741705228) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522875) (lf 990888686185218086) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1630343) (lf 3441021) (lf 8560226106682844512324) (lf 1630343)) (node (lf 11879653541) (lf 1144009971320422446) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531386436) (lf 124809334865934) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906676941) (lf 6493974571253223391252) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473615) (lf 14362386518) (lf 3288473615) (lf 3288473615)) (node (lf 11215841098488869093392) (lf 13690830902) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511405016791359471638) (lf 124809335062566) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986798647) (lf 7305658333195195957270) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972893719) (lf 123151745450012) (lf 5972893719) (lf 5972893719)) (node (lf 11585104751533025091626) (lf 119860458373196) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 123710025195679) (lf 127558584352872) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178773) (lf 999902482107170848) (lf 3178773) (lf 3178773))) (node (node (lf 10805829777) (lf 94561892745260) (lf 10805829777) (lf 10805829777)) (node (lf 55531042086981) (lf 139652339056726) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 990906276626694156) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342663) (lf 6936804530807277813808) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1253509) (lf 139646432673799) (lf 1253509) (lf 1253509)) (node (lf 1417261) (lf 918833288083767348) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 124809469132820) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974965) (lf 7674593213570546450452) (lf 974965) (lf 974965))) (node (node (lf 14027071633) (lf 1089656) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 15301640246) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 1022431476971077688) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072827) (lf 7674701301061115166742) (lf 2072827) (lf 2072827))) (node (node (lf 14564139161) (lf 125352379449372) (lf 14564139161) (lf 14564139161)) (node (lf 12685058221) (lf 139646433132622) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401054597152) (lf 990873291277369356) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244321) (lf 999907979665391648) (lf 3244321) (lf 3244321))) (node (node (lf 55528894308389) (lf 117659287601196) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687948871) (lf 138553498501216) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273498665) (lf 7674521152677973508110) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473751) (lf 7674728336952530599984) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 1044956072177893432) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 8264952088618760306734) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028805) (lf 1022395190134030348) (lf 7047028805) (lf 7047028805)) (node (lf 909387) (lf 6936768483318561112078) (lf 909387) (lf 909387))) (node (node (lf 24740957921293) (lf 1144013269854748677) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304812884109) (lf 119858847760436) (lf 130304812884109) (lf 130304812884109)) (node (lf 1008921229187940496) (lf 1022424878290599968) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056403) (lf 7674701299961603538964) (lf 2056403) (lf 2056403))) (node (node (lf 46731190542357) (lf 1135002771930857500) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759956) (lf 123151745450042) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159866687688) (lf 122058542178366) (lf 123159866687688) (lf 123159866687688)) (node (lf 14093884496544902529086) (lf 8560027928508030550048) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1288063580368977934) (lf 9371864810638310735902) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 139650795946142) (lf 1026938369496236116) (lf 139650795946142) (lf 139650795946142)) (node (lf 8302034753247350751392) (lf 6789149493632830849036) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3391797) (lf 990893084097576996) (lf 3391797) (lf 3391797)))) (node (node (node (lf 565253) (lf 3506547) (lf 7674728344649111994430) (lf 565253)) (node (lf 3825541159) (lf 11677630510) (lf 3825541159) (lf 3825541159)) (node (lf 5167996995) (lf 1022398488803180558) (lf 5167996995) (lf 5167996995)) (node (lf 1859755) (lf 999917874062229518) (lf 1859755) (lf 1859755))) (node (node (lf 81605370651179753903570950) (lf 638981) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318524477583) (lf 1144013269855305780) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933972369477) (lf 1022435873675477028) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980549813) (lf 6493974572352735019030) (lf 16980549813) (lf 16980549813))) (node (node (lf 118207768879251) (lf 138546787074076) (lf 118207768879251) (lf 118207768879251)) (node (lf 66524279136281) (lf 16912449594) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675210) (lf 124809335406672) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211529) (lf 8560081971703559094304) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627843072142) (lf 783720897055146028) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1450145) (lf 1144052852273938516) (lf 1450145) (lf 1450145)) (node (lf 134705812644037) (lf 7969840193544191967244) (lf 134705812644037) (lf 134705812644037)) (node (lf 3350935) (lf 990893084231794726) (lf 3350935) (lf 3350935)))) (node (node (node (lf 204817) (lf 3359103) (lf 990910679236673616) (lf 204817)) (node (lf 15637815465) (lf 98961684086836) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082829) (lf 1022405086275698708) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906480301) (lf 7305631310497920057364) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 14630821978) (lf 5435957261) (lf 5435957261)) (node (lf 11879702697) (lf 117653516222518) (lf 11879702697) (lf 11879702697)) (node (lf 122610110881991) (lf 1022420481317765168) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781975) (lf 8560036930209727168534) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825475609) (lf 1008923970718318620) (lf 3825475609) (lf 3825475609)) (node (lf 33539064504365) (lf 125358016593996) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699612319) (lf 6789041407241773760524) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293461) (lf 7674701306558673305632) (lf 3293461) (lf 3293461))) (node (node (lf 1335331) (lf 94563637608492) (lf 1335331) (lf 1335331)) (node (lf 97926681115943860034904068) (lf 9371954915616207143002) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135805324288199) (lf 5903624714399380570126) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457359) (lf 8560118009296671146032) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1646737) (lf 11543085063) (lf 1646737) (lf 1646737)) (node (lf 33538124849165) (lf 12080234548) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898083468) (lf 1022418280549646358) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974947) (lf 7674638249566820237332) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 16912523388) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286613) (lf 1144040757645852726) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798001593970114710) (lf 124809469427768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436586065756268) (lf 7674728322658879438870) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10604396682) (lf 983068) (lf 10604396682) (lf 10604396682)) (node (lf 138551150149804) (lf 1035945568885194830) (lf 138551150149804) (lf 138551150149804)) (node (lf 123710025179345) (lf 6789077436038792790028) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227941) (lf 999913477223612448) (lf 3227941) (lf 3227941))) (node (node (lf 88255274414891845003001860) (lf 119858310889516) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821735768226848774) (lf 1035953266674679908) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282128667113555558440) (lf 6493974567954688507918) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3227993) (lf 990900781484392496) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 8560226095687728234544) (lf 548869)) (node (lf 125906229436579) (lf 9371972904725949218860) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035937878814244998) (lf 139653278580836) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108541542600) (lf 7674566188674247294990) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1138699) (lf 11678048302) (lf 1138699) (lf 1138699)) (node (lf 103915460059301) (lf 1026919677798547508) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 1022431474689376278) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 7969822183543728963604) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1220755) (lf 10603446300) (lf 1220755) (lf 1220755)) (node (lf 93091568025196665124454420) (lf 139646433427510) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769431) (lf 1022431477239513148) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549853) (lf 999917874599100438) (lf 16980549853) (lf 16980549853))) (node (node (lf 18143888187405) (lf 9371720695450234617886) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576082975) (lf 119854821228622) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101321377) (lf 6789122472035066576908) (lf 15101321377) (lf 15101321377)) (node (lf 3227943) (lf 122060555943968) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335431) (lf 3457383) (lf 999903583497863228) (lf 1335431)) (node (lf 127004935774371) (lf 1008901980485500974) (lf 127004935774371) (lf 127004935774371)) (node (lf 14027399367) (lf 1022408384273760268) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133264657432618) (lf 7674692289463813898254) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 112711552835723) (lf 442375) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 1008905280631341108) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 120957017284640) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 7674728321559367811092) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840616371656237060) (lf 963869282075574300) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 34638441930791) (lf 1008926169741606970) (lf 34638441930791) (lf 34638441930791)) (node (lf 123159866572952) (lf 124809335308356) (lf 123159866572952) (lf 123159866572952)) (node (lf 2089213) (lf 990883188224344096) (lf 2089213) (lf 2089213))) (node (node (lf 88521357582479) (lf 9371909846634584522782) (lf 88521357582479) (lf 88521357582479)) (node (lf 1564857) (lf 14630469716) (lf 1564857) (lf 1564857)) (node (lf 1876195) (lf 7674638245168773726220) (lf 1876195) (lf 1876195)) (node (lf 3277113) (lf 990895283120865316) (lf 3277113) (lf 3277113)))) (node (node (node (lf 122887) (lf 3424633) (lf 990910678028714046) (lf 122887)) (node (lf 3825606697) (lf 9371972905825460846638) (lf 3825606697) (lf 3825606697)) (node (lf 14698520779) (lf 1022413881966198798) (lf 14698520779) (lf 14698520779)) (node (lf 8389501029) (lf 7674521155976508391444) (lf 8389501029) (lf 8389501029))) (node (node (lf 711647915559436422) (lf 123151745449991) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7010555477762724118670) (lf 123151745237046) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544308436063486623764) (lf 1022418281623388198) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121147495) (lf 7674566193072293806102) (lf 8121147495) (lf 8121147495))) (node (node (lf 963853893275631750) (lf 112158239719452) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11511308765289750265880) (lf 1008918473160163404) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123160135155916) (lf 122060287008856) (lf 123160135155916) (lf 123160135155916)) (node (lf 3195149) (lf 990893083829141536) (lf 3195149) (lf 3195149))) (node (node (lf 53328528777241) (lf 7527082324569524437036) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 8486529212276024311894) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229092) (lf 990896381021896716) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260741) (lf 999902482509824038) (lf 3260741) (lf 3260741)))) (node (node (node (lf 598057) (lf 3506559) (lf 122060556402776) (lf 598057)) (node (lf 3959775267) (lf 98961684119604) (lf 3959775267) (lf 3959775267)) (node (lf 114912724033677) (lf 1022420479438716948) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735119) (lf 8560009907512451268628) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715087) (lf 1035953267681312868) (lf 10805715087) (lf 10805715087)) (node (lf 3691421747) (lf 117655797940278) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 124809335144496) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543863466164280) (lf 7674674279463350894614) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416393367) (lf 1008926169741606940) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860061) (lf 139651667968076) (lf 68723570860061) (lf 68723570860061)) (node (lf 1144037465621479582) (lf 5903624713299868942348) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3277079) (lf 7674728328156437577760) (lf 3277079) (lf 3277079))) (node (node (lf 11476967587) (lf 1144008871808286764) (lf 11476967587) (lf 11476967587)) (node (lf 1026930679425286276) (lf 14630715482) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394310) (lf 7305577264003856629774) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375445) (lf 7969840213335401267248) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548871) (lf 3539291) (lf 7674692312553558081592) (lf 548871)) (node (lf 6641602578041397330052) (lf 138550008840236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 9372081023002843512934) (lf 1646665) (lf 1646665)) (node (lf 128108541313192) (lf 6125057700878335901710) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 11476770955) (lf 1144009971924451374) (lf 11476770955) (lf 11476770955)) (node (lf 97318390243469) (lf 1144013269855010868) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412305) (lf 1044959918186889238) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007251) (lf 7010609506107596963860) (lf 2007251) (lf 2007251))) (node (node (lf 12013723795) (lf 981879282806915100) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 13690830906) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769417) (lf 124809469460540) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980353213) (lf 6493992592248802672672) (lf 16980353213) (lf 16980353213))) (node (node (lf 1302559) (lf 9297969747952281223198) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 15435874382) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305041) (lf 990879888347234316) (lf 15101305041) (lf 15101305041)) (node (lf 3457327) (lf 6789194542823244169252) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335443) (lf 3457387) (lf 999913479102660668) (lf 1335443)) (node (lf 8486285992611741450374) (lf 95662746583086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270277) (lf 1022424876948422668) (lf 14564270277) (lf 14564270277)) (node (lf 1941707) (lf 7305793436785970806798) (lf 1941707) (lf 1941707))) (node (node (lf 7527046280383705464964) (lf 5234966535) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637904994343) (lf 9371972909123995729972) (lf 34637904994343) (lf 34637904994343)) (node (lf 5704933395) (lf 1022408385884373028) (lf 5704933395) (lf 5704933395)) (node (lf 8121131061) (lf 999913476418306068) (lf 8121131061) (lf 8121131061))) (node (node (lf 98966248267908) (lf 98964099989532) (lf 98966248267908) (lf 98966248267908)) (node (lf 34638307581975) (lf 15033172026) (lf 34638307581975) (lf 34638307581975)) (node (lf 190223699632202) (lf 1022435875957178438) (lf 190223699632202) (lf 190223699632202)) (node (lf 3162371) (lf 6936768493214165762080) (lf 3162371) (lf 3162371))) (node (node (lf 12819095703) (lf 126454441230366) (lf 12819095703) (lf 12819095703)) (node (lf 12685090977) (lf 1144037459110920276) (lf 12685090977) (lf 12685090977)) (node (lf 1876069) (lf 7010591487311040937996) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 1044956070835716132) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1171591) (lf 3375485) (lf 990900782826569796) (lf 1171591)) (node (lf 11879653543) (lf 11677925422) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 1022425976594284558) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 8559964871516177481748) (lf 8389500973) (lf 8389500973))) (node (node (lf 1187857) (lf 1106004) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715618958) (lf 139646432919606) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106488855) (lf 1022425978204897318) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 6494001593950499291158) (lf 8523800663) (lf 8523800663))) (node (node (lf 1677910037) (lf 639004) (lf 1677910037) (lf 1677910037)) (node (lf 101716906541208) (lf 112158239785036) (lf 101716906541208) (lf 101716906541208)) (node (lf 138553499295948) (lf 14899970147) (lf 138553499295948) (lf 138553499295948)) (node (lf 3162383) (lf 7674692299359418548256) (lf 3162383) (lf 3162383))) (node (node (lf 10625756950164884619280) (lf 810742498980167724) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1613893) (lf 1035945570093285462) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 7969885229540465754124) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 990906278371524646) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384583) (lf 229383) (lf 1384583) (lf 1384583)) (node (lf 11611234443) (lf 1144013269854797876) (lf 11611234443) (lf 11611234443)) (node (lf 121509793800333) (lf 1022431474555158548) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 990882087907393556) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456909) (lf 15436144742) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 1135030259721961526) (lf 12148170915) (lf 12148170915)) (node (lf 122609976533143) (lf 1022421581366280248) (lf 122609976533143) (lf 122609976533143)) (node (lf 1040507) (lf 7674692293861860409366) (lf 1040507) (lf 1040507))) (node (node (lf 14563877013) (lf 123153356161052) (lf 14563877013) (lf 14563877013)) (node (lf 68723570745373) (lf 688206) (lf 68723570745373) (lf 68723570745373)) (node (lf 193520556769360) (lf 6936642381429482881036) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490079) (lf 7674737335355692335136) (lf 3490079) (lf 3490079))) (node (node (lf 8338730055520019054755) (lf 963864884029276204) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834058006599) (lf 125359358771296) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 6124994650483552600078) (lf 1908841) (lf 1908841)) (node (lf 3359063) (lf 7674701315354766327856) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286739) (lf 3440993) (lf 990896383974686776) (lf 286739)) (node (lf 8412526040113757855876) (lf 9372080991117006307372) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047028807) (lf 1144052852273938552) (lf 7047028807) (lf 7047028807)) (node (lf 893003) (lf 7305658328797149446158) (lf 893003) (lf 893003))) (node (node (lf 1400971) (lf 1026919677798285319) (lf 1400971) (lf 1400971)) (node (lf 103915460010125) (lf 9371909858729212428340) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556937) (lf 1022418281220735008) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023635) (lf 990895282047123476) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 1144008871808172060) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 8053702714) (lf 134702322458773) (lf 134702322458773)) (node (lf 103972048137830297449857048) (lf 972881979761164350) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 14093884496544902529086) (lf 7674584212968361459744) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 34636696838159) (lf 10603675678) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325167) (lf 138546787582030) (lf 17114325167) (lf 17114325167)) (node (lf 123709622460577) (lf 6936714439023520940044) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260721) (lf 999895885305741348) (lf 3260721) (lf 3260721)))) (node (node (node (lf 106501) (lf 3359091) (lf 8560262131081817030716) (lf 106501)) (node (lf 1384489) (lf 1144009971319914542) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 124809334849548) (lf 15638143177) (lf 15638143177)) (node (lf 1958091) (lf 990906276760911886) (lf 1958091) (lf 1958091))) (node (node (lf 43432789811215) (lf 1105978) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637770711055) (lf 12080578612) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134467) (lf 1022421580024102948) (lf 14430134467) (lf 14430134467)) (node (lf 7852564565) (lf 1044956069761974292) (lf 7852564565) (lf 7852564565))) (node (node (lf 84023517438318590189256710) (lf 442396) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772813353) (lf 1144039658134208570) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832853195) (lf 972891875365814352) (lf 14832853195) (lf 14832853195)) (node (lf 3514795) (lf 7969786161343779700768) (lf 3514795) (lf 3514795))) (node (node (lf 14966841503) (lf 1144001175227400222) (lf 14966841503) (lf 14966841503)) (node (lf 12416589985) (lf 16912449620) (lf 12416589985) (lf 12416589985)) (node (lf 107598678076773038304280612) (lf 7010609501709550452748) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244349) (lf 8560081975002093977638) (lf 3244349) (lf 3244349)))) (node (node (node (lf 57349) (lf 3473789) (lf 8560262135479863541828) (lf 57349)) (node (lf 12416524453) (lf 9372080992216517935150) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386380) (lf 124809469083662) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906676909) (lf 6789122476433113088020) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957263) (lf 14362402902) (lf 5435957263) (lf 5435957263)) (node (lf 1369121227842846736) (lf 5637783606) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12618104419557713690646) (lf 124809469280294) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 7986667575) (lf 7674593214670058078230) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214797333) (lf 688156) (lf 2214797333) (lf 2214797333)) (node (lf 11585104750433446281258) (lf 8412724216084984234060) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 123710025162911) (lf 5903597691702104670220) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195157) (lf 8560136014899087638560) (lf 3195157) (lf 3195157))) (node (node (lf 15100813471) (lf 94563234922540) (lf 15100813471) (lf 15100813471)) (node (lf 97926090784102505085681668) (lf 1144031961552978006) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563297027211302) (lf 990910674673270796) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440973) (lf 7674674293757002055728) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1646725) (lf 10603446277) (lf 1646725) (lf 1646725)) (node (lf 33538393350181) (lf 9371864822732938641460) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707800064226900869260) (lf 1044959918052671508) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958563) (lf 990883187419037716) (lf 958563) (lf 958563))) (node (node (lf 14027202705) (lf 983047) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286643) (lf 1144039658134208566) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798002144061571222) (lf 1022435875017654328) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089211) (lf 7969849206241004863510) (lf 2089211) (lf 2089211))) (node (node (lf 7969822190145161576596) (lf 15435874332) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091061) (lf 981902372551442510) (lf 16980091061) (lf 16980091061)) (node (lf 123710025212121) (lf 999880490532110348) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277089) (lf 8560181050895361425440) (lf 3277089) (lf 3277089))) (node (node (lf 55528894341157) (lf 9298122878036193493036) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 139653010145376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 990874390923231246) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490135) (lf 7969876242132420296752) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 7231979464182001549372) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 98967723868206) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973352521) (lf 1022398488668962828) (lf 5973352521) (lf 5973352521)) (node (lf 909355) (lf 7674638246268285353998) (lf 909355) (lf 909355))) (node (node (lf 42334217805837) (lf 1144013269854748679) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 9371927873127721943092) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912656949392) (lf 1022425977802244128) (lf 114912656949392) (lf 114912656949392)) (node (lf 1859795) (lf 7969849205141493235732) (lf 1859795) (lf 1859795))) (node (node (lf 46732801187861) (lf 1144009971319816220) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 688186) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008925627905540248) (lf 1044959920871243838) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783967) (lf 6494001599448057430048) (lf 17114783967) (lf 17114783967))) (node (node (lf 10805829783) (lf 10603839518) (lf 10805829783) (lf 10805829783)) (node (lf 12819341473) (lf 1035945568885194836) (lf 12819341473) (lf 12819341473)) (node (lf 1859683) (lf 7010510422517748121612) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 8560118002699601379364) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1155205) (lf 3539315) (lf 999907981678657598) (lf 1155205)) (node (lf 7046766631) (lf 117659421818926) (lf 7046766631) (lf 7046766631)) (node (lf 6107537483) (lf 1022399588314824718) (lf 6107537483) (lf 6107537483)) (node (lf 2056395) (lf 1044957168870948878) (lf 2056395) (lf 2056395))) (node (node (lf 81605370723237347941498886) (lf 1089614) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015240155279) (lf 9372080995515052818484) (lf 105015240155279) (lf 105015240155279)) (node (lf 48933972369429) (lf 124809335046180) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443547829) (lf 6789122477532624715798) (lf 16443547829) (lf 16443547829))) (node (node (lf 118208171548823) (lf 139646432919580) (lf 118208171548823) (lf 118208171548823)) (node (lf 66524279119913) (lf 17046683706) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709890977997) (lf 124809469624400) (lf 123709890977997) (lf 123709890977997)) (node (lf 3227913) (lf 6936804522011184791584) (lf 3227913) (lf 3227913))) (node (node (lf 1318945) (lf 8264925065921484406828) (lf 1318945) (lf 1318945)) (node (lf 855787295642878112) (lf 119861129461846) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 134705812644005) (lf 990895281510252556) (lf 134705812644005) (lf 134705812644005)) (node (lf 3547567) (lf 8560118003799113007142) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335889) (lf 3383707) (lf 999917878491414608) (lf 335889)) (node (lf 15637881001) (lf 12080037940) (lf 15637881001) (lf 15637881001)) (node (lf 121509793849541) (lf 1022407285298987028) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 7674566191972782178324) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 14630838362) (lf 3288604689) (lf 3288604689)) (node (lf 11879686313) (lf 119852807913526) (lf 11879686313) (lf 11879686313)) (node (lf 135804653084887) (lf 1130506872374657072) (lf 135804653084887) (lf 135804653084887)) (node (lf 66528440164409) (lf 6936768487716607623190) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 5972959257) (lf 1026938369496236060) (lf 5972959257) (lf 5972959257)) (node (lf 33539064504349) (lf 9371972922318135263308) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699579551) (lf 7010402336126691033100) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326229) (lf 990896382364074016) (lf 3326229) (lf 3326229))) (node (node (lf 2617548835) (lf 981879282807029804) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 125358956118106) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805324288167) (lf 6124985643284297842702) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178833) (lf 7010609521500759752752) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1384601) (lf 95661135872005) (lf 1384601) (lf 1384601)) (node (lf 90673421238059478307651596) (lf 98964100202548) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535523106831) (lf 1022420479572934678) (lf 44535523106831) (lf 44535523106831)) (node (lf 974931) (lf 990888684977258516) (lf 974931) (lf 974931))) (node (node (lf 3422724115) (lf 16912449543) (lf 3422724115) (lf 3422724115)) (node (lf 31339638464533) (lf 983094) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 1044959920468590648) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347516) (lf 999907978994302998) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 119857371824266) (lf 16912449564) (lf 119857371824266) (lf 119857371824266)) (node (lf 1564735) (lf 14362001486) (lf 1564735) (lf 1564735)) (node (lf 15101321433) (lf 6936651388628737638412) (lf 15101321433) (lf 15101321433)) (node (lf 3260709) (lf 8560226086891635212320) (lf 3260709) (lf 3260709))) (node (node (lf 88255274414894044227608580) (lf 9371927868729675431980) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 118210990497987) (lf 9298194966416557129828) (lf 118210990497987) (lf 118210990497987)) (node (lf 13282196222757367775272) (lf 6789122473134578204686) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3277145) (lf 8560181059691454447664) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 90119) (lf 3440987) (lf 990910677089189936) (lf 90119)) (node (lf 99517413531813) (lf 126455380754476) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 15436021862) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541542568) (lf 7969714093854136991758) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1006739467) (lf 1144009971319816197) (lf 1006739467) (lf 1006739467)) (node (lf 95119232770189) (lf 12080283700) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412365) (lf 1022435872735952918) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023669) (lf 990893083023835156) (lf 2023669) (lf 2023669))) (node (node (lf 12013707411) (lf 1134993975837704220) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 1144052852273938486) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287332425) (lf 972880880249536572) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980549821) (lf 122060555862038) (lf 16980549821) (lf 16980549821))) (node (node (lf 33537319477269) (lf 95668115193886) (lf 33537319477269) (lf 33537319477269)) (node (lf 69823216705583) (lf 15033172046) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890961617) (lf 6936696424625011425292) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260711) (lf 1044956070567280672) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3211625) (lf 990899682778054716) (lf 1204363)) (node (lf 127005338443943) (lf 11677384750) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270279) (lf 1022413881831981068) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 999902480899211278) (lf 1958125) (lf 1958125))) (node (node (lf 112711552868493) (lf 1105974) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 8486529193584326639668) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 124809335013408) (lf 5839167571) (lf 5839167571)) (node (lf 8389599349) (lf 7674737328758622568468) (lf 8389599349) (lf 8389599349))) (node (node (lf 810731505810817156) (lf 1026919677798285340) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638441930775) (lf 14630469690) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794139) (lf 124809469526084) (lf 1794139) (lf 1794139)) (node (lf 2089185) (lf 999890387479085088) (lf 2089185) (lf 2089185))) (node (node (lf 105014166282391) (lf 123155906297886) (lf 105014166282391) (lf 105014166282391)) (node (lf 1564849) (lf 1144034160575987796) (lf 1564849) (lf 1564849)) (node (lf 1892579) (lf 990888684440387596) (lf 1892579) (lf 1892579)) (node (lf 3309881) (lf 999902482375606308) (lf 3309881) (lf 3309881)))) (node (node (node (lf 188423) (lf 3449251) (lf 999917877283455038) (lf 188423)) (node (lf 7046832169) (lf 126455514972206) (lf 7046832169) (lf 7046832169)) (node (lf 13758980235) (lf 1022418280012775438) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 7969669061156398088212) (lf 7315693645) (lf 7315693645))) (node (node (lf 783705509597364358) (lf 688133) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959783715651750) (lf 475190) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308434414017740820) (lf 1022420480646676518) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147479) (lf 7969714098252183502870) (lf 8121147479) (lf 8121147479))) (node (node (lf 963857191877664902) (lf 117653516173340) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11511308765289616048152) (lf 1026932871938080844) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 138553499295962) (lf 124809469689944) (lf 138553499295962) (lf 138553499295962)) (node (lf 3244301) (lf 999900283083882528) (lf 3244301) (lf 3244301))) (node (node (lf 53328528777233) (lf 810742496564248620) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624729795) (lf 125358687682646) (lf 13624729795) (lf 13624729795)) (node (lf 8707908163813707907236) (lf 999903580276637708) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293509) (lf 7674701309857208188966) (lf 3293509) (lf 3293509)))) (node (node (node (lf 79791760605869320014184452) (lf 3539327) (lf 1044956074325377112) (lf 79791760605869320014184452)) (node (lf 3959775243) (lf 981883680853540916) (lf 3959775243) (lf 3959775243)) (node (lf 121510062301325) (lf 1022421578950361108) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735087) (lf 6789140490831622602772) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456911) (lf 125352379449351) (lf 11879456911) (lf 11879456911)) (node (lf 3959857203) (lf 1008926169741606966) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631495) (lf 124809469362224) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872496543863466033208) (lf 990893083158052886) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14563877015) (lf 14630469660) (lf 14563877015) (lf 14563877015)) (node (lf 33538661785629) (lf 117653516222542) (lf 33538661785629) (lf 33538661785629)) (node (lf 1144037465621446814) (lf 6051198665889813790732) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3293463) (lf 7969876233336327274528) (lf 3293463) (lf 3293463))) (node (node (lf 12013838499) (lf 7896125292435443646508) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878448541828) (lf 138553095848026) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266394278) (lf 7674512145478718750734) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391829) (lf 990895283926171696) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 990895284463042616) (lf 155659)) (node (lf 8412490009117514285188) (lf 139649520484396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899528773) (lf 16912449656) (lf 4899528773) (lf 4899528773)) (node (lf 128108407095464) (lf 7305649321597894688782) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 13624254603) (lf 98959670804485) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577765) (lf 117659824472116) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396576851988690042896) (lf 1022407286104293408) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007219) (lf 7231970434992514236436) (lf 2007219) (lf 2007219))) (node (node (lf 14161207443) (lf 11543085084) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 5637783610) (lf 134702591025317) (lf 134702591025317)) (node (lf 103971162662587912732344344) (lf 1044959920737026108) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9335178535360133824700) (lf 6789140497428692369440) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 18144022421519) (lf 9371756724247253647390) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216672799) (lf 983118) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709890896033) (lf 999887087601975308) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178801) (lf 6936768495413189017636) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3506539) (lf 8560226102284798001212) (lf 1597587)) (node (lf 1035920284480454790) (lf 11677417518) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012101) (lf 1022425976460066828) (lf 15638012101) (lf 15638012101)) (node (lf 1941675) (lf 7969885230639977381902) (lf 1941675) (lf 1941675))) (node (node (lf 918828891447050372) (lf 475141) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189316623) (lf 126455917625396) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107619411) (lf 1022413883442593828) (lf 6107619411) (lf 6107619411)) (node (lf 8389566565) (lf 990910675210141716) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237015) (lf 1135006070465789980) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 1135030259721961530) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558312547387064394) (lf 124809335324742) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3227907) (lf 7010555469509138186272) (lf 3227907) (lf 3227907))) (node (node (lf 14966579351) (lf 10604183582) (lf 14966579351) (lf 14966579351)) (node (lf 1548473) (lf 15301640276) (lf 1548473) (lf 1548473)) (node (lf 57731139018789) (lf 7969822179145682452492) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473723) (lf 6789194543922755797030) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1237127) (lf 3391869) (lf 8560181070686570725444) (lf 1237127)) (node (lf 12416524455) (lf 138550143057966) (lf 12416524455) (lf 12416524455)) (node (lf 44535388921869) (lf 1022431474152505358) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315497005) (lf 6051252713483388846100) (lf 7315497005) (lf 7315497005))) (node (node (lf 1140973581) (lf 1026938371845161046) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959233624260750) (lf 112155421147190) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104419557713788998) (lf 1022431475763118118) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523800631) (lf 6789149499130388987926) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214797335) (lf 138546787237916) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665770) (lf 8486466156383682871372) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123710025195735) (lf 15235530972) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244303) (lf 7969840204539308245024) (lf 3244303) (lf 3244303))) (node (node (lf 10625756950164750401552) (lf 9297969755648862617644) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 55530505150531) (lf 14362280022) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273252903) (lf 990900779068473356) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260743) (lf 999913477626265638) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646727) (lf 1105948) (lf 1646727) (lf 1646727)) (node (lf 11745452195) (lf 8265060178308352278580) (lf 11745452195) (lf 11745452195)) (node (lf 130306960629901) (lf 1022435872601735188) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718383) (lf 8560027921910960783380) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940557) (lf 1144040758250029158) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 1144037459110920246) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 1022424879901212728) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007707) (lf 990895282181341206) (lf 1007707) (lf 1007707))) (node (node (lf 12416458905) (lf 1144037459110920220) (lf 12416458905) (lf 12416458905)) (node (lf 11658617006051033448476) (lf 8053751886) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 193520556769312) (lf 7010429357724455305228) (lf 193520556769312) (lf 193520556769312)) (node (lf 3178785) (lf 7969885240535582031904) (lf 3178785) (lf 3178785))) (node (node (lf 1351717) (lf 11543363628) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 126458870415456) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 6936651389728249266190) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408215) (lf 990896383437815856) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548883) (lf 3490145) (lf 990906279579484216) (lf 548883)) (node (lf 1368103) (lf 810743594062610478) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 124805308178464) (lf 5436416069) (lf 5436416069)) (node (lf 892971) (lf 7969741115451901263886) (lf 892971) (lf 892971))) (node (node (lf 1663115) (lf 12080021509) (lf 1663115) (lf 1663115)) (node (lf 130304812884133) (lf 8265123228703135580212) (lf 130304812884133) (lf 130304812884133)) (node (lf 123709085556881) (lf 1022420480244023328) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023603) (lf 999902481301864468) (lf 2023603) (lf 2023603))) (node (node (lf 46731190509587) (lf 1008901980485435420) (lf 46731190509587) (lf 46731190509587)) (node (lf 6936804533563976614036) (lf 139646433083450) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509769) (lf 1022435875420307518) (lf 123709622509769) (lf 123709622509769)) (node (lf 1720444884832141374) (lf 990882088712699936) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1288063580436160534) (lf 1144001175226892318) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 17114325151) (lf 139646433427534) (lf 17114325151) (lf 17114325151)) (node (lf 15101272225) (lf 7674584201973245181964) (lf 15101272225) (lf 15101272225)) (node (lf 3309873) (lf 8560081973902582349860) (lf 3309873) (lf 3309873)))) (node (node (node (lf 172037) (lf 3391859) (lf 122060556173372) (lf 172037)) (node (lf 2751782949) (lf 112161863598126) (lf 2751782949) (lf 2751782949)) (node (lf 8560262142083443769540) (lf 124809469067276) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958059) (lf 999913476015652878) (lf 1958059) (lf 1958059))) (node (node (lf 43433863667727) (lf 13690830855) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943849737030778894) (lf 138550545711156) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134419) (lf 1022424878559035428) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 6051252714582900473878) (lf 7852433461) (lf 7852433461))) (node (node (lf 84023517546404981246148614) (lf 8053506076) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 66524279136309) (lf 15435874362) (lf 66524279136309) (lf 66524279136309)) (node (lf 14967070931) (lf 1022435876628267088) (lf 14967070931) (lf 14967070931)) (node (lf 3383707) (lf 990888685782564896) (lf 3383707) (lf 3383707))) (node (node (lf 122606218043535) (lf 9372080983420424912926) (lf 122606218043535) (lf 122606218043535)) (node (lf 1515697) (lf 17046683732) (lf 1515697) (lf 1515697)) (node (lf 107598678076771388835266596) (lf 7231970430594467725324) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277117) (lf 6936804525309719674918) (lf 3277117) (lf 3277117)))) (node (node (node (lf 139271) (lf 3506557) (lf 122060556238916) (lf 139271)) (node (lf 15637749925) (lf 98959939256372) (lf 15637749925) (lf 15637749925)) (node (lf 12249124496039062568972) (lf 1044959917650018318) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980484301) (lf 6936696429023057936404) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214731789) (lf 117655797940229) (lf 2214731789) (lf 2214731789)) (node (lf 1369121227708629008) (lf 119852807864374) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 122610110882003) (lf 1044959919260631078) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783975) (lf 7969741119849947774998) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410069) (lf 8053751836) (lf 3825410069) (lf 3825410069)) (node (lf 11585104751532957909034) (lf 123158993305676) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202699612375) (lf 6124958620587021942796) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227925) (lf 7231979448788838760480) (lf 3227925) (lf 3227925))) (node (node (lf 15100813457) (lf 11543167020) (lf 15100813457) (lf 15100813457)) (node (lf 97926681079912863791333380) (lf 123159932829786) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777095) (lf 122060555780108) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457357) (lf 990893084902883376) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1253521) (lf 10604306462) (lf 1253521) (lf 1253521)) (node (lf 26941055082509) (lf 98961684283444) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 1022405086409916438) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958547) (lf 6936768486617095995412) (lf 958547) (lf 958547))) (node (node (lf 7674638256168252850316) (lf 1106040) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339638579221) (lf 15435874358) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076770979996205891734) (lf 120958627897400) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056411) (lf 990896381692985366) (lf 2056411) (lf 2056411))) (node (node (lf 14698143891) (lf 1135033558256893980) (lf 14698143891) (lf 14698143891)) (node (lf 16980091053) (lf 1008923970718318670) (lf 16980091053) (lf 16980091053)) (node (lf 15101321437) (lf 8559955859918876213260) (lf 15101321437) (lf 15101321437)) (node (lf 3178789) (lf 7969930276531855818784) (lf 3178789) (lf 3178789))) (node (node (lf 88253503491431971867082756) (lf 9371909854331165917228) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 9372081019704308629600) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 999881590177972238) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178841) (lf 8560172052492199690288) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 7674701321951836094524) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 9297969756748374245422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094345) (lf 1022399588180606988) (lf 7047094345) (lf 7047094345)) (node (lf 811083) (lf 990888684574605326) (lf 811083) (lf 811083))) (node (node (lf 80999653353768227677749252) (lf 3892756485) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 8412724202890844700724) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123159329734800) (lf 1022431475360464928) (lf 123159329734800) (lf 123159329734800)) (node (lf 1859763) (lf 990896381558767636) (lf 1859763) (lf 1859763))) (node (node (lf 83417800140907063963435012) (lf 98959670804508) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857884217955877012) (lf 139646433132602) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159866687640) (lf 1022425980218163268) (lf 123159866687640) (lf 123159866687640)) (node (lf 17114718431) (lf 6789149504627947126816) (lf 17114718431) (lf 17114718431))) (node (node (lf 10805829775) (lf 10603888670) (lf 10805829775) (lf 10805829775)) (node (lf 1564861) (lf 14362001492) (lf 1564861) (lf 1564861)) (node (lf 827491) (lf 990883186882166796) (lf 827491) (lf 827491)) (node (lf 3424567) (lf 7010609514903689986084) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1220741) (lf 3252619) (lf 990906279982137406) (lf 1220741)) (node (lf 3288670245) (lf 119858445107246) (lf 3288670245) (lf 3288670245)) (node (lf 5167996939) (lf 1022405085873045518) (lf 5167996939) (lf 5167996939)) (node (lf 1663147) (lf 5903633724897170210836) (lf 1663147) (lf 1663147))) (node (node (lf 81605370723245044590043142) (lf 638983) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015105904807) (lf 112155286782006) (lf 105015105904807) (lf 105015105904807)) (node (lf 46734814781461) (lf 124809469263908) (lf 46734814781461) (lf 46734814781461)) (node (lf 138554908639412) (lf 6936696430122569564182) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 118208171532435) (lf 1026932871938015260) (lf 118208171532435) (lf 118208171532435)) (node (lf 66524279119897) (lf 139646433427514) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103322218715) (lf 1044959922079203408) (lf 139103322218715) (lf 139103322218715)) (node (lf 3260681) (lf 7010591498306157215776) (lf 3260681) (lf 3260681))) (node (node (lf 53328528793629) (lf 9371729710346070769708) (lf 53328528793629) (lf 53328528793629)) (node (lf 4765294659) (lf 981902374564741206) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 999902480764993548) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178821) (lf 7010609516003201613862) (lf 3178821) (lf 3178821)))) (node (node (node (lf 598033) (lf 3408255) (lf 8560262142076933308496) (lf 598033)) (node (lf 1400875) (lf 98964100005940) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1022408384810631188) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735143) (lf 7969714097152671875092) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436088337) (lf 1144034161180262490) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 123151745450038) (lf 11879686289) (lf 11879686289)) (node (lf 122610110881943) (lf 1022424879364341808) (lf 122610110881943) (lf 122610110881943)) (node (lf 66528306077753) (lf 7231916392896497319958) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5973155865) (lf 1035945568885194780) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860085) (lf 126457528238156) (lf 68723570860085) (lf 68723570860085)) (node (lf 1144037465621479638) (lf 7969633027961332547596) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3162391) (lf 999903581618815008) (lf 3162391) (lf 3162391))) (node (node (lf 2885984291) (lf 11543199788) (lf 2885984291) (lf 2885984291)) (node (lf 125907840344261) (lf 9298185953719744233562) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608413863) (lf 6789068429939049660430) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244369) (lf 7231970450385677025328) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646745) (lf 95661135872007) (lf 1646745) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 1135006070466002996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322920481182758551622) (lf 1022421579084578838) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 974899) (lf 999895884231999508) (lf 974899) (lf 974899))) (node (node (lf 5570207763) (lf 16912539772) (lf 5570207763) (lf 5570207763)) (node (lf 33538661720085) (lf 16912449590) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287348821) (lf 1022421581634715708) (lf 53332287348821) (lf 53332287348821)) (node (lf 1711436586065756220) (lf 7969930271034297679894) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 14631026834) (lf 17046683676) (lf 14631026834) (lf 14631026834)) (node (lf 34638576148527) (lf 117655797940302) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025179297) (lf 990874390789013516) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309861) (lf 990910676015448096) (lf 3309861) (lf 3309861))) (node (node (lf 95119098552483) (lf 123156845821996) (lf 95119098552483) (lf 95119098552483)) (node (lf 127008023060679) (lf 9371981942711529554020) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196222757233557544) (lf 6936696425724523053070) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3293529) (lf 7969930285327948841008) (lf 3293529) (lf 3293529)))))))
set_option maxRecDepth 524288 in
private def p30132 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1abc322859f063a0c6c0f783590b6a1bf489dc81d108e214a89cc4db09c606ea89bc1cd224e144a3afc8490ebd20de42888370d0944d623e84cd117144968928762a2671fe43aac84b0ea944c64e8835f13c944be3a2873aa25b1dcc0e747518f2e203c3a8512b81f604d2894c16702811e7e423879e9073211c41c86848f3721443cd47fb907e1fea3a6c8490e99449e3fd9125907e1dca3a2c84b0e89448e0798082a2430f34261511f8fca131288ec7790e751cfe033873f0ff9446e033849322331cf441f87de8ef720fc3bd418182e6020a0bfc181004e05fa88bc15102be134237dd06f0d62185437d5115847e07da889c7b30f7a2032888c6f1070620125fccbf910051fc642387f0a21f03d4041510d8f7a1eca885c2d9059520964198824a1af1bc41c190d68e2b1bc41748381069d19fe37687150cfe0d3a884c8130add441e84a884ca0e31bc483851058de214b2881c8511025425e2d09096a2031b2c32f8712a1ff039c06250e187e6174239bc73721c11156327809d08a943f621780828a5312bc29450fb8eea43e639f80668f4720fc3d150f78ffe1e9e40787a6905b177c3054625905a1892544c6b115111cce399884ea1eb217440150e18dde14b4295861b21c11c66376871890b701ec03f81d8902f199438c48058d9e1c5a39bc6eb10b6217c39b8733109a201487a47358e6a205a862c067218a0d1a87ac52d0a56185433b86fa8293042c0a4451f8e221caa28dc4ff09a113e628d807f0a3d13ce27c869509e543ce33386ed0d9e0e3438a50f18dda1b2c32f8714a1df096c30545d58b421752876c25104961712875c5a70b5608b2415c73710561892874c625109a2174415480b8e6a202a873c64b21cb1bb433986fb211b213439b880310b64232339c4410cca1bb433986770e26127c294444790a22012221c447088600ca871c713093f127c402482390462182870c67d0e25437e2d485ab0065437636687128faf20cc3eb50db8dda1c5286cc5a50d7219442e250cba196216a411c8471045425e1f985d48fe7209441987f28e37425c38d50d785d20d3a86ac26305d20d5a869c4a7099d434637586faa19f18c431390ce8e271bb438950cf8d721712866c80321972174426478d90661e32864c22b0cda08ba863c051045619b485050c58f4a1cfe418873ea1870f0c20243218082092c0f18210862f0c5c3478320815300f414880a8a1831d544258770820f042408386a2a17f109424e4f838d2e1a842784f6f89ae13743514f6d9eda3dbc2088f769efb3df47c1841f1eed3df6210841d1ef93db6209841d1ed942f62d385e10c8142ee0f1820e9eeb0c6c18b86bd04ae182a7b5c24d04960a7a7b1cf630822103c7b24f639eda105c7b14f299e523dd42078f6a9e53105420d8f629e37091c1218f2b051a3c3a785cf0b1e5208dc78d4f0b847a090c78550b98472091c79450b7848a0d02093c10502d6049a85ac2690cb6111432050b389d6139c35150b1884a1282857c0530852020a856c295214942ae082830d024d42a685280ab0cb60a7a853c4330c19429601e80a88ef3212c3bc50a1849642821d6c3a3076a0eb47ee50a180a2078c11742b985724216028824d04611f2e42487caa0e7125404147ab86ae066c3b5c7ab10a21daa381c737109a1c0a0ccc385016e06625f1c6ed0d9e0e3c38d4b8d971a1c0c42687370f5220d41a786210d092e3630986170d0a0d3c4d6c839108e1eb2417c10302551f663ec86250e6a20ba3ccc4a709fe133a303c60717c625d483989ad18161bb45c6837d15ee1b3c38b885b10be1cdc3998811109a1eac59b82e9210a1e6460483932142291c503826306c20d3a84dc17702f200ca84ac85d0f512e363038be320e626b45c68c0a97971bb417486cf06ae420c38a4b8d92ea2e345e58b37212a150460483652135425659b909520912f2e59b86f70dda14c45e5885b10be1cdc399884d0f5642146048657214a1e6438750a586b20ddc1ba8a07155e09841738354971b2e345af84870cca1bb45d88c070d86142438990a3a11215b25fcc85d1021127e399885e8933126403d849e88ab121c21c84548f331bb44269085181221043f287990d4a1aec35c8c07155e2fe45d886c30a120d74173811d0dc613242d78304a14319641bb86f70e1e15046038bb116be142483e8b8ca10b0d94842509fa03a36d4228901ea0d7121c2b8460798161bb460386c320d61bb4303509d8dda1eac3d887330e6a217c40587130c3614b213fc64f04fd426e84a907ea13319641bb82a2a12f420c1a9509587062bda849c487212313fc2b645c38b4a170a847c763107e1d3a846c6ed0cca1104389867d0a512f2e376855917962e3436686650e25422e376838906c209841a95089a0da2042839d073180d421e1ee8032a10b1bfc3588bb0a0ff1bb483f8737109a1bfc33986790e2e0d44841c85f210321443d5507f8dda1ea442d83510cfe1c5a13fc09d04fd41ee173834ea0e7302c83d8c0b0d861bb4839507d890e15b2839c71710b61cdc4088975037e41cc2b7507b871e2bda83cc42f0c1941de3768803100a1cdc399884d10be1bec3088712a0d7217c399880520d541d60df856ea0e714245d8507185d20d52837c6ef095214a2836c85d10b541ae29584a91761181e38986651719181630280810c0d) (ReplayFast.packedGroup 6 0x129c37186e7099e105488b824907e217ec413880f0f821cec05a91a115a610e42448480a34316b422683d70985467e40785faa33b432c37e519b8786100a8ccc6fd220e0d423fac7f50e85460e35386c72306140483783eb100e46242f251978cd61b5c2f585e504a2183a8cac2510455464e1ab825f0c8146468a684f2a31f1ac48b5518d87aa1eec03341e187e61b4445088a50a02129c0f084cf15d21fc42a8886122b62c028c5c8191081462640e85ed0dc5461e32983df0b8546161998318a2e3202c3a151098ca245c2425c7331085202612e860c8a071bec884447f8d4e142437d88430dcd07861f98661088212bc37786d10b421ac48378809100e1f6c41287f11072120c23f884b0baa133c05b80b5083e08f40f085030e761e2410e5183895e140483784cf0fe2201a8c0c091019545fe06e917d8e761e5c16a517b8bde44563239114a2f3082c18c51778c9a1bf28b6c1bf22d91bee22387330df545d609b91738ebe1cc28b8c6b90b85456629e915921a145be04880c4a2db14ac5fccbf90add45ae32590d0a2cf098c8b35169a19a43428b3c3650dfa45968838352a2c703cc0ec51618a7a14ea8afc4410a5d457616f82dd0105455e3f48806a29b042c0a051438d561424371513f8e761e5c16b513d8a9e44be259853aa257455c2b7511587a616ca870c5050dc543562d285c30b8e1a2435e82530c820a0410650ab84b61832854c3c3080d41fe39687309e371404371443d887a41ba751c04b227d372601a912e97971bac89e47ab8de21eaa5c6c6eb171921762d2914c8df71bac37d4851807a42a2425c6d121c121261248f1a908f0d9483f484587062f2a41fc6f11d4520f6023912a907716848a148358dda3722294c6ef0a5120ce01c911490630dfc86a48058dda2012414c16b21552086045817a86a71bc41a945b38b3e16ca08fc037023d17462d085d083f300e40fc41fb807207ea0fbc03903ed0f5e01d83d687ab00ec1ea43d980760f6204fc035013d028601a80a0814700d40514137808e04da09ac047026904e602381388267011c0994123806e048a05cc045017102f602280bc8177011405d40bf808a02fa10fc049043d08860248220843b012410e4125806e04921edc03b07b507f601c81fc844701241114121806e04821fbc04b07ed0fe602583f887eb012c1fa43fb80960fea38bc6ed0e2d1f9e42887e68e8321743a0481990ba20823f6c85d0fd91f1641887c48f0f20c43c3477d90621df23a4c8310e911e5641887948fc320c43f047cf90621f3a397c83f0e5d1f0e41f87c28f0b20fc3c24763907e1d8a3abc83f0ead1fd640c87f48fd720643f5476d90321db2312c8330c49207642388448f3b211c3ce47e9908e1fa23e4c84710391eee3dd87c890031eec40047e38f761f8a3e9c7bb0fa5203e40788288f73203c3dc4797901e1e5a3c4c80f0f111dfe407877e8f83212c3e0472d90921cb23c0c8490f011a1641e86848e8720ec3424741906a1a12033c74300cd1cee3a080668e731cec03347318e72019a00dc73100351cbe397801a8f7b0f4c32386b508ae026415281ef0b6d1c6e1c386670dda098c38d47b38f661ef443390da902f1bb440b434f8de20d3a1abc6f106ad0d46378835086ab1bc41aa47018dd61c02296c6ef0a5914ae377852a8a5f1bbc29745b58b3e16d22dbc59f0b6d45460299150a253013c89450ff809a43fa863c24b218d432602890c8815303b405450ed8b4a43b2861c053218505260278148a2b7199486e50bb849642ea093c03f024d429e12e90a684570144115422d80a208b2117c051045d08ce0288232880f014c203440b80a6102a202c0530809100e02984028813014c20447238dea1c8a118c0510461083e020820e8a771bdc29d40af807a02ba055c03d015507b62d581ec879716a41e5412b807e04aa094c03f0251031e02680c68197013406545eb8b4e17aa417c03f105d050e0278142828b013c0a24147809e051a064c04d0191030e02680c2818b013406240ad807a02b2058c03d016105060278140825b00fc09645c58b4a17122e4c5a50b9117a62d385e88bcf169c2f345e58b4e1792106c0410419085602082148423010410842138082084a1f1c04307c50f8602183e087cf010c1f343e580860f921f4c04307d1171e2d285c68b9716942e5470f8de61c3a594c6eb165100960208024a1d7014487551598c962b4a396c72d003544fe070913ea2af06fc49a513f882244fa8aac53102fd0f2620385a907921a8a25ac4b5096e00ca8a9cfb11fa60ca476e5151878e10128a7c04d00a20b22594c6ef0de22ca28a6c5ab0c7608441504bfd8b3e16845fe51039b8a3a7c0c28f5ca07b3acc0c28dd69cb739746ed847d1cb50096036802504213d66715904108fa40f2381cf591c0211f47ad46638dd61c0a2e9c5a10cc61b4c2e9484fa206213a2e9c21b0ba5452e35786450dfb1bac37e478b90661e2a83dc44120dd1bfe37586fe9d47098c83d4dc9895e14aa3edc8330fb51ea67518dc9030a3d82381c7030f51136626c86a2a2931bc4131837f069d26b64d68684a28f07d46595145846e335a897c067225e028a401c80310ba20442b6481f9066207a8a1c65f0ba1450624881cd0fc220c43ba473d907e1cf4033513f8922446688c8066a23b019c88e81f6a27b)) (q (ReplayFast.packedGroup 6 0x138420352c981ae00d402380fb0e721d5496452cb8c5e18fc23b50fd82de039487e52c9830a04820f9c1f307b14b1e35e85caa58b1f4c3b4488189820efc1ea47978cd61c8a169c73b0f2e0b4a43fc88b11020e0c43f52c380fa148a960c46709454afe07784a0a57b04cc00a821c881310a420452bb8c4e18d423b52b98cb6485a95bc75f10794ad60408079094144a60859128a567105439e52b18c5a18fc14f52af8cb211a635d870e88b7116c2348640a55b097491352ab82b203ec2668136a5530444953c08b03054a96177834ca5471d5c3a752a18b7e0f9294fc02f08054a7607d8120a537079c108431584ae00b40838315253316f41085297849608aa94ac5bf0c1d1d2e2c3852480c7018c02f806503ee1dfc3ad874b2527047c007809ea473018c02f8011002a48e2948c4e302894a3e0828128a51b177c3065239813e48e4090528b811602aa944c2210f021dda943d23901414a162c984a0a507164c24d528180d601cc03e826904e208341778032817b021c05e527f8b760f92341c08901c6031233fc6f10cf618943d788630cfd19ee33d86832107436c841834ea4fb023493dc0ef015549e61298210a4ef07740fd82210b5a173430550fd808643f200bd0f900ce1d943e98137002e0fd293ac4b309e949ce30890daa4e3034c0688f32a4df037c06a8dfa9feb107420b8ff4a4db00dc01d80391cd149ae20e8d3ea4d31dfc39d480f8e7617fe40785fea00f3cdc803856b200120ee42586fe904712d427a46cb8d9643c4411883aa4cf2074430526583ba07da931c28d041d498663a82ff1981497e38286b907ca11c2854c5c3230e42a292ec64d0e01496e0b6812ca4b301ec0ec5257a1961bfa911d06d2445495627f811d24a7129c2625251823e1d543b0417d811605f2927c1ef04fd493633390daa4971e741815249823a0c0a923c48716a149164b08b9f023a2a3a917c4ff245e146a921c6a70dfd49061b69176a47f129c8fb51778d6245da91ec4ff0add48ee32385b6a4731d243ac52378d861c5a91ad233173e14245e752338a0a13fc5d952318c961c02917c56f0fda2042916c61b0a5d48ae5898487161948a6361920aa447488c0655227886a183a912c11d12fd488e1c7880483c312a40f0483f86be20fa910c6b10dfd487e1b2835f1255487630b86fca43709a4151521984d20b2a90bc2690c8147be32591eea42b17bc2da5213895214aa2dbc3d30b6d4846105831ea41f29c42438a7aa0ff22dc83f520d8c96482a8bcc6bd22f1482e86890cb0e2d48263f3885ea40f1b6c35152058d7a170a901c61f0a5d48063f387eea3ff022401951c18cde47028fec64d21a11b4e36986c9180d47ee3338a46a3f31b3c3648c1097c719945f151f7826247d628084d0a3a30ba48e851f382c205028f8c20b0b8947be32689e8a3db16843698838a3d70e0459e510587020ba41ab8623220947a6220852ca3cf0e04174836506a147961b586b30dfd478e30990d0a3c31ed43ab811ea3bf1a9c3588bb2a3bb1d0442650fba1f607228edc73d0e9d476604091d780fa14928eac6c908fd474e09886d50a37129c28d51d185ca29a28e7c63f0545473625784a9173d46f61748350a3730e2c1c08a2ea2b3456455b835d167545661b5836514d144ae12782309a9b01e403e81d8932314b42208b8e909f17b42e240cb81961ca4065899115c22bac392912b15f91226332848887e301dc25140cb95fe032c57086b11a9a1a341f8884f22c22b4c32591b921a13c1e1d387229a9b2b8457f83f122b2213c4c880cb0e4e2c048e686b10dd6032c6a68ae3094e1b344c88afd0a0241942cb8f851e0e1c5c8248861074a0e7c3f491bd1072131452e82e3022a0c6a783c19102923c1a8e6c6b10966458456c8ad30c964344426906d102e0e2456351cb9e0a063c71d51c9852e19028e0c3950e4545661f88aff15c21ac4427915923732134836872715fa470458051b5841619542e5484f95c22bac57e850915fe1ac44c88935037e46cc42751a58e6a15ba2a8c0770a490fc65708ae915fe12a435883f089031ac48b590cd08790fc649a852b1016215c8da861521a1078636191a4819746e43948aff019646e457e86a70a9e2b8c2a88b0115b2456c42f873310c220743f887e910c61f6c366866513222b840f08af707e21202895c50922562c028dfc26105ce0d528dccae123722c04575899115fa1424895d12b0d86204483691bea38b42242b751b9a3721be44c880cb0e56155c8e251c784c20d528e2cae315d62b8449a81bf2366470e35884ff109f1bfc427856ea3831b0c8dfc7130cca2b628dec7e9103a20e426282f70dcd46de20f82492233446424740cb95d2032c3938b0115fa1b0c56c866508821c4c8db885e8197032c2b251bb8c8a1abc86840cb819646e63928afea36f111c29640cb95fa1a9c57491b715b1024e04980caa36f110449a91b58a5a202c42b86ff23670d9456351b1811a42928d7c4a9234945862229160a35b46a42b75077a0ee14bc30a861b091146ae35b8838a34b1ac437d90770a5e217c8d24737a0ee1cda8d4c81310221ccc83690d10c221c4a8d3d06d0a5e469630d8712a3470fac26751a180520bc288bc5ed07d617922fdc80b0a551226389885f0e664342240caf30c8a43421f8c5ad0d4e173445088a50a02) (ReplayFast.packedGroup 6 0x13045d94ce399ea342417d8c6e90ff25b42d385a50c0a21fc67a8d371a9631bc6688ce31a2e107c070815700920c9499a487f92da21fc6778c6309822a1a43fc63b0c620b1c2d385a50c0a057c9da8d2919d2347466b8d3f08320ab443f832527794efe0b4928ea77b038499a53bb8b4e16941bb860502ca16ac64a8ca3193632ac3708aab17664d7c62d93af277208bc9db53b982c2040c09453b79922325463b832915f94ed63708ab494b70ca452d53b3a766319417c8c5ca7670bec17e8cb2a763331c17d8c5e9557325c64a869f0b4a1a2c647831905f22aaa9d7c07d040e04b2960c58d25814eb6682856b1a1105960b293ab8b4e169430253a988ce02aa9bbc5a50b4e4ddc49653a7848608f46565269a4d207f288ec03b007232da552c41f08363482550c1dd22392a7e2d285a7154a2a7c2f78aa082cb0ee40b253a381ae037c618539f8e7a1ce43a392938eaa4a4a4a0c5a50b4e325c6558c2118b6327c64d818b08a2251449fc9410bde24fa0b2c65906ee18ec0b29393876e0a7a5cdc46d07cd256e5cd8ba082cb196434583770e1e05942c6895b08ce12624b6c037007631a24adc63b076e0a8a0b2c3b702c9254e9b684f9273a254c4ad896d0a02352a475c7b91856061463247b9830e4e7a0b2d37f061a0bcc12a816506ee169c2d582730e5208bc2d386f90aca32ac64e8c910b9e1c949734565a736169c9cb856500921ee46358c7518c2173c208936d11d62fbc0e28b9c8f73012406f803702aa1ee49b6841f030e44fc66d47b982aa00dc06f8d33272610443dc873a89db008403480aa82cb196434583770e1e18ec0b284ed076e0a7c9cac30d26fd4d1669f856b1a950596029863b0b4e16a42c68425080e4b0415282a30082095407a934502ca020a276c5a70b5616a42028081045e196431d8377076e0a8c345870f04e6022c2764565998e335c9ca8c5e89db169c2d4840500f618ec31893a3274a1a74213840b00ea014c34980ab21be150c2a08725074a13b408584f489db4e6c2d385a9080a109c206840b0aca13b40c693a7272e4e749cc80df11c600dc0aa9348a74f4e6c62d8c9f1922326463b8c3f192600dc02482ad029a035416953a58112031a9d1c3a5058d4e867b5822ea73f062460e539da71a4e5c2b58d09272a352a7becf7d272e107c20e8d4aa7374e6c674823919ad4e6e123823d19854e4e9c98d0ea733037c637939902ba238c3c988e10e794e6606f82d718c14e5e6828d3f18da4e560c3936ca727061c1b8539199524e3e69e856b1a8d4e36637856b18d94e2e2138524a7132d0c1e98b6c98b331ac2668c58969305a40964b47969a2d242f78b46a70f0414095536da6da25ea9c2c5ef155d2aae2d78aaaa7071d3405c53818ede1d7c099537f8b4a16ac9a0537d99f21b846a1537b97de17bc5f65379804e02aa9bbc9290bde249a9bac5af19354dce0a78134a6e31f143b24c838096011c6414b9d81ba44fa0b2c16526dd2e6e2d285a7173a17bc5cd536f8d261a742d385a9080a13da9b6c5a50b4e25d42f78970a6d7169c2d5822ea6d3329c9b3cd3b0ad6350a9b2c6230a5d4d8e2d285ab04ae08429b0d15709894d7e64d84c1194514ae257852aa6bb16942d483e480e301c403c80ef01ea21729adc2af05a54d66231842b07c54d5e1948c76a67b00fc99e5355998231d417e8cfca6a710ac077846509454d4642f908106a14d3e61a818518e14d366538c35030a496c638534b845e0b1a960c0ef25814d2639e9328a68b05cc041825926894d1e19082c6a68b0954150449b81de126a9a1c17902ee437a9a0c25504214cfe64a8c8f05fa316a21dcd311a8e133464543cf8c8e0f3c21d8456a67b041404590dea67710cc99cc0f509414cde35c870ea3e31af48f8482d885220b239fc73f0a1d4cd639d87a7216d4cce313862f05954cc60f482f0a65f0c84991932d8caa170a948c167252120b6128882c91cf1b842d788e68bc70f0c1f244ef8bc608ba274c4e909de1a8a995c7710eaa047a994c77303994c9e127822ea64b040c0b08144a647078c106532181da429298fd31f05660ad47d8531fa63e0ab470d81b31fd14c7e7e281b31c2546562f591950bc94c762e582570b854c6e32983dd0b954c6632d82a4a62f36fc7d382771fd14bae28486c325d615ba977d2ef10814c56222853a8a071424281531390821b9a83bc6cd095e41da988d19d0e25050e0b18142a61f4344866915ea61b155c391481990322132985c4b309e144b639e912ca613153c8b053078e8e027a2e8c6e3231617423cdc79b10854c1686d861d069d4c0e3ce881d10720c0c25e86e6a6031b6c2f252ff902a15b297ec6c30e254bee14f82a505be02aa8c2c86310c2207c40e85b50dca07bc8c252f98d2e0c6297bc54f09e1065e3b68196a5eb082c32a829ea5e741b486d52f186ca1c02977d06d0e254bb6359835f0df94bae8448712a3e319548f852e98d624342973c60717dd4b9601680270276208a087c2fd03ed0436087810d0d454b8e33682c6a5c3030c39852df898203ec091447b8c4e18d423a447388f618b423952dd88de118432052db823e0d043d3875aa5b305a409452d78efe1f1a95cc2c325714b562e7821ea5a70cb42e7822081871d7c3c08133043a063415480c2a5a300d406d8730a59f175c20252cd8bb6))) (q (q (ReplayFast.packedGroup 6 0x3ac05550c1823e43040e453d3a7a6386a9f8c0eb21494fbe7f5823d27cd4fb60628e1aa7d70ee479653e9889a11440558da0a7cf08bc7d853e5831e4f8e0858edca7c313049efc3e11fbd4f761e1842307c14f6e37093d987723f4a9ebc41107e94f563d38766828f06740a353d385823f729e8c57d1fd14f3e0d98682a79b06340c786831c354f2e04480e301554f2600980a0a78f08ec11b8fd3061a3e3a9e2c08b10a1338e0828ce2a567012c95953c3803e008c04153c183ce0bc200ec01d0042020a9dec10702510c1e18783070d454a4e3a29292a74f10c49cec4db08054e6623683e0a72f012c1df918ca6ef10cc2c684a2811f0974305408d811a023c32053498862059c26f851ca1ef145487b8346a54310bc9505323856a02e296bc24b2645045e01b8116a56f00dc0ac841d022d4abe0d880c8a52b038c852528d807a03ac04152698f821f321bcc379255d47b6206807b0f7e220422680aaa3c306bc0a351d7899a04d28cdc07d00fe4a323dbc23b0f6d45162179294a24f449c28750c58af207627bec73b0f4e0d027b5c7890441345e12083270681338e0b681288f9f08dc0ee81fa800b1f3c87c800507e9305e06e93489557108c8cd4aa78076106487c4aa588c60f8254fc6bb0d72084254cc09121bd250631d8940950b4ecc6588ceb05fe318a4a9c0d1189d250615292790545225662d8159194521fe15682d08f73053407d81328f6f0c941a046df8b4e1b7c5d983d316c11b7e2f78b5f07a62ec22b2c5a51551150e5528d29082e34fa1b8d3a7228a3302116c2ff24c905960ae815518dd045e87c8759024101d61bb863b0cb208b403a82a504a60a8a03ac6590c760ddc1168f6b046a01f403c806d0b521694345870f00ea0f949d58117037a05943dc86930d3a169c13986f901164a2c99e90df0a86119c085852506e2094c9cb8f7d273a4e6420284f70aca254c67181871a2e33aa1b8c07d00da18ec3dc915d053d08b632c868b06ee1c3c0b2822d0042008c0348371251615040c1437180d6008c32c868b06ee18ec34f85a50b560a949e18210845b169432c868b06ee059431d869f0b560f04116807701da1eda116c65906ee05941e085a90b4a1a2c387807507ca4eac08b81bd0c761ee413986f90106052c116828d01164a2c99e90df0a86119c07c810b02ea13e42658371128221fc5528cfd112a31d21b8d28b08ce0a3488e869f0d160c6499e86df19d64ecc1b846dfa516119c99e81870dbe31d420f8c6c86e3343c6328d0118fa3414124841b153e011c06f8731037e4ada116c14b0cb20ddc0b285a90b4a1a2c03a83e52756045c31d87b90d3e169c2d58273054a0844179831b020a05840b690df010a02441b8896d1092343c6808c2b1a12312463e8421049200ec06b86e1008a063c39890f90e9a1e9405c834305520ca41168cc69093062461c8c2d1866306c2108249109125b6675818918510dc61b8936d1a1d1ee6020803d054901d69d5811702ca196434583770e1e18ec34f85a50b561be4037807500f601fc040840d07821ee44a087b7854a0844947831a86e31be41b887b70e924db461c80d7013d250634f868b04e60a34045933d0632437c07c887f0dbe225467e8cb105fe4dda44ac155276647841b8487f8d3e1a2c18c8d0f19d64ecc9bb47b9878209cc3dc8d0f19d609240ad887f051a022c945933d1966437c236846712da4ecc0858d011a0a31f42d780df008e49a243fd28f11d51ee61e081870dbe4a3c3dc484980761b8402280d121891b7e34f85a50d1609cc146928b267a0c6462e846d08ce25b463a8c6318da31a412082f90b5e056c06f889524d10f0631d869f0b4a16ac34582a3053e4cf49de41fda1f21b843d28346822f16942d3894123ae43bc0b286590d160ddc43f870f0b12475c31d869f12824eec18d9279054a03b41dd8c9518b6055c99f8c8f0b5216946308c9b182e169c1398cab10922aac9e0841b0dbe16bc226854126ee07f45538a8515324b5c27c85250eee045c25f83c10996059c3af852f18ee04dc403832323d949e62d285ab24f1475e2d286590d160ddc387887f0b1225049dd869f02ca0c6c31d85ab053e475c10853bb82da14924a0c5a90b4a1964345837710fe31840b2863b0d3e16ac03d807f01024eec4a082a3053e02ac1088027278704a418d4941886210d4040807f00f616942d583bb2782498c9478940a78318ec94582a4a77721fc2188427086a103404085a90b4a1964345837718c2059431c863b0d3e16ac226847527760c6c108829f0776326c64e933f191e0efc65592d784e621242d781fd25ae0f5a9ddc07f251d4ede07080d3189d318621683e490ff16a42d286590d160ddc387887f07ca02040b28c610b4e16ac11793b7077632529dbc65906ee1a2c387816510fe318431d869f0b4a16ac9dd82a5276e094c9dec31b04214ede2d285a927720f9421783bb276e328c3708caaa7770ddc32c868b0e1e21fc9d8c5a50b522e6a630c63b0b4a16a45cd82a290ff1c949dd83bb07521a7c31d83770cb20a7c15185a70b4a18140b2868b0e1e16ac13993bf063608441908081046a4b0443f8ce318c233ac6778c6319fa13049b6933586ba2c72630c96d0b4e1694302815f2762012468b8c6d18ea318420f80e1227d345e2d385a50c0a0bec6878d010dc2) (ReplayFast.packedGroup 6 0x39dc0a68037061a3f9419a8fdf03e60efc21a804700ca03e4011801f099604dc1ef87610eca17343e090f9019a020c0b885191e5a182c06b80df0b5a36847f183d7089a126a2eec75f026d13be26581f287bf04dc96283f8861f0bbc21a80270046007c01693f5061e182c25a9206866b00bc950430d805a00bc1868315a5423f7a186d2ab0ec21d540a685dd25be16b41798210820f05340238065004e10cc2178fe31fbe4b448f68da080cb00b411a806502163b740838fd3048209247c78feb07be10a421a842f1fc23f947ef83151cee0c341798335042216b42ee4315820e3f4c1248feb04823e3c11d8fb1046a00b466d8cdd06290f7e0838fd304923fac1208f8f04763ec411a802d19b63374277831587be0c52277c1071fa608ec7d88235005a13bc11745dd89820efc955937107b113be0838fd304823e3c1248feb04763ec4016823509de177494c8cdb19ba4ab608881130d45449e0b8928c89df00bc0838fd304823e3c1248feb25423f7c73b823b1f62042c76e82f305de0c6c7ba86870d1a1aec2ef8fe1061a3f940f984fb1fce1624a0741f3a7a213e2084c5d90c19041e0858edd005e336c66e84ef1fc2041c17982ef03e6042473b9127063e4a847ef830d1fca4ffc7b78fe8861b0efc0328061061a4b7c26085ad0eb21f141ec5127821239dc0f9810705e613bc7f0810b1dba00bc35e94011fbe0c349568fe4821307cc08382ef046a00b466d8cdd02120c449e386a308bf3ec41efc5dd045d0c36266806500c24b7c26087530eb21d743e587c51002501428741f3820e0bcc2778fe102163b7411a802d005e3fac8938243047a3e3c7d8830d045e08ac8648e770b9a1b6c0f9820f08be3f949fd865b07be4fe29fdc10b1dba13bc7f0810705e600b48938feb04863e3c11a823d1f6208ac864830d1cee08bc2e686db03e6083c22f8fe504d20a8c9e48f2d279a042c76e806101f200bc66d8cdd23ae1d847f3875525ba4b7c9fcc3e71fbd4f261d19219254b067c341445f84d20194030805d02e6148427c8431085a15a47f18fdf077e117c15192a5281a3cb41d181d526571a0c90c52a58ede1f2c1fb847d1fd24f3c70d445f8ad209cc030805d0532368422f8f2d250f0614934c1cf25261dc222fc58b1fcd07ce01684ef224e08d47f5823d1f6208bc36d81070216090c7c7830d1cee3f8476e806500c201742d681f31fbe0efc1ef8fe502e6148427c843100f615a47f193f90f821dc4a0693fa87bf13342608b9e83e73fac1218f8f020e082c1868e7705e603e401381f300f610ac21683df1fc63f940568da127d6018402e856b030a4cac0e741f3805a13bc89382351fd608f47d8822f04863e3c083820b08be1b6c2e6830d1cee0bcc7f0810b1dba0194030805d01f200bc29083e11fca11341dc8f2d03e63684300c46d1fcd07ce26681f3030a0fe408f8013250d117e01684ef046a3fac11e8fb1045e1734083810b04863e3c1868e7705e63f8476e806500c2017407c802f00fe01dc0b9816f07c23f94796844d099a08646d08185023e1d4c3ac87cb0e924f241fc4219804e4292083c235005a00bc66d8cdd24d2041c7f58243047a3e3c7d8820d04224cb411590c90caa09a41a682a30c8201fc22f83e0820f49a42778fe102163b740328235005a00bc9408fe5099a041c2d68601045e3ec411b8f8f25423f7c1df92a51cee13041ec87bf0f961d7c1fc821925554a960b5834c8c03042c76e8fe1046a4a047f2806100ba03e40138601069a01dc0b5816f1cee3cb4952940d0ede1d7c8eb93ef831a4f949f652a58ad215ac2508fe283e71f4c3b491d703220e947ee410782163b7411a802d005e336c66e82111f1e08dc7d8822f0b9a17740838e7703e6500a940c173069907ce1df8065099a0fe43e687550f8207ca934c4ef1fc2042c76e8065046a00b43439127069a01fc0b9816b1fca39dc26692991f1e08dc7d8822f0b9a183c2d685bb1fbe0efc26083f924d20f62893c2351fd608f47d8822f21921792892c5df045d13be89284ef1cee449c9f544ef846a00b466d8cdd02d6041c1a693c709de3ec2893d12528123f9411a80270046007c016802f19b63374a0a84b527de449c7d8822f0456177c36d8feb0d46090c95282ef1f1e0834108932d250219541f082a308be42f2893d4091fca5054265912502163b74032806100ba08d40178cdb19ba08f411b8feb1f1e4a847ef84c1224e15a42b58fe31fd242cc85880772549449e893940ca7df08d421483ff27dd50560858edd00c2017411a802f281650343b88755253e01fc211834d1fbe0bcc96f540b8ad63f8c2128402a24b502411a940b069a01fc03b816f1e5a449494f541184563ec2892c68d0d0e042c27a91252821504e8b78e1aa8233f9c382940f8a62151aa06c1cf039a06149e68da0a24b132c0858edd00c2017407c80270ad215540628e1b27ca44949b9540b8d1a1a1c66d8cdd060e1af47c7823704863ec44168feaa81305cc2138521280f136c7f45125a24a0732a02c065046a0efc1fa83f907aa1734243860b08663f8a0f9c06500c24b7c26081f2a8073f7ca00c42f07c94ffe0b9843527fb4f4429153fb9fd215fc79653f987ae1134228928b1b414cb6106932d04214fde23680aaa7eb05cc21a8520a7034e040e451238046007c2159122a7e7)) (q (ReplayFast.packedGroup 6 0x39dc086811b1fca056409087530ebe1a3434382a7278604ec76e8135026e13dc0c6802d22de449470d915327ca05bc79642a781f20564090875909be01940668aa71fbe16ec307411b89be019407c8023003e00bc21a927f1fbe042c76e814d0236020c9fe80cd022e103ca038fe0823705340328171062a3cb47f0840f2591043673b8cdb19ba046c0a6815902ae3b747f28fd30a2a043208dcda1020e026c73b80f90046007c0178121054e033406b80db019e3cb47f18e1b0866126c0418fe502c60cd47f0811b061d0cd676e87530ebe03e401391d7031a0312187c0270046007c0178403018a06a497242a79b42041c04d80f91cee137c0568f8f00ca00bc08b840d054e1134187841927bd0c3e73b80ad1f1e026c6d08107054e113426f80f900ca045c206802f1fca4f7c017840f082e13bc7f042a789be03e40328117081a04843ad87a70eb21d240138023003e00bc66d8cdd0142004c0438e1b0216044c0888edd0d460a9c7f292cd1fc210447f180e9010605cc7e982fd1a2e3f740d880c4854f03e40328117081a048401b802f054e3f8408dc5db0809041e26f809b015a3e3c73b803700ca03e4011802f020e3f940ac84c11fbe3f9c21783e1089a118c7f180db083a43e439c873d0eb21d143ef811f01420bf40438fd31c3643f4796856b0925041e04d80ad1f1e39dc7f38435020e3b740b38334820f053421a803701f2162c79680d70236047c17e8fd302e6041a08dc047086a0194017875921f20c547f0840f08223f7c5528fe2820f14942ba8fe8813702b47c78e770136046c08e830f0e9636847f3810b0226044476e810708be3f942c5c58b02e2149222fc107008e00dc032802d005e336c66e84c127c23f7c23183e51fc616b42dd80db083a1a8c39c87790f9e117a3a5c027004603ac055850d1fca13043008fde8a1b10d4893430f823600dc03280f9004e00bc79681851b423f9c08585211dba011c08393cd03e63f949cc8fdf061e3f8c20b90f90eea1d949b984cb09f215a4a06430f81de119c93e885083e713049f0846d1fbd026e73b803700ca03e401381f302163b740a6809b1e5a06146d08fe7279a0c3c7f2850d1fc214843a5841d08323f8c7ef846324f51d2e0a68047006e019407c802f21f21dd43b293730996502ca064521819a037c94584671fc514360238413099a475c3b2876921f220040e3850e861f3cb49e6814d008e00dc03280f9004e00bc9cc8fdf062a3f84207830f015601dc06690f927a21d9429184cb26e50c3e207844d08ce4e5c06f8fe2813739dc0f9810b1dba02b47c78fe701364f0c1878fe50b161492187c0f31fc603340a68047006e019407c841d21f21d6409182fd27b1026e73b80ad03e6042c76e85211b423f9c0a680471f1e00dc03280f9005a05c40b78fe51fa60c5c17e81230eb21df404d81f724ca00647d882a7224a3f82153c413061d026e032809b013a43e4553841d1fbe3f8c231858f14de1434539429d853a18bc1534521829a3e3c03280f9004e008c016928d01d642940b7885104e63f4c13482fd02461d643be9265282107ce9f18107886a3f940ac842f1fbe10a47f083bf08663f8c206807b01f2009c26681070f961d7c9eb91d708fa07ca056c0ad27c5145627293fe89bf00b402580491fc244947d843358a42137c7f441d789823f943a58fe6815b00bc0eb8fe1066a3f7c0568419082e3f94277cfe3274e3fa224dc17101e64f0a056c1d71fc202b418ac429061b00bc9ce8fe8815b075c7f083351fbe10a473b8fe509820c342d680ad062a3f4c24d85ad098210a40a680f9005e13bc1ed87bf0f821eec3af87f90eba4b7c20184cb026e0cdc28844ef804e11340558da108a23f9c9bb8fe2893713040a68047006e019407c8023019a1cc403390f9022e1d7c40087bb0eb20f6c96f84ef1e5a06146d080ef279a3f8c099856b066e145218ac02d041a16b40a68047006e019418a80670f760f6c226849b0b7b01dc1a644ef80ee4a340798da108a23f8a24dc14d00ca009c00f90af015605bc6d092c91e590c56214801f005e336c66e80cd215e05bc79680d701be36847f18287259e116c24e40ad861a16f42d68e7703ae3f8419a8fdf09820534023803700ca009c00f82f305de082c96f831b0eb21f1487c83db019a113485780ad02de368406b8f2c861b075c7f083351fbe10a473b814d008e04bc01b806501f200b410882f305de4b7c3a987590ebe1e0487c80cd061a3dd42e685df1f62454c0998223031a02cca09430d805a0844214802f19b6337430585db060e12dc20141d79cee00bc18681d71fca02d418a43f581b63f8a05ac4cd029a011c01b806501f2009c01683bf09820c3c96f82f3042216b41ec87bf0f821f2c3af80b50e710c3e266804700ca03e401387530eb21f2c3af90f9016b0fd48eb80cd016a07ce0c693ec83af0c340f98e77029a011c01b8065005a336c66e8435066a3f7c1df83f70e62075c3e5821105de0c3c7ba85cd09de0fe21fbc12f0046007c01680cd010605cc0b88fd322a63cb4193822b01a24f4a0ebc5ad077e10d40a68047006e019401687310e7a019c3e587730f760f5c22683f7278614942b481d7281a3cb21fbc435025e01dc0b98fd322a60c9c117822b1fba173416083f71c3611f424e8fe2861b103c19a8fde83e7) (ReplayFast.packedGroup 6 0x12c896409b81363fac0838fe5084202b473b806501f200bc76e8047016a02f47ef84c1022e043426584cd1fd23f84201842507b63f8a086c1210eba20043a9875f0842087c41e850f0dc2070c9f58fd2817b02d476e804701363fac0838fe5084202b473b803700ca03e408680bd1e5a07cc090811b0ea63f8c3af813b107907ce21082a703e60afa153c047006e01942158fe301be0a9a0f9cfe7084200dc032802f27c207cc22684631b423f8c06b856b25660f663ef8492857f3f9c2108047006e01940178fe108464f740f984631b423f8c06b82a78ad644b2086c02f099613347f08423080502f601380bd1b4203ac15f40bd821a3f8421180b51dba011c04d8feb020e3f9421080ad1cee00dc03280f9005e0a9c7e9816f278603340728739022e386c3a280bc854f3f842118421006e019407c802f0dc2087c9f083e50b5a0a9c7f1830d88c63f9a153c04701b6203a10fc12122661442086c0b51dba011c04d8feb020e3f9421080ad1cee019407c8027005e043410f92ab0ec21d7c3aa81211fce4fdc6d092d11fc610ac23193e0843f39dc04d8feb015a041c7f28edd008e02d40868421006e019401682a7043e36841ec8e1b061a3f8c23e80d507f61f4c033430d804e0c321eccedd07b239dc04d8feb015a041c7f28edd008e02d40868027005a432411582c11fba0c9c7e993c92149087e016809b1fd602d476e81071fca02b473b83ed0456087c06d80cf1fc6386c89182c102de3f741938fd2843f011c0868421006e019401392b30e621d1c3af883d1fce063410f93ec87db3b741eccfb122a60cb41d642a78b9a173c9f3421f810e02847f4844d0af214c42a2410d884200dc03280f9005e01ec06680eb01ca4acc08b8da11c361d1c05ed3e1010e113405040b59dba011c04d8feb020e3f9421080ad1cee00dc032802d021a3f84266821f1e5a02d47ef82a7019a03ac07280f325661cc46d08e1b1fc61d3c3e5847d017a0fec15485cf282102d60838fe5099a026c7f58421015a39dc26083bf016a3e3c2d783d90f821fe49ed8510854f026c7f581071fca10840568e7700ca00bc1538fe3224610ac0b78fd30dc23f9c23193e107c614442d685ff0ffd0c3623280aa854f026c7f581071fca02b473b8027061a0a9c6d082bfa7ee3f9a153c09b1fd6041c7f2816f1fa61b8403f8047084202b473b803700ca03e4016802f19b6337406d92d121f23f9c3af87fd026e1444153832727c243241158fdd08ba11ac15f8640861b011c210803700ca009c7f393f71b42036c96890f90ebe1ff441e818d03b215a49ed8512843f3fac7f28421004e061418a821f1b423f9c21b807b27ed043676e8027021a01ec21284231fc63f7c9f48fe9061a0f6e06f82c31e590c360838fe51cee1304023809b1fd61084056803700ca00b487c87390eb21f0496f83db05e616b42d782111f1d046e06f811a8587036c06a8da11c3606a4341410d9dba011c04d8feb020e3f9421080ad1cee4a7c265821f1e5a04347f4421f806e0194013802f030a0c546d08fe71fc614840f9811b8ad61cfa086d29f09963b74023809b1fd6041c7f28421015a39dc01b806501f2008c00f810d026a1d9c3b287690f4e43e440080cd010605bc7e986e10a2204741a3410d9fce06348aa4107820e3f84213830c820f4f8c0138e77020e3cb40868fe3062a10c4056809b1fd6019407c8023003e00b466d8cdd0276046c06680d707ee03440418da10266386c0b987670ec23f4c3c48755023e0bcc17e8f8f041a0a1c9d282a907da0b0c10f43ed8862116c941411b820e3cb40868fe30276009c73b8315023504ee0c6813a862b06146d08fe7061f03bc9d4413b804e4f9470d80e90189043609d810c843f3ec42e782228277063404d8feb1cee00dc0568065020e3cb406f92b30e9e00b47f481b3036a386c7ee847d017e0aa4115931e8237012c032809b1fd610540568e77006e041c87d8f2c821b3fa48aa8fe6820f02b404d8feb00ca008c00f8171020e3f8c20f810b1dba011c0868fe11fd215fc0d1811b251a020c6d080cd01ca4b4470d874d08fa021c05d819507523f7208dc17124b104367f4842702e2136c2bf8522820f10c424d40ad9cee055c7e9815527d5026e73b8023020e026c0aa81591e5a14347f2409b820e026c0568f8f1cee008c00f810d1fca10d42868f2d0236020c9fe80cd01c6132c70d93e5027620f49f1413b8ebe1dbc0e585690a49046e011850d1e5a10d426f803700ca03e4016816702e63b747e982fd023e1d4c3ac875b0e9a1d7c3c0877d0f4e0c5468b8fe11fba046c09d83f7045643e415482c11c364f9405f83ed107904ee07c811f0ea61d7c79693cd0265046e7d8915324ed043608384df013639dc03280f9003e00bc08681210ea61d643c087c5023604ec22686011fbe1064553888107b60f547f085ad003210a4857882d0c163ec42e6821f04420aa41538f2d01a24e9470d42a782c605bc8a9413b9cee026c26f8107005e04349bc811b80ca03e406680ef256e3f8a086c4c11fbe3f9c2179398820f39dc04d84df1b42041c086811b1fca05641fa80f902421a1c032802f054e04ec187811708260cd62018fe0861f4f0c7f2815901ae033c7968e1b02c60c3c19a8fe087eb019407c840d08660fd408b413b89963684083809b01f2)))) (q (q (q (ReplayFast.packedGroup 6 0x4cde20f873ca63f17b41e685c28c4b10e4312531d8cd218925c6c6d517194b3e84a90f509524b3a984c05100a617aa981c63f05411e1e10e87870ec949be364926ea5f7250c8548960a4df0b9493752f98db24c2a2e3c6550b8d4b9697285910b1a3dea972d0610b323e12928d2510265131e01b803b098d4b7e956817aa5b7045426252d589861fae3f58742a5a712cc351482b8cc220aa968c51902e91f0e36d87c29e371aac78d52cf8a5e188c1a951978d56465a966c065030a4a9c6d04e8f9e96061474752c9804e04a2962c3cd022a131a78dc6c71e354ade42183cd0fce130a94fd2ad03054a7603f807d0c1d4a66153855309714a5e2a992958972426a300c60108794a3693887ad0a5e187c41c5283a70e3a1a899c20b24b200ac97d512f84d244cc89787bf053d04be09784faa2e745cc9b9527f8efe006a93ec5ed23e149ee28084c4a4ef097c31252718de2201c4068839221a18841ab526f8d564c0a932c42d07c1498e11481eca3eb1b1c8fa525f892a0f9292cc7c523e210bc1f052118d7a484213ec09d0c9e09f291fce951b7a06147a852398c9e1892912c18b1ea1481677891f7831e389a774cf470eb63ba28f9c16b251d171635e85c4a3db303c8ebcc030bde30226bbc187031235da8dac08d0155467697d808b0549421e313863508e1171632985c3210e17121e2c3c507c1465e36385010dcd454e029840100654546077821ea0b30fcc82c5073a0e614ea8a2c07b080944ce15193cb058944be15193cb2431449e027804d037544969ee85c3224710a48675113a44a2ae287fc2c721fe0b3a87ec60d0b89433e98e860d0b85042696b8109219d431e8638081085e08342e250f78dde12a441b5087840a421a863c5cb263a0832862c68725f1430e32286af0b6912e625c84490a7541ce34e8640892f125c83947158dfa441c38a50bb8bde174a301cfd3109a187430150a989664c227f5c64716953f86014826b25f53f7e04580ae9fa7467486d483fa5da441c41f424b85ce092a7d8c3370d921b92002c04700090f0631483c09f1f055c96d4f758cae497a76ec6d523ed0f2602983c88ed31b3c3b447498d7a1d2226fc42109bd3a0608191f29c47194c854467b8c3219ea70dc6d5247d2176314885c8ecf0ba43b3475d8cd61d72235c15708d5042612881089a2f054c8eb4cdd83464312116c23704592a9e0a992de954b08f496a410f8482043a2ddc6d70b7505160b3814489df095c2774a918af64d22539c257228929be2169398928308dc93240718c5201c2440c629128120f621492ce9063094c931482d81aa49c2414c0e124dd203e0a6883c8fff1bc441847fd807e20a23fcc0d305aa4e0c3c747df81124a522f1c4230bc51f4e07193a48f9f10b49ae47978dae1e5a3e2c6bd23691f0e21291508f7f078c86347bb8846430a3d9c04121751da61c187b321ad1d9e1308383069d1d7636b91948eb7063c71143f585de0fd23a5c1851d011d2610591b508da4c62301d095069d180688983548bff14b424f90da8b7f184430b908289070adc31184828b7715743cb457f886a14922bacaff16760dfc527418184b20602290c25304191456219825b0c1d0516272814482430f8409083e4816303bc05840178db617a2002c017000a00043b281368a270834902820e8a1b03a40d9916e89df16fc10844df8492057c39e43d580761f0c39e800d07a9128e076821e893748e4031446b85fa0492231c0ef08ce4a2a22fd1970c0911763138637053d116e3ca877488a7025c04a8640886f03cc25143fba1da08ba1fbc16d27790fd6176803287db078c94b43db8872114a166c42508090b16166863705890eb63289336866b09a416c933305450c561d9831a83af075c238430d81ca45ba161c4b30aae14ea15fc6870d2e0c6a153c02b005e05ea125c35d06a10886075821f811642920ebc65b214a11ca09dc559225d046e0a6929c817b43e43fe851281371b8417e8a9080cb4f8c032809b0102132c03e80bd27fa3f9205ec0650996026c040802f099a0cd205ac08703ad019605e8f2d00ca04ec7e94065843e3f940a980b5017a3cb4097809b00ca03e4199811b026a04dc0c691531a9a092c1288569020a3e3c7f58e7708421b8411082fd21ed046e10f8fe502a602d408d876910021d843aa809b01f2088409182fd1f1e095c7f584210dc21442110c09b010200bc26093e1061a3f7a10fc0bd1e5a02d42ca91d9013507ce03e8079033e07620ebc0cf014104ee1d6809b049e3ec412a8f8f03ba09747f5808100ca00bc196813b0ece1e2411092d30b9a10147f0413b81f204ec09b40b59fc602d409dc14d0235048632985c4816b02d408dc1051ced04361438640816b02f479680b5017a3cb4023809b00fa01e4086883d031a046a086c765006e019408690f91fbe026c040802f083e10447f58fe1080a180ca00411b9fd243147f340bd808e026c03c8065004e00bc0a781130222041473b803702363f8c06f80bd21f21d949f7883c8237041473b814f01f2009c09d831526e61d843aa812103ae046c7ef41d7813601f404081d68237026c040802f061a0f8208bc45b0155043601d841721f1026e082809a820f109c04140bd881a107c2088feb1fc2336c66e8417083a3f7c7f2927f259a1a8a05ac2c31fd1026e085809a815b) (ReplayFast.packedGroup 6 0xd3a86ec6f70b4e2f6c22982ef02f5198e17486ef21b90d3e331834ea83b0d8c38a53e194824f845f652f3a83a184c30c92f321a10cbe10b832ea7df386c3f893eea8431e7418052bb86be19ea93dc6ab24f5442e31392ba8cdf19bc88552bba57611e421584a0a81727fc04e896aa3bb167c8ee91baa4930cdc172836b24914f86499859f27c1501e4998a40970f19945c3540582de07629fcc3272091492e9258852a77b149427b4933871a493225ec9330e4a12f29cbc5010d564e5a25ec4bd17e94d9616c8ac4a5eb196457644bd897a2baa4b2c35d0cf525264b2907b129112f63558b2d0d8612f45eb92cf89520ba43789428897b12f4575526f8cda2f6c2f2c5e524230bb4903c40121352f6e25992068cff11142a093e90d1a14ea25ec4bd165a19ec1ae896a8cf70cdc1c182e90d861bc49f1867b24dd12f625e8aa312661ae41ba93e917b619fc897c7c524b247c41059079005601e412d93f897b724cc1ba86b927d219445ed87c524b2082c576913327ba00bc018863717df465434b90c524220d2c0944bdb92660dd435c93e90cff27fc596838304c22d5c4b5864f06c219fc5c344bd965a0e0c4998aa30d760dd425e93e917b6218c40f8bed16ae45ec5f74d1986c21d9a5edd0f117dd12f659689330d760dd49f484bd13fe19645768bc394822e36131866710892bb616c912e897b24cc35d837527d22cb41c182e90d8624cc37986ab12d60d849f284a5094e2f0c36d838306c212f427e8bed16ae0f4c9de4ae7805a05ea499caeb17e624cc596838115ce2e344d38d190dd213e417486c90de21aac97a88531786129c28088390a8e3502573cb8d17b62bb457381e115dd2f6e5c686ab0d920e0c5fb8bdb259e12a417486f120df214c426883921ea187c8374b8d95d62e345f986ab0de20ba436492f510a6213484a896b06ca2f0c253883925f3188483852f58d5650128fad197064e47d2967d40312dd2e365c6927715d634661bf8a40971b2bac1c18bf48bcb1b6c2ac84b309f613c42f2813d0afd24ce59689330d561cac68c8aeb12d62fcc1b28b8d1785346693b8aeb17e6245e1749407109a42541a887ff06ca245a5ecc3652816500a597c36517192ca628084a70d92456c43087f1103a2ca4a1184d096531aaca104ac584d24bd24fcc55725f124ce59486ab0a8e346456289f9095224cc36488390f5a201c4298b25280e2cba592d36506ad27e6562854717b22c944b28ae722ee0d944fc902306e60ebc54b833720292b16355942b284a24ce5768933259e2b12a15cb2505d22b9aa14d11127ce218430c8838a84f4344429884d107243d4901517784c20d8c8bb9107069d50961748b2ca8470c8c8cb52398de2098491c527d888a150409d5239887248e22e9d27d0ba5508625385011a2a20e28bdc6ab22f5507e1c082e90de212a486ed0dd135b14bc311861f135a0d5aa0ec6eb106e20e442f885324e51fd61748501094e1b2435583811dba34543fa50dd87020ba49384835906a127c86e541b88a6060a9f3c6ef0e2621849f3885ea733129c9cc53f381164fca182c2e706094c7e40e87e90d56132498f86e2a72f1d043f28841272d1ef621c87bca7d3195c9f454198cca4d42a0ac6c72829420e1c3866704c6420aa0bc45302f54d461c4935121b5505635584a70a021d0488f54138fc21e92a08c839100e14ba8abc4c522ae14ba161d0e30c6a0b0a98ec44126391b76254811d0d560b9c1ae86dd0a5e188c30f89ad06a9503631b82a2a4e749cc868540b909a41b484a9304a5db1994389482b8b4220aa967c365259d180e1c4835f05ce16fc30192eca8130b9c3a1c26306a91b7617386ab100e203440587e90f3a4434262830306aa1b743108742a80f2cb4a02c6ff06ca25aaa01c3650dfd445e3638501094e1fc440e84cf222e3c6a9ffc6ab094e14043638d07107145de1b19176a1fb433490950c7841a431c87e53fd849a0b829fdc68b0b4a1ecc18c53f981560a729fac7bd10c54fbe4308804a7db191c2db53eb8db21a8a96fc6f70db20b0c31c844b25bd1c561308714a03b156425981ad09e912ee25d8456897b408467f86a305c64f9425d84bd203a3a349ee930da77213da33fc665087219fa93bc66f21c71b6498645b786660f4c35587c90fd216dc88a81ef0dc20c5c08a84c88f7b1f5c40f859f0c8e49dc3de443da1c610f2962c65525894b3e37f92cf10994fa62a0870ea7cf20e42239202a7cb1bb49f252f3a5e621329f1c7ad27c54f9633d8685107244349f1c861260919ee310867aa7c343dc42f53df8376024406353db885a14929ecc68d09f542d637a866f216945a68b4907aa7af38a477b818f1eb9213e0f786b9109d494607d814d24a14f4e229929ea7a3454c8ca4bf997f2484a9e6c40509e54f2633585e4a42f196403a9216a78f40a4386905aa77b4074810842d07d11f663ec83da8dd31b6433786e8a753157439146e98aba1ba2401c487100610f29d3c0430082172a890c66f0dd30e64391467d8d561fa440e86e90dce17b433e91210b8549ee253927a9e97361c7a684511e954e9625391f4a73b111423b53998a024e5e78d92c7a63e130a962c20b258e4b149085383811a02ba92fc47724be11e25c6c2e90d622e329bcc42101794dde29e9296a6e3194c23b534987ea1a8a5c6c4a71719)) (q (ReplayFast.packedGroup 6 0x27ba303c6bb07061b24303861d0efd22f62b6848712851ef63b387bd11f21ae49f486510e52245c45e88fd8a120e0c364872d066e0d7433e894d10c2205a396c72d14e229ec47e88648f7b1d9c39489170a1223e41c186f10f7a49f4342938709f23a7453f8b2924891ef63948917117a287c32c8a7f0a121aac47c83830d921bc4332881710c6218440e86e7066e2aa43de8a70917b23e436482e9210619ec50e8a1b13951d9e39488f90ece1aec9f4826104e6245c284860706c22a5c4a64607922e1aac1c187110d920ba43b493e50cba197c33284a7079f181c45e8b7d11820f3a3b3c2730ecd24161c18905150d248e356892312de50849f14a978706205c42f886521021cd42b68487128634644f44a7f94f619ec1ae894c8ecf287c3b346238cca4baa21fc6f10d5610fa2ffc3570c3a188c2ff4a1f943e272c1ae890e943f0d6c1b0892a92470d6c1b0892294370e4c97a4905920a092a506c5050ad91dfe3bf90da93ff443443387b1101612bc91690da937b0e4c16349a78d921a9c25e496f83ea2eba482d10d10ce444247ec73520f923ee3328b9091f30d64419c38322221dfe42f908123791d9e33d83830d921cb442f90810ece272a396d0db0c23199453d45e58cca436a181c6ab05d20c0a25ec2e9070616fc37e84bd0bc916f619b8a7e89770d7450f44a58db619b42f343f780f216f2140c281051e1902197c59f0d56218c430885f103e20e48409115247612b425583570bf2077c0fb826724fd006e38883f700360e0c17486c90d562f9c5ec896680371c441fb891700360cbc1c182e90dda1b2435584a5156e2f4419b84a7232e210c420883720da186486d44a587060ba436486ab25762a3c253921f27c90cbe48b871107ee006c19784a500360cbc1c182e90dda1b243558bd1136223fc47d897d094e14049f28361141a12ec5b1860318061af41058655233a4e5c12f86191089180e2cf83d325a912ee2a9916126ee196c34686a10c05129648b82e907061b2435584bb094a4bcc2538b5112c2192c1b29422894b1b243559161094a4bca301c20104d64e4c18c44bb85d21bb42a9857d2222268c482886106ca4ffa197c01b12de2f444b7838305d21b2435589a712c1006e00d86c9097626c45c890a903aa0e0c33290db10be420419783930c050cbe4be83830cca436c42f90811a322834430879f05d20cbc301c7ff149d0cbe16c8aed04d20ef431382c706660cba25dc38305d21aac25d861d0c2219941a78365129912ee174838309961b2435585e521b60d9442f873322d64bea00dc01b09762adc33d835d12f912ee1c186c90d56180c854920d14e1006e396801b171a293a00dc72d21522d8c4be88fd11f20bcc2a782e90dda1b243558b910cca2f8ca0c884510c621841b084bb0c2e18841338265103e20e450683a5074e12b42558ac50036300c3bf85b7247620cc7ec44bb870612ec2c8904889770e0c17486ed0cca2f8ca0c8439108a218c43090491ebe346c30b87d70b12062441c84bb208d1cb636486ab0e5926b61fa91788e5b0ba41c1872d134f1f241b2861d26a125be1c793ee87ef0fdc59e86c9164e46bc59d472d8996483497d43f7922e0fdc3968b3c88031b6c259929908021624278472d871e2cec4ca89390d5607543968b0d22d6213483686c925da2c4a4b5c4b30dee1b6c0f8921109e11cb62a9853d21522c84589915b10c240dc7c287e90e590fde59e83f70d921aac59d8965961a45ac426906d21b625263328b1287ef2cf4854853d0dee1b2435588b5167624e445889491642154c0ea9297094e14048b085ab25e61a34350869523a20fdc1d28393063628bc08a8933241249ea1fbd0231eba41140c383f71d3d252659093ef1329245e04c8aea8fbb1aac9cc47c986ca4594a01472d830e49ea342c1b50cfd17962df8fd2897b213430e909521ad10fe25492711359026621f8098879f1bdc2f281f0813312f41e780988b6b1aac92444918d7a437496f86530a99026604c84bd06fa1aac598896f17ee0d948de910d10b2500a21fc72501322fd21e7c39517e61aac25e837d122e2cb213ec77903ed07c62d38bda8133147c59681f101321bb436484bd06fa1aac1cf83a704fa0e4c3e4885f21020f3c4b28d1914361aec3878545087e11643ff89bc88b3082c3e2846d053910fe17486c90d564f845eb43cf8f92217c223894884fb1b2435589a7283e2f5a0f8c2e90dda1b2435586430cb2194432b89ff12d60d8468c82610f5e443440f87d70f1623844718b5717da502c13f827d0b3e44542fb83d3079e07c4342845908ae12b40708439087e1cb43ee849081332cb404c84bd06fa16d442f9081152d2d563369300952f12f41be896b04962a8a04cc4bd165a02641c98bc28f931b24a034099897a0df42da809910c116d63648b868133147c59682e90d7612f41cf93e90e220e6c4b583a70d92218c42f87d72102346454b8099158a27fa04cc81d0d561b8c3e484bd074e0e7c376837d13fe09a484c829f06ae02640f786170c42188c2da883909762d5254bcb2d0a3e1aec25e8711073625ac42f90811a321f242f68a9723e227fa54bc4bd073e4fa41d386ab13fe2d5c134829f03de48ec5f64a1b85d22a5c50d84a9251a1ffa5c3cb8721b5509642f873323750c0e19b811d06ba0c0aa11cfd30c3a) (ReplayFast.packedGroup 6 0xc0c40b867b157226cc5288229180a18048e38a0e8453240448186ab222a45ec2f68c0b094a2d54114920688d301ec2a8427f86ea11a212fc6cb0b7a006c36482e90e520264284879b15720dd435d93e916ca12fc4d9825f06fe294450d8a0f04c20d84327827f180a19443c5835484ff1aac1e9827e897f006c284879b15720dd435d93e90d9212fc60286510f16205c3ff836114a24d9450744bf803614243cd86471571097e00d85bd0d961ca404c85090f362ae41ba86bb27d22d9437b86c905d21bc43968819180a19443c58b93090e097c40e86070cfa4c7c30086810666045425f8a0f0b6e098432e864f08721f6212fcb650faa198c22a825f2266283a3c5cb650f5e1eb43c5881d0cfa4c7c3008333022a283c18b826106c2493a40cc01b0b7a1b2c39480990a121e6c55c83750c8f1aec9f48b650d561b241e9864704ff09fc3ea8b930eff121c1ed472d827618b438746018caa1aac1b9820a8b7b05fc3bf872d0b7a180435586e917ce28fc1b29403220e19ea3bfc7250c011cb62de89668cc71eb41ab45bd8c021aac36482e910320264331877f0e4a16f40bf46638c021cb436486011032026435584a90cc61c942de890690331c9c300481785d20e041a84601803618045f4479b8d561b2419b83030f361b9a300c60110070ba436486ab0efe1b2e00d897e8c070dfc510460180361b2417486f10f7a026440185450c061cac00d86c905d21bc41d686b90ca20d641d7837706ea1b2c67b83370c01200e3de872b01321b2400d82e90cae1bc440b88031809205e2548607100e14bc35c861f0d95200e25486ab0b3e20e4403907b1725180653a860113a11ef600d87291825180613086008eff12a4378906f28051da642591428ecf46ec40c90ba8b770e5c2dd4749a316450a303c6510d72142435587e9103a181a396c6ab0d9212a437882e90e4e026428486850e5a184ca13472d8952477441c8741100e214c3f2907b23fa130c1e68b8914f61f144f745bd8db21b2417483970aba1ba43cb87230c4e1cb42de85a114920dfc68d45bd8a1212a435586c905d21bc487b88390d96210c40386bd0dce41ec2de472d8d562ff487b884323ae450a365c50909521aac87b86228d0b1b2419b835f10761b9a331c3810cc519ee17491488c4b45ac5b246238e82210c3f28607a58e450a301c4a90a1217fc5ae8803171517fe355860316c916de18d869f0a6a464a105c20b23e21f14899912f1fc217b49ee863704d21b948ca8333218915c68408447164913162ac896a895b15a439541c78d060b2200dc01b0ad2071c28f44ab90862104399906d24e509fe40e827e88b3061c72443cf811600ca1e1c64b0c490cbe95682f080370f0c19781c711f2006c1e1c1c7176a25541b289a6865f1b2435592ce84ff14242db86e684cf1ab47d841c78d92071c1c182e9213a17fa0e3c267038e2e92133c6c90d561ca448b92cf0a12071c47c88dd11b6259c1978a9b0d76099c4fd83790a8a09fc5ee83018e92082c22c826d26360edc4d6427f8d921aac48b92cf038e14241978a9b04ce27ec1bc865900ea1b2435592cf038e1bcc47c83830e222e3451f82d904d22e0c14f82a325ba199440b81ef0cda211443192e70c2e207c90a42678d921aac967826106c21da4132c6651705071e39488f9038e09945d5899f12aa06fc48291110d7621949f48735169615c42438b6c84cb071c39488f907061c445d588c9119a255413f82650d72099c27e8505173e15641808a8712d64b9c89790f113e2217c8408d18860319441c186c905d20cdc356835d27c61e7440e8301109e3ec2133c38311f21ca40e3895504fe0994328832f150e099c1b089f1225e44cc92c820b0f8a286c31b826b005e0f0c5f74267838e25541978a87070623e4394827f04ca1ae42d288cd11921bcc38886c905d2420c51d8393143640844f884f904c249bc1338768865f0e0c36482e9066e1ab41ae86e7103a4f8a13fcbab27d249f434286bb09f22e7c543850506ba4082132c1c7175e1aa446688c90e522eac47c83830e221b247f582650d7609fc27e8505173e15644b592e721e217bc8c286cb07d63e0a13fc1c712aa2d2c7f588f904fe27c450d8b8d147509fe35486c904c234641b0809d0ed21ebc3d6861b0fae1e2c40e845704fe16bc371426592aa23e41c186c905d22a1c19b835d1246420c4f88a1b1475071e394826511f2071c35c93e9122e142435583cf065e44444ce894d10ca06fc8d243cf91f21ae49f486510a120e0c364872d11fa19ea133c65f25cd071e48b88f904ce1aec9f488330a121aac47c86c922222184432881d0e6a1b9c1e781c711790f3e5a193ed1711099e28486ab0d9244444308865103a1cd43738337131641d449542658d561ca448b85090f7a23e435d93e904ca0cbc3b38266865f0e0c3648817152e21848c491f084cf1b244f791f1143617b451c86e324ce24ca132c7bd0ece1ca430388f90d764fa448b83830de21dfc32c826512e2250c4a684390cca4fd440b426585e6245c28486ab07061b2417486f1038e2d0c5c488bf1176180c253832f0e22436c878865d079d071e28486ab07061b2417488170c46218442f8865038a061c0e387e9103a420439a84c509920d5c37386e30ada12b4255803b0836099c1328339090e41fa3bfc509152e))) (q (q (ReplayFast.packedGroup 6 0x15b40ad80df1ef91ef6425918e8f371af4599809915e51e2e5d78bb30bde2ec23bfc6b10a121b0c8d6476b872a49da3b4c09102f51cde35387368ecf154c8b04763a0f6047425493608e5b0b9435b88368df3432c8c746b5896e060a342c029005a060a340c237154119f63b187852579198e04380b885230a4425145338d464ab42998182885b10b4021804d01ce0602327c4af22bd191e861913b2375189634182a08c471a7c9fd46218d62500a303c185244918061b993648bcb1b342f241f18dee07c22ffc6b52475172637992168b871ad488a45bd80924b821ebc15b10910d261a483d68b6f01e430745a38bde30122bad3df01ce06ea2a8c35d06c22742269d03d1f09131e36b93c8894b0e0425244c3837e1ffc3b58198894b0dfc4c4443f900e203441c910d0c420d521ebc257062d08a6326941c84170d6c50a4099887e1be41eb84a7041608a4393809909f2142425284c3098e1532180c3730601131e21f83d7094e082c11486ab12c2500c1b2884d212a205c3ff907104c227cc46a88d3134628f49a190b489874194390855b208a0e044d144a584520f5c25384a9177910fe1eb84a7045216f410543d7841608a435586c905d212941eb85750132142434284c30c42168430990d110a621343f8881d212a450c2f68551124a10fc49444c38d561bc441c8853280624aa1ebc6ab0d921bc417484a523ba1be41148575013213e428484c70b42184c2d18d4121a21534429844d0fd2207426191430dce106c19c83d7233e1f1a263c6ab0de2477441c88532806434432185b712e112961058229098e16842528575013213e42848d410e4a151c2698d150702170c3cb855b131a1e6c48345c395621e6c4bb44a5898e168410582290d9215d404c84f90a12350439285470a9a2f4425285c3228621043f68edd09a630243cb855b1361170e32986bd0e4a16842f68c090dae4f2455585c2898f082c35586c905d21bc441b88430aea026428486e7066e131c3928ab6898f1b2410586f105d21aac41b87ef045215d427c80990a12210c37391430bda1d043f285bd0e4a3b7426183cd1072201c2ff92130c021af426385c90ca610fc850854d13623f441cb8325208918068eb89a917be19ac36b83970ab61c8a2ffc5ad23ae26c433586d724260e5c39185d38ab62f9a2dec72517a115d6393820a8a530e5c3cb44d38e423512252c61f0b3e082c3788bfd0cd61b5c6a28721222e1fd440389a90a52156c5ef443f8dae468c9e4420b8416129c25243038a8209fe32b827e84171aac00d86c905d21bc410588390aea214c269420b8b7a10fc114830309f20264284872b1a821c3468387090d56006c364897f0f360d8455c8a0f04164adc3e245bd8b3e006c602443f84520c0c27c80990a121cac6a0870d1a0e1c14384861f094a006c3648541087e181c9d388070a52237c4b4879b06c22a7418089fc887f0c0c04c8509045213e43958d410a82187c2cf84a5003610fc5f084470a5115d600d8575182516de35e84c68aeb0c0c04c85090d921bc4174801b0aea17fc60286b90ca2131a2bac2e90d561bc43648837094a0c0c04c843f8a121aac36488430dce0cdc00d8ab90d760dd49f488430fde006c36482e917d247d421f44c78a121aac41b8622860708a400d8303094e2f4a181c6ab00361b2417486f106061ef43128853109a1fa440e8839212a131c2528501232e3c6c261833b0672106c2db86210ad216342c485911a6a15d465045b78c42131c2b48d410b26165c69c8ca50aeb037c2a88873225915461b29070894b006c1148bd286070c0c355801b0d920ba4378844d088a14f43de91dd094a140426988530fd2207441c84c70986465c78d85a31a820f3420d83d706760ce42c985970f8234e42388ca501be194c474873889a7500c4bf44a584521aac00d86c905d21bc44b1940306ca214c4268839212a4be2248c04b008e134a181c2290d56006c36482e90de20c0c3de84910c4a214c426883921ea4254310920312d20d941aa44918d561b2400d822906061bc417491dd10062f044b48be10a02500c3cd865310a62a7435e87e9103a1f72181c4a9094e2f0215bc4a5237508a615b85bd0452155c36c86ab238212441b29403109a425433d8817060616ec4c3430389220adc1b286ab2806213484a88170cf6214c3ce8303103a08a42de86f90aae1b648e086c9148e261c4428883143a0e5c16187270a9a02648a1817702f217b42f785c51485124611485510b7619ac35582b70aea026428486850b7a155c36c91c10df22464495849112e20adc8dd884d212a1ffa2a8c6ab056e15d404c85090d0a08a42de85570db247041748975123224ac3b3837f0ffe25c48bb87af121e20942e944bf86fe261a15bc2290b7a155c36c91c10aa216dc15b85bb0f2e1c9c1d480992302293c4d88b91037e02dc70542b78b6e08a42de85570db247042a882b70aea02642848a4f13621ffc0df84be8aeb1c9c11442b78b6e08a42de85570db24704364839721c61c9c32e80990a12293c2ba8c091722098c10d87ff0f5e1ec43c688250e6a0adc2ea847d0ad916de39282288aa308a4392897c897f46943d8425f87a61dfa114c25f04521caa252c5ef0ed108a62de90a904be1b2c355801b0d920ba46098b6506ca500c42a8853109a207c3ce881d212a) (ReplayFast.packedGroup 6 0x8063938c1104022e3c2a7855316722f3c33286cd135e115c42f87dd0712477c3ec42018e4e08044d7897b0e523044607826f07122ce2137c8471671097e4028a0a840312e447b88f321362ce457e897b0e4e304437b8b8d23f20e0c526826f040214ec5d986a10d2a2064886885910ce188487890db181e301c32e926320e61724328825e90330ba41c183511a320d941ae8a0b181e20161bc8ab484032e34526826f05d20e0c4bd862d088a2e3c332884521b6098442f8a0b21020d441ac835d233a080455a4803a3be1bfa30ec1851b6915c64028afc86af12bc4ff857106ae217c30e90da8f830474757479b884a101a397c6cd21b5132636884c88897077c37b863908964d2235dc4a92355167e2cf864521d2452a352c84d0e01182e2d385a50c150cee19d884c8cc31b3c98245f98cf21bf22e1c257041d140610783188993198484b43cb88920f2a248c6f725a5115e1c490da856f02440dd426583be010401f831c84bf1ecc2f587c70bcd077e3cd86bb0d4a077c12f82f304ca0adc401891680b31d5c3978059023d0ade25386c70a021bac322845723ba21544298857103e1fa43f8881d0e6a130c264849109a23c6c8cb85f906461f02132c25f04ca077c3cd88191006245c35d82b7104e02642e185bb166d170e0ef879b04be200c48b86bb08ae214c40e86a5060e209c36486e30bda026442a87db0f1a0adc2e182650d0e2cdc4ca866b098e179c1c583eb042e120c589482781961e6c0ef825f10061aec40c8265122e0adc2dd8af68e931b242f787492175120e33480b70905206612f81df15c6026459048178132032a2e1c25f03be170c40b809915c5205e59085c384ca1a1c2e185572382289c12f81df013228ba2e1c6bb0f36097c2e1825f03be2ba404c8b268d77097c0ef86bb0d032bfc04c8b3a8b67077494489408a3f012434044c387a217dc2d9425f8d4a1e6c0ef82650a3e130c58e8ae12376213484a90f510aa1914375859f0d920ba488291dd133e47343748a3b04be2db2261cae1163a147c3cd86450d4a0ba4261826306fe209c4aa44c3898609943438ba504fa28ea261cb1d16da205c40c8a3b133e130c4aa482786ca0d3a40cc817174a077c40182650d0e47041ca8557163a267c27c8b9f0702141409881491de9205e5d588038e4e099221ec6c707e6198421e41ef83de191a3f3c6c721c10ade36282b684cb077c132877f976e2c0404c8b3c8ecf0c1c2b745d196820264583430d833e0c322e1d0fd2375123e7478db6887b17bc2e8433ba0da43ca185cb1b00362b7a132c30b0f3646ec426906d087a077c185879b0c8a099422686c305e61a9419d87e70e2619942e18917060e4ba43bf8853235215b440e80df0dce1b8c0ad85f70bf20d04a09848e8b87077c361830b0fce1c4c332833b235e09942e1868d0ece2b5a3f3c79b284a0c2a19dc1df00360c2c36186a50f361914132844d0fce245c18392e90efe214c42691a90ada1fa440e906d01be13248a186e70e2617dc2fc833b0cca22b488c47e78d1a170c132876703be006c18586c3235e2c9a185c1df0d760c2a35ed0f5234d127e83d849f25d917fe00d8ada887b077c36187130cca2c3c00d8ad486232c7400d8ae084cb1c4435d82650e550c1e284891684cb0c1c188826516962e948738b6c84cb077c3cd86c3235e46ec426906d04ca1c4a188c1df0d861aec5f38bb516c623ec21e430783be1aec183830b9676006c57f43078b86154c0ef86c30f361af4183858d0bfd0c1e35e879b03be170c3f386450aa607542b4818d0d861a948dd885510a6213440f881d20da1c4c3328803060e4e242d943078ad2077c3cd85f70bf21b8418392e5203205741858311076e40b47569003006e061c4368c16860f077c370879b0bf217dc35e868d0d161a2434388171e8e0c4418383b71cc63c6479c803702b216bc7518f690bc63dca40bc15d01be4502401cf8120ba1b9c37180df02b617dc8a047e78aa61b0c2c485ffa5320f9c8dd9057109a17fc9c445c38fce170c35d8b3a8fcf077c3cd86450d861a94905879b284a077c36185c30e2619944c9838f158117fe83692ec8bfb19943338a2c8bab1a3434392f68b87077c00d80ca8a3f1aec5da44578c8a4ba21edc4ff24a50f0e514838314610cc6076928a84fb156c890425f84c64c72114c7e7102504be2ea833107d604ba0efcbb3171e147c1e1884d20da097c5f286bb181e08a43cd82f30d1a077c13e89ae87871aec4018c0e84fb08a45f18afc83bf199432286ed0b3e1d9c5b0897b07a610e48c78855109a207c3eb83c320da17fc2e183db08ae44040ef8243083e17f404e827d104d147e11486bb0a3d1f761b2897a84bf08a43cd88170c8a43945c74229971e1f744d78b390f36205c32286a5176645a440c881704be30443ee86a50d16032c5268be5216a08a45054819870a1e6c40b86450d4a459c4bd48178d76303a3d5c1310f55097e35d8c0f17661e6c322880310aa1f5c608872717e22d843cd825f171d200e8dd879a8fbb1aec60787dd17661e6c5f286450d4a12a49878b8e8feb055486047dd98221e6c343855b238246ec4269095167229343ff8afc8fb34204399921d06a51e6e3cd86bd18011f5636791ae897b1b3c25e479b8d7a1e6c5d747c78852095c30744c9806e00ec26447c18ade)) (q (ReplayFast.packedGroup 6 0xe4c7408c6502ae227444d85a50f461d5c160873d068e343c20680990c16048c03e80f910950b0644d8aad0be21cf215cc16110e633ac34f85a50b4e16ac345804706520544663822f04660b0415c90a1046a09446248cdb0632343c069889b155a17c48be416190e6169c2d582f302c2331c11790a100fa04b4542416190e633ac17985a50b560ca463e891d109601f40b0821127652476179887319d616942d385ab0b52040c9d993630422245668780810b9e1014681484b835a05023eec7dd111a212c55e8a6d06ca24c2425c84b06d60d745a0484b93060d7c49e420b90962d041058abc90cf21cc433488d90e616942d385ab00ea084c30285a310cf34741d384648fbb23e4439869f0d160c6444682078b4e1a2c439869f06324284318863b0b4a16ac10387ab0b8625fc433836506c226fc50a82c707821ca44c283a914021f7448a486794a21a2c439869f063216942d585c30f56169c85086310c760b1c1e089e5132e219c39483a91662168c48ac1bf19550f06318863b1379081e34588730d3e0c6410389070781243e52a8a3506ca2472483c2d914a122362d390a10c6218ec2d285ab00da0134446820f05b20b2247dcced19920ca463f48f7a6ae32420e3c5a7120e303447c8a4b10e61a7c34588f719d633fc1c981c7121e0c6c3118e8111f5243e2d38a090b4a2ffc2d58213228e2aca0e3c5a70c6218ec31482d9053e0a8c85081c691ef169c47b8b36920f169c2d2807514122cdc30285a31a1e0d844bc490583ea32c2480cceb192a061c4b6933d18c523f699e8069043d23ee63e8329198d23e62d385ab055208cc2d285a30c0a335c10d8c0a91ef0d944bc48f58bde294a439c5a310e523ce1bf8889966e086c51a4873875e18ec1d28631076e234c16383b92756169c66b8d0f19d232ac68e88ab055a28ac444832d191a042c86f808b10e624722e8c5d1177523c64178c8c91bf237c69548dd91ba32722d1c5a50b4e04bc2d18c0a91df23bc210841f1a6d23be9358d4a91d316942d4935891bf34fc2e78cce91bb32442e78caa91b7106c2108d2291a7169c2d59326919b169c2d48404917b32ec2608c5c915b30b461984c1183922ae45588ef04362232441d35f18b521ce0c48c388fb71f6c655479f980a1e7c55c46038c0629b2436c91506ca2792433c86716820db449e486786c60d844c14863886a096e12d860a8fbb16942d387dd14091eae2d285ab0f55213e6498275192d212e898836906c629b2424cc2b1a02114468248479842324c13b8c8e908b083c18482a290770abc6484833886a182a413c24d21d51196314863b053e1194674481999ca32f413b8c34900b336465882771851200e1208245195d1ffe65a8ced05fa319a232c68b0d3e0c6467e8cc11a1e0be413a89d087c711941f144e38b4e16a427184068fbb284c2f78a088fb74dd464747d9a75a325a3ebc2fd19751ebe1b9820e8f5b34ac68f8451185d0a2e2d285ab05161eae129820e8f3f07d4507478d82162a623b6c4690ed710c425046698cd22fc23add113176d1b4e219860a8d2b2aec55685ef156519a648b8bac8bf3245c5f845718aaa07549ef453f8d861aac18386bd262514a618386e68a0f492c37e448389664c5222bc6d9096609f222ac06f00d6148a1f5c66525f90e1633586d726110d4632a82031fc109f6027805309f5041e029810684bf0fdc1de412f825e2ce2125c5410e55080632c870e8337408c6e2818b1d3d04be5d9812f18220d44100897b03362d8413e812f18220d4c5f2856911ea23c42b8886310ca1f5c39a824b135e15645c78499090e1154835907d2082057428383a5074e406480182451739092e0cd8b6112f608040df906b171d066e4bd819b06a62f9413e812f182249f42a089af071215c442f90812116092c12f419b825e066a13ec12f040215a43958bb3179e0d4c5f28201070a15045b0827d10ca1cd48498b8e870b25ec1008bcf246615a427c838520620d841ae825e870b09f442f908108ad09f60978c11179e456c5c7419b895a08020ccc569090e126482e412f84fa2934131835317ca04bc2ab8bcf0ab626bc1c28199171d04be5c7812f179e066c60386d10a7e17e44bd419b971e04bc5e7827d149a098c3cb837d0a5226bc0ccc0b715fa0ba43d5412f84fa29345c7866906a62f9436c8afd05d20dfc3ff87af0f5a20943cf812f0f2e1a541f58397149a2bf43ff87b10eda1ebc3ed878d06fe2e3c4d79181016e120c0cc83a503360ca43ad46958db212cc4fc84fb035a44a2097c35317ca12cc60386d3043604ba13ecafd06a62f9434a8557179e14c4390827d135e0e0409881491ded1a5613e8afd040226bc1a98be50d2a1dac5e746958ad2132c0989233029213e4782427d971e0d4c5f2855b0dd20e6413e8bcf0f2e1b044bd8c070a7e17e65d986210e4a303a29fc3f310a61fc4100879917650d4e1a98725181e2ce44c8880b10ae25ec1b2880288af0d641bb8375141646fc55a435395fa47e41a9885f088e26421a9c53f182109be2d5823319a908065f8897b08ae09bc59c836504020d461c18afc84032ce4100880d1016443442b835306a2185c2fc4201840226445f2453fa5da2e3a25ec64d06da1bf2100c2010a7e303c8ef897b16720d9422b84bd15f9115e3938c1084030804137c729181d) (ReplayFast.packedGroup 6 0xe0018329047601241a08345094a32dc88e81dd05f2087468087810f121e3c11180d101ae03746258c2d19be02a604480a8844716942d3873b081a088c69485f50bee2bc2111c25b05aa337a001c32904760124349869f0d32169c34587a10f4a1d7c3c083130446000c00a81370266132c0c78d271896143469080df21f210341c544a5865208ec02485a50b560d041a282f324f2084c9b18cdf04e634a406e82d10f261e141898223000617d439e43ef85161eac68082730312027a132c265036a349a1c5c3ef0792347a189c23b06520872132c6310c76099415cc2cf05820b2a132cc4b1a22081c04380cf031a082c3a78785002a169c2d582331996099464080fb065a31a410e823b046e33bc3fe8cb684cb06bc69342078b4e16ac15482b5040d082e2d385ab01724c8c15482078466332a0faccfd19820be468741ef81a2037462241b78cbe281a091c5ef025d030619b89e0803f06dc06081ef02462c0400f837d10e618c431d820b03ea085c19282c7076233aa0fac2b903de048c0608873003e2c0410581f5058218c40db863b06fa0b2c1bd837d077a33ac0d2832718f907d60db801f06fa18c431d838b058d06de2d581ef0b4a03041098b01003e169c11981f5195a06dc1bf87150c0507d62d581ef0b4a03041098b01003e21cc1928cb10626169c58088f3003d06de2d385ab046607bc2d280c104262c0400f8cad0c06081c0fa89e4818307bc580801f10e6169c2d580c10466180c1328a35111233141938c79036e188c65682f907170ec46634265803e2c04060837f04ca07bc301812314aa0d7c2d282072296214c40e826714a5099606085a71496169400f8b0111ea081e59a837f1489030600f837d057207bc318863b0c52169c2d585a9040e099416c9219058e0a84060822f038e00f40198081080a0e2c15c81ef1602007c43985a715662a042528cfd1a660c9c1f98c8d027e2a52252c1ef0b4a169c34a438b8c62007c1be863b058e071c0f78207160221cc2d142b98b4a007c580879f03de0df4439838b131e265c25282070572007c1be81ef16020e2c4cb84a5040e18c431d86290ff10e2e00f8b0103de0df4318863b0c520e041c58a35040e1abc3fcc2d926560a82357c01f03de2c041c08a6d0ffe1aba3cfcb35070226aa2d1c5a30f3d0c4e38a8a20857326140fa8cb1066e26d2132c6310c76013402882ce840f18c431d85a7214249e416341ef8b4e16ac15c823310e6048c580801f0b4a07bc1328327064a31e43118cc3036e292c4438a451116295418982b90b4e16ac119801f16020994192832718f207bc0278623036e081c6634313848a1a7c34583130766317c5e58c9102ae17c48bf41b799862c0400f837f07160acc4cb8c43036e3352311cb01003e1eac483837f1679099615c85a50b4e007c58085ab046621cc66288f3148a292c13288f508c909962d382b90b5608cc4398cc5003e2c0447981ef024616942e18373121e33aa0f7c5a7057216ac119887310963314455869f04ca1a2c18e801f16020cb463d810321be021418c888907020dcc47989bf0c4617b40f782370762336440287f90fbe311a425c873003e2c04345869f063a169c2d582b904660c9c19293b918f1188e439801f0b4e16ac15c82331602168c23242b9803e0df443986310c761a7c2d3868b0c46453c16382cb21420ae2311c01f06fa21cc16c83b10c451e7e67e9355064e23c2357c9e50b4a2cd443985ab0426241453646238c6218ec34f868b0c460c643d582c6824701d4580801f10e616942d3812306ea18142d1862308cb33f41928cd683df32c46608325038e32b2091c5ab00ea16941098b01003e21cc2d386050b4633f41928cd7058211943868d50803f169400f85a7160a18142d3801f15f6169457a85ef02462c1c68e839f03de219a091c01f10e61a7c2d286290b4e16ac34580750e5227642d1860515de34741cf83a70752219c387888d1a1e33a4655820f063609e404093bb18724b049a2401f82460ec400f42c18b4e16ac126822e818b23dc64a401f8c7618c43cf8123018a048c3cf884b003e18ec318879f229e0b0409188730d3e1a2c1bd82b990ba0c7200fc123003e0ae41ac85a506e629b455682e90c8a1abc8cc484b8c6218ec2d390a1073e0b1a15cc1230f3e212c160801f157a1e7c31d8631229e21cc34f85a70d16217415c831c8fff0cdc59f401f8c7618c43cf914f10e6169c00f8393058e0b2c85087ff10bb00fc2d585a901220414019401f8f3e048c00f884b8c6218ec062c39f0595007e16081230ed21a0c179801f004e031403c885d06f50ae685082b9058d1f763228c048f3f23e4091879f06e628841728a35058229542d28a450c8a1abc1ac91988f3f23e44df82c114aa169452286450d5e048c1ac8a3505d20d3e130834e8583048c1ba82c08e2b29140fa89be858316ac03a85a504260ae43cf8cb485730e7c09141c78b4e16ac128822e824723e443981c70fba33fc0918075111a1a7c2d285a70b5616a434583190c46170c1078915198d048e439869f0d160ae463e8123063605860d68e80824705845108393074e336c09180d301b231243418c2a824721cc675816114420ae463e83a719b609141c9898f157a169455686450d5e29b409187930e2a0b42091c87319d628841d38cdb048a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6467785a500e20c8465b82fd10d101c608a869f0b4e1a2c850831c804b103420e84110716348a001c01919de000c64d802505f6018e1d98d00804b006408a869f0d16009418e81cb19de018c01f891e80c732dc616863b0c52337c1508277121100960018c9b039630b4031801919de01c40ab80370b4a169c2d5802526c6084c1908d2904e6332c94980490e7224a42f88926804b000c64d81cb185a018c00c8cef02ae0094625808f034234441038102811f009462580190d3e0454345831b0006326c677863901763204047812524a102ee0798163021607640a1858f227a05fa047c195073a3442031c0d90776337a001c00301a20992012c50d1a4d000e00c8cef00e2055c2d285ab011e072415e8d1100c60bcc17e82fb196e34040208211004a084c190829500f209cc6658c2d0176027c042808721be312c08592af19020aa400140bb81fe1d1a038c5a50b4e08d41248d2908661822031c01919de055c04781c9057a34440c681cf01761d1c3c98071074e006408a869f0d160c7465b8cef02ae337c064806322a230b2031c03704ee027c94988790022018c39c40c98c7618a40e582a080e3006408a85a50b560c4c66f814104260c84139807119960b4415482af0191050600c811519de055c01b869f0b4a16ac345831b024a0d047c787a501f2002400780fb21f2208464084a5185a34a404f82730b8504962d285a70b56428466583291902042c0a0807d0f5d02ee00c8cef02ae1e8c3ab8347023e049428480fb1a4644a4640408f803233bc60c859d0ee6023c65b80ff05e602ea07fc01919de04541898cdf048a055c01b85a50b4e16ac2d49363042234a404092b3074502ee00c8cef022a167460c808f196e0c4c66f82450ee61e8c3b8875502ae00dc08f8125068e0d0400480fb01fe03f436486ab0e7a320441b850b094a210c371408f8ee61e8c3b887790eaa055c01b824105fa11ac08f83470682002400a80ff01fa1b24355873d03ee07ec3a086491036130a00cc5a7011e006466f83b91936055411182cf0ee602ec8538d28859f03740e483a51a220af60c982659a4e143462540bb8032337c12383b9193603740aa80bb006e0b3c39e4019803215ec111c08f030a30b40e5c4631a49006600c87550b4a16ac0e58c2d007a022c4188291196e340417f83b51936055408f80f901f6437c0278c80839700643a282650396312c043809f04e61eac65b827b0445072e0e580190eaa013404883b51936055408f80f901f6437c640807380e606ac0a0426581ae15ea0e5c2f326fe32dc17f8222834b0af495740bb8092234c665408f8176337c4698ccb006e012400c8779016608e41dc8c9b02aa023c0d28d1103960abc62582a9036246020e5c08f22f9069611c8049055a45f205dc57b034a312c16a8c2d010e00643bc88d3199602cc024808f1a421d1401b815507de061465b80b5046e1cf43b9874f0176064c13240bb8176121c0e542d5875616ac2d28831196e234c66580190ef2340410ec22d04e6128a0d2c0190ef2234c66580b30eaa013410e8cb7076a326c0aa81a5007a022486f80f90152340417f8187023d06964698ccb00321de4059821d196e30b40d282238756340210ec04d04b200642d285ab00824dfc107883106120bcc1398c2d1a02062c949814d0f1a32020d2c27b045902ce69085a50b56038406a80db19be312c61680a91062088c6808cb704e608b2047c40d043900664698037199601240478c81029a069416787390032168c69040198032332c0478c81029a069401b8049059e1ce407d82d5055203343b08431084a348c68f8d17031a02cc064c0c918950066665808f190205340d2803700920b3c39c85a3003234822d1c0e101be337c2bdc3b51935006604782cf1902332c3c187cd05aa10c421284331a46347c69484cd154a173c00c83f885ab332c0478c81029a069401b80490ec20b3c39c86930d3e1a642d3868b0af6348c9b783c91a3e0b54955457b9996023c640814d034a00dc0248761059e1ce40b985a30996349c2bd85228b4703ec0a6813705ab0cb468883a105aa337a167c5a70b52103410e82cf1a5210541d1c4051a3d0b3e12e86d2843b16942d382ce811f0874688808f0742337a047c21d1a22023c16ac0dd05a9023e6658239043a34446658049006e16942d383a30e721034252808f1a510e8e0aa82d58746326a167c08f0a8509961d08d10843b332c10e82ad076e337a10ecccb0f220edc66f8239043a348407082d4843b332c1db8cdf0472012401b85a7214e34a4252821d0e720374105421d82aa082e1dc8c9a834b08f49d58d2882c3012411e87388207312c0c682650cc64a8c08f403f98d20b04665869f0b4e1a2c199803f0626086c65b831d05fa24a201fc03f02b6085a01fc03f1902000c10b403f809e087401f810321be05842d18e81035a082c0d28c4b01a2085e1dd8c9a834b02240d28c2d01ae326a105ce81031a013c01f810321be021411d885d1a22085c02486310c76312c167820b10fa476a0b0c21d06520c9464081611a21168e2d285a7081a43bc2068d290a86236c07a9284843b0ccc189821d064a0e9c68844e38bde34a2252c40d11b610541c5c4e31a3d0c4e34f868b05160c6c93c421d98d2055c11d8cb703ba0bf410e87810f420d02111c0892641) (ReplayFast.packedGroup 6 0xebc04743ef88b60b421f1c0dd01ae309a1e7c15d029e321a1d5c04b009233321d1c3151a5d0d4e0ae834382b633d2167c0df12a5039601b803918b9023e9be812e80e3000c047807106860b3c072819f03b2166431c86290d0611dc16a4343811e01c41058003076616441dc83bb0d1618ec34f85a50c5216ac2d4834317364d745a482a3010214021a1c69f0d160c6c0f98a85049a0d0c63a41f38b4a16ac0f982108687343c674863b0c520a7c66087df04ea30e40c58908849b169c2b29385156901c6105808f00e2000c9df87cf18a230ec62b869f0d160ecc1dc8c490636311c17d93b48417082c001408f800601c461f85a90b4a500412680b31956327c20f8c5b0686308406d8353011e055c0ac8c95085a328a047c08f191e02ec64881dd1956090c01c804301763244073804d0b5616a4048878d006631dc07c85bd073b0cb40d28c9886a7327c1a18c2101b6316c655841f011e323c1218039009a010c31d86291926211c150887b0f1a31dc0a6913e8523326464780bb1922077407c808901c6316c34f868b18ee0cb414880c3192e0c7c3a9877705fe08b408f836114ad0d0e1a993ca811f32ac0478c950f9e058665186e1025d023e655824d193e16942d5825526fe4e5410782f30612316c3e78ca302b2329c047846d2795023e01b8c9704e6107c31d862918420a8c06d818b252605840478c908207040c5f8407180e20d0c001935d0856169c3dd85a90b4a50049b6838b9a7e11f469941cb986e160c0e5435388da329a1a3c5a50b520f9c69d844d08da02d4618434380e2253218acd43099a322216ac5a50b520f9a167c07f26b90aae847880e84cb16942d4842b07c501c603882ab04c90af61d487228557353c00185a711d21eec15582b19a7a11f469842ab80061f3c2d387bb0d3a1a4c278814708762df20a3c163028d09960388ca881ff013c08580fe849b23a46534071800601c4111c42b26b907de0b881d880e3000c0fb8070842f108c46641f78346161442d935c80e3000c3e78c9f194607dc00186930d3a16942d387bb193a11f403880ff021613dc63b84cd16f22dec1058cab0bde2dfa105c5a50b525002038c20718b630840c58c97194e14c42bb8070840f000c094c105025107de64f8ca3009e014c0e38c77226a32720e5c1690346458a094d35d00fe04a20e4c22f19a500fe0ce81d88007349401f8002838f1a4c34e804f00a613da0a1c04d23fd03c6233854c803310c429140039a4e000c2988d24800704bc2d285a70c0a006469480031a461b84677814326da349439283b9075e152464d8d0108ce03c20a1cd290006348c69086e119de040c2b5820a820716942d3937a8033006439585a70b4a1814694936d1a4a000c0818d2319361b841dc8cee828316942d3893e826f429423a401986a60062001c00319c631a2078c1891859006669285471a4a000c634807501e224343868d01003204da078c0751a4a000c63485a50b56040c64d8027185a050403c80f1041e337c65b827713f505060018c6902d23374693410380ea000c6348103026f23f4616412588ce02c2081c1890205009e07590a5004e4b62081c70d1a01032634583b30e1d02ce026885c80c7169c2d4879a804b10c49dd401984f609e465b87ab19bd000e6938063004a000c00c8c9b1a4a061c68080738a6201c6386854680c7349401fc5771a4d006600c85911a4900660318c2d01d601c401f8cdf003233bc0ab86310c760ea468880731a9a07649b5816302e2332c1638c811a460ab419287b701f6288c51287a109fe1772039c03f008200fc66f801919de0ea46888063185a01c408a869f0d16332c1e082ad064a0c5450b4063804a000c0c28c9b0316018a020c6310c76169c2d5936b1a9a06840cf82cb046500fe0128003007e30b40c28216807f0eec01280031936061c1488d00804b00646778115048a090466f8313196d000e0018d21003233bc0ab8025190203ec0208c2d00e2047c3ac803f0efa02ca038c01919de16942d582f305fa0bec65b8d01052a084a020c025190203ec02380031a4200646778157022a00dc60c85a50b56036c01f811f05e60bf417d8cb706260c849b1821319be332c2a1827300ea0ca46e48af305a62bfc22782b10556167a01fc0fb008e348400c8cef02ae00dc2d385a90ea61d643af90f9081a150c2088d1f080e132c09b8329038e332a012c0031a4200646778157022a00dc34f85a70d16013c01280710f4a1d6406480731896011439c8779008232dc18e82fd023e03e400a81f703f603fc616827719be24a401f83432756138a07fc5ab0b5200f41e74041800634840648037004a0064677815700e6312c02287390e8a01c43ac804f022a18c431d85a50b5616a4020831319be03fc179811f01f2003c019808b185a027c13987b319960b24157891881ff006408a831319be01146778157006e16942d583210426332c139935a80e7013c0398cb700821e32039c0710eb201cc66f80031a420324012804f003233bc0ab803705fa047c00480150f1a1ce401e8779185a09dc0fb4073809e00646778157022a0c4c65b82fd023e03e4039878c8193038406f821719bd01c60018d210efa01c4059c0e101aa02cc66f8c4b199602ee126808f857643aa038c03700063484012801919de055c87c80491996)) (q (ReplayFast.packedGroup 6 0x1282056c019015202b406185950b0e329a061c0db0152165c64f40ad8032036c05486930d3a02b427b84f5023e161464f40ad803202a405680c302d605bc0948c770b1e32220b7cca30b1e350a0b5c003079a18e4314858d08f104a62b480d9019e02a402d805f000616942d38599187e324c64e811b01760efc26688dd07f22d3c5e287cb07a61fdc28740c38032036c0548c9f1a7615e469e40ad8b4e16a4205409b884a4dba00cc019185e02a4610811f0185006605680a9184230dc00c8c1b0352026c61880e1184e02ec612816b025215e461a416b983a307c00183cd0d3e1a2c0b78171062630a44568c23063a0bf452d41298152308406681d8813730dc00c850d1835006661b80ad183e02a461080d501a630c46138019013604a461a409b823630e460e869f0d1601fc0b7817126de0c4c614831d1866026c6114129815230840668cdc803303546188c37015230842c184cb099a30cc0b88018818730c407083bb184d02b60568c3101c2309c05483bb184102b605481cb184102a606b80d101524e8c60d850d186d02a605680df02520b3c054804d0176341466780c30b5616944188cb9267a087463640c381be04a42d580ad0b4a20c465c82cf0176333c0ee804d007a022486f80f900b60174066877701fe3214061816b0652344c1d08cf282d7016c02e80cd065a030a094c0ad05820344094816b023e313400180ad0236315c2d585a5106231042d78c430b9e0edc6288c570b4a169c62386e117f505ae0688129023e313400180ad0236315c2d585a5106231042d7803d019a169c218816b187a0b0462185cf11ca0604623832915e105ae068812915223152094c0ad0112033406382d90945047e2d385a90599046e219825a816b1e1c09940ad81ba037c0f783e319c202241878ce4814708d41238249048604a466c4071882243e2021c41521f1000e00187cf000616942d49401015a010c0388d4b047a234c6684071808602b408d8070811f16942d5939b10620dc2038c043014608f405a80ad0006023c474807102d6333c2b5811e82d7234c05641298c76169431485ab195e21149bf411f80c2017411a85a50b56234c62f8c2506e24dfc10782f304e64a1a051c0b50086018402e8235015a000c04788e900e216942d5934518ea028c9bf820f05e60c241398d0f030e047c9348c38823f02b4021811b814616942d5883111a64e6a05ac043015a4e54051c8d306e1010e05691f30086099469680a300e2000c04788e91a6e037c6a585a50b520594637803725661dcc1f3846d042e30ca051c0030b4a178c001935d0006023c47488ef0086046c61980ad0666082c09480b5089a01c469b80df0b4a16ac03f8081251e05949c68739030a1d140518273041e32ec13d83af275902d616a80028087000c04788e900e2047c0388223015a000c04788e911de0994094815d0b4a16a40b580370e721d141f38003011e23a413280710ad64e3c2b480430d261a74226846d1862061405a8531189e01343c681b309ee15820b5c071044615ac0568003011e23a49c6816b040d088e00185a50b52088c22683e68447000c04788e900e2047c047800311d223bc0568265025201c40ae833304460a2c10580670fc623a41a3816b0926081a1a3c49318d90a2e9d880028447023c00188e911de02b4132812900e205742d285a9006e019c39e87e30ee6085c5cd800311d2124c618421780e206140e7420b806e00e401a820b183904a646983aa823f033416793a301124fda08dc0032762023a056c003011e16942d4811b015a047c5cd8c38823f000c047811b015a01c41a988e911de16942d483e70bc611342368c2f186630c4614804b0dc215ac06f811f2772307401b911a823f30bc0258c330d261a7427b8c1f099a235c05e411b8c76169431485a70b5608d408d82470492090c11e8cd919623314107828b2741046e11a85a70b5633f411d822f19ad02b608d807106a6000c04788e911de047c094807101ae00d400185a50bc602b4699412980e2000c0c2812918e9047e0388003023e085c0c2812918c5085e001808f11d2047c08d807101ae00d41a988ef042e02b4678411f823601c41a98003011e23a4477811f00e2035c01a80030b4a178c47485a50b524d741f3807f089a081c88d804b19064ee46354207a51e31b208fc11b00e2035c01a83530006023c47488ef030a085c08f86e110e244b208fc11f1a59046e03883530006023c47488ef0b4a4d14103938d023633d408f85e31a59047e1248071030a035c01a800300964acc3a380350e721d542d285ab0b524d741f38081089a02846e4800f04e6047c10787d6823701c4001808f11d24d14103938d030a4e3c2b480d7006a1a4c1a988ef00861a742d3856b19e61b84124853104ca34ac02592b30e72019c3a387551002046c27f834726ba313c03780810f1a4dac27b88df1799046e08d8511190a132c0d78560811f000c111808e880f091c11f824519824e5467e4265842e000a047c0030b4a16a4314808f0c7211dc1f3420b98464e54614408f80e2000c132808f01be34ea047c20b1aa2023c2d280030d3a081c2f1807102ca099410588ef26ce1a4c6a18c711a5e00dc02580ff09ee0c542d285a712be101c4ae408f840e082c038808f1aa1101e2f985ef0179023e63881871a16) (ReplayFast.packedGroup 6 0x1ade09e861a8d5324d4354812e8d5f181421487bb219d1aa604c89548797060c1e580328b47168c1f5467d84d219be2d286550c81198684a906d05d20e0c33045c98cda17220bec10502f9198e0ac815d02be3952324c037273d188e236928a8a4715b4291856e8c3f032c19b812e8c3b168436884ff094e0fcc41b87ef21a516ce2d9861c83d307a4117461d8b7a279230dc1d102e918660288251010502860ad80a08be34ab435191a10305116e22d85f08b2f062c0c48e6281ab4c5c06a827504f636a206ac0d51b3115e62bc8d891e92062c72c45798b2e061c2bc461594d20e0c52e46099b7e3a5c0c28f528c0709ec2fdc5af140517de12c8a5685c301ec04082e08be748ac59645f19f4209dc6dc45bd93760e344e945b38b6616f22eecf610b5e3d5a2e2cf3f1e260bf472c45c3881e0e7200ec01d2786060a2dec9d906fe26fa2d9c387070626e22d1c8650e6a41aa2cfc35d02dd167635b87628b2f187474642ed85da083a200c401100d115e0f58640889312cc22b40638892018a2cac36713c9163e2438b928a531aac2944587860e2fe22c2c2f3066e16142c38dad1b0a0cb40c38d7b105e35aa2c3c18b0312395479f882f065a3af22c2cd9b03123c7a2bdce9705fa3e9a2bcce59031235ba2b2c3370d921b9a1f8d0ed0455097603f83f084af095c12e831c850f197c8fd41b983723a0212cc60307060e3450c411784b2095414e408d81de0a1c04681168a47037c37386e3069e46da05ac61b0c32504202fc5fb0a450046123805e801f08e433e874f0172003c00880b48a7f064419381388a5f1b3c291880b0dda12a4297861b0c3e436c396885e8a47219438b88650e3219943678ad889b7136c2af4115822a0ccc18d40f581ea4cec8c384a08a3f00d401c803b006e39b46b3846d1cd114761da86b70a390c1635983048a3b129c3f54305807200dc1af8304889708c4119808100621012031c0630895041e03181068a23018c94a450b80c64f42262c06309890c0603183008a03018c84d44e380c6454a266c0630b89125e031849687eb018c1fa44c380c64d0a25ac0631045129603184b488d7018c8ae444380c6110a22ec063215d00ce03180328107018c041445b84f209d46cb43c387860e341c38ac888af1bd49f5444f80c610c4887413382a204ca21ec5690a7d06662268198885b1ac43e44413830e4b32038c04b00e1100637786ba86af1b341ab430b8072147a15dc6a90879058e48b830a807f058c01f426f8b4e09ba11bc2370b65015615d8054801309ec00440b18aae02c21cac0cf0cc5081e1ca82068633077c18c431f83be0c7a18dc1df06350fe60ef86be87df155c22b43e78a9e10021f1c63522150f7e37786dc87ab1bdc83943bf8dbe000a103c2690cdd02861228c16802711441ea87470142001c009820680e3037c038433b867645aa1dac6b724a90e860358053009e01bc343868d27790e7611c935a86e31a1c34684f686a7008c010817a869f05740ad86e6868f3bf423e8f02863b077c18e4345868a37442098dca868b104420e8dcc862b055c17e8340861f01ec03c860c86131a9c3598a8885ab105c20f904e859f00dc01a8d64859b0d14148d3d502710a2e15982af1f9109b670f8e19055a38a2132c2d924320b143df845c844700ac0178182843b196c13680a50541085e3d8910d1016216429786150e01079632c829d05460794108420b864e1ee2103c03b08a2105c8c641f38c4e18dc15241ef9e1a3cc42d78f3a83bb18fc23a41d986fe20fa0e5c2fd1e1906a608e85091d5d069673c8da3030a3cba0c0c2ff05fa36aa0b7c2e7210505ae29a81828287011c8ba4129a0fa42241f540d584f23e52064c22f21fd031678782ff1e79030e0ad8e8481631b6493a406380c604ba056c3f321a5018e46488b10132228a02cc64d069d015e3de8f1a80ab039c9fe400d87de0732004c055001a002c004800700ae0bfc0c58059260d017e20f917c80bb432490c822a80b70a0c8d8403d866e475200cc6290191005600c803d0b32005401e805f0162119c3ef805b00b9017e00c80cd00be05c40ec803d086202b4349869d0a3a0eec02e811f035213ea02fc0ad00be00f400c80150d3e16942d5868b0136018c0618d431a5e0c54062883102360c646a88b490252256a062c019015a030c02f8015019a0174314863b053e1a7c34580c5063607ca062c169275e07649b583c10fa5030e1d98018815b0054231803c80bf0ee400c405d99ca034c629403d807a016e1dd8018807b006400a92a5276e311406a8ce080330054054805b00ba03342d285ab007a327c06a80e1187e324c00c80b310620694148403d802a02a42318ca6803300f42d585a90285005600c801501b2033c62280a9192603340cf916e802b006406780a9019a031400a82c1076a31dc61f839d192100560628019019e02a400a80bb076a30fa00ac0c50186046c056809b00c602a402d805f00ba000c0b583b51946324446e8c9d077e13341fc83df0fa200547b5416b818a02a41da8c76818b030c08d80ad0136018c05482c1018a0eec64a85a7194632ac46e86e115f1031616083bb0189026e349869d013613da094c0030b4a22f4260830718ea31642d78bc88187030c00c40ad803202b4061c0db0152327c06c83bb19c102b621880ad019a))) (q (q (ReplayFast.packedGroup 6 0x355a157c8f11ab909de3a98e71055e378a0c9c2fd04ee27120c8c1930322063c71441939dee064c6fa49318822105c826481b9036392a06bc0d71e6e03646c640d781ba035c6d349259ca20ab472c440f8006106c2078d32924729ec51c8b1303b22b6248fc6ad0d562a2a48ec4a922ad19ce339908d0dfd24560148ae6872b423c1ca463d8c5618f423a444388ea080c221479f97e2245c5a245e98f3e35e2121c24304921c5c1908f8c865f17a433840db89ba0cbc7b7401381b6004a29fd2051ea5030e0aa80c282d7025c0b54315829e14fa120c24106290ae631882b890cf107c43347cd848a1f320fec15503f90e76024839c8023038400845078d66141a285c6db0a150c060ef8300898b077c262490f87ee087a019c1bb224e042c019490d9e56055c729490780960114718490581ba037c80048fd8db24ea247cc43101e703cc25048f78d0e4f6205fc2b3017d1fae9c584fa8cd32fc40b18668817f034c05f87518ea20b423e8c7d10fd523d6000937291e70c9c1928ed891e30abc6ce483b8d261a4441d90a48ff31fe478682411e5523be75d8f2b1ca63cbc0e5820a87870f0c4778b3f06fe2c12477c3c314a5075e0eb8ea88c5f0a548568079041d0b1e313862f058d23a647480df01ba400a474cf3901c23dea43fce7b1d3621fc73941eba7820bc40f5829e85db128c303421585da085221ac435219e181246fc2030b9523364668f868eaf1d5c7c44763830a364a067c763019d2376001912d0f96103c69548ad91be3d6a2b0c4450ac120ee32d82890c811e0e41d8c3e8ec703743b147818f061e02425ce7b10963f541058fec90bb400442e80d31c69217646e900085173eac42e8eaa84db0a2c13688ad1fdd23967bc8eab030a374a0cacec9032a382246fcdc3030a3a6a46bc8df11ae35a40c48e7691bf3cb46c1818b1ca5237678090171f9a38d446dc151001d235e0c281871b41077631781dc91a70b2c99981dc83d342840f4831c919b3ad40c28dd8913f233479b489d913a4a023c6c89f0f1921c64388dea919b369c0c28e7c919318a431c8470917b18a431c847885db0c6c176831691633de481581891ba50ae631d82b8915b0ad47d948ab8a621522007c329001d22a61cf87228eef011c3bb4859810e21623f5c7eb0f9e3e341218fda914711947be438b8716315a44fcd771b82061474c489d81024b0a44dc1851b51223e6bf81851c910a2e145826c911b1cf43c982d1055a0acc6fc41d7830a373a053c0a5014e075a445c6290c760a92444c28305261902443c6290c760a8a43ec1d7015521ee7c39039030e3ad243cc62d239d21ce313940c8c0f21cc3038e6090e748fc0c481871ae5181e3038d8c8f1b3d54732818b1b211e1e3c3878c850b0a148e4409384d2024a23bc65b08ed21c60c28d6085333b8c805832d1f6d043614c810c90d318b498145c38b86379a433c41b082a412a42cc0b9055e0acc7e340c5818a393c72a82f91cad0bfe42c82ff1d220bf47d0485d85fa405a423c8471cb9072e72981cb1e55216617f82fb05f239aa425ce7b1faa0bf47c848479e820bf478a42ff9f323a0c17f900c908b012c02480451c290c16454889f060a223a411c037007600d46b847d7a65a4a6c3eb40d181a2208a3bbc04b0eed20fe122823f1ccd1e363c68e3f02a239523abc7571c7920b611a82310e2d1fae3e787ea905301240238eb881a30374068482381a2038406c8d8a807300dc01c80351acd206e0c88ea08aeb0b642ba4805a3ee31f23dbc003053a309c66d8ce90c0632ba16ac41105a91e963d287b6900320048098ef306523f1a400c8011dca0c9476a4801864e0cb47dc47ff864e0cb47dd47fd806e00ec752475981c602243ac86828f73011c3dc47cb8076037c3e547bd808e1ef23c1c0dd0f051e063c087828f0f05543c347f9847e0914787478181c21e023e7c247047e09143e88f9c8f131f3c3c447f78fee3fdc2078ffc8fef106c20a8ff08fd71f443e647d78b561a8a3e8c235265e1c5a3e7c417083e3fda3e6c24104923e5a3e5c41722591ef602580491da51ee602480451bd91ede7cd824320351e9612082491f5917762ee8f12818b031417d82fd1e211e863d08e8b0486399a3d0c241049239ba3cfcedf08a23b823cdc56b20110816102831e8d731ae427b478f8492027a061c66301851e360ab8155029a3af23c4d00508363fca068c0d101ae037c6d240d19b06036c79940cf81a237ec0678d82808740140218ff88f0f056c0a78e408f0b013407180828f0720b44148e1c81a3035c0688d58834f069c27d474582aa1d123c0c0d31c09108e029842301051df6831856b20cd1dde0228df08bf709dc2fd476381a603646aa4759a242031a3abc18f1e111d160ac814d1d8d07f60a7815d1c8d010e0258042813f10840fe40078e8a001c04f4753855a0acc6ee474f8dea1bdc2b147478c5218e423a472d809201146fc47198e323f5c11f8f9a8e3309041228f928e2f1c5c38c824704723ef238cc7171f5e08f47ed4717847609241228fb48e2b092499b46b9835e13c2105c14d064e082c9ea83408ca31ae43289123221110f6254843c8dbf19c4320405f8952017a36ec5f917551b4e36d84f6801f0abc00745c39d4e3a942e18e728027105c00946bf803604ba35dc4a9016a4f9a354c6a91271) (ReplayFast.packedGroup 6 0x2ba24ddcb910d660c248f28853103a26ea4dfcf1b232e26f61248f7c8a471af429149bb825e14142b28ad8895b12b418449b9963e2cac27f859c845308a41da4799876a48043cc467ba2b229a450e8a5d0cf6441c921498987da4214895829d27e60ef22cac6ad0ac902d636684af0d7a210437685050d5a02d217ac989164d02d637382f50169148e40888410a450da61b283688aa315442ca49af8d861af488f471b86ca1c6a4d4c2e70a3912ee25d836b06ca28624cec9a913391d0e4d6874314d526b61b3835d06d6278a0eccc130fba2cf46098ab914a2076458049ab9d0e3d140c28db08e9736ac3a58f3c930b1b344c249a986d60db44e445078c96141a4d3d25d248648c44f5499d95260d9c4fa49978cda0b2a352c12f16a628fc5f38be90d4a2ba24c9d3870c0d264616f825e931f202c43283ea931b2a345dc8ba716e60d7421f498980362ba2184c6dd0e520c224c3c01b14b1261636186cf15c910fe363843e8e870d741b089ce8dc70ec42c686068bfb1a9c3714387870e17f235fc84d212a1d0a2ffc5ff07d51986173898486131b7439383088bff217c39992428bfb0e0c513430986122f4c59086bf15c517962ff8ba086af0e0c367835686130c2436e435785d20d9433043098efe0c241c98357131a0e4c35f85fd0bca0e4c1be86bf0bfa1b3486d886110be1fa43998b1d0d62129c92086ff23764bcc4ef835916660b8c96246a58d4e0cea2f2c6cd06fa436c42f873323ca29a21abcaff158e0d94366871b144d0c264c383090d4a304c59d81d500360ba41c18b9506ae17945f5885f0aa642047af8d1914220dcc8128189030e371c7509049264a14f49e581ba8d4b1dfc36a8989025e1a9c83b8b13164e456c2a9886110be1fc440e873322d62c3429e8b1d274a4fe48cb46618cc21a92184c9870612304c4c6c6bf16750c264c383090efd10fe257843f0c9d0c264c6896f0611263636a898985d20d9433083830d4b16fc352498795fe2c044c38ac686130c24589925722b5261e56c915b10be1ccc3108ae0930b0474a0a497b8bf22a0a46dc65b021a11d221fc2e70d5a1bc421f483583ae3dc205ac0b51069182694083bc844f089c971457b8af640422cbc4d30e1a0abe30485971b1e061c6ba427784ee0614157426f99f631546738c8b01a609ba3e6ce2720223bc47f48fc501a7034c46d42438f9a090c7ce823f1fb525e637b862d0c6a11148da450996ce14245bf497783fa1d1472f46198852466c30c4243848e090a3a3c003079a1d1a4bacf451cc20bf478b496b92d63f724b8cb6f0a0a2d9a4b5cdb52016427c74681931f3d255e34f87ab063d2546062856b05fd06066b681811b290bee755901705f640aa49fc003079a22f249dc67d04d24d1a1e2c42b0789244e8218fa9203e370c301903a91bf10bc30c4239855a08e416943d580960114701408d811a0f542af8d4e87ab023431d86390c5218c41ea85a90b5614042b3408d811a1b72458c9171755063e7158ef9031e3d7a0cac23304d906460c8819527ad197632a88de8cb32c2c5ac801b15a10d6e1db831884bb0ef408b834c811b0d6c395808d0cba375c4588941206e415c7c290650312097432c48b192820eb4215822307c919761ad8941206e02349a984850cba415c83286599d6613044ab850512a1168e15982ad1c2d121608292a686f321cc9e9435b811a157a188c93b125e0d6c489427f80fe25e2046c3110e561b2c046837912a6121413f8962890b254c7ef85a286f345448f98606811b1b2c3958311040219641bc868d23e60edc1d2808d0c0e4f3c458895312ba099424283c2916347cc3038379256a4afc03f834c8cbb3e140c38eb286231cac188865d12e20ef4251893f12a61b2c2d1c5a3116124fe32b939c8b4704bc2f9893f0a0a0d842b589f713da168c4f34963943e277c1b38a688cbb0c444a9872b06f24e1c4b883bd12ba0b641e18975090b1dfc30a81a926690c46395897712c60ef4188915109324ce432b842b08f10c464b1872b075a0ef428a8977090a1bdc32c82d904ba126499c842b08f20a0c320865d12ea21ec188877f8efe04ba188c12f0d861c4c4308865103a1cd418886e10ad9258e395896322a2097430386ca84bb4a3c9c3827f04b9258e10086590d1a0e9c4b1808c92d325a44b5497980ee12824bbc445093125d649c893512fe2e3448c497192c625024b7d159125625f41af893892db03bc94545b780f616da4b5c0cb23d626ca4b4c0cb070625a23bec77d1f0d0c4609786c30a520c424b4c38f13291e3e0af878e927f24fc0c48f7e92c706d42b3492187120e3c56545d18ba230521b4c36d13850d8e1b183691241257e164839a92bb411481f856b1eb9246e35392288dcb1b0c97786e4811b1bdc29d89410c6a023495844bb923612ec519495b8a1204a2114c2290ad9254e8188f510ad640aa4a0cf8520c215ac832408d811a21e249fcfdf1ba901665b18b0d15a628dc4f486a706fe0162312c01b01322eda0d3c55d034e1c8a15cc63b0c52169c2d582332142189415c46cb8d9604ba49ec21f09a524ce8e283ea8c7b18f423d93d29137226c73f488f911e3b22007ce37200640647e7800f1e051b2e49c86cb126921c64388e0891e3367c73a81851e49163e2c78b648ea7091c11f82391f150abe15782ad0566)) (q (ReplayFast.packedGroup 6 0x163c2f986c306ba05bc00d8a2680b702d42aa859d0d6a068c0da80b50aaa167439586f30e0a016c26e84d7010e03d425180750be103d605a855500b61db426b84dd0b3a1cac38286f30e8e17c2043d1d90c11016e05a85550b3a1cac9c387050e12068c04383b700b6053495a80f526761e340d181b50af206bc0d980b5099606343428211018a07f43a583950cc20aa437083c280b71bcc04584a300ea0b6402d86710db64a7a0fec0c5030e06246b582f91acd05360d180b50aaa16743959387036a15e41db81af03661a14334814d06ba258c19a82dd078608ac2c28ac6829b15e41db85d30e961b5c17e8ebf1cae094c2908211064e047419a83f1056a288a043c1a3036a0ef405a8555010e04ce13f92b5069902e672181851af9021e34281a3036a0ef405a85550b3a1cac9c387050e1206bc0d98087011611b423081830cd20fdc8528265017204661ae811782662b1c3bf838d0a5d02e613981110f021bcc03287d9255a42cc36d87770ce208cc086926d0b9618143a980b9076a4f1c80f902f03fa108411c40b98eee046416a856b1e923afc72b814d0471021e0d981a30f021a140da83bd066602d42aa859d0e564e1c38287090de606bc2bc874711ae021c1ae83670cd202e4155833506f20a7408b83c307da1b6c277834d0f722cdc3c6814b0bea091c36842ab86ce0d742a889db13c210f44ee40b986ce0d7423a81dd08f621e416585bd0aa1021e0d180b50aaa1674395938711ae06d42bc81b30f0206bc265818d0cd2174c36b8d871bfe3afc72b808705660aac05c46d78ad61982297cac70efe2c742978b268da322bc89f46b58e1a1caa356c7df05b21f4a11cc2d304721a861598e128d03178c27b45d39d22174c1da467b9cba3b147b2880f1eee19ec3b0466b957229ec54d866b150d19ee3aa8aa68cd71b3c24f43958e9603140c081851c8637841ca831485fb254417e46658446101421287bb0c7a047c3a346619d2606146dd464f81a63f022f2c5d70ce1163e2c78bf48ba706146dc45b5943a29740978a87155e1d24554459d8e4a167405a86e90b472adc33d812e8b3b02d439286e912de159609785330abe4794429884d0f3a4254a048b1d0b6a2b1a2afc681176914ce5178a3b0132289a099c12f147628fc0998a388a4f3f7c4c8928a856b37fc7a482b51e41148e7a381851b65142e953860688af169c22992ad0a66142c0b584568a3b012c0228e208a133d0c74281851b5d141620e873e89ab01240228e10899f11ec2a544af8db213d405886b4895b483c55141199d2640847e190351fca00dc08c85a30092004217ece9305fa3e8a246c6a10fd613d221fc4fb086f4764083405b81da016c96e44019e5e380479190b926b50f7e4a0870d1ea50ed67bc870d1e990b9e212843684c3263c83d40ad8da202b20d4c8cb118e0b4a099c3070b3902d6130813303520b9c39280b516fe2efc5d08bd5130a127a173c1330e4a06a405a82e7151e48d45cf859d17790b9e53c8b670a122e045ba86ad023a12a44d741a984c206a4097426182661ca436e41a9816a2a3c0998725016a2df42b484f9016a04cc13092470a824e1c0d48b9e84c315a427c80b5026609842a0938703522c642f28ba284c315a424c9235016a15a427c813320b61c34814835d161204a459140b5816a04ba114c2610de220aa05ac1330e4a1b1c11480b505ce2ae4543849f15350b9e18482290d8e141409980b50ad213e417384870916123455c8a871132225c53886ed0cca0fac25386ab25d61504430885f1a8220dc0e2881d23a226fa173ca0d102241b41f58ab8845304cc39280b5061208a409785690abe13e428286c71a920ed44dc82e707be26321dac50507d6218442f87e9103a111c1da85950c9e2b72114c12f02660c242b484f90a0a10fc1148541270e06a45db42298ad212642c7822920b62c7c3868400887f0c2428280b507d621843f483b507d6218440e859515c10f7e27f8d450a390c163a880b8816b04cc39283090ad20c14293855f095e04cc27c843f20ca151422680b5150222444498a7d14ee1b343558522816b351483286ef095a1b1c1ef80b50e1a40ca1efcb7307be2c5a256cb9716de2c5436689a8860b0c242b484f9087e12b4182855f16d22e145888d491a8a1982256ca8114fa261c5314305861204cc1828541270e12b2258ceaf1efe06146ea44ad887e15a427c87c116d90c161848305026510fe27f8970860b15a427c8305172648cc0978b6d16261bb41ae8d070cc110061ae9028860b15a424c84f90e1a0c1409785f3246a1b1c37882e71a8214745b643058ad213e4114897120b504ce0998a8f02662adc09984ad06120c142009159025e2abc92186c70a0a0fcc42987f121a62a1a200c3970cd61b5c3cb855b153611040979183150d0c1653d813382660c145e8433d880241ea182c13306122b8c8f28853103a04bc35992350ac904ce25689bb02660c1459d9159087e04ba182c3050612302436883f30f322ed2114c4ff04510c161cb85d30f2d04ce18484ad137604cc8f2884d10a643d4327881d138904ce8f288530fd20ed442b8735103a1fc43ce8855104a1acc1cb818d0ab61e5c09786c70a0a15b42b786e70aca2ec4245848d038a0cf41f984c9099e135402484b102661d9418290f8938b1acc09785050aca) (ReplayFast.packedGroup 6 0x4fdc23082f9024e06ac27986510d0a4a9c30293270cd203e40b593410a3e0cd40e288e9045907160e2874512ee054c71f43358ea63c2c3cd84131cf508b6116828f066a01240238ed4866b1cf487c87930eca21fc09a81871dd90a3e1f8838c845b20a41ef90f90e721d943bc828f026a38fc1168eb6862b06ec09f92a6854b1b849bc416b82d6135c82f841b20a104e602580450a3a38bc7078e2d11ce38ca01bc5d9061d000606181cd0ede1d7c0008035054a200409c8334806b07343b983150e79000601b8035000204d46b143158092011c7678edb1dae1b8489b42f189ba394a14bc28f124a0ab44078ec0851f3ae44078e5080871c5c42280c301a207343b787730eea1d34178873d052e0d140218859051d0bc601b80351ae90a9620f841d0f520a9418a850881bb1fec39e80471d8e38fc06e8ec284bb030c01c80d1039a1dbc3b987750ebe1f841c382f104ba13743d042f181a20bc21c3c16b115a0cd418a880f1d050cd615284211dfd0bc63fd873d008e124c77f8e4501ba3bea152cd81030a393214ec6190bbe0c3a05ecf2b1bf63cd414e804501790a3e1ca828f09be38e214bc41f083a41a20f6c2c503da00cc27183c70dbd097611f883f048a1d8a06ec4c10a1d005e05a80dd027e4a9c00b41d983b23ddc20c8f6483b3107420b8f6682d7107429040a584d21f4a00bc0dd016a04fc052859d0e56162402d81d907620e7c0d58685030605ac17882a5052e0adc1f680170a961d1c12e87bb08e90ade90c87bf0589005e1f680170ce2152c3a3941b0d121a4434d845a854b08742a5429d9e6a1b8479d428f9ab6377c0c28dfc850309dc00640c38186198c297425d8db6013c12e85e714e6110c3e3425d8c6611ec27485c10bc5005e36d80170bd629cc26741f383fe020a063c233046200a403c80c683b3037405a813d009e02942ce872b0b12010444081ad0356088c342833504ba0b74235822b03b21b6c1ff86b90bd6005c346862703e64a8431e854a83b3037405280b5027a010441781ad04ba0b7409f8183012a26440d5833502d61a142ce82810846117433881d9051e435410842818082029405a80dd027a20bc0d6825d027e060c04a81ab066a05ac440859d0e56162433881d905021a4434d86b883b34c6415286430caa18143c691ed22b21a940ec86731245037605282730b3a1cac2c485690082016c05a84cb031a13cc029829d08de115c1c383af073e0a540dd82b701c64f2c23681830446188c23086870d221a4c41d80f9020a49b441e87870fa610143e882a9257210342b9857b0b0a03744258ee08b0b211c33d457b81c2037c47745738ae601240238829001a3b322b9c73105a61cf43af8773026a073475d4457874e03b422b446f89e6014c36d8550870f01041c383bd0726016c0c68685036208cc8ac87cc870f0a7405a805b00821674395858909e6014c05283a5076e0fdc15b928b0c4611b4111868508de1a1c36d838704d21014357829f01024cb21c3c0b500b601042ce872b0b120e941c3429d816a016c020859d0e5616242798053014a0a741d8839f056e11b411186850db60e1c13487bb080a152c23d808126950e1e15b84f300a611b436d8223228a15c21b0cac7070e2c0214ec59d0e56162402d80b509e602940208361074e0e9414e8879036203dc2a593870cb611d430d85bc86c302d402d80410b3a1cac2c484f300a6029415b899108da1a441b0845785b24f7a1b0c99110e60a7443c893b27bd029605a8361027e4a9c05243698e8626b41b442e187860b8437090ab0f190d862ce872b0b12016c05a84f300a6029410f82230aa201ec36d8404814b016c020837b00bf4e1c1574041833a02d42ce85910e561bcc02f805b0752074c10f870507661514052818307720eec25b819f04ca01040c681bd0f9a046417e42f98b92031a0eec12f060e2c72094c5e309e503062bd80c080bf06742c881d300b602d402f8129029b10c42c54129a16213ca02fc19d0b3a164439583b30776074c0e8805b016a017c84c85450b9607749ed84f281ab15cc408906d05f20d7455f8acd159204a45604087810e12b202fc19d033e16742c8872b07520eec0e981d100b602d402f82c525ae15142d993db11be13cc86c85e280bf258c342859100be06740cf83b307760ee402d818d23b208ac3e640418d0a010411986db0be1030606a89ca80bf1a140ce819f0b3a164439587050e121bcc1d983bb0772016c05a818d09e619a41b387cd0b0a03040a6836114ca299c02f8a6c86cf08cc36d85e108ad0aae4b187cc829b270c4e389cd01322702060c367029a0d7406082aa8b6711ec46945858b0a16ca2e5d099053a07742dec5e30412108a2c2c36106ce17da2a8c08b08d914be7a1815702b6397a1cacd5f072a381a290c417083e4152277c10f1c1d13764078d79030a3aea26bc4190842414a25ac6611e9d11b634284b5027e060a22dc5f109e218ac33243f18ad6061c75843b5808e01146f74395830a37a21c6c3df0ad640ca0acc38d1cae05647a7438d82ba055474943799002297217ec97b157204bc543861125d50be65308a5907d6297a02dc59d00b619ac52e42b59226116c2d942398c2a1a520fec25914b905be2ce872a80b702d42aa805b0a8905361ae836713a503d68068eed1fc6193c7124087825e)))) (q (q (q (ReplayFast.packedGroup 6 0x5c20040978ee21dcc3bc873d0092011426a8e0d021e377200bc72d111a02f2002c0051692005a019c26d0975005e00281a30066167439580050766005c05a80c5012e0744292842711ee1c3c32b88f907520eec1dc81bd033e034a04bc0050346025a04dc4992162195c1b8870e812f025c00b80050b3a00cc1d9872b075a02d40628128812f00cc2ce872b000a0ecc00b80b5018a021438781d301360ea41dd83b9037a067c04b80d3a6660bf404382fa812f195c239870f0d0e025a062c19d0009026e24c90b10cae1c3c343868d09e1025e0ce811909e90216343868d09e900ce0ea8004805f09a415b82a0800b4e1c0198005002e167405a860722a203bc017807121621dac08c86b880e31a1c100872a805f25b49538223027e00ba02fc327059900ce002803300be09fc096405f8b3a00cc39586850e0e1bcc05a800500be005c038934d01b6134a038c3af016a1674002805f002e26ac019872b0d0a1c1c379839f076201c40d781b3256a026c04280970306008c06240978b3a00cc3958377000a02d41d883af00be1c2c03881af013612640d980171356227c11186f3031a025c229847908560f94084888f10e2034c47840c5a2061294369822f058a07f41e1833706c1021627584e70be101c62ce85970e5500ce9c3839f016a155489380050b26167402f83af0762005c44f89ab0d6e091403882730d0a088c06280d7006603a40d590bf09e500ce881818d006621c404282b3060903161118555092a125c062846d03061b6c09f93cc818b196c04b821d0412497a038c72906f5017e4b6915106ee4a9c111813f0e5600be2aa8593092a13cc2378404800b017c00b811724b6181c00280ed25160bb416c82dd051a0e9c1db80710b3a02d439583ad0a160804913802f005a03e409f868710f63184115866924da421c2f387d322721ddc43380c505fe0de2062c787002e02d4265818d018a03d43d280df22e5045e02f8017022e264a08cc4b7254d045e00284a305b20b7414980ed25160e9c1db805f00e2005c2ce80b50e560eb438786870d1a4e1c35c850b0bc61a14334813f210e08ac4a9895d02ea117443d85e7023208e202fc3b1000b005c0088993270e00440688071002e167447281170e560ebc1cf8377113e26ac1228685220602d4265818d08d24764106893d036606bc26d88710f0e223c02f81d7064e104423e8004822f1674038872b06ee0e7c1d78011002e227c4d582450186239406880b5099606342588117128215ac0d981af00be4b5c071411797e2245c46188c50a0902261d6820104220222008c08b00e2005c2ce872b00220eb408b82230d0a0714100846923b2318443e8a9f2561045e00b80710b3a1cac00883ad011602d408b82010d0e1a341d086850aa21ae40da85e3077a4d04958899110f9045e00b80710b3a1cac00880b51fbe087c32b80690e1e1a1c2a881b504bd0046038859d0e5602d495483af073e0ddc38387df043e4a9c242831500f601e42348685041a02d409f8017031a00443fc805e8023005c05a859d00e21cac334895d200e04fc3c38685041a088c379818d26ce4ab485986c10db61ddc306822f02421df4162885d24da07f4008877f0b3e045a038c071016a155400b859b24b6134a0fdc4e109b101c605a801700e215542cd85170a32128c09ac3a7224e11aa038c72900e10296023876f0ee61d7c47a873c81134ac47ba4071816a155400b859b24b615a4265818d00e202941d281ad03624a9c3c3878101f202240e6876f0ebe4dcc07ac4591ddd038e7048f251d923d140698f36814b01c405a8555002e166c28c8517077a243c18a80e30f0a095405293c4811345647a84071816a155400b859b0a32145c92d83af073e4a9c111837b062a04fc1398289052a038c9e58785046a15542cd85170ad206342b882a9044e10143c3805f0a3e24140e6800d0eea40040388ffa80bf3b244ba8f451cc2082c7ae405ba4da241c38c8041039a1dc43b987790e7a24c414581fb1f5501060ad81552505005e02080170b1a1674395805f00b64e1c2cb405f88ce151200bc041002e1c3402d805f0082016c05a8089074e1ab418a40c5818a16d2044c0170e52022407a817323b20d3207ac089016a005c38487290e0a1bcc11192a714de044425b81c500ea1a8c36d84350082005c38683bd036202d404481ad254e044438286f3096e1ca40e280750d4613843bb868507261b6c119827301f21e041118a6f24b61e1c2ce84cb031a1f4409a80870ffa03d41558f630fee061c2e14135811202d402080170e1a088c53787050fa244241de868507264a9c08886f3096e1ca40e280750d461b6c119859d00b606c433884e10cd203e43c0925b035a1e1c265818d08c2236c28f822d026a0bfc2da41358eee0b5487c8765026a1f340c38e4a845b031417e41c5811611a48524089890a010404483a500b602d40e284f3002e1c34384846f045a09cc1c987290e0a1bcc2ce84cb031a1a140d892a706ce03e43dd87810186194430286690e2e05ac155828f1d963ce47a38f2701a6382a155c7b90ffa43e43b281351be63b841ce8ed4845b02241d28393016a005c38687090e0a1bcc02d818d0fbe0714279868506ce0aaa0e2c1ad011302d402080170e1a1ca402d859d099606341de83150fbe038c04493cb04e6) (ReplayFast.packedGroup 6 0x3c1dd800f169206840de8005001a000405a85590b3a07441dc83b3002e49f4334803109fa05348ec857f27b644240f2821512c640b44b5812f095a163c2f9893303020e0c567809d13a900c600280170b3a000405a800f034206741dc85590cd21c14384927d0766067c0de800d0966063427a84f30db644941738031243626243e68087100203540ee835d0b6900c60078005016a06742ac83b9096613d436d83b3033e2d24006818d12c61f3485080c0801f001405a800d0ab24e1c00782ae802f00040b7400f8002167435a400d801a0014000859d04964fca006c001016a00142ce872b24fa4e1c00684692515003600280010b3a1cac05a855924fa3f7c9e587050e121c340c6817708c64a2c2938079019a0b7c1fb81ad072607ac06181f10462021c0074001816a0014854855909661bdc0ea8729000244f425c862d0c6a18e40bb9387002e09cc00680310a2e14642c99265026a00d430388e5104621a444f80d1075e0e7c4d58787224e09149e085110406078c0ff83f90c1e07ec16a87bd227d00d60ea80b5000a156437b90a90e52000489e862d0c6a18e49c380170966003401885190a2e04d425c92650b2605dc31f8569099606349e584ed12f206ec3c0851100f20e7c1d2829f06a207ac3c381e307f2183c0fd887b0fa2219c07180f5014a0732018c59b005f13d43e184f2801b001437b80b5215207542ac8729000244f431686350c724e1c00b81770972013c09e81ab035a14440ed800d0a2e164c9489265028a11ac017886901ee07ca017c0b5227a18d437b90a903aa18b431c9387002e09cc0bb8569031a25e4293807907ee0a5401785ad07f2183c24887d1266200c49368781006a07343ba80970f2a0b5c3c440358f023d8c2ee80d303dd00be1399387031a00bc018c04100c224340188e5b1bb602fc72c403182ae3d12017c0b5270e49b43c082730ab2063402d87811ec60f543fc87390ef207e478c401786f64e0c303400d800a02d42ac8001009e14440d681ab270e44f431c86350c7e1ca40ea90a90ad21bdc0c6859b078a25b430386e32206208c1d7837b113e033c16589ab018609cc43483ed048a079c10181ff05020fe406984e9081a183c7944001a70e02d4265859d000a15642b490a903aa16242c6800d096613d434986db09e64f7400b80010e5200c401783a70ae900be2b481d50e5216242c68001001a02d400290a90ab213cc9ee84cb0b3a12cc27a86930db6005c8ac802e8063208c05a80050ab213cc25984f50db61674265818d06d2056425a848f083200bc1db83a70d6e1d2c0dd857905c2039c02a82db08ba1e34370824900be3afc77680df006900be24784b502b2208c0c680d111ae00bc0d883bd00621e3421488088063235c06884b5091e10640ac82470062073405280b88063091c0ac88231e9603741ec8f4c805f10640c681bb076a0e943a5824501421cfc2608e56802f1bdc0c693cb037614d49c3928b1fbe0e4c1d383a500f203341878273046220b400b86710219005e3dc816b018649b401a80f8801b075405a8005215200040d68527105e15641574001800a02d42c4858d0e5215640ea90a909660ec41d7839f06f609cc00b81bb010a13d4279938727961b6c9ee81d501a2030c2b480b50996063401782a90002428414e816b0fa200c412e81cd001a02942f440319046030c06e879305a2069475d81cb1ca6082c79540018552208c06880c3058e1abc38b816b000220a439882d30ebe0bc2017c82303aa03440618569099606342b880c7061e20b40b5800110521cc43af82f1052e0b4a00bc82f016a1ca4002837b073e0ebc1d885890b1a075485485690996005c13482a9018609cc0c681ab0f024ccc162899724320adc017928b00f601e401b90c900620f84202926d02d6171c09c824305a61cf499480bc802f20bc00280b503aa15641cf912709861ca41bd8273075e0ec42c4858d215215a437b859d0996063429a81ab018a19c414280d701b600e42ea810f0086005c38185c514f5010e3c080c304e6010c040823507c20fa4018865507f60422021d0790462010a00bc781018609cc3fc83d51eda1cec3d3801701020f841f480310caa0fec06981cb01d23caa00bd0790462005a087c82f007206ac3c0800502f2030c05a813f0ab2449c13984b3099606341e5865d0c0a090c0b581390e7a1dcc0e680f9a27e02f206dc1ab01ee1e0441780c3016a04f42ac9127031a4f74225926d01b6069407c823505020764700839d1e4503e60d2808308ba103441682810e5a100206dc1ab0f0220bc06180b5027a15640c680db046a03e4084c281113503e693687810186076439680d30e76072c79587a701d309641a040dba4da03dc3c080c30ab2449c265818d0106117420683fd105a005c28081db01b5035e144829b0c8103161d881d50b1a06ac3c080050a6a05e41d78589105e030c05a813d027e15641cf912709861ca41bd8273215215a425986f70b3a06342e686db07ce13c428093dd07fe076c13580c501ee208c0418235044a07fc06d81d90e5a035c39c8e591e263cfc3bc810e81b7208c14081cd012e3fd47f984191ffd035e3c080c303b2034c0e58f1d1e1a096411b40d38e5a2232062c781018609cc265818d052a0a6c93690bd0c8207b42f2868f0fa205ac04b81cd0e5a)) (q (ReplayFast.packedGroup 6 0xc7c06082730e4e4c9c008817f06121b2a008c0b9002a024c05e80030076023c39e87730ad214f49e58011225a073463981870a7d00de31d937f006d017e2d285a70f1500de1fb8850801b00343a385770d26169c2d4854b098600dc0a4930b080a01fc8a6401180be004201bc3b1075e0e7c01b80910c6218ec2d385ab22de460403c80c8806f18c431d82cb006d004605c80bd016a06a4649400da67a0ec407f83af01c614f42d285ab011618bc04e869f063a02fc05e85a70c0a0e7c0bf818d002200349b680cf008e3232071c3af0b4a16ac045862f013a1a7c18e85770d3a1a4c27a80bf01720d6405e8569000600ec318863b0b4e16a49e5840b190632a41cf912d0596016a070cd0d01bb000c2d28d53186e180c65f40db8c76169431482a11032280a06cc003196616bc68740d781ae092411e8cc481af33f411d8cd681ab05b434f85a50b56496c18c883104a61eac22780750e8e1532067c0030076033a069c27504f2308a067d0fb02aa033a068c003079a1a4c34e86990b4a16ac34587af0fad033e0ad8c62819b02a489640bb808a02ec1d540c7991e1f6c4278a02815f222c00185a5015d031600185a5185632cc2fd8d0e818702a464980d91841030600183cd0c5216ac12a8512817f02a464f80e11925027604e8803047e32c204bc3cf012d028600183cd0c724b2443e404b81420d0c65140458096011462640bd8006105c20c8d368173059444a40b580060f3444140af991e325c6108603195502360468ca2814f1a7434980ff09ea4e4421d868301362dda052c0f100ea0492050c15f02ba325204ec80319b1026e1588c54812f328c0a98c76812701240238c78811b30cc0c48d0881134dec5f840658b9e234202ac06f00da182a01cc1af22a900de06585a70b5608cc47d80372372032a01bc0cb097e265201ac291216d00ce4758c21192e062c62d4017a69e329a005d38700160eec00580a1002e00cc07686f7000a0a9c29c85310a6e245441084a32516008c085828d05060edc01a85570e3e029433785a7150a1814126887a806b0b7416c80ed0dee1cac03a83ad04022224343822b006a029c63080bd011900d68588515065d00ce2988606802f0ec4005c005001600dc05a8037001602840028531122a20841d783a50072155c392868307ee2274099821f040e00d401980652046254c00b8a408073002c1d28005006e208408580a10a621a0c0c88086806f002c002812722aa00da016c12f246a22c2007c61f1315002e050802d0aae001415385390a6224540058d4d10b6051c1868403001e0ea4392871d0e3e00e404e822b00a900e6002885b01e60c345a48d4d122a0a9c01c84c7011208341b4900f01364b2c1658096811300146a68207012d00e65a4800510b6353448a82a70c1a183c2f5805d041a0da480793710135003e1d9800b805a002c39083bc8017001405085310a7200b437b800b01722084341810b0f0e00e41cf87250e3e0dec13982950512035c337868b0b4e000c67280e5057218141e687cf0f72003a01cc10b0f0e001434192bf22a24d4c2068425086609cc1bb82950b8e49b43bb824307f21c749568ce5002a44fa005c02d0e4a00e405085310a7200b42ab86f706f61c7c9c3847704e60344002889f13562394122812f095a0cfc00588cd05ae1e4c044871511c622fc24388b68113238443a81bf059d002e4d5824504e6002c03d807f081a10a4217916f23c2208c3bb913e801726ac12282a7080620d422f84110b4a19bc32a8093001500e60028915014214c429c802d0aae1bdc95a827f093204b48f080390e4a0dea01cc89f135609143c3893f0a1a033c13982070cb611e42158aab0eee20d41cf871f22060a1401c805d0eba1834466841505a609dc069407188d207da016c005005a216c6a680a1054e14c448a80af04424fcc03880bf01121caa05fc005005a216c07940af814200b49c38071075214c400289690335026e1f08fa51d2a3f9c6de9027205611440c94071876600b2005c273282e0a1408580390f0e002a016c0a1270e14c40168607073e440c0028968805b1cac05085310a7200142b38821021600b43b680ef22a20ddc04d402d800a2084088802d01161cac153807106ee1c2c383821f015e11c40f8807b00f2431c1f24071800a2084085808b0e560a9c25983bd00e2087c057807b1eea4fa2038c72b075a001403880bd10fa01ec23484f7080a17241cd40bd98c21a02005c2d7227e1e4c3bd804b008a002c28e84ef1bc902e60828820816b03aca0240a5852603b43a791b50ac22222050c00502fd027610382cb04e24fc204bc23100ab00148ac80550195021e09780cb1366006c4ca40859d4206147af4077a0223d1c0c38e8880ab015414c8eeb06523efa030c085086e23da02fc7831925016e2b285a280ab0a6419383251da1010e096812b00ee0862020c7ff11e63b9a01bc3af0772181a01ac24f00b900c62918e88802f0ab4350400f802a000c16b913f0f26105c3d1880118da33cc1208cb8801b31dc62d8c9519324cfc1054005800a02d4006813b0c5a00042ac859d001e06740e883b30e561c3c042938b11ed003e00280b5001a04ec31c80010b3a005c007925b0062181c2348978806302d4002800d24b6156424183771fbe134a007c559090612644a08668801b) (ReplayFast.packedGroup 6 0x2400f80750f5601249d58033000e004c006869f272200940258319008602bc16080d717e2245c0338103187206240084025876e002200fc0090026003400f4009801201d400380370c524eac009800d00060f342d285ab0772009428987b300f235341e0818d016600fc1374025804a00dc004801300ea001c9d5802701c100de004870d00ea00dc09280c300664eac003801300060f342d286290b5600e49ca851304261ecc025823505e64ee4049808c80731694039403780664eac0038013001a4e440818cab004a343c0608189267a30e2019c00700260034349869d09f24eec21393b909f500963868009800e00340198169001200e48b14009800e00cc0048013001a1a7c2d285ab0e8e15242618d4d169200dc107802507720c6201bc373110d00ce00480070026003400183cd0c7618a42d593ab006e0a8c04593950a260ef404093bb00660e5c7408ca9256a18ec31482a3013a0302019c00701164e540068629001218ec01b82a30b4a0ef43d985470c7618c42618032811b000c01d8d5319f6027c6a3408b801218ec314803705464eac00980e0806f00340098024806702cc4af4009a67a001e00383bb000e004c2d28009006601d401b93ab012e01ce3db80dd018900de03a82208067001c009800d0d2618c415e872a80130ecc003c013001a001c01b8073001200cc04580750f56255c1db8a850b4a169c4938929125a242406c85ef018d022e01b800900660034009800700e61a7c2d285a701160c4c18d8a851116249c494892d121224bc06c85ef016a191a045c3b7000d01ce00183cd0d261a742d388630236096c9c8874708522fc448b8ba90f3e13c43d68b9907e62daa01bc00709460034009800700ea007e34986311e0e1caa004c3b1000f000c01d863b0b4a18a49d58049003e0a8c01980c3012e02f43db80c501a6280c004841b014616bc6118c5d05ae05543c88007173900260698003198231d461c9261047e00240aa864907a2126a00fc68b0d261a749d585a500060f3434c869f009200dc18d80730fae020404b8075002600342d385a9003e1cac1de8397080a47640534073a75600dc34f804906362a14009824d1aa500de02493ab002600343498631006e025c03a872b074a1c8a01bc0490d3e0c7c045803680930034009870d004900e62618546804b1a4c31888a90e55007e00680a48027007c1dd8039003e004c04d800d00e64eac06480bf0f56009408f80bb017e49e4179804b081e000c01d83a726da0b646558cfd1a3a209c05480d7114500e69d58013023e103c00f80bb013600340128073000600ec34f85a50b56002c17980c90632012c41887ab011a240416c882701ae012401c80150f1e3df42328d1c809306d48aa4013813601cc9d5801f001a000c1e6869f0a86004c05c80750f56032406a83190096010c05782c101ae0124047936d268902fe34f8319017d03261db801e802701cc00f800d0d3e002c05c8075002502e605c809a818f330405ac27b1871026e006801f00e6026c34f83b706360c4c542892a81371a7c2d285ab001600cc418831e803f026c03a800d27561c3400f85a50b560ee405a800b042602fe495936d03e902d605a809b00ea1c3400f83b902d21a7c2d285ab0632083c03c8cdc803f026c00680b52756031c03a81250e1a1c9400f80bf077a047c01286930d3a14c40da8563037213da05fc0030b4a169c1999395017a1edc06280d3140606dc05f8cc1187216c40c486e51221031e00680b501364eac3868ce300ea000c1e68725018e0324060800b12024cf405982f307ae1d1c42487d916ad032665581611929031e3188003079a18ec2d29395074a02f4060933d01661edc04682cb056a15ac33440c180064db46748d3f1a964d14203815d10d61f2a05fc5a50b4e280c0918a068173003499e80b8817b18ec314829f00060f342d280c681731d1c45540b58136003403980750b4a169c30280b5012f1a7c2d285ab012e084a05ac63b0d3e18a418f829f00164db46748d0f1982498413a890881370034a07407380e600362c685890019012600185a50092335c6628cad11ce334204bc0c10635023e001803b019900363948591001a4ee404740138f560d6a008c0031a7e004c61c400d8d261a742d385a90aee13d404780b3081610ec006809b128d00362bb808f001a004404b93ab013b16a42d3869d0d2613d42058003011a10ec64185ab002a00ec2d291f31202027410982f30f1e354a04ec69f00ce0c644ce40978d3a1a4c27a8097002a02f42b48003007618ec2d286290b4e16ac2d4888b0c0a4e549d0809301ae1cf43b9840b087632a40e78d53011a0a94480408f8aee004400693ab00664db46a940678e8e000c1e685a5109203645ad4011a67a03fc05c800d017a15a4001803b0c76169431485a70b560054008860510620cc4251844d04e60edc54293a10126035c03387e30926333c1858cb880231a74349800d0aee13d40458015017202f42b4800300760f3434f86990b4a169c2d5868b2756004418d87d1011e0844190808101260f2439e8ca918e623743b981cd000a061c3418804811f000c1e6869f06361a2c3e8801500761a4c31d86990b4e2144542807b049a0f246878cab18ea320c0c388dc802300349d5869d0d2615dc27a808b0ad21a7c2d385ab006e))) (q (q (ReplayFast.packedGroup 6 0x2ae200bc017025d00de35386b1177100961c08b2e80031c9c00086ca803f192c4a1400d8d861b3c49b40018e4e00cc2a580010aee15a400683090efe4f7427993b91f0600142628037025e1a9c012884d20da006400f862522022cda012c02522d60d94586400d801a021a008c011025d00de12b9078801b0034019c55f025d00360c6812f23be00343bf403186c6242c1af8908804b490c91092311699005e361873680272b4c00d8b0c80230bd45f44009a3d22e4a000c00112860024007c72712fd00264aa897d025e463c426906d001d000600493b90022152c2b4800100260c24058877e802704bc2bb87272772004c4d94001825e152c2b487110aee005c0008309098a157c00c801f0c4a2c3459b86f92201007e5698ac715ee2b648c785a10cbe215440f923922f6275c8f88af280332b843128b1c802f04bc9dc8015002704148f9876900250056388808680273ba43ab86e123963e02004c009004d003e1f5894c8013152c2b4812f0e4e00242bb877f0abe477c00683090032003c15786c327963f7c13285330e362b1c19d8b0c801f1314097835906e6269c8f7884d002a006c56c8ad315ee275c21c8228801b1b0c06589690c4a2592004c727025e001400485770196003c0098017055e00341d7838f0062187c55c4017800a149c1988fdf06b2016c48a80168027001406591f906fa0e941cf80770c3e29c455b920d1571003e00280cb1362267c4cc898b001e004a00cc3a5073e0afc80e4017a7964a2c162807900b9004e172811d06d6141a008c54b002e15dc00980110031004e9dc84b309ea13cc36d84290c1a01f494740118e4e005c2bb854b0dee15a41849387251e4a743e2928f020a05ec04893b90bda007c00880130ba214fc1b6886c802301f403f860d02f602442f68025002214fc0c78389071e24841b689d2804b000c1be839b0cda505c321812f1236157a00fc39f002225a40c740178a96005c00f8025004f1c9c36540258aa600040ef84c5004a1b644fc901d0d5e189c8714025898a18142598025069218340bc817708523e0c10283ca804b131430287c5061e12cc1ac839f075e0ec435b80250356009c162877f050e04bc2af91df0d8647bc988402784a207a2012c4f509e61a5c12b845c803f15a418480198bda006200bc7270006152c00b854f09661bdc012801f0692009c03f834b25a24a7430683170636042c2dc8f830bae505a013d14d09ea13cc2ed830f08b9007e013835906e60ebc1d882a7003e0b8c7c183f5053a0244162812f01961dfc2af86a700b20cec299401f83be095c18e801f03e216e4306912500fe4642013c3a5074e0e7c18d834907360bbc7c1817b053a10a404a80910c1a175c1644025825e00242f680cb0efe157c4b4862523f212ac1338a68803f0fe40f88604802f17b400b8019825e250c4be895500ae258200bc5770e4e005c00c82af25163f7c3e285b68033005c00c83731fbe25a400640198a961bdc1cf839b0a6a007a00bc0170032005c2a585350dee0e6c00fc2af25163f7c18785b70cda19f200cc527055d005e1cf8149002e032c00c875b071e063c341800c8033206c73140178bda004200ac5ff1625004e4da899b136e269402b89a0802304bc4d189b1133e015c4cc400d810a371a004c6a7123d001e2b4858680070044001800902e2001c34986310d3a11a48ec84f900e2041c00c81a70e55000e0038d430012000c01d93ab1aa200345a493b905e6005464480470f1e0ee467c40118012001c00183cd2756354400f80131192160c0084013800e004c61a8017277e002200bc0071a8600240018c710982005c22885991a75004e9f98009802601ac03780090a4a009a009c007194e02a4012800900060f3427c846923b2132c0198039010610c446480090b4e169400391d9106635440448d3b000600dc009814107a6121c4a540398006001c4198d51083600ec2d385ab029605b40b9816718e233e464480fb0492050c19481c8806f004c00185a500722512009c00908d2004a019c007004a00248ec883300be3542009cce30025009600183cd000e009445e80331a86017c260933d18e100960198037004900e61e98972806f001c00485a70b4a00cc04493691a86047c00186930d3a00dc27f84c1060e0f4c638930d179100de02f8033a756001c6a84027838e01540298051009e001c2d38d5119a634bc1d18064804b169c2d28b5b02462d7a004c009003f001c2be8d4e802f16942d38b468027001c9458016801300242c08011800e353a004c007194e350c054800d0022001c2d385a50c0a354400183cd11920efc2cd93b9002615a42d4936d003e15540048404803f001c349869f0d32169c345830907920026004807b00fe02041d880a101a2036a009c0070b4a1a4c34e84f707462f1a008c0070b4e16943028d51000600ec31c85a9227a02cc8f993870816011467c82f30f1d00362d385a50c0a001c0018d431aa231c4260805e8013001c6858ca7031205f461a4007800e0024006805500a6013c349869d0b4a169c13e84550876236446788d10bde354a006c00700d601a4036806f0a620072004c58d000e013402985770d3a1a4c13e8055009e16942d385890876236446788d1117217bc1c5400780120eec02493ab0012004c00f80750f56001c09280e0800f) (ReplayFast.packedGroup 6 0x63400386b1004a009c1ed80290fde204c268856f00364942014c6eb0e6600c441b40278dd61f943f4874110a600c2012c01109fe129c007818d000e1ac41718025004e00a41ed87e50fd21fb440a84d12122053c08080df270100a627f925101fa146c3fa87f101be4bfa013c4ff0ade48bc40a925100910096007800700220014012801b247a470c40a8359103a00bc0974025800e1fa44298621158d006e007801109fe005c1cb80070d620f6c0c3922110a621343f890f524262ba456c855b015a1e5c57b401780560042007c0110ad2002c0978817002e00442b48307001e006c58986d90aae47045178569016e460449c8e3b037e01c4705401b802215a4183800f164e12a48b68938802f003c0658007002215a418386b10d92026445988af1642474c09887ef0fe21fb49178733102a21040df81c10386490c8fe856d232e1f9c2ca87150f6a0dba008c027004a006c0c6800701961aa41ab801b031a032c01389690022001c01280170d6228bc59084a70d9e001c979920b23a2193432289df0c022cca00bc01704c6006c01380250722001c21686a8802f00445908027003606340128391009621843f88017025d009600d818d00222f4c0038b3d12fe009406540118bf200040138011000e006c0c680cb004e00a483d880d101644344328be312fe479c59e4029803606340658027000e1f545c940278e4e17e200dc5f9004e003c2fc812f0e4e00cc008877f04c22b6409787270efe006c01440358ca601541878433026d00ce2b48001061100568668014806319d48f1402fa4f604548cb402b8ad2002a007c00f025d00a60038b27009e2c72003c0070065000e003800280471534003c729000d00763628528803300e426440138f6204c40df8196801f032c4ca8099133d003659380991749000639390a90002032c04380370efe04bc312801316262f8c42f8733231e1ca459d400189660074000800f09ca0014026802280030074393854f001a42a4000803b0d9625b400c401d801a153c259801d00b600bc01d401d8a9e1c9c36580050e520bcc097800d031a42a426584fd006e1dfc01986b100261b0c8b58853109a207483686e7005206ec67193cb003a223c3039103006a0ec444f4029825e1b0c1be8393249a010a011c01d227900669dc84d2802b1bfc38086770cf2185c10b835480171cac003c041000e001401840078062005401580290e2204bc0038659037e002c91b88650e6a1d9c5a5400b871e0e2455f40078082002c00a8029000e150433f839f0046015c8244007802a04bc0148163037e001c5d2830700a615ba003c015025e00a40b181bf0e22001c00c402b80521c44097802b0031015e1c78389158500ae097802902c60c1c00a80530ade06fc01540538052488c4084015802a00a2020c12f00521b7436180530606010418380570be6252402c4057825e00a400d830300821b74569895b15b1014e0148711006e04bc01486dd06ea1c4418380110d561b0c02984a9087a0b8c35e833306361f9496d40418e2200da018c0290e221b2a015c729025e00a44a686dd12b62552014c7250efd008e1818005270e11142a0812f0e520c1c005867f090614ec1d984f902262084258401f8daa45c4295400d801a017400286ca801b017402b800507520ecc1dd81d30dd21c9447e89190c4e18dc006802301560a8c4be801f0d6600c437e884d212a502449c40238aba0754006872507521e5c374805d000a0ee40ce80290a9a08cc0208934801b017400286e9123206740ea81d103a6003436c83a911fa1c942ae87970dd207541dd81d3005600a4011854707c61d640ca400d8db2157437a84af00be060c030800c80bf1b642ae84b3087d01760d183b9076606740ea81d1277e0c6c34b848c806b0c9c0a8803480b7000489e4057800a24aa029c6ef0d7501060208fc900823bdc194901480a31024711400f801e1ca44be8051215204bc4aa801f0d861aac244894c80a3259c394897d12aa013e0f0812e803b15dc2c685910b1200ea004c01d001100ee00e803a80030074000404d803a018a022c01d0601008e00e850080430074266400383be000c2a3401d803a1c9402f401d804221bc46a88ff1182007448186cd22b6217c4538733116a4bc41748365070616fa00ec04d00a6017400e88c1009e011402d8877004201441c2805711da229c7e5832d04363d641cc8884803b017c1a9806900d601b42ad806f00390086011802100be0fbc0c1405f825e240c453801b11690176034806f094215a4437806900460084037835303060c24854849c80af235402b88c080b7008c010818d02f50166851871280af0fcc476400983be0fd400440558ca6433a025c6670e5d01263f483da808f061c3fa4045868e37da018c3690061010e299812e807f1ac4220891c807700042cd403180620c4201cc7f3015900de00c812e80031ca400040179c36032a001c0030891003600192ac8013000c351400180020024006853d12cd00363938009001a260c4ac89810d86127c4a7400d801225544bf800d235d002639380010a7a002400b8be68013005c004803910be111c01b40398abe2e5458186cf25d900de8f4921316e1005e00480010a7a005c00840099826000429e8be9000200dc01c884d21ea002201cc4bd21a2479450787dd0602)) (q (ReplayFast.packedGroup 4 0xc5d58001173e002458e83810d52004c8f34001801a0024000800b000e477c0018b1d0aae1b648e08a3b06fe098c3e48954801b000c5d2400995c2000e0088569001e04bc1838007031a1ac400186fb0a06120440988430ada037c00486c9007a11fc2fe834f0672107c00688bf11764462006c6fb102615b406f84a90d621bac83d803f261e201c40586131072215c17580470dfd002600c8ae30022005c007812f000e000c2818569060e1bec409856d01be210c2dd800905e62b6445288a115ee00fc24586c5003a05544de85fc8013003c00b85bb002204bc00380030df6210c2b4830715b22bdc52e803f0b421b1400e82f70679000e0048ae900322b8c49a800f002e0e5c16186e9000e00442b480052366000c5638a2724420b8c35f40098032005c0078397025e004437a8569013200342ad8b210f2e1b6437488fd058612cc59b8a2f127218d40bc817700461d240028b3303be0024022802107ba00d2006c00d025d006600b800f072e04bc00380110ad2132c01284f90036006400684ff094e1ac437586fb08fe1fbc26883270646345400f4019802e003c1cb812f0036026426580110ad213e427f80070d621bac2ad8b130f2e411c59b861d0656006200dc00f004a006c17980050d510096363812e8037004427f84a7001e) (q (ReplayFast.packedGroup 1 0xc0008727006d00060018009133e2eac000802d09f22e7c5d2812f006e156c5b6819916960e5c3cb86a91762001415d905903be01445d74009800e) (ReplayFast.packedGroup 0 0x1800700022db458e895508820d9400a852c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30132 : (runProg 6 (evenMask 217) (s30132,get4 s30132 0) p30132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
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
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h56 h64 h77 h78 h91 h93 h96 h103 h106 h120 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30132 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3732,(R Z7674 u46 46),(R u1 Z5 1)⟩,⟨Z895,Z5177,Z895,Z895⟩,⟨Z1805,(R (R (R Z5857 u56 56) u120 120) u124 124),Z1805,Z1805⟩,⟨Z2695,Z6937,Z2695,Z2695⟩⟩,⟨⟨(R u68 Z173 68),(R Z4199 u93 93),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1103,(R Z5372 u103 103),Z1103,Z1103⟩,⟨(R Z2001 u47 47),Z6202,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2926 57),Z7118,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4718 u56 56) u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1310,(R (R (R Z5505 u56 56) u91 91) u120 120),Z1310,Z1310⟩,⟨Z2245,Z6538,Z2245,Z2245⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7279 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R u77 Z649 77) u78 78) u93 93),(R (R Z4901 u78 78) u124 124),(R (R (R u77 Z649 77) u78 78) u93 93),(R (R (R u77 Z649 77) u78 78) u93 93)⟩,⟨Z1565,(R Z5724 u103 103),Z1565,Z1565⟩,⟨(R u128 Z2488 128),Z6762,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3498,(R Z7480 u47 47),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3784,Z7736,(R u65 Z24 65)⟩,⟨Z941,Z5207,Z941,Z941⟩,⟨(R u4 Z1838 4),Z5970,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2732 53),Z6985,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z250,(R (R (R Z4353 u56 56) u91 91) u120 120),Z250,Z250⟩,⟨Z1125,Z5398,Z1125,Z1125⟩,⟨(R (R Z2081 u103 103) u120 120),Z6329,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u121 Z2944 121),(R Z7142 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z462,(R (R Z4785 u78 78) u93 93),Z462,Z462⟩,⟨Z1340,(R (R (R Z5555 u56 56) u93 93) u120 120),Z1340,Z1340⟩,⟨(R (R Z2292 u106 106) u124 124),Z6606,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u128 Z3247 128),Z7413,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u77 Z734 77),(R Z5020 u106 106),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R u96 Z1637 96),(R (R Z5758 u106 106) u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6819,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3581,Z7525,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3858,(R Z7784 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z5294 u56 56) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1885 53),Z6046,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2752 117),Z7042,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z321,(R (R (R Z4540 u56 56) u103 103) u120 120),Z321,Z321⟩,⟨Z1172,(R (R (R Z5420 u91 91) u93 93) u103 103),Z1172,Z1172⟩,⟨Z2151,Z6394,Z2151,Z2151⟩,⟨Z2999,Z7193,Z2999,Z2999⟩⟩,⟨⟨(R Z540 u91 91),(R Z4844 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1415 u32 32),(R Z5586 u93 93),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2382,(R Z6673 u46 46),Z2382,Z2382⟩,⟨Z3357,Z7438,Z3357,Z3357⟩⟩,⟨⟨Z765,(R Z5073 u91 91),Z765,Z765⟩,⟨(R u1 Z1666 1),Z5795,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2606,Z6846,Z2606,Z2606⟩,⟨Z3633,Z7591,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3883,(R (R Z7837 u46 46) u47 47),(R u4 Z155 4)⟩,⟨(R u53 Z1032 53),(R Z5326 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1959,Z6122,Z1959,Z1959⟩,⟨(R u53 Z2818 53),(R Z7078 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4657 u56 56) u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1231 u120 120),(R (R (R (R Z5469 u56 56) u91 91) u106 106) u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2223,Z6470,Z2223,Z2223⟩,⟨Z3072,Z7232,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4872 u56 56) u78 78) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1508,(R (R (R Z5702 u56 56) u120 120) u124 124),Z1508,Z1508⟩,⟨(R Z2449 u103 103),(R Z6727 u46 46),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3424,Z7459,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5112 u93 93) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1760 u106 106),Z5827,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2658,Z6891,Z2658,Z2658⟩,⟨Z3692,Z7645,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3738,(R Z7679 u47 47),(R u1 Z9 1)⟩,⟨Z903,Z5186,Z903,Z903⟩,⟨(R Z1816 u103 103),(R (R Z5864 u56 56) u120 120),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2715 u120 120),(R Z6942 u46 46),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u65 Z202 65),Z4250,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1110,(R (R Z5379 u106 106) u124 124),Z1110,Z1110⟩,⟨Z2034,(R Z6218 u46 46),Z2034,Z2034⟩,⟨(R u121 Z2931 121),(R Z7125 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4752 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1325,(R Z5523 u93 93),Z1325,Z1325⟩,⟨Z2254,Z6550,Z2254,Z2254⟩,⟨(R u128 Z3198 128),(R Z7290 u47 47),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z666,Z4936,Z666,Z666⟩,⟨Z1569,(R (R (R Z5739 u56 56) u103 103) u120 120),Z1569,Z1569⟩,⟨(R u128 Z2492 128),Z6784,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3505,(R Z7486 u47 47),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,Z7754,(R u65 Z29 65)⟩,⟨Z956,(R (R Z5219 u91 91) u124 124),Z956,Z956⟩,⟨(R u68 Z1854 68),Z5986,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2738 117),(R Z7005 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4361 u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1129,(R (R Z5404 u56 56) u120 120),Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R Z6338 u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2948 57),(R Z7154 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4794 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1349,(R Z5564 u93 93),Z1349,Z1349⟩,⟨(R (R Z2316 u46 46) u47 47),Z6622,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7421,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨Z740,Z5045,Z740,Z740⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5769 u106 106),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6826 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3589,Z7533,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3866,(R (R Z7791 u46 46) u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z990 4),Z5305,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1914 117),Z6062,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2760 53),(R Z7049 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z332 u103 103),(R (R (R Z4574 u56 56) u106 106) u120 120),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1178,(R (R (R Z5428 u91 91) u93 93) u124 124),Z1178,Z1178⟩,⟨(R Z2162 u46 46),Z6414,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3003 57),(R Z7198 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4852 u78 78) u103 103),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u96 Z1431 96),(R Z5667 u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2398 u78 78),(R Z6679 u47 47),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3376,Z7444,Z3376,Z3376⟩⟩,⟨⟨(R Z779 u32 32),Z5079,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1700 65),(R Z5804 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,Z6854,Z2610,Z2610⟩,⟨Z3641,(R Z7601 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3987 u78 78),(R Z7846 u47 47),(R u68 Z160 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z5336 u56 56) u93 93) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1966,Z6138,Z1966,Z1966⟩,⟨(R u53 Z2822 53),Z7087,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4691,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1248 57),(R (R (R Z5484 u56 56) u91 91) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2230,Z6486,Z2230,Z2230⟩,⟨(R Z3078 u64 64),(R Z7245 u47 47),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4882 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1518,(R (R Z5709 u103 103) u106 106),Z1518,Z1518⟩,⟨Z2454,Z6736,Z2454,Z2454⟩,⟨Z3430,(R Z7465 u47 47),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5134 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1764 u106 106),(R (R Z5834 u56 56) u120 120),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2663,Z6896,Z2663,Z2663⟩,⟨Z3710,(R Z7649 u47 47),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3758,(R Z7694 u47 47),(R u1 Z13 1)⟩,⟨Z914,(R Z5190 u124 124),Z914,Z914⟩,⟨(R u4 Z1825 4),(R (R (R Z5870 u56 56) u120 120) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),Z6960,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R Z4269 u103 103),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1116,(R Z5387 u124 124),Z1116,Z1116⟩,⟨(R Z2055 u56 56),Z6298,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2935 121),Z7131,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z4765 u78 78) u124 124),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1330,(R (R Z5534 u93 93) u103 103),Z1330,Z1330⟩,⟨Z2266,Z6570,Z2266,Z2266⟩,⟨Z3211,Z7401,Z3211,Z3211⟩⟩,⟨⟨Z711,(R (R (R Z4962 u56 56) u91 91) u120 120),Z711,Z711⟩,⟨Z1573,(R (R (R Z5748 u56 56) u103 103) u120 120),Z1573,Z1573⟩,⟨(R u128 Z2496 128),Z6791,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3546,Z7506,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R Z7759 u46 46),(R u65 Z33 65)⟩,⟨(R Z968 u91 91),(R (R Z5232 u93 93) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1862 68),Z6006,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2742 117),(R Z7018 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R (R Z4406 u56 56) u93 93) u120 120),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1136,Z5410,Z1136,Z1136⟩,⟨(R u57 Z2099 57),Z6358,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2952 57),(R Z7164 u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z512,(R Z4798 u78 78),Z512,Z512⟩,⟨Z1367,(R Z5571 u93 93),Z1367,Z1367⟩,⟨(R u77 Z2325 77),(R Z6642 u47 47),(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨Z3325,Z7426,Z3325,Z3325⟩⟩,⟨⟨(R u77 Z745 77),(R (R Z5052 u56 56) u120 120),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R (R Z5779 u56 56) u106 106) u120 120),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2580,(R Z6835 u46 46),Z2580,Z2580⟩,⟨Z3595,Z7568,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3875,Z7803,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z5309 u56 56) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,Z6082,Z1937,Z1937⟩,⟨(R u117 Z2784 117),Z7069,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4604,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1203 u32 32),(R Z5447 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2212 u47 47),Z6430,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3013 57),Z7217,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4859 u78 78) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1470 u13 13),(R (R Z5676 u56 56) u120 120),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2430,(R Z6694 u46 46),Z2430,Z2430⟩,⟨Z3388,(R Z7449 u46 46),Z3388,Z3388⟩⟩,⟨⟨(R u96 Z790 96),Z5087,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1726,(R (R Z5812 u56 56) u120 120),Z1726,Z1726⟩,⟨Z2634,Z6869,Z2634,Z2634⟩,⟨Z3649,(R Z7623 u46 46),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4039 u78 78) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1065 117),(R (R Z5359 u56 56) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1971,(R Z6154 u46 46),Z1971,Z1971⟩,⟨(R (R Z2857 u103 103) u120 120),Z7098,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4709 u56 56) u120 120) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z5494 u91 91),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2236,Z6506,Z2236,Z2236⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7254 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4890 u56 56) u78 78) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1526 u32 32),(R (R Z5715 u103 103) u106 106),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6740,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3470,(R Z7470 u46 46),Z3470,Z3470⟩⟩,⟨⟨Z871,(R (R (R Z5153 u56 56) u106 106) u120 120),Z871,Z871⟩,⟨Z1776,(R (R (R Z5847 u56 56) u120 120) u124 124),Z1776,Z1776⟩,⟨Z2669,Z6910,Z2669,Z2669⟩,⟨Z3719,Z7660,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R Z7720 u47 47),(R u1 Z17 1)⟩,⟨Z926,(R Z5194 u93 93),Z926,Z926⟩,⟨(R u4 Z1833 4),Z5923,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2726 53),(R Z6967 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z228,(R (R Z4299 u56 56) u120 120),Z228,Z228⟩,⟨Z1121,Z5391,Z1121,Z1121⟩,⟨(R (R Z2077 u103 103) u120 120),Z6314,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u121 Z2939 121),Z7135,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z452,(R (R (R Z4780 u56 56) u78 78) u120 120),Z452,Z452⟩,⟨Z1336,(R (R Z5542 u93 93) u106 106),Z1336,Z1336⟩,⟨Z2275,(R Z6585 u46 46),Z2275,Z2275⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7408 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z729 u13 13) u47 47),(R (R Z4998 u56 56) u120 120),(R (R Z729 u13 13) u47 47),(R (R Z729 u13 13) u47 47)⟩,⟨Z1599,(R Z5754 u106 106),Z1599,Z1599⟩,⟨(R u128 Z2500 128),(R Z6803 u47 47),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3563,Z7516,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3837,(R Z7764 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),(R (R (R Z5264 u56 56) u103 103) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),Z6022,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2747 117),Z7025,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z302,(R Z4520 u103 103),Z302,Z302⟩,⟨Z1160,(R (R Z5414 u56 56) u120 120),Z1160,Z1160⟩,⟨(R u121 Z2126 121),Z6378,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2977 121),Z7189,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z518,(R (R (R (R Z4822 u56 56) u78 78) u93 93) u120 120),Z518,Z518⟩,⟨Z1403,(R (R (R (R Z5581 u56 56) u93 93) u120 120) u124 124),Z1403,Z1403⟩,⟨(R u77 Z2336 77),(R Z6657 u46 46),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3351,(R Z7431 u47 47),Z3351,Z3351⟩⟩,⟨⟨Z750,(R Z5058 u91 91),Z750,Z750⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5787 u106 106) u124 124),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2599,Z6842,Z2599,Z2599⟩,⟨Z3603,Z7582,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3879,(R Z7824 u47 47),(R u4 Z145 4)⟩,⟨(R u68 Z1013 68),(R (R Z5316 u91 91) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1950 u46 46),Z6102,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2788 117),Z7073,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4612 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1210 96),(R (R (R (R Z5460 u56 56) u91 91) u103 103) u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2217,Z6450,Z2217,Z2217⟩,⟨(R u121 Z3037 121),(R Z7223 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4866 u78 78) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1500,Z5692,Z1500,Z1500⟩,⟨Z2440,Z6719,Z2440,Z2440⟩,⟨Z3417,Z7454,Z3417,Z3417⟩⟩,⟨⟨(R Z806 u78 78),(R Z5101 u91 91),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1736,Z5821,Z1736,Z1736⟩,⟨Z2646,(R Z6879 u46 46),Z2646,Z2646⟩,⟨Z3677,(R Z7640 u47 47),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4127,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1090,(R Z5364 u103 103),Z1090,Z1090⟩,⟨Z1975,Z6182,Z1975,Z1975⟩,⟨(R u57 Z2918 57),Z7109,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z387,(R (R Z4713 u56 56) u120 120),Z387,Z387⟩,⟨Z1299,(R (R Z5500 u91 91) u124 124),Z1299,Z1299⟩,⟨Z2240,(R Z6518 u46 46),Z2240,Z2240⟩,⟨Z3158,(R Z7262 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R u77 Z640 77),(R Z4897 u78 78),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨Z1544,(R Z5719 u103 103),Z1544,Z1544⟩,⟨Z2484,Z6752,Z2484,Z2484⟩,⟨Z3489,(R Z7475 u46 46),Z3489,Z3489⟩⟩,⟨⟨Z887,Z5165,Z887,Z887⟩,⟨Z1789,(R (R Z5853 u56 56) u120 120),Z1789,Z1789⟩,⟨Z2681,Z6933,Z2681,Z2681⟩,⟨Z3726,Z7667,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,(R Z7675 u47 47),(R u1 Z6 1)⟩,⟨Z897,(R (R Z5179 u56 56) u120 120),Z897,Z897⟩,⟨(R Z1813 u103 103),(R (R Z5858 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2696,Z6939,Z2696,Z2696⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4238 u56 56) u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1105,(R Z5375 u106 106),Z1105,Z1105⟩,⟨(R Z2003 u47 47),Z6206,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2927 57),Z7122,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4720 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1311,(R (R Z5506 u91 91) u124 124),Z1311,Z1311⟩,⟨Z2246,Z6542,Z2246,Z2246⟩,⟨(R Z3183 u46 46),(R Z7280 u47 47),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R (R u77 Z650 77) u78 78) u93 93),(R Z4903 u78 78),(R (R (R u77 Z650 77) u78 78) u93 93),(R (R (R u77 Z650 77) u78 78) u93 93)⟩,⟨Z1566,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1566,Z1566⟩,⟨Z2489,Z6781,Z2489,Z2489⟩,⟨Z3500,Z7481,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3787,(R Z7737 u46 46),(R u65 Z25 65)⟩,⟨Z942,(R (R Z5212 u91 91) u106 106),Z942,Z942⟩,⟨(R u68 Z1848 68),Z5974,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),(R Z6989 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z254,(R (R (R Z4354 u56 56) u91 91) u120 120),Z254,Z254⟩,⟨Z1126,(R (R Z5399 u56 56) u120 120),Z1126,Z1126⟩,⟨(R Z2082 u120 120),Z6330,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2945 121),Z7143,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z464,(R (R Z4789 u78 78) u106 106),Z464,Z464⟩,⟨Z1344,(R Z5558 u93 93),Z1344,Z1344⟩,⟨(R Z2293 u124 124),Z6610,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3263,Z7414,Z3263,Z3263⟩⟩,⟨⟨(R u77 Z735 77),(R (R Z5025 u56 56) u120 120),(R u77 Z735 77),(R u77 Z735 77)⟩,⟨(R u96 Z1638 96),(R Z5760 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6820,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3583,Z7526,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3859,Z7785,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z5299 u56 56) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),Z6050,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2753,Z7043,Z2753,Z2753⟩⟩,⟨⟨Z328,(R Z4561 u106 106),Z328,Z328⟩,⟨Z1174,(R (R (R Z5421 u91 91) u93 93) u106 106),Z1174,Z1174⟩,⟨(R Z2157 u46 46),Z6402,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3000 57),Z7194,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z541,(R (R (R Z4845 u56 56) u78 78) u120 120),Z541,Z541⟩,⟨Z1418,(R (R (R Z5659 u56 56) u103 103) u120 120),Z1418,Z1418⟩,⟨Z2388,(R Z6674 u46 46),Z2388,Z2388⟩,⟨Z3359,Z7439,Z3359,Z3359⟩⟩,⟨⟨Z767,(R Z5074 u93 93),Z767,Z767⟩,⟨(R u65 Z1689 65),(R (R Z5798 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,Z6850,Z2607,Z2607⟩,⟨Z3635,Z7592,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3884,(R Z7838 u46 46),(R u4 Z156 4)⟩,⟨(R u53 Z1038 53),(R (R Z5329 u93 93) u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1961,Z6126,Z1961,Z1961⟩,⟨(R u53 Z2819 53),(R Z7079 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4659 u56 56) u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1235,(R (R (R Z5477 u56 56) u91 91) u120 120),Z1235,Z1235⟩,⟨Z2224,Z6474,Z2224,Z2224⟩,⟨(R Z3073 u64 64),Z7238,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4875 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1509,(R (R Z5703 u56 56) u120 120),Z1509,Z1509⟩,⟨Z2450,Z6731,Z2450,Z2450⟩,⟨Z3425,Z7461,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z840 65),(R Z5113 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,(R (R Z5828 u56 56) u120 120),Z1761,Z1761⟩,⟨Z2659,Z6892,Z2659,Z2659⟩,⟨Z3696,Z7646,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3739,Z7688,(R u1 Z10 1)⟩,⟨Z908,(R (R (R Z5187 u56 56) u120 120) u124 124),Z908,Z908⟩,⟨(R Z1817 u103 103),(R (R Z5865 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2716 u124 124),(R Z6943 u47 47),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z4251,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1113,(R Z5380 u106 106),Z1113,Z1113⟩,⟨Z2035,(R Z6222 u47 47),Z2035,Z2035⟩,⟨(R u121 Z2932 121),Z7126,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z4754 u78 78) u93 93),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1327,(R Z5525 u93 93),Z1327,Z1327⟩,⟨Z2256,(R Z6554 u46 46),Z2256,Z2256⟩,⟨(R u128 Z3199 128),Z7398,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z669,(R (R Z4948 u56 56) u120 120),Z669,Z669⟩,⟨Z1570,(R Z5742 u103 103),Z1570,Z1570⟩,⟨Z2493,Z6787,Z2493,Z2493⟩,⟨Z3531,Z7499,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,(R Z7755 u46 46),(R u65 Z30 65)⟩,⟨(R Z964 u91 91),(R Z5221 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1857 68),Z5990,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2739 117),(R Z7006 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4368 u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1130,(R Z5405 u124 124),Z1130,Z1130⟩,⟨(R u57 Z2091 57),Z6342,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2949 57),(R Z7159 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z4795 u56 56) u78 78) u120 120),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1352,(R Z5565 u93 93),Z1352,Z1352⟩,⟨(R (R (R Z2318 u13 13) u46 46) u47 47),Z6630,(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47)⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),Z7423,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨(R u77 Z742 77),Z5046,(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u96 Z1643 96),(R (R (R Z5770 u56 56) u106 106) u120 120),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6829,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3591,(R Z7553 u46 46),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3868,Z7797,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),Z5306,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1917 117),Z6070,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2761 53),(R Z7050 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z333 u103 103),(R (R (R Z4575 u56 56) u106 106) u120 120),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1179,(R (R Z5429 u91 91) u93 93),Z1179,Z1179⟩,⟨Z2189,Z6418,Z2189,Z2189⟩,⟨(R u57 Z3010 57),(R Z7199 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z546,(R (R Z4853 u78 78) u103 103),Z546,Z546⟩,⟨(R u96 Z1432 96),(R (R (R Z5668 u56 56) u106 106) u120 120),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6682,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3378,Z7445,Z3378,Z3378⟩⟩,⟨⟨Z780,(R (R Z5084 u56 56) u120 120),Z780,Z780⟩,⟨Z1706,(R (R Z5807 u56 56) u120 120),Z1706,Z1706⟩,⟨Z2611,Z6863,Z2611,Z2611⟩,⟨Z3642,(R Z7615 u47 47),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4023 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1056 117),(R Z5338 u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1967,Z6142,Z1967,Z1967⟩,⟨(R u117 Z2843 117),Z7089,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4693 u56 56) u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1251 57),(R (R (R Z5490 u56 56) u91 91) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2232,Z6494,Z2232,Z2232⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7248,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4885 u56 56) u78 78) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1519,(R (R Z5710 u103 103) u106 106),Z1519,Z1519⟩,⟨Z2472,Z6737,Z2472,Z2472⟩,⟨Z3462,Z7466,Z3462,Z3462⟩⟩,⟨⟨(R u65 Z854 65),(R Z5135 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R Z5835 u124 124),Z1765,Z1765⟩,⟨Z2665,(R Z6897 u46 46),Z2665,Z2665⟩,⟨Z3713,Z7650,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3759,Z7699,(R u1 Z14 1)⟩,⟨Z915,(R Z5191 u124 124),Z915,Z915⟩,⟨(R u4 Z1827 4),(R (R Z5871 u56 56) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2722 53),Z6961,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4271 u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1118,Z5388,Z1118,Z1118⟩,⟨(R Z2056 u56 56),Z6302,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2936 121),Z7132,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4766 u78 78),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1331,(R (R (R (R Z5538 u56 56) u93 93) u103 103) u120 120),Z1331,Z1331⟩,⟨Z2267,Z6578,Z2267,Z2267⟩,⟨(R (R Z3232 u47 47) u64 64),Z7402,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z713,(R (R Z4968 u93 93) u103 103),Z713,Z713⟩,⟨(R u96 Z1587 96),(R (R (R Z5749 u56 56) u103 103) u120 120),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u128 Z2497 128),Z6795,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3547,(R Z7508 u46 46),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R Z7760 u47 47),(R u65 Z34 65)⟩,⟨(R Z969 u91 91),(R Z5233 u93 93),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1863 68),Z6010,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2743 117),Z7020,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z289,(R (R (R Z4407 u56 56) u93 93) u120 120),Z289,Z289⟩,⟨Z1137,Z5411,Z1137,Z1137⟩,⟨(R u121 Z2121 121),Z6362,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2953 57),(R (R Z7167 u46 46) u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z514,(R (R Z4806 u78 78) u91 91),Z514,Z514⟩,⟨Z1394,(R (R (R Z5573 u56 56) u93 93) u120 120),Z1394,Z1394⟩,⟨(R u77 Z2328 77),Z6646,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3331,Z7428,Z3331,Z3331⟩⟩,⟨⟨(R u77 Z746 77),(R (R Z5053 u56 56) u120 120),(R u77 Z746 77),(R u77 Z746 77)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R (R (R Z5783 u56 56) u106 106) u120 120) u124 124),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2581,(R Z6836 u47 47),Z2581,Z2581⟩,⟨Z3596,(R Z7574 u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3876,Z7806,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5311 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1945 u46 46),(R Z6086 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2785 117),Z7070,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4606 u56 56) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1205 u56 56),(R (R (R Z5450 u56 56) u91 91) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2213,(R Z6434 u46 46),Z2213,Z2213⟩,⟨(R u57 Z3014 57),Z7220,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4861 u78 78) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1471 u13 13),(R (R Z5683 u56 56) u120 120),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2431,(R Z6702 u47 47),Z2431,Z2431⟩,⟨Z3412,(R Z7450 u47 47),Z3412,Z3412⟩⟩,⟨⟨(R u96 Z792 96),(R (R Z5088 u91 91) u93 93),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1729,(R (R Z5813 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2635,(R Z6870 u46 46),Z2635,Z2635⟩,⟨Z3651,Z7633,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4047 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1076,(R Z5360 u124 124),Z1076,Z1076⟩,⟨Z1972,(R Z6158 u47 47),Z1972,Z1972⟩,⟨(R u57 Z2914 57),Z7101,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4710 u56 56) u120 120) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1288,(R (R (R Z5495 u56 56) u91 91) u120 120),Z1288,Z1288⟩,⟨Z2237,Z6510,Z2237,Z2237⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7259,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4891 u78 78) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1537 96),(R (R Z5716 u103 103) u106 106),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6744 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3471,(R Z7471 u47 47),Z3471,Z3471⟩⟩,⟨⟨Z879,(R (R Z5161 u56 56) u120 120),Z879,Z879⟩,⟨Z1782,(R (R Z5848 u56 56) u120 120),Z1782,Z1782⟩,⟨Z2670,Z6911,Z2670,Z2670⟩,⟨Z3721,Z7661,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,(R Z7728 u46 46),(R u1 Z18 1)⟩,⟨Z935,Z5201,Z935,Z935⟩,⟨(R u4 Z1834 4),Z5954,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2728 53),Z6972,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z242,Z4309,Z242,Z242⟩,⟨Z1122,(R (R Z5393 u56 56) u120 120),Z1122,Z1122⟩,⟨(R Z2078 u103 103),Z6318,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2940 121),Z7139,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z453,(R Z4782 u78 78),Z453,Z453⟩,⟨Z1337,(R (R Z5544 u93 93) u106 106),Z1337,Z1337⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6589 u47 47),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3237 u47 47),Z7409,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R Z731 u13 13) u47 47),Z5001,(R (R Z731 u13 13) u47 47),(R (R Z731 u13 13) u47 47)⟩,⟨(R (R Z1605 u91 91) u93 93),(R Z5755 u106 106),(R (R Z1605 u91 91) u93 93),(R (R Z1605 u91 91) u93 93)⟩,⟨Z2502,Z6807,Z2502,Z2502⟩,⟨Z3564,(R Z7518 u46 46),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3840,Z7770,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),(R (R (R Z5273 u56 56) u106 106) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1877 53),Z6030,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2748 117),(R Z7028 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z303,(R (R (R Z4537 u56 56) u103 103) u120 120),Z303,Z303⟩,⟨Z1161,(R Z5416 u124 124),Z1161,Z1161⟩,⟨Z2138,Z6382,Z2138,Z2138⟩,⟨(R u121 Z2979 121),Z7190,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z523,(R (R Z4824 u78 78) u93 93),Z523,Z523⟩,⟨Z1404,(R (R (R Z5582 u56 56) u93 93) u120 120),Z1404,Z1404⟩,⟨Z2342,(R Z6658 u46 46),Z2342,Z2342⟩,⟨Z3352,Z7432,Z3352,Z3352⟩⟩,⟨⟨Z756,(R Z5059 u93 93),Z756,Z756⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5788 u106 106),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2600,Z6843,Z2600,Z2600⟩,⟨Z3613,(R Z7584 u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3880,(R Z7833 u46 46),(R u4 Z152 4)⟩,⟨(R u68 Z1015 68),(R (R Z5317 u91 91) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1954,Z6110,Z1954,Z1954⟩,⟨(R u117 Z2789 117),Z7075,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4634 u56 56) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1213 96),(R (R Z5464 u91 91) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2220,Z6454,Z2220,Z2220⟩,⟨(R u121 Z3039 121),Z7225,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4869 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1505,(R (R Z5694 u56 56) u120 120),Z1505,Z1505⟩,⟨Z2443,Z6720,Z2443,Z2443⟩,⟨Z3418,Z7455,Z3418,Z3418⟩⟩,⟨⟨Z811,(R (R Z5105 u93 93) u106 106),Z811,Z811⟩,⟨Z1738,Z5822,Z1738,Z1738⟩,⟨Z2647,Z6886,Z2647,Z2647⟩,⟨Z3684,Z7641,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4175 u56 56) u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1093,(R (R (R Z5369 u56 56) u103 103) u120 120),Z1093,Z1093⟩,⟨Z1976,Z6190,Z1976,Z1976⟩,⟨(R u57 Z2920 57),Z7112,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4714 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1300,(R Z5502 u91 91),Z1300,Z1300⟩,⟨Z2241,(R Z6522 u47 47),Z2241,Z2241⟩,⟨(R (R Z3179 u46 46) u64 64),Z7266,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R u77 Z646 77) u78 78) u93 93),(R (R (R (R Z4898 u56 56) u78 78) u120 120) u124 124),(R (R (R u77 Z646 77) u78 78) u93 93),(R (R (R u77 Z646 77) u78 78) u93 93)⟩,⟨(R (R Z1551 u78 78) u93 93),(R Z5720 u103 103),(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,⟨Z2485,Z6753,Z2485,Z2485⟩,⟨Z3491,(R Z7476 u47 47),Z3491,Z3491⟩⟩,⟨⟨Z888,(R (R Z5168 u56 56) u120 120),Z888,Z888⟩,⟨Z1790,(R Z5854 u124 124),Z1790,Z1790⟩,⟨(R Z2689 u56 56),Z6934,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3727,(R Z7669 u46 46),Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,Z7676,(R u1 Z7 1)⟩,⟨Z899,Z5182,Z899,Z899⟩,⟨(R Z1814 u103 103),(R (R Z5859 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6940,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨Z175,(R (R Z4240 u56 56) u120 120),Z175,Z175⟩,⟨Z1107,(R Z5376 u106 106),Z1107,Z1107⟩,⟨Z2030,Z6210,Z2030,Z2030⟩,⟨(R u57 Z2929 57),Z7123,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R (R Z4747 u56 56) u78 78) u120 120),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1313,(R (R Z5507 u91 91) u124 124),Z1313,Z1313⟩,⟨Z2248,Z6546,Z2248,Z2248⟩,⟨(R u128 Z3196 128),(R Z7284 u47 47),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z663,Z4920,Z663,Z663⟩,⟨Z1567,(R (R Z5729 u103 103) u124 124),Z1567,Z1567⟩,⟨(R u128 Z2490 128),Z6782,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3501,(R (R Z7483 u46 46) u47 47),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3789,(R Z7738 u47 47),(R u65 Z26 65)⟩,⟨Z947,(R Z5215 u91 91),Z947,Z947⟩,⟨(R u68 Z1851 68),Z5978,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2736 53),Z6995,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z264,(R (R (R Z4355 u56 56) u91 91) u120 120),Z264,Z264⟩,⟨Z1127,(R Z5400 u124 124),Z1127,Z1127⟩,⟨Z2083,(R Z6333 u46 46),Z2083,Z2083⟩,⟨Z2946,Z7146,Z2946,Z2946⟩⟩,⟨⟨Z466,(R Z4790 u78 78),Z466,Z466⟩,⟨Z1346,(R Z5559 u93 93),Z1346,Z1346⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6614 u46 46),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7419 u46 46),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z736,Z5028,Z736,Z736⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R (R Z5764 u56 56) u106 106) u120 120),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6823,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3585,(R Z7527 u46 46),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3860,(R Z7787 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z987 4),Z5302,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1905 117),Z6054,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2758 53),Z7047,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4563 u106 106),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1176,(R (R Z5424 u91 91) u93 93),Z1176,Z1176⟩,⟨(R Z2159 u46 46),Z6406,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3001 57),Z7196,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4846 u78 78) u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1419 u32 32),(R Z5665 u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6677 u47 47),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3373,(R Z7440 u46 46),Z3373,Z3373⟩⟩,⟨⟨Z771,Z5076,Z771,Z771⟩,⟨(R u65 Z1692 65),Z5802,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2608,(R Z6852 u46 46),Z2608,Z2608⟩,⟨Z3637,(R Z7594 u47 47),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3885,(R (R Z7843 u46 46) u47 47),(R u4 Z157 4)⟩,⟨(R u53 Z1041 53),(R (R Z5330 u93 93) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1963,Z6130,Z1963,Z1963⟩,⟨(R u53 Z2820 53),Z7080,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4676,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1239 57),(R (R Z5478 u91 91) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2225,(R Z6478 u46 46),Z2225,Z2225⟩,⟨(R Z3074 u64 64),Z7242,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4876 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1510,(R (R Z5704 u56 56) u120 120),Z1510,Z1510⟩,⟨(R Z2451 u103 103),Z6733,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3427,Z7462,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z843 65),(R Z5114 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u106 106),(R (R (R Z5832 u56 56) u120 120) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2660,Z6894,Z2660,Z2660⟩,⟨Z3707,Z7647,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3741,Z7691,(R u1 Z11 1)⟩,⟨Z911,(R (R Z5188 u56 56) u120 120),Z911,Z911⟩,⟨Z1818,Z5868,Z1818,Z1818⟩,⟨(R (R Z2717 u120 120) u124 124),Z6946,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z207 65),Z4252,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1114,(R Z5381 u106 106),Z1114,Z1114⟩,⟨Z2039,Z6226,Z2039,Z2039⟩,⟨(R u121 Z2933 121),Z7128,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4760 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,(R (R (R Z5528 u56 56) u93 93) u120 120),Z1328,Z1328⟩,⟨Z2259,(R Z6558 u47 47),Z2259,Z2259⟩,⟨(R u128 Z3200 128),Z7399,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z705,Z4950,Z705,Z705⟩,⟨Z1571,(R (R (R Z5743 u56 56) u103 103) u120 120),Z1571,Z1571⟩,⟨(R u128 Z2494 128),(R Z6789 u46 46),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3540,Z7501,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,(R Z7756 u47 47),(R u65 Z31 65)⟩,⟨Z966,(R (R Z5224 u93 93) u103 103),Z966,Z966⟩,⟨(R u68 Z1859 68),Z5998,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2740 117),Z7009,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z277,(R (R Z4379 u93 93) u103 103),Z277,Z277⟩,⟨Z1134,Z5407,Z1134,Z1134⟩,⟨(R u57 Z2093 57),Z6350,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2950 57),(R Z7160 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4796 u78 78) u124 124),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1358,(R (R (R Z5568 u56 56) u93 93) u120 120),Z1358,Z1358⟩,⟨(R (R (R Z2319 u13 13) u46 46) u47 47),Z6634,(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47)⟩,⟨Z3317,Z7424,Z3317,Z3317⟩⟩,⟨⟨(R u77 Z743 77),(R (R Z5047 u56 56) u120 120),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R u96 Z1644 96),(R Z5773 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2560,Z6830,Z2560,Z2560⟩,⟨Z3593,(R Z7562 u46 46),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3873,(R Z7799 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z5307 u56 56) u120 120) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1924,Z6074,Z1924,Z1924⟩,⟨(R u53 Z2762 53),Z7051,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z334,(R (R (R Z4576 u56 56) u106 106) u120 120),Z334,Z334⟩,⟨Z1180,(R (R Z5430 u91 91) u93 93),Z1180,Z1180⟩,⟨Z2198,Z6422,Z2198,Z2198⟩,⟨(R u57 Z3011 57),Z7215,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R (R Z4855 u56 56) u78 78) u103 103) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5669 u106 106) u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z6689 u46 46) u47 47),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3382,Z7447,Z3382,Z3382⟩⟩,⟨⟨(R Z783 u32 32),(R Z5085 u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1712,(R Z5808 u124 124),Z1712,Z1712⟩,⟨Z2613,Z6864,Z2613,Z2613⟩,⟨Z3644,(R Z7619 u46 46),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4035 u56 56) u78 78) u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),(R Z5339 u93 93),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1968,Z6146,Z1968,Z1968⟩,⟨(R u117 Z2845 117),(R Z7091 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4696 u56 56) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),(R Z5492 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2233,Z6498,Z2233,Z2233⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7251,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4886 u78 78) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1520,(R (R (R (R Z5713 u56 56) u103 103) u106 106) u120 120),Z1520,Z1520⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6738,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3465,Z7468,Z3465,Z3465⟩⟩,⟨⟨Z859,(R Z5139 u103 103),Z859,Z859⟩,⟨Z1770,(R (R Z5839 u56 56) u120 120),Z1770,Z1770⟩,⟨Z2666,Z6904,Z2666,Z2666⟩,⟨Z3716,Z7654,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3760,(R Z7701 u46 46),(R u1 Z15 1)⟩,⟨Z916,Z5192,Z916,Z916⟩,⟨(R u4 Z1828 4),(R Z5872 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2724 53),Z6964,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z4291,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1119,Z5389,Z1119,Z1119⟩,⟨Z2067,Z6306,Z2067,Z2067⟩,⟨(R u121 Z2937 121),(R Z7133 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z440,(R Z4767 u78 78),Z440,Z440⟩,⟨Z1334,(R (R (R Z5539 u93 93) u103 103) u124 124),Z1334,Z1334⟩,⟨Z2268,Z6581,Z2268,Z2268⟩,⟨(R Z3233 u64 64),Z7405,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z722,(R (R (R Z4975 u56 56) u93 93) u120 120),Z722,Z722⟩,⟨(R u96 Z1588 96),(R (R Z5750 u103 103) u124 124),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2498,Z6796,Z2498,Z2498⟩,⟨Z3548,(R Z7509 u47 47),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3833,Z7761,(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,(R Z5234 u93 93),Z970,Z970⟩,⟨(R u68 Z1864 68),(R Z6014 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2744 117),(R Z7023 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z290,(R (R (R Z4408 u56 56) u93 93) u120 120),Z290,Z290⟩,⟨Z1146,(R (R (R Z5412 u56 56) u120 120) u124 124),Z1146,Z1146⟩,⟨(R u121 Z2123 121),Z6366,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2954 57),(R Z7168 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z515,(R (R (R (R Z4809 u56 56) u78 78) u91 91) u120 120),Z515,Z515⟩,⟨Z1396,(R Z5576 u93 93),Z1396,Z1396⟩,⟨(R u77 Z2330 77),Z6653,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3337,Z7429,Z3337,Z3337⟩⟩,⟨⟨(R u77 Z747 77),(R Z5055 u124 124),(R u77 Z747 77),(R u77 Z747 77)⟩,⟨(R u96 Z1649 96),(R (R (R Z5784 u56 56) u106 106) u120 120),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2582,Z6839,Z2582,Z2582⟩,⟨Z3601,Z7576,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3877,Z7810,(R u4 Z143 4)⟩,⟨(R u68 Z1010 68),Z5312,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1948 u46 46),(R Z6090 u47 47),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2786 117),Z7071,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4608 u56 56) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R (R Z5454 u91 91) u103 103) u106 106),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2214 u47 47),(R Z6438 u47 47),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z3015 57),Z7221,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R (R Z4864 u56 56) u78 78) u106 106) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1472 u13 13),Z5687,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2434,Z6716,Z2434,Z2434⟩,⟨Z3413,Z7451,Z3413,Z3413⟩⟩,⟨⟨(R u96 Z794 96),(R (R Z5091 u91 91) u103 103),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1734,(R Z5815 u124 124),Z1734,Z1734⟩,⟨Z2639,(R Z6874 u46 46),Z2639,Z2639⟩,⟨Z3674,Z7637,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4105 u56 56) u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1087,Z5362,Z1087,Z1087⟩,⟨Z1973,Z6162,Z1973,Z1973⟩,⟨(R u57 Z2916 57),(R Z7103 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4711 u56 56) u120 120) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1289,(R Z5498 u91 91),Z1289,Z1289⟩,⟨Z2238,Z6514,Z2238,Z2238⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7260,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z595,(R (R (R Z4894 u56 56) u78 78) u120 120),Z595,Z595⟩,⟨(R u96 Z1539 96),(R Z5717 u103 103),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2481,(R Z6745 u47 47),Z2481,Z2481⟩,⟨Z3472,Z7472,Z3472,Z3472⟩⟩,⟨⟨Z882,Z5163,Z882,Z882⟩,⟨Z1787,(R (R Z5849 u56 56) u120 120),Z1787,Z1787⟩,⟨Z2674,(R Z6913 u46 46),Z2674,Z2674⟩,⟨Z3722,Z7662,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,Z7733,(R u65 Z20 65)⟩,⟨Z938,(R (R Z5204 u56 56) u120 120),Z938,Z938⟩,⟨(R u4 Z1836 4),Z5958,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2729 53),Z6976,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z248,Z4311,Z248,Z248⟩,⟨Z1123,Z5396,Z1123,Z1123⟩,⟨(R (R Z2079 u103 103) u120 120),Z6322,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 Z2942 121),Z7140,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z459,(R Z4783 u78 78),Z459,Z459⟩,⟨Z1338,(R (R (R (R Z5547 u56 56) u93 93) u106 106) u120 120),Z1338,Z1338⟩,⟨(R Z2290 u106 106),Z6594,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u128 Z3243 128),Z7411,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u77 Z732 77),(R (R (R Z5008 u56 56) u103 103) u120 120),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u96 Z1635 96),(R Z5756 u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2507,Z6809,Z2507,Z2507⟩,⟨Z3566,Z7520,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3841,(R Z7779 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z5281 u56 56) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1879 53),Z6034,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2749 117),(R Z7034 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z304,(R (R (R Z4538 u56 56) u103 103) u120 120),Z304,Z304⟩,⟨Z1163,Z5417,Z1163,Z1163⟩,⟨Z2140,(R Z6386 u46 46),Z2140,Z2140⟩,⟨(R u121 Z2981 121),Z7191,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z526,(R (R Z4825 u78 78) u93 93),Z526,Z526⟩,⟨Z1409,(R (R (R Z5583 u56 56) u93 93) u120 120),Z1409,Z1409⟩,⟨Z2376,(R Z6662 u47 47),Z2376,Z2376⟩,⟨Z3353,Z7434,Z3353,Z3353⟩⟩,⟨⟨Z758,Z5066,Z758,Z758⟩,⟨(R u96 Z1653 96),(R (R Z5792 u56 56) u120 120),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2601,(R Z6844 u46 46),Z2601,Z2601⟩,⟨Z3620,Z7586,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3881,(R Z7834 u47 47),(R u4 Z153 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z5323 u56 56) u91 91) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1955,Z6114,Z1955,Z1955⟩,⟨Z2806,Z7076,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4636 u56 56) u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1219 96),(R (R Z5465 u91 91) u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2221,Z6456,Z2221,Z2221⟩,⟨Z3062,Z7228,Z3062,Z3062⟩⟩,⟨⟨(R u4 Z564 4),(R Z4870 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1506,Z5697,Z1506,Z1506⟩,⟨Z2446,Z6722,Z2446,Z2446⟩,⟨Z3420,(R Z7457 u46 46),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z814 1),(R Z5107 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,(R (R Z5824 u56 56) u120 120),Z1744,Z1744⟩,⟨Z2648,Z6888,Z2648,Z2648⟩,⟨Z3689,Z7643,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4193 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1100,(R (R Z5370 u103 103) u124 124),Z1100,Z1100⟩,⟨Z1984,Z6194,Z1984,Z1984⟩,⟨(R u57 Z2921 57),(R Z7114 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4715 u56 56) u120 120),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1302,(R (R (R (R Z5503 u56 56) u91 91) u120 120) u124 124),Z1302,Z1302⟩,⟨Z2242,Z6526,Z2242,Z2242⟩,⟨(R Z3180 u64 64),(R Z7275 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R (R (R Z4899 u56 56) u78 78) u120 120),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨Z1553,(R (R (R Z5721 u56 56) u103 103) u120 120),Z1553,Z1553⟩,⟨(R u128 Z2486 128),Z6754,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3493,Z7477,Z3493,Z3493⟩⟩,⟨⟨Z890,Z5171,Z890,Z890⟩,⟨Z1793,Z5855,Z1793,Z1793⟩,⟨(R Z2691 u56 56),Z6935,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3729,Z7671,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3737,(R Z7678 u46 46),(R u1 Z8 1)⟩,⟨Z901,(R (R Z5183 u56 56) u120 120),Z901,Z901⟩,⟨Z1815,(R (R (R Z5863 u56 56) u120 120) u124 124),Z1815,Z1815⟩,⟨(R (R Z2714 u120 120) u124 124),Z6941,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z176 1),Z4249,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1108,(R (R (R Z5378 u56 56) u106 106) u120 120),Z1108,Z1108⟩,⟨Z2032,Z6214,Z2032,Z2032⟩,⟨(R u121 Z2930 121),(R Z7124 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4749 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1316,(R Z5508 u91 91),Z1316,Z1316⟩,⟨Z2253,Z6549,Z2253,Z2253⟩,⟨(R u128 Z3197 128),(R (R Z7287 u46 46) u47 47),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z664,(R (R Z4933 u56 56) u120 120),Z664,Z664⟩,⟨Z1568,(R (R (R Z5734 u56 56) u103 103) u120 120),Z1568,Z1568⟩,⟨Z2491,Z6783,Z2491,Z2491⟩,⟨Z3503,(R Z7484 u46 46),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3794,(R Z7744 u46 46),(R u65 Z28 65)⟩,⟨Z950,(R (R (R Z5218 u56 56) u91 91) u120 120),Z950,Z950⟩,⟨(R u68 Z1853 68),Z5982,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2737 117),(R Z6998 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z270,(R (R (R Z4356 u56 56) u91 91) u120 120),Z270,Z270⟩,⟨Z1128,Z5403,Z1128,Z1128⟩,⟨(R u57 Z2086 57),(R Z6334 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),Z7152,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4793 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1347,(R (R (R Z5562 u56 56) u93 93) u120 120),Z1347,Z1347⟩,⟨Z2295,(R Z6618 u47 47),Z2295,Z2295⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7420 u47 47),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z737,(R (R Z5038 u56 56) u120 120),Z737,Z737⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5767 u106 106),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6825 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3586,(R Z7528 u47 47),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3861,(R Z7788 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5303 u56 56) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1907 117),Z6058,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),Z7048,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z330 u103 103),(R (R (R Z4573 u56 56) u106 106) u120 120),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1177,(R (R (R (R Z5427 u56 56) u91 91) u93 93) u120 120),Z1177,Z1177⟩,⟨(R Z2161 u46 46),Z6410,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3002 57),Z7197,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4850 u78 78) u103 103),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1420 u32 32),(R Z5666 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6678 u47 47),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3375,(R Z7441 u47 47),Z3375,Z3375⟩⟩,⟨⟨Z773,(R Z5078 u106 106),Z773,Z773⟩,⟨(R u65 Z1698 65),(R (R Z5803 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2609,(R Z6853 u47 47),Z2609,Z2609⟩,⟨Z3639,Z7599,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3886,(R Z7844 u46 46),(R u4 Z158 4)⟩,⟨(R u53 Z1043 53),(R Z5332 u93 93),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1965,Z6134,Z1965,Z1965⟩,⟨(R u53 Z2821 53),Z7084,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4683 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),(R Z5481 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2226,(R Z6482 u47 47),Z2226,Z2226⟩,⟨(R Z3075 u64 64),(R Z7244 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4879 u56 56) u78 78) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1517,(R (R Z5708 u103 103) u106 106),Z1517,Z1517⟩,⟨(R Z2452 u103 103),Z6734,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3428,Z7463,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z845 65),Z5129,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1763 u106 106),(R (R Z5833 u56 56) u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2661,Z6895,Z2661,Z2661⟩,⟨Z3708,(R Z7648 u46 46),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R Z7693 u46 46),(R u1 Z12 1)⟩,⟨Z913,(R (R Z5189 u56 56) u120 120),Z913,Z913⟩,⟨(R u4 Z1822 4),(R (R (R Z5869 u56 56) u120 120) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2718 u120 120) u124 124),Z6952,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4253 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1115,(R (R Z5386 u56 56) u120 120),Z1115,Z1115⟩,⟨(R Z2053 u56 56),Z6294,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2934 121),Z7129,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1329,(R (R (R Z5532 u93 93) u103 103) u106 106),Z1329,Z1329⟩,⟨Z2264,Z6562,Z2264,Z2264⟩,⟨Z3209,Z7400,Z3209,Z3209⟩⟩,⟨⟨Z710,Z4951,Z710,Z710⟩,⟨Z1572,(R (R (R (R Z5747 u56 56) u103 103) u120 120) u124 124),Z1572,Z1572⟩,⟨Z2495,(R Z6790 u47 47),Z2495,Z2495⟩,⟨Z3545,Z7502,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3808,Z7757,(R u65 Z32 65)⟩,⟨(R Z967 u91 91),(R (R (R Z5231 u56 56) u93 93) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1860 68),Z6002,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2741 117),Z7017,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z279 u78 78),(R (R (R Z4405 u56 56) u93 93) u120 120),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1135,(R (R Z5408 u56 56) u120 120),Z1135,Z1135⟩,⟨(R u57 Z2095 57),Z6354,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2951 57),(R Z7163 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z493,(R Z4797 u78 78),Z493,Z493⟩,⟨Z1363,(R Z5570 u93 93),Z1363,Z1363⟩,⟨(R (R Z2320 u13 13) u46 46),(R Z6638 u46 46),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3321,Z7425,Z3321,Z3321⟩⟩,⟨⟨(R u77 Z744 77),(R (R (R Z5051 u56 56) u120 120) u124 124),(R u77 Z744 77),(R u77 Z744 77)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R (R Z5775 u56 56) u106 106) u120 120),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2576,Z6834,Z2576,Z2576⟩,⟨Z3594,Z7567,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3874,Z7801,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5308 u56 56) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1928,Z6078,Z1928,Z1928⟩,⟨(R u53 Z2763 53),Z7068,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4600,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1181,(R (R Z5443 u91 91) u103 103),Z1181,Z1181⟩,⟨(R Z2210 u47 47),Z6426,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3012 57),Z7216,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4857 u78 78) u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1469,Z5675,Z1469,Z1469⟩,⟨Z2428,(R (R Z6690 u46 46) u47 47),Z2428,Z2428⟩,⟨Z3385,Z7448,Z3385,Z3385⟩⟩,⟨⟨(R Z784 u32 32),Z5086,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1718,(R (R (R Z5811 u56 56) u120 120) u124 124),Z1718,Z1718⟩,⟨Z2623,(R Z6865 u46 46),Z2623,Z2623⟩,⟨Z3647,(R Z7620 u47 47),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4036 u56 56) u78 78) u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),Z5356,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1970,Z6150,Z1970,Z1970⟩,⟨(R u117 Z2847 117),Z7093,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4708,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),(R Z5493 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,Z6502,Z2235,Z2235⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7253 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4888 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1521 u32 32),(R (R (R Z5714 u103 103) u106 106) u124 124),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6739,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3469,Z7469,Z3469,Z3469⟩⟩,⟨⟨Z864,(R (R (R Z5144 u56 56) u103 103) u120 120),Z864,Z864⟩,⟨Z1773,(R (R Z5843 u56 56) u120 120),Z1773,Z1773⟩,⟨Z2668,Z6907,Z2668,Z2668⟩,⟨Z3718,(R Z7656 u46 46),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R Z7719 u46 46),(R u1 Z16 1)⟩,⟨Z917,(R Z5193 u91 91),Z917,Z917⟩,⟨(R u4 Z1831 4),Z5895,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2725 53),Z6966,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z4297 u56 56) u120 120),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1120,Z5390,Z1120,Z1120⟩,⟨Z2071,Z6310,Z2071,Z2071⟩,⟨(R u121 Z2938 121),(R Z7134 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z447,(R Z4777 u78 78),Z447,Z447⟩,⟨Z1335,(R (R Z5541 u93 93) u103 103),Z1335,Z1335⟩,⟨Z2273,Z6582,Z2273,Z2273⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7407 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z728 u13 13) u47 47),(R Z4978 u93 93),(R (R Z728 u13 13) u47 47),(R (R Z728 u13 13) u47 47)⟩,⟨(R u96 Z1589 96),(R (R Z5751 u103 103) u124 124),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u128 Z2499 128),Z6800,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3550,Z7510,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3835,(R (R Z7763 u46 46) u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5254 u56 56) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1865,(R Z6018 u47 47),Z1865,Z1865⟩,⟨(R u117 Z2745 117),(R Z7024 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z301,(R (R Z4499 u56 56) u120 120),Z301,Z301⟩,⟨Z1155,(R (R Z5413 u56 56) u120 120),Z1155,Z1155⟩,⟨(R u121 Z2125 121),Z6370,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2956 57),Z7188,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z517,(R (R (R Z4810 u78 78) u91 91) u124 124),Z517,Z517⟩,⟨Z1398,(R (R (R Z5577 u56 56) u93 93) u120 120),Z1398,Z1398⟩,⟨(R u77 Z2334 77),Z6654,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3341,(R Z7430 u46 46),Z3341,Z3341⟩⟩,⟨⟨Z749,Z5056,Z749,Z749⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R (R Z5785 u56 56) u106 106) u120 120),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2585,Z6840,Z2585,Z2585⟩,⟨Z3602,Z7578,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3878,(R (R Z7812 u46 46) u47 47),(R u4 Z144 4)⟩,⟨(R u68 Z1012 68),(R (R Z5313 u91 91) u93 93),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1949 u46 46),Z6094,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2787 117),Z7072,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4609 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5456 u91 91) u103 103),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2216,Z6442,Z2216,Z2216⟩,⟨(R u121 Z3036 121),Z7222,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1473 u13 13),(R (R Z5689 u56 56) u120 120),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2439,Z6718,Z2439,Z2439⟩,⟨Z3415,Z7453,Z3415,Z3415⟩⟩,⟨⟨(R u96 Z804 96),(R (R (R Z5098 u56 56) u91 91) u120 120),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1735,(R (R Z5819 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2645,(R (R Z6878 u46 46) u47 47),Z2645,Z2645⟩,⟨Z3675,(R Z7639 u46 46),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4108 u56 56) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1088,(R (R Z5363 u103 103) u106 106),Z1088,Z1088⟩,⟨Z1974,Z6174,Z1974,Z1974⟩,⟨(R u57 Z2917 57),Z7108,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z384,(R (R (R Z4712 u56 56) u120 120) u124 124),Z384,Z384⟩,⟨Z1291,(R (R (R Z5499 u56 56) u91 91) u120 120),Z1291,Z1291⟩,⟨Z2239,(R Z6517 u46 46),Z2239,Z2239⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7261 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u77 Z638 77),(R Z4896 u78 78),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R u96 Z1541 96),(R Z5718 u103 103),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u128 Z2483 128),Z6746,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3488,Z7474,Z3488,Z3488⟩⟩,⟨⟨Z885,Z5164,Z885,Z885⟩,⟨Z1788,Z5852,Z1788,Z1788⟩,⟨Z2680,(R Z6914 u47 47),Z2680,Z2680⟩,⟨Z3725,Z7665,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,Z7735,(R u65 Z21 65)⟩,⟨Z940,Z5206,Z940,Z940⟩,⟨(R u4 Z1837 4),Z5962,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2731 53),(R Z6978 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z249,(R (R Z4313 u91 91) u93 93),Z249,Z249⟩,⟨Z1124,Z5397,Z1124,Z1124⟩,⟨(R (R Z2080 u103 103) u120 120),Z6326,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u121 Z2943 121),(R Z7141 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z461,(R (R Z4784 u78 78) u91 91),Z461,Z461⟩,⟨Z1339,(R (R Z5550 u93 93) u106 106),Z1339,Z1339⟩,⟨(R (R Z2291 u106 106) u124 124),Z6602,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u128 Z3245 128),Z7412,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u77 Z733 77),(R (R (R Z5017 u56 56) u106 106) u120 120),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R (R Z5757 u56 56) u106 106) u120 120),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6814 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3575,Z7522,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3854,(R Z7783 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z5288 u56 56) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1881 53),Z6042,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2751 117),Z7038,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z306,(R (R (R Z4539 u56 56) u103 103) u120 120),Z306,Z306⟩,⟨Z1166,(R (R Z5419 u91 91) u93 93),Z1166,Z1166⟩,⟨Z2145,(R Z6390 u47 47),Z2145,Z2145⟩,⟨(R (R Z2998 u106 106) u124 124),Z7192,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z532,(R Z4843 u78 78),Z532,Z532⟩,⟨Z1410,(R (R Z5585 u93 93) u124 124),Z1410,Z1410⟩,⟨Z2377,Z6666,Z2377,Z2377⟩,⟨Z3355,Z7435,Z3355,Z3355⟩⟩,⟨⟨Z762,Z5072,Z762,Z762⟩,⟨(R u1 Z1663 1),(R Z5793 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,(R Z6845 u47 47),Z2602,Z2602⟩,⟨Z3632,Z7588,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3882,Z7835,(R u4 Z154 4)⟩,⟨Z1023,(R (R Z5324 u91 91) u124 124),Z1023,Z1023⟩,⟨Z1957,Z6118,Z1957,Z1957⟩,⟨(R u53 Z2817 53),Z7077,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4648,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1222 96),(R (R Z5466 u91 91) u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2222,Z6462,Z2222,Z2222⟩,⟨Z3067,Z7230,Z3067,Z3067⟩⟩,⟨⟨(R u4 Z566 4),(R Z4871 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1507,(R (R Z5698 u56 56) u120 120),Z1507,Z1507⟩,⟨(R Z2448 u103 103),Z6726,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3422,(R Z7458 u47 47),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5111 u56 56) u93 93) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1750,Z5826,Z1750,Z1750⟩,⟨Z2649,Z6890,Z2649,Z2649⟩,⟨Z3691,Z7644,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4195 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1101,(R Z5371 u103 103),Z1101,Z1101⟩,⟨(R Z1998 u47 47),Z6198,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2922 57),(R Z7115 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4716 u56 56) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1305,(R (R (R Z5504 u56 56) u91 91) u120 120),Z1305,Z1305⟩,⟨Z2243,Z6534,Z2243,Z2243⟩,⟨(R (R Z3181 u46 46) u64 64),Z7278,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R u77 Z648 77) u78 78) u93 93),(R (R (R Z4900 u56 56) u78 78) u120 120),(R (R (R u77 Z648 77) u78 78) u93 93),(R (R (R u77 Z648 77) u78 78) u93 93)⟩,⟨Z1564,(R (R Z5722 u103 103) u124 124),Z1564,Z1564⟩,⟨Z2487,(R Z6760 u46 46),Z2487,Z2487⟩,⟨Z3495,(R Z7479 u46 46),Z3495,Z3495⟩⟩,⟨⟨Z891,(R (R Z5174 u56 56) u120 120),Z891,Z891⟩,⟨Z1799,Z5856,Z1799,Z1799⟩,⟨(R Z2692 u56 56),Z6936,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3730,Z7673,Z3730,Z3730⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30132 ok30132)
