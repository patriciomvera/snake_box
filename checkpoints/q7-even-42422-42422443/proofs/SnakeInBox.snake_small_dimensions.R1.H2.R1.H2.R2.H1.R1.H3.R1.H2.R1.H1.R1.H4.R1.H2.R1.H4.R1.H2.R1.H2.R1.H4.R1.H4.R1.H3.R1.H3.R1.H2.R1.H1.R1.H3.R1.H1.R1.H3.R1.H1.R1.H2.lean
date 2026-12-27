import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s34845 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 6936768496512700645414) (lf 90117)) (node (lf 1035923583082487942) (lf 8412679162496524402732) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5302231115) (lf 1022421578413490188) (lf 5302231115) (lf 5302231115)) (node (lf 17248919761) (lf 7231862344203410636812) (lf 17248919761) (lf 17248919761))) (node (node (lf 1138699) (lf 98965106638900) (lf 855787290273235004) (lf 1138699)) (node (lf 26941189316623) (lf 12080382004) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448525) (lf 1022439171270885398) (lf 14027448525) (lf 14027448525)) (node (lf 17249001657) (lf 1153022669206519822) (lf 17249001657) (lf 17249001657))) (node (node (lf 10134659219) (lf 1035940073541779532) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 126456320278586) (lf 103916265447589) (lf 103916265447589)) (node (lf 2072781) (lf 1022421580158320678) (lf 2072781) (lf 2072781)) (node (lf 3326217) (lf 7231844335302459260950) (lf 3326217) (lf 3326217))) (node (node (lf 105014166282383) (lf 13691502668) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200551866527) (lf 138553901154406) (lf 140200551866527) (lf 140200551866527)) (node (lf 13282128667113555558440) (lf 1022439174357893188) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473723) (lf 936856480001851418) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335431) (lf 3473789) (lf 1153025969352065062) (lf 1335431)) (node (lf 11879653541) (lf 981880382318624814) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531386380) (lf 1130506870092955662) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974899) (lf 1153025967607234572) (lf 974899) (lf 974899))) (node (node (lf 11610988683) (lf 119855827861558) (lf 1153029269497610302) (lf 11610988683)) (node (lf 105015105904783) (lf 9298140896832749518900) (lf 105015105904783) (lf 105015105904783)) (node (lf 981902380672499858) (lf 16846094362) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1007675) (lf 140751985033230) (lf 1007675) (lf 1007675))) (node (node (lf 10256777044238889312262) (lf 9060483156) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 34638307581975) (lf 9371927876426256826426) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202699612367) (lf 1022431476434206768) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293461) (lf 6936804516513626652694) (lf 3293461) (lf 3293461))) (node (node (lf 1297089471455625232) (lf 1035941174596911182) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8338874188302428700867) (lf 9371909873022863589454) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941707) (lf 1130525566220091472) (lf 1941707) (lf 1941707)) (node (lf 3342663) (lf 7674638256163890004000) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1613957) (lf 102265185689658) (lf 8191201142220318539824) (lf 1613957)) (node (lf 12550758539) (lf 126455514972206) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 1022407285298987028) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056371) (lf 6936651389728249266190) (lf 2056371) (lf 2056371))) (node (node (lf 113811198697611) (lf 688133) (lf 118760409989188) (lf 113811198697611)) (node (lf 97318524526737) (lf 15301640246) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311441748119) (lf 1022425977802244128) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826975227999) (lf 7231862348601457147924) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10268893333) (lf 1144034161180262490) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 117661569302606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 193520556703776) (lf 1130517868027969592) (lf 193520556703776) (lf 193520556703776)) (node (lf 3178789) (lf 972891878788300822) (lf 3178789) (lf 3178789))) (node (node (lf 88253503491431971867082756) (lf 1035953269224816740) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98530627489893313900199942) (lf 1144052852273938516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389501005) (lf 17181728872) (lf 8389501005) (lf 8389501005)) (node (lf 3408215) (lf 1153029267484344352) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1106053) (lf 11543830572) (lf 7010609525898806263864) (lf 1106053)) (node (lf 95119232770189) (lf 12080037940) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609439662223) (lf 124804636295190) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980549813) (lf 7674566188674247294990) (lf 16980549813) (lf 16980549813))) (node (node (lf 5436219409) (lf 15435874309) (lf 140752388292702) (lf 5436219409)) (node (lf 12550824083) (lf 117654187327542) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061472918) (lf 1130506871569350692) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105597) (lf 972885281584218132) (lf 2105597) (lf 2105597))) (node (node (lf 1270064576834265098) (lf 1035922482899238956) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 103916399665325) (lf 125358687682646) (lf 103916399665325) (lf 103916399665325)) (node (lf 1099008066820260004) (lf 1130525564877914172) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244337) (lf 118758261948442) (lf 3244337) (lf 3244337))) (node (node (lf 8412526040113556504708) (lf 117659287601196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466157489704943750) (lf 9371981942711529554020) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523735119) (lf 972859992279531532) (lf 8523735119) (lf 8523735119)) (node (lf 3375461) (lf 6936804524210208047140) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 155659) (lf 3424627) (lf 1153018272770555942) (lf 155659)) (node (lf 3288670247) (lf 9371927868729675431980) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 1130517865075179532) (lf 13758980291) (lf 13758980291)) (node (lf 140753462198480) (lf 7010555458514021908492) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 9597722763) (lf 981883683873701940) (lf 1153029269363392572) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 9371864822732938641460) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027432137) (lf 124805575901210) (lf 14027432137) (lf 14027432137)) (node (lf 16443449529) (lf 8191201123528620867598) (lf 16443449529) (lf 16443449529))) (node (node (lf 14161207443) (lf 963883578881130574) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 9371864826031473524794) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332690034767) (lf 1022431475763118118) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260685) (lf 972867689532129302) (lf 3260685) (lf 3260685))) (node (node (lf 122606218043535) (lf 14631026778) (lf 122606218043535) (lf 122606218043535)) (node (lf 139650796044446) (lf 1026932871938179148) (lf 139650796044446) (lf 139650796044446)) (node (lf 893027) (lf 140754334285892) (lf 893027) (lf 893027)) (node (lf 3350935) (lf 122060286967834) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3383707) (lf 972891879862042662) (lf 1597579)) (node (lf 1400875) (lf 1144009971319881774) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 1022431474152505358) (lf 114912724082829) (lf 114912724082829)) (node (lf 111830139851395718072385586) (lf 999917873928060940) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13758505101) (lf 12483354682) (lf 972891881472655422) (lf 13758505101)) (node (lf 8781505959783715651750) (lf 9371972909123995729972) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1531270608053633044) (lf 1022407286104293408) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056379) (lf 675621309711040532) (lf 2056379) (lf 2056379))) (node (node (lf 711652314142883974) (lf 139647037456468) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 31339772813353) (lf 9371972912422530613306) (lf 31339772813353) (lf 31339772813353)) (node (lf 122609976598687) (lf 124806381764656) (lf 122609976598687) (lf 122609976598687)) (node (lf 3277079) (lf 7674692293861860409366) (lf 3277079) (lf 3277079))) (node (node (lf 1335331) (lf 138549069316180) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 9371927887421373104206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958091) (lf 140754334384208) (lf 1958091) (lf 1958091)) (node (lf 3359055) (lf 1153018272367902752) (lf 3359055) (lf 3359055)))) (node (node (node (lf 319495) (lf 112160790339660) (lf 1153025970023153712) (lf 319495)) (node (lf 26941055082509) (lf 927837186387722286) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465414) (lf 1130506870495608852) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224480056518695862450) (lf 8191029986742780477454) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7600842263877932630150) (lf 14362001413) (lf 936857581124190278) (lf 7600842263877932630150)) (node (lf 11879686313) (lf 927853678659469366) (lf 11879686313) (lf 11879686313)) (node (lf 119311441649815) (lf 124809066577952) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093884496544365527102) (lf 7010510426915794632724) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10805780629) (lf 139647037456480) (lf 10805780629) (lf 10805780629)) (node (lf 105015911276715) (lf 126457662455886) (lf 105015911276715) (lf 105015911276715)) (node (lf 811075) (lf 124806918635576) (lf 811075) (lf 811075)) (node (lf 3309861) (lf 140751985098774) (lf 3309861) (lf 3309861))) (node (node (lf 88255274414894044227608580) (lf 1144040759793533030) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 118210990497987) (lf 1035945568885276758) (lf 118210990497987) (lf 118210990497987)) (node (lf 2072813) (lf 6936615359831718608908) (lf 2072813) (lf 2072813)) (node (lf 3391835) (lf 1153035864554209312) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1646727) (lf 1026915281966759980) (lf 1153024871048380472) (lf 1646727)) (node (lf 103915728511117) (lf 1035926877187260468) (lf 103915728511117) (lf 103915728511117)) (node (lf 8191291231262545068174) (lf 1022408384944848918) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523800663) (lf 6936714440123032567822) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940559) (lf 16912523388) (lf 14026940559) (lf 14026940559)) (node (lf 33538930286629) (lf 1035947767908483126) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311374549144) (lf 1022425978070679588) (lf 119311374549144) (lf 119311374549144)) (node (lf 3260675) (lf 118757188763668) (lf 3260675) (lf 3260675))) (node (node (lf 1319061) (lf 1026916383156109358) (lf 1319061) (lf 1319061)) (node (lf 16980091067) (lf 14630518874) (lf 16980091067) (lf 16980091067)) (node (lf 65427989127239) (lf 140754334220348) (lf 65427989127239) (lf 65427989127239)) (node (lf 3424565) (lf 882802288551657498) (lf 3424565) (lf 3424565))) (node (node (lf 30239724199971) (lf 126455380754476) (lf 30239724199971) (lf 30239724199971)) (node (lf 7047028807) (lf 1022395190134030348) (lf 7047028807) (lf 7047028807)) (node (lf 2089199) (lf 855760899175301132) (lf 2089199) (lf 2089199)) (node (lf 3408231) (lf 7674692301558441803812) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 7010609516003201613862) (lf 548899)) (node (lf 3825541157) (lf 9372080991117006307372) (lf 3825541157) (lf 3825541157)) (node (lf 14698537163) (lf 124803965845516) (lf 14698537163) (lf 14698537163)) (node (lf 140753461969072) (lf 1153022669072302092) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 13624270987) (lf 1035926879402246196) (lf 936852083566051388) (lf 13624270987)) (node (lf 105015240155307) (lf 9371873829932193398836) (lf 105015240155307) (lf 105015240155307)) (node (lf 5839167571) (lf 138001326243866) (lf 5839167571) (lf 5839167571)) (node (lf 1153056760913395896) (lf 7674701296663068655630) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10182981044251920580612) (lf 113258758144078) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002857885867424759956) (lf 9298086856935755857978) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825498701903) (lf 1022439172344627238) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244303) (lf 7010510428015306260502) (lf 3244303) (lf 3244303))) (node (node (lf 999887088878010510) (lf 16912728188) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 4765294659) (lf 963883575726997582) (lf 4765294659) (lf 4765294659)) (node (lf 909387) (lf 1022439174492110918) (lf 909387) (lf 909387)) (node (lf 3195205) (lf 6493992592248802672672) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 118758396723238) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 9371783754641110941742) (lf 11745468587) (lf 11745468587)) (node (lf 114912724033677) (lf 1022439170734014478) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007251) (lf 7010429358823966933006) (lf 2007251) (lf 2007251))) (node (node (lf 9961448974183116652550) (lf 981886982408585274) (lf 140751985426494) (lf 9961448974183116652550)) (node (lf 8781505959233624260750) (lf 102261024309302) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 1130500274231050272) (lf 1761367) (lf 1761367)) (node (lf 1711436586065756220) (lf 972859992816402452) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 963857191810515078) (lf 1035945571099918422) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1405154423445192728) (lf 117661435084876) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1004422578034032798) (lf 140754334122032) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3195163) (lf 972881983183503382) (lf 3195163) (lf 3195163))) (node (node (lf 12013838499) (lf 1144031963700510806) (lf 12013838499) (lf 12013838499)) (node (lf 918844288368394372) (lf 9298185947122674466894) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2056395) (lf 16846094440) (lf 2056395) (lf 2056395)) (node (lf 3244369) (lf 7674692299359418548256) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1368199) (lf 119857371734106) (lf 1153030368069730352) (lf 1368199)) (node (lf 90671650296583557193433100) (lf 9371873826633658515502) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 122609573945547) (lf 1022425976996937748) (lf 122609573945547) (lf 122609573945547)) (node (lf 8389566517) (lf 846754799297970190) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214731791) (lf 14630821978) (lf 140751985492038) (lf 2214731791)) (node (lf 3691421747) (lf 113256140750902) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068487) (lf 124805308022816) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445881521099734106334) (lf 7010609506107596963860) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14563942553) (lf 1144039658604183652) (lf 14563942553) (lf 14563942553)) (node (lf 1126003273486450858) (lf 14630469716) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1859747) (lf 1130511271226540092) (lf 1859747) (lf 1859747)) (node (lf 3309863) (lf 738678302235164698) (lf 3309863) (lf 3309863))) (node (node (lf 125906229436579) (lf 7527082324569524437036) (lf 125906229436579) (lf 125906229436579)) (node (lf 118211393151171) (lf 9298194958719975735382) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906676941) (lf 7010429357724455305228) (lf 15906676941) (lf 15906676941)) (node (lf 3539291) (lf 6494001601647080685604) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1646725) (lf 837765197262700590) (lf 8191246182614638837816) (lf 1646725)) (node (lf 6936768500368374268044) (lf 7600896326860307644468) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092016033906830) (lf 1130506870629826582) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 972868788506902542) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879587985) (lf 17046683655) (lf 11879587985) (lf 11879587985)) (node (lf 33538661720085) (lf 1144052852273938486) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765696388194831515674) (lf 1130525563267301412) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3482023) (lf 738672804676976662) (lf 3482023) (lf 3482023))) (node (node (lf 12684796045) (lf 1035926880945750068) (lf 12684796045) (lf 12684796045)) (node (lf 1135011022429913260) (lf 139652607492186) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 131407143297191) (lf 124809066823742) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178809) (lf 855787287454646298) (lf 3178809) (lf 3178809))) (node (node (lf 88859811120682653817520134) (lf 9371864818334892130348) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512069) (lf 1022405085738827788) (lf 13490512069) (lf 13490512069)) (node (lf 16040911055) (lf 7231844329804901122060) (lf 16040911055) (lf 16040911055)) (node (lf 3211625) (lf 972881984123027492) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 1153024869840420902) (lf 1335429)) (node (lf 7046897705) (lf 11677384750) (lf 7046897705) (lf 7046897705)) (node (lf 8043708269824413548682) (lf 1022405085873045518) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958547) (lf 846753702739410956) (lf 958547) (lf 958547))) (node (node (lf 9887652990688889487364) (lf 1089590) (lf 140751985410108) (lf 9887652990688889487364)) (node (lf 105015240155279) (lf 8043744285419708792884) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134467) (lf 124807857881114) (lf 14430134467) (lf 14430134467)) (node (lf 2056315) (lf 1153029266276384782) (lf 2056315) (lf 2056315))) (node (node (lf 810731505810817156) (lf 1144027563506122757) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772796967) (lf 1144016568389894202) (lf 31339772796967) (lf 31339772796967)) (node (lf 69825364418639) (lf 140754334040102) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178773) (lf 1153012774138593302) (lf 3178773) (lf 3178773))) (node (node (lf 1318945) (lf 1135019266887614540) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 8043744299713359953998) (lf 14161584323) (lf 14161584323)) (node (lf 109412288176133264657432618) (lf 140754334302278) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3211591) (lf 7010510433512864399392) (lf 3211591) (lf 3211591)))) (node (node (node (lf 565253) (lf 113258623778823) (lf 828759095439196208) (lf 565253)) (node (lf 11745452195) (lf 117659421818926) (lf 11745452195) (lf 11745452195)) (node (lf 15906480269) (lf 140754333843470) (lf 15906480269) (lf 15906480269)) (node (lf 2023635) (lf 675618011176157198) (lf 2023635) (lf 2023635))) (node (node (lf 9961593105863866925062) (lf 13691314252) (lf 891820485338775620) (lf 9961593105863866925062)) (node (lf 11215841098488869093392) (lf 688182) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104422856248672326) (lf 1130506871300915232) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249050813) (lf 972865490374623252) (lf 17249050813) (lf 17249050813))) (node (node (lf 3825410071) (lf 1026940570734198874) (lf 3825410071) (lf 3825410071)) (node (lf 101716906541208) (lf 126457528238156) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332689952801) (lf 1130507972423172152) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211553) (lf 8191237156723686408214) (lf 3211553) (lf 3211553))) (node (node (lf 8338730055520019054755) (lf 1135026963469008986) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878649892996) (lf 1135024762163740756) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1941613) (lf 17181925592) (lf 1941613) (lf 1941613)) (node (lf 3391829) (lf 972881983854592032) (lf 3391829) (lf 3391829)))) (node (node (node (lf 335889) (lf 139648581017726) (lf 118759067811888) (lf 335889)) (node (lf 90673421238059478307602444) (lf 9298122879135705120814) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609573945487) (lf 1022439171136667668) (lf 122609573945487) (lf 122609573945487)) (node (lf 2072821) (lf 6789122473134578204686) (lf 2072821) (lf 2072821))) (node (node (lf 3288473613) (lf 15301640197) (lf 118761215295568) (lf 3288473613)) (node (lf 12550840499) (lf 117653516222518) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061571270) (lf 1022408385884373028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9408965512754617893054) (lf 1153024868632461332) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 50031738707979) (lf 1144052852273938439) (lf 50031738707979) (lf 50031738707979)) (node (lf 68723570860085) (lf 16912449620) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076773038304280644) (lf 1130517868296405052) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408175) (lf 87967909806106) (lf 3408175) (lf 3408175))) (node (node (lf 125906229502117) (lf 9371783753541599313964) (lf 125906229502117) (lf 125906229502117)) (node (lf 7896134315035445444742) (lf 9372081016405773746266) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 1153002877862707212) (lf 1957999) (lf 1957999)) (node (lf 3440993) (lf 7010555471708161441828) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1384601) (lf 95666572099630) (lf 7305766440476973973564) (lf 1384601)) (node (lf 8707709974640019669132) (lf 113261777895476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 1022431474689376278) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783975) (lf 7674638246268285353998) (lf 17114783975) (lf 17114783975))) (node (node (lf 1204243) (lf 112156629106695) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 117660227125306) (lf 101716973740197) (lf 101716973740197)) (node (lf 1126021967331868874) (lf 1022413883576811558) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211529) (lf 855766396733440022) (lf 3211529) (lf 3211529))) (node (node (lf 103364831641740) (lf 139648580960310) (lf 103364831641740) (lf 103364831641740)) (node (lf 69823216705583) (lf 17046683744) (lf 69823216705583) (lf 69823216705583)) (node (lf 1108012517094375590) (lf 1022425980218163268) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3309881) (lf 140750105313306) (lf 3309881) (lf 3309881))) (node (node (lf 127005338427555) (lf 9371873825534146887724) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270277) (lf 1022413881831981068) (lf 14564270277) (lf 14564270277)) (node (lf 16040714415) (lf 8191075021639542636556) (lf 16040714415) (lf 16040714415)) (node (lf 3359083) (lf 118758262505508) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 972874287675736102) (lf 155653)) (node (lf 1035923583015338118) (lf 9298122878036193493036) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107537483) (lf 1022424876948422668) (lf 6107537483) (lf 6107537483)) (node (lf 17248919729) (lf 1153011673955860492) (lf 17248919729) (lf 17248919729))) (node (node (lf 1006739467) (lf 12080685108) (lf 1153025970828460092) (lf 1006739467)) (node (lf 34637904994319) (lf 125356405981236) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858316945) (lf 1130525562327777302) (lf 114912858316945) (lf 114912858316945)) (node (lf 16577667257) (lf 7010609502809062080526) (lf 16577667257) (lf 16577667257))) (node (node (lf 12013707411) (lf 1135019265344110668) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 138550948364346) (lf 103916265447573) (lf 103916265447573)) (node (lf 16913219788) (lf 1130507971215212582) (lf 16913219788) (lf 16913219788)) (node (lf 3178765) (lf 7674566193072293806102) (lf 3178765) (lf 3178765))) (node (node (lf 122606352326799) (lf 13825720398) (lf 122606352326799) (lf 122606352326799)) (node (lf 140200551768223) (lf 139653412798566) (lf 140200551768223) (lf 140200551768223)) (node (lf 1621353597059530792) (lf 1130525565414785092) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3506491) (lf 140750642249754) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597575) (lf 3506557) (lf 1153029267886997542) (lf 1597575)) (node (lf 12416524453) (lf 95663954509870) (lf 12416524453) (lf 12416524453)) (node (lf 12249124496039062568972) (lf 1022421578547707918) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811091) (lf 882782499758440460) (lf 811091) (lf 811091))) (node (node (lf 13758472331) (lf 126452897726518) (lf 7674737351848366751806) (lf 13758472331)) (node (lf 105015105872015) (lf 9371927873127721943092) (lf 105015105872015) (lf 105015105872015)) (node (lf 46734814781461) (lf 124809468690458) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072827) (lf 999877189581914126) (lf 2072827) (lf 2072827))) (node (node (lf 118207768879251) (lf 125353386082388) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407855654) (lf 1144016568389992506) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610245034143) (lf 1130517867491098672) (lf 122610245034143) (lf 122610245034143)) (node (lf 3162391) (lf 972878684648570902) (lf 3162391) (lf 3162391))) (node (node (lf 10805829785) (lf 1135020366399242318) (lf 10805829785) (lf 10805829785)) (node (lf 1613893) (lf 981897974907617358) (lf 1613893) (lf 1613893)) (node (lf 1941675) (lf 124808529248336) (lf 1941675) (lf 1941675)) (node (lf 3375437) (lf 972874287273082912) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1105927) (lf 1294341) (lf 1153024870511509552) (lf 1105927)) (node (lf 6862972516324592599178) (lf 138550143057966) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 52232238784527) (lf 1022408384810631188) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859795) (lf 7010438366023221690382) (lf 1859795) (lf 1859795))) (node (node (lf 113811198828687) (lf 1089620) (lf 140751985475652) (lf 113811198828687)) (node (lf 11879702701) (lf 15435874358) (lf 11879702701) (lf 11879702701)) (node (lf 122610110881991) (lf 1130512368859136032) (lf 122610110881991) (lf 122610110881991)) (node (lf 14093884496544902529118) (lf 972867689397911572) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805780631) (lf 125353386082400) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559987) (lf 119860592590926) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859683) (lf 124809066774584) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 8191291199919214952470) (lf 3195173) (lf 3195173))) (node (node (lf 88255274378863047984037892) (lf 1135032461027147876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 981902372954128470) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389500973) (lf 17181925480) (lf 8389500973) (lf 8389500973)) (node (lf 3424599) (lf 972886381901168672) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1187975) (lf 94567060373548) (lf 972880885953560632) (lf 1187975)) (node (lf 103915728511141) (lf 927840484519755828) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405532684431) (lf 1022405086409916438) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443547829) (lf 972865489971970062) (lf 16443547829) (lf 16443547829))) (node (node (lf 9731956877) (lf 15436128358) (lf 17181638760) (lf 9731956877)) (node (lf 837768498751226002) (lf 1035945568885194806) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9076798001593970114710) (lf 1022421580024102948) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 8191237155624174780436) (lf 3162371) (lf 3162371))) (node (node (lf 10404369013426299748362) (lf 1144008873956327468) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12685107381) (lf 126458199326806) (lf 12685107381) (lf 12685107381)) (node (lf 1099004218327990436) (lf 124807187071036) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260721) (lf 792724797103849498) (lf 3260721) (lf 3260721))) (node (node (lf 8412526040113757855876) (lf 119858310889516) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1646665) (lf 9372081021903331885156) (lf 1646665) (lf 1646665)) (node (lf 8523735087) (lf 8191029985643268849676) (lf 8523735087) (lf 8523735087)) (node (lf 3424613) (lf 7010591500505180471332) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286731) (lf 3473779) (lf 6936804525309719674918) (lf 286731)) (node (lf 3825541159) (lf 1135001672419639340) (lf 3825541159) (lf 3825541159)) (node (lf 14698520779) (lf 124809066414092) (lf 14698520779) (lf 14698520779)) (node (lf 140753462198448) (lf 7674638245168773726220) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 11476770955) (lf 98965106982964) (lf 1153030368875036732) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 927840484922605620) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027432081) (lf 124805710135322) (lf 14027432081) (lf 14027432081)) (node (lf 17248755897) (lf 846754802251038734) (lf 17248755897) (lf 17248755897))) (node (node (lf 945853788350218387) (lf 963883579015348302) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 103915996881045) (lf 7896134307331279798330) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825498701915) (lf 1130517866820010022) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326221) (lf 8191093041535610290198) (lf 3326221) (lf 3326221))) (node (node (lf 122608365592727) (lf 1294432) (lf 122608365592727) (lf 122608365592727)) (node (lf 1144019321196232862) (lf 1135019264605683788) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 893003) (lf 1022431477910601798) (lf 893003) (lf 893003)) (node (lf 3547567) (lf 14496366618) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3408255) (lf 8191291208715307974694) (lf 1335443)) (node (lf 3154485291) (lf 102266258800686) (lf 3154485291) (lf 3154485291)) (node (lf 13758980293) (lf 1130517865209397262) (lf 13758980293) (lf 13758980293)) (node (lf 2023669) (lf 140751985016844) (lf 2023669) (lf 2023669))) (node (node (lf 13758734477) (lf 927843783054671879) (lf 8191291221909447508030) (lf 13758734477)) (node (lf 8781442908838841073806) (lf 9372080995515052818484) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1531287650685304852) (lf 1130493677161185312) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2072701) (lf 6936651393026784149524) (lf 2072701) (lf 2072701))) (node (node (lf 7895918115861830975622) (lf 981902375571374166) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772813337) (lf 9372080998813587701818) (lf 31339772813337) (lf 31339772813337)) (node (lf 140202699579551) (lf 140749300326448) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293463) (lf 972880883671859222) (lf 3293463) (lf 3293463))) (node (node (lf 2617548835) (lf 139648580960340) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342723) (lf 1135020364117311566) (lf 112713432342723) (lf 112713432342723)) (node (lf 1958059) (lf 124809469689950) (lf 1958059) (lf 1958059)) (node (lf 3440975) (lf 972878685319659552) (lf 3440975) (lf 3440975)))) (node (node (node (lf 581639) (lf 113260301967438) (lf 972885283463266352) (lf 581639)) (node (lf 33538393350157) (lf 7896134300734210031662) (lf 33538393350157) (lf 33538393350157)) (node (lf 100948774286038799349235726) (lf 1022421578950361108) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2007157) (lf 675618016410648590) (lf 2007157) (lf 2007157))) (node (node (lf 7600842271574581174406) (lf 14362386518) (lf 1153035867104346182) (lf 7600842271574581174406)) (node (lf 11879686289) (lf 112156629106742) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415255) (lf 138003206111264) (lf 135804250415255) (lf 135804250415255)) (node (lf 115457101795695841518534718) (lf 1153012774004375572) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12416393365) (lf 1035953267547095140) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029098) (lf 138552290541646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876195) (lf 1022421581634715708) (lf 1876195) (lf 1876195)) (node (lf 3162407) (lf 999881587628425238) (lf 3162407) (lf 3162407))) (node (node (lf 125905424130211) (lf 1144052854421438588) (lf 125905424130211) (lf 125905424130211)) (node (lf 118211393167559) (lf 1135024762163822678) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941709) (lf 1152999579327774732) (lf 1941709) (lf 1941709)) (node (lf 3440987) (lf 999917875270238240) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1187973) (lf 1026915279751708679) (lf 972881985465204792) (lf 1187973)) (node (lf 130304812916909) (lf 1135006070465806388) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781587041621250719886) (lf 1022413882503069718) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523800631) (lf 1153011674090078222) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715085) (lf 16912539772) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286613) (lf 139646433230902) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794139) (lf 1022431475628900388) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 140751985082388) (lf 3293443) (lf 3293443))) (node (node (lf 12684894349) (lf 1135002774213197870) (lf 12684894349) (lf 12684894349)) (node (lf 12685058221) (lf 125358956118106) (lf 12685058221) (lf 12685058221)) (node (lf 57731273252903) (lf 1022424880303865918) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408183) (lf 118759067353114) (lf 3408183) (lf 3408183))) (node (node (lf 56628540203047) (lf 138550008840236) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416069) (lf 1022398488668962828) (lf 5436416069) (lf 5436416069)) (node (lf 1958095) (lf 118756651253772) (lf 1958095) (lf 1958095)) (node (lf 3424615) (lf 8191201135623248773156) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 7674692302657953431590) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 810743594062610478) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 140752723214348) (lf 13893197963) (lf 13893197963)) (node (lf 140753327751344) (lf 7010609501709550452748) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 909820592747806859) (lf 1144013269854748677) (lf 1153035866433257532) (lf 909820592747806859)) (node (lf 97318524510351) (lf 963869282075836468) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107603027) (lf 124807320944666) (lf 6107603027) (lf 6107603027)) (node (lf 135256306548920) (lf 972881982646632462) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 10268876947) (lf 1026933973798649934) (lf 10268876947) (lf 10268876947)) (node (lf 9002839869819446395028) (lf 9371873833230728282170) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232909938767) (lf 1130525563401519142) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260687) (lf 7305658333195195957270) (lf 3260687) (lf 3260687))) (node (node (lf 999903581619609750) (lf 17046945918) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 97322144410151951708749891) (lf 1035941170838667342) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 909355) (lf 1130525565549002822) (lf 909355) (lf 909355)) (node (lf 3293509) (lf 7010501426313609642016) (lf 3293509) (lf 3293509)))) (node (node (node (lf 106501) (lf 3539327) (lf 140751985229862) (lf 106501)) (node (lf 11611234467) (lf 112161863598126) (lf 11611234467) (lf 11611234467)) (node (lf 14027432077) (lf 1130525561790906382) (lf 14027432077) (lf 14027432077)) (node (lf 2007219) (lf 972858892902105102) (lf 2007219) (lf 2007219))) (node (node (lf 9961593089371192508422) (lf 1144016568994218042) (lf 1153043563148984382) (lf 9961593089371192508422)) (node (lf 1450033) (lf 1144016568389681206) (lf 1450033) (lf 1450033)) (node (lf 65427317907527) (lf 1022418281220735008) (lf 65427317907527) (lf 65427317907527)) (node (lf 1711436586065690684) (lf 8191029990041315360788) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1253401) (lf 1135024762902249558) (lf 1253401) (lf 1253401)) (node (lf 1405154423310975000) (lf 119860458373196) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1144036915530088606) (lf 1022420481854636088) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3244315) (lf 8191210135125922136086) (lf 3244315) (lf 3244315))) (node (node (lf 11476983971) (lf 119857371414618) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 9371972923417646891086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056363) (lf 17181638755) (lf 2056363) (lf 2056363)) (node (lf 3260753) (lf 972880884342947872) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1630343) (lf 125354929872996) (lf 972891880533131312) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 963865983540953134) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912858300559) (lf 1022431474555158548) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852564565) (lf 140747018027022) (lf 7852564565) (lf 7852564565))) (node (node (lf 3288473615) (lf 14630838362) (lf 999907975907491910) (lf 3288473615)) (node (lf 3959857203) (lf 1035941170838618166) (lf 3959857203) (lf 3959857203)) (node (lf 122609976533143) (lf 137999447556128) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445881521099734106302) (lf 7674692292762348781588) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14564139161) (lf 1144039658738401380) (lf 14564139161) (lf 14564139161)) (node (lf 1126004372998078634) (lf 786516) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876069) (lf 1022425979681292348) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 882793492458504218) (lf 3326247) (lf 3326247))) (node (node (lf 99517413531813) (lf 7600869300864496861228) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007486173379) (lf 1144034160576036954) (lf 127007486173379) (lf 127007486173379)) (node (lf 15906676909) (lf 7231790286609372577804) (lf 15906676909) (lf 15906676909)) (node (lf 3318163) (lf 7010510435711887654948) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1253521) (lf 11678031918) (lf 8191291218610912624696) (lf 1253521)) (node (lf 8707709976289488486564) (lf 837768492375031860) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 1022421579084578838) (lf 1712209) (lf 1712209)) (node (lf 2089207) (lf 8191102044336818536462) (lf 2089207) (lf 2089207))) (node (node (lf 14027071633) (lf 17046757502) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025198314593337380) (lf 112162668904506) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070931) (lf 124805576458276) (lf 14967070931) (lf 14967070931)) (node (lf 3514795) (lf 747680004065935382) (lf 3514795) (lf 3514795))) (node (node (lf 1220749) (lf 1294390) (lf 1220749) (lf 1220749)) (node (lf 1564735) (lf 15301640288) (lf 1564735) (lf 1564735)) (node (lf 135805189808295) (lf 138003206357054) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211577) (lf 936852081955274778) (lf 3211577) (lf 3211577))) (node (node (lf 88859811120685952419553286) (lf 7896134299634698403884) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399367) (lf 1130491476795719692) (lf 14027399367) (lf 14027399367)) (node (lf 16040911023) (lf 7305631306099873546252) (lf 16040911023) (lf 16040911023)) (node (lf 3228009) (lf 8191210142822503530532) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 7231979452087373643814) (lf 1597573)) (node (lf 11342766245) (lf 927837185984872494) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 1130491476929937422) (lf 1679437) (lf 1679437)) (node (lf 958515) (lf 1153024868095590412) (lf 958515) (lf 958515))) (node (node (lf 9887797105876965343236) (lf 1105974) (lf 1153043563014766652) (lf 9887797105876965343236)) (node (lf 131404458762415) (lf 963869282746941492) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 124808529051674) (lf 14430134419) (lf 14430134419)) (node (lf 1024123) (lf 1153030365788028942) (lf 1024123) (lf 1024123))) (node (node (lf 1237015) (lf 1144027564110495822) (lf 1237015) (lf 1237015)) (node (lf 34638441930791) (lf 8412679170193105797178) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610245099727) (lf 1022418282294476848) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195157) (lf 972874286601994262) (lf 3195157) (lf 3195157))) (node (node (lf 158331889188880) (lf 1144026466142371916) (lf 158331889188880) (lf 158331889188880)) (node (lf 13624729795) (lf 963883576398102606) (lf 13624729795) (lf 13624729795)) (node (lf 1958125) (lf 124809066971216) (lf 1958125) (lf 1958125)) (node (lf 3227975) (lf 972868789714862112) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1155205) (lf 139646903238663) (lf 1153022671488221232) (lf 1155205)) (node (lf 12550791339) (lf 119858445107246) (lf 12550791339) (lf 12550791339)) (node (lf 8707800064226900869260) (lf 124804502077460) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023603) (lf 5903633721598635327502) (lf 2023603) (lf 2023603))) (node (node (lf 113810124972175) (lf 13825064965) (lf 1153030369411907652) (lf 113810124972175)) (node (lf 1369121227842846736) (lf 14362001462) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12618104422856248672278) (lf 1022421579755667488) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980484285) (lf 720657311219318804) (lf 16980484285) (lf 16980484285))) (node (node (lf 2214797333) (lf 1026940570868416602) (lf 2214797333) (lf 2214797333)) (node (lf 1531963) (lf 138552156323916) (lf 1531963) (lf 1531963)) (node (lf 193520556818512) (lf 1022424879901212728) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244321) (lf 972886381230080022) (lf 3244321) (lf 3244321))) (node (node (lf 1351717) (lf 1144034162723766362) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 139646433230932) (lf 1630279) (lf 1630279)) (node (lf 8389501029) (lf 124809468772446) (lf 8389501029) (lf 8389501029)) (node (lf 3424597) (lf 7305793446681575456800) (lf 3424597) (lf 3424597)))) (node (node (node (lf 598033) (lf 139648581034110) (lf 140751985311792) (lf 598033)) (node (lf 97318390292645) (lf 1144009971320225838) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967695) (lf 1130525562193559572) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007269) (lf 6936696425724523053070) (lf 2007269) (lf 2007269))) (node (node (lf 5435957261) (lf 15301910628) (lf 140751985573968) (lf 5435957261)) (node (lf 12148170915) (lf 126450682986550) (lf 12148170915) (lf 12148170915)) (node (lf 8191327264458147414166) (lf 1022413883442593828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249067261) (lf 972881983049285652) (lf 17249067261) (lf 17249067261))) (node (node (lf 1270046982567772170) (lf 1144052852877934716) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 68723570860077) (lf 17046683732) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076773038304280612) (lf 124809066807356) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457327) (lf 855774093314916378) (lf 3457327) (lf 3457327))) (node (node (lf 6641602578041397330052) (lf 112161729380396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486430125394151096454) (lf 1144039658134208608) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735143) (lf 5903633720499123699724) (lf 8523735143) (lf 8523735143)) (node (lf 3473761) (lf 972874287541518372) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1646745) (lf 1035923580867362862) (lf 7674701321951836094524) (lf 1646745)) (node (lf 8707709976289488437388) (lf 12080283700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396576851988690042896) (lf 1130517865746268182) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114783959) (lf 8191147080333092323342) (lf 17114783959) (lf 17114783959))) (node (node (lf 1543675923) (lf 112159246516300) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 119859250413626) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980336845) (lf 1022418281623388198) (lf 16980336845) (lf 16980336845)) (node (lf 3227913) (lf 882787994900316182) (lf 3227913) (lf 3227913))) (node (node (lf 88521357582479) (lf 12483543098) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216672815) (lf 126459138850916) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870067985174806694) (lf 1022431477776384068) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359035) (lf 118760006991898) (lf 3359035) (lf 3359035))) (node (node (lf 783718705347707014) (lf 963864884029325356) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564335817) (lf 1022418279878557708) (lf 14564335817) (lf 14564335817)) (node (lf 17248936145) (lf 1153009474932572172) (lf 17248936145) (lf 17248936145)) (node (lf 3391851) (lf 140751985213476) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 8191147093527231856678) (lf 286725)) (node (lf 1384489) (lf 9371909854331165917228) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 1022425976460066828) (lf 6107553867) (lf 6107553867)) (node (lf 15906513073) (lf 6936723446222775697420) (lf 15906513073) (lf 15906513073))) (node (node (lf 1812045835) (lf 12080021511) (lf 7674728343549600366652) (lf 1812045835)) (node (lf 34637770743823) (lf 138550545711156) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027448521) (lf 124804636934166) (lf 14027448521) (lf 14027448521)) (node (lf 17248985305) (lf 7674692289463813898254) (lf 17248985305) (lf 17248985305))) (node (node (lf 14161191059) (lf 1144026464598868044) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 139650460008506) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826911) (lf 1022424878693253158) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 972865490508840982) (lf 3195149) (lf 3195149))) (node (node (lf 122608365609119) (lf 1294420) (lf 122608365609119) (lf 122608365609119)) (node (lf 105015844126878) (lf 139654889193596) (lf 105015844126878) (lf 105015844126878)) (node (lf 1621353596925313064) (lf 124807723941956) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3522875) (lf 114356189265946) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204363) (lf 3539325) (lf 8191246172719034187814) (lf 1204363)) (node (lf 12416589993) (lf 1035923578652377134) (lf 12416589993) (lf 12416589993)) (node (lf 114912724082885) (lf 1022424877082640398) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 1153029266142167052) (lf 811059) (lf 811059))) (node (node (lf 112711552835723) (lf 138547525812278) (lf 8191246185913173721150) (lf 112711552835723)) (node (lf 131403384938639) (lf 1144013269855109172) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 138003608223770) (lf 64327135043605) (lf 64327135043605)) (node (lf 2089211) (lf 1153043559927758862) (lf 2089211) (lf 2089211))) (node (node (lf 118208171548823) (lf 126452897726548) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730988573316399126) (lf 8486529196882861523002) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 140202699612319) (lf 124809066709040) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211543) (lf 7010609507207108591638) (lf 3211543) (lf 3211543))) (node (node (lf 10805829777) (lf 1144027565653999694) (lf 10805829777) (lf 10805829777)) (node (lf 46734412161093) (lf 8486484171881704013902) (lf 46734412161093) (lf 46734412161093)) (node (lf 1958115) (lf 138002668781648) (lf 1958115) (lf 1958115)) (node (lf 3457357) (lf 8191147090228696973344) (lf 3457357) (lf 3457357)))) (node (node (node (lf 122887) (lf 1294469) (lf 972881984928333872) (lf 122887)) (node (lf 1417261) (lf 139649654702126) (lf 1417261) (lf 1417261)) (node (lf 43435743043599) (lf 1022418280415428628) (lf 43435743043599) (lf 43435743043599)) (node (lf 1859763) (lf 7305586271203111387150) (lf 1859763) (lf 1859763))) (node (node (lf 6420178585566483398790) (lf 688135) (lf 140750642544708) (lf 6420178585566483398790)) (node (lf 11879702697) (lf 16912449590) (lf 11879702697) (lf 11879702697)) (node (lf 135804653084887) (lf 1022431475360464928) (lf 135804653084887) (lf 135804653084887)) (node (lf 14093884496544902529086) (lf 8191093040436098662420) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416393367) (lf 126452897726560) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559979) (lf 13825212494) (lf 105016045559979) (lf 105016045559979)) (node (lf 827491) (lf 1022439173552586808) (lf 827491) (lf 827491)) (node (lf 3227941) (lf 1153035863883120662) (lf 3227941) (lf 3227941))) (node (node (lf 88255274414891845003001860) (lf 1144039660281905252) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 9298140915524447191126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315497005) (lf 5903597691702104670220) (lf 7315497005) (lf 7315497005)) (node (lf 3490135) (lf 8191246169420499304480) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1253511) (lf 981879285827190828) (lf 8191201146618365050936) (lf 1253511)) (node (lf 97318390243469) (lf 963869282075590708) (lf 97318390243469) (lf 97318390243469)) (node (lf 131406606491791) (lf 1130491477466808342) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023543) (lf 8191075022739054264334) (lf 2023543) (lf 2023543))) (node (node (lf 10805715087) (lf 15436144742) (lf 140752387375198) (lf 10805715087)) (node (lf 1482805) (lf 1135024762163740726) (lf 1482805) (lf 1482805)) (node (lf 14564384969) (lf 1130507971080994852) (lf 14564384969) (lf 14564384969)) (node (lf 3195139) (lf 1153029266679037972) (lf 3195139) (lf 3195139))) (node (node (lf 10805747853) (lf 810743601041932334) (lf 10805747853) (lf 10805747853)) (node (lf 139100906021045) (lf 138552827412566) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074083391570215076) (lf 138001326604348) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309873) (lf 846767993437601818) (lf 3309873) (lf 3309873))) (node (node (lf 1368103) (lf 11543511084) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 9372081023002843512934) (lf 4899528773) (lf 4899528773)) (node (lf 7449731119) (lf 720652908340920332) (lf 7449731119) (lf 7449731119)) (node (lf 3457381) (lf 7010609514903689986084) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548875) (lf 3506547) (lf 7010591501604692099110) (lf 548875)) (node (lf 7046766631) (lf 1144008871808598060) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 1022439170599796748) (lf 13758980235) (lf 13758980235)) (node (lf 130857723101360) (lf 1153018271025725452) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 13624254603) (lf 1026919677798285319) (lf 972891881338437692) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 8486430114392524308532) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 941365585509941392) (lf 124806918242330) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140753999134936) (lf 1153024868229808142) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 1220629) (lf 981897974504865797) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 8043708259921224646714) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332690001999) (lf 124809066627110) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162383) (lf 6494001593950499291158) (lf 3162383) (lf 3162383))) (node (node (lf 122608365592719) (lf 15302115428) (lf 122608365592719) (lf 122608365592719)) (node (lf 139650795946142) (lf 1144026463994642508) (lf 139650795946142) (lf 139650795946142)) (node (lf 892971) (lf 1130517868967493702) (lf 892971) (lf 892971)) (node (lf 3359043) (lf 17181638682) (lf 3359043) (lf 3359043)))) (node (node (node (lf 1597587) (lf 3441023) (lf 1153035864956862502) (lf 1597587)) (node (lf 3959791659) (lf 8043618181331607306286) (lf 3959791659) (lf 3959791659)) (node (lf 13758980237) (lf 124809066430478) (lf 13758980237) (lf 13758980237)) (node (lf 2056437) (lf 1153043559793541132) (lf 2056437) (lf 2056437))) (node (node (lf 7527046280383705464964) (lf 102263641767994) (lf 1153035866567475262) (lf 7527046280383705464964)) (node (lf 8781505959783715651726) (lf 12482723894) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308434414017740820) (lf 1022408385615937568) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1711436586065756268) (lf 7010438369321756573716) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 963853893275631750) (lf 117656804655190) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11511025036863824265240) (lf 113263388508236) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 140202699514015) (lf 140752723509296) (lf 140202699514015) (lf 140202699514015)) (node (lf 3326231) (lf 8191201127926667378710) (lf 3326231) (lf 3326231))) (node (node (lf 11208532131) (lf 981902377114878038) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 1144027563506270286) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859787) (lf 138003609223262) (lf 1859787) (lf 1859787)) (node (lf 3457359) (lf 7010609512704666730528) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1171591) (lf 10603888645) (lf 1153029268558086192) (lf 1171591)) (node (lf 33538124849165) (lf 8486430111093989425198) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929465358) (lf 1130507970007253012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566565) (lf 1153003977508569102) (lf 8389566565) (lf 8389566565))) (node (node (lf 1187857) (lf 14362402902) (lf 999917877820375110) (lf 1187857)) (node (lf 797232803100295312) (lf 1035940071326974006) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122609976631495) (lf 1022439171941974048) (lf 122609976631495) (lf 122609976631495)) (node (lf 141304358756543) (lf 1153018271562596372) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14563877013) (lf 1035953267681312868) (lf 14563877013) (lf 14563877013)) (node (lf 1126004373065261234) (lf 139651802185806) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1892579) (lf 1130507972691607612) (lf 1892579) (lf 1892579)) (node (lf 3227943) (lf 1153043560464629782) (lf 3227943) (lf 3227943))) (node (node (lf 99517413499043) (lf 95669054717996) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007486189767) (lf 1144031961552781398) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941677) (lf 6051198665889813790732) (lf 1941677) (lf 1941677)) (node (lf 3473755) (lf 118757994070048) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1253509) (lf 1144008872412823596) (lf 8191210153817619808312) (lf 1253509)) (node (lf 130304007577741) (lf 1144013269854765108) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297806) (lf 1022418280549646358) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986798679) (lf 6936723447322287325198) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 17046683653) (lf 11879456909) (lf 11879456909)) (node (lf 31339638464533) (lf 1035953265466703926) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232909905995) (lf 124809066610724) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326211) (lf 999880488116797460) (lf 3326211) (lf 3326211))) (node (node (lf 1319053) (lf 1144009973467955246) (lf 1319053) (lf 1319053)) (node (lf 16980091061) (lf 126458467762266) (lf 16980091061) (lf 16980091061)) (node (lf 108203214782563847118798886) (lf 1022431477373730878) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424567) (lf 96764002959386) (lf 3424567) (lf 3424567))) (node (node (lf 88858040197222780681601030) (lf 139649520484396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028805) (lf 1022399588180606988) (lf 7047028805) (lf 7047028805)) (node (lf 1958063) (lf 6493974566855176880140) (lf 1958063) (lf 1958063)) (node (lf 3457383) (lf 846766896878944292) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 972880884745601062) (lf 1138821)) (node (lf 3825606697) (lf 98967723868206) (lf 3825606697) (lf 3825606697)) (node (lf 14698504387) (lf 140754333827084) (lf 14698504387) (lf 14698504387)) (node (lf 974965) (lf 7674692288364302270476) (lf 974965) (lf 974965))) (node (node (lf 1155085) (lf 1144013270325116980) (lf 999917877149286460) (lf 1155085)) (node (lf 105015240155303) (lf 1026919677798547508) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107619411) (lf 138001460477978) (lf 6107619411) (lf 6107619411)) (node (lf 140753998905528) (lf 8191210130727875624974) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 12147925139) (lf 1035941173053407310) (lf 12147925139) (lf 12147925139)) (node (lf 9002857884217955877012) (lf 963872580610719802) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825364451415) (lf 124805710676006) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293455) (lf 972868789043773462) (lf 3293455) (lf 3293455))) (node (node (lf 999903581619609742) (lf 112160790020172) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 13356277955) (lf 1135020364117213262) (lf 13356277955) (lf 13356277955)) (node (lf 811083) (lf 124807858159686) (lf 811083) (lf 811083)) (node (lf 3342661) (lf 7231862355198526914592) (lf 3342661) (lf 3342661)))) (node (node (node (lf 172037) (lf 8925921287) (lf 1153043561538371622) (lf 172037)) (node (lf 12550774955) (lf 113261375242286) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323533) (lf 124804100063246) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056439) (lf 8191020979543525720078) (lf 2056439) (lf 2056439))) (node (node (lf 81605370723237347941498886) (lf 13690830853) (lf 140750239891518) (lf 81605370723237347941498886)) (node (lf 26941189365801) (lf 13690830902) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232641372183) (lf 1130504672277626912) (lf 52232641372183) (lf 52232641372183)) (node (lf 14020088513050675347516) (lf 855765297221812244) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1677910037) (lf 1144031962157006934) (lf 1677910037) (lf 1677910037)) (node (lf 12416622761) (lf 13690994764) (lf 12416622761) (lf 12416622761)) (node (lf 1144036915530023070) (lf 1130506872911527992) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277083) (lf 1153025968278323222) (lf 3277083) (lf 3277083))) (node (node (lf 12013854883) (lf 1026940572411920474) (lf 12013854883) (lf 12013854883)) (node (lf 1026930679425286276) (lf 9298194954321929224270) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1663147) (lf 17181728984) (lf 1663147) (lf 1663147)) (node (lf 3342673) (lf 846764697855688736) (lf 3342673) (lf 3342673)))) (node (node (node (lf 139271) (lf 126454441500774) (lf 1153035865627951152) (lf 139271)) (node (lf 90673421238059478307651596) (lf 1135002771931168814) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122609573945543) (lf 1130517865612050452) (lf 122609573945543) (lf 122609573945543)) (node (lf 7852564533) (lf 6051252710184853962766) (lf 7852564533) (lf 7852564533))) (node (node (lf 5435957263) (lf 786437) (lf 1153043563685855302) (lf 5435957263)) (node (lf 3959873587) (lf 1135020364117164086) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068439) (lf 140752723378208) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445881521099733975230) (lf 972880883537641492) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7969822190145161576596) (lf 1135033558995271782) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1548349) (lf 15301640276) (lf 1548349) (lf 1548349)) (node (lf 59930430971941) (lf 1130512370738184252) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440941) (lf 118757993480218) (lf 3440941) (lf 3440941))) (node (node (lf 125905692598437) (lf 11543167020) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023044291) (lf 8486529214475047567450) (lf 127008023044291) (lf 127008023044291)) (node (lf 16980484269) (lf 972858892767887372) (lf 16980484269) (lf 16980484269)) (node (lf 3375457) (lf 747687705076613156) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1384593) (lf 11678048302) (lf 140751985377336) (lf 1384593)) (node (lf 8707655931444491223180) (lf 9371783757939645825076) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523156041) (lf 1022424877619511318) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023655) (lf 1153012773601722382) (lf 2023655) (lf 2023655))) (node (node (lf 14027202705) (lf 112159246417996) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025196665124454420) (lf 113262180548666) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14967070923) (lf 140752723410980) (lf 14967070923) (lf 14967070923)) (node (lf 3383707) (lf 792716001010728982) (lf 3383707) (lf 3383707))) (node (node (lf 1548437) (lf 113260301500470) (lf 1548437) (lf 1548437)) (node (lf 34638576148527) (lf 15435874400) (lf 34638576148527) (lf 34638576148527)) (node (lf 1108016365720846534) (lf 1130525565012131902) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3227961) (lf 118759872757786) (lf 3227961) (lf 3227961))) (node (node (lf 96218610196643) (lf 8412643133699505373228) (lf 96218610196643) (lf 96218610196643)) (node (lf 14564270279) (lf 1022407284762116108) (lf 14564270279) (lf 14564270279)) (node (lf 17114718415) (lf 7674566187574735667212) (lf 17114718415) (lf 17114718415)) (node (lf 3260777) (lf 882795693897973796) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 972881984257245222) (lf 1138823)) (node (lf 11879653543) (lf 95663149203502) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 1022413881966198798) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 972881982512414732) (lf 974947) (lf 974947))) (node (node (lf 81000834017446539126980612) (lf 113254932594695) (lf 140750105673788) (lf 81000834017446539126980612)) (node (lf 131403519221903) (lf 9371909858729212428340) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569923) (lf 138002668584986) (lf 14698569923) (lf 14698569923)) (node (lf 1040507) (lf 1153035863346249742) (lf 1040507) (lf 1040507))) (node (node (lf 10256632912558071889926) (lf 117656804573268) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638441930775) (lf 9298122885732774887482) (lf 34638441930775) (lf 34638441930775)) (node (lf 140202699612375) (lf 1022420481317765168) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227925) (lf 8191147084731138834454) (lf 3227925) (lf 3227925))) (node (node (lf 1297089471455625232) (lf 981897979068366926) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14161600707) (lf 8412679181188222074958) (lf 14161600707) (lf 14161600707)) (node (lf 1941731) (lf 138003206504528) (lf 1941731) (lf 1941731)) (node (lf 3260743) (lf 747685506053357600) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1220741) (lf 94568604295212) (lf 7010609521500759752752) (lf 1220741)) (node (lf 11745452171) (lf 11677728814) (lf 11745452171) (lf 11745452171)) (node (lf 1695823) (lf 1022405086275698708) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 6051207674188580175886) (lf 2056419) (lf 2056419))) (node (node (lf 96217938911371) (lf 13825515598) (lf 972891881875308612) (lf 96217938911371)) (node (lf 1369121227708629008) (lf 14630469686) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 122610110882003) (lf 1130507970812559392) (lf 122610110882003) (lf 122610110882003)) (node (lf 9445872513900345131196) (lf 6936714443421567451156) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3825410069) (lf 1035947770123173978) (lf 3825410069) (lf 3825410069)) (node (lf 34638710399003) (lf 139651667968076) (lf 34638710399003) (lf 34638710399003)) (node (lf 193520556818464) (lf 1022425979412856888) (lf 193520556818464) (lf 193520556818464)) (node (lf 3277089) (lf 8191246163922941165590) (lf 3277089) (lf 3277089))) (node (node (lf 55528894275619) (lf 125354929586272) (lf 55528894275619) (lf 55528894275619)) (node (lf 47834058006599) (lf 1135033558256894036) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693645) (lf 138003608305758) (lf 7315693645) (lf 7315693645)) (node (lf 3473749) (lf 972885282389524512) (lf 3473749) (lf 3473749)))) (node (node (node (lf 598041) (lf 11543814188) (lf 1153043562209460272) (lf 598041)) (node (lf 103915728511147) (lf 9371972905825460846638) (lf 103915728511147) (lf 103915728511147)) (node (lf 113813078204559) (lf 124804502716436) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007221) (lf 7231844330904412749838) (lf 2007221) (lf 2007221))) (node (node (lf 3288604689) (lf 15301640199) (lf 999913473465630800) (lf 3288604689)) (node (lf 12148170899) (lf 138546787287094) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 1022418281489170468) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249067261) (lf 8191210134026410508308) (lf 17249067261) (lf 17249067261))) (node (node (lf 1270064574753816586) (lf 783720903766032428) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 68723570810925) (lf 119861129461846) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076771388835266596) (lf 138003206340668) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178801) (lf 882795691481792538) (lf 3178801) (lf 3178801))) (node (node (lf 8412490009117514285188) (lf 113261241024556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 1144040757645852768) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927759) (lf 6936651388628737638412) (lf 7449927759) (lf 7449927759)) (node (lf 3490145) (lf 792723701350400036) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1646761) (lf 1135002772669693998) (lf 972881985733640252) (lf 1646761)) (node (lf 1433647) (lf 117659824472116) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502259728) (lf 124809066496022) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577781975) (lf 1153018271159943182) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 1026932871938015239) (lf 1812111379) (lf 1812111379)) (node (lf 103915996995749) (lf 12483035194) (lf 103915996995749) (lf 103915996995749)) (node (lf 1794253) (lf 1022420480646676518) (lf 1794253) (lf 1794253)) (node (lf 3260681) (lf 118757322342422) (lf 3260681) (lf 3260681))) (node (node (lf 105014166282391) (lf 927843788423544890) (lf 105014166282391) (lf 105014166282391)) (node (lf 105015911243935) (lf 138553766936676) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731273498697) (lf 124809066872900) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391803) (lf 999903577189629978) (lf 3391803) (lf 3391803))) (node (node (lf 8486285992611741450374) (lf 8043744281021662281772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 972891882211819716) (lf 1022420478901846028) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 17248936113) (lf 6936714439023520940044) (lf 17248936113) (lf 17248936113)) (node (lf 3457387) (lf 1153043561404153892) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 155655) (lf 3391859) (lf 792724800862027814) (lf 155655)) (node (lf 2751782949) (lf 981879283209945132) (lf 2751782949) (lf 2751782949)) (node (lf 13893214411) (lf 1022431474018287628) (lf 13893214411) (lf 13893214411)) (node (lf 17248690353) (lf 972868788372684812) (lf 17248690353) (lf 17248690353))) (node (node (lf 1812062219) (lf 12080701492) (lf 882808888037507132) (lf 1812062219)) (node (lf 34637770711055) (lf 139650057355316) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448465) (lf 137999446966298) (lf 14027448465) (lf 14027448465)) (node (lf 17248985273) (lf 972880883134988302) (lf 17248985273) (lf 17248985273))) (node (node (lf 12013723795) (lf 113258758045774) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 9298077849736501100602) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332690034775) (lf 1022425978204897318) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244301) (lf 7231862349700968775702) (lf 3244301) (lf 3244301))) (node (node (lf 105014031999119) (lf 14362591318) (lf 105014031999119) (lf 105014031999119)) (node (lf 139650796044462) (lf 1144026463994544204) (lf 139650796044462) (lf 139650796044462)) (node (lf 909421) (lf 140752723673156) (lf 909421) (lf 909421)) (node (lf 3309885) (lf 140751447654426) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1335435) (lf 3359103) (lf 1153030367398641702) (lf 1335435)) (node (lf 828759099802173604) (lf 1135002771930923054) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14027432139) (lf 1022425976594284558) (lf 14027432139) (lf 14027432139)) (node (lf 679987) (lf 1153035863212032012) (lf 679987) (lf 679987))) (node (node (lf 11611021453) (lf 12483338298) (lf 1153030369009254462) (lf 11611021453)) (node (lf 7010555477762724118670) (lf 8486529193584326639668) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1531287650685304900) (lf 17181728794) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056411) (lf 140747018665998) (lf 2056411) (lf 2056411))) (node (node (lf 118208171532435) (lf 138547525812308) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515577) (lf 9298185936127558189114) (lf 1515577) (lf 1515577)) (node (lf 140202699579599) (lf 1022439173015715888) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227927) (lf 7231970436092025864214) (lf 3227927) (lf 3227927))) (node (node (lf 88521290481808) (lf 119857371365460) (lf 88521290481808) (lf 88521290481808)) (node (lf 55531042086981) (lf 9298140911126400680014) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056431) (lf 140752723771472) (lf 2056431) (lf 2056431)) (node (lf 3490125) (lf 792721502327144480) (lf 3490125) (lf 3490125)))) (node (node (node (lf 188423) (lf 1294471) (lf 8191210149419573297200) (lf 188423)) (node (lf 33538393350181) (lf 9371864819434403758126) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232104501263) (lf 1022420479438716948) (lf 52232104501263) (lf 52232104501263)) (node (lf 1728691) (lf 972859992413749262) (lf 1728691) (lf 1728691))) (node (node (lf 7600770206283894702214) (lf 1106004) (lf 972891882009526342) (lf 7600770206283894702214)) (node (lf 11879702673) (lf 17046683702) (lf 11879702673) (lf 11879702673)) (node (lf 122610110881943) (lf 1130517866417356832) (lf 122610110881943) (lf 122610110881943)) (node (lf 14093884496544902398014) (lf 6936723450620822208532) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14563877015) (lf 138547525812320) (lf 14563877015) (lf 14563877015)) (node (lf 103916399648939) (lf 125358150811726) (lf 103916399648939) (lf 103916399648939)) (node (lf 843875) (lf 1130525564609478712) (lf 843875) (lf 843875)) (node (lf 3260709) (lf 118757322981398) (lf 3260709) (lf 3260709))) (node (node (lf 88255274414894044026257412) (lf 1135033560538775654) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821735768226848774) (lf 9371927891819419615318) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941733) (lf 6493893502061884063756) (lf 1941733) (lf 1941733)) (node (lf 3359067) (lf 972891879459389472) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1384583) (lf 94567060471852) (lf 846777891995222072) (lf 1384583)) (node (lf 130304007577765) (lf 1026919677798301748) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297862) (lf 1022407285433204758) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523800679) (lf 1153009475066789902) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456911) (lf 16912449541) (lf 11879456911) (lf 11879456911)) (node (lf 33538661834773) (lf 119853210615862) (lf 33538661834773) (lf 33538661834773)) (node (lf 14564384921) (lf 1022424878559035428) (lf 14564384921) (lf 14564384921)) (node (lf 3227907) (lf 1153035863748902932) (lf 3227907) (lf 3227907))) (node (node (lf 12684894357) (lf 11678236718) (lf 12684894357) (lf 12684894357)) (node (lf 12685107373) (lf 139652339056726) (lf 12685107373) (lf 12685107373)) (node (lf 1892455) (lf 140752723607612) (lf 1892455) (lf 1892455)) (node (lf 3375413) (lf 855775192826560538) (lf 3375413) (lf 3375413))) (node (node (lf 30239724216359) (lf 125355869110316) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436416071) (lf 124805710831654) (lf 5436416071) (lf 5436416071)) (node (lf 1958119) (lf 846753699786342412) (lf 1958119) (lf 1958119)) (node (lf 3506533) (lf 7231970443788607258660) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286739) (lf 3539315) (lf 828753597881057318) (lf 286739)) (node (lf 3288670245) (lf 9371981911925203976236) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 1130525561656688652) (lf 13893198019) (lf 13893198019)) (node (lf 1153052362329948336) (lf 972878683977482252) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 11476787339) (lf 1026919680147488820) (lf 8191291220809935880252) (lf 11476787339)) (node (lf 97318524510375) (lf 9298086853637220974644) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728595) (lf 124807186710554) (lf 1728595) (lf 1728595)) (node (lf 140753999134904) (lf 7305766415188206534670) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 10182836929063844724740) (lf 981897977524863054) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759972) (lf 8412643141396086767674) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825498701911) (lf 138003206160422) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211535) (lf 6936723451720333836310) (lf 3211535) (lf 3211535))) (node (node (lf 855771900802154638) (lf 15436333158) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1597507) (lf 9371981929517390020684) (lf 1597507) (lf 1597507)) (node (lf 909411) (lf 124809066889286) (lf 909411) (lf 909411)) (node (lf 3178821) (lf 6125057710773940551712) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597603) (lf 3473791) (lf 999917875672891430) (lf 1597603)) (node (lf 3959808043) (lf 837765194645454894) (lf 3959808043) (lf 3959808043)) (node (lf 14027432133) (lf 138003205963790) (lf 14027432133) (lf 14027432133)) (node (lf 2007267) (lf 6936642382528994508814) (lf 2007267) (lf 2007267))) (node (node (lf 1171471) (lf 963872583899070522) (lf 999917877283504190) (lf 1171471)) (node (lf 8781505959783715618958) (lf 981886979388424246) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1531287650685190164) (lf 1022413883174158368) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 14020088513050675347516) (lf 7231799298206673846292) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 963857191877664902) (lf 1026938371845161046) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11511025036863824265240) (lf 13690896460) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1144036915530088654) (lf 140749300523056) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3162395) (lf 1153024868766679062) (lf 3162395) (lf 3162395))) (node (node (lf 11476967587) (lf 117658348159062) (lf 11476967587) (lf 11476967587)) (node (lf 125907840344261) (lf 8486529207877977800782) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859755) (lf 15235481704) (lf 1859755) (lf 1859755)) (node (lf 3178833) (lf 7231970441589584003104) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1237127) (lf 10604306516) (lf 972886382974910512) (lf 1237127)) (node (lf 59927477723173) (lf 9298086850338686091310) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912858300615) (lf 1022424877485293588) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389566549) (lf 720654007852548110) (lf 8389566549) (lf 8389566549))) (node (node (lf 1140973581) (lf 14630469637) (lf 118760544206918) (lf 1140973581)) (node (lf 1466419) (lf 963883575726948406) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 1130525562998865952) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310257855) (lf 7010591491709087449108) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12416458905) (lf 1135032459483644004) (lf 12416458905) (lf 12416458905)) (node (lf 1126004373065261226) (lf 14362001492) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1859779) (lf 1022424880169648188) (lf 1859779) (lf 1859779)) (node (lf 3260711) (lf 140747555536918) (lf 3260711) (lf 3260711))) (node (node (lf 125905692565667) (lf 98967589650476) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023060679) (lf 9298185951520720978006) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980484325) (lf 6936642381429482881036) (lf 16980484325) (lf 16980484325)) (node (lf 3490139) (lf 140751985180704) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1384581) (lf 95666571755566) (lf 1153025970560024632) (lf 1384581)) (node (lf 103915460010125) (lf 102266661453876) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125265038) (lf 1022420479572934678) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986798647) (lf 7010510423617259749390) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940557) (lf 17046741118) (lf 14026940557) (lf 14026940557)) (node (lf 64325255864341) (lf 1135033558256894006) (lf 64325255864341) (lf 64325255864341)) (node (lf 12765696389844703002698) (lf 1022439172210409508) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3416479) (lf 1153043560330412052) (lf 3416479) (lf 3416479))) (node (node (lf 1548449) (lf 12080889908) (lf 1548449) (lf 1548449)) (node (lf 16980091053) (lf 138553095848026) (lf 16980091053) (lf 16980091053)) (node (lf 108203214782563297027211302) (lf 1130517868430622782) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473719) (lf 140749299908634) (lf 3473719) (lf 3473719))) (node (node (lf 88859811084653856798556166) (lf 918828888426643500) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094345) (lf 124803965206540) (lf 7047094345) (lf 7047094345)) (node (lf 17114718439) (lf 6936696424625011425292) (lf 17114718439) (lf 17114718439)) (node (lf 3178857) (lf 1153024869706203172) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 8191201136722760400934) (lf 1204357)) (node (lf 7046832169) (lf 8412526041208705155118) (lf 7046832169) (lf 7046832169)) (node (lf 14698504331) (lf 124804099424270) (lf 14698504331) (lf 14698504331)) (node (lf 958563) (lf 8191201122429109239820) (lf 958563) (lf 958563))) (node (node (lf 42334217707533) (lf 1144013270459334708) (lf 118759873118268) (lf 42334217707533)) (node (lf 97318524477583) (lf 1144013269855010868) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698602707) (lf 124807723647002) (lf 14698602707) (lf 14698602707)) (node (lf 140753864687800) (lf 1153025967741452302) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 12147957909) (lf 1135020364855738446) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424645268) (lf 1135009369000935482) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 69825364451407) (lf 140752723427366) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326223) (lf 8191102048734865047574) (lf 3326223) (lf 3326223))) (node (node (lf 999903581552427150) (lf 1035940075085283404) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 13624713411) (lf 1144027563506171982) (lf 13624713411) (lf 13624713411)) (node (lf 811051) (lf 140752723689542) (lf 811051) (lf 811051)) (node (lf 3162439) (lf 738678306798600224) (lf 3162439) (lf 3162439)))) (node (node (node (lf 303109) (lf 1105925) (lf 140748629278758) (lf 303109)) (node (lf 11611234443) (lf 11677630510) (lf 11611234443) (lf 11611234443)) (node (lf 13758931085) (lf 140752723230734) (lf 13758931085) (lf 13758931085)) (node (lf 2023651) (lf 1153002877996924942) (lf 2023651) (lf 2023651))) (node (node (lf 9961593105863934074886) (lf 13691297868) (lf 7674737355146901635140) (lf 9961593105863934074886)) (node (lf 11215841098488869093392) (lf 13825065014) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 65426780905495) (lf 1022420480244023328) (lf 65426780905495) (lf 65426780905495)) (node (lf 1711436585663037500) (lf 140747420680212) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 2214797335) (lf 119855827910746) (lf 2214797335) (lf 2214797335)) (node (lf 12416622745) (lf 125358016593996) (lf 12416622745) (lf 12416622745)) (node (lf 1144036915261587614) (lf 1022421581366280248) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3178785) (lf 972885281718435862) (lf 3178785) (lf 3178785))) (node (node (lf 12013887651) (lf 1035947771666677850) (lf 12013887651) (lf 12013887651)) (node (lf 1026932878448541828) (lf 9372081009808703979598) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9224444023323630321834) (lf 17181638779) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3375445) (lf 1153024869437767712) (lf 3375445) (lf 3375445)))) (node (node (node (lf 204817) (lf 138549069406332) (lf 999917876343980080) (lf 204817)) (node (lf 90673421238057828838834188) (lf 1144009971320127534) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858267791) (lf 124809066479636) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852433461) (lf 6493974567954688507918) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214731789) (lf 1106016) (lf 999917878491463760) (lf 2214731789)) (node (lf 3691405347) (lf 1144027563506122806) (lf 3691405347) (lf 3691405347)) (node (lf 135804116066455) (lf 140754333990944) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099197104318) (lf 8191201126827155750932) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 50031738707987) (lf 1144040758250029158) (lf 50031738707987) (lf 50031738707987)) (node (lf 33539064504365) (lf 15435874388) (lf 33539064504365) (lf 33539064504365)) (node (lf 57731139018789) (lf 1022431477239513148) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457325) (lf 999887084514967578) (lf 3457325) (lf 3457325))) (node (node (lf 125906229469349) (lf 102266124582956) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023109831) (lf 9371972930014716657754) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906480301) (lf 8191020978444014092300) (lf 15906480301) (lf 15906480301)) (node (lf 3408225) (lf 1153012775078117412) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1646737) (lf 981880385338818606) (lf 7231979464182001549372) (lf 1646737)) (node (lf 8707709976289488486540) (lf 112162266251316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412365) (lf 1022425977131155478) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023639) (lf 6936768483318561112078) (lf 2023639) (lf 2023639))) (node (node (lf 7674638256168252850316) (lf 963882479503720524) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103916265447603) (lf 12482936890) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698569931) (lf 140754334023716) (lf 14698569931) (lf 14698569931)) (node (lf 3178761) (lf 846759197344481302) (lf 3178761) (lf 3178761))) (node (node (lf 1548429) (lf 10603986998) (lf 1548429) (lf 1548429)) (node (lf 69823216705591) (lf 16912449632) (lf 69823216705591) (lf 69823216705591)) (node (lf 1108016365720846502) (lf 124807321288766) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3277113) (lf 999902477677985818) (lf 3277113) (lf 3277113))) (node (node (lf 127005338443943) (lf 9298086849239174463532) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027399365) (lf 1022408384273760268) (lf 14027399365) (lf 14027399365)) (node (lf 17114718383) (lf 972865489837752332) (lf 17114718383) (lf 17114718383)) (node (lf 3309929) (lf 1153029267752779812) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 8191210143922015158310) (lf 1204359)) (node (lf 12416524455) (lf 963865983540707374) (lf 12416524455) (lf 12416524455)) (node (lf 12249124497688531386436) (lf 1022420479036063758) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974931) (lf 8191210129628363997196) (lf 974931) (lf 974931))) (node (node (lf 9887797121270329483268) (lf 9060384822) (lf 8191237178713918963774) (lf 9887797121270329483268)) (node (lf 96218744414351) (lf 981883681256456244) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698569875) (lf 15235481626) (lf 14698569875) (lf 14698569875)) (node (lf 1007707) (lf 999917874062278670) (lf 1007707) (lf 1007707))) (node (node (lf 10256777027746147745798) (lf 119855827861588) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 31339772698647) (lf 9371909862027747311674) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245099679) (lf 1022424879364341808) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277077) (lf 1153018271696814102) (lf 3277077) (lf 3277077))) (node (node (lf 1297089471455625232) (lf 113260301647950) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14161633475) (lf 9298122896727891165262) (lf 14161633475) (lf 14161633475)) (node (lf 2056429) (lf 1022439175163199568) (lf 2056429) (lf 2056429)) (node (lf 3293511) (lf 7010555469509138186272) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1351813) (lf 95668115922990) (lf 972880885416689712) (lf 1351813)) (node (lf 12550758563) (lf 125356003328046) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784583) (lf 1130491477332590612) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056403) (lf 6124994650483552600078) (lf 2056403) (lf 2056403))) (node (node (lf 113810124955787) (lf 13825531982) (lf 936856481612562500) (lf 113810124955787)) (node (lf 97318524526761) (lf 786486) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311441748167) (lf 1022424878290599968) (lf 119311441748167) (lf 119311441748167)) (node (lf 2089087) (lf 7010501419716539875348) (lf 2089087) (lf 2089087))) (node (node (lf 3825475609) (lf 1135026961925505114) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550665770) (lf 13825114190) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1585320401457250336) (lf 1022431476971077688) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326241) (lf 1153030366324899862) (lf 3326241) (lf 3326241))) (node (node (lf 55528894341157) (lf 139648580960352) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687948871) (lf 1144040757645852756) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693613) (lf 140754334498910) (lf 7315693613) (lf 7315693613)) (node (lf 3490133) (lf 8191237162221244547104) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79791760605869320014184452) (lf 11543085063) (lf 140749300367408) (lf 79791760605869320014184452)) (node (lf 97318390292621) (lf 9372080992216517935150) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609439694991) (lf 140752723279892) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980549861) (lf 7305631307199385174030) (lf 16980549861) (lf 16980549861))) (node (node (lf 5436088337) (lf 15301927012) (lf 1153043564356943952) (lf 5436088337)) (node (lf 12550824099) (lf 139646433132598) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 1022420480512458788) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2105599) (lf 1153025968144105492) (lf 2105599) (lf 2105599))) (node (node (lf 1270064576834265106) (lf 11544018988) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1423171021246464044) (lf 14362083414) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1099008066820260036) (lf 1022439173821022268) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211569) (lf 936838887815544858) (lf 3211569) (lf 3211569))) (node (node (lf 8412526037914533249156) (lf 11543412780) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489772093574) (lf 1144052852273938528) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7449927727) (lf 7010438364923710062604) (lf 7449927727) (lf 7449927727)) (node (lf 3514795) (lf 1153018272636338212) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7379454317793767374980) (lf 1144009971924451374) (lf 8191210156016643063868) (lf 7379454317793767374980)) (node (lf 34637904994343) (lf 119858847760436) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396644407632368042000) (lf 138003206029334) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17249001689) (lf 8191183109130111352846) (lf 17249001689) (lf 17249001689))) (node (node (lf 1812127763) (lf 1026932874287022156) (lf 1812127763) (lf 1812127763)) (node (lf 99517816152213) (lf 125356808634426) (lf 99517816152213) (lf 99517816152213)) (node (lf 2072795) (lf 1130506871703568422) (lf 2072795) (lf 2072795)) (node (lf 3293449) (lf 6051252714582900473878) (lf 3293449) (lf 3293449))) (node (node (lf 122606352326807) (lf 102265185370170) (lf 122606352326807) (lf 122606352326807)) (node (lf 140200551866543) (lf 139653278580836) (lf 140200551866543) (lf 140200551866543)) (node (lf 13282128667113555558440) (lf 138003206406212) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3440955) (lf 140750239547418) (lf 3440955) (lf 3440955))) (node (node (lf 1035920284480454790) (lf 963864884700430380) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 1130506869958737932) (lf 1663051) (lf 1663051)) (node (lf 16040730801) (lf 7010501415318493364236) (lf 16040730801) (lf 16040730801)) (node (lf 3506539) (lf 6789194543922755797030) (lf 3506539) (lf 3506539)))))))
set_option maxRecDepth 524288 in
private def p34845 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x169c354862d04d24874911860b0c12157c3478561044a03d4020807f22a2014c2bb88eb115223946aa835b06b221840ec88869aab359467f856b1aa9488e91485a72446489c112860aa45318d42d3862d0c120fec3465227a43a09a49158b7d0d5235a491382cb245148ae90e82690b66169c354860f16fa35a491380ef04ee48a657f835b13cd489e46d88df00fd4896079807ea44718d4316868ea443029c13b521d8c6a18b434681530d1d09a6316863504d21a3a49dc3a3094d24e649d893900fd2e7628a85171739305635286a9070e305290ad1430df130561008d028dfb1bf408888010e3d1fc637d88110f611d0e165807e84d3485431a85a70c5a182c304868d044a03d41fd81531b864874122826904c6305467b8033042648842c287f1102e1d0c0e181ab1a32236c8a8522187d20fb46cc8d8900a6010403f521d844a1aa41b882cd05ca0c0467b8213243a236c90fc5b30b4e454403f804d0561487613e8299052a30e468c81ab243a05dc60a521d808a00cc04180cf01620714388874590221d124a8c95112a601fa90ac63d0b4e1aa431692150c1615841318370a43703a403f521982ee09d290bc15300fd485631e86350cba1a3c1808560a4270b0c908c5ed0559483e878864f0b161ab2906c497073a0f6287dc36721f5482e17082df233d482635286790bde1b4a903c6a106ee1f72902c0f1034d47968f286d28f87204c3e1520382a60894900c0f500fd47fe3c58784a3fb200c3f6517f8b3245fc3c0517b8d420ddc8bd51fb87ae15d2413c8270ef61b1634e86c50c420cfa8fcc7d70a7947de8948818a3eb125428384eea3e719142db51f1903a1f5a3d4c8290f51460e2a39182a3df199c2ed86c28ff7039c06347f9890211aa3e4c7c90ff61fe28f6c4730c1147ae0ad87370e5f205439751e98e7a45a68b4805e8eeb20443ba47798fa61de28f3c5cb0c11479631d834aa3c71ff42cc51e18bd21b428efc5cd0822470a8eec5ed0551476e33d86d0a3431aa432382df05c2468427c46ef8dde206a8c9c69f080617048c951d9847616da8ebc0c308d9474e2eb91d2a3ab08d41b391d3815609da8e8c8290f8d1b2634e86c8a39f1aa41208350a39b1f5c29f51cb8bc21b2236bc5e90dad449689287a88fbb19ac36346f38de61f728b5c05f22d60cca8dbc5c3236e1b0a8e4c6a907021b628e3c0bb05991386354919883eb07d415844db89c218e426d51c58bc61a74335837b0d89470e2f585b6a383104c2078030a37f1a7435691bda30e46ee34e86670bb61b128dcc5470add1ade2e0864f0d6d46de8c386b2a36b1b7436951b3843615828d8c54d0aa207f28d7d0f50d851fe627786230b311bd637a87f90b3146b62cc881910521fe23e7c6f30f9d46ae2e091a98a2e1a748d386ad10321bd43e388272225469e28b84050bc21a7430a86190d86448c27751a5903a1f228d1c41723431054018519f881a1024018519d8d86448e89187c88fd71fac416519b8a9e15440185199892e147c27c51978cd2146436147a590061e928cac5d71f39464e41586ef0f92209c37a88190d5a186427751918d3a1b128c7c54b0cbe173c2b0518d8d520d4a8c5c0c304760df415651898a96174c7ce5187a2ea209a378c5470efa1e0437786f10eb21fa43fe828d0ade11142cc47eb90261faa8c2c22f051143ce8798598a3070efc2b751818b321f348bfc8030ff945f60558278a2f70b5419f46c38d3a1b0a8bcc7c710521e8a8bbc7c722eb20a440c475b90061d6a8b9c75b100620ba8b8c1fb0be607fa8b7c101023145b6198805f22d71ddc8b4c8010df9459e1ca83da862f00fc10d81ad03bd0c361868633062d4596028821d052a07ea8b1c71b02c3205c39c415f82c200240af516181ae066a082c105020619228afc2d90695457631d864709b1131625e84c50c913f1e7e683ef1f8d456e01e814b00fd45662a685710b6d455e0d681dca2ab014c1cd840707b1454e10e821b04e53e7635482350b6d3e3e7c78f9d040e3e5a7c7c20d04263e3a7c8c21704263e428a8c051043e01fa8a7c3850bee0e228a6c2310bae452e20585b68ebf205c3af44d189a2133432451498672451e32e8314a28b20743f45143902e1d0a89fc21b227d45060a781a6a27f01440d681fea27b0a54028821d04011e5e40a8796a2771bd440c86b4a2731a8c2e7865f0d7944de89b86b510321bd43bd8805067e165c31451378b121634314833f226b2024409877ea26701cc27447ff8f4e166437987fea2630eec897c491097144b62fc8470a25719dc27284d8a1f3125c35390f909f210541ed512990521dea893d10f0a75449641487d4a2471bbc415512188ee100421050eba1d613e288fc3d10061447623b853ea203151432a85bf2201446e16c8314a233064c14c8190a22f152c2af51158e4e204438851138d3a178420286c30c3e13ba888c3f90d19443e87687d4a21b0eb4018510b8d4e125c28d841109f1442632885c306ba1aba883c82b220b20743be510385a60cfa880c1bf0ab943fe23b853aa1fb1a743e387c90dea1bbc40c882b0d5a161c36150fb846a0d3a87cc411092e13e287bc69d0bc608ac36290f58b3220ac879c81d0ff543c634f849309dd43be1ca83f10cb60ed2876c829104d43ae24e849f006143a61cd83e0a1cf143420083bf0891) (ReplayFast.packedGroup 6 0x1b8c009526b818a023c934c0910b6d499e02f810f0e361be2932c3dd0a9e0e7432452638c92042c92e52618b5e090411f864924bf126424d8030a4bb16bc2d680932335496e0748453248d113e227925987360f6a92bc62f0c6e1a32923c091018d491602680510555490e32d854b0ac21a3c1119144a463196c34651fb8b7e06fc12951118d3e1a745ec50c58cee17ac2a691fa974f2e9c5e8c05309b52f2e200847708992eae333866917a12e7e5d585110a1e2e7a5d5cbab0a322f2a811d0232189157e32d91110abd2e9e33b84db09ba0e741ed46978a22142c5d346958d2a18ac34b51f1882602fc049516d87ea0fe41d051458d1a1a3c0a98338a27717ac203846ca14b2e041df8b64a037019c01081de9faf3a54855844121493f4e2f584810c1d1e2e2f584850c111e16116837722f61e143c592468ef71a6c3bd4827a1da1f822b6c5470bbe19bc2b647ed8b76193411783790fd9206e8f8881a8adb07ac2b647ed8bc61f2634d88268efb04f48b647678ece0bcc193868e8d6b19342dd86af8d361aba1a9c54d24ad0066474869b008248cc13480190fc60d4c46d888310ba16ec3268899201a229c116835b0d6a1d5c477877b22f51d5e33992388d6b0b543f1885d06b608b4020923311b619342dd869b06e644ea1a9c0190fc623a40209233007e0b9446d885d06ba06fc9218019047609a435a87570c760d4a3abc6b500da0b94037826900320ce411d83530c661a3a35ac01906fa21122b7c8030ead01867f78ed905da41a200cc8e90d360104919803d007e0064317854d0c8a01842b788db10e6229c47188830b76193418a831311320d54193837505aa07ac33786b506461db440f46f1880a43c2030c06100de00648d8854d00d600ec01f887311c615bc44187c906c22264166885d03d633e45fb824919b115be00c854d11c621cc030806f236201b401e803f05ca226419c81eb19f6310c1768cd8803323a40209233007a018400c803f00de09a4378856f0d7e3f5c46d8873114e220c2a285e3045e0de40fd8899070e495c33582d511c607ac80d8fd30aae15b43f487ed103a200c3be876f22f60c8c1aa8327061940361b187c8917b17ac30547c9807a00fc32e911a8adf1a6c020923300c2006403781fb24ae3f5c46d887311de229c44c88e30a8a16ec33991e1247208bc2ef866f03d614141c292350a5a149446588bd11a20efc20287c9228a15ba7ebc03d007e220c32e92448de301049198061003201bc0fd92570de23f5c35f806d05ca01bc19c8061003207ec01e803f070e21cc453889911c60de40f5900c9faf3f5c46d500da01a3b241768fd29faf226443988e303d60184037801903f600fc918885d037e3f5a378c06d00d609a437888ef0ce6478491c8185034d1bc6030806f003207ec92b88e9008248cc134925911de1a6c33991e124720dcc1c2852d11b621cc453889911c622f42dd8359045e440c2ef866f03d61bc2358c69b0d61440e1179102a4b301bc035826924620b34477867323c217a491c860f002a006c92d83450b6e13d492c525b807a00ec0bc525988a2109c20c52578cea48da92ac25d0b6d494e8ba81e505660a228bac5e70c15209e3579175104d494692890808f5b200c3d652518aae41da927c5150d8544ee19f877ba2761dea8dec69b237a1aba926c4bf0c91408e811856b2175492e1718648a4931a841178375067d491e41991baa46300ec01f9230a48b0b641b18314a4870dc47f747e3807600fc161823104e91d563f188130ea949063ad8780a26b44d4314523f840e34525e3cbc700bd48f6149829906a548ee02f8bc7013d48c611a9230a47317a436952378bce15da91ac52b23c11f1e3e388290faa14ea919c54b0cb6157a918c36704f11f9640187e4a45f142c8db522d8d4a1aa414c838aa4571ecc400873c8df7204437d805e8e7f1ed40ce87890e7d1fc63f8805ea42b017c90a81c0a4531f8c409881ea44f1cdc8b05223852a07f2391c8150e451d7e35386a50ebd1a660a78698900f20744038628a43f487c4eb8359139d487e1ad835d14dd1bf637e805ea43b067468ccd190e4d1c6e40b871a8ebf14bc90e47058e0a1d7c15e521d9742364a5e6c05f01322f1e68186f883431cec0d047158eca1f4c38a4bc381f6047a5d0c6a517862e6e5cd85070a12142c5d04b9b97362eb42898bcc9737145428b8b9a97871a9c3528bc717a62e8e5d1851917852f1e35386a517322ea65e3850d17512e6628785111731370e0a3812882c3058438244ed89da2e126ccc59917093626333866f15e1359616982d514d51db6409876c9013204c40486289aab1cdc386c8150e193466408873a8b3316645814d03902e1c1267bc31f22d9289e16383868ffb054434cc0f100fd16661bb8ac489db0ddc1bc8a2684d309a4914863d0c6a169c316860b0c121a3c90e822501ea13b434c807f22a2014c2bb859912a913b62768699807e01046e18cf70aae3622276c64d0b7603d431686350d1e48742a284ec8b33370c68c856b1b3113b62d3863d0c6a45442bb822500fe1a9c35286990d5223cc45488d311ca176c3338d030586487c4308373045a0d6c44d82d522f61e043bf87851006204c3c587fd101220cc2cc862909da1b2a681c6a511e61aa4454887506f20e1c44d81eb1a0509a6914863d0c6a)) (q (ReplayFast.packedGroup 6 0x170c356531f8cea15ea98ec5c125254c6e0ec8560a63319ac97153178a8e19bc404531585b20d32989c5e523c54c46120834ea61f1944358530d8b121ab2985c6ff103147a68f4819aa6131bec388530783d64082982c147025d4c0e2038530a603087c100481d8b36168c40e52ff8c5618cc36985ab06954bf62c786c2a5f70b6418852a786ce4a9a97cc64f24fe45dc89b52f78bf216da97ac491094d4bce33486c725e3443c29e52ef85b21922976c81b0a794bae1a892e984760e323f8c7f108f54b9e2dd864d0d594b960e68272a5c7124c96652e18cea4b0a96fc3d708cd4b76327866925a614f296dc64925b30e641d852d78cf217bc36850fda1fa13bc2c585910d5a461c36152d58cae2022966c64f251e43f4277882b25994b4e3eb87d50dde43b4968c6ad0b0e1b0a967d0ed09de4b362c886c2a58715d42bc859b0be646cc96181faa597461c35752c98be615d2963c1b103b54b163df8822a58706b42b052c1872a0f6295fd27f08ee49de93b882286831abc8fb8340a57b16f4329849125770e9c253841f0f4a1ef23e2c7c50f194ae60a58338a56f469427752b58d1a197419c52b38c9e49fa958c6ef0f810ebe2e883af222d4abe403882aa513173c94452ad874e4a52955c10102514aa60a28128a54f08d41a851f9a51e47e2952c36306a14a8e1128338a5430ab4157823903fd4a7e25c87c30f954a7610686faa53708ec1a55299837e1d9a7cdcf9b0ad63f3294bc6f90eca0aea94ad235226d4a4e8bb86aea523170c357528fa34a1bbc5e1528d874e124432984a6a5171b9438752898cbe445a943c6730da14a1620188028ab31564941c4a725031efc3f3527f8b821ab2409c477102549f68bb86aca4f703a406552798bea476a93bc6f30a7549d624a9273880613ba935c22103c548f632c868ea47710142775235894e1e543e542bd8df21d9415e522f8b8246fa911c673241f17d436847ab8f5647d63e184b8a3cb039c06551e384561eea234c5a908d146de819856b21a146d61ca83dca2fb1f3c2775137880643c23b3c6550ecd444e019923aa2071a6c8db50f98d3644da875c04d24d5439e34d922e97871a6c90748298d4e43aa2afc54b0abd207635291e4902f014c87c48158a2e444a409c5dd21cd2046354923c901f1a84881480d808e2f0a405c6a52469201602892228d33089434c48038d3e47d2400c14506711fde2eb917c83eb08e40fa47f58d4a46d23eec69d0fb915662a28558821f00d408741c7806e071a0e1c0370385071601b81c4838300dc0e043a980720ea204ec033013902660198098813700cc04d409f8066027a08fc047023d04860238120823b011c08e40b1808a02c205ac045016902ce02280b28173011405c40b7808a02da0f7c04903dd07c602481f083db01240f641c9806e07220f9c04903e5044601a81108787012c1e143c580960f121e0c04b07810f1e02583c68d8f1a7436347b9903a1ee237fc8290dfd0e4e41483928dd32004374474f90021d3a3a3c8010e8d1c2640087088fe720043fa476390021d8a389c8010e251ece40087b28f3b20043ce46e790221b9a3efc8110fe51d36408874c8e4f2044393471d90221c723cdc8110f351f163ef87c48f7f1f7c3df47a78fbe1e9a3ddc80323c51da640987688f2b204c3dd47898f121e523dac7890f691e863c487a08fa71f4c3fb47878fa61e1a3b2c7d30ec91d463e987508e931f4c3a446e5902e1b923c8c8170f211cc640b87308dc72054371474b902a1d2a314c80f0c511e3640686288e03202c31446ff900a18a21c9c78d0725017e380805e8df31bfc02f46f78df2017a376c6f700bd004e37680128dd31ba400946eb8dd6004a373c6e700251b963728012a4e30e9c2de86530846025413c81bb0ab9472e34e91ca867f1a8419f43418d420d02356c69b0d591ace34d86b28d971a7436544ef8d3e13ba278c69f09e1156e2a2855a8abb15142ae525980a64962227c053089d491e0269246a2db153c8b64dc3809e370a3abc6a50ead48e635292388ff701343fd52378a9a48da89dc48122753f4e2e58fd2a3ab175c8ea42698d4609a2906c053241943ee35490faa42708c490946d78d4a1b5a8f0c6a523c1476e35291daa2e301448b851b38a9646ca8b7c03d22dd459e0299166a31717e48c551978bc2465a8ccc6a72331457e354915ea2af086c8ab41fb80a207ea0fec05103f907fe02881fe8407014410143dd80a60f721f0c05307c10f6e02983da87b3014c1ec43df80a60f7a874c05321d11b5635286d48da71a9436946d18d4a1b4236cc6a50db10806028820083bb00fc0ee44f98d4e13e20dcc55103710e862a783a081930134064457b8a9a15ea095c04f025504b6027812c8263013c098412f809e04ba065c04d0195031602680c4818f013406340ad807602b208cc03d023104a602781288ac3152c2b045638a96158a2bcc54d0af115de2a685768aeb15342ba41db807e076a0f1c03f03c5077e01f81de83c300fc0f043b380820eca1d8c04107610ede02083b6876b01041da43b980820ee21a5c6a906950d36354834c869f1aa41a743518d520d42884c69b221115962a585648d7b1a8c35e525b809a496a888c69b2221406e01f901aa4df171c91947e38b9a1f8a8d8c051236143be02090eea4db092c1238e028dc7) (q (ReplayFast.packedGroup 6 0x500601581faa7ff051409751a189f2105c8d0524f8cd2493a0d0c6fb034111262008448a7fb13842da918ca7f743b48f753f9a3fe20cc8c853f784420b329fac0f505994fce8c88593067d47b68f6841ea7e3179c30453ef8bd2476a9f6c7e50f991e9e3d387e6a7d70efc8cb8519105e1eb422453e9a4761f3c41186b2a7cf08b419f53e58a1647ba9f1c1d90ba609ca9f0c15127bf03cc0d353dda1da46429edc2dd022a0c429ecc27b04ee073411b8030a7af18e434953d5a1da1b0a9e9c65106b21aba98dc5d326354cd63549334a7a3193c356412380560094091937ca79f0a1c0f653cd81a2066a9e5c2ed03814d561ee83d922aa4d529e4c12d278f04240838648a78b0f0438bc7a10e2d4f0e11c81f90be60aa29e0d3b50dd94efe2cd85a9087510b621c842d0b6d1cfe06f873ea77b0b6c19c53bb85be08fc1a853b9821e0cb43bc8720a76f15ac0f747538ad607bc1e387a10ea54ed6391811ca76700cc06d86eca7630c1408c52b58cc61592237c7a10e5911a6234846e9e7b012c0238f3c8ecb17bc36c42b98df21d9415c51b787f601f403d92b4a1c746dc871400f823a003c0f653af896a3d229d6c1691d994eae07e938ea7530fa437d52ab82824aaa9b5c0e326d54e9e07d8110a74b06c40ef53a3843607ea9d0c4c902594e7e25884e8a73b03f4088539b885e0ec29ccc7490e414e460419390a72f340c3875357821e4d5c08f5395810602d29c8c0b327221c3a9c9c0ff02ba047c3938732a723340c04d538f810a02640ae938d8e5e1c0a9c5c08901c6031a362c6a127121eec3c0882f0d894e2630e8625270f46449c1d107067d4e06208852309f1447e92f937d09b2049c88f537f8442077a9bcc0f122814dc609b8d0f01fe1c44393811e9837037c06a8c1aa6db1aa4351921fa43e2a144f5835716054dae04480ac89a317ac24085cb09a218329b4c38701860e229b2c49709b94cce24a8b6ea32b0d6c4f05095a12a423429c8fb298ff161c8c84c2fa26a203a310c621067d13462f58481080e30bc23684d1044a47cc8ca82990dbe0e1a617c4d10b9612042f5860d185e063463f4c2f890217ac2e5860d0d9a1344203846b0d0e1a0499993690d520e249b2840708d614a48da8c2ea6d3101c2db829126d14cce1128353052a07ec1c381b30d5216da6d8c0ff023935fe06980d11f41343e04380b29403037c06a8e568f6300d401c80371d81134631b854d0aa2280424085cb080e4db42f5860d044a13443d8804d23e6063405f818708ce4df48da93708f6317ac24085cb14021834268854d26ca120420385eb08d6153431b936b07e20f8c236841b2705134621e854d26ca343c268841b1b3634346d7820d07de30b406a847b0f621f7c2c144d18c6e18f42a6840708c2039c14c84d1018a46d4044843a9a1f0894203846b08ce0a648f986cd26660e2a500c4810b96101c2f58a0108d6119c366818d0c1a0a641c64ca19b1e34342b58dae98ff039c14c922d21d528062b384810b96101c2f58a01096246d421d93790dbe18341129365270216dc9c3937f185f101c21e846d031606146178ca11b3a35fc6878c7f199636c402280d5010e02cc01c83eb041a04dc98453878d4e48b4299846ca703159c25891b526ca106c2a783dd07c64e04230938309fa14ca9c1c43d031606149c153858df21f4c2c2473f8e7e11ea9c1cc2d1b3635f46868daf18fa332402280d50072083409b87f0a703159c2588225080e46d421d846d26ff02ac8f953798b9612042038567140212c48da843b0bd64dfc9bc82910c194dfe076860ca6f3172c24084070ace280425891b5087617ac306822526f14df692f84dca6f718ec32384dca6e7042c01851b587e246d2268c22500a6101c9b683d1079601fc0a284dd0c62191c321937309a20ed421d537984be0b329bbc1ab03814dd613281dc89a313442db846d04be47ca9b9c0530a96158426885b70c9206bc236808f24bd280637086df0d0e1a045005371815610ea8f9c29901ce0b32500c4810bd6172c306856706e64da416182c723e60ebc1e58b6514022d9c5b0936f8c9a46fa500c5bb0b8628028f9c40726d20a642368291044a014c9b6807f066e47cc1b883890a524dac2db8d5d243e2d928f9c4070d5216dc2a7854b076a101c21d817723e54db6020803b08754da61128053080e0e1c1c686a926d24dac2db919506920d14166926500d64ca29b5c54f0c860f74294846d030e13729b4c22500ee01ec166833906c308d41b0936785b20d429b2c29526014d8e335932aa6c31b24887853ea3e71aa411d85f923e60d42974c35125d20d329afc5c30d654d76327932aa6b712442555359821e4d5e38d8724a6ab17c42db47a98f521e8a99cc23b26714d4e1099168a6a3193c948533b8b7a4cea9a7c40308454d3633486c6a697170435953498c3e164427753479062208c36486c70b0e4d1630a86ac8ab706fc32a855aa6871884365534186b2203a99fc5e30d914bfe32786b0903b4bfc40e86bca67b08c413b533b874e1572975c36305b24bac99b533986c6457a99bc36326294cd616c926122bd4cce1b382350bae3e74998c64506a14cbe30c927ea65b47042db532b8d5a461c3635329a4c20d4296fc5f125bd4c9e3319116a5c3196c97053258b2a13ba3dcc7b90f814c8e0448030a643) (ReplayFast.packedGroup 6 0x2249c585f9018955c603e807704ca4dd401380ac8af319f42bc527b831249ea993c1db264e0772ab7c07d00ee17b4166556d841a155cab5c1ab038555a632d8560a4d3039c06494a524d1559e1f995658cea15d205ac00d0169558e11e82a524d155862d0846caabf17e4235555da2ae50a433183aeaab7173430655598b5616d4238555782c24582aaac2812941554e2cd85ab04e51d8e3b1873caaa319dc271552981de54a2aa7c2db006155362618530a74706b49d1554b872a4e6aaa4c4592a8f03a424655458bd6101caa1c5cb0b6d48960a19224aa8319ec91c51e18dbe4782977c6a925dd54fe2fb83830da554f616d82dd238154ee2e58407227654e6a57953781ce43aa20fc401083d54d62a7854d0c8618dc26c950187e60f6a157cd0f01fe5402153c2af0b560a9a419c8330d91504641087e50ab9435e32384f328210296052823701253a7e74f90d708824332a99c5e70c1954c60ae872f0e3153661f58391087e53629d3c135274d54be269812aaa5b340ca78552b8b8e1582a94c4310159549e03c8075034d54961ec94c907b9548e04180cf013553e620d94f8aa4317442b0551f872253baa8ec43f29dd546e0d581ecaa3300e41f59168a6e3021c068813726e24e4c284921caa2f0fd403f5515810e52f2a69c03301be04dca6955138d061a240825511883653c2a2fd45f013551460c49450aa1f1cf40ce550d8d0a19fc9e3550b87ea0544a84c4c309d12f1e20d83b084f7021406d8bc729e509c613885a304f5541e0a39505899213a2a81c4332879540688a811ca9730544a5c54ff8b8e445aa7ec1db2866077aa2ed45d0335537ea6f810ea9f70e541f883b0a9f310f4a6854f788621232a7ac3f909d153ce06d841d013553c6042809aa9df0f9c1e0521d826e487408f54ed81ca069aa75c151034d0cc619894e98ef21caaa73c21f06715396067841d08864e42a71c083019e02caa70c5c70c15537e38d94dd8e72066a3abc6df0ead536e1fa83d8a9b312d41e0485b8202061c095485990b6216403f53a980964ea200bc017003e01faa6bc1b105c5535600a801d00fd0c1e18382f90c91534e02391e8a9a30fec079848c8fd3201c3f491b8a99f19dc33a83dca99b0be40ef430982320bec1848648a9970e548da83d9299317c42bb54c782764e72046c08b011a16daa62c3fb028e131c27454c3888602caa60c287016150a610d9428a97f1cec0cd54bd888202ca37ec0350df952ee1c8856b07850276041841d013952e601d80eb00fd52de229845b0b6d52d639a8709013552ce2fa86d8a4f3149c93c54b187320eda22ec45d08c616daa57c293053a16daa3cc0fd05da043a12cc20b28f10946128858d04b152b609b80ff243a0472923c45f248d52ae01480c8a26701dc89954a9840e06ac0e254a784461582a52c08f05260322a51c29703fa009c064539b87ee4e6aa50c0870161527e0689370a92716bca4954058926501267bcd77180234dc6808c73043200cc06b813f19ed52764c9897b06ee25caa4dcafd29330ddc55f5497844a2002622d47b19ba34cc1788c44a92b0344614549384f251fc13b45d586de175431794918dc21af2a47c2eb027a043aa46c13501f60472a3cc31b065951d6a3a8d8507d6368a91fd479247e33caa45c2f126ed522609d8c56a90f0fec3065153a2a607faa42c0e301120312a41c0d72903021404c547f8a9615449bf547d83060ac2a3dd47b188e0ba4620547b85d60bb466f54798426083466c5477807200dc673547587de0fb46bd521583564852a39c0d701be301aa38c437076d51be01a8039189d51b61829440a8d702240644cf999f234a41048d1499f3085c1068cf8a8970fd4a2554699992519e6cd85391b5551960679168a8c729ec54183a714ed518638680b0a8bf05840ce545da76a1cdaa20c54b0aa250ea646cafd28822de261dcc8d19120bb461d545b88ae0f6aa2cc557197d515e09b811ea8ab18dc321854d0a9e137c26e845507b5514e05d846c8ab316f41d38558a8a311649c5544f8a96153c1da544d8fa61be2a25c54d0a9e130c1ee5449885e511e1fb83b2a88b0b24305544399ba155c69d54418a9a2dd451e8abf06f207ac680543f862e0aa2a1ec0ef091950ee11181de97471afc5cd8ba2a8731b748f0531b8cc64c6a446c047111a3932a1bc59b0b460ab2a1ac1b505c550ce2e99116a743051c9d0488d80963a6c44684c91d4150c61ca83b4911b3a840258e9b009239d47539431028e04b4080865d21de1a2432d8e371d323a0418b8e6b05da155c4465431809239d40258e9b187230dc750814709920fd4096802d278e15cc1ee542f882211b2a16c4cf09ae1922a15c21f03fd45be0808141025923760a0916e90bf221442f81bf11b950a60d681daa0030a1c8005427843a15e2a12ce0506423772a11c3170aed508616f823f0695507e2e883ad0ac950762eb8278a83703b407a843aa8331a0434386488757172c24483ab0875505e30285ff0b6d5056027804d032d504e8d09411a81e46328d0c6472341503e2da823f048220a2966c4930a2e4b3296fc40709024b7aa06c22303c54fd61a9917527e208749fa540b8e261cd2a04c5cb0c19501e334849521f94c7698e92748c274b2c36146118c26166c30851778d5a45dc91d54058f8e48eaa01c5d90da5)))) (q (q (ReplayFast.packedGroup 6 0x4fe2b32c82d0d954c9640f8819101247449925187a4fe461c8cb5663828a04b28fbc22d06b659348fb833e903b0da440e56618d4208b4ae3c4012b8d58d6903882d1012163cb1a53fd8a3e46849fe4c7f8d36201c404882b103e31fa5e1c81f178558d634f86c3105a58d4415538786f2178c1179386acbf16d4156565d905a47ba330c66106da1af2b2dc4ff16d159662f284010de957ce20295f2acaf1b4c36a85f50a6147d68fa882cacab16ac13b444d88e61132b29c5cd04e931fe63f86acaca3173413b55db8a8e576ab27c515135d59361ad9350901f0d64407564b876e0ff2a22c21d28895926317854b22ae0c3aaaac0d32aa9591e33d864883a315840e8564585fa1922b21c2d9254a4ba42da84e0ac8300fc01e83148d8b178420086c4ac7f44a49f3412b828204aab1ec5e3259556062f39580a33b467489b5581ab02445a8f6c5bd074e100c2f485c92872141489b87cd0f4a47b2b1dc7cf226d58e60f591b8ac6f145c37856359012469499256338bd6120430646298d3a18a2b18c51525c558be061913aac5b178c8c8562b8bc64f769ee8818ab0f1bbc358514d8d4e17b48a65389a24648ea314c5970c5220248ff882d27e5165e2cb9388901f561c407499f937e26cc28b899ea3b317b48ec541d8bda5072b14c63109c5589e10e82ccac4b151c20295daac4714ac36a56218a3a476aadfc525070256fa8e4c67b0a564722b0fc36b2c315876240961b880e10eab0cc2c30462474ab0bc3f707712e262e08b88a6b303ec09a9358a96714b4a59529b87aa15d21bfc37f25351ffe1fc83b88f8f1ffc20f456588ee14243e391368ac3010401f856483a307442b0561587024cdab09c19902f1584616c9328a55b14243784fb18bee0e0c36c4faf89264ab26f7cdef1f6210747d7560f8f2a129ab06c14b0231582e11d92a4ac13151c2ee84050f75581e2f6838cac0b16b432456038cee197416c92612549468e16d91a2ac03553c32455d58c9e1a6c24895d48dc71b8c38155ff8aae0ea29ebc63127ad4a9616c92a4abfb0fbc37d55fb874e107aafcc23b06fa0d3aafbc6330c761a4aafac4010f7557ce2f287baabe30144029857aabdf16d413a55ed83da1d3e3a78728abd701f40fe55e9835a07f2af3cd550339517e04280d728bd4d669ac811cabcb03f408744ad806a00e425655d58a8e5752375c7510dd5492e016802f2495578e20891d6a5034a042ae55e18d020c22aefc5e72ab51e3625387bf0f19577624b8648abb7177437a55d9875a445aaebc5f9082216daaeac66d1011567616d959caba70fe41d8559d84665672ae8c03f007609c2ae7c0a901460312ae6c37d2671452e2e5914aab9701e403982cc8847100421155c981da02b2ae3c5c50f75571611282cc872f0e5c20c55c384760d3aae0d40f23420d42886c663221956fe8c685ab0b6a1b6431c84f889e3124c27855bd8cee1372938c7e50f4a49c2278c40309e156ee37f87e0ab730fe41da55b78cea15da886c5d1222e44342b041d183a200c2ad6d1172b5a0ec2adac3970761568e1be95a2a5c3196c97095b38ac2158c1f883950ba20ec2ad8c14d02310f5602983d5006156be2d484f8a19b0efc86651b3a36607fa8aed15d1b86138aad6c07d03b61582ad5c69f0926201a886c1d12219475e2fc91d6ab5308ec1be918ca56f493c24a8515256e20aaad3c5cd0c1d56960f5876f86460a243ad876ea5cb08cc97255a38476457a095c101025556862f682c32b3f173430551a38c8e0b748d184f8aabb014caae559d839a06e2acdc361070d56662e6823504e5494e9298352a83b08c42e685b6a6ff175ca0e937f04ed4b2e9659190ab2f4f4c8fb9340a7cf0b4c1ab93e6991b0e1c64647e98a8e1fa288fc529223d4ca63549328ab171a74ac5430982960c22acac3f309d14fa628493e8a77304f49dc475387d21d4a979c50f25e549863549260a4cb014c93253f98cd64fe2a0fc36b283d564e32792f4a6e303fc9b8521d81fe4872ac7c1370339048e0368122ab1b04fc9e653eb8bc24faa9c4c58f27114a562499294a55b194c956557985aa563aaaec5ef2b1954560a39574a99b00fcaae5225809e4892a3cc13d28f1532e06a9514a97b0354a5e54c381aa530aa5dc3ed2975528e1f894ca813b035404e548b840e522aa22c0e729454f2e2e69444a723033c9c853b7841a4eda2a4c21127950e4e2a48392a927051cabc527b88b249ea052c40d0149518611194cc90b7050442d5377840e4dda1d5c40907554ec62ce9492a72b052c9d85375819e4e526bfc22126e9280606a8d7e901b0384500480b826a2032402c67b10151fd610e88048ebb17a43fa42bb81a60aeca30875caae7038cab954a581ce5292446c045111950c61f89430a8d7038ca35559187f2513a3b2c6790ec94b061f892c0889f0fcc22742698b3e09a28b3c3f122cd455e01f9156a7f30ddc9fc917aab1f08b41bb833eab1b19e42ba558b8a8e43d48dd554f85ba553aac4d20b06a14cf6161933cab0f47fc41286b0a3c319cc8f05585834a068c03f541f8cc607643fb941f046e08cc01882dd022a0c52ac1d26f0bce5606a7d8574aaff161c2c69386a42f089490b557d876600a4056557b8442076aabcc4cb025955de403876b064555d6260812caa430ec4a9083b488ab0fcc22a83deaae7) (ReplayFast.packedGroup 6 0x5d8e86f90d508823a92997d1ef160149ce8d286ef265e49ca3fcc5eb00a6013420387f8a7d710049f557618cce2c02228c5eb0b42114430451c7a3ae471abafc3f507f6119a909d1d72eaa44b2226c5cd0586484c30780af08995c9e1fa93a1099256fe01683d8ab5f013c02984e2a2bb18ec8ae5517ab7e18ec32395ae9187230c463807ea2f7110c9c8477d80a6545a2adc6530f19094e4159105105a1da4417856f0fca16fc11682d306ae19540df855b22f6094c179972705ea15741f682170ef957ce34f93e90c4657ca05ac05f0df61e8438880b5078549062ef9240aebb0d6c11683792eb7178c3e4558b8bb608b42e2958aaeb34744311923aaeaf4fec40c575587e60f7230dc61b0d5d460e3369182ac03197435385ad082e5802ba9c16906295816353960509f118a624886690c515d4633386ca83a3127424f85a103a14b5624992d4ae9f104c05f8470ae9b15142dd91ad0d6943e640c86b28c4b188c30b861d0c4a43e2b96d72d10314e0e959922926751f263e4974d0c364e0aba6d1910c2a1f229f9c66b27e55d2e2e48660a4830dd492481eb24820a22b4bc2d326820d643289696ae9319749d181fb043e0c3aba3c2df047e4632ba2c4092e01460e2ee9182ae87125428a866921f94dbe2dd936eabbb1a9caee46278c4e18642c985870ef556ce32e803f007a0c4aa29c48328a52ea65cd8ba883a3105c0e852c38a7242a22bbd2c32b6615da3e3c5450f8d5aee20396baa42b012490a57118b7608bcb8851e78bd2479aad7d5af0db15d061ad89eca67b173499e573f835e090ab9ec4270c115cee0bb843aae7305dcaf157378c12182c07a848cae6b41342ab8fdeae67039c14b9626ae5f0de4b9752c5874e4acc9629592ae630de451c572f86f62ab2b96d0ed23895cae1bd92caae5317ac233572784ae0364129522ba45611ea967d1d1259d5c9695691232dfd4f5640c85e327a95c8e1e88466ae4316ec9e853dd86b64f72b8fc3790d914d1e87887cf268d188636486c70b261882b8ec22f2be55c6e973881f0f2a124c1d384a6ae334a4c37847c7874e16f43e355cf8902101c2f5913b08ce573ca1895e2ae2f19ac3655251a4a23f92b8ac51723954d0e34e85e108021eec3c0882f26860cfa3e3c4770f8d44d634e82d5226a45eab1ac66b2c6958c63349630ae2719ac9c457118d361514af9882125cd5c3e24985bb22ed5c36249970ca41f14b4907570d8a1245dab85c0fd2e1304eca6f57078cd64f72b82c5ed2295206e40d86b0ae070f4427157018b964762b7fc5e10a2e1b0ab7ac4052de95bf632d96fca57b11dc20092bcadfb17a43399230a89b51342c153eda26e4fb499d56fb87ea0f72b7cc6770d2549f62e0861f0c2a49f493956f7a3264d1c36387cf0c3e5a2a918c5c729c248c42af86092407480c34752218b9a4882b7ac5e1256d5bce208912cade314948f056ef8ce61b6c90756ed88ee143429d56eba2665af2b74c2392bad5b9e28592e2adcb0b4432b8806a33b142c8ce56e38d924a3c41556e182a201fc1fa83fb08d15b7e37786b2adbb119c23580c30a650a3e10e81b3051e07eab6dc6730db148561039214801f1c9c3a6800eadb3020c058553781ce54dc2f580caadaf04bc0948677278d5b561b395f8ada707ac5c156d18dd21cd40ad56cf8b9656a4322920b23b159c6884835d037e59c440f56cd89262d6a97bc23b25ed5b2e24a851324755b263ed853aad8f100c3dd56c593da06fc543564986b22a1ab12c6452c9157fe34f9624a3b31aa48ec55d987da57fa2e8c5d12bb1575e35395d6a2971a9c8a554078a16501a091c0650245588e2e395328a3319a428c533b8ca64ceab0ec67b2c45578e2e5961caa2b148caf1455b8b7e156a084c1092a2951860d89460ad87172c30556c18b7a5ad2b5fc091072d5af61fd848cad77120423345898b124f4a8a7c6d1229e1b52ad9d3a32b655ae627f8b5cad6f0a54b1345618b9e1582b5ac3a7083d5ace41087a5083d44b6061912c8f8f10043e3441f88ee107ab58c08727255abe8e892aca4930b54924535781f64d5ab56c22f067d5aae1618386ad1319f4b4456a996a6142c5a856a79686142c5a256a58586556ab51c2ab070d5a8611981faad3f0e541d9547d830a51f2b4ec5eb08d5571e2f095c6a23b144488e444988ee11223b1c76303354cb62f5932cad37142c99555f58b8257d2b4cc6a10bc608bc3dd5697ace21dfab1ac2d50d42142c2499634ad2b14448e5569381ba47a29c4d6730a2e4e22b47d68f15092ed68c891bb0bc22ed2b48c2310bda0b0c154568f86d627aab46c5ed05555a2e2859272a1ff144487f568987ae138ab39c5e10a2e1b2a28cc5e10a321b2a527c5e3149d4f7616a83772afe1abc9ee9672ad0f08c415556858b4216a430556838cfa17cc2bb426784b6099c2db4a4f8bc2293ab40c67d079f179c1e78574acff1784b30478d8a8a0e9c3c6567d817a0652b3dc1270325055608b8154acf30454093810aacef16cc1565675846a0b32331c5eb0902479a0e8c66303a159ceabf92caacdf124c2c753dd9032164c894917a98ff007cb37477b8ef60cfa2c7cc7f0b12163c9ee86acace31da4179566f80ca04628c0c5470bbe4602b36c22522b54c2e2a2930b25cd59ae1e883a0acd30b841a65667809e01340c753f9845a)) (q (ReplayFast.packedGroup 6 0xc2a2cc6452b510c2e1859373a3721e341b18a868617191400b91b9112a352c3c684450c6e152c3178a87061651ec5bf95b30d264dcca2c55b3802e18dc2a5862f16fe5e5cac88692a8b356440b39458912b56cc44a547b802e1914317830b06254dce06e8217002e18dc2a5854d0c5e2a1c5c18b7f11da23c4477830b0afa1a4c94b9591027e510a185c5af0b4a491432186450a9a15442a7913f06160aac1548389017a061c9b9523d91262e128dcc893170a46e417286510d360b443c683550a9615345c18b7f160a16ec35a83671042207c63787e50ed248f498b51b986760b94449878d06e21a8416883550a86152c2a68b8517062dfc328866f0b761ad4410881f0fca1da440491b9037648f62ae82f509462d6a8dcc5af0b3a48623bdc22d0ef5352e2228a4491271e3435c80170c6e48f23c6c4452efa1e344498d4a98df2a1cbc38b7e9127005c69991b90c8a18bc4498c6f28f656cc18892ab020205f40c3919b196e307c040813f2ef30344b6980b0a8f751ec5434893a8f6005c69986450a9615342a8862f008e0c7c09c8cfd03fe080c151913d227e081460f8d1d061e358c0698893155215f494b547b802e34cc2a68551065251ec67e8203054644f460f8d1d191e0aee04382baa8f7005c699832b05ca152c2a8831f18de5e6cbbc80790282077ca3d579b85ca005c69986370a961544317810128f6077c6b1807d0ad6354cbca8692aef304a40be8187191e32dc60f974d81a25284b69c70d2d8b1cdc0cd51b9809e0144bbc478d8f1a31dc2ea8a8713da0d5c9988b0498ef5e6c5c2478daefa19bc2228a450a962dfc9988b0516b61a8416a865318ee140427f8b3d16e2124c3c64c77802e19143178b5b0a962dfc18781bb170a0d6c9c189ed2c3e2cf25f3cc69190a15ac63b44458a9a154413e8203088a0e1cbdb8d00888b09f42d78645088a0d44bb9854d0aa2080c2a58b7f2da633641b192a72d89111613e854d2f6e4cc41aa86452f464a9c2a68b830cde177c2a58b7f04fa15441018d01071a2f9c2d286430b3a27b411586e1170a1ad4ba688210eb647f414691b9088a18345a6938109022dc42018b3caf47005c31b862f0d1d5de6637831f19f95d9e03d807d06715d4e322862f06da5d4a650d7671b15315e62b8cc0802f005cac880170a9650c465057759b5e0fbc6cd4ca1aefa025c65054498a96153ca2457679b4615ac68454118a96153c27e83b698af32b42b58cd0862b16ec326941125cd005e18a801712af0c04a2040178a96005c5bf430387da35f200bc54d2f86025cbc8831506062eec00b89569777052cbb34303af86025cbc8854d0606255e5c3856b17050c0e2d2859d044a1834305807d2f86025cbc883150a9a153c345801707ba0c0c46e9454812f15342a8942a802f15345c180170c860c5434597c312ae15f410680490b5a2eec28184f902ee05bca2c977500f601f419c82e506d65224a378c9f18ae03f408789ed167a1c7c605809722d15dd62a6854f07ba146c1ed4bbb8b5a16742a6854f2e760fcc24083da92af1ae418a40178b4a167430582252f8219846da854d0aa216742d2860b044a07fc18a97730c1203d431b91b72f86152c0a9801729aa254400c919b2f221df44ab856b170f35e42ab8ce8862b5f146da831528da5f146ad8b87062a5f0c2d7859d1776181c13989ed02e65dd4125824d19b52eee5dd81732eeb152cbba8bf4977716b42d7859d012a09e421d89ed049a5eb459e4b87862a16bc2ce8ce71a9e05cc13c97a718050c56be297c30c8a152c3178b87062a356c5bf97bf19ce313c1788a86970f5f142d6854b0b3a15342a8913f044607745dd86071afe0b0c21d9779177e2b7c52b8b8703d65ed468457798b5a167421d8d7d2f765de25ddc5a50b3a18342a8854b044607742d7827701de0254370977928820cdc01f91d32f8e5e8c5dd57c78aa2152c11181dd0b5e474c370977903762e149c18b3caf472f044948b870b764b9c03f8821090a1e94bd157c58d16054cbe186370b4a16742a685510a9e18bc304860b0d7a46dc11280f503fe005ca6a801900621df44ab8d170ad6365abe1cdc10d1636babe0c6370c5e4512bdfc55719d95ef66e08d870aae33d2bddc3a716795ee6a2c8cd0af6f5b4c52253318b5e4cc2bdacd05083a2fdab69d6d3158d5ece0c09140af632c141ba8ac6af5f152c2a89770af5b33ac5fa841d19cd5eae5c297a9ac922c12bd3c24d13d95e962d2859d0c195e8e8908b96af432ff46a7841d1aad5e7e0ee830104ed5e760508278af372a1c322964906ba2c1495389ecaf3318dc31786929a7b33ec2b58d3caf2f336c2ab8d1e8e87152c2a8803f04421d0c0ee57958a9a153c26483dcaf2703c4bc1579199b2155c6825459a8b232a2bc7c16524b95e362d7859d04ea0b0c16491b0af170b4c1ac82f2af1301c403486370c86191431e862f02d2498abc3c1bf13d95e160b6843a9a5b33d4696824918255e0e0be81a6af0305d4187577f8c6e190c322863d0c5e05f4931577d8a9a2e0abbdc50716e15de62a58b7eaeef0da458057758aae2dfabb9c54b0aa2098cbb8c22103b911362f6844cac83168c2d5860aa66b1974b209334aedf035cbb6c13b03355dae201840516595da607895c4a4370fec90d55618b365582bb3c30306715d9674e84472195) (q (ReplayFast.packedGroup 6 0x190c027805309bd31d6095832f098e1bf2095c005189e31d409586fc98eb0cbc0028c4f007a16b42d786fd009e04040c4919b02e6024a37ecc750dfa325a437c32110dd1bf60028c4f02d21bf465f4ce7809a4c8a601c7232d891bf609b8005189e05d40b98d4f1806035c37e948319bb340ca6e4c3587f613a2612c1012335221619e8afc865f0014627832f02e6300a197cd81000a313c6be814d02d232fc06b8d870d16361469d8219027e066c39b873b0e461dd4197833305ca04623bcc54d0a9e5d5237ec245049a092c67397af1a3d0cbe0028c4f01f2040463a832f28ad001600286fd1a76043410a82111a3e30ec67340058ef21bf469d813d000a31d407d8c25180630d40878d4b110930d637e8d3b0a96154417282ed05d6339c6a7826f03c130960028c7501f61de46bd86fd1a7604f408685a50b3a036c442810f05da339c61d860c910b011c37e8d3b027a00d461a871e800b1de46bd8005110a1c7c66e86fd1a7604f401a854b0aa235ac68f8c2519ce325c07e810f05ca0bac18b81e11a9e34146c2824504de09446018d031af13096442871f0dfa309469d4d6b8dfa34ec0868c3b19ce3096a3c8c96800b1bf469d80cd01c2035406d80df1a3e30946018cbf000a02240bd8d05052e0312442c7791a962212679c21d052e46c2442c0350ef235ec66e86fd1a7604f48b480491a0a1bf469d854b19e60c5c67382ed110933ce08686450a9a18bc89f831299bb0f8c1f38cdd1af91de637e8d3b027a0434322854d0c5e325c07e8cf305ca0c4c0878c3b0e32347c3868779184a44fcaaa8d048ef303a464b80fd0dfa34ec09e8cf305ca043c3908779021a19143178313247a15349dc913f1a0a096418f8d6b18ea499c6208cbea4cf325c07e86fd1a7633cc172810d0c8a18bc189813d021e1c6c39c8c3b1a3e03740cd4cf3992e03f437e8d3b027a33cc08787210ef248f437e8d3b027a0cca6bcc08501b20262679cc970dfa34ec91e813d021a00d431b86430c8a18f42a5854d0aa2153c31782ed05d6339c6a7803f1876077c80d81e1062e09bc68f807d1b0a09146828c0301b20124a4087070df64ea46798d7928b6498a91ec2191b09486639d8775027a08441768332a37309d41b8489381fa224a8a9c2f1021d352e6bd80db01be300c0b68cbe98ef12c44054895819e5b623b8c17b034d1bf66c3868b1af90cbe258854d0a9e12d46be96fb1af10946024820d0ded00160788005063e0c6c63a8c411ad500160028d7d02a20cbc902825118ea4d640b48c4e84a305f40bd8d6b0dfa3092002cd870ee20014099813f027232fc63a804f020209440bd9204800b2254303800491e3002c04c489598ee1dc401e820b009216b42d7854b0aa20c7c18d8c751ad6013c08092ab233623c40c38093197e309464b8d7f027e454ca509477261100166bd83270c8a152c2a8862f112a0b9400280df01b632fc6018d7f02d60c3a63bcd870c0e51d23b8c32718761dc418f8c751a9631da8a9c0d101ae309460181870532022406680c498ef31dc65f832718761dc418d8d6b189e339c17686450c5e0c4c09e946f0416012450a8299184a03448b54d4b9b0a33ce1f1830307d23376bca8d7898ef0c9c61d8771063635ac18f8c7518df03c4620c1432f0530ee322862f2ee60c44a3f4771989e04f41058ce703560bb40f6874b0ee20cb244ac20b28fe339c0d581ed0e961dc444a8cbf065e30ec627813d065930eea3f889502d232fa44acd7b01be04fc67381ab28ee082c02481ed0e9651d4376477781f6499a197c2e528fe339c1768894800b082c024832f0ee21ddc3a581ed000a30d6a3a916891e30c7c18d8c751ad6050c0be8128912b0ba462781671a9d224e09d810e8f1b09349bb476385620c2c15646fd8a9a154413e8287040634122a1c13f068303743b182b68657034406e8c1c857716bc2ce979c84a300f4bc7401786820cac1288373148a0aec00b4445809a014415842bb8b4a16bc2a6913f28fe0aa200bc2bb065631dc56382510b5e152c2ce854d0aa2005c18d844519be33f48a98c6e888b0cac2228341148a0aec2d7859d06e20b0c90c40178576152c5bf832b18ee11141a0825106e6291400b8d3306e20b0c2d285af0a9616742a685510a9e0aa413a81ff015601f46a483b32885111612883730b5e19148c64341958e09441b985af0c8a0d02195cac704a20dcc2d7864506560d061ba918d16090cae522825106e616942d7854d065644fc15482c32f5d0cae00b86450c5e5e0418942bb8dc25e8a128cac7088a291415d88930f1a0d04bd188ef28b215345c1866f0a962dfc5c2864d0b761a6c478830b2ee60acc1aa80170c6e19142a1862f0d6a208440f87e50ade181c16182c5058e1a4c91f89ed112a15f461a8313150e31bc1688c3b19ba15746758c4104a2202419580fd0946036c37e4c35829a5644955877d2f22510c18f8be6912b005c322854b0c5e35246798d1518de0c7c18992ab19090d062a58b7f11262e1415d878d06aa2c1416a86b5103244a419f822d058627b2185c54d0aa208740ff42bb9a960c2c9b9923d0f1a0d5422285a50b5e152c2a6855116fe2c142dd864d05aa225415581ff040a34a461a82bb068122563c68d4b26e6191400b91b9112a2a1ca3d830b1aee0e242d785a5248a15442a780bd022a) (ReplayFast.packedGroup 6 0x30048c68b011382062436c8d6b15d9004e0e180d7065603445f48cf317ee2fd40d5800528e630442ab8beb01fa1e64602856b0722015402d80390a96153404080130dd227043d08735031252ec1e2815d0a2630320e1c32b01be00142a585511afe071467581c30aae368a0e1c0df0aa20cac2a58d7f038a33ac60f8cf31a12013401d8089233603e40bb8d5700ae16bc32282591ada0d2c0e187410e8e1c7c3b98c79184a454c629477380ae0c849da41c383560164066854b2952070c122835d06ae02b42808b2684b30cac12c822501be071460f804d007602248cd80cd0c86191414c8a25182e042c8ad83f51b3509660e280df0656307c6798d0902ee355c2a8854b1afe33ac02b80590c8a15343178d3f061e0ba455394a922861dcc196825903d635b414c8a168f3f015c02d8c4e838b0cac06881c50c0e30da3ccc45716491b9600283a3170e15acbc841c5809a00ec044919b065633cc2a8854b1afe033431b86450a9a1b943fd80c9053220443cf8b250f3251440e28fb119b233a467180170ad62e76580837715852c962a6854f2a010716002879f0aae022406686e501920cac3fd804d0076466c67986370c8619142a5854d0c5e3094a2881272c0a3ec43bc8017038a31646218b2518a1071604487fb0c6e03340648fb1002e191431786432c0a00142ab804d0076466c07c8cf30a9615340e282f102ee357c67e8d53164b2e742b58bd4838b015c02c854b021e1c6438f872f0e8e52a40e28c8b1a22002c5ce815c8f3f1e7c19546e586561b943cfc6071b811b962a8832b0a9635fc0448d0d087a116422b80cd0dca33cc00286370b4a16bc322854d191632246308c99297606ac512856b0f3e1b648c68c9316021d4400b8379276d1b962a8832b0a9635fc044804d0076466c07c8d0d087a116422b8b250c8a18bc31b86432c0a33cc02c80cd000a0e8c2d285af0a9a1e6451286d9231a1b9400b80c504fa345cbc88557170e52ec671856b0f3e2c043a8837703e5345e2a589b50a1626f2512c187053203123ccc6430c8a31d2372c0c3065610f422c84570c8a18bc31b86432c0a16942d786d9231a005c37286071b2d1b96026803b0112466c07c832b19e615442a58d7f00aa1b943038d168dcb00141c8854d0ad652ec58087990dca338c1bc837714491b9600280390a9615340d585570dca05645ea4b258c8a18bc31b86432c0a0cac6798055000a00e42d7854b0a9a34446778ca3190236446dd81ab0722155c2b594bb13822f543cc81870dca46340ac8b249a1b0224026803b2336190c3228d0c989f313c08f4d1f87220f02635d5ed0239313e394879d07810cae06e80df0c8619141958c4f1a420134044803b233631ac686c11b18eb05cc0854c6b98d65144322862f0c6e190cb02843326d61754281432f840a085c10c821318ea346a002c0052b220cba63ec3e722d1308e1f49168865f308c1978daf041a025c6864c758b5e152c2ce855119b65e7ca20447fa22a5232197c00528925dd4197854b0a9e366c06f8c7528e20edc605841b193e53c438587b508fd31d6002854b2862308c1938d1f18ea302c19780052892519c6cd80df2eea01046a18d8f1afa106c64f94d329e231f438387030df61c34a4494cb28da30946168ced02ea0aec0c48d5b049a257a6becd7d000935eea9686f698eb00d401b803318ea2faa6a1c0971861347e6bd800498470014611854b0a9e0edc21b8c0a984736bc19780d70066308c002854b0a9e0edca18841b193e021404d87071a3e4ea46c74d1f8432350a683c00b03d931d65fa946d17f530960278c24989f037406b8bf89863012c0248d06984704fc6a14c1f81be525260bc5a50b5a51ac0628a8d831a119a113c203044d0cbe62780052b220cbc0b681692822513c03d80e5009a010431b85a50b5e15442a78a8d034e00c40c0817b030647c436c8c751b550cbe627832f000a010431b85a50b5a16bc3229449185205b40b79411289e347c60b8093183e0d44034807700f65e24613846b2336069c0be817f024e308c61886d9067a2e6c21f8b0c989f313c0024d7d8a96153c1db4d7b8a9e152ca384c4fab223322538c6430c8a29c2546c6430c8a069c538c17b02150cbe0028a71151a0014a2783f70a9a10f48b3832f189e01ec03b8069015e05a400280410c6e190c322863d0c5e069c0bf816d24c535ae1bb80169a9f0dac0ee4d4b826a4d5a5d1c43d0a22267a587c43d0a222e8a547cc05088e3032546c54d087a459c66084411a9529c60028a8d14e2347c66049f5976227d41ad8b0e951b00145478d4b02d251242d683bb0b4a02bc23585af0a9a2a346b697a50616328468482b1050e2932546cc530b5a1694057846b0c8a15342a8862f2f4a1fd46508d4f1a7e30ec675831305da2a326a7c54d122a03c4020816d2efe45026a5d44919892a3e00283e714e203542a5854f076e106c21b8bf10106026c38587b508f529c6002854b0a9e05b41db959108364e4460549d385e229c4547835b13a534ee2dd864d2379347e2a594309a0b1934a034c75802e18dc321854d22ce138c5cd8b9997322e8a627cd9f0882364237ecdab1b1e12d463e432f8886111c6c54099a72e0262095c3f52f2900160028c4f007a0cbc0958c75192e1bf40a0810102e649740c48128997f035c90e4c978c6e))))) (q (q (q (ReplayFast.packedGroup 6 0x49bc46d42f590ba06fc17a88e90a021dec01f8041116e0e9c3708ff685eb21740df85450ef620ec1ae86b51042207c40c87e50ed2440444c86570d3a19ac16886ff09460bd24a5d10924524402484d00d114d23f633a868c9157193493f489d8cd644d2435c2ad22e20a9a434c403256d216e28885e10c2521162e096de907723bc42283830ead20e628690cc906b0efc86847f5877e44ba3bdc07100da01bc03588c28ecb16ec2e188688cbf193c2e1877a8c0b020c06780992db1156632985588ae70f6c2714571874e44022b0c65f0ac1118e028804d0b6a16a4158444b8722017c3d0939f07810a7e14f85cb053e3cf42e3844b0ae63d0c0248f170ae20a7c2e391571e16118c6f1841d11fa155c7a5457380923c5c2b8829f0b8e455c78584631bc63cf41f986052d3e3c747a58f390492155c43545718b9a0a7a231c29f0b9a0114724829f0b46166c6418c81085a4daa227c33d02b5112e79c83f12d3d0a7e0228e4900923c5c14f80e701d2112c152860c88970114724829f01d2039c03a80491e2e3cf410085710c190a7e0228e4900923c5c79e8c8319020a7c1ea845d036607ec79e80491e2e320c0228e49053e0f542318457043a18321eac0c90052009c047809122b257ac1ed429f808a39240248f171e7a010c6418c81053e0a5c15182a52ac6117479985b7018e0ffc1cd860d08e60fcc22783d90ae607dc0fc8765089620ec03f937d07aa0544b3d444b9e7a112c44e883906ee0f543b988aa88970114021804b089617843d6882f0d8619ac41a807f09ce4df23b9c2e12b511d2622b8741019215c4206808f0b6d1d0607483f308ae52ac1ed46d980660114a3245498a924e64a3c42b785020ada090c0d52a31015609b945c802b004c00a805502da318a02ac01502e600540098057000a0e8c32186450a9615440858055024230f460c80fb01a632bc6bf830b19525ee46568177196e0bc40879399295104860b6801480ab00ec2a8854f19cd005602a80d9002a349409080150657181c92b42598c6e190c12c84de8387345418f8d488243005402a80db1b35005602a80d9019e036c00980cd0b5a19140e18cc5185234840a8804d002a0caca2583f50242089490b915b034e00fc8a491c706d60ce2090c6370c8a18bc195863d0a9a0fd493284b100aa036c0e1944b1b3e005406c8d21019e30a46798d0918f234fc18f80db002633140a880cf1852015c0668637034e06040908d6d2966326c392801701fe02149c987310a1652640ad432b802a015406780db038630a40098cc502a2036469085a50b5a119c0c19204802b070c02a80db01b234840678c2919e634240098cc502a231e406686370b4a190c322854d0c5e00541fa8ca106565ecc0d38d6d03065814190868b1b3e138c3688b9b15d10cae02a80db01b234840678c2919e6342463c8005074616b42ce843b0a96153469f831f15da2b341d38ada802b33cc684804d02a231e4002854b0a9a153c1ed8015242e01fc69f8221063e33ac6d18ca10aae2bb200acd8b18f218dc2d286430b5e191431780150192031ca3e8fb11b3e138c00b9605096a2c3c48441c380aa036406780cd07f6070c1958c1d0f32054431b8643034e060c36c432b80aa033c06681c306561d023a1c0050746155cbc89443063e319a3a0c6370c5e181c34746d989c613a2195c3fb0c0e30dc0a882250b3a013490b874306725d4c00c41c380aa03640098caf0c0e335202ac1c3180a004c5f8832b00aa512c0c18be901aa301c3bc825987e6515202ac32b038630140298bed00262fc406680050c6e190c2a685510a9e096425884dd00aa0fd45f583db101610f439587290e921c4c36c8be901a62fe460881972efe1fd4037803f17de2fdc5fa80872ada02e4122827d05991b66029801317e215442a7818114e202fc0618c01006201bc8d88bf706422262195c1c3180a0cac606944b18150d2e391811e8657070c602801317e2033431b86430a0a0964a7584dc84b318dc322863d0a9a18bc93283f51815070e5f686370c860eec02a8beb01f6070c28284e304b212d42828005072218dc32186450c5e58143cf89af0a1226b212cc4b50a0a00141c883bb00262fc431b85a50c861914317879f151e2fa40c086d92c0a2c3c00b41c3981a004c5f881c317d2060c06694eb1815070e02a8bed0386004c5f880d317f22fac02b816f17fa4d5c17282f128fe2fd20e1c0d5180e004c5f884b11816016e0a88c3480ab004c0b48bf08027016c00280d701a20cac0e1947317d233cc6088bf70f3230141c8856b00262fb45f780ff00aa09641e2846f28ad09662588c0b038b0fec0a684e880ab070c06b801317da51cc0688be9065633cc5fb8c110f3230142b58055009a0334322854d0c5e2fac60583fb242e30ec5fd831317ea0bb418f8a6880ab00142a5854d007e07144a540138386035c19580d117d233cc5fb947318221e64602856b009a001431b86430b5e19142a5854d17de004c01e814100aa2ff41a88b01067a300414c818710b649ec26c921b044227040e2c55717e901560e180d7065603445f48cf317ee51cc6088799180a15ac002854b0a9a5dcc5fa855716f5004e06b81c317de0cac0688be919e62fdca398c110f3230142b580cd000a18dc2d285af0c8a152c2a696132ee62fd42ab8013144a) (ReplayFast.packedGroup 6 0xce292ed3fb0f6d494e2af92d8a48319cca9f47eb86f61faa91ec1751bb148c601b8039062948a601c803509511e9e3d39100884700cc01c8422a44b2bcc1ac8a76a43703fc0ad5219863e4d6290bc2230cf305140be8678a42b522c17887470e3e309200cc0192435483e00c977ea4170064b005203803256123bec0190ef9480600c96fca3db006491851c180325b3a8dec0192dc146c600c932ca347006494d51a18032504a8cfc0192b81466e00c93fca3070064b0851798032580a886c0192219457600c91a2a2b700649125159803256228a9c0192a79454600c941ea26b0064aa7511f8032485a88dc019281d445600c93d8a21f00648d050d78032447a866c019265142e600c937ca01b006492f4ff7803249827d8c01924c53d2e00c925c8ffb00643fe469980321a6279ec01924153ce600c91c09e6700648cf4f1d8032466a414c01910513c5e00c915080630064018407f803201fa3f5c1eb0fd53c2e70d82491fdd39262f496069c4f1a94b234de38032190417082df046a4cb23f5d1830fd614626cfd3010d29366e1b1830e9b2f127424b83e09b171784334850d0d86443cb764d8780320fec9004d85827204722bbc5e70aed3606329971a983f012c60f4d7d8d3e4b525f4cbe927452c961908b24856f034c15b405581fe01526bdc2d9266935e6323915c9adb00dc90a4d6b8b7a57ea6afc6532e1d354e28596f69a7f1a7cb8e4d258ca259c2690c64f2e31347e327970c98f3193463c48e38096238a441d59111050f5e29483d69a2f1aa497b4121808a0482688c6512f152e8e35f8ba29a1b0394bd94d09880e514a67ec50f25b9309609a8c2499d703f4a47441387ca347a060c413018101061fa804099d3081ca8d4ce78a465bca01ec6dd0079336606894a0995b153cba24ca18702545a64dc4992cd5326632e92fa991719749774c898cba4f6a187c65d061d0c4632e8310853f011c14f4c818c5a18bc318862b061131f636e91ec98f31a6c9854c678c9e59ba630c69f2649314e1b1964298a317aca9d4c4f8d3657d2621c69d2b8d203e328880e987b171cac04753841a1d4a61bc50b21f930a6a6185392bcd309607d810e983f037c63e4c1d883a21ca60bc99112f60d6c4af4c07932614444c14c058dde441416993d30b1a0cfa600d72d24fd2fde00c90d697eb19f4af84bef8b36168423544df8cee137a5f6c053009e125caa84beb80ca018c0d34be9803217b489f86752b4250a48ab865d24611526a8693a088cb06ac2a4445f88ca117c2db4b2584fe082400743138cba0c4a576c4c7260928963438681278d25fe32e88dc89ab0514094812f09aa4f1a01dc5cb15b60d4c2a6826922ea4fc401d828f22aa505a4bbc24b1af1031e92d80cb018e123404785ed2a8523be21e8ba3133e14244dd48e9896a4872471c3e9095d236e0198d7a91a304f490c9160801b1c4c3ce80b3001a0f02465c20f04fe546a45bc21f02960bec19c48a78066036c37c489987d600e406f813f0ded220e0a683f909d21a24341951306124e5424c95208af7035c06f8e2687af00642fc867d07ae15ec896974f03f2470492f812709c521ce06b94f090bb0fac1f790b88fc726fc4bb837712fd19e6400865d2dad12be01b9352818308f40608092895312bc30c84a885eb006417a43dd8032480a17ad2170d1d02de2f995b728524b82036c5c72ad101ae06a8441016d010626493a1005a0f7201fc31d291900ee2e585e7003712243044019808201b401f864d003600ec17a88ef0eae478400c86790dbe0e1428285cd100a149442e88cb11a20d6c98e40418036229a01fc06b007e01043f192b511b51f8e2e388da80374034035401980361b7c00c475d9c3e107484f40718b6a10ea035c06b110501be1b9920880db006c474406b803623a401d88ef008249bc46d867900361b7c00c85cd00da01ac0378071144a230a33cc01b007623bc45b86df0fc517be9f381bf22521d9a00dc01b164d15868218e0d049a3f7a00dc3690ac20bd400d807110e617bc33c85750dba1d74a1c8385241e14ac1ec487386d20d542b085c90dba17a430582b305ea21cc47188a7113208bc9204561807623ba1b2d6c122f24ab201ec5c90bd2182a01dc03b11d200f41aa8b26807b1b84592803d0bc615844418aed06ca229c9fc88988ac3158446d8b25007e06fc7f78be906d2229a5f4c5c9007a2c9411585e306f24f9c5f487810cce1d6c92988e297d30b4c9c34bd586d22c9a592cb25007623a4593c5c90cb25242592c03b11d20dbc42e4b0fae7a5cda576c5c90cba5242574c3590f930de43e44a8f8cd22a3a309c6690a1e184a56dc5e72ac91f26117975a8ef70d6c3e4403b80761dea547c50f0d8500ee01d8898944b20ec42e476586f24d0201dc2f5007621ca01ec2f510e500ee01e91c510561bbc95988b7008249bc32786ab0076102c2e5843b0032181c35692ff0eca0d54ae8403d807a19ac32782f510e62344441837b05a259ba01eca250cba19ac32782f5007a00fc43988a706f658b488d882b06aa561a512c2d506ee19ac327966f11a1242632785c1252644da41dc3a712951f8e2e5801885eb1f8c17a877b1076217444c8a8f144a23a44848aa78cd64f72547c6530c9e236c2b088e8944b0bd450bc6e12e9526be33a914485eb010444187e305ea)) (q (ReplayFast.packedGroup 6 0x4e443838e5b1cb239543cd8745042209341e0801103811c2e731816908e61a8c2cf85b10d4e333c2818173190e106c5f9843b010a036c8a2809b09921c2c66187b519a610fca074e6382e6398a38bc44129961c5c2094e6382d204040a0946f1f9637dc7aa80db025a04a425881871cc6110ca728d0f27223ef4388841b08f21e6ca7d8fc3078e159c89e8f9aa8df51bca38c187255551be239816902ea3f2c7318fa31bee3d5484a844312ee4e5ca714fcb82d23f2aa33c65d05fe1922a32c2652b91403e0be86790d521a941c44fffa8ca3ffc10b8209201d3ffea328fff041a40e2a32c20b043208548034fe385d60bc47f140b5808a11041f380b4a8bb051c3be52c9843257f23c3c77d25910a5e14b8721843a07ea1afd5e5067a1c843c3835e865b04d418e803f29d20cb2a2dd311006135e61708d7880130a040044e4f810a020c72746d385060c8400446d18da2061436954559c56107486154539cfa11048285451aec6110c21f8e9aa4db084410a8fde9e1705bc59345618ac249b478554498ca656aa8bbc5c304561a6c20285e522ee1eec3e688212476186499051778c46185c8bb54438a2217842e0835b045a440c359861d18862082a1ccf33074200c294fc495253e5b2a30dc35b045a170c30d833ea3db196c8f652018dbe4802473c67511cd50be118854b0ba616da9f9d0c514811dee116877a91e344a487682d506ee4fca3a3c65d2c8909562b7875b0fca09549c8828a8393170cbae41c78cd2143c3634019809a006202ccc250e3e1c243a381c9038e0164478426184c2507e0d781daa753086401a813d2751504e2d685a508d50f0e22094cb0e2e0f0aa08c0ef07ee53daa07c3ef08f502761f28391088202741e193fd8f421c2a9fdc29724d14f7607d9456a677054427451fb805600941214755837e47ec3aa933aa7b717e4b6e53d9836a07fa9e9cf4d064240d2503c6bf13fa281a54dd1072af1281e54d8a0693fb4f4c285850f13f94f4e504850714092b8e33586670cd22b8a9dcc18f0326030c2974b21963e141c59053b581ce01fa9b9c9ad26e626fa4d8c37913614e7e0db8243004a0b8a9ccc37711d94e1e94385051f5d4df60df92829ddb06c40f045ef85a60d5c2f74a9f943a3bb23d3d6c1074e1e9a54dc51513fd2a6654d850b0a1e2a6254dca9f0a2a2a6a54ecaa51546141c54e4aa98ca6195c5545373ac9e26ca50ec24d0aae279a4d8c377143926b64d689bb0a0e26c24d6c50f0a1626b29abc6770d192ac67e08dfb29ca399a517c53921b511162d1859b0889288e01c8037006638021baca2316462bac1ba8a5a9447288c517837b1561288e1bc837714450c8e3358322a68714449a14ba98432534a5d1cb9b175126765d1850b13394d4e03e807909d12ea65cc8ba917a54d362ab83ed27094d262c5861909dd4d162f5942ea23b20c4379911ca68318843e7968aa66b19441ac9706a65b3f9483082ed1da14ca616d81dc9b370b646cd520b882a482a992c52323414c8e0398338a63b0774187530b8bbe58e27f5ced705da3faa984c1fb25f7087c34752f789264a0e1d39283267518a632b82d30c514bbe6fd8fc1083a3f22970cbef0c1d4b769378b7ea5ab06540cb81a302592b86335866915c14ad618081daa3d703fc09b833d23d6066a94dc39907694a4e042815aa4f708c4b505267844a088c1385263861e0b6c0fd4b25964a52fa68cc0fb291d067e18e819f1a323612930c0db29e130161ac8c04a4bb1b6c93c523dae5e28641bb8a2aa46303fc0ae52298a96196c3244c6b8c42142cb1d400f8a16188436386c90f9e4d22005c5d32ad10026104800f0e2202c4004800b18d545160a694f49d8306149024bc383264da40c84aef84420c3a476c66b0c421f3c285869d092613bc2c885950d965b9441548e18cea236632d868e8f070fcc22b95468d77130c297462191b2238435d86b906aa142c41888c90f061b1c36486210cca1764bbb88e78cb245d49f895f10d1a0f761fd83dc91c32c9c46cc50b1062208c47088e711da472c36386c90c2a161c35688d891db142c418934c91cf142c41887dc91c3142c41887dd0a1620c436488311046142c2c388e1268a1b1a470c50b1062232457748d995ca431456a48d58cea45d445a9144919f0da428148c98bb65d42460c21b2bd10266a7180830131023604680ac917708dc05091f0916b087491b46eb80921bac6744843880e506c07391b508d51f9634f96c68f7310241d044fb863e0152256c033006e00e401a8dcd086e3b02211c8e10846239c3708b27006600d40bb923c884712b446484fb084613f445a44238b82108c3d288210f71108e211910b11751ee62e093d1118113ee46784ad1192235427d88ed0cce5b9c46044fb8dbe201442144ad91aa12b446c803709f622d491888e70f724cec46047b9916a1f848e8928509fe233a27dc037007213ec18a88e689f700dc01c803509f6233c4608507092a194c25487bd0f6e1f948e8855d0b1613ba256c83711aa12b447387b911da1b6c90047b99182143c92e9228895b235401a8bc3119e12b4476850f23de20b43ca9260895b19b48f085050a4222ec1df88c10c9e124489787b909594986460864f26b51ea620f87a910252f0e46a8507006a4984460935b0f6e1e548e88bc2a4c3193c460525f8446) (q (ReplayFast.packedGroup 6 0x106c25884c910e631ec38380ff0e4e515a088c0070266026c1e0827b0d4e1a8c6d08c5b01be36b41fa814d0b6605cc652850309d2303c345841b099236f46a38873053e04fc9648706800f04cc1e0827b000e04443458dac822314e43458d9c800f04cc0038d470a723502003c13307821a9c35285b10b4e0444003853917424dcc23691d701760d2c0bb82ee8697043435386a50c82356418882eb0a910bbe29c8c0901ae043432086a90d4632740bc82ef2906091455782cd06e2088418942ef82763372003c111026604ec01a809b1b42037c6d683f5000e05dc6078ca505de1c1c27481471b7a0a7c96442ef983a49845108d82800f037c09d80351ac20bac0cd94df0e76001c9648dbc822304cc09d809b09620d2c6d080df1b5a132464180fb0222358417594de822303ec09d8177181e3294042811f2726352c39282ef1a061c6c60e9261252a04421a5c4b10d4e1a8c29c8d9d099231ec9ee8d4b0e4a0bac6818d5902ee302464e850301ae5442099c09b078209ec35386a50c82331c6678ccb02660d2c06d8bf302e605dc3458c87187e32e41888cb519d60bac38c87230a9212c4264880b18c9152654c8a9c82670fd409985492a0a31922a4c1390d1632d21a5c3f5199e0d2ca838c648793051c274434b8f120fd466383c906960fbc669434b808e152461f817309d22fcc64384b1276603fc1a54549808e00d437683cf8e4631dc27443c9808e1e2466386a70d46053461f803509ce140c6698ba108360fbc21e87f0813716c42d384670b060f2431a863f0d4e1a945d184e3028e56bc2a483c104f6026c6638d8d079e1be448689190ebe1f4c10c8da49233190406680dd01ae034403f8d23181230ac110868b02ee51ac1878d59057e4db2486c13f0fa71a2c6a0475f809647a237cc035006631540b98c08879f0fa46d2409b879218d431f85b10b4e119c35386a50b062e8c27181472b5e15241e0827b0d5214e4661843f0df21d7c3c483cf0d1632d409e8c3f013605d465e8cb9190e0cf4589850b16191e263458cd3043232d21e7c43f079d1d7e32086a90d46033460d80db01c201fc5f98cb1044a08840b9817728d632ac1878c3f19720afc4e943cf87ce012c35386a3079e1fc237cc6a70d4a243428589188b070f242d885a708ce0f0413d86a70c6a1a8c6678da11b26037c557868b1a8e04fc2ba8dbd0432140c20d85830b6700d40198c5b02e6303a2c1c3e700961be43f887d30882160c619856b288a344a2a4c63f22561a8c1e0827b07921a2c316859f07f2445c1f1807d0b62169c23386a70c821d7c5d0804b199e36846c18dbd01be00e41c88d47027e086402f87890a06106cb9d843b2bb205cc0558cf10622078a1e4c5b10b4e119c31f863509b22e846d643c187821a9c35285b10b4e15249b98ba308ce16cc0a883c88b67014c0b785b3034635741f88ab1155d15261e085b30a9236b22d9c6a70b62167c35197850a0515260a894f487935d7c27443c1945a1524557920502f60f241e086a70d4605bc0b68d6117fe30848bd83cf8836140a1e4ca2d02d22abc1aa85490c7e18d4ad786410b6616c42d3862d01e25e4c9028ab102f6049c03e84e522560f3c34983c92546452489f82b1059a5674132809300612ac607883550c821a6403f82c904420c3c9b64a2d945a0d5431a863f09c613741fa95af0c8216cc2cf86a90d4605a40b68ab104ee2c849b691470446480c60b4b2186aa16cc2cf82770c822ace188936c956305b40b48a2d06aa18d431f84e309ba0fd4ad786410b66167c34c87fd04420c4413c936c955f169c2cf860c945b0f0431f863509c612c40b4816d02de31246388bff192204d407d8085023e1c9468194f324c23544510c41b29f51c2e1758d4a8a9318fc31a814302a213721e0cda10a920f043858c9d02f606046b785b123ae288419e816f1ab128866d08a2118f61a9c352863f0d522acc5908321063a5a2468593011a81288635386a90a1626764ce8aaf06f628b24cec37706f22882477c5090a222dc2385cda10b62169c23685498a92142428886a50d4e2dc22a4cda10d4e15242858b428a931a945a643c19b421a9c352863f0c6a16c42d389ad0a9213740a894ed078115260a194ed1b421a9c35285b10b4e0f0623682ff933a23bc4d2427b9b52335c29c8dbe84230fac13d409b82d2398c04d92ab0382061c7e28f571cca0f9c22094cb0e221e6c8b784b10782547c1c78fbf07f20ec40b9841b272237e20e0c1012741026e38581011cc6524c0b4897f02e656c404d8dfb1bca2fc42a492ab1be6061c21f8dc529961c443cd82112a3a547c1c78df107f24514260864905fe548204dc70b02ea398c0b481c101362ac40958cc0956337bc20e81732556061c72785491561393e0c3917b1cbd37be0028fc10a923eea04dc1691cc605d438581c101b605cc080814108e6026c20e8def1ea6021472787030e1a04a40c394bd1cb9393e7a98005020256c44bf9493028252041268f9505fe55d4324409ba8e2026a3dac59d0b5a10ea04dc43f02d2398c0ba870b0382036c727809b0e0e1e6c108951f27223972108c101028212c409641c181b60404ad882e512fe524c0a0804f2b22451444184b109821324324812905fe45740c38e4f0422106c8bd8e5f07ce10fc0e042118a06463c3ff41c18136) (ReplayFast.packedGroup 6 0x20648e8881f0f2a193c24992ad094e2d341d1926f16fe3604b9c8b3ca5b74b3c3ea52c78ca24afa873c53d0de618825ebc5db0cce439a551d27725fd2826134865b0b8e0bf4a5388d8903716ec4f342fd80da196c93782fd25b518662858c8510361f5430c8615259d094e12988c892974b1c5518a0912962f5a963c493094e1edc3ca91d1103e4ab435a8bb29b47170c690481b90363216285853a982300141d1947519a2368c60894d319094ad6a4d8b789bcb548c9cb8894902301346f247fb880e5cea206c40d01910afe02680e70ff647946198029057e5a0c1ed83711af220422b9c0e70192061c0148572a4ab0d9c1c5524d892e13e214dc67b0da90a46148829b0b6d492e33b83dca463013c09381871e95483eb9d8502a3b718dc32186450c5e581428186370b5a190c31e859d09c605d40bb973b0f3238f28c1c12723050cb681d8f1f1d9a0cb482445b1a5da1aca1e1c3e70785167e2cf85b10875044691e97b10221475e0438c28a3470e441f283c4a3071d1ca6b517b8a7206728b5d15706d60c5a8b1c50928090036405800d0e514566885850285df21cc68182eea2a703fca2b49798cce440a4bac9750a2225e26f1c6451bc5445e068819c9853037c61450cf8302483a64ed3011939432634f960891cf172447350b781e24fda5f4c05117d13c4e10482b69b07360c78947638b4a1d8a37cc13b0df14296103956aa10f17acb5d4ca184464ad264dc5251941103e2078c9aa10b0d8c8c148db81ae236a33ec67d2345415e2da9158a017142c7e54fff90ae214442788551f97199c9714f2188d23c84236805322a50bfe17f898a9f8b139cb6b4e3f9c7e3f0e5bc8b450a2e2da27e0c52b23b53efeadc94310932138a7dec3470b6d3eee0c784c703293e6e31596289f2b111c8284f57a0923c7c18e903a9e4311a49268f138b5a16942364e638a5211a20dbc1b7070d23be4778e629ddb1444b534eb187d247a273cc80b1ccb1c8c39b976c9cc75a9c5a641b3a6aa06cca924e61810e48c271ac5b503723ce2503c5f92cbe557a4fecdd72a4638d2160ca0713fa283215fc2c1057e01fa72fc387032932769d1820305b60c3a0eac2211cb9002e0ea800a87a7014ca6483d3193939766e381e29cb7196435e4e59a8a25d94bb14e5781aa038473e4e1981b2036c82a4a99a10e107470c47898f122a6272ad135228d336e06880d71b95332e42e81a119b6332a2fbd2090bed393e0d981fa9c97102c9814e45833605844394a219442417a71fcb77168a2da46908b529c7b18bc32286431f611e2606e87889b7f36fc05291349c77175c13b4a21a01215ac828480d901a2882375c1ab0dd5382e3478105061137ee398815c9bf327941ae8a80836f50d417181b7055537d64c28991121226226f9c21523d137c6b9a905e9bdf44cca754ded87ca47a26f2c0e705e90bf617e92c6801304e400440718b4601c26e9c16d277d373620680929b8f36fc1884dc5a84259a4a2d4dbfa6520c323b1c5af0ec532c63228643196136f611988289b5b44d41884da9988a518a67bc06900ca13a2004c31f001132ee67b8cba8fa7011c3e94cdb90ba336c0d04da587f256d26d0c4070822140a6cec42323d1364e07d938e84d709ac92a4d8d8442303a6c1d44b282535be09f916a9ac316742d782789abb097c13685b6998b16742d782769983166cb2a4c1987ea0f7a04ec00518ae30646628cc1013a2fc26acc5450a8e2f826a8c35d13b5351e40f931716e93506530835d13a934a679090610642402a691c5a12bdd344e7f490910aae4212685c03519e304ec8f44cdb87da0fa485b4cd7a14a2d2a669d76d22c6531a667c035007200cc6e94c7ba9fa4e9463d4cc3843e4f62586cb0d1985332e86483e5217d1f4e02587d2998f08141008ffe961b03745864cc3961a038406c8df4997b00d401b80331b992fe6002827117f234746948a1d19b532e618e8054996b021c3af4cb182163c72655c54f2495329606f8047026e5464a87479f896a03fc3cf4c3f808e30fa64ec1b50061217606f819d0e761cf437d8c1f10b931560238c54901b037440645f78bee4a82510c80d01c22882648c71b0e725db2643d38d02b5320e77681e118f715443244c7785d64862632c2ed2431316e2b58a6898ab012c0248f12987f01240228e3e9847011c6114c3380a2087403f4c2b8a72415a517ca2f21c1308e0228e3a9843036c0678e9c9837036c06f8dfa9403037c500425184a24022607c04d276930267b78e0d183a41325ffd4d501592fce028807e84a30fbc1284ba1844208941864b258cba0cd43494b218ad60fbc1e14b0d961a035c06f8e0a961b37b406d8fa095332a6472b80cf1bd92ac602680e300fd28060688e9c901b28044068e78955f25ec1bb8992953b088411283128d470fdc35148e39c7a392c4718e449533035c0688dc68d4703bc3514a2d8be657c23b8c13b0ee128860698e6093a70f9c867491980a60fc403f490da7b244fc8a347f1826e2c923e9c0451c891e2606980d91b891dc609a8f048ebf5b4c05946f9826e3ac2351d4d52a5116ce2ab85838492279a1e0c04b18450d2e15193a285df1ce4bb7427b8e362262099c14301ca1dc2088d23d1489026e2e99232800f1a9c351809b0266001c08885391b3a31540b983f5029a140c2748c09193a)))) (q (q (ReplayFast.packedGroup 6 0x21b6201958a84a7277c4628a7b16ae2d54b5482528eab00f412a816f0cee139432c86e110223eec3aa804f144e0bd23aac03d04aa05bc33b84e50cb21b84408836d0a0228242e488d5089a064429487c6889b09541b78b5b007a095422685c90566139c2728967058a0b1c03f886d045a01fc4368021004619641aa836d0a02225cad689050eaa25424b3c2550e8f00f40b7867709ca19643708998889b1b8433b86590566139445489d905ea0b1c518822b06da276458c86e106aa29d42808a0916121d545944255807a139c2728355089a09541618a9c8c33270c475425584aa261412a844d06aa1864327897b2e0e25ca30cc03d06e219dc30c86a7092e1d1c03683550b322c0c4f58b7d09fa08b42a285bf22b22cec9a18b4a8c33261427284e7132218644df895f0392259a30cc35521fd11364c98255807a139c272844d1546095430c4f21858a0b1c03f461989ca139c226867706aa2d6457b8b51118e4c6430c8817167e11cc1b889df0bd614a432e81c9000e28dc0618f2084ab1394273803d089a2a8c1aa89bf04aa2a76131881700da23ac45489c390ea1fb446f49bf858a0b1c3be807f15b623ac469900b11c909561aa84e509ce00f42268aa321fe0dc432e82b30cee0954327970725fe206487689bf0c0e17f430191750a52001c790804d0cba19dc2948f21017e139c2728c0f255e059c4e18a9ca55f14a432e86771e4202fc4e18649070e47e62608192a2eb2af440a800f06f228d24dfc65d0cee13944df425585ca0d545b7968f0b32290c249850b045a165c00786210bc620bc3e7963709de162c12a50ff96062bec40a96e715ea199c5edd0c51601113633b851f17da205c2264aa3a55e2d6a4e1c2db05ba090c8d849bf937e03c417a8067059926fe33b84e50cba266640883871f75205e16482cb00fd113624b881706e100f601e8369089a17a436f96212d86140a01ec44d007a26624d1c51d23c1266622685e90dbe182c8f086df0cee1a942e683710cba131417b868e917b14ac8f04817a41649323a4c677092e322c27e915916b22cfc6038a7b258e2cba226c749130a113427f88170e92262a3edc9991346144487f87db0faa1e9487696c123de270cac189c6902f205c3a4835513224bfc41186f3117a26048ac90ff130522f697f881921da172c91a8c07154647bc2399533131d205e2268355170a193c27e9159167a2d342e084770d5e20843d28d6b117a107a226c44d06d21d244c48749089a205c1aa898b1337142c4c88df5102a48d44c1481796b60d541b48b71102e26fa45ec3a325b9205e24989cb0c9e4bfc40f88190f2a474425392ad102d11363a489850e92262c3a489890e92266c8c5844d0dc2172445e8982889b142c20292ad0f9a1f3c31083730f5a17842e486e122ea25ec4c783790a8e259c2f6844d17b6257cb308980a317262c4c483552316142c4c192351beb37d44c0518ba55a1f3c41192ff1321266e3a48992902f0e8c4d2926f246a27146c0899a8e9319dc40b87490a3e13845f6910f23f11d2640b92ed0e920da4994918aa6931acc9a486b0a3172ae45a88b3f16b22d4c8c59235146e2cbc1bd8d52a6530d5498ccb51102a2d623a4c81706d24bb440b874926324ca455f8b45166a2ddc8c5864f180228f2994c81725da1d2498c8355260643148c593290c9e4bfc40c90ed26aa2ccc55e8c0114754d5628592f923de2ce2994cac516de2cec521837b18d54c6691a9303956e2d2c5a196a726311d26281881706ce1d2271fc51126062dbc5b6975725fd1d2640b843d25da0d543a489799c7e27942e18b768e931d2428885e106aa25e41b1930292f32dbc5b6897913c54c0eb1b87cb0f9e208c97f8ac517022a14335854705a235f2976cb5b102e0da45bc92af970a4bb45b847498b961aa433b835315b6179c5fa91750986132425f860d23821a14324848b0e920d0c0cb52998d3a199c95791ee97b71b84b614b8d8cae4a52506c677080a1a84370865906aa0db41b78501154a28345048b8d05a608b45ed85c52bb64a62307c4270c1d48d62e5963297b32f645f186531b4948ae35a85bb1a7e20828c1c33500fd45ae2dd8d1e9b4b124c91a92ac97af0f4484348178cee13941aa9303102e17241b6836f0cb21b8427f91750a02282445e87c7167e2d4457b8a7b13be2d5c5978b5505a608b494c85c52bfd1f1e34e8bd70f8e124c285976b09de1f3c8e888310faa47bc29d8b3908ee2d225ebcb69166a2d145b985171f5d1f1e57d89e316da2ccc5b58b43045a176c3e34817a6060d5440b856516b22d445a9861908e6205459f85eb218a556c5ab8bd713bd20568d386b1103247448768814902f19dc27286a7092e147c27e8bed09f205dc6d2920b24de0dc4691916b06a6205c271918323f3577434296848acb0d542b2890996ee2bf43279707157d15961aa93290926142c2b2864f25fe186448491f9103e206406f879523a212ac25392ad2eda0fac91545658aca2d2c2f590c51702176c333919d16761204a0445658aca5c948b18b3b0cce11cc2e5953317014ca65b78afb0c9e5c1c55e53038cee13945ad930306da0dbc37084ff150e27b42808b710cae2cf4504849326fa2dfa981cb7916b60d545c292ff10421e949768b71092e147c27e84f922b22cf46d28b4d2d824b72976c35525fe) (ReplayFast.packedGroup 6 0x94c272803d289e00142d6859d0a9a153c27382550a06483c34586df0836122caf1807f07b608141138535133e303462c8d9119463514666813d00960f9446d422789ce139401e944f0b3a16b49078503091601fc12a86070d16190c31e854b0a9a15443178677058e0d9c1b194591906089a163c4e5007a513c12a86df0a0605dc0b7817504a6190c322863d0a9a15443178677070a32c47d880bd058d0e162a68551098e48c41c2967d058f080c646425389ca00f42d684e70cee094c8cc924d098e146c0bb84fd02ea169432186450c7a167431782c705fb552430691e5058a303a163c8471f61094e01e84e5289e16b42ce8253058e1b7c28e82fc858f094c16342fd807a005c1aa899b13110b1e423825484a700f412985a52392005c2a684e5289e0d5446781772bc6197a129c4e5007a513c2d6859d04a60b1c36f82fd0a3b181c90742c7858e49e4129803d0a960954428884b109e1136429916b10ad0b1e12982c685fb00f400b918b13090b1e272803d289e190c33b850302ee0954af185352b5d094e45e82fd04a614a401e801709ca513c2d6859d06aa483c30382c685fb00f400b84e5289e16b42a5859d09ce0d540b78503241e095424580671152599c17e88c3137e186217ec5a50b5e49141c34253807a005c17e868b007a19dc32195af09ca513c00285ad0b5e16742a6855109ce05d40b7850302ee483c12991db2bc61134303812b070a0064b3e8205040630c47768d27181a31646a28dbb199a036409e83ed1b390bf633b803d0c8656bc12a42c78aca20f212ac4e5007a513c2d285ad0b3a18bc907924b0c15094e0bb923123b500f612a84ff04aa268c163836704a62d4c1298255134619dc24b82c71916139401e84fd0d4e0bf45bb82ff93ca2a0459a883b16e50bf6036822105f90b1e27284e7007a094c17f82c716a50bfe1aa82c304c6205c43c806d128e22a44a487ed12850b1e12982550cee0dc432e95dd059e0b1c57e89e5256a47da12ac25506d2094c17f898a883354e423542ff84a62d4c12988d704a62da427284e7007a205c12a825306c620fc1aa8493058e193c88889e512f22a0455f9351218a0b446a342c784a62dda12ac2531316094c5a982550dc219dc163836f0a5614a427285011412130c56d82530f8e2c8c5e98bad141a2f7212ac4e709ca00f41aa82c70a56094c294825485eb47fc41942c784a6262c17f803d02de19dc27286590dc220448f08191009e0bd4163874685ff094c5a9825323c20d544848b7884ab235c40b897884a709541b4825284ab095412984fd22b20bfc354803d09ea106434285fd0c063ef4262441984aa094c27e83670cee1394504825304aa13f48ac841905fe14743a484c315b614141b38677092e322c1aa89930fb64bfc40c90ed23de25c44b089c113421e9c4cb42ff84a619dc2728bed05fe493220cc67709ca147c2708bed05ff443c2d085a92bba1a14587425584a619dc27282550bd21b7c91c9279068a1aa446785cb161e16da15fc2e1068e46c212ac25308320954342894b007a180c303836306ce139c33b84e5119e254429a82bf05fe15cc4b18177119e0d8c1b386772e8e55ec0368fbf241e01c48c686472b5e3cf24b1c1770c0617f4342836306ce1aa433b8343068a19242db8dcd097e10ac56d926f1ffe49ac806913d037115ce2b98b5a92a31aa4aa287f9068e3fda2b9c3550ae5252e3548fc4918b03f4643457385fe26ec4e589631b46269212ac41906aa09542b985050cc637d22b9c25504a600f420c86a918a2233a12ac03d04a60d8c27284e708320d5446785cb118a252c12a85731079095633b8363119e172c92188c502ee13941b3835516b614d45548255074625441ed8cad05fe26ec4e58963134a45dc4b649519af2463403884731376458c4d2494b871a0b14163807f05fe3ffc42c441984a620fc20c48c589ce19dc45a85e717ea361c9f8483f8bd2472220cc16f04a6139433b84e7007a1aa420c86850bfa180c41f97471f76599c60782c524d214a405f967b201a46c41a38648907f0d9c35484e70cee13941a1834506fa192426285b70982126c0c8804d181e5ccc93482211c691066129803d0cee139420c8fbb102218cc8c694a50cc6233a20cc41904a60df41a283670d520d5446785cb2a8a4fd432fc65f107b4c6459f465f86c60d542b9ce3f26051066129837d068a0d0c2728677007a0d8c1b386a906aa233c0bb85cb2a8a490c9fa926b227a06e45ad8aa904aa0e8c20c844d102218c42b9444d9b9a0e140c844198b9614145c286b110461bcc29d8473277e18221c2c04f09821324093943884ab252c5ec8bb684a700f412982550d4a1b7c2f48fc10b92588433b92792472139c2728385058a0b1c148807f29aa008c2808418870b1b7c1c2923884ab094c36f803d09ce17a47e092792c42139412a82c304c6205c03688a910ae20fc429884b2e22214212ac2530cee1b7c91c803d09ce47842f48fc106e61a94272835506e219742628385059e0b14163807f1152213c42b865f1079094e12a836f04aa13fc226825504a619dc27286e10a0228243aac9851312142c4c08faf131911364c9825384a60dbc12a425384aa13fc01e8255089a1d5457b816f0cee139432c86e1102217241b6850102ee235450487ff1f7649ac511837304a5)) (q (ReplayFast.packedGroup 6 0xb8408543d1a82a37141a783d12ab1418e018900d2e0540c626d805321713b2ea1890ef1232459ca538eca8c5718ac31884dca0072cfc5978b5b16a246ac5ac400ba862002c48c4fc39f8643641f690bc9fc7459c206843b00ee496275ec035006e3af2206d61b081a10ea7e1c3eb07de43027d9cfb320b208248184fb3841a085c8014009801240fa720c4e709ca01fa477c8ef1f852bae02380451c81186630c8aea9d0f3ecc09d8ed48013418c7958e8700124052767cfe31d7e0ba4767524b9d063c940049010a48b0a0c7364807900e27b291cc21f22e148c69eb84dca0030e043ab4e77a00239da915c075264547960a193c8a3bf054c2744257837e16fc12b51dbadda449440951c9870e42ca1c2c52308224e042f583850c86446c2db511da23a465a3fac66d0fe9239e37085e711cd0bd61bc82f52d5916062ab8580a38747bc8cb8b48a3832d341df8b82a307460c5c24c61892a141c630480f901e28ea8d7c69d0bc608ac8d7518b8b8e18221d7c65b075d0e160268053070945d6291919e973312542498b4e8fcb1f94519480793aa0dec4e647e99732145c28a8b408fcb2cf41bd8ab48ed7151c2ef87e4864b07ac1bd85db0a8e0b443349175100e1fa43b584b5064943d611584050d3e462c30f862321ea59ca8c5c4050d3e48ec9c487cd0c3a4c4a8c1ca4306f62b128bac5e306f60b4498b9664a203170c98950ff8b82276a863c5f32ac942462f982ac9b130ddc55b4be58a8e4a620fcc23903f12eae32e90908be336245d58be4879b17c41e6956483ef07dcadb509192c61a42833c145279130be2488c2e9fff19a43368b829fd70ddc55e4c2f8d420b4c32b8c2e9fcf193c3288a7a9fab15149154fc5abc646d48434fc187625d9c34a4fbfa8b20df4b80846323813ef60e7926f075a00c27d8c06d1a4e1a527a7c6e10cc51dcea2c877306fa4764ba38417082a118c0184f3d8a0a0dcc791d41523413c664078aa49ddb0b5463c4ecb8cea196c3494eb9847659d271fc4270ae538d633882d51011383e2f682c32b4d2f263348bc89c0f3fac83247798c8618dc3bc4dfd836a4c226fac23f05be06e26f5cdfd083a3f9a3bcc6452c090026069800888e316943bc84709b7b16842d4860895332a648484dbb8cba0c446d1c63b0d1d367631886390d1d160e2c1903c9b2b1934ba1445188a25a726c8cbd324211dc606782ae8df31be43b88eb89b0b082c10a90089af3336c0678e66971b04d49ce8b8d2bc92e5604380d5172a398423b94b48f6b00141d187b49aab09040494cc5998a519c1384d47806a00cc6e74d45842a085c8334d278446076a690cb6515f20d6453e496792ce2d62677d42f046250fa517ca2f1f9d160e9288fe50b06384a382c0d9042a1c12666c1af2ee132d61fb92d8995b0fdcada470584961c144bb4ca3808e01147234c8d8b4216a43064c5981e64502606c23d1b992fd691e899297bb12042f594e1288d2f66660955a97a7168c2d5860c977b03f4a9895e49773519413280272af52ede35384f50a4652942db4103abc2040ca0c4bad81fa54c44494b95819e2e26730940b1a1d1f1e35384111b7a1f1a467c8cf16ce14345a64b2981da35740464b09863a3612573cdeb1eea092c7b54ad192de26441ac897a954745741884a9d9aaa343a54ac5bb171129d674193911c25075613281d4946304fc09b8f22944f0bacb854a23826e066a316c62d0c6a1a4a0b0d16102c2520a506c6f32dd9282657186c293b30fa486349d19c1e378418f8e0693871e84a5d475f81a21d7a4e0c1391e0926fe57186c69343193c32686511529267e571932a93370fdc1f983a093332e544cc8a549037170c40d499997722b743f58bbc83f307e41554997843e393a4bccb7316a60e9c59a49718a8a1a8416995bb220125b6287977a92cf277c1ad8af6839f073c036461ba20a1bbc30d4963866e460a4b0c337066a122a4a8d5f7061d252e31886390d19122e245848900fd2486a058e60909317ec4244909806e0114468c2132699233e288850f1681230e119803090f3085c8b448578d4e477a429c0d119692126300883f81de023241ed1a7280d20ce53f835d13c51fb694287cf0c411f6e5bb8afd06b22a022b9c5fb0ae51f1e2e691c28eab0df48cd44198bd6120420c8fd28e93085c10782091fa91d1e71b82811d95197e176824913a11866568851715cd031e07480c68ae718042db45659e7e3d3c2b58f188a3b4354872856b20690f6e843936b070b17ac23842fd87f65522129c3fb0c21089e00283ed07ca365201ec22709fe19dc01e864304a656bc28282270a96140417e884910a2213c7d7885285fb00f412982270a021ae433b86432b5e13942d2859d0a525cda12ac92112860e9c47d4253844e13fc113803d0b4a167435c850104a60bf412a898a85fb139492e973684ab089c280825304aa00f2163ccef181a31646a288d11999095600b854b0ea9094e0bb82270d7205bc0ba803d0b4a1674317867709ca094c408860a84a7190c322863d0c5e3eec9188fb0844f094c272803d289e00142d686430a96167433b8355044e251c49095af128614142dd83a711f65cec24089111a4213f449b4227807a16942d686430c8a18f42ce862f09ce19dc272817502ee089c8cc924d09fa442c26382fd1f61089e0bb816f02ea) (q (ReplayFast.packedGroup 6 0x3114440888f11221d0c5f38d491ac6346462e412b825e04ac0a682c70026025c322817304f60c3c64482212f5e3d2c6c380e71c821df48b7832f0615082e1058219041a33ea105cd4904163452185c005074651d40098cf30b5e025c322835100260b1c3cc86df05865aac3f4801684f7025c593812b11ba004c3cc81730c0e004c163830b18d251fc91f8c63002a025c19593b10b5e19141a8800500720e8ca3a86fb0e0e487c0028d5717fa3074647412b80261e6430385b30a0216cc1638013012e04bc00283a30b5a167421d8c3b0c8a0c4c2d793310fee1d8c90f812b191e32dc6238d3319be358c6ab8fe1065e09ea2d9c0130c8a025c00282c7187616ca3f4d23d19751e6631b862f058e1a3a3b1c0a31961153e8ac96bc858f0b1c09780970d1651b40b98d6105f90b1e04b80130a96154432282c7228e35fc2a742c780260b1c09742fd800a152c6b38dc11826287467a42c782a64a8a009c2fd012e00141d185af0c8a16742a897a50866004c13b82c70ec60b941889625061e33e49938067022a3d2c3cc822718621fa4618822719f2004c00280390a9a21146b78d1b1a922fec69e8800908b15346578bf118ae200612589e88fd3001401c8cb71ade34ca3b1c2fd0a020bf4bd28433012e15442d7859d04ee152c0f08bf904b24cc490f42c7812e16bc2ce82fd2f4a10cc13b812f0d160b1a35cd21f1acd0bf604b8b270b5e025c322812f05fa5e9435c835107f605342748473000a18dc2d686430a961674317850302e658148cc82770a0a25e429d87d7182e264442289808d7304bc3458097000a19142a5855106221d8c2ea86b88ec7025c322812f0d160c4400286370c86152c2a8862f0a06518c0bc9605188a53140f0901b014232c2366c5d5000a19142a5855106221ae60f08da88b670c442a58da88a9f025c0bc42fd8b3a169430542c7a6a2153a04bc17505fa1b7c097803d012e4d4c00283a30c6e190c31e854b0aa218bc6a78c7a812f0bf435c812f0d9a00f404b82c685fb18dc31780970d1d0b1e0bb801707f600141d185ad0c8616cc17e84f90a06578c3f482c685fb0bf422c84fd0a5d1b3604b86370c5e1a3c36f80972f4a18dc317868f025e00f435c8005074616b4321859d002e05dc3b186cd09f2483a366c1770d991d8e3228c3b062616bc8c68371048a5e34161923d189634046718c9308ca34da366ccf726a618dc31e86cd0316063471e46cd8a6e360c8f9829924a916ce31b863d09d233dc0a38e3c84f709eca3c454f8b5e167413a80050746152c6594097825e025c1fd803d23bd025e09789570d1615342a7803d2df6350c0bb8097247e001401c8cd51b4e317c6538c1302760842097c12f2f310cbe6138cf318610c0e57e89e506b62dda097c303025e51b4002854b181605d46ad8d611b5e2874676432b9ac200142a58ca8860705cc0974259800a152c5fe8cdf0b66358a097c12f164e04bc31b862f0d721a32097c12f04b205e421985030656191431786430c6e581492b86df002e16bc32283510b4a15342a8942b18da0aa49914259825e0cac0bb812f19a2495c00982591992106c00283a31b5e0c0c1978c9f1816236c0228d430f3230b212cc1770c6e190c322862f0a06581436f82588027004c65780d917e1096600b8005007216942d7854d0aa209648dc8301285631b4154923d19c635dc680804911a10966002803907460d8c12c944100d2010c028805300c648fc6c7848d1b5e017c21e93852f22270c5c342bb8a620e0429742598b4a16bc322918d0d9a096404b8801031601f41c695490555096631b863d04b238f422c818d0a6d04bebd282250a9615446da812f02f235fc3708645228e356c2d78351243e0aec3b1814522911d8e32291470b5e0d449948cb0825f4d346da94692f4a089400283a302ee3044027814510021b7c00b93551ae248f43b18f2103120ff4269812ea6ab062c1c4480186c62002608d773012e48fc6688005007200546348c1111a233b29a6d7a50b5e19142a585511b6a4d341a88d5b02f235fc8a386e10fb54d4600283a30b3a15441119326a69b00141d185ad0a961674b9d8978a687062c9ff51b98b5e1674a2091b891ef00142a588f7123a0e9c4974d8f9b1e0012994c8a9110e0d644754c27809601146134c6d98da0e22991d23d1ae13346a448cc8995332a465b8bf1143a3342634c049008e31a298cc9e313be5c944ee531784ca4fda696d24b1a5239dc91e8a2899675ef469689e698db16942d7818d2d45318e6368cb30272318a636c137027e31b2989c5ed2541183e2e5860f0b6d4c2632e863b27914c0e3548eb90c0616da8d8c027003a009411b91b0a5db0fcca8152898bfa09aa8c7c633286651826c7c3e51b1d3eaea0081289463463c94481db005e0ec24e9c3ef13a5270651889c11f554916a7f81e099df33bca144e77a48a39da96ec20d07811b4e06986d2a58f00d401c8ee48d2319dc32c8e5b007a1a4294cc37b146d34a694c8d291e4a0c7c80852afa55e4152145c5e305154abe8288e7d209a1c5c7b74fe18432084c7f052999a520c7418d8f0ea4b3577c101525189ba18ac32390cca49b48d42e5842f2a66459a922c27f2489492e830924b20794306808903d05023a0a85ec5cb191a10ea85cd687070d4246ad4823b054e42449ec410b8936) (ReplayFast.packedGroup 6 0x3f9c93f46dd8b921b743304ce38cd65a6a66fcdeb1fd12a6654c8d130aae37aa66ac5c114db26843574a69829e4a8a076c0ed262d299e5358a6714da34ec5344cd1807a5be2617c08701f61cdc39c870d0e461cbc38d94a11016056c61293a70ce230ba058c70d0e96341c0584ccda27e06b48b8956499930cf490d4cbb81fe0c8408e4cb785065de223fc32108fe5302647cf4320e60c7c8154bd19cea0c7c72649bd8d72370a4d9c21d191d265634d9100903b013c5e845cfa55257da2afcb53103a262c33986db0cb21a9428089952272173c2af836d24664b6465583b0932b47845a985010a0a14945b48b351f5e2dca40ec6db103a0da427f85011cb644e44d989950b364e1c4de481d87022072659c38d21f532c60eb806c86df0dbc5934caf8cee2112189c175062532b691b94292a5532a624b920b2331329e55a8b2706da0da427f8a7715e62cbc59a93991665327e1bd866b2c79325eabf88f121f1073616d81cc99270a9c0884c8fa746498a645c5fd0b6d31ee12d8bd298e748240c592d698db22a4475835b10c131a6334924f0a2a12548fa4a1385aa284a461c2371185318e57d835b13c5317e2e190fe98bb5d045824c57a6b23bba628c35d13d9312e6de975e988f4b649144c458bc243d261dc5cd0c9130c679c9723006130b694c8ab8984f00bc0ff4c139fd62bea608c4910b1d11c623892a6839b07341874c0ba4a648a22e9c65b0ba656025fec30902f12fee3358ab495372a6c46441cb80da3ec434a81cb2ece28c25fcc1eb156d001600291b08c1f00143074bf1800a4c225f3c0051c7d2f760029288976f00149814bab800a47925c3c00520cd2ca60028b288f8f00143e34b0f800a2eda538c00528cd293600296e8944b0014b824419800a10624f8c0051ab920fe002883e8ae700142b94857800a215a4e1c0052831040e00281029093001442442bf800a0afa148c005052106ce00281b284d700141354979800a382a4b8c0052791255e002900e91ef00149fd4679800a19e2468c005242d0236002808c89ab001426a4891800a289222fc00508bd223e0028d1684cf001413340c7800a031a440c0051c4d211600295dc90870014b6b4801800a54da3f8c00523b11fa6002914c8f6b0014aeb4799800a452a3c3c00528391dee00292688ef30014aa24763800a31423a1c00519151bf600294b68dd70014a57445d800a1172183c005060d0c2600283088dcb0014a8946cd800a505a35ec00528591ae600293c6885b0014216465f800a43aa082c0050209131600284c48c9300147ce45b7800a16da322c0050c91190e33b8baa8c7b170c2e089f08c6f145c37891232e2918be5ac9637169517ce2e593f0878b0e441e245d58b4616ac30445b38bda5a922d7ca3b06f62af22d6c029005e105441445a58b8e18322cec5e10bb62932156cddb1e06107478041b7836e0ab22c0c72124b11546109858085eb178c17a445188a211a22a6cbdd0c21152e32a8970833f04dc0cf43858d520e122a1c0951af102660678098841701ec105412b89ca04aa241c0dd0fe111c62e68de283f317cc0fc41f78be607da225c4251959096e12d8ccc87a700e4225432f9b7e0c42195c65d21090c2e2d08b0e816b035405a4211806a084217ec03711a10b1e241884284f7194c97b4259842a150a113c63b07a5082e03e87868387144c94f412f8b861dea095c62b26ad02763299282812f00dc3754017848e35b200ac0f507f6447a009c08517790016002809700a6014402780130c8a152c2a68169002a1a2c0b7831120363114447889111021b940e18be6802b18dc317868f0b5e0054322801306a205b4002809702d20194028804f00ce01a431b85a50c8602749bc86d1002e4cec25895af1d8251f419c923d05ca312c6a58c72813b167404b80670b5e152c2a8827703ba0bf2002c0050b5e004c0b7816d02d2495c31b859d0c5e1a4c303809c800b5e6404b8053009e004c0028c9702da1ed447b86fd0a9609542d7816f0c8a0d440b4806500a2019c0cc85a517d651f48a493510baa140c2928017247a4bca04ec2770c8a025c03385510a9607740329148812f04ac31b862f013a025c30383dc812f025c0098169002a154432283110a9605b49d881e126622fe412c8b27243d0276bcc8097802604ac07980150b5e1674317814f012e0fec345807f12c61a6435e8223266204ba04bc013025616943178c5902d205b404e90cf012e54d4b6d8779174636aa097c2730d7104ae00a9331002604ac0a8862f02d205b43da812f002605b43da81690b5e19142a5859d0aa209dc113831103c2082c366921e844f16bc2ce82770d164d4417e412b82565e62105c64506224ec43da8005074634746238cdf17fa5e8432f8d328257004c0a780150c5e05a40b687b5025604be90280970ef22c9c281412b802605b400a933102d216bc322854b0b3a09dc9a88bf9228e0964785921e812f18dc31e8096813b18dc2d685af0aa247c478e8cb121ae29c40bf8470812f060c0bf8e3c802b05bc009c0130f32181c00982c70c8a025c097830f2f5e09142a585511afe04ac028820b00a6089c021804f009a02740028039002a318c8f4412f812e004c163812b00a2082c0298227000a00e4021804f002a318c37b871b18fe014c028804f0c8a152c2a68c3b0626)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b349a984b1007a03e46a541a1a0b60684264935282d7555c43941658342010403a807d02ca3ea409f81c11c1a07cc82e82510f06415429c945f083a05aa128cfa9010a39f46149055091a10f43af41f383e6070470681651f52068410287830312415478f8d0729a507ce0b28fa90382383406b8033008204fc102888d23d239f47d4807500fa45844298739087a340c246835f10e507060b28fa900820c9c10281c102e607cc0bb8ecd20860bacb85832d01a2063473e41c1808205947d481c103e63c7a0e0d05d02ca3ea40d08205023606443c190550a7232940b5d4fb20990596020805704a23c7c0e08e7d0302412458487250e361cc41e98e0d02d605948218ceb1d990f4e82480571e3e02141e941c18082015c78f813904a20c9c102807500fa05b470681c120ba06148248f5716121dc43928729087a340c36c848d2a460d7e23a90548383015c78f81691d9a345c043813919d60bac38c8d4b177a1c3422741a183423ea468c8f6f010a00cc020905103423ea402b8f1f01fe070439487250e6204e41af80cf1cfa060482483d39992345a1afc2050782417a0e0c0571e3e04e4584811f209212d40c2905c834341440d08e0d01ae00cc82f8041027e012c1028eb08343070478f80411ede06840f9c13f02ee05cc8218ecd05d65c2c0688d1d1cfa09140c3835f20910706020817702e6410c76682eb03e6352a0d0d0510096010410281a11c1a00cc0e08fa900ae3c7c09c83d320aa38641f391690dda1ca43868f6f299603fc73e8b09030241221e9c04103823ea402b8f1f02720684706803320a20c9c217904d1ede03fc1e980cf1cfa060c82d93531f3619dc34743d387ca012c10291690e52047c0f9d05b09624d4a0e0c1a11c1a106c828804b0082081409f81f320aa10bc82683e5038107ce828804b07ce070646d8f6e8343106c828804b00820c9c1028433086e415482683eb00720f4c7d4813f01be07040d086ed1fbe10f4a29843f0e96086ca35905d2012288413e818d03123d5c0f943d3a0a20e4402080571e3e04e41d481a11cae060c82e879f1edd0ea68289453087e060c82e41c1a0a20e440258041040a22643c895d920bd068602583eb040a01e403e83d320b5010603c807500fa40ec78b822320123f7c82f81ab0cf23ea402083cf0a9a41540d090510382106c21b904d1be20e441d487930f1e1d443cb93b7297609f421e946b28a5070682a83cf04463f7c03a807d00f23c5c80482051ede070409d8d008383037c01b80490dee1bb48a1870d299639f49b5817302ee0914766948b2085068681d8041079e088c7ef803700ea01f403c8f172012012433c8fa90a9a415406f82050382068429c905d20b6130c8ef41c1826e04ec78f905b03823b322a6c04100fa540c81d8041086219e47d4843d044637c41e7905f040a3f4c2f593cb1a3a4dac7b78e7d1a1e1c443ef8584886350442f58430879f417c1f783ed07d24154826905128220e542a6405d81ae081403a807d0dda534c46d870d20aa106ca71843d0919010682f804107de0fb41f49055209a552c8284041840a40ec03a807d00f23c5c804804904463f7c01b86791f52383406b804123d23ea402e813702763c7c82d8ecd0316061c080905d1ede45bc9d08e7d096241445108d37088e4ff41e340418cf23ea470682231fbe00dc03a807d00f23c5c80481ab20be08146989049008239f41e78f1f1ede416c69e8d3b02763b34441904d1a6e1c1c3a288d12ad934f61f783ed07d24154826905108ae0e5426494da9a77035c804804923d10f3e33c8fa920b604dc8248e0d01ae417c03a807d00f23c5c8048223040a34ec76683cf033534ee7ef8037009234c4441904d07da45a43948cbb1edd34de706948311a305d42b0404181ae4024041828729821c443a693cf03de0c842b38a211e3e010482d467982de19e236bc0cf08fd19e602b8f1f04463f7c03a807d00f23c5c804904302d23b3490a816d0ac1116622c80c6889f144ca71425180ae3c7c07f8f6e81f30bac82140579ede050c099805702fa310403b93df20aa03e40b48ecd1a62549c33c903b027a39f40758e0d019a00d407e844f26ea09f40b79043291e1c6c82f8fab04a1113e0b48ecd1a62015c0be95270cf240ec09e87110e3a234468b40f99cfa10f4221945320ba54bc26995be80af04cc73e81691d9a050c82480f902fe3dbc82e80fd010e06940b79043067a056c39987350e3a1c4c675903b00ae110c223905520a20fcc78b86d72c820a9c1a7811080af021c68780b900ae0a1caf2900905ca539a07cc1331cfa41240a18129034e4f7c7b780f9019a4154227905d15da416a227c0870886343c387816f0e62113c82145af8b5e2dc2699c4c106112a760688a9d222d234669895e519d60bc481d88d11fbd347606b80d11c1a4dac73e4d1b8276475a68cc16d1c19345e0b79042879f0f3c39b4d15999a3f7a689c0df01a2415400c8e7c8697084c1068fdf06964022683c3e707d6416c828904d08c2130c9604cfb826e04ec78f92ab1d9910c669880ef08620fdcacf8cfa9a0305cc7664cfb811a171cabe4cf9a90a496c3c3936a8baf0d9c9dd85d699eb26344c88983131245ac4c245d781560d9c11a937f20ae46248ea85d7254e18ec2fe924299e72a1c53091c510561bbc27e8a7719db) (ReplayFast.packedGroup 6 0x5340a98ecd2076046c01f948d20920c7c80482a302ce202c0c69051096a41720b3c0e90f06115c2e583d48237026478f8ecd01f640ec0068fa90e4a1c8c38d8737291e410c08d80d7029705dc706411b81323c7c006958f1f5102e608d905d01323c7c05c8ecd006a00347d480df026e011c7b7958f11d2487439d905109620fd48ef903b2592417a08dc0991e3e00347d480df026e011c0228e7d008206346838f6f2092563c65c94ad243a1cf481d8321096244cc0a9900920be1df42578d14817300347d480df01323c7c09b80451cfa34c405c905d031a3dbc82480ff033e40ec441819d295a1ce41908d032012302445b8171069a221482140b99ede05340068fa901323c7c09b80b91c1a32fca2f84b1083a451482640b981323c7c0228e7d001a3ea402080e315621df41fc9051209a12d4a6c846f22a502660228e7d001a3ea402081870312417404c8ecd0282416c00c90550a7241247b781752086237419e931515f9026604c905b001a3ea402081471a25026604c800d2eda3ea204cc73920b6011473e800d1f521c6c6818041028e006482a8099007a13a41fc8177181102660068fa9008a39f47b78041028e04ecaf282e5021a410c0bc8ceb15625d9c81d4045808a3dba02bcc031015011604c8f1f001a3ea409b80d102d6003404c8f1f1f5204dc068819b0172026478f80ff010e056c117819505ca00347d4813702ce0dcc08d80d1008a1cdc39d873d0e1a1c8c3ba80b322a6015c16a81c10ce2179481d876f060a052c01b8fde838300347d4813704fa13ec80493a324da0cca0cac00d1f52026478f813701a205ac020811b001a3ea40b380991e3e4ae481d80b9032a179407f8373010e0344730815b080a08bc13e800d1f5201046978d2b00aa13ec80491851c9e4e8c3ac8fdf220a43cc92485b9049e0d541748273139d06560068fa901323c7c09b885282d71cc4a6e4099823600347d48d310202026409f905b2076524c69996628133059c0c5905d0236040469888dd0cba05d40b98e0d02d64e5417d96630ac21af47ca809882d7046c0b98e0d02ea23740b3818b20ba04040a0800d1f5234c481d958d10a61ce42238d0320a204b4a4184cf09ae29c42b04167801a046c0578195031e02e48248287201209f4020916f0a5607ecba38110823700347d480d11d9a3244766800d1f5204ec429800d1f523b34068976d087a3b340068fa90276579408d8f1f01fa021c05787370e5e0574275816706e606540b5945320aa531482d416b89a614bc6398c1920b5059e00680871d9a03f439b872f02ba101405c815b045e1ce468185e5087a046c78f8fa91a5e34ac824818b20ba346c223905520a24bb47068873290617148bf93e682373b3407e800d1f5204ec01a80b9010e034402280af1a56046c0c7837302ce1cdc39c873d0e1a1c8c397871b0166454c02b815b0bca19c461782d5029608bc675876e82cf3b340068fa901a25db20a5c4b1087a079c0f491690dd20f8c1de838f07b24142084c24504de520c70640b9801a3ea466c80b91e3e04dc3868737279902e605c800d1f523364698814b02ce40ec45b905b0202320408494930c89059e3868737001a56347d4414b801a3ea466c870d0e6e03440b540f9863e015a05cc00d1f523364386873702ce00347d480d119b202e480480f91fbe1c440e0874503e6052c172937702e615820a5c14b00820ce20f9c041177507063868737001a05ac7d440f9801a3ea466c870d0e6e034407c816baeda3b3207cc00d1f523364386873701a203e41828167ab1a40ea07cc0f91e3e0c7c81d814b24bd03e60068fa90282497c81d813f033502e6804800d1f523364386873701a2066c0068fa919b21c4439380571e3e1d346748fdf027604fc766903b060a237202bc1371b61003602b8f1f02d641740c181851ede39f4824808701f24024190800d0e221c3c3938731291a3b346648167208500360b5905d03063dbc0c29049001a03e4804905b02a239f414382a7010e0104a5088950172033472b8e0d0efa415482883fb077e52e41a9887a82cb07cc1fa905081f30144020920320b605ac82e81850306010407c85f7001a12c47b78e7d010e015c78f80ff07f60fd482a9051140e532c297870f09d637ea07cc05102d641740c18e7d1ede010482d816503fa159c07c83fb07f20fd40e0416582d641740c2974702c907ce04383fb07f2415482694cb07224a2a0b2c16b20ba0614824804102ca08020e0d05120aa41341c883c282cb4824088400d801a416a07cc0412405003602b8f1f02d641740c29049030639f402081510382003407980f8801b05ac82e8183038201040068053240500360b5905d0306415472b80571e3e3dbc07f8185209239f46989051255e0ea41f38165001a1ca47668b090343220c81d416b80ae3c7c020905b02a2068473e804d01ca00643be807f20aa41441fc84b5209a53643d0872d02d5068682d80571e3e01040d084b520a2014c1fa9202834302bc82d81a103830fec1fc83f5255d0686020920300ae3c7c7b7805320a2111c0b2872902d7202c9d641658e261e74a7194cb0826383482a8431209903e65f9807f20120a9c143886e80833dbc020905b02ca3ea402b8f1f02d203e20b2c1650836010409f81a102d638320d0d05b0082068478f817301f3)) (q (ReplayFast.packedGroup 6 0x100c95d415d937a132c982414b8ce231e208ec0a3181903e61fa950881ef0bc4449409f820204b4a498d3280b30164746816f013e372c02c8e8d01ee3a040278e4d00ca019c7338543026e066c39c833917761c6c1728c251c6d027e02c81771d19016607c8e6702da03e473381691b9603dc74080511cea013c72680651c6e026c735805924be013c72680511cea38dc04d8e6b0042008c033806918720b94612871f0e1204740ee83b3048a106c04f8c2101b2109400685ff04cd047671b804f1c9a0b94612871f0fe6014473a80531d36154c753820d0ad60fa42bf40599b960164172811c80b3013c72680511cea026c73580592035047674c804f1c9a309438c87971d42014c74d83e500a239d467b8ea7096215ac1e2409b849a485202cc04f1c9a0084033855300b239ac04d81da81f3013c726802100ce04dc07c811d1cd6076c80d82450296372c66d809b00a63a6c0288e75111a3a9c10683e92226106c0ae414b81f2047473580670042076c0288e7501560994006820901ba052c0278e4d026e014c74d888d006a05746f68e9882bb008c03483b0823b013c726813700a63a6c0288e7500ca019c01b8207023a3a640ae81731c6e485404c82450e3e1a8c60f8e9c82bb014473a80f9009e39346e5824d242a31fc71b411d80a239d41038037009e393409b80531d3622341f2811d1b96336c12686f71a06520c729411d823a052e0b98e36823b014473a8207006e013c726813700a63a6c032806300ce01a490a8099048a1c7c5ff8c1f08663a7207cc0511cea013c726806500c6019c03480f91c6e047466d80dd140200340a58e6b242a09142198bfe829700742199464823b0b940278e4d01f238dc612871f006a04dc0298e9b00a239d496e8ea681f30b940278e4d026e03dc74080531d36014473a802300d20c1473580f902e6372c126878d1ada1d141f287071d322f1c04f41098e66057a07cc17319b503de028804f17a2226a05cc18517d502661788c2480b30934178805880bb012c17e404580924a72006d05b008a3ea4006815127be1842022cf6f00ba03dc07c8f1f01fe011c82d8153017202640068cfb20be0f3c08491df0962487408f87290e2612bc7ef8223156239f404396b1293e4dc42759163008a4172084c109208602e407b905b079e417c02e8099001a33ec03b83fb07f20fd482a904d20a205cc76684a50946047473e9573290a4e2c21e94bf007203e478f80470132003467d8d310f361c7437d94d92976224c109834b20ba40241728fdf248e33ba08ed05b07f2413401c83f520a20fec82a80f91e3e03fc02383270132003467d8d2f1a56021c0b28717299611048f584b70e220abc3cd82d7297655da084c177017103e682d800d1a62042207bc0b902e63b340bb903b0132289c82140b9a0b6003470680f7029a4aac78f80f92076047405c84e8823b416c1f183fb20aa2ea482f40f9801a416c07b92ab1e3e38340a5807d07c60fec1fa905520be534c109820d1fbe333480440f781ee383404c905b001a33ec07c8f1f023a052c1fd905519ba30220a5d05b0172477a08ed03b1d9a38340068cfb013200cc07c8f1f00ba03dc8268cdd29e20e94a5f804701fa1c7439386fb11260ca408e40f99d9a03dc82d8199001a34c40a38109207603e404c905b07f60fd482a905f20a2302408dd3a90e0d04260a38689108503de706905b033200341fc80f71e3e051c95580f989d200f40bc40f7a0b60fe41d1809900ba003467d80b926a6477c8a2903b1d9a32e407b810901f2402466e94f108361ffc1d888e1184d042607f80850e4a1c8c681871b0e621cdca78815d033a141c5c640f781fe021408f93931a961c9424986571a061cc4253948302b658fc3db40b981fe003467d84b101ee047a04cc00d1a62026202ec00d1a62017404cc0df01ae034482a8e0d013239f202ec0b902e6003405c92ab1e3e03fc67d8e0d01ee391482d80b9029a0174a2b9055096230d207bc723244d0176706800d109e21345a981091cfa223482d80b9029a33ec0cc847308f203dc02e825300fd042605c861120b605340068d3107f6006422c80c720ba4d4c5a99223221626ac28589a68173334c7664099886633e2022d05b001a532c0599051087a5532020d3c51a1d003682d800d1f52026478f813702361ce402091611c1901060228e7d017200347d4810920aa14e482e818d01323c7c7b780ff026e046c392811d1eae054c8248cbb2012341c06f80470082038c558877d07f2417c82680390dee084c68a411b823605cc08d8d03008a39f405c800d1f52042482a853920ba06348248f6f01be026478f8d31181232e40d0411b8e621c6c68180991e3e02e40068fa90212415429c8f6f01fe3b34a6388930cae0b9408d8e0d010a498460e929502b9046e0068fa9008a39f405c810920aa14e482e8f6f01be026478f818d209232e481d815300825d9c5584109801a3ea404c8f1f008a39f40208019029a054c766903b01f60424824803f0e4a1c8c38d8737291e5dbc0a5904282133b340228e7d001a3ea40c68f6f20ba04243c1841b08660bbc706410981323c7c0068fa90082414425a880b1a961cac39282e505d60bb43a88d0320863f7c084942903b640246c281a9063e28840f840b981323c7c0228e7d008234c405c90550032) (q (ReplayFast.packedGroup 6 0x42b485383e707863b7c1e2841b07520ec485043c387860b9400f80b9215a014c853804d00b203540289021009e3cd401a8135184a1c7c96e90b48787007c05c90ad062631fc76f8053214e0f9c026805901aa0f3c38883c2879f013c79a8135006a0144810804521690f1606a847b0f5e1c341e1cd0f1efd0ea620e81731c410c4e189801f108e23ac593816f2ccd0c4e00f80b90626211c3ab804f009a063c0cc83a88627211caa08313009a016402983b3050e396428f88751c1e118c22287f111e6234c3558c6d10290ef62e191a8876742b422090a6874b018c0338eb906660b321c8c5450a8e25321a5c22b0ed5007e05c8053009a007c28284691cb2478448d89110a16143c1a5419592aa21f40f588a4803f211c0298adb032a02e400f8383117e0c4c472889b03d621d200fc01f11e50c4e026805900a6014481384412059065605c8390803f02e40298051009a2b6c00f84691cb2147448a401f8d7e065428083130d7e007a0cac0b9032a0e46026805308a1065635f80b9032a0c4c593865909fe14bc18cc677007a1a320cac6bf0d560e9428140b9832a0c6435586df07220e94281801f81720e941b9805315b614142e587f90a5e0ecc055801f24de10ec1ff83c30b764b9c40c90ed077a25244a0891b1a3e24a21e1c06500c6019c034895312724d1c491401f80ca007c0118069076a01b432d931b037604640bc835504c60d9c668860d064e17642f683c30d9220ac8d286ef26924bfc48f43c3912e22ccb4b887e876723cc1d9882b077b47bc8e589148767231c377864f251e4c8443243a589fa0dcc0298adb0a0a01940318023009a019c03483b124de0e941d984f52d3a2164463864f117248bc95f891487671414291851f077a0ecc48a8931124a240495e894c877b246c49a8929120a4af44a943b3a3de4dbc41888ff1226283449743a5929225145a98a950c9e46fa1c8c06500c6065418c86df0722069c0cc83a50a3e0ea646b88f3119a33f446343a580a62b6c47288d711a623cc80588c68723599c423435f928222c41bc88768667014402685ed05610cb649488f5124a22b4431886d123d0c660ca86e10dbe0c4e493895b00a62b6c4aa8667128e1414189893306321fe448b972509fa24fa18cc50500a62b6c4aa91ef105e1e942ed8667004601a448183b1233a49bc49f894f0a365b0448b4313a3de20b43e185db00a601343fa89172d3a0ffc20892b7127d0bee6538902832b478418982fb032a144c2588390832b1b8417d831906260cb44a485091252193c6af8da5032a254a196c6e105f60c64189832d00a6247456d92cd0cce24c2196c2fb0dc20c4c18c851700a601448d386770af256bc24790fd0cd6199c45143198626249c4ad89472e4a19ac45242fb8dc20bec49f8313074a251a17dc31905f62fb448f42fb86322d4c189806500a60134034892909d20bea18cc31300ca014c02680690c9e0d7c1d289410a220c642748e9e8633014c028881d0cee1a2cad78579065a123c49e8be506662284812831920e10e965f683910a22143449a439180d201942748053009a3a7a1afc313129224dc5f6892d232e20ac37792b309fa23ea1a5c90b17da243a199c051009a15ac739844120550cb6029804d21a63a8c22090dc865319d45164313809a014c23488be85f7144474f42ef83161352175d2770d650ba62e096b327a10b5e284923a855f125c353867724510a169c0850284df4a1434f840304564602132c6030b6d09469b5818102f1093e29c8fa283fb14b48f041f3a63627520e7c2d3142506a632e91350c8906861b5959d218a32720cfc313061d00163ed8ad1033e5bc4bd580050a3e148c6908b4b09fa362c59d4005800a487c1aa81a10d4e028411b84170d9a59420d0c19f2de25eac27e8b3b243e23ac0f48b4b16b214442f0800508e61664562866b0d9620bc3d28d6b16fa073c937844b105100160d0921f033e1a9c0d485cd10ae001411988eb15a2079e2088523105106a690f819f035207f40f984ed03cd07ce2d496a483cf067c27e81e715a22d2c0f997ab0a22093c28f83872155093ebd58b4b0a2217846908519105e1eb422483bb15b6335a0fec19f09fa079c5a58ad12f5646646c58d2083e711dc0f3c19f167506a6581819fa43e1a9c99481a92f5217340cf852103cd067e0cf835915ee4ca40cf835903525ea43ed8af509fa489490089a315fe4af469041a9833e0d640d4921f048a194457a84fd244a1f6c0f8c5c10bc21a6c288927f104220643d287ad21da44845e591cb0d861814142861d2cb106a699481f10a462b420cfd21f110e2a14537817114fe1a9c0cf84110f0e28540d4964906f2178c0f885050d9220ac37784fd19da48920f8d21f03d31a9c2e681e7800a1f1a0e0c52123c1067e0cf8a87035305c453f81a1a3c21494568419f94f205c453f86a7150a487c1aa86bf0bc21f6c6798511142a1fa43c3933d244a0ffc04a85c108ee10843d187a521da2084361861524fd05c60cf8a7915a229bc542921f06aa1f6c28481712c9246ac2f08a772c3228541bc96e314f505c65428171117a29f20cfca850fb629bc7f38a7b033e5924b1a8a60833f1b7c2fa92870a5a2b420cac3a324dd05c644384050fb620f44018a870f9e208c9739201150505ae2e3924282cf5b0454141658926) (ReplayFast.packedGroup 6 0x154c5548b8513da2c142dd86af045a20842b7825682b312042f584070b9611b4843800708ba50c4038973b02da42520abc0630a022d6c0ab92e71709055e5a6881923a213ac47786f080c72d6c36c8063167a1a8c2498655074e129c1b3823508061ef42e6927080c72c1403187b70ab21ba42ab86a30caa2d6c24984a680c72d6c35185590db21ba459e840323a2155c0de8555006e0b4c12286550aa6151434f8493226e13c437f815702b21cac2b484b30726018c25387bd0f2a1e9440f934f0dee036ca4089590dc515a639586a30ab21b643748b3d23a213c40ac815705a619542a2869f09261bfc89b84030aae06f42aa8037048a154c03184a707de1ef43ca87a5103e4d3c37b80db29022564383879b0dce0e4c21f8569078d1cae1b786d88beb0e9c2fa46e9ad9a1ba237bc35919a91ba659e809d16b51b6659e8b5b0d4627b4355c1bf04f507b60f68751114d15665ad8b3d09261562351ca9715122a941b28a910aa62aa403184731b022aac2e485eb0dc2182234cc197032603940644691880e223a33cc50b13150d261a4824e8c8711dc40991250a7517de565851115910ca6014802501420ca22fac6532502129a2f2c173228d177609c8178820b04140bc45d78a1645f431045d38a022bca2d6c4ff16e115fe4d88af68af3329c59e456d88ee178400f4119820a04622a6c6750ba5130e56d86750cba23f434784c326a644cc19b877c85131b6c92041eba3fa1d6c2f586670bb608ac1bd81eb26160a3414483bb015e0acc5f7860c8a87178cb8f41a9820a583200ec01d035107a600e81e883cf00740f3451b803a175a28cc01d1951144e00e88c289af00746184471803a11c2267c01d0b59131600e8aa2802b007400a44b7803a190a252c01d1c81128e00e906289170074928447b803a45d223cc01d1f7911d600e875488df0074b364463803a258222cc01d12c5115e00e848a857f007415f4451803a3c82227c01d102d113600e8dac865f0074197444b803a3952224c01d1b89111600e9324886300748f64425803a361a1ebc01d07ad0f7600e83dc884300749054419803a480a0e8c01d03a10fae00e91a087a7007490043cf803a46f21e2c01d233d0f0e00e919a875300748bc43a5803a44321c8c01d22b90dfe00e905686db00748a8435f803a44d2199c01d223d0cb600e8bf68657007488d4329803a4452191c01d221d0bee00e90d6857b00748664255803a4032127c01d1fed059600e87fc8273007434c407f803a3052034c01d1e65019e00e8828806300740184065803a01fa02cc01d06c635ea026c6df0099014e615905280a30074195404fa58642ba026c36305b21974352804d27de2204262894a809b0b641bf865d0b964cdc1c0867323c200ec3a18e4b193a13cc352867323c21b7c1a985310f16499420c40439f4a093c7d04023826e3d22010c50b25b614ea00ec01d00b21afc28084ff1136010c19d8377004600841b7832c8047010c02c801d0a0213fc034889b0cd6008c1d8804d126e0dbc593926f0926219c1b682551286152c445404d80b2007428084ff1136010c1bb85c90d5601940338b270dc20d541b683390d220bec63588890c5224aa021c059003a226c46b88c71152010c1b4837306f6570c43a404380b2140427f88b918d6234a00fd1270d850076475801d00b2007c44393351135007e010801d11ae221c47288a900b2199c2ed8651003e11cc02188b90ff222fc28886c310621bcc27e8c8511a5010e44d8059009a019c9178c0106e621d487d8847074a4242010c05315b500760b2801d004201641b983332479008601085d9003a059402c801f11d622a444d812f0cd621848c8882b0dde17fc1b5804e804300740b2805911d6226c19488e5004246ec1b5882b0dde010c027d3e323a6237c45588b88087016444d83290042239435f801f0c0e0b0c44d8051070e4c1c43a401d9136059402c86bf003a08c41c3923d048a16ac0288043009a013c335883710ea22a42f191c505aa20bc41683290eb647f43b688e50ada07ac98583e9230a39bc788832301a6085c09c82bc8653014c028931e803b007444d816500b20086636886111521e14472401d803a00840b283290485059602c82d9254e4a9411d88eb10c221d446385c327a2206487691c51135016602c88f2817313f424640598dbe0162031c5bd02c9016600f847300c601a447986a506be12342f485cb09fa109c280842f0b6e08a493780b9100a2144aae926f07221a7c02c8927124a241c49192e70bba10142dd91ac80b349bc2f492870a0a0ea423980b9100a0164937844c8753251c1e18910817317a494385050eae557467b8531057622fc05c83a9078724dc4a18d5f16a50ea61d49163123a249449188ad113e12543368eec8753014c49e892b106a243a1afd55d24f207f467b805300a2438c42a431384e605dc6914195a4e6473205cd55d12aa014c028804f100a229449983bf204e3cfc0ca83210706429a02cc5270a56212a00fc0b9003e0c4c02c83c30eae014c02688bf0bd65a74970846306be018c03390fb05990d7e0268053117e5a74231841106be0ea445988710bc621047318869115d0ea60268053117e5a7423183a906f221d21e1c313117e1fe445c43a9809a014c228891a80b30c4c00f80b900a6008c026806900b2)))) (q (q (ReplayFast.packedGroup 6 0x4f847db403987f603cc0a8806500223cbc00c8ed9026a00e400a8f1708b2497c00690191fde1b4c2aa8e8c807308140088f2f00323b6409a9069007e0c74198401982d242640a680111e5e3edc09b801902e63de470d80d7197e06742588739228a30d46819089183a424a00ccfb70166053400c80111e5e04dc0238d6901f23de4845804109d2451461a83e32112424c84e803900ba3fbc01b9069043237cc65c826d29a6410c841831f1c3603b414a901880833edc0088f2f1ef203fc00c814d01f2422c28281370962454c392872902e6340c398879d1c36021443994832726056c20d85c509d608b428191390ffe422420991a3183a4324b6440199f6e0044797909b003214e4849909907f605342748f7909624dc48a981731d1a1c9470d80e91a0621cc20d84b280333edc84d909900223cbc09b80471ef205cc70d803301ae32fc0ce88e909621cec39e908b00321bec0088f2f008e35a484e8219095e41a47f780378dca4e5200cc14d213a0fbcaca9092802300640088fb7021e426c0638019008200447db9099028e44cc9a984e928ba0fe41fd908b2112424c84e804b007204b40628f790056217454e8217041a3a3482182972031006684c84c92116130426584b100223edc087909b006e031400c8539212602cc15b909d07f6012c0a380111f6e35a402f9069013e005476c800d042e33c2059c0d704b2386a02fc219009601040088fb700be37cc3d09043078e03d4619856b20310066264804100223edc0878d6901a2424c7bc8a9d1d1a006406e80d70166410c70d845308b627c41ed401981a2424c0a3804100223edc264908b0996130401b8f79153a006474640d189621324068908a806f35a401a80370aae3b62068c3e7008200447db810f213611b439f873708361e5ca8f94ef21120e3cae940c5828e00447db8d69027e04ec834809f1db10106020843d0022043c84d80c502f20344849843f0886422c74680e321324d4ca2e40d1aa060fec84c40c78a72424c84c83fb0791031684c80c5087a043c84d8d690992422c21f844721263a341fd80c6818b010421e80111f6e043c84d80c50a72424c84c83fb2a0605e2062c12500223edc0208ed9027600d421e810f21364264264836921163a3421f90930166006600c819d040a1cf41e0909c816735a406e80d701a2410c70d8e8d04be51ac21484350dd5010646e865d00824d5c8b74041808210f4087909b1ad25c9c845843f212605cc46e865d02820fec61a84a707ba13046628a710ac22792020d2ab028200447db810f213635a429c8509212642644bf817307f6129c61a88dd07ba130428c8a71198a15844f14011a13204040628011024e4f82008c0c507f6456c7bc8101099613242588143021e426c094817b02fa3a3484183690a9e3a3407983fb21160434020800d01a60adc0084041a11608945d08c3302ca509c834909d2032018418d8c5a802300d47468087040a012c05980410e22004437d813d20d2089410f909d1cee1d4c80c40c59ef20404264908b0962043c84d909307ce03140bd8e8d01aa532c38b80410e1e42241c78d0302da386ca8895d2818b043c84d81010992422c849843f07ce012c26084cb096235a46e1815d255600b401281071db20314637800d01c20a6c84484130f4200d43448d4520d204f402f429ba45256e2062d09b2116424c21f908305360d343f182b908d2039406242b992ea26941bb897c818b11a406285f908ce168472d8da08203050c09693051ef205b470d81011db2050c6b4817b111a3a3406783691a1e1c4415c90690d121a0c5d54369821e426c21e84472e4e422a15cc035064e04f415c86fb07c613a2087c10f02fe2bb484c418b82da386a087d099021e0624576410f9ef2051c2638fb71d1a021c2b4908b0ab23b6409d80fd03164d0c8418cb72086005484994cb0e221c7408782e52545062e2b4908b1ef23a340a383692106062c5764569828e131c1fa84e88ab3131c8b74369810e3edc834813f10a65de465b8441050e410c84983692031155e7f78a7111b9131e263909884db03fc02380df2781097e12f936b01c6022413680c908b6567a136d5a126d5097e9b58d6904bd09666b480df01ba034484990431d1a09649b5825f84be09b437e82c328d5096606f8433212506b60d6942927464594122827d04b2003215cd0690432427215bc3e9213907be0d580370412012406982b70ec20ae43a2874d214a15f40f745558302420c7bc832119761d3c46542b784260ada2a7c1691db113c618292b882cb08840b244b3964e153a253c67709d111b606f917a843b08740b24369843a1092020c44700810b46557836706c60da41aa898b1312264c4c8895f12de142c33588150ca244241688c612206260c4c385db218a263a1b4c369155d0e4e35487e284af01c46e641598e860e220abc511003e185495f414ba3223cf43614095893e00c2031c99300c6154c0ab809502b22d6c2808493150e2b1c5b38b8505a2052a0decc51150d05663548779047e090424085eb0a52095484384d728620b840938c752bc502565bc855300c6055c28097ab012a14a45eb908702b256e426495e302da2f0a04ac0630a0202545438b85160a29142dd81112b2d02562a9806316b6055c2808481080e13ac9ed94312bc602ac54380952f56) (ReplayFast.packedGroup 6 0x45c64c4009819a13f40048335038a1974b7c82d9087e0d4c21480cd246a4d9c11d86950dbe0c3c0e98cb1164e2e8c077828516962d045a68b431a0a2d1a142c28516ba2d9c5b2881b23510a160198285148a2e148bb8b70850b470c41586ef05760a1451f92e714850aee56092e715890a161bd87eb17022db45bd881b0c9a338a077cabf16f228f45ba8b450fd62d7a066c009066a071434a86df05b24f5c03e8075164e123414292e880ab25b45ae850b16cd002659382d90cba115c0048caf0a0500260048457164e0f14281400988ae0b6432e86a9001201941fb848524de0aec27986450ce614dcad1835106c20b3411f8443263900262828b27038a0b6432e86a900ee033407980ef01d2121c07a82bb09e6191422186650ce619d464c830f0a6e0f7c8b7913f2b460d441b0823f069a07741b9855324de0e8c2298009006627446fb8ae700aa3782004ccc7001200ce4e689d513da27743f589e8801300cc4e087d30012092c78d83e920723e9c7b684fb200d0fa69c283e9209d114e59884530b8a2d9c5b2935d169d114e4ff89f313f60ba450142bb8a5e0aec3ab444385b21aa44e18442838b0b640e28311002a1a2c221d64106a110fe10f821b061d071621f8677038910fe95282d9029a19741278c3488530894577441388b20c4202fc031025a1af402f439d873a0e641fe427b808e00d43bb4209842e082481b425f8b821ea20e0c36d16a901364c2804d1302097c4c8898b04f6263c1688413130e10a44c481c113264acc2879756885326144c58413130e097c4c8864f009a2604a03850713263ebc1e9898c88270b4413d898f1316261412f89910c9e10a44c48493086a104c4c944358cce30da214d10b05a3262c0268981130a260c16883d3131a0d9495e89891346261a168c27b131e262c12f8991009a26044c28993180e0a6ebab92b284f7262c12f8991009a26044c28adb29f649bc4c683a704f60ba44c1427b809a2b6ca7d926f131a261412f899113024314962898684bf262c13d899307a6097a13dc6bf130a1b84593974b09fe25cc4b7898905a223b212fc04d130226144c684ff1312097c4c986791f5d097e12f86dd12dd097e4c6836f12be01344c08985037e09ec27f8988809b13f44c2825f053601344c184138a4e4782026c98508260a6c4c58989255a1f3c4118501132201344b7910901ae257a14dc9891326262c28089912dce19ac4b9425f930a262c4c389890852260c298825f23c2239c4c9829b131d10a67a789910c9e501c4c986df0cc5104e20986df09fa261420984290a0226444c3898b1312141c94787d70a7611cc8f344298a0213f4209898b23c20f4c2938cf4882725ec4c58985132614044c8864f09fa2624b1a8972877f124440983bf0f5510363b1923487db207c41692d087cf1edc3ca90ed103e4b42176cdd905da380a14cd22d23e60a642e6880087cb110c21f8e8e87c3311c1dc43dd888e41e211ac16d04690f6e0a7925e87a319d489f4235846a59421e3c5cb08750f062e5840c8767013c7dc43a18502336438a8f1286d30f84b254331a54a4a8a194c1392ed255bc1584325819e0bf213cc5cd04f10c7e30485cd2ed10c761d98e968637113cacf431382224722185cd9d09f10afe1bb8a9a85730ddc16a866b192d0a5e3348495259e206435985870b164ada14ac06d0b4a06bc133957a84db0dc490f801884bf10f4258850d0a62478413682950922097c56d83bb258249bc14b89b9137626d433484b925625c8214bd2ad03861f3c3348823052e272a15bc3bb18d10a6e2f083bf18d10a5e97389c4852b19b41df850d04da1fd40e187c32cba26ea136c9a916a220f44d5425f939226dc41e89c684b313cc03342198256116210ac6d50a5a595a108ca9715561adc544420ba1860f9486842058bc61f24bb092ca83670dcc2f740cb819617ac32f41ad874200c20c5c81b2c561aca025c49d074101260258049204d05763198da282831974346413f8c6637f209ec6a11c6904de2d08312818b1d04062412986763662087c641057d041e1b5832882030fb42a840f98c822fc2071c0770415035e1b0851a81a709c42c140d1805e06ca063c52907a10316a358fe28167129434a409f8d3a0c92030c5a90615017e12a83a080bb109434a40419d9e4cb201fc41d214100e631a863f09b9006684c80118072424c0088f2f00323b6409a8047007e01f41f183f907ea422484e804100ba3de40b68e1b0422084c1068fef199a406202ecfb7213a422c84480111e5e006476c813500be4064666805d1fdd017e01a8047041a33c2020c0df01b6062c7db403f8072424c0088f2f00323b6407d8135007e4cec258811f0e52017c0208d4a80bf004479780191db204d401a80470272003484e80e107de21e2020c0111e5e006476c8135006a011c834806102ca0034070821522d20fbc84e403f9ef23edc00c8ed90072424c06f80111e5e03ec09a803f0962399408f403f9f6e00e484980df00223cbc8ef805500223cbc7db80191db2424c06f90691972420c18f90192e160b940d680608073004479780191db204d41fd8f79007206640bc9503086610f412f88531d1900e67bc80111e5e006476c80fb026a3edc0b68e1b00b612c408f87250e52340c389803f0072420c0c08e8d019e548ca7c8d0e807f)) (q (ReplayFast.packedGroup 6 0x12bc10b8fda813320347a38f8b01fe058c39987310e3a1ce45118fb51d7602647cb40b9842e5132046d22b0bfa08945db84f50789013e0458bd3004a48ac1e2834f004e0f1427986a70add009e0c29140804b014cbb3922b01161b7c35386810d0e1a2c00280b9004e00b401586b9004a013c6468bd90992349c036810509fa450420c83b7030a087c8ee8578809f1a9cbb38139020900960298025000a5d9c91586a7019617f430181390f3216dc04684112d560b0c064811109ea063c4c5804f1f59032e0298025000a48ac646857d0d4e28943c380ac804f02e4915808b019617b45128293004e06dcb5280ac836f06dc14980cb01720e7c99e85ed011616949e182a9281a087c9ec838c873f5d9c915846f0bb906de06585ed2ece022c36f86a7071254540db860302720a44a4b84f5098d06de36f83890526009c05c80cb144a17b4915808b191a556c2d280ad281a0e3432381b7031a13e21c6c1b9043e539c95c814f02f10a4e02980b9019628942f680052ece022c36f86a70d020b8c4e183e1093a0e7c93780310b6e50ec30182930712545405e920d05562b6ca154293a42202f4044949d01a5032e02980050dbe1a2c2be40b980a6022c5e992a3028a5d9c09c80050dbe1a9c345857d0b6a168c1488293031e527483e408b871a17ec3009767081648ac06585750d0e1a9c2db86070dbe1a2c05c849f093a022c11c857d870e044483e408b8a2600c4693823d011601b4a9083870af3044406940b9aece48ac065938101710e36300976724560e34065457580a600141c6c3850171032e02986a70c0217ec20586df18b2032c00286490fe20e3427e832d109215be081817881971a2c36f856f00a61b7c35386010bf6102c2db8607064e19243f88241047e032c693838d132e01b4b3484b3006212744e182cf12ca25a44ae8d2512d515bea4e838920f9102ebb38411081648ac246456b97ea0eca20bcc571e990e7e1cf849f082d15a60298b768ac3014c5b7455f85a61a6c416882b10121bbc2c44559880a442441088192eb226522abc2550f7200c41af96788aab014c4b3454f8bda1144305450780a631745c2426d80a609b2280c05316c913fe87786928493092427f8e09048e37fa27fc24d04963f62124cfe5207a092470944418d8e20ac377934b26be27ba019c03313c10f965b38abb06ee2be2037c4410385014e029806f142e29ea0e5d1730515014e28080530b921b8433084ff00de29fa029ca1700de141c0e580530ad2153a0e5c053039601bc53e83e50cf631f42a7c54f1505014e0378a1714ed010e02980428a971f043e191a5105a200c2c88a8e8397072c283ca170a95072e28084ff00de285c53f850714f629dc7d781cb15050d2e2e2834a8aa308849d24277991609da2a5c06f150114b64fc8a0523b6283a234c4f70841111e8e08b6687cb01bc54340c1882203021b7c63b0d060c421b2c9c306210c660a3897085133f5c1f28e91088e428a10acc1316e1055e23b85e102ad06ce95384f5064501be18c86db0ce619641b785510a5a01bc2ab828924ba13fc10a81b313c50a26234855100de155c280836f09fe278c5998b510f4e2d0a037c52d0aa211a418c86db0a020dbc1b289e716aa2cdc11685c5009a07f41448b47147e142437887cd0fa21dac8ff8b7b00de4f9a1b2c52d05a61a84234865906321b6c280867306de15142a5976b06ca08b41ab85bf037e17bc3b3837328061bd21b2c9db13be0d944ee454b89d614b432c83190db61404339836f24ba5bbc10a850506e617bc4ed8faf13bd14b62a88469063214041b7852d0a96279c4ed89df06ca3ebc4ee85052ddd152e280854b17aa2bca2a5c55117aa2bfc3558af688d3157c18cc4690b5a0c6423496b90a9611a4b2d82d30d420b94334850f0a0213fc2bc8b510922156c2a7855488d315642a582d30a021584234836f13ca276c4ef85698a163eba2b0c50105ca153c5b98b370a161552234c6550a8a152c1168b2706aa14042ac8319173215e444e846915710c663708b270cb20c622acc2e50a9e018a2a5c54b05ca15842a785588ac314b42b0850b17aa2bf22b0c56117aa2bdc0df93ed0ba515861b78bd513ad14b65ea852c8ab32f5457f455789fe2daa2aac8e709fe2dec5aa8b6b0a8e199c6be87cb226d1546172854f8a02072e1b78b270dc249bc0e5803d26a60fe4518454b97aa2c12113c2270ae914de1bb9579220e1f72296c4ff15f5149e34e90ed25fa1bfa031c06316fd13eea068d9c823b02f408e44cba6d6383cad385eb28d51326015802500cd103e2078030898f064488c877a898319dc28c44b39cee43021d2cc890749129e1b582cc84f7019419c83e305ca09ea140c65d05ee19120f7c28103dd121e09d8c03291911b608a817881832934060825888d315141d384030b7a08b424986a10ae206fc2a587e127da1b0437a4467817e128a22dc5a72ced105e20b803088a75a1427c4443a88607c221fca45087e286433591910bc228d451e850f0a1628e48858a3a887f46ec52086c7239619a451a90c514710fa68828c0527ce290c1b789cc8577171487b428585b200242ea835081d30b648e7865d0d520d341a893bb078a16d412c86cf0c89039e16c842901ce47cc75c915e81971aa492d80e90fe2032a0e2c7950951002600480cd866e) (q (ReplayFast.packedGroup 6 0xec4586926f1f865034022856715b6483421e8043008e067439b873b0e7a1cbc3ef87b302be11f47c08f5f02023e12023cccf1f862c3437c8fcd1f22513402382ad11f1010e6678fc3161a1be402180d901623c1402380b981723f32058c0430162011c14f85391e8102c61078ccf1f862c3437c80b9020a3d1c71194d3217d0116a0686a70352333c7e1922b2b8a2c3437c9767067613ac93293012e5231540848ccf1f862c3402288cf016101160db80448163333c7e18b0d016201146658749040e4012058cb0d00861d248f440298d0e1a0404586a7009a00044e1834307862e1c191816f031e00a42fe8603161d00a6353804d0116326c00089c306860d1c19184f50ae61a2c27e86872ece0b7c1b38ca100da0ee47e1817702ea32f434083c3170e05bc0c782e124564e0419d84eb161a03240148081017a0f6456d8cc318aa032c0588108836f332c3a48213040e401a084cc550df23e3c376872f02be3d52058cb0d1f8632f437c8105006647a482582b50161032e62a8b0d1f8632f437c81091ff23c2406581b723d1042637c8f971dfe032c7a84045999606743a4873b1fa201147ee40c9877213ac01880c9009609f41ef8567161a3f0c65e86f90162042406c405380a65eaa002c053000905c602981708be3014c2f8460b80a6299a2fcc053176917be029862e8607014c18145dd80a6400a276c05309d9174e02991828253014c09445c980a626622dfc053243d16b60298c168b53014c4fa45a780a6293a2d0c0532665166602986968b23014c888458980a62e7a2c3c0531ac9161602985988b07014c5be457580a62f8a2b7c05313d515ae0298b3a8aa7014c562450380a62b92263c053148511fe0298b108847014c5e2440b80a62e021f4c05315a90f8e0298af087c3014c58143b780a62e2a1cfc05316950e360298b2a8717014c5c2437180a6284217ec05306e10bce0298a6a8553014c555429380a62a82143c053150909fe02985028487014c4fb421180a6282a102c053176107c60298bce83df014c56e416380a62d62084cb0d10be04167e186f905fa3e2c0af87330df6083c82c40d99ff23c2402380b91fb502c65868fc3197a1be482580b11e0e3d747008ff5010a032a058c20f10be4a5a045c053000201341b88109270213f4045825d17a6026691597670919022e029800106e2013408486a71386173436f82cf09fa4e041228355064e05bc0bb81630a0a147c27a80d9013216dc0dd918f0bb2179c1d180b103de04440828b0101162c74583864316210416029810503da5ab43bf91ff0ed22094108865705e507b602981ed14bd041617a810483df014c59781ef03e2295417a8bc083df014c5158b19162e15fc0f741f1a6961704410881f0f4a1da420f8d111515022e97f864f103e5754045416380a60dc42e684fd27021a9c27c922b2ece16a42468c8d0b661dec72f410980a600041b8849f093a144c42b86df00a600041b884f701b205dc0b784f309fa127424f8513092e1a2c1aa86a7064e15cc2e68bdd013218340dd85d90bce365c460838701620ecc021810902c628d451c8d8b1465058e13f88cf205d04265ad8053021213b497f881f0ed2344454340b196a60dd4058816314b502c62b492ff103243b405841ef83de2cbc2e087c9040a194453941efa5fe193c40f82050f2a170497a8b30820b014c51581051662294c52582e914b107b652882e9148d058e0298b231e322f7a084cb0116462c7c41c8b12820b19a48c8882b07d2285206cc6a70f0d02c68dd8bc9232102b606c8bcc81332f74b2940978f0e15cc1c5856a81172cc458f81f11615013ea4e838901a5009635385b700060f8c275816d09f205a45878d47004a090c13e907d0116013c6f38ddd1b92373c702808701aa11fa045cf731e523b4c7f490131d0a021c07d8096809f023461f90150116013a046cf2b026a3b52045c20d040e3fb2027c0db0dda07b405881ab1cd1009612282c3004a0dd47098f711d063c9476880cf1b250096012804f1ee638547948ed320263a1404386d6809f013c6e48e2f1ca2036c9d5404f81aa013c6f38ddd1b9e3814043847e809f18141438f65172a3c3a012d07b1c263dc47418b951e49000e22784510485000604586870d160094046804f191a2f4c19d976724561a9c27583c527760d3c1778027013239242f585e7247213840c683df02e6203462a833b0df200047d9800313a64362001c42300061bec08440039eda3d64211969280031be44068c5517a60d449dd833b0002058c00181b708464e142a9943b2b323d540568104836f085c1068f628007057c39987df000651842a98fb30b09058e1f789d880071cd439984af0846011437d82171fa1000637c880d18aa4eec19d8293055200042a9943b2b32000c0af81b70e69000e71c8ef51dee3bc4779824703dd00062c293850fde00d400080030e5e058c75442a987de3d02149c217041a3c320dbc6f91a4e01b447182a9010e0e34056c4372af902665e984eb0f32556c2d280ad02e64dacabe8d2701021be44068fc3013206dc149838d19460aa21c6cf271d5e3c1c78082f117590aa637c82fd1e110a4e71c8ef112123bea0dbc6f9008e032c0828f5105fa3d4a082c0470f62041417e8f60820b3d747b482132d25032e02387b101fe058c39987350df6) (ReplayFast.packedGroup 6 0x29a0b8c5c10b6103a61b180e882b70b2c910413b97464f4c20b40e38cea038c34640f7886605e2043c17114fd015e7e7813b021a436c06f819b0e6e1ce4386872f0e3603dc7508f8d01fa33aca65808720ea43440ad8057067a42c207bcf8d03523f3c09d90db01be066c39c871b1b7228bcb858ceb01ee0b9483a8ffb044609840db8439085a117cab9946b031a062414e82a521623d240f6800c836f2ee426541a99f9e04ec86d80df03361ce468187370e5e38ac7c680fd2e164a4c1ab948280af3bac517805726863bac7e78f8d036e42641dd90db01be36cc6db8f491cf228bc28281a919a65c2c33884910cae44bc17387c480af3f3c09d90db01be28bc25884d300ae3d220f6c483206506de7e790db01be05d40bb8f8d1dd638ac09d8e45083653eca2a41a99e92121c7754161849a05820ced3530599057e2a2864d0279056628a82968213193c1f384aa820b185c986410180f601cc27384b681c3178c9fc40d98a16143c21140cba34a1bbc9a440c99bf215a2009c0130aa502e61b182848163171413740a78d2600043464097ae8e0d3c1a685ab04820b8433e4095800e0e4a049d2250ad5022e6a08552809f411c7be906d0e0a387a023c2c10a920d7402a8568808b554cacf4017829a1092009ca19156e2af48bb89d48003005c000836b008a004c353868108d213cc27e8307020605e405380a108b200744cd85cd009e011c13940458dbe0112033c193009901163458001002e004c340868708d213240228caf26ca14642e7404586c21a9c23487872b3613245c384f90d4e12742898193012e262a00bc01300021a9c340804509e60a0408184fd02f2212402280170a4a1484168401780261a9c02284f302061a2c34386810002019c37c84fd050205e49b589c308d2011c027801680cf1a9c26a851f170d005e03386a7060e0b6c3a1833505ca005c2f6808a802f20341c3811103f63dec0498fc71f3e3e4c00b8f98812740747f890451d26091c1d0408b901a0b6c3538307066a0b9413e886b05560bbc0ac8cc30a3e148c2b390c725821ec47e180d90126022c7b5820f048e0d02049cc2301723e8a045c80d2e9a5c2c71940678d4e0a043a1857d0bda18343538281060e0b94275943705560bbc0ac8cc30a3e148c2b390c725823f0c5758e871d7a203476a8f7501b257945de871f010e12bc745404f8bfa180c59440478b4616ac5948bd2808b013400080470602004c34386810d4e0e444228b8700d6133c0c980450321011e000806b0d0e1a043538391108a2e1c26784fd0026011c0c9819100ce0942023c00100261a2c353868108d213f4343806b008e022c0bc830509f216b484a8607196a158c36f804e811716b4424909480d70d8c1e240478d0e1a0400086a7072221145c384fd0026011c9b581911315011e00086870d021a9c1c88845170e133c009898b03260644023817900cf0c14022404780261a1c34080010d4e0e444228b87131606440c984cf0602011636f8043870e0a8415180bd037200ce35380950039004e009804c804b08f404940138002010c00982310b560d842da8237046600941c3833524f656dc98d822903321a9c340832702de13f40f384c100ce096428289c3060e00cc16782b301de0444023806b16c628e40228aba80d73ffc058806b008a2b040458c7926de124456f406b80d64bcc523406b81920e9c9798a5c808f04440238fff00d602c402280cb01922cba065d2f303d90326524911d14ad02c658086a1016203245df911d1725032624892f30ab62f82058d2f3171d01ae7ff8ac1011631e42488b2f0c9a3ffc2de806b26562efa045d2f307c501ae9b7825f15ad011e0888b3116c628e40228acf0a060ba456c40458bbe19bcad240258a4a019a009c0430b6a16ac2d18001066a05bc0b480130722133c8a381af00ce0774993823d27365da42d240138d0e1a0400086a709822e1c0b684fd02d20cd420c816f008616d42d585a303320cdc17284eb0d161414292852309e606140c1874313860c1c16d806d008a2f4c14797692b6e09f411e8369071e011c0358025011a509400983211cda3d947638083177901ae17283030aaa14f43ec87950f86022c058806b1dc237547618a1d1dd102c66f08f091e6e28747a3408b874653ec254806b1e763c5477e8f411e8e2c84723406b9a9630949ac84911ffe1c6419084b90e1a40a40358e70808f41f476d901d1fe23cc404d8e1c808b000429286a70d0213cc18387430306061429184c1066a10640b780430b56181cab392a10065010e00083350d4e1a0423480470086149428f852309e606140c1874313860c1c140921105b607ec1a98033822205b413882490065010e000868108d20114340800108d2011c02184f8808f1a9c2fe8264808b1a9c2b940438d0e1a04000816f0c8e1a9c0b49147092e2e1c34586df09fa0f140cc8335066e0b9427581a502da2f6402280432a2a0e1c08893a31db642a48228f311f66038409a827a808b023481f8013212e3b54846821701c209ea009ceab1dee004c6ee40438aaa0c0c283802915e62be46c58af4805300a467e9194805304a49798500800300040b7800101160134014832d2ece48ac24b849f2cc60d1434386810d4e06a432395a9093a326c19d84eb0d161be41b395c509e613dc27e81770ae6))))) (q (q (q (ReplayFast.packedGroup 6 0xd4a027d1e100ce01340cb80e5094a0044103816f02d205b4258804f20fe3dc47688f251c2604d46a58085272601042758221043609fc91a8d290c31013e33b829304fe0a7413d804e853b0b245d080c884df493485e4207809a4784033820709ca10640b68169007a0044258826f20fe3dc47688f251c2604d46a5808500824e4c110821b09d614242858d2904fe48d456b426f80ce069410384e50832065c0b68677002209bc342829304fe172c14b86070bfa0b14110800707821dec5eb9520852f0a3c02742938a323c8c002428f84fe09ee91a88ee84df019c1038169002212c479a906f0e163b7a103d37b0c56136c0338677195e093c13f816f02da42bc02681a3034a5be483e806507e60fc41e593bf2db623ba032c06508b2081a127c62b26f6093c8c641c18bba07044ef426585fa16fc83f41c5808a013208fd3d1038a207a037c0fd0e1a1c8c3978d0f291a047c730867100dd09865568b0515f62bd457b866b2599097e7e48e9d1e8a3e1c4908cd884a34ebc870424d8b9a32cc0d987f0849712043fd4249872a533c27f424796e22bec99a8abc847b16fc00c4233a0022914263823d06c24cdc1d489cd06e6286451c85c30cd608cc995864f146d08f62639001142a194411e8373087e20ac377932124fe273428d8a32847b400451e8a45098e43ec4e6835d22122064876843f047a28e41e185af0a162054120d1ef27e628d211ed001148a131c0ac91971476111451a423b90660a4a113c63b044d08d628683be8467143c51e4087800a021a09fc63b027d04de2da813681d303a462940cd86c60332025c4150095086620185e30d9220ac8d284ef0c46187c15d4217854e34b2106c373192507b617f8568837f19dc91841a78a2e31120a8c2d503d904261f6869b0a4e202440c810481bf143c24886690212193c1f687c3097603ec67e92d30a76037c8cb855f2e110536b57881881c7038c6cf4121874a371a08cc6690a05043ea189155087503ce8b7817881d705343be40e3a6a6080206ac5131c7502d60318b70815b2a34b4e409590361ab2040c39f2dea1582023c57506e206fc1544045808a3efc13f4045abf25b54ae68fbf2b520df4ba380450c8e0b3c1aa8c9b07d64e043b984750a0a16e40238a6d104220643d2808116622d3c53e89e110762d82040c08116f22cf45ad8b7f2d6a2d32040c9a10cd20204248852681032cbc8c38b3e808f0df4ba395a90c8e4e04afc96d52b9a3efc0228569073e058c143856f0ad61e9c2c140458c7618cc1be85ed047653fc65685c723661dcc3f8810f2d7e0ac201ac5c30c2500ce2f58485189628ba014c04f20fd009e04a8d74802b28a42878a1e8023004402d80270d1600a4b0e8011007a0fec079845902a20194341868904463c5c00a826900da5904022803309320d3c6554033aa4211241194029a7c20046026868b0022139409c861080230544013868b0c2203c4019859b063e02b42e68689044a1df456d8269008e1a0c01a819900222cc457983191ffe2ad459e8377214e3cd497984b5060611041db401182a2009c345861101e20ccc019859b063e02b42e6868907f253fc112877d15b636f42ea82690d0600d40b48199010202d4136816f01aa00440dd83030aaa4e0c0148afe816b141c5bf86b5103e1e545b3928d16b5020601a838b02a2009c345861101e20ccc019859b063e02b42e6868907f253fc112877d15b636f42ea8269008e1a0c0b48081037602d40b780d5844a03c4199890d228e0ca432380bd22da007205ac1bb0b7e0bf40b6858315324222056d33925450206112808103c616fc17e816d19bd0206112858504fe02046738588810305bc0b6890d28fa1d74855407589da0f82019c04704fe009c345861101e20ccc304956f21f617b40a882250efa2b6c1fc8dbd04d21a0c344803502d2012c0b784eb003200141728111193a0c6476f8f351efe567409a803301022ef2023c68b0c22172c07883330c120fe46e940358eae009e345802702de0042013c68b006a197417283551a1a054402380271882069c03a80ad01d605a422c807d07f60fe41fa83cf070e038c486827d258e396405a8b9b1692159406a8209001a0b0c467830281ab04647738eb71c6e03545c441199a9604d461284b50e3e432c74d8121217502d681a8ea51e9a3bbc872851d21be43541068135016903ae01a8047004e310410c40ad808e009c8f04075ab9a0d8495297692c81011e0d2803501e203ac341804700ea453c3528355015a0c1c13885ac815b12f46f74075875237ba023d2eb071100d6345803502a24a8c0064035a4560acc6868151004e31040d38683006a05a402383db29ce01d2023c2b306aa08d41c083c507b6539c0238eef1e9a40d47fe8247242900d60138c4102a2069c341868906aa3434258812b094a3c5c11180750d520e041e293bb06920af408c82e1006a23bc251816d23e101d61aa85bf2aa61b4485c403582723434446800d1dde4394752803518820f6c11e4035842e00d403a80f301d6255c86f8e2d1e9a0fbc041824b026a02b211eceef1e9a3ff411bc2f11a9508ce2df82331a1a5a341c34233a3ba04440b680d2842719740a0868f07f61162107c22309e1081e93385be83db19c438041b7847208f4019419da26606720d4d39b085e133c13f419b8cb6) (ReplayFast.packedGroup 6 0x842056c04d04fe01fe89993530bd6120491a80f5015a49bc03683af231645140b2867f031201fc23094a302a65adc0c7418980da101c240913b238e054e05580f784c605e2056c407246a12042e593530bd602b4843913b2ebe471c055810e815b4d4c89980f5080e48d424085cb003e022403f950b08c250c4075877d078e1fec0ea80ab061a063cae585bf2d6e0a446248c7119c234d46328cfe80ff4d4c20392350902007c00b85eb01122b6c056969d27b6060c0ce8111048a02ac1e3914502f209ac1318d3919ca3254626846500fd03d6203848128ba421c0c4969c804f120489d87630532009a044c68b006d010e2b482350a0100de0a980110d061a2413480f524de03dc2ea86111b7a089489991df0efa2b6c01b8089015655bc21640378022054c07b85d50c2244cc12f82250efa36f407a8683078e09fc021803684bf02e495140438096005c1128269008502867c18ee527563892021c33905020bdc2798043009900de89982690d121a0c0088179006e25e413c84f3170e571488c804c811309fc049817302ee55c41988019009613ac1128005121a112c5c380a101120c0cae285552abe09f412f84770b522d241d3902281ef054c61a4017802e1d5a07ac15329e9005e15491e10dbe17a414986a50a620e0c17783672d86479c07a8489002e1a5423780f72b89005eb619353033a005c07bc0f704ba0c121b3c29304fd0d661a992fb135d0d5e56d93f107e65cda1a3c41b04fd0d162b0880f14fd0d0e0b7835086831aa4206401f803e013219ec66304fd0ade008815c803f011400f80d7033a48d413f41bd81ae08ec0de85010fda0e2a0decd53037908ee4198560834f3b5c7718dd7153e3b1200fc04d20020cf40228233003e03bc5bc8b5f16d22b6c2f182b6803f035c022834101ae2e8c0228013003e1404040838a803f0114119801f16e245dc5a6401f8b86011411980d70bc619ac1bd93632206007c328847317a64a9411d81a714f10d064f189d5100e27744f089ed092a5c4a19ec045033a035e06b827e8667302c93743278cb65be2190c4930bad0c7e1198a2a861719ac55f42dba4922afa139d27f11561acc7f3824796aa4c6c2aa4231a70201320ffc4fd0125014e9738b7f03fa4c6c029930f150d07f6283935f13d907ce28581f31056464c0fe80cb251e024cb0f855483e7142c00791ef173a003c36f81ff03e62ab433592e315ed07ce1bb82311576501c0ac864d06b607cc560423186ee0f5c0838d89077a27520ffc00f03fe021c40a81591b1243141f241ff955a29bc33586512dfe501c57a90c515f107f641591930196024c1aa96190b7d074e36f804d030f15840228187048e29fa0c3cb690ac22bec0c3961f13c6074c41586ef2c9a2d420e9cafb16e2304c55e91bb2d2a481c5b68b430a0a4b7c02a418796d22bec5b88093030e2dac98d81d2830f2bec5b888ab103243b40c381d398c60ae455e418795f62dc455e810700aa481a0adc56908164f942b041518a024a142b04093812615aa083c36b020d024e0ad804d012607f4596409382b60a4c5998151009a19cc80083d30dbe54fc5798093166e3f545194151809a056c0a888bd166105460ad81510c9a061a0a8c15b0526013459984952c2a2bcc34d83d30eae2cdc1c181fd156a15142dd8a33165a34fc0a8415b82b62cf20c3c3d3166d056e02681d304e6056c41586ef04620dcc0c3856b03fe4a9c0d982cf09c22cbc598864f092219a42c741d382b620ac37781870ad60d840e98b2e84e7056c41582db234a09ca16dc15b10561bbc0c3856b08e20c2c0ffc1ff05b50c2e0c38045046211c42f5815b10561bbc2b5836300120b6495283a9277616d4ba480ad06a646d4937881b27a22cba0adc18704620dcc0228233061647148dd815b159a2cc486285f6846308c418f8bfb030e0114b168232863f15ac0c3933710561bbc0ff818721f64cdc16d430b830e011499f823285b715ac185929113b508c60c38045046109ce5978b332c6e2cb2118c6bf0fc907fe3288a768213193c33484910a1e04220e9cc5f27a1061e55a8af30ad6061c99a8a76830f2ad4579837705aa19ac2b586bf165e47dc3278c671666276c59a858f2636124459b8b3126de16ec33b851916724cac8628c0682b7143c565410784621734161827303a64b94083815b0cee129416d81ff2d225a341c4818d030e40c216dc65d2d020d4c22c82da861729dc6a8856a860f276c4f191930add0c162e584270b6d0bfe33a80a685e3113c5ec42ef8bd21b7c33986d080730e1c088803885cf04441c390b085c343b447891c514550b6e34983d112a10b461b7801c84eb17343668274858336f418540438cba1a9c5c383010326010c0c8405da5460172128c25121a10aee2f38b00856b536c9eb42ad8c025582154c1fd0099021e1ac8086854b0a045fe42a3a456026414e913d0c210a7e23b8c8e853b0d4c9f886110b9a5ada149d6f1009909ee280840b073e204c2b5424fa3c20396027827f00ce05a40b790b120fa0f1400280010989013e02684fd00ce00e40b6804f174642ba027c1970186421c01c95e31f8a43bca1886750aed00e60338207009a065c072867702de05b40d1804f0072136c315824f26ca5be413f827b2bc648d4112891884f709ecb0c830320f909ee2e580c507aa)) (q (ReplayFast.packedGroup 6 0xcc600b949c80c7005c0314055802e015218dc0170be10c4e00b860a841b005c106430b802e18f210bc017042d0c1600b96aa8607005c2ee42fd802e2f0a17bc0170b5d0bbe00b85d28253005c09442db802e233a160c0171ab1044600b8110857b005c9dc42b7802e2e8a154c01713590a9600b86ba8543005c9ed4299802e4ba2149c01726d10a3600b8590850b005c5c14281802e2b1a12fc017070d094e00b852e84a3005c299423d802e14d211ac017160908be00b8b668423005c1c641e3802e0e2a0e1c017152106b600b8a8682bb005c4f64147802e2eca09dc01716fd04ae00b8b5a8113005c5cb40618bda00ecb4296c3129613e413f403b802e0184044801f17460174026826904fe078c2f6803b0276094c30784e9054204aa09dc5cb04d20a442138dbc8257051c0c8403b802e027c04480611746007c13f803b002e42cc10a83e51ffe04ac2c2883d1b120982095c017169a111c0e1408980c21394273827f011203162e5854e8113005c02e803d01120a1402683871f76005c026805d00c200f40448285070e47e4b3d81110cba139433b8269102251ac15288ef00510226030827f0b96139c01e84e50cee017402680e5011201149dd93f506fe031431886470579031606281272e4e23740bc80a3086e06b2062c191018a138a044c4e5007a139c030827f01ca16fc04440e58156113c66096c2811300f400c4061809a02248cc84e500c1022627e80892dd60b0202ec01702de05a402681a501ca00446dd812b00ba17541a781e51b7a13e4308816d04da4cf416481e3094a2e8a072c017025605bc02681a300ba17541a781e51b7a13e43088169216207ac34a82252546452408882e502822fa42f682b10cee04cc09d405d802e01340d181a503ca05a40ae812b0d2a05bc0f5834d040209fc27c85b508a617fc24683f322562b6c03e805d121a0844158813301ca005c12883e4842301340d181a503ca0574095869502de07ac1a68201091a0fcc89581d503c5080600b816d02de172c2448457085e153c09c8065044649bc2bc415d802e04ac02681a302da05a40b7809f07f6004415b94d1083236ec1a6841b0b9613f421793530a9e49bc088803902f602d4100844f04ca16fc0ae4201802e0a5c014815d8a2229d2095c16d02d205bc09596412ca2057400882b71b760d0c11e415d802e05bc0b6812b009a5904b2881e508a618440be82692b7a07ac34a8ba3068609fc30784630bda07a2095c017009a06940f2815d09f213f40308dbd2d7a05f4095809f119e43820aec017009a0dcc0cc809f0402035c0228233017242dcbb4806d02ba0d0c2ea80b508e6178c0e893608403005c02681a3070e17b410086090b9609fa100c2c508ae09fa0f6c12b0c5623f45d341eb8c6618ec34641e9802e0e1c088826483cb3674008894a83c7005c18941d5802e233c04f41d1802e23ba0e4c017071106e600b8b4c82b32af48d48ab68297005c52240ef891e4accb07881e81931a9c2e381d10b6d027e00b80ef13ca027c064804d008a2bf45b48b790ad22afc99a8a812636041c5b98d9516bd03be00b809f019201340228afd01de052c5b48b790ad2186c097882b0bc2176c3638b4516ea14548628b5e8297005c95a81c5013d0326064804c81df005c1858b788193005c0648a8116f215a404f804515fa4cd455f40c9802e027cb0592b5013e582c57e8abf05aa2d4c00b8b79009a13045af86690ad2193c608409f809a03240ac81b9013e13f428f9199064606cc5a982af03d9027e00b8abf0ad206e4540865102962dd451e8b7901922d7c077809f091e4e020dcc01702b2052c064806b01d2148c0774159802e15a45bc8a3d15fa056400b8a3d15fa08bc5bc814b16ea151c2f185690192064c5a281b915021d943c08c4f03fd06e600b80c90326052c26080ee8297005c0648a3d16f215a42f38adb06a6052c1ba8afd045e06e42e684fd03260d5c0498b45000217043628355000a26cc9d1955b25da09c20dcc01702962bf451e8b790ad205660e489e48297179c2b480c902b227940dc8b730a8a193400b85690b8628f411580c916f2178c34d81d5104220643dd90ed07fe052c8cc8ae083ab4c842b441b986a64e8c03641938a4607a20acc1b31875032600b815901920cec1ba8b69147a005c5bc8569039227940c9882b2e2a46ec5a290c516e9064e2b486ef180a2a0498d92e716e5057e2e685eb0f160c6a064c159009a0c7c00b86770ad22de457e85e301ae01444f280c915022afc2e186510cd65caa0acc04d02be056457e80d713c9057e0c9801706760dd42b48b5f16d228f433484950a2a178c365882d1056469488292750eca024c54081b906060db45b9815f157d06e688282da82b3005c0c98245063e178c5af8b6915fa14540ac83550192002498a93bb05b22afc1b997492e2e0d4c4178b7503d603ba0accb6916be15a40ac819396f2005e02691e10a56005a0c4cb3f16a229ec4ef8559146d054e57b8d5f15fd03d62df82fd20c902b62e089a12655011e2f5801726a6013405684110a4613f49c0975f0126123c32392d903d213a499d926f028e064c0c88373015e02fc06181e7178614041c2832b254a131c2dc81e3037207941008adb077603d42ba80470be903d633485e32c5a20bc416875b0f860a34897822b0a1e) (q (ReplayFast.packedGroup 6 0x922020c27f0b96060c034816f02da06940d180410c6212f49eb81e500e2181c22b8489085e02f4a53822300ca044406940718082079425e93d704fe060c034807102223644046c12914d101c602084cd093612640d181a503ca12f49eb863f04fe172c034816f02da41f403283fd085601c4289827680e314a413f816f008212f49eb8069099a41f456d81e50a0a027c0cc85bf06ce04a497880c6808314a433b81a3034a09fc0bf818300d205a40b7816d00e2023404b86110be636f41e3916709be004427281651b760bc410e88d9008216fc6948312812f106c0b4816f02da084c244820101ca1a542df82a51d063b44709908120c241e4067811b2a4502360d1808d09120314088408d8b9618242f6811080e309fc0c1850500d205a40b7816d013e06940d1819900e211cc3038457085e14fc93787d70dde025c04680bd0221025e0d1827f00e214a404b84570cee2c940cc809f0a0a11cc29f87d521da10bc93785fb0c0e01a40b7809b01ab16fc83e409b82de05b4b0c82712846031c05a40978332027c282807108e614fc3ea90ed0fae1bbc294827f085e49bc0d184570bf6181c33b817f030601a40b4816f02da0044152868515b61ee40468097018e026c06a8c890169026e04d8367193a492a063c6c9267e167204dc5bf1a9a320c0694097a4de4cf408e81f508b60b4492285bf01a50236106821b061a09c404a812480e314a433b81a3034a09fc2e5817f03061414034816902de05b404f819900e2004427284a5054a1a1429e82f115b61f5c3ea86ef21da023404b83ad0136031c07e8075012b268404a40fd88a23642063cba11b22044204dc2f1013619045598d4c81370bc46558ba1061a183489f85d9042e1b241b34097802254841da81d7227e05942df8216811b141404f819900e214f43ea90ed0a520a940d1816f02da1394178827f0836060c034816924de1ee412b859f217a0b4422885bf016a04448e58a7480e314a433b81a3034a09fc2e5817f03061414034816902de05b404f84df1d9609bc93783c704ae167c1ff839b003a01c40888215024a4cf44d080951032474487881f3025501c62cf807124de02343fb83170aa2270c83e906b1db63cc463b901c811b16fc9358aeb1d06384c046907721020c947f24083a6362daa034c16902de05b404f81a5008a08cc06b93bb02164cdc1a68449069e4c44b3481590b560bbc034818302fe020c129801f044e57dc10195c5246a12cc0de809281070d3431993bb067612c404b820304fe30fc1c7841b0ba20784256809b1d063b447098f7120223f9404180fd0329026e0638ef91bd23ad47b3809b1eb5031e61f80c71d5a38c46e88ec91d7e03fc041819583565b42063c0c71bfe08dc6ef40c781fa4a4c39987350e4e1c2440595231c8501a60b7804502160564177834d0c7618cc224933701ae1aa419d816902da027c0d28069175604cc063827f0836174405a85991c3e3b747be81af20fd042e0b793bb008a1aa40b4816d034a06140be8181032a009c13f841b06fe35540ee867704aa042c24584e300621a141ca834917ce0f1a0eec0d706760adc00f80fb1f1207747598dd713fa03fc9c6929283bb38a40d7c0fd25261ccc39a871d0e1233aca9189771cfe571473d40fb9e5a385c7448f771dae03ec0428c872a4506560c08185227609fa0acc1a502de4eec06b80450466027c0cc9337069a0d3c98896690b4616ac0d78505030605642948227003e080cafb95c5246a1834259809308e60654419415982de0d343198449266e09fc06b804502b208ca0d7c16f069a18ec3198449266e035c02282330d5201a45d58133018e09fc0acc5d1103602d44d086ad103243b48e2815880d305bc1a785ab069a18ecb349311277601140b681970d32089c2338068825318fc24781a508b20cd4000809f002201142f685cb075e118c08e961f073a05bc0b4844b299a07740d782b128fa1de42db817b049e0ffc10a8125103604a403b836682531acc40c91d103a213ba092c5850252084205ec2a71b223c5c10f83f315b64c4a02ec16d027208940a792050c0e027c34386810002001c32293bd14d22e1c3a182dd00ba0f34034cfc504fd017604f8607000e180c2fe82b7017a065c1b9825f060a0a44034805d012502f647b877b06a61bac05e806921d20e5c1fe40b3933a0da203bc11103e6161202ec1d30806106c02e828d00ee003c9a081f3105e0c1c31183e12cfe0e7a03bc1b903c608d41b3815d06164fa431281fd045a189c8d6405d808a08cc06b805d00c30da40dc81e322ee057202ec41b267e20bc41583070dde0864115856116860414621403b82c60e7c205831b0085009e04f804d00ba00ec517802703da049403b80b308a20182059c09f00ba00ec5178027009a07b409280772a06049c33b82e7067608cc05c869529ce0264951960d06a6106c4a584d90e821e247c68e2b001a0214a7888c50e8d01de33b807700fa46dc059402783aa00ec8704017802e009a0dec0170379014e00b805283fb005c0fe4187802e061a083c017020d0b9e00b82e68073005c01c404f802e013a147c017051d070600b81c0802b005c00a4297802e0a5a130c01704c1093600b824c80eb005c03a40b5802e02d21b4c01716e10d9e00b85068687005c2964339802e0f9210ac0170429) (ReplayFast.packedGroup 6 0x134008910b032611ec4f0835b15f1010e02680a5012e010c05ec1e3013e02de2b082870aa623b40b140a5824a0114177409b83c619a404f850f092a4a143e587c309720eec3e7883115b6056a04bc0970172049204bc09f03c6010c2b086210f9e025c1cf92ad02c5025e04f81e30086158428580b907c217ac04b90c5020219dc205815f0862154c2a38667119215bc2c182d5057e20aca248554812f15840f186210f9e05443318092811f08f4013408d808a078c28085c9251a362c102407b809e00969c0849d0c72191c29184112332064c2f586a70526097c9a281b724261b3406481f90556079c8ab80730049013e9c086390c62148c2089199032601141e2838500d60cac0bb85c723e213ec1ac825901c637d2021c04f050e058c021910b008e01349c086390281010e0b184fd0126013c14381e3004e0e7c261840b0cce010c03cc6770a320132027c079048a0b941368079048a0b9427e809300f6160c2e3865b009e235401d8385009901ee03c809f012601ec3f387bf02c64a343d3850122160e7a03dc0790ae2058a03cc2e503c6027c2b785cd009a064c013839f0a3e17842808a8f105e1eb403d80790a36058c00283e100ea18a203cc09f00f209ea03dc5cd013e17b43f4835704f501e62f3835680e705dc2f2407196f63f2c5aa4017a21609fc84383cb2276005c33b92351b1a303c0368b25016900b627e8368802f005c885801700f60d1c049802d029e050c037832728624a6c26f406f82da578a016c017013e0d1c049802d00bb14a4026402d8902172c33b85eb210e44ec003812308ba023c26b823f0472097c08883b2802f005c13f804d270218c431c80a6802f13f491a802d002e01e402e806500e60b34055806f02f2129c05a406f822e02d2032c48100e601e42f5806d0b4a0b3407688bb08f2044c07b405d8902172c04f85eb04a2573c89d80071002169200bc48100f201ec04f85eb0832094415495cf002e1692016c07900f600b420c804c805b00b427e802d080e12042e5869100ba01ec04f82a100ca50c4087824b01560d9c84a825100de120403280792862172c03d810f02e602ac12580a3024202d2037c14509a20af2032c07b24de46d412485b3066e02da016c05d00f601942e3806d24de56d496c806f04fe01ec93783b1005a4b64ada806d0b8e01e4353800127021ed43c3941f02620552037c0790bd6053c0a4862d2bee16dc3c3941f02de0d92034d2f902550196049805f8256078c2e093d1103e1e54117928d02750176331894b046209fa027c2690cb601b42e3867706661a3c0d882f9294e076a020c0d7049a06cc8cc401b8bda172c00d80c48073094c01340319526294c5748b1480571e9c56040298cd60462008c011030a060413f913b03a200a40088185030209fc89d85cb083606940be837300d205a40b7816d013e0664015853d0faa43b412f85ed267a18341b396b721ce5a548f78353174900ae70b8f771dae423c7448f2d24c2036c09a806f0e0500a60088185030209fc89d8027034606940be806902d205bc0b6809f0332115c303837304be07dc147933d08e615043ea90ed0fae4414244913b0836025c2098641059e2f9c114802906ce439cb4a91ef174900a619f80fa802309fc015804100d20044b17913b02f600e2008c1a3034a00ac20d804100d205bc0b680310022013c01c8111026600a413782891c3a4e441478e9480531224147907f00ca00a2027c6770b96106c0b7816d0bda4cf4306845709122c940fb8ba70266074402e4011806201040158027034a172c034816f02da027c0cc84a50d0a00442f6860d08e6109c0d485410fae013c10381d10135013e08e85ed0346049c09993a103ea116c2ab82e300bd0046008802b08360104034816f02da00e4088812702664e8401482971d060f7453a4031808200ac01381a3083601a40b7816d013e181c003804f024e04cc018808d022201c427293a105e20a242df8a7480e300ac0b6816f00d2010420d80270c0e013c099809f000e049c0188071011b074404b4071808201a408881d1215d00c633b81a502d205bc0b6865d1742106425283ab2d025be44868071059a0294ace803080e30474094801c809f009c33b81a30072114427281bf011a1372015c04100d205bc0b6809f0346066401584730902016c01382b70c0e14fc3eb809b009e01c4096409b824a044410a933d0123032c947855480e335d4448802880570104034816902de05b40d281a3005605ec038809b056e024204dd0872bc63f1448c86751169024604f80070b96009ca5285fd0b6e23dc3bd8091085610241a9933d08a20b1493790e907fa1a2c72e844d034e16fc07a8f2d202e381c90c40718b9648d4308860d056e17b4088804f0d1600a2015c1a3013e0104003841b00d205a40b7816d032e44ec01382b700562f6402e865d01f22eac31c836480bb09942df8e171d1241041418de48057010489d82b7004e065c0d1809f000e01a40b4816f02da0174015841905e203f45d081e88057106c03e83af07560cbc04b92d5034a00ac0ef81fb00e1025e13e933d0b7e385c6f28e8880e30b3408882451dba3df48368ff308ca407a02ec01100ba04e4448839d094101060b681a50346060c13f804104a617ac24084072bc611aca1889192a1646d41f89623044a)))) (q (q (ReplayFast.packedGroup 6 0xdeb9481d50067005c560866b168e00b62b6809e803301ac24e86390c8e123c04f801d09fa024c32e800d00021a9c00b83730392097c0128787056a1a4c0cf8adb063206ec8ab81d5013a2b0414f820500322eba013d353164900760ff800d24de0e8c0008017083653ec56d8027003a14045b180230c9e48bc282837307d60ce200ec017013e143c00e4027a4de1274ae993d68047140414d8b62803b005c571801d046200ea00ec64f07ce564a00dc47f07d214dc12140198c9e48ba00bc0190126006c0f1809f0256005c0dc84fd06d20534029401783c604ac327809f0032024c00d823509fa0da40298493103e20648e88017045e200c2ca813d0501005e0068019012601342e585eb0902183400d809f0cee14a4684962f2276421c5eb8017000e129405f845d097e1a1432282c9003a4e7a00cc01b03c600641b48053103e1e54095864f0926360409d893b24dd00660f1809f02564acc41087a5004606e417496c107460062011c04d0836442c291938100be133c31c926f2ba6066a00dc04d013e008c1b48027012600b4410801b0372442c1c285c700bd00b6013809303c64acc095401b83c6170400d4027805a008e02680450466003404f84eb01ae057401192a505b20d8c1d485a30b5616d411f9749001208bc02a83530c1a0184142842901622edc163809280470134022823309d6035c0ae822b03c6170c04f86a9035a0d748848821103257cc8e881b90bd6008c04987790902101c14a806280474a141a5822f218a0a1200dc7a5083e04ac1d183a7003349bc09d400d809e02e401980270036013c261804d0a3e14143538043013e00dc27e80930b8213cc27a8695066a008c2398455007e49bc025820b003205b40b9943d02ee24348db81eb00921994039805f2ae2003410480691f9e015c06e8d0a80d32cfc5ab93eb169d006693784730126170432e806900320664346805f0a7e19943eb92d30dde193c1394069812617041aa82ea8033170400c817908da04349ca830900be199402b85550a2609d202bc64f26560f9c9ad8338807f008c019804f006e1a5419a801b009a13f4b0b941107ee01b420c8301041e05e2011c033009e00dc34a83350036009c04f804d0086147c27e80930986141401f80230746459c02b8185030605a40b781eb0c2224348a385d5065206ec0ec95a1062a044418e8b4680af015c1aa830100da01a202bc5c1003205e4236810d272a175413c811f0aa900fe01b809f02da05cc0bb8eeb00ae0062011c03324de013c01b8695066a006c013804d0a3e13f404984c309d6008c0c2818302d205bc0f58611121a451c12d83292b420444856803f1c41008e1728f8d25de38ac0428bad1dd605d408a916f272a006401181611ff501c60b98177062100de00d81ff009e00cc013801b009a147c20d96eb006e4c6c8c586110bda067201bc033004e006c026851f08365bac0389353006e013c26185050086027c034835500f6073402f95a10b0248f40ab9021146a2fe45a440698b82106c175934b08ee206403490ed00be3624997407b86aa15541b38dc70c9e2b8c0ab810d07ce4d6c5a040718066009c00d804f0986013428f850500860dcc12f80710bda13f404996eb231601a49a592b30aa901a6049881921da26fc02f404f809e01a41368071ab42097a034c04f06e600cc013801b009a147c282804309fa024c03885c100d24a9c31d816b1fce267c02f4069809a01141198033004e006c28f85050086027c20d807100d249bc03d802f2ba63f02034c09500d22062038c04d009e00cc013801b0a3e0d4c151869522665bac14e404f8066009c00d804d0a3e010c0278355000a570c7f390fb09fa4eec119808b012601ec600805e809f00cc013801b009a147c2828043013e013c87d804504665d1c27e80932696206403d806927ea0d4c2d1813f231901a6876806900e20d0a03dc033004e006c026851f00da3ec49a981da80e308ac2e0869b058259640a381c310760222034d1ef23862d8a027c26d0086006c27e8093269620843d285c1003205dc0ba82450066009c026851f0a0a13ac04f8069006e5bac0b882eb0c2215ec131806d0ffe028420e8e1105da013a034c01904da05dc0ba816f048a006c27580691f1a38ac77593ab0af6306c7e4406980661a5400d84fd0131013e53c816714f500ce019804c80732b6441d8a648067006c20893810a46466424f803901864b541b980328073006c02781110067006c027819304da01ec2918043013e42cc019816f0032025c1b34033803610448cc8523013e42c401983c900cd006e021833d03a2006c049803900d20da201cc01b01260cf404781d1008601c418192f9030d006e19e808f007209a405a8071008a006c080826d0f0e109c7074071867a023c0388a3b146e08cc51a81110c6d01c604f8043067a00e433b81d1018a01c47f380c7016615fc1bc849315ea054c21a82bb0861031e7f3933f10561bbc35886ad010e162c57d832115ed01c619e85e3008600e40e880c50192009c261931b0222031c41586ef25ce01c45b540c9813e010c0e8811104c2004c097866b2631031633b80d70172004c0b58fe70cd60dec40d932a816b074401c804306d204ac0dc86f10f9e208c05a814b00c2035c02940b58cee17b400d8431020202d204bc3550a1e) (ReplayFast.packedGroup 6 0x20ac2a14009801201340008017013e29bc328801115f6125c27e9381155a024c57a866b0b82216a008c001002e027c28580cb102a20ac57a91ef17b5002600b809f000a2bec0048b010cce5b9c57b4009802e00140038afb000219dc8628af5235216ec57f865b0aed000e0e980b28003000400b809f0006024c0048055002a2e648c9801124fa43f48f7864b0c9a2d5c5aa86751879005604f800100aa00240018093002e00345a88b5d03a628ec959866927a9004604f850b25f1002600080030126140404d85608007000400b809f0006002406c850102c615842d086690a9644bcb92802107760e7c23984070541002600180090002001e00b800d013e074c0f9804c800700240008017013e000c2bf80750c9e02cca03973115f1000e0008003056e002400b80070002005c04f800b00222d445a180df16b90046000809f056e005c310800f17321f3c41582d7251e2cfa005cafb15ea18dc57b40078b4e1b2441591a5002e17bc2b040038002027c24092350006094400387628007101c00092350902172c00180ab0596586c00880152d3a002c0329430802b00040019235059201fc0048017002a097c91e8e4f1ae61de200ac0af000602ac1a98fc5031a000c0558fc50a0a000400885cb0902586c006807f246a0acc20385eb0012005c91e89bf105e20ac3ad91051ae61de41358267045200640bc828b0732040c18f95f7061e005200cd23d056608a412e8513051611b418f8015839e0cfc04384c68007000403f92350012172c00b95cb04be48f400a80bf01765714166862d2bee01f41108779000601b401783b50496578c03880d4802b002412f8001246a572c03f840709025a7400c8353002a46d431a806f0ef2063c8fd812c8033172c9d1962700da50c4a0d4015a46a572c2f585cb06a6528c16395e32b8a0b34051862d00fa1de406880028013005c2e580090d22000400680d7003e005412882330bc6141491a82b30d521de411f8229080e12042f5872106a60b1c5718a092b8a2edc417882d105608843ad87c30dde01b46cd809505de140414580af2d3a0eec8978162802b48d415986a90ef208a420385cb0d2212042f58341210e44ec6848233015e471cb9995c500fa0d4cafb824904960d345718373039658b2004c1c50002094c06b801505b20d8c00492a517a6039c2148eb901e202a402680f30321005600080d7002a0064000801700362d0cb188b408037193c04f8001002e178400d8b5d13c608ec01a401bac6246a42e189e08033000400b80810a01005600082b701ae06240b1400183fe013400d80190b82106c00a86a7001a0004002934b103243b400e80230bda030ca8a81932702148c156883f0181000600d80190b82005400680010d4e1974013881921da008c2f58411032600949c085230c8e00ec896819f2e9e5ca4b9f8572804f4b9c12386b28047005c0118029232e2d3a011c09f006e5a545c8401d802e00c42bf80368037013400c85c1002a005c0228233185a006c41586ef0d661ab408283550c2a0f1423d8fe7167e14141b08401235e277a00dc037238a2b6200cc163002b013400a84fd032600b40494015809a00640118005001a006c24e801d0c7218c427e8093007e00b401392ff103200cc208801480671a9c17f83cd26a60c6420c82fc802b005c04f8ae3242648f40f482e103160052016c023003a006c24e8019001a000400b82b5005a2b6c0198ae3007100fe279801a804f000402393d68047013400680010036127400e8647254e13f4049832d06e6005c0228233004e16d42088351056a008c1aa8adb15c6062a013c01b09e60cac00d84f3002e011411985e3013e0034000849d003a191c95384fd01260cb41b986390c62006435383510ae61a4c1aa803f0bce2b6c2db82b50b72011c3278026807f0114119801715c65bec0c597290045006e00e801a80730754056839e8037005c00d804d270213f4049802d00660e7c959881921da2d0401bc1c7013d00ce04f8d8b2d2a20bc41587a50dde5b0495981f0805b005c04f81250c9e4acc2e0882110461e9437980292dda5ad42218b1a8053362457a401b801a000400b809f09fa024c00d832305be57dc2829353009a4e04022823303f6178c1a98a09105a20ac3ca86ef2566023200dc1c5009a006c1aa92a7013e13f40498019002e4e0411985e30046193c2e080279802184c560803913a9008e00b809f0a02362c1cf401b89fa024c00b809f078a0a641a68505270201141b98233267e20b441587950f861bbc959808d005214048988ada80330034000801d00320d8c9528d9b001231ea00cc0190462027c16d800d0d4e006400e84fd01261974000801700462b6c33a83530842191401381b5014e0b3c0fd913301d61e1c6e38355006600a4016801a8067027c95981570212206456788f11615008e3538019003a13f4049865d002e1a7457180330ca616f41d38037037600fc32282cf0ab61244011403f801a000431d819e806f0c542ae8125104e17e200cc4fd0cba003400086a70c7200dc00c85fb0c02181c9eb8319290e5bac02d84e9009a033429182fc806f18e4234401989e6007427e94b101261974035801900765ca401b81d50ca60e9c0778125213d00ee24e8639001a000435382b500760f349eb933b0632019a01dd6fb27ad)) (q (ReplayFast.packedGroup 4 0x478c4ea40038002000c003910b0009001e0088330800b027c0028003002e0024003850b001e02444154007800a318c00b800715f62af451d80e113c5000e002800100060134260800b16a2193c008801703a22bec55e8aa726c6278c2dd808280170004001804d0982001404f8011002e142c007800b1056186c377928f25ce0702008c00d0002000c2608017013e01dc10a4005800a000c0008009002248d400c803d009a14a400a8bd7227610a405f835e8033000491a8677164a013400ac481080e14a48e3913a80230014000910b04fd0026001800d0002041c0d08009009a4c6c1b5867711760bec34587ff1912103a004d31b0156578ca18805d210d0016000800500f2000a002c017013e15841cf8405024a0c840b14003809a000c0528005000602f2002c003009a000424b800509fa46649c0812501260ffc1f08587050e005c2cb809f001220bc41587a50f5a44149f3833f0b1a164c1cf851117964484b4c86048013005c04f9695073d000e0268001002e027c00480870006125c27e91992702024c15c85c126961f2440c90ed2252055c6c48a63143646ec9f38ad313aa0d4c2a682c3062e04da001c009010e0034003801105a600540018344802b000400b809f0a16032c40a82f510560902008c017013e29fc50a850b0196) (q (ReplayFast.packedGroup 3 0x1044f185c314fe08ec3288c9f1579001e00480070002000c0208017013e142c007882b251e032c4ef835d075229ea004c007000a00040018017013e19dc02880b6800f001c052804c800f0134000867700060dcc02c8017000a3f9c04f8041008a08cc61682f706f6124c285843500264314561400580060004002837307860132002c04d0002000c27e8093221603a40208017013e0114119851f23320c8c1ff82af000a001c335856f0b8a43dc2a28582800f0bcc1f481ef00562752002c0010006147c1918caf0c960f141aa82af23320ffc00b80450466178c27e809301d2010434e85c119aa062c60088210c3a) (ReplayFast.packedGroup 0 0x2000c33b8051002e0014003800d03a628ec00480010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34845 : (runProg 6 (evenMask 217) (s34845,get4 s34845 0) p34845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h44 h64 h77 h78 h91 h96 h106 h110 h112 h116 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34845 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,Z7568,(R u1 Z4 1)⟩,⟨(R Z968 u91 91),Z5159,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1874 53),Z5994,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2899 120),Z6798,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z175,(R Z4256 u91 91),(R Z7739 u116 116),Z175⟩,⟨Z1135,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1135,Z1135⟩,⟨(R u120 Z2059 120),Z6222,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u124 Z3085 124),(R Z6991 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u65 Z415 65),Z4496,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1325,(R (R Z5516 u32 32) u96 96),Z1325,Z1325⟩,⟨(R u110 (R u78 Z2394 78) 110),Z6414,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨Z3359,Z7194,Z3359,Z3359⟩⟩,⟨⟨Z739,(R (R (R Z4979 u15 15) u32 32) u96 96),Z739,Z739⟩,⟨Z1595,(R (R Z5645 u32 32) u96 96),Z1595,Z1595⟩,⟨(R Z2690 u60 60),Z6618,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3594,(R Z7371 u77 77),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3877,(R Z7604 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),(R Z5214 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1948 u46 46),Z6064,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2922 57),(R Z6855 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4340 u91 91),(R Z7775 u64 64),(R u78 Z262 78)⟩,⟨Z1169,Z5395,Z1169,Z1169⟩,⟨(R Z2131 u106 106),(R (R Z6276 u44 44) u77 77),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7030 u44 44) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4564 u106 106) u112 112),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1358,Z5565,Z1358,Z1358⟩,⟨Z2441,Z6470,Z2441,Z2441⟩,⟨Z3418,Z7238,Z3418,Z3418⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5007 u15 15),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1706,Z5724,Z1706,Z1706⟩,⟨(R u117 Z2740 117),Z6664,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3651,Z7428,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4068 u15 15),Z7649,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5242 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1984,Z6114,Z1984,Z1984⟩,⟨(R u121 Z2941 121),Z6907,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z323,(R (R (R Z4429 u32 32) u96 96) u106 106),(R (R Z7810 u44 44) u116 116),Z323⟩,⟨Z1211,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1211,Z1211⟩,⟨Z2219,Z6322,Z2219,Z2219⟩,⟨Z3228,Z7087,Z3228,Z3228⟩⟩,⟨⟨(R u68 Z574 68),Z4648,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1470,(R (R Z5599 u32 32) u96 96),Z1470,Z1470⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6512,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3488,(R Z7278 u44 44),Z3488,Z3488⟩⟩,⟨⟨Z885,(R Z5042 u15 15),Z885,Z885⟩,⟨Z1787,(R Z5788 u106 106),Z1787,Z1787⟩,⟨(R u53 Z2761 53),(R (R Z6710 u64 64) u116 116),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3718,(R Z7467 u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4140 u32 32) u96 96),Z7688,(R u68 Z159 68)⟩,⟨Z1108,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1108,Z1108⟩,⟨Z2021,(R Z6170 u77 77),Z2021,Z2021⟩,⟨(R u121 Z2979 121),Z6940,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4449 u32 32) u96 96),(R (R Z7847 u44 44) u64 64),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),(R (R Z5474 u91 91) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2240,Z6364,Z2240,Z2240⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z7147 u44 44),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4916 u15 15),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1531,(R (R Z5619 u32 32) u96 96),Z1531,Z1531⟩,⟨(R Z2608 u116 116),Z6560,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3547,(R (R Z7315 u44 44) u77 77),Z3547,Z3547⟩⟩,⟨⟨Z915,(R (R Z5118 u32 32) u96 96),Z915,Z915⟩,⟨Z1817,Z5856,Z1817,Z1817⟩,⟨(R u53 Z2820 53),(R Z6759 u44 44),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3775,Z7512,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,(R Z7577 u64 64),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),Z5171,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),Z6008,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R Z2906 u116 116) 120),Z6820,(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨(R u65 Z202 65),Z4284,(R Z7747 u64 64),(R u65 Z202 65)⟩,⟨Z1151,Z5362,Z1151,Z1151⟩,⟨(R u120 Z2068 120),(R Z6238 u77 77),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u124 Z3094 124),Z6998,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u65 Z428 65),Z4518,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1330,Z5531,Z1330,Z1330⟩,⟨Z2403,Z6426,Z2403,Z2403⟩,⟨Z3376,(R Z7210 u44 44),Z3376,Z3376⟩⟩,⟨⟨Z749,(R (R (R Z4983 u15 15) u32 32) u96 96),Z749,Z749⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5687 u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2722 53),(R Z6628 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3613,(R (R Z7389 u44 44) u77 77),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R Z7618 u44 44),(R u65 Z30 65)⟩,⟨Z1023,(R Z5221 u91 91),Z1023,Z1023⟩,⟨Z1954,Z6078,Z1954,Z1954⟩,⟨(R u57 Z2929 57),(R Z6875 u44 44),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4372 u32 32) u96 96),(R Z7782 u44 44),(R u78 Z269 78)⟩,⟨Z1177,Z5407,Z1177,Z1177⟩,⟨(R (R Z2158 u44 44) u46 46),Z6294,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7037 u77 77),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4588 u106 106),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1396,Z5576,Z1396,Z1396⟩,⟨Z2445,(R Z6486 u116 116),Z2445,Z2445⟩,⟨Z3427,Z7251,Z3427,Z3427⟩⟩,⟨⟨Z811,(R (R Z5019 u15 15) u106 106),Z811,Z811⟩,⟨Z1735,Z5731,Z1735,Z1735⟩,⟨(R u117 Z2744 117),(R Z6672 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3680,(R Z7433 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4076 u15 15),(R Z7659 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,(R Z5258 u106 106),Z1088,Z1088⟩,⟨Z1998,Z6132,Z1998,Z1998⟩,⟨(R u121 Z2945 121),Z6914,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z330,(R (R Z4433 u32 32) u96 96),(R Z7821 u116 116),Z330⟩,⟨(R u120 Z1221 120),(R Z5443 u91 91),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2224,(R Z6330 u44 44),Z2224,Z2224⟩,⟨(R Z3235 u64 64),Z7098,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4672 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1484,(R (R Z5603 u32 32) u96 96),Z1484,Z1484⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6526 u116 116),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3495,(R (R Z7286 u44 44) u64 64),Z3495,Z3495⟩⟩,⟨⟨Z890,(R Z5050 u15 15),Z890,Z890⟩,⟨Z1793,(R Z5797 u112 112),Z1793,Z1793⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6721,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3735,(R Z7478 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4166,(R Z7696 u64 64),(R u68 Z163 68)⟩,⟨Z1116,(R Z5322 u91 91),Z1116,Z1116⟩,⟨Z2025,Z6182,Z2025,Z2025⟩,⟨(R u57 Z3011 57),Z6949,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4462 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1299,(R Z5483 u91 91),Z1299,Z1299⟩,⟨(R (R Z2290 u106 106) u112 112),Z6374,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3323,(R (R Z7165 u44 44) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4931 u15 15),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u78 Z1536 78),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2621,(R Z6568 u64 64),Z2621,Z2621⟩,⟨Z3566,(R Z7335 u77 77),Z3566,Z3566⟩⟩,⟨⟨Z928,(R (R Z5122 u32 32) u96 96),Z928,Z928⟩,⟨(R u4 Z1828 4),Z5954,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6770 u77 77),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,⟨Z3786,Z7525,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,Z7588,(R u1 Z17 1)⟩,⟨(R u4 Z984 4),Z5192,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1911 117),(R Z6022 u116 116),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R Z2910 u116 116) 120),(R Z6838 u64 64),(R u120 (R Z2910 u116 116) 120),(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨(R u65 Z214 65),Z4296,(R Z7757 u116 116),(R u65 Z214 65)⟩,⟨Z1157,Z5372,Z1157,Z1157⟩,⟨(R u57 Z2086 57),(R Z6256 u77 77),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 Z3101 124),Z7003,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4528 u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1337,Z5540,Z1337,Z1337⟩,⟨Z2409,Z6438,Z2409,Z2409⟩,⟨Z3385,Z7218,Z3385,Z3385⟩⟩,⟨⟨(R Z753 u77 77),(R (R (R Z4989 u15 15) u32 32) u96 96),(R Z753 u77 77),(R Z753 u77 77)⟩,⟨(R u1 Z1663 1),(R Z5708 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2728 53),Z6642,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3633,Z7399,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R (R Z7625 u44 44) u116 116),(R u65 Z34 65)⟩,⟨(R u117 Z1053 117),Z5234,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1963,Z6090,Z1963,Z1963⟩,⟨(R u121 Z2933 121),Z6892,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z302 u15 15),Z4392,(R (R Z7790 u44 44) u64 64),(R Z302 u15 15)⟩,⟨Z1181,(R (R Z5424 u91 91) u112 112),Z1181,Z1181⟩,⟨Z2189,Z6304,Z2189,Z2189⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7048 u44 44),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z545 u91 91),Z4604,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R Z5589 u32 32) u96 96),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R Z2449 u112 112),(R Z6492 u64 64),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3443,(R Z7260 u44 44),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z845 65),(R Z5028 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1760 u106 106),Z5741,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2749 117),(R (R Z6684 u44 44) u116 116),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3691,Z7447,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4092 u15 15),(R Z7672 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1097,Z5267,Z1097,Z1097⟩,⟨Z2005,Z6142,Z2005,Z2005⟩,⟨(R u57 Z2953 57),(R Z6922 u77 77),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4438 u32 32) u96 96),(R (R Z7826 u44 44) u64 64),(R u4 Z339 4)⟩,⟨(R u57 Z1239 57),(R (R Z5457 u91 91) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2232,(R Z6342 u116 116),Z2232,Z2232⟩,⟨Z3258,Z7128,Z3258,Z3258⟩⟩,⟨⟨(R u68 Z590 68),Z4690,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1498 u77 77),(R (R (R Z5609 u32 32) u96 96) u106 106),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6540,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3505,(R Z7293 u77 77),Z3505,Z3505⟩⟩,⟨⟨Z899,Z5076,Z899,Z899⟩,⟨Z1802,Z5809,Z1802,Z1802⟩,⟨(R u117 Z2785 117),Z6739,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3741,Z7489,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4200,Z7715,(R u68 Z167 68)⟩,⟨Z1123,Z5329,Z1123,Z1123⟩,⟨Z2029,Z6196,Z2029,Z2029⟩,⟨(R u57 Z3015 57),(R Z6966 u44 44),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4467 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1305,(R Z5508 u91 91),Z1305,Z1305⟩,⟨(R Z2320 u46 46),Z6392,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3335,(R Z7174 u77 77),Z3335,Z3335⟩⟩,⟨⟨(R u78 Z695 78),(R Z4947 u15 15),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1548 u96 96),(R (R Z5631 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2658,(R Z6582 u44 44),Z2658,Z2658⟩,⟨Z3581,(R Z7353 u77 77),Z3581,Z3581⟩⟩,⟨⟨Z941,Z5137,Z941,Z941⟩,⟨(R u68 Z1848 68),Z5970,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2844 117),Z6785,(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3794,(R Z7534 u44 44),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R Z7596 u64 64),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1919,Z6042,Z1919,Z1919⟩,⟨(R u57 Z2917 57),(R Z6846 u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4318 u32 32) u91 91) u96 96),(R (R Z7762 u44 44) u64 64),(R Z249 u14 14)⟩,⟨Z1163,Z5382,Z1163,Z1163⟩,⟨(R u121 Z2123 121),(R Z6266 u77 77),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3105,(R Z7015 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R Z490 u106 106),Z4549,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1343,(R Z5550 u106 106),Z1343,Z1343⟩,⟨Z2418,(R Z6448 u64 64),Z2418,Z2418⟩,⟨Z3412,(R Z7226 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z758,(R Z5000 u15 15),Z758,Z758⟩,⟨(R u65 Z1694 65),Z5717,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2736 53),(R Z6652 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3644,Z7414,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3931,(R Z7641 u116 116),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z5238 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u110 Z1970 110),(R Z6100 u64 64),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u121 Z2937 121),(R Z6901 u77 77),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z307 u15 15),(R (R Z4424 u32 32) u96 96),(R Z7801 u116 116),(R Z307 u15 15)⟩,⟨(R Z1205 u56 56),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2210 u44 44),Z6312,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u110 Z3200 110),(R Z7077 u44 44),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R u4 Z554 4),Z4626,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5593 u32 32) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2463,Z6500,Z2463,Z2463⟩,⟨Z3470,Z7269,Z3470,Z3470⟩⟩,⟨⟨Z859,(R Z5034 u15 15),Z859,Z859⟩,⟨(R Z1764 u106 106),(R Z5759 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2753,(R (R Z6688 u44 44) u64 64),Z2753,Z2753⟩,⟨Z3708,(R Z7456 u44 44),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4118 u15 15),(R (R Z7680 u44 44) u116 116),(R u4 Z153 4)⟩,⟨Z1102,Z5283,Z1102,Z1102⟩,⟨Z2012,Z6158,Z2012,Z2012⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6935,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4445 u32 32) u96 96),(R (R Z7835 u44 44) u116 116),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),(R (R Z5464 u91 91) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2236,Z6350,Z2236,Z2236⟩,⟨Z3263,(R Z7136 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z619,Z4731,Z619,Z619⟩,⟨Z1507,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1507,Z1507⟩,⟨Z2581,Z6548,Z2581,Z2581⟩,⟨Z3538,(R (R Z7305 u77 77) u116 116),Z3538,Z3538⟩⟩,⟨⟨Z908,Z5114,Z908,Z908⟩,⟨Z1813,Z5837,Z1813,Z1813⟩,⟨Z2806,(R Z6747 u64 64),Z2806,Z2806⟩,⟨Z3760,Z7503,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4228 u112 112),Z7734,(R u68 Z171 68)⟩,⟨Z1127,(R (R Z5341 u32 32) u96 96),Z1127,Z1127⟩,⟨Z2041,Z6210,Z2041,Z2041⟩,⟨(R u121 Z3036 121),Z6976,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z387,(R Z4487 u112 112),Z387,Z387⟩,⟨Z1316,(R (R Z5512 u32 32) u96 96),Z1316,Z1316⟩,⟨(R Z2347 u77 77),Z6402,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3352,(R Z7179 u77 77),Z3352,Z3352⟩⟩,⟨⟨(R u78 (R Z699 u77 77) 78),(R (R Z4965 u15 15) u91 91),(R u78 (R Z699 u77 77) 78),(R u78 (R Z699 u77 77) 78)⟩,⟨Z1568,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1568,Z1568⟩,⟨(R Z2663 u116 116),Z6602,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3586,(R (R Z7361 u64 64) u77 77),Z3586,Z3586⟩⟩,⟨⟨Z956,Z5147,Z956,Z956⟩,⟨(R u68 Z1859 68),Z5982,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2848 117),Z6790,(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3801,(R (R Z7559 u44 44) u116 116),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R Z7573 u44 44),(R u1 Z5 1)⟩,⟨(R Z969 u91 91),Z5163,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1879 53),Z5998,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2900 120),(R Z6805 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4262 u32 32) u96 96),(R Z7740 u64 64),(R u1 Z176 1)⟩,⟨Z1137,(R (R Z5346 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2060,Z6224,Z2060,Z2060⟩,⟨(R u124 Z3088 124),Z6992,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u65 Z421 65),Z4508,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1326,(R (R Z5519 u32 32) u96 96),Z1326,Z1326⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),Z6416,(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,⟨Z3372,Z7196,Z3372,Z3372⟩⟩,⟨⟨Z740,(R (R (R Z4980 u15 15) u32 32) u96 96),Z740,Z740⟩,⟨Z1599,(R (R Z5646 u32 32) u96 96),Z1599,Z1599⟩,⟨(R (R Z2691 u56 56) u60 60),Z6620,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,⟨Z3595,(R (R Z7376 u64 64) u77 77),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3878,(R Z7611 u64 64),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),(R (R Z5215 u91 91) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1949 u46 46),Z6066,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2926 57),(R Z6861 u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4352 u91 91),Z7776,(R u78 Z263 78)⟩,⟨Z1172,Z5396,Z1172,Z1172⟩,⟨Z2145,(R Z6282 u77 77),Z2145,Z2145⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7034 u116 116),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z523,(R Z4568 u106 106),Z523,Z523⟩,⟨Z1363,(R Z5571 u112 112),Z1363,Z1363⟩,⟨Z2442,Z6472,Z2442,Z2442⟩,⟨Z3422,(R Z7243 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z785 78),(R Z5010 u15 15),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1712,(R Z5725 u112 112),Z1712,Z1712⟩,⟨(R u117 Z2741 117),(R Z6666 u116 116),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3671,(R Z7429 u44 44),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4069 u15 15) u32 32) u96 96),(R Z7651 u64 64),Z88⟩,⟨Z1070,(R (R Z5245 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1986,Z6118,Z1986,Z1986⟩,⟨(R u121 Z2942 121),Z6908,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z327,(R (R (R Z4430 u32 32) u96 96) u106 106),(R (R Z7811 u44 44) u64 64),Z327⟩,⟨(R u120 Z1212 120),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2220,Z6324,Z2220,Z2220⟩,⟨(R Z3232 u64 64),(R Z7090 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4652 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1474,(R (R Z5600 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2507,(R Z6514 u44 44),Z2507,Z2507⟩,⟨Z3489,Z7280,Z3489,Z3489⟩⟩,⟨⟨Z887,(R Z5045 u15 15),Z887,Z887⟩,⟨Z1788,(R Z5789 u112 112),Z1788,Z1788⟩,⟨(R u53 Z2762 53),(R (R Z6712 u64 64) u116 116),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3719,(R Z7469 u44 44),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4152 u106 106),(R Z7692 u44 44),(R u68 Z160 68)⟩,⟨Z1113,(R Z5316 u91 91),Z1113,Z1113⟩,⟨Z2022,Z6174,Z2022,Z2022⟩,⟨(R u121 Z2981 121),(R Z6941 u44 44),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4450 u32 32) u96 96),(R (R (R Z7848 u44 44) u64 64) u116 116),(R u68 Z361 68)⟩,⟨(R Z1282 u91 91),(R Z5476 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2241,Z6366,Z2241,Z2241⟩,⟨Z3317,Z7149,Z3317,Z3317⟩⟩,⟨⟨(R Z624 u14 14),(R Z4920 u15 15),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u78 Z1532 78),(R (R Z5620 u32 32) u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2610 u116 116),(R Z6562 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3548,(R Z7320 u77 77),Z3548,Z3548⟩⟩,⟨⟨Z916,(R (R Z5119 u32 32) u96 96),Z916,Z916⟩,⟨Z1818,Z5862,Z1818,Z1818⟩,⟨(R u53 Z2821 53),Z6761,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3778,Z7513,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3839,Z7578,(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R Z5176 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1905 117),(R Z6010 u44 44),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R Z2907 u116 116) 120),Z6823,(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4288 u112 112),(R Z7753 u64 64),(R u65 Z207 65)⟩,⟨Z1153,(R Z5363 u106 106),Z1153,Z1153⟩,⟨(R u120 Z2072 120),(R Z6242 u77 77),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 Z3097 124),(R Z6999 u116 116),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z436 u77 77),Z4520,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1331,Z5533,Z1331,Z1331⟩,⟨Z2404,Z6428,Z2404,Z2404⟩,⟨Z3380,Z7212,Z3380,Z3380⟩⟩,⟨⟨Z750,(R (R (R (R Z4984 u15 15) u32 32) u96 96) u112 112),Z750,Z750⟩,⟨(R Z1603 u96 96),(R Z5691 u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2724 53),Z6630,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3620,(R (R (R Z7390 u44 44) u77 77) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,Z7620,(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),(R (R Z5222 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u110 Z1955 110),Z6080,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u121 Z2930 121),(R (R Z6877 u44 44) u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z274 78),Z4379,Z7784,(R u78 Z274 78)⟩,⟨Z1178,Z5417,Z1178,Z1178⟩,⟨(R (R Z2159 u44 44) u46 46),Z6296,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3158,Z7043,Z3158,Z3158⟩⟩,⟨⟨Z541,Z4592,Z541,Z541⟩,⟨Z1397,Z5586,Z1397,Z1397⟩,⟨Z2446,(R Z6489 u64 64),Z2446,Z2446⟩,⟨Z3428,(R Z7252 u44 44),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5020 u15 15) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1739,(R Z5736 u112 112),Z1739,Z1739⟩,⟨(R u117 Z2745 117),(R Z6678 u44 44),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3683,(R Z7439 u44 44),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4080 u15 15),(R Z7662 u44 44),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,Z5259,Z1090,Z1090⟩,⟨Z1999,Z6134,Z1999,Z1999⟩,⟨Z2946,(R Z6915 u116 116),Z2946,Z2946⟩⟩,⟨⟨Z332,(R (R Z4434 u32 32) u96 96),(R Z7822 u64 64),Z332⟩,⟨(R u120 Z1224 120),(R (R Z5447 u91 91) u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2225,(R Z6332 u44 44),Z2225,Z2225⟩,⟨Z3237,(R Z7106 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z586 68),Z4674,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1495,(R (R Z5606 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6534,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3498,(R Z7290 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z894,(R Z5056 u15 15),Z894,Z894⟩,⟨Z1796,(R Z5800 u112 112),Z1796,Z1796⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6730 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3737,(R Z7480 u44 44),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4167,(R Z7700 u44 44),(R u68 Z164 68)⟩,⟨Z1117,(R Z5325 u91 91),Z1117,Z1117⟩,⟨Z2026,Z6186,Z2026,Z2026⟩,⟨(R u57 Z3012 57),(R Z6958 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4464 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1300,(R (R Z5493 u91 91) u112 112),Z1300,Z1300⟩,⟨Z2295,Z6378,Z2295,Z2295⟩,⟨Z3325,(R (R Z7166 u44 44) u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z692 78),(R Z4935 u15 15),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u78 Z1543 78),(R (R Z5626 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2623,Z6570,Z2623,Z2623⟩,⟨Z3574,(R (R Z7338 u44 44) u77 77),Z3574,Z3574⟩⟩,⟨⟨Z935,(R (R Z5125 u32 32) u96 96),Z935,Z935⟩,⟨(R u4 Z1831 4),Z5958,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z6774 u44 44) u77 77),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,⟨Z3787,Z7528,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,Z7591,(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R Z5193 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),(R Z6026 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 (R Z2911 u116 116) 120),Z6839,(R u120 (R Z2911 u116 116) 120),(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨(R Z225 u77 77),Z4309,(R Z7758 u64 64),(R Z225 u77 77)⟩,⟨Z1158,(R Z5373 u106 106),Z1158,Z1158⟩,⟨(R u57 Z2089 57),(R Z6258 u77 77),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 (R Z3102 u116 116) 124),(R Z7004 u44 44),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u78 Z467 78),Z4532,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1338,Z5541,Z1338,Z1338⟩,⟨Z2412,Z6440,Z2412,Z2412⟩,⟨Z3386,Z7220,Z3386,Z3386⟩⟩,⟨⟨(R Z754 u77 77),(R (R (R Z4990 u15 15) u32 32) u96 96),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1680,(R Z5712 u106 106),Z1680,Z1680⟩,⟨(R u53 Z2729 53),Z6644,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3639,Z7402,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3886,(R (R Z7626 u44 44) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z5235 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u110 Z1965 110),Z6092,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u121 Z2934 121),(R Z6896 u44 44),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z303 u15 15),Z4420,(R Z7795 u64 64),(R Z303 u15 15)⟩,⟨Z1182,(R Z5430 u91 91),Z1182,Z1182⟩,⟨Z2206,Z6306,Z2206,Z2206⟩,⟨(R (R Z3182 u46 46) u64 64),Z7050,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z546,Z4616,Z546,Z546⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5590 u32 32) u96 96),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R Z2450 u112 112),Z6494,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3445,Z7262,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5029 u15 15) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,Z5742,Z1761,Z1761⟩,⟨(R u117 Z2750 117),(R (R Z6685 u44 44) u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3692,(R Z7448 u44 44),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4100 u15 15),(R Z7673 u44 44),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1098,(R Z5268 u106 106),Z1098,Z1098⟩,⟨Z2007,Z6146,Z2007,Z2007⟩,⟨(R u57 Z2954 57),(R (R Z6931 u64 64) u77 77),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4440 u32 32) u96 96),(R Z7830 u116 116),(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),(R Z5459 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2233,(R Z6344 u116 116),Z2233,Z2233⟩,⟨Z3259,Z7131,Z3259,Z3259⟩⟩,⟨⟨(R u68 Z592 68),Z4692,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1499 u77 77),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2560,Z6542,Z2560,Z2560⟩,⟨Z3506,(R Z7299 u77 77),Z3506,Z3506⟩⟩,⟨⟨Z901,Z5077,Z901,Z901⟩,⟨Z1803,(R Z5822 u112 112),Z1803,Z1803⟩,⟨(R u117 Z2786 117),Z6740,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3756,Z7492,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4202 u32 32) u96 96),Z7720,(R u68 Z168 68)⟩,⟨Z1124,(R Z5330 u106 106),Z1124,Z1124⟩,⟨Z2030,Z6198,Z2030,Z2030⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6968,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4468 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1310,(R (R Z5509 u32 32) u96 96),Z1310,Z1310⟩,⟨(R u110 Z2322 110),(R Z6394 u116 116),(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨Z3337,(R Z7175 u77 77),Z3337,Z3337⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R (R (R Z4953 u15 15) u32 32) u91 91) u96 96),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1553,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1553,Z1553⟩,⟨Z2659,(R Z6584 u44 44),Z2659,Z2659⟩,⟨Z3582,(R Z7356 u77 77),Z3582,Z3582⟩⟩,⟨⟨Z942,Z5139,Z942,Z942⟩,⟨(R u68 Z1851 68),Z5972,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2845 117),Z6786,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3795,Z7536,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,Z7597,(R u65 Z23 65)⟩,⟨(R u68 Z999 68),(R Z5211 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,Z6044,Z1924,Z1924⟩,⟨(R u57 Z2918 57),(R Z6847 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z250 u14 14),(R (R (R Z4320 u32 32) u91 91) u96 96),(R Z7767 u64 64),(R Z250 u14 14)⟩,⟨Z1164,(R Z5383 u112 112),Z1164,Z1164⟩,⟨(R u121 Z2125 121),(R Z6270 u77 77),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7021 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z493,Z4552,Z493,Z493⟩,⟨Z1346,Z5553,Z1346,Z1346⟩,⟨Z2438,Z6450,Z2438,Z2438⟩,⟨Z3413,(R Z7233 u44 44),Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5001 u15 15),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u65 Z1698 65),(R Z5718 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2737 117),(R Z6654 u44 44),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3645,(R Z7418 u44 44),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3971,(R Z7642 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5239 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1973,(R Z6106 u77 77),Z1973,Z1973⟩,⟨(R u121 Z2938 121),Z6902,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z316,(R (R Z4425 u32 32) u96 96),(R Z7802 u64 64),Z316⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R (R Z5434 u32 32) u91 91) u96 96),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2212 u44 44),Z6314,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u110 Z3204 110),(R Z7080 u116 116),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u4 Z557 4),Z4628,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1447,(R (R Z5596 u32 32) u96 96),Z1447,Z1447⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6502,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3471,(R Z7273 u44 44),Z3471,Z3471⟩⟩,⟨⟨Z864,(R Z5035 u15 15),Z864,Z864⟩,⟨Z1765,(R (R Z5773 u106 106) u112 112),Z1765,Z1765⟩,⟨(R u53 Z2758 53),(R Z6702 u116 116),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3710,Z7461,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4120 u15 15),(R (R Z7681 u44 44) u64 64),(R u4 Z154 4)⟩,⟨Z1103,(R Z5297 u112 112),Z1103,Z1103⟩,⟨Z2013,Z6160,Z2013,Z2013⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6936,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4446 u32 32) u96 96),(R (R Z7836 u44 44) u64 64),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),(R (R Z5468 u91 91) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2237,Z6354,Z2237,Z2237⟩,⟨(R u124 Z3291 124),(R Z7140 u44 44),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4732,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1509,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1509,Z1509⟩,⟨Z2582,(R Z6550 u44 44),Z2582,Z2582⟩,⟨Z3540,(R Z7311 u77 77),Z3540,Z3540⟩⟩,⟨⟨Z911,(R (R Z5115 u32 32) u96 96),Z911,Z911⟩,⟨Z1814,(R Z5842 u112 112),Z1814,Z1814⟩,⟨(R u53 Z2817 53),Z6749,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3761,(R Z7507 u44 44),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4236,Z7735,(R u68 Z172 68)⟩,⟨Z1128,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1128,Z1128⟩,⟨(R Z2053 u56 56),Z6212,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3037 121),Z6979,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4488 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1317,(R (R Z5513 u32 32) u96 96),Z1317,Z1317⟩,⟨(R u110 Z2382 110),Z6406,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3353,(R Z7180 u77 77),Z3353,Z3353⟩⟩,⟨⟨Z736,(R (R (R Z4966 u15 15) u32 32) u96 96),Z736,Z736⟩,⟨Z1571,(R (R Z5638 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2665,Z6606,Z2665,Z2665⟩,⟨Z3589,(R (R Z7365 u44 44) u77 77),Z3589,Z3589⟩⟩,⟨⟨(R Z964 u91 91),(R Z5148 u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1862 68),Z5986,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2893 120),(R Z6792 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩,⟨Z3803,(R (R Z7560 u44 44) u64 64),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,Z7575,(R u1 Z6 1)⟩,⟨Z970,Z5164,Z970,Z970⟩,⟨(R u53 Z1885 53),Z6002,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2901 120),Z6808,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4263 u32 32) u96 96),Z7742,(R u1 Z180 1)⟩,⟨Z1143,(R (R Z5350 u32 32) u96 96),Z1143,Z1143⟩,⟨(R u120 Z2062 120),(R Z6226 u116 116),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u124 Z3090 124),Z6995,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u65 Z422 65),Z4512,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,(R (R Z5520 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2401,Z6418,Z2401,Z2401⟩,⟨Z3373,(R Z7197 u44 44),Z3373,Z3373⟩⟩,⟨⟨Z741,(R (R (R (R Z4981 u15 15) u32 32) u96 96) u106 106),Z741,Z741⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5652 u32 32) u96 96),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z6622 u116 116),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,⟨Z3596,(R (R Z7386 u77 77) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,Z7615,(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),(R Z5217 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1951,Z6070,Z1951,Z1951⟩,⟨(R u57 Z2927 57),(R Z6862 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z264,(R Z4364 u91 91),Z7779,Z264⟩,⟨Z1174,(R Z5402 u112 112),Z1174,Z1174⟩,⟨Z2156,(R Z6284 u77 77),Z2156,Z2156⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7035 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z526,(R Z4572 u106 106),Z526,Z526⟩,⟨Z1367,Z5572,Z1367,Z1367⟩,⟨Z2443,(R Z6474 u44 44),Z2443,Z2443⟩,⟨Z3424,Z7248,Z3424,Z3424⟩⟩,⟨⟨(R u78 Z786 78),(R Z5011 u15 15),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1723,Z5727,Z1723,Z1723⟩,⟨(R u117 Z2742 117),(R Z6668 u116 116),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3675,Z7431,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4070 u15 15) u32 32) u96 96),(R Z7655 u44 44),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,(R (R Z5246 u32 32) u96 96),Z1076,Z1076⟩,⟨Z1990,Z6126,Z1990,Z1990⟩,⟨(R u121 Z2943 121),Z6910,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z328,(R (R (R Z4431 u32 32) u96 96) u106 106),(R (R Z7817 u64 64) u116 116),Z328⟩,⟨(R u120 Z1215 120),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2221,Z6326,Z2221,Z2221⟩,⟨(R Z3233 u64 64),Z7092,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4656 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1475,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1475,Z1475⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6522,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3491,(R Z7282 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z888,(R Z5046 u15 15),Z888,Z888⟩,⟨Z1789,Z5794,Z1789,Z1789⟩,⟨(R u53 Z2763 53),Z6716,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3722,Z7471,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4160,Z7694,(R u68 Z161 68)⟩,⟨Z1114,(R Z5318 u91 91),Z1114,Z1114⟩,⟨Z2023,Z6176,Z2023,Z2023⟩,⟨Z2999,Z6943,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4452 u32 32) u96 96),(R (R Z7852 u64 64) u116 116),(R u68 Z365 68)⟩,⟨Z1288,(R Z5479 u91 91),Z1288,Z1288⟩,⟨(R u124 Z2276 124),Z6368,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3319,(R Z7151 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z689 78),(R Z4921 u15 15),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1533,(R (R Z5623 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2611,(R Z6564 u116 116),Z2611,Z2611⟩,⟨Z3550,(R Z7322 u77 77),Z3550,Z3550⟩⟩,⟨⟨Z917,(R (R (R Z5120 u32 32) u96 96) u112 112),Z917,Z917⟩,⟨(R u4 Z1822 4),Z5868,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2822 53),(R Z6764 u77 77),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3780,Z7522,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3840,Z7579,(R u1 Z14 1)⟩,⟨(R u4 Z980 4),(R Z5177 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),Z6018,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R Z2908 u116 116) 120),(R Z6828 u64 64),(R u120 (R Z2908 u116 116) 120),(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨(R u65 Z208 65),Z4291,(R Z7754 u44 44),(R u65 Z208 65)⟩,⟨Z1155,Z5368,Z1155,Z1155⟩,⟨(R Z2078 u112 112),(R Z6250 u77 77),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u124 (R Z3099 u116 116) 124),(R Z7000 u64 64),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨Z440,Z4521,Z440,Z440⟩,⟨Z1335,Z5534,Z1335,Z1335⟩,⟨Z2406,(R Z6430 u44 44),Z2406,Z2406⟩,⟨Z3382,Z7215,Z3382,Z3382⟩⟩,⟨⟨Z751,(R (R (R Z4985 u15 15) u32 32) u96 96),Z751,Z751⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5692 u112 112),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2725 53),Z6632,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3621,(R (R (R Z7391 u44 44) u64 64) u77 77),Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R Z7622 u64 64),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),Z5227,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u110 Z1959 110),(R Z6082 u44 44),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u121 Z2931 121),(R Z6882 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z277,(R Z4384 u106 106),(R Z7786 u64 64),Z277⟩,⟨Z1179,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1179,Z1179⟩,⟨(R Z2161 u46 46),Z6298,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7044,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4596 u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1415 u32 32),(R (R Z5587 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2447,(R Z6490 u64 64),Z2447,Z2447⟩,⟨Z3430,Z7254,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z840 65),(R Z5021 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,(R Z5737 u112 112),Z1744,Z1744⟩,⟨(R u117 Z2747 117),(R Z6680 u44 44),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3684,Z7444,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4081 u15 15) u106 106),(R Z7666 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,Z5263,Z1093,Z1093⟩,⟨Z2001,Z6136,Z2001,Z2001⟩,⟨(R u57 Z2951 57),(R Z6916 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z334,(R (R Z4436 u32 32) u96 96),(R Z7824 u44 44),Z334⟩,⟨(R Z1229 u96 96),(R Z5449 u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2226,Z6338,Z2226,Z2226⟩,⟨Z3247,(R Z7117 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u68 Z587 68),Z4676,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1496 u77 77),(R (R Z5607 u32 32) u96 96),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6536,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3501,(R Z7291 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z895,(R (R Z5060 u32 32) u96 96),Z895,Z895⟩,⟨Z1797,(R Z5801 u112 112),Z1797,Z1797⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6734,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,⟨Z3738,(R (R Z7481 u44 44) u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4188,Z7702,(R u68 Z165 68)⟩,⟨Z1118,(R Z5326 u91 91),Z1118,Z1118⟩,⟨Z2027,Z6190,Z2027,Z2027⟩,⟨(R u57 Z3013 57),Z6961,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4465 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1302,(R Z5494 u91 91),Z1302,Z1302⟩,⟨Z2306,(R Z6382 u44 44),Z2306,Z2306⟩,⟨Z3327,(R Z7170 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z4936 u15 15),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u78 Z1545 78),(R (R Z5627 u32 32) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2635,Z6578,Z2635,Z2635⟩,⟨Z3575,(R (R Z7341 u77 77) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z938,(R (R Z5126 u32 32) u96 96),Z938,Z938⟩,⟨(R u4 Z1834 4),Z5962,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6781,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,⟨Z3789,(R Z7529 u116 116),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R Z7592 u44 44),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R (R Z5195 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1914 117),(R Z6028 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2914 57),Z6842,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z228,Z4310,(R Z7760 u44 44),Z228⟩,⟨Z1160,(R Z5376 u106 106),Z1160,Z1160⟩,⟨(R u57 Z2095 57),(R Z6260 u77 77),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R Z3103 u116 116) 124),Z7006,(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨(R u78 Z472 78),Z4536,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1339,(R Z5542 u106 106),Z1339,Z1339⟩,⟨Z2413,(R Z6442 u116 116),Z2413,Z2413⟩,⟨Z3388,(R Z7222 u44 44),Z3388,Z3388⟩⟩,⟨⟨(R Z755 u77 77),(R (R Z4995 u15 15) u112 112),(R Z755 u77 77),(R Z755 u77 77)⟩,⟨(R u65 Z1689 65),(R Z5715 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2731 53),(R Z6646 u116 116),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3641,Z7403,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3915 u91 91),(R Z7631 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5236 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1966,(R Z6094 u116 116),Z1966,Z1966⟩,⟨(R u121 Z2935 121),Z6898,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z304,(R (R Z4421 u32 32) u96 96),(R (R Z7796 u64 64) u116 116),Z304⟩,⟨Z1183,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1183,Z1183⟩,⟨Z2207,Z6308,Z2207,Z2207⟩,⟨(R Z3183 u46 46),(R Z7059 u77 77),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z548 4),Z4620,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u124 Z1435 124),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2451 u112 112),Z6496,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3446,(R Z7264 u64 64),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z851 65),(R Z5030 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1762 u106 106),Z5745,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2751 117),(R (R Z6686 u44 44) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3696,(R Z7451 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4104 u15 15),(R Z7677 u64 64),(R u4 Z144 4)⟩,⟨Z1100,(R Z5275 u106 106),Z1100,Z1100⟩,⟨Z2008,Z6148,Z2008,Z2008⟩,⟨(R u57 Z2955 57),Z6932,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4441 u32 32) u96 96) u112 112),(R Z7831 u64 64),(R u4 Z341 4)⟩,⟨(R u57 Z1248 57),(R Z5462 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2234,(R Z6346 u64 64),Z2234,Z2234⟩,⟨Z3260,(R Z7132 u44 44),Z3260,Z3260⟩⟩,⟨⟨Z595,Z4704,Z595,Z595⟩,⟨Z1500,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1500,Z1500⟩,⟨Z2573,Z6544,Z2573,Z2573⟩,⟨Z3530,(R (R Z7302 u44 44) u77 77),Z3530,Z3530⟩⟩,⟨⟨Z903,(R (R (R Z5089 u32 32) u91 91) u96 96),Z903,Z903⟩,⟨Z1805,Z5823,Z1805,Z1805⟩,⟨(R u117 Z2788 117),(R Z6743 u44 44),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3758,(R Z7499 u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4204 u32 32) u96 96),(R (R Z7726 u44 44) u64 64),(R u68 Z169 68)⟩,⟨Z1125,Z5339,Z1125,Z1125⟩,⟨Z2031,Z6202,Z2031,Z2031⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6970 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4476 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1313,(R (R Z5510 u32 32) u96 96),Z1313,Z1313⟩,⟨(R u110 Z2323 110),(R Z6398 u64 64),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3341,(R Z7176 u77 77),Z3341,Z3341⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z4955 u15 15) u91 91),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1564,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1564,Z1564⟩,⟨(R Z2660 u116 116),Z6592,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3583,(R (R Z7357 u44 44) u77 77),Z3583,Z3583⟩⟩,⟨⟨Z944,Z5142,Z944,Z944⟩,⟨(R u68 Z1853 68),Z5974,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2846 117),Z6787,(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3797,(R Z7544 u116 116),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R Z7600 u44 44),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R (R Z5212 u91 91) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1937,Z6054,Z1937,Z1937⟩,⟨(R u57 Z2920 57),(R Z6851 u44 44),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z251,(R Z4327 u91 91),(R (R Z7768 u64 64) u116 116),Z251⟩,⟨Z1165,Z5389,Z1165,Z1165⟩,⟨(R u121 Z2126 121),(R Z6272 u77 77),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7026 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4556 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1347,Z5557,Z1347,Z1347⟩,⟨Z2439,Z6454,Z2439,Z2439⟩,⟨Z3415,Z7235,Z3415,Z3415⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5004 u15 15),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u65 Z1700 65),Z5719,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2738 117),(R Z6656 u44 44),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3647,(R Z7421 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4052 u15 15),Z7643,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1977,Z6110,Z1977,Z1977⟩,⟨(R u121 Z2939 121),Z6903,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z321,(R (R Z4426 u32 32) u96 96),(R Z7803 u44 44),Z321⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R (R Z5435 u32 32) u91 91) u96 96),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2216,Z6316,Z2216,Z2216⟩,⟨Z3206,Z7085,Z3206,Z3206⟩⟩,⟨⟨(R u4 Z560 4),Z4632,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1450,(R (R Z5597 u32 32) u96 96),Z1450,Z1450⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6506,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3472,Z7275,Z3472,Z3472⟩⟩,⟨⟨Z873,(R (R Z5036 u15 15) u112 112),Z873,Z873⟩,⟨Z1770,(R Z5781 u106 106),Z1770,Z1770⟩,⟨(R u53 Z2759 53),(R Z6704 u116 116),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3712,(R Z7463 u44 44),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4138 u32 32) u96 96),(R Z7686 u64 64),(R u4 Z156 4)⟩,⟨Z1104,Z5302,Z1104,Z1104⟩,⟨Z2016,(R Z6162 u116 116),Z2016,Z2016⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6938,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4447 u32 32) u96 96),(R Z7840 u116 116),(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),(R (R Z5471 u91 91) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2238,Z6358,Z2238,Z2238⟩,⟨(R u120 Z3292 120),Z7142,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4904 u15 15),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1518,(R (R Z5617 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2585,(R Z6552 u44 44),Z2585,Z2585⟩,⟨Z3545,(R Z7312 u77 77),Z3545,Z3545⟩⟩,⟨⟨Z913,(R (R Z5116 u32 32) u96 96),Z913,Z913⟩,⟨Z1815,(R Z5846 u112 112),Z1815,Z1815⟩,⟨(R u53 Z2818 53),Z6754,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3762,(R Z7510 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4248,(R Z7736 u44 44),(R u68 Z173 68)⟩,⟨Z1129,(R (R Z5343 u32 32) u96 96),Z1129,Z1129⟩,⟨(R Z2055 u56 56),(R Z6214 u44 44),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3039 121),(R Z6981 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4491,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1319,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1319,Z1319⟩,⟨(R u110 (R u78 Z2383 78) 110),Z6410,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨Z3355,(R (R Z7183 u44 44) u77 77),Z3355,Z3355⟩⟩,⟨⟨Z737,(R Z4968 u15 15),Z737,Z737⟩,⟨Z1593,(R (R Z5641 u32 32) u96 96),Z1593,Z1593⟩,⟨Z2669,(R Z6610 u44 44),Z2669,Z2669⟩,⟨Z3591,(R Z7367 u77 77),Z3591,Z3591⟩⟩,⟨⟨Z966,Z5157,Z966,Z966⟩,⟨(R Z1865 u116 116),Z5990,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u120 Z2894 120),Z6796,(R u120 Z2894 120),(R u120 Z2894 120)⟩,⟨Z3806,(R Z7565 u64 64),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3835,(R Z7576 u116 116),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),(R Z5165 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1900 117),Z6006,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2905 120),(R Z6813 u44 44),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4264 u32 32) u96 96),(R Z7746 u116 116),(R u1 Z186 1)⟩,⟨Z1146,(R (R Z5351 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u120 Z2066 120),(R Z6236 u77 77),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u124 Z3091 124),(R Z6996 u44 44),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4516 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1329,Z5530,Z1329,Z1329⟩,⟨Z2402,Z6422,Z2402,Z2402⟩,⟨Z3375,Z7207,Z3375,Z3375⟩⟩,⟨⟨Z748,(R (R (R Z4982 u15 15) u32 32) u96 96),Z748,Z748⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5671 u106 106),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2721 53),(R Z6626 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3603,(R (R Z7387 u64 64) u77 77),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R Z7617 u64 64),(R u65 Z29 65)⟩,⟨(R Z1018 u116 116),(R Z5220 u91 91),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u110 Z1952 110),Z6074,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u57 Z2928 57),(R Z6873 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4370 u32 32) u96 96),(R Z7781 u64 64),(R u78 Z268 78)⟩,⟨Z1176,Z5403,Z1176,Z1176⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z6290 u64 64) u77 77),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7036 u64 64) u116 116),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z532,(R Z4584 u106 106),Z532,Z532⟩,⟨Z1394,Z5575,Z1394,Z1394⟩,⟨Z2444,Z6482,Z2444,Z2444⟩,⟨Z3425,Z7249,Z3425,Z3425⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z5013 u15 15) u106 106),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1729,Z5730,Z1729,Z1729⟩,⟨(R u117 Z2743 117),(R Z6670 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3677,(R Z7432 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4072 u15 15) u32 32) u96 96),Z7657,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,Z5257,Z1087,Z1087⟩,⟨Z1995,Z6130,Z1995,Z1995⟩,⟨(R u121 Z2944 121),(R Z6912 u44 44),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z329,(R (R (R Z4432 u32 32) u96 96) u106 106),(R Z7818 u44 44),Z329⟩,⟨(R u120 Z1218 120),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2222,Z6328,Z2222,Z2222⟩,⟨(R Z3234 u64 64),Z7097,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4668 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1478,(R (R Z5602 u32 32) u96 96),Z1478,Z1478⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6524,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3493,(R (R Z7285 u44 44) u116 116),Z3493,Z3493⟩⟩,⟨⟨Z889,(R Z5049 u15 15),Z889,Z889⟩,⟨Z1790,Z5795,Z1790,Z1790⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6719,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3733,(R Z7474 u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4164 u112 112),(R Z7695 u116 116),(R u68 Z162 68)⟩,⟨Z1115,(R Z5321 u91 91),Z1115,Z1115⟩,⟨Z2024,Z6178,Z2024,Z2024⟩,⟨(R u57 Z3010 57),(R Z6945 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4461 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1294,(R (R Z5481 u91 91) u112 112),Z1294,Z1294⟩,⟨(R u124 Z2278 124),Z6370,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3321,(R Z7162 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z690 78),(R (R (R Z4924 u15 15) u32 32) u96 96),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1534 78),(R (R Z5624 u32 32) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2613,(R Z6566 u64 64),Z2613,Z2613⟩,⟨Z3563,(R Z7323 u77 77),Z3563,Z3563⟩⟩,⟨⟨Z922,(R (R Z5121 u32 32) u96 96),Z922,Z922⟩,⟨(R u4 Z1825 4),Z5903,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6769 u77 77),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨Z3782,Z7523,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3841,(R Z7586 u116 116),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),Z5186,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),Z6020,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2909 120),(R Z6834 u44 44),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u65 Z213 65),Z4292,Z7756,(R u65 Z213 65)⟩,⟨Z1156,Z5371,Z1156,Z1156⟩,⟨Z2083,(R Z6254 u77 77),Z2083,Z2083⟩,⟨(R u124 (R Z3100 u116 116) 124),Z7002,(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨(R Z461 u14 14),Z4524,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1336,Z5536,Z1336,Z1336⟩,⟨Z2407,(R Z6432 u44 44),Z2407,Z2407⟩,⟨Z3384,Z7217,Z3384,Z3384⟩⟩,⟨⟨(R Z752 u77 77),(R (R (R Z4986 u15 15) u32 32) u96 96),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨Z1659,Z5701,Z1659,Z1659⟩,⟨(R u53 Z2726 53),(R Z6634 u44 44),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3632,Z7398,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,(R Z7624 u44 44),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R Z5228 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u110 Z1961 110),(R Z6084 u44 44),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u121 Z2932 121),Z6891,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z281,Z4388,(R Z7788 u44 44),Z281⟩,⟨Z1180,(R Z5423 u91 91),Z1180,Z1180⟩,⟨(R (R Z2162 u44 44) u46 46),Z6302,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R Z3180 u64 64),Z7045,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z544 u91 91),Z4600,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1418 u60 60),(R (R (R Z5588 u32 32) u96 96) u106 106),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2448 u112 112),(R Z6491 u64 64),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3441,(R Z7256 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5022 u15 15) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1750,Z5738,Z1750,Z1750⟩,⟨(R u117 Z2748 117),(R (R Z6682 u44 44) u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3689,Z7445,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4084 u15 15) u106 106),(R Z7668 u44 44),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1094,Z5266,Z1094,Z1094⟩,⟨Z2004,Z6138,Z2004,Z2004⟩,⟨(R u57 Z2952 57),(R Z6917 u77 77),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4437 u32 32) u96 96),(R (R Z7825 u44 44) u116 116),(R u4 Z335 4)⟩,⟨Z1235,(R Z5455 u91 91),Z1235,Z1235⟩,⟨Z2230,Z6340,Z2230,Z2230⟩,⟨Z3256,Z7119,Z3256,Z3256⟩⟩,⟨⟨(R u68 Z589 68),Z4688,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1497 u77 77),(R (R (R Z5608 u32 32) u96 96) u106 106),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6538,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3503,(R (R Z7292 u64 64) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z897,(R (R Z5075 u32 32) u96 96),Z897,Z897⟩,⟨Z1799,Z5805,Z1799,Z1799⟩,⟨(R u117 Z2784 117),Z6738,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3739,(R (R Z7482 u44 44) u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4196 u91 91),(R Z7704 u64 64),(R u68 Z166 68)⟩,⟨Z1119,(R (R Z5327 u32 32) u96 96),Z1119,Z1119⟩,⟨Z2028,Z6194,Z2028,Z2028⟩,⟨(R u57 Z3014 57),Z6962,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4466 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1304,(R Z5501 u91 91),Z1304,Z1304⟩,⟨(R Z2316 u46 46),Z6390,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3331,(R Z7171 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R (R Z4939 u15 15) u32 32) u96 96),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u78 Z1546 78),(R (R Z5630 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2639,Z6580,Z2639,Z2639⟩,⟨Z3577,(R (R Z7342 u64 64) u77 77),Z3577,Z3577⟩⟩,⟨⟨Z940,(R Z5131 u112 112),Z940,Z940⟩,⟨(R u4 Z1837 4),(R Z5966 u77 77),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2843 117),Z6783,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3793,(R Z7530 u64 64),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,Z7594,(R u65 Z21 65)⟩,⟨(R u4 Z989 4),Z5202,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1917 117),(R Z6038 u77 77),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2916 57),Z6845,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z244,Z4312,(R (R Z7761 u44 44) u116 116),Z244⟩,⟨Z1161,(R Z5381 u106 106),Z1161,Z1161⟩,⟨(R u121 Z2121 121),(R Z6262 u77 77),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 (R Z3104 u116 116) 124),(R Z7008 u64 64),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨(R u78 Z478 78),Z4548,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1340,(R Z5549 u106 106),Z1340,Z1340⟩,⟨Z2415,(R Z6446 u64 64),Z2415,Z2415⟩,⟨Z3390,Z7224,Z3390,Z3390⟩⟩,⟨⟨(R Z757 u77 77),(R Z4997 u15 15),(R Z757 u77 77),(R Z757 u77 77)⟩,⟨(R u65 Z1692 65),(R Z5716 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2732 53),(R Z6650 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3642,(R Z7409 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z3922 u32 32) u96 96),(R (R Z7632 u64 64) u116 116),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u110 Z1968 110),(R Z6098 u64 64),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u121 Z2936 121),(R Z6900 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4422 u32 32) u96 96),Z7797,(R Z306 u15 15)⟩,⟨(R Z1203 u32 32),(R (R (R Z5432 u32 32) u91 91) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2209,Z6310,Z2209,Z2209⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z7067 u64 64) u77 77),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4624 u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u124 Z1436 124),(R (R Z5592 u32 32) u96 96),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2452 u112 112),Z6498,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3469,(R Z7267 u44 44),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z854 65),(R Z5031 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1763 u106 106),Z5752,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2752 117),(R (R Z6687 u44 44) u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3707,(R Z7452 u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4116 u15 15),(R Z7679 u44 44),(R u4 Z152 4)⟩,⟨Z1101,(R Z5276 u106 106),Z1101,Z1101⟩,⟨Z2010,(R Z6150 u44 44),Z2010,Z2010⟩,⟨(R u57 Z2956 57),Z6934,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4444 u32 32) u96 96) u112 112),(R Z7834 u44 44),(R u4 Z345 4)⟩,⟨(R u57 Z1250 57),(R Z5463 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2235,(R Z6348 u64 64),Z2235,Z2235⟩,⟨Z3261,Z7134,Z3261,Z3261⟩⟩,⟨⟨Z618,Z4708,Z618,Z618⟩,⟨Z1505,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1505,Z1505⟩,⟨Z2576,Z6546,Z2576,Z2576⟩,⟨Z3531,(R Z7304 u77 77),Z3531,Z3531⟩⟩,⟨⟨Z905,(R (R Z5102 u32 32) u96 96),Z905,Z905⟩,⟨Z1808,Z5827,Z1808,Z1808⟩,⟨(R u117 Z2789 117),Z6745,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3759,(R Z7500 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4224,Z7733,(R u68 Z170 68)⟩,⟨Z1126,(R (R Z5340 u32 32) u96 96),Z1126,Z1126⟩,⟨Z2032,Z6206,Z2032,Z2032⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6972,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z384,Z4480,Z384,Z384⟩,⟨Z1315,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1315,Z1315⟩,⟨(R u110 Z2326 110),(R Z6400 u64 64),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3351,(R Z7178 u77 77),Z3351,Z3351⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R (R Z4959 u15 15) u91 91) u112 112),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1566,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1566,Z1566⟩,⟨(R Z2661 u116 116),(R Z6594 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3585,(R Z7359 u77 77),Z3585,Z3585⟩⟩,⟨⟨Z950,Z5146,Z950,Z950⟩,⟨(R u68 Z1857 68),Z5978,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2847 117),(R Z6788 u44 44),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3799,(R Z7545 u64 64),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,Z7602,(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R Z5213 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1945 u46 46),Z6062,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2921 57),Z6853,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4332 u91 91) u106 106),Z7773,(R Z254 u14 14)⟩,⟨Z1167,(R Z5390 u112 112),Z1167,Z1167⟩,⟨(R u121 Z2128 121),(R (R Z6274 u44 44) u77 77),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7028 u44 44),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4560 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1349,Z5558,Z1349,Z1349⟩,⟨Z2440,Z6462,Z2440,Z2440⟩,⟨Z3417,(R Z7237 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5005 u15 15) u112 112),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u65 Z1703 65),Z5723,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2739 117),Z6662,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3649,Z7425,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4056 u15 15),(R Z7647 u44 44),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5241 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1982,Z6112,Z1982,Z1982⟩,⟨(R u121 Z2940 121),Z6904,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z322,(R (R Z4428 u32 32) u96 96),(R Z7806 u116 116),Z322⟩,⟨Z1209,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1209,Z1209⟩,⟨Z2217,Z6318,Z2217,Z2217⟩,⟨Z3211,Z7086,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z563 4),Z4644,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1469,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1469,Z1469⟩,⟨(R (R Z2478 u46 46) u64 64),Z6510,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3475,(R Z7277 u64 64),Z3475,Z3475⟩⟩,⟨⟨Z882,(R (R Z5041 u15 15) u112 112),Z882,Z882⟩,⟨Z1782,(R Z5782 u106 106),Z1782,Z1782⟩,⟨(R u53 Z2760 53),(R Z6708 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3713,Z7465,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4139 u32 32) u96 96),(R (R Z7687 u64 64) u116 116),(R u4 Z158 4)⟩,⟨Z1105,Z5312,Z1105,Z1105⟩,⟨Z2018,(R Z6166 u64 64),Z2018,Z2018⟩,⟨(R u121 Z2977 121),Z6939,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4448 u32 32) u96 96),(R Z7841 u64 64),(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),(R (R Z5472 u91 91) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,Z6362,Z2239,Z2239⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z7144 u64 64),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R (R Z4908 u15 15) u32 32) u96 96),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R (R Z5618 u32 32) u96 96) u112 112),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R Z2607 u116 116),Z6558,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3546,(R Z7314 u77 77),Z3546,Z3546⟩⟩,⟨⟨Z914,(R (R (R Z5117 u32 32) u96 96) u106 106),Z914,Z914⟩,⟨Z1816,(R Z5852 u112 112),Z1816,Z1816⟩,⟨(R u53 Z2819 53),Z6755,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3763,(R Z7511 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4252,Z7738,(R u68 Z174 68)⟩,⟨Z1134,(R (R Z5344 u32 32) u96 96),Z1134,Z1134⟩,⟨(R Z2056 u56 56),(R Z6216 u44 44),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u124 Z3084 124),Z6989,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u1 Z398 1),Z4492,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1322,(R (R Z5515 u32 32) u96 96),Z1322,Z1322⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6412,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨Z3357,Z7188,Z3357,Z3357⟩⟩,⟨⟨Z738,(R (R Z4972 u15 15) u112 112),Z738,Z738⟩,⟨Z1594,(R (R Z5642 u32 32) u96 96),Z1594,Z1594⟩,⟨(R Z2689 u56 56),(R Z6612 u44 44),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3593,(R (R Z7369 u64 64) u77 77),Z3593,Z3593⟩⟩,⟨⟨(R Z967 u91 91),(R Z5158 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1871,Z5992,Z1871,Z1871⟩,⟨(R u120 Z2895 120),Z6797,(R u120 Z2895 120),(R u120 Z2895 120)⟩,⟨Z3808,Z7567,Z3808,Z3808⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34845 ok34845)
