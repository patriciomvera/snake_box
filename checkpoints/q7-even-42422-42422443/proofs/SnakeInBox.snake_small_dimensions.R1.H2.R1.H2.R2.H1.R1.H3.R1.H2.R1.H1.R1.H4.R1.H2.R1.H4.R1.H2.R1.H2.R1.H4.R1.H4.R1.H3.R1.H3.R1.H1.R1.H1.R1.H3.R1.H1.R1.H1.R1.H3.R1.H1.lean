import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s33470 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440955) (lf 120957420437542) (lf 90117)) (node (lf 1035923583015338118) (lf 1144016568389681180) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 9298122882434240004148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307766132901) (lf 1022424878559035428) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1646761) (lf 3457387) (lf 6936768496512700645414) (lf 1646761)) (node (lf 96218744414351) (lf 954865386187817018) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 116560715481146) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194637) (lf 720660612170072076) (lf 7584194637) (lf 7584194637))) (node (node (lf 10134659219) (lf 9060614188) (lf 990896384243122236) (lf 10134659219)) (node (lf 31339772796967) (lf 117653515976748) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308436063486623764) (lf 9371954909019137376334) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852433461) (lf 1153029266276384782) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537050976269) (lf 1135032459349426276) (lf 33537050976269) (lf 33537050976269)) (node (lf 138551150198964) (lf 1026916379263418414) (lf 138551150198964) (lf 138551150198964)) (node (lf 1558312547387064346) (lf 1144052852273938544) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3162371) (lf 6936768487716607623190) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3260741) (lf 120958628397112) (lf 1335431)) (node (lf 11879653541) (lf 14362001436) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 9372080995515052818484) (lf 5436416069) (lf 5436416069)) (node (lf 135805324288167) (lf 124809335144496) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1155085) (lf 3187075) (lf 7674674293757002055728) (lf 1155085)) (node (lf 3288719401) (lf 113260301779022) (lf 3288719401) (lf 3288719401)) (node (lf 14027448523) (lf 139650460008506) (lf 14027448523) (lf 14027448523)) (node (lf 8523735143) (lf 7231916387398939181068) (lf 8523735143) (lf 8523735143))) (node (node (lf 117110136283283) (lf 918833285130780679) (lf 1153035866567475262) (lf 117110136283283)) (node (lf 101716906541208) (lf 1008918473160097836) (lf 101716906541208) (lf 101716906541208)) (node (lf 9003002018649834406084) (lf 1144030862041104468) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139654554501334) (lf 846764700808478740) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 105014032031887) (lf 10603642908) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015844126878) (lf 11677679662) (lf 105015844126878) (lf 105015844126878)) (node (lf 15101190303) (lf 1022418280012775438) (lf 15101190303) (lf 15101190303)) (node (lf 3260685) (lf 1153030366324899862) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1613957) (lf 3473749) (lf 140750643003460) (lf 1613957)) (node (lf 24741897609229) (lf 17046683676) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 1135020364117164086) (lf 1663051) (lf 1663051)) (node (lf 1049465172316979368) (lf 1044959920737026108) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96216999387275) (lf 1089543) (lf 1153029268558086192) (lf 96216999387275)) (node (lf 12148170915) (lf 123155906429024) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192783) (lf 9371909871923351961676) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992432) (lf 990906276626694156) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1253401) (lf 12483338298) (lf 8560262142076933308496) (lf 1253401)) (node (lf 105015911276699) (lf 117653784674348) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804250415303) (lf 1135024762163953750) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224653533) (lf 990893083023835156) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11476967587) (lf 7516553244) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 1135006070465806388) (lf 4765294659) (lf 4765294659)) (node (lf 15101305041) (lf 1044959918052671508) (lf 15101305041) (lf 15101305041)) (node (lf 3277079) (lf 990888685379911706) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598041) (lf 3318163) (lf 7674638258362913259556) (lf 598041)) (node (lf 26941189316623) (lf 11678236718) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388872717) (lf 15301640246) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941731) (lf 140751447810128) (lf 1941731) (lf 1941731))) (node (node (lf 5436219409) (lf 126454441500774) (lf 990896383974686776) (lf 5436219409)) (node (lf 103915996995749) (lf 95663551791148) (lf 103915996995749) (lf 103915996995749)) (node (lf 5839167571) (lf 954876378217087054) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 7674584203072756809742) (lf 2007219) (lf 2007219))) (node (node (lf 14564139161) (lf 14228168788) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860077) (lf 917548) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332287332377) (lf 125359358771296) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249067255) (lf 738678309885607958) (lf 17249067255) (lf 17249067255))) (node (node (lf 1026919682161262724) (lf 102258474139676) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115943860034904068) (lf 9298077846437966217268) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123709622460577) (lf 124806919094328) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375405) (lf 1153035864151556122) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 855780696961564720) (lf 155659)) (node (lf 3825541159) (lf 112157702848540) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044291) (lf 12080332852) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307497435301) (lf 1044959919126413348) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1812045835) (lf 3408241) (lf 1153022670817132582) (lf 1812045835)) (node (lf 131403384938639) (lf 12483543098) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 117660227125306) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693613) (lf 792721504743063564) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403111059) (lf 810743599364210734) (lf 1153030368875036732) (lf 10403111059)) (node (lf 31339772698647) (lf 139646432886828) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530389) (lf 13825343566) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443547861) (lf 1153040261392826382) (lf 16443547861) (lf 16443547861))) (node (node (lf 1279055281468375052) (lf 1089648) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4228341807) (lf 102266258800686) (lf 4228341807) (lf 4228341807)) (node (lf 139103322218709) (lf 1022407284762116108) (lf 139103322218709) (lf 139103322218709)) (node (lf 3449251) (lf 1153022669743390742) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3227975) (lf 936852087324147772) (lf 1597579)) (node (lf 15637815465) (lf 138546787336220) (lf 15637815465) (lf 15637815465)) (node (lf 7047094345) (lf 102262098051126) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394310) (lf 1022420481854636088) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 7010609521500759752752) (lf 81000833945388945089052676)) (node (lf 97318457376912) (lf 1026937273877037140) (lf 97318457376912) (lf 97318457376912)) (node (lf 114912858267791) (lf 927853679464792140) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735087) (lf 7010591487311040937996) (lf 8523735087) (lf 8523735087))) (node (node (lf 954862087049461892) (lf 12080021511) (lf 1153049060707205182) (lf 954862087049461892)) (node (lf 34638710399003) (lf 954876376337989676) (lf 34638710399003) (lf 34638710399003)) (node (lf 9003002017000365523092) (lf 14227996756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007675) (lf 1044923084413141012) (lf 1007675) (lf 1007675))) (node (node (lf 12819095703) (lf 10603937820) (lf 12819095703) (lf 12819095703)) (node (lf 1144019321196232862) (lf 125356003328046) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 17114521759) (lf 936826794463068174) (lf 17114521759) (lf 17114521759)) (node (lf 3244303) (lf 1153049058022850582) (lf 3244303) (lf 3244303)))) (node (node (node (lf 581639) (lf 3424599) (lf 140750777221190) (lf 581639)) (node (lf 33538124849165) (lf 10603642924) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107553867) (lf 14227767350) (lf 6107553867) (lf 6107553867)) (node (lf 909421) (lf 1044959920871243838) (lf 909421) (lf 909421))) (node (node (lf 113811198828687) (lf 1089564) (lf 1153035865627951152) (lf 113811198828687)) (node (lf 837768498751226002) (lf 15302115428) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 101553310987325458780586000) (lf 8412724216084984234060) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958547) (lf 7674512145478718750734) (lf 958547) (lf 958547))) (node (node (lf 3825410069) (lf 963882479369502796) (lf 140752254074968) (lf 3825410069)) (node (lf 9224227824150619963546) (lf 123151745499180) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14430134423) (lf 9372081014206750490710) (lf 14430134423) (lf 14430134423)) (node (lf 139104127525053) (lf 7969840197942238478356) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12013887651) (lf 918829986595848220) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 7822257255745224917044) (lf 13356277955) (lf 13356277955)) (node (lf 17248821465) (lf 1022420479572934678) (lf 17248821465) (lf 17248821465)) (node (lf 3277083) (lf 990893083426488346) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1253511) (lf 3473761) (lf 6936804524210208047140) (lf 1253511)) (node (lf 91277957943850287122169894) (lf 1026919681690992692) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082885) (lf 16912449590) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958115) (lf 127558584336488) (lf 1958115) (lf 1958115))) (node (node (lf 14026940559) (lf 1294471) (lf 1153030368606601272) (lf 14026940559)) (node (lf 103916265447573) (lf 837768490630152236) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 963883575995449422) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 6936768483318561112078) (lf 2056419) (lf 2056419))) (node (node (lf 50031738724379) (lf 14362001415) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107765) (lf 1144052852273938476) (lf 8389107765) (lf 8389107765)) (node (lf 12691792317210304249880) (lf 138553498501216) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17249067199) (lf 846764700942696470) (lf 17249067199) (lf 17249067199))) (node (node (lf 30239724199971) (lf 6040240156) (lf 30239724199971) (lf 30239724199971)) (node (lf 117111747322053) (lf 927840485325258804) (lf 117111747322053) (lf 117111747322053)) (node (lf 827491) (lf 124807724400708) (lf 827491) (lf 827491)) (node (lf 3522861) (lf 1153049058291286042) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548899) (lf 3473729) (lf 120958091526192) (lf 548899)) (node (lf 7046766629) (lf 113255738097692) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 123157382692916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8707908163813707907236) (lf 1044959919260631078) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11476770955) (lf 3539313) (lf 990906278371524646) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 112160789971020) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1695823) (lf 12482986042) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 936836692819181580) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161240211) (lf 954858787440328750) (lf 990910677894496316) (lf 14161240211)) (node (lf 1515577) (lf 963872580610506796) (lf 1515577) (lf 1515577)) (node (lf 134705007239381) (lf 139651802185806) (lf 134705007239381) (lf 134705007239381)) (node (lf 8523800679) (lf 6789077440436839301140) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805829787) (lf 138547525812336) (lf 10805829787) (lf 10805829787)) (node (lf 8523341871) (lf 113261375242286) (lf 8523341871) (lf 8523341871)) (node (lf 123160135106764) (lf 1022424876948422668) (lf 123160135106764) (lf 123160135106764)) (node (lf 3178761) (lf 7674692293861860409366) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3440973) (lf 140750106132540) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 15301640220) (lf 3959791659) (lf 3959791659)) (node (lf 14564270279) (lf 963882476215304246) (lf 14564270279) (lf 14564270279)) (node (lf 1908841) (lf 120958628094008) (lf 1908841) (lf 1908841))) (node (node (lf 112159649513604) (lf 3539325) (lf 7969840213335401267248) (lf 112159649513604)) (node (lf 97318457376912) (lf 117658348109910) (lf 97318457376912) (lf 97318457376912)) (node (lf 13893197967) (lf 9298086866831360507980) (lf 13893197967) (lf 13893197967)) (node (lf 16040911023) (lf 7010609501709550452748) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777027746147745798) (lf 113258623778870) (lf 8560226106682844512324) (lf 10256777027746147745798)) (node (lf 94905178115550791936065562) (lf 113257214492716) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12618104419557713788998) (lf 117655261102166) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2072701) (lf 990882087907393556) (lf 2072701) (lf 2072701))) (node (node (lf 1008894837821472912) (lf 139648580960284) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4094107697) (lf 139649654702126) (lf 4094107697) (lf 4094107697)) (node (lf 139653010866334) (lf 140752723230734) (lf 139653010866334) (lf 139653010866334)) (node (lf 3195157) (lf 855771900465889306) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1630343) (lf 3277145) (lf 120960775880792) (lf 1630343)) (node (lf 90673421184014633310388236) (lf 10603937836) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13758980291) (lf 1135024762163740726) (lf 13758980291) (lf 13758980291)) (node (lf 909411) (lf 124809335308356) (lf 909411) (lf 909411))) (node (node (lf 7600842271574581174406) (lf 95668115906606) (lf 140752253747248) (lf 7600842271574581174406)) (node (lf 31339638464533) (lf 16912728188) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085573265) (lf 125358016593996) (lf 123709085573265) (lf 123709085573265)) (node (lf 974899) (lf 1153003977508569102) (lf 974899) (lf 974899))) (node (node (lf 10805780631) (lf 963883579015348302) (lf 10805780631) (lf 10805780631)) (node (lf 4094124085) (lf 139646433181740) (lf 4094124085) (lf 4094124085)) (node (lf 16577650839) (lf 1144039658134208602) (lf 16577650839) (lf 16577650839)) (node (lf 9445872513899808129212) (lf 1153025968144105492) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88253503491431971867082756) (lf 1008901980485435420) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 9297996781644673400884) (lf 14161600707) (lf 14161600707)) (node (lf 17248821409) (lf 124805308432410) (lf 17248821409) (lf 17248821409)) (node (lf 3195173) (lf 7969840201240773361690) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253509) (lf 3457381) (lf 990895283120865316) (lf 1253509)) (node (lf 97318524510351) (lf 112160789856310) (lf 97318524510351) (lf 97318524510351)) (node (lf 121510062301381) (lf 8265060181606887161914) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859755) (lf 720654015100207116) (lf 1859755) (lf 1859755))) (node (node (lf 11879587985) (lf 139648581034110) (lf 1153040264211398712) (lf 11879587985)) (node (lf 103915996881045) (lf 963869282075574316) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 9298122896727891165262) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 7674674275065304383502) (lf 1728691) (lf 1728691))) (node (node (lf 86871821664394) (lf 138547525812314) (lf 86871821664394) (lf 86871821664394)) (node (lf 33538661785629) (lf 7896017207143898185774) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709622493385) (lf 138553766936676) (lf 123709622493385) (lf 123709622493385)) (node (lf 9445881521099734106302) (lf 120957017702422) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88859811120682653817520134) (lf 139646432886812) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 9298086853637220974644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859779) (lf 15235514528) (lf 1859779) (lf 1859779)) (node (lf 3424565) (lf 882795697656070180) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3424579) (lf 855785095008075832) (lf 1335429)) (node (lf 11342766245) (lf 963886874261880860) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 12080513076) (lf 4899528773) (lf 4899528773)) (node (lf 57731273252903) (lf 846773495223779376) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624270987) (lf 3506547) (lf 1153049059096592422) (lf 13624270987)) (node (lf 1450033) (lf 1144026466142371916) (lf 1450033) (lf 1450033)) (node (lf 100949364581849158054887438) (lf 125356808634426) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584211047) (lf 7231862344203410636812) (lf 7584211047) (lf 7584211047))) (node (node (lf 46732801187861) (lf 1135002772535476270) (lf 1153029269497610302) (lf 46732801187861)) (node (lf 11511025036863824265240) (lf 12482723884) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 134704738771093) (lf 9298122900026426048596) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986667575) (lf 6936669407425293664276) (lf 7986667575) (lf 7986667575))) (node (node (lf 105014166282383) (lf 17046741118) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015911243935) (lf 963865985285799982) (lf 105015911243935) (lf 105015911243935)) (node (lf 15101255887) (lf 1022401787338113038) (lf 15101255887) (lf 15101255887)) (node (lf 3293449) (lf 1153024868766679062) (lf 3293449) (lf 3293449)))) (node (node (node (lf 565253) (lf 3178833) (lf 140750240350270) (lf 565253)) (node (lf 11745452171) (lf 917532) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 963883575726948406) (lf 15638012101) (lf 15638012101)) (node (lf 13282160193960214593576) (lf 1022425979681292348) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 9961593089371192508422) (lf 3441023) (lf 7969849220534656024624) (lf 9961593089371192508422)) (node (lf 3959857203) (lf 125354929586266) (lf 3959857203) (lf 3959857203)) (node (lf 8781587041621250719886) (lf 963882476483821644) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1144045712428351662) (lf 1153024868095590412) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7895918115861830975622) (lf 138547391594550) (lf 140752253911108) (lf 7895918115861830975622)) (node (lf 105016045559963) (lf 116554273030188) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564384979) (lf 123159664394326) (lf 14564384979) (lf 14564384979)) (node (lf 1711436586065690684) (lf 7674638249566820237332) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 123156108083344) (lf 112155286667292) (lf 123156108083344) (lf 123156108083344)) (node (lf 175926021685296) (lf 963869282075590708) (lf 175926021685296) (lf 175926021685296)) (node (lf 193520556769360) (lf 1022418280415428628) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326229) (lf 140748227035162) (lf 3326229) (lf 3326229)))) (node (node (node (lf 204817) (lf 3440987) (lf 140753058922600) (lf 204817)) (node (lf 1433647) (lf 95668115259438) (lf 1433647) (lf 1433647)) (node (lf 927853687049044106) (lf 138546787336246) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811051) (lf 1044959921408114758) (lf 811051) (lf 811051))) (node (node (lf 3288473615) (lf 102265185689658) (lf 7674692312553558081592) (lf 3288473615)) (node (lf 93091568025198314593337364) (lf 95661135872044) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008921229322190992) (lf 1135019264605814860) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 111830139851395718072385586) (lf 936836692953399310) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393365) (lf 1144027563506122757) (lf 12416393365) (lf 12416393365)) (node (lf 33539064504365) (lf 15301640236) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332287348821) (lf 139646433362010) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902529086) (lf 140752253517844) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125906229436579) (lf 954862082686615580) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042086981) (lf 918833286070501428) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345474257) (lf 1044959918455324698) (lf 141302345474257) (lf 141302345474257)) (node (lf 3162407) (lf 1153025968546758682) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384593) (lf 3260777) (lf 1153035864822644772) (lf 1384593)) (node (lf 105015240155279) (lf 138549069316150) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510062301325) (lf 7896134307331279798330) (lf 121510062301325) (lf 121510062301325)) (node (lf 9224444023323630321834) (lf 6789068428839538032652) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1204243) (lf 102263641554988) (lf 7231979464182001549372) (lf 1204243)) (node (lf 9002857885867424759956) (lf 1135006070465789996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 46734814781461) (lf 1135020364117262414) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566549) (lf 7674692289463813898254) (lf 8389566549) (lf 8389566549))) (node (node (lf 837756402512576650) (lf 15033491552) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139100906021045) (lf 9371756733043346669614) (lf 139100906021045) (lf 139100906021045)) (node (lf 977398781112287384) (lf 138553901154406) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 141304291885280) (lf 1153011674626949142) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 783718705347707014) (lf 102260621656092) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1630279) (lf 9371900851529957670964) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280644) (lf 17181925536) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277113) (lf 140748495519780) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 286725) (lf 3473723) (lf 140748629737510) (lf 286725)) (node (lf 1384489) (lf 927853678659469340) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768226848774) (lf 9371909858729212428340) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 134705812644037) (lf 936838889090973732) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 7379454317793767374980) (lf 3539307) (lf 8560081975002093977638) (lf 7379454317793767374980)) (node (lf 105015105904783) (lf 102265185321018) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306960629901) (lf 9371900854828492554298) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194605) (lf 6789095450437302304780) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403094675) (lf 1089580) (lf 1153025970828460092) (lf 10403094675)) (node (lf 31339772796951) (lf 6040240172) (lf 31339772796951) (lf 31339772796951)) (node (lf 12544308434414017740820) (lf 125358150811726) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549861) (lf 1153030365788028942) (lf 16980549861) (lf 16980549861))) (node (node (lf 1279055281468424212) (lf 15436128358) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 16912982196) (lf 95665028251694) (lf 16912982196) (lf 16912982196)) (node (lf 1558312547386998810) (lf 139654889193596) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3195139) (lf 1153018271696814102) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3342661) (lf 1044936279357980728) (lf 1597575)) (node (lf 12416524453) (lf 1135024762163740700) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 918836583665713206) (lf 5973286981) (lf 5973286981)) (node (lf 128108608413863) (lf 1044959919931719728) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 24740957921293) (lf 3219847) (lf 990893084902883376) (lf 24740957921293)) (node (lf 7583703087) (lf 13825720398) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300559) (lf 9372080998813587701818) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449927759) (lf 990888684440387596) (lf 7449927759) (lf 7449927759))) (node (node (lf 117110136316053) (lf 954862085975212084) (lf 990910678028714046) (lf 117110136316053)) (node (lf 12416516248) (lf 112157702848556) (lf 12416516248) (lf 12416516248)) (node (lf 8117540287063797563540) (lf 123159530176596) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1024123) (lf 936836693356052500) (lf 1024123) (lf 1024123))) (node (node (lf 10671579279) (lf 112160789856284) (lf 10671579279) (lf 10671579279)) (node (lf 139650796044462) (lf 1144009971320176686) (lf 139650796044462) (lf 139650796044462)) (node (lf 17114603679) (lf 1022421578547707918) (lf 17114603679) (lf 17114603679)) (node (lf 3326221) (lf 990906277297782806) (lf 3326221) (lf 3326221)))) (node (node (node (lf 122887) (lf 3490133) (lf 936857584882286662) (lf 122887)) (node (lf 33538393350181) (lf 1144052852273938460) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302231115) (lf 1144027563506122806) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 140754334220348) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96217938927759) (lf 102258473926661) (lf 1153030368069730352) (lf 96217938927759)) (node (lf 12148170899) (lf 15033679968) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418185) (lf 112157702963276) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510795824) (lf 1153035863212032012) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1677910037) (lf 12483354682) (lf 1153040265822011472) (lf 1677910037)) (node (lf 105015911211163) (lf 117655261069356) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441649815) (lf 1144031961552912470) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224653501) (lf 1153022669609173012) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12013838499) (lf 360476) (lf 12013838499) (lf 12013838499)) (node (lf 5033746499) (lf 1144013269854765108) (lf 5033746499) (lf 5033746499)) (node (lf 17248821469) (lf 140752723279892) (lf 17248821469) (lf 17248821469)) (node (lf 3293463) (lf 1153018271965249562) (lf 3293463) (lf 3293463)))) (node (node (node (lf 598057) (lf 3375457) (lf 990888686051000356) (lf 598057)) (node (lf 34637904994319) (lf 1144009973467955246) (lf 34637904994319) (lf 34637904994319)) (node (lf 12249124497688531386436) (lf 15435874358) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056429) (lf 140752723771472) (lf 2056429) (lf 2056429))) (node (node (lf 9731956877) (lf 10604290160) (lf 1153025970560024632) (lf 9731956877)) (node (lf 103915996995733) (lf 1008901980485435436) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107603027) (lf 116562057658446) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 1153011674090078222) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 14227767303) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 139646433361964) (lf 68723570860061) (lf 68723570860061)) (node (lf 103971162662587912732344344) (lf 126458870415456) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141304358953151) (lf 747685509140365334) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1026919682362613892) (lf 113254932594716) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 117111747289283) (lf 9371864822732938641460) (lf 117111747289283) (lf 117111747289283)) (node (lf 141302345441441) (lf 124807187529788) (lf 141302345441441) (lf 141302345441441)) (node (lf 3440941) (lf 990910675612794906) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 286731) (lf 3375425) (lf 882802294725836848) (lf 286731)) (node (lf 7046766631) (lf 13690830876) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 1135006070466101300) (lf 127008023109831) (lf 127008023109831)) (node (lf 134705543946405) (lf 140752723410980) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1812062219) (lf 3457393) (lf 1153024869840420902) (lf 1812062219)) (node (lf 131404458745999) (lf 1144016570537721914) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132620) (lf 9298122885732774887482) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501005) (lf 828750301762093068) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013723795) (lf 95666571755566) (lf 7969930291925018607676) (lf 12013723795)) (node (lf 65424767508503) (lf 918836583665713196) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510330785941) (lf 1135020364117442638) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443547829) (lf 140752253468686) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521357615255) (lf 917511) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341883) (lf 7600977388355065577518) (lf 8523341883) (lf 8523341883)) (node (lf 139103322218701) (lf 1022413881831981068) (lf 139103322218701) (lf 139103322218701)) (node (lf 3514795) (lf 7010609507207108591638) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3260743) (lf 972880884343177276) (lf 1335443)) (node (lf 15637881001) (lf 139646433181724) (lf 15637881001) (lf 15637881001)) (node (lf 7047159881) (lf 12482723894) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266394278) (lf 1022424879901212728) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 7231970450385677025328) (lf 81000834017446539126980612)) (node (lf 11879694504) (lf 116558836662356) (lf 11879694504) (lf 11879694504)) (node (lf 16040730831) (lf 8412643151291691417676) (lf 16040730831) (lf 16040730831)) (node (lf 7449731119) (lf 7231952416195958210572) (lf 7449731119) (lf 7449731119))) (node (node (lf 954862087250813060) (lf 1135006070465789957) (lf 8560181070686570725444) (lf 954862087250813060)) (node (lf 94905178124558541550665770) (lf 963883575726948396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9003002018649834291348) (lf 1144030862041284692) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2072827) (lf 140748226986004) (lf 2072827) (lf 2072827))) (node (node (lf 12819095695) (lf 10604118044) (lf 12819095695) (lf 12819095695)) (node (lf 4228358201) (lf 11677859886) (lf 4228358201) (lf 4228358201)) (node (lf 17114456223) (lf 1022431474152505358) (lf 17114456223) (lf 17114456223)) (node (lf 3260687) (lf 792721505682587674) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1171591) (lf 3490135) (lf 972891879459455056) (lf 1171591)) (node (lf 59926403915789) (lf 102265185058860) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107521091) (lf 117653784674358) (lf 6107521091) (lf 6107521091)) (node (lf 893027) (lf 1022425980218163268) (lf 893027) (lf 893027))) (node (node (lf 6420178585566483398790) (lf 1105948) (lf 990910677089189936) (lf 6420178585566483398790)) (node (lf 1482805) (lf 15436333158) (lf 1482805) (lf 1482805)) (node (lf 101553901283135817486237712) (lf 123158993305676) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958515) (lf 1153002877996924942) (lf 958515) (lf 958515))) (node (node (lf 5972893717) (lf 112159112249420) (lf 140753059414120) (lf 5972893717)) (node (lf 9224218816401005428890) (lf 126450683035692) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 118211661586583) (lf 123152819290202) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345131228) (lf 990895282047123476) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8338730055520019054755) (lf 927837185984806940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 7896044232040197341236) (lf 13624713411) (lf 13624713411)) (node (lf 15101272225) (lf 1130506870629826582) (lf 15101272225) (lf 15101272225)) (node (lf 3375389) (lf 1153022670011826202) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1384583) (lf 3490145) (lf 7231952429390097743908) (lf 1384583)) (node (lf 91277957943850287122169870) (lf 98966650617908) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510062301387) (lf 17046683702) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958091) (lf 17181728988) (lf 1958091) (lf 1958091))) (node (node (lf 10805715085) (lf 138549069389948) (lf 990906279579484216) (lf 10805715085)) (node (lf 101716973625493) (lf 918833285130780716) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916739) (lf 8265105228598277226574) (lf 14295916739) (lf 14295916739)) (node (lf 2056371) (lf 7674638246268285353998) (lf 2056371) (lf 2056371))) (node (node (lf 10404224881745549475850) (lf 1135024762902249558) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 4094009373) (lf 810743594062610478) (lf 4094009373) (lf 4094009373)) (node (lf 123709622509781) (lf 139653010145376) (lf 123709622509781) (lf 123709622509781)) (node (lf 17114783983) (lf 855771900197453846) (lf 17114783983) (lf 17114783983))) (node (node (lf 56628540203047) (lf 7516635164) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840344261) (lf 8265069185507607035956) (lf 125907840344261) (lf 125907840344261)) (node (lf 843875) (lf 124807858618438) (lf 843875) (lf 843875)) (node (lf 3457327) (lf 792723705108496420) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 1044931881311469616) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 1008919572671741980) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489772093574) (lf 125356405981236) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003056068993060733092) (lf 140752723427366) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13624254603) (lf 3359091) (lf 8560226090190170095654) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 1008918477321011276) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535523106831) (lf 1144016568389943354) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906676941) (lf 120957017620492) (lf 15906676941) (lf 15906676941))) (node (node (lf 7748434236364146507923) (lf 95666438012974) (lf 1153040264479834172) (lf 7748434236364146507923)) (node (lf 3825655861) (lf 102260621656108) (lf 3825655861) (lf 3825655861)) (node (lf 121510599237781) (lf 9372081009808703979598) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523800663) (lf 6936651393026784149524) (lf 8523800663) (lf 8523800663))) (node (node (lf 88521357582479) (lf 139647037456496) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216705591) (lf 9298086850338686091310) (lf 69823216705591) (lf 69823216705591)) (node (lf 138553499295956) (lf 124809334849548) (lf 138553499295956) (lf 138553499295956)) (node (lf 3211529) (lf 7969840199041750106134) (lf 3211529) (lf 3211529)))) (node (node (node (lf 106501) (lf 3457357) (lf 936853186835775550) (lf 106501)) (node (lf 3959808043) (lf 1144039658134208540) (lf 3959808043) (lf 3959808043)) (node (lf 15638012103) (lf 13690830902) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243941) (lf 1044959920468590648) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 112159850864772) (lf 3359103) (lf 990895283926171696) (lf 112159850864772)) (node (lf 11879645328) (lf 1008923974879150166) (lf 11879645328) (lf 11879645328)) (node (lf 16040714439) (lf 9371873843126332932172) (lf 16040714439) (lf 16040714439)) (node (lf 17114718415) (lf 7674692288364302270476) (lf 17114718415) (lf 17114718415))) (node (node (lf 84023517546404981246148614) (lf 117656670355510) (lf 1153035866970128452) (lf 84023517546404981246148614)) (node (lf 94905178124557991190806554) (lf 13825065004) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12618104419557713788950) (lf 14362034262) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1711436586065756268) (lf 1153011674492731412) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 123156108132504) (lf 98959536521244) (lf 123156108132504) (lf 123156108132504)) (node (lf 1441185969646010416) (lf 9372080992216517935150) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 139653010800798) (lf 140754333843470) (lf 139653010800798) (lf 139653010800798)) (node (lf 3227925) (lf 936836693758705690) (lf 3227925) (lf 3227925)))) (node (node (node (lf 204807) (lf 3342681) (lf 140751985180760) (lf 204807)) (node (lf 90673421238059478307651596) (lf 10604118060) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 1144031961552699446) (lf 13758980235) (lf 13758980235)) (node (lf 909387) (lf 1044959921273897028) (lf 909387) (lf 909387))) (node (node (lf 7600842271574514024582) (lf 95668115922990) (lf 1153049059767681072) (lf 7600842271574514024582)) (node (lf 33538661720085) (lf 17046945918) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008921229322191048) (lf 1035940071998275660) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 811091) (lf 747685508603494414) (lf 811091) (lf 811091))) (node (node (lf 12416393367) (lf 113258624057422) (lf 12416393367) (lf 12416393367)) (node (lf 4094124077) (lf 123152819290156) (lf 4094124077) (lf 4094124077)) (node (lf 135804116066455) (lf 1144040757645852762) (lf 135804116066455) (lf 135804116066455)) (node (lf 9335178535360133824700) (lf 7969930269934786052116) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88255274378863047984037892) (lf 1035923578652311580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161633475) (lf 9371783757939645825076) (lf 14161633475) (lf 14161633475)) (node (lf 123709890961617) (lf 1022424877887946778) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227941) (lf 990895282449776666) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384581) (lf 3408231) (lf 1153024869706203172) (lf 1384581)) (node (lf 105015240155303) (lf 116558836432950) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306155323589) (lf 918836586081779770) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056395) (lf 6936615359831718608908) (lf 2056395) (lf 2056395))) (node (node (lf 14027071633) (lf 95666437472300) (lf 1044956072177893432) (lf 14027071633)) (node (lf 134702322458773) (lf 98962086723628) (lf 134702322458773) (lf 134702322458773)) (node (lf 963886882651390098) (lf 9371909873022863589454) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 9224480056518695862450) (lf 990893082621181966) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 102265185853586) (lf 123154228707424) (lf 102265185853586) (lf 102265185853586)) (node (lf 68723570810925) (lf 810743596478529582) (lf 68723570810925) (lf 68723570810925)) (node (lf 1008925627905638600) (lf 139653278580836) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141304359002337) (lf 1044923084547358742) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 88859811120685952419553286) (lf 918836583665713180) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412670170696942895236) (lf 9371873829932193398836) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1859747) (lf 16846127264) (lf 1859747) (lf 1859747)) (node (lf 3473717) (lf 936838893184614436) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 882806692772347960) (lf 1597573)) (node (lf 11879653543) (lf 116555749425180) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 1144013269855240244) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563297027211302) (lf 1130506872374657072) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11476885643) (lf 3539315) (lf 6936804530807277813808) (lf 11476885643)) (node (lf 26941189365801) (lf 954876381304094798) (lf 26941189365801) (lf 26941189365801)) (node (lf 12322920481182758551566) (lf 12483166266) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523751535) (lf 6789194529629104635916) (lf 8523751535) (lf 8523751535))) (node (node (lf 83417800140907063963435012) (lf 1144009971790233646) (lf 1153030369009254462) (lf 83417800140907063963435012)) (node (lf 101716906541208) (lf 1144016568389681196) (lf 101716906541208) (lf 101716906541208)) (node (lf 121510330671253) (lf 9371909876321398472788) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783975) (lf 738678309751390228) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805829775) (lf 1144052852877934716) (lf 10805829775) (lf 10805829775)) (node (lf 140200551866543) (lf 9298122879135705120814) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114603735) (lf 124805308334094) (lf 17114603735) (lf 17114603735)) (node (lf 3326217) (lf 990896381692985366) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1155205) (lf 3244369) (lf 936856485370658884) (lf 1155205)) (node (lf 12550758563) (lf 138546787516444) (lf 12550758563) (lf 12550758563)) (node (lf 14564335817) (lf 113255738097718) (lf 14564335817) (lf 14564335817)) (node (lf 128108608659625) (lf 1022431477239513148) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 81605370723237347941498886) (lf 3473791) (lf 990896383437815856) (lf 81605370723237347941498886)) (node (lf 3557187619) (lf 10604118106) (lf 3557187619) (lf 3557187619)) (node (lf 1712209) (lf 963882477960216652) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 990896381021896716) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 963853893275631750) (lf 927843786745823290) (lf 1153040265150922822) (lf 963853893275631750)) (node (lf 103916399648939) (lf 116555749425196) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564384967) (lf 125358687682646) (lf 14564384967) (lf 14564384967)) (node (lf 14020088513050675347516) (lf 990888684977258516) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1335331) (lf 113254932512796) (lf 1335331) (lf 1335331)) (node (lf 175926021652528) (lf 98962086740020) (lf 175926021652528) (lf 175926021652528)) (node (lf 23623114840) (lf 1022420479438716948) (lf 23623114840) (lf 23623114840)) (node (lf 3162391) (lf 6789194537325686030362) (lf 3162391) (lf 3162391)))) (node (node (node (lf 335889) (lf 3473755) (lf 7674593222366639472676) (lf 335889)) (node (lf 26941189349415) (lf 918829992099020846) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679437) (lf 139646433181750) (lf 1679437) (lf 1679437)) (node (lf 614443) (lf 140752723689542) (lf 614443) (lf 614443))) (node (node (lf 5435957263) (lf 113260301967438) (lf 7969840217733447778360) (lf 5435957263)) (node (lf 103916265447603) (lf 927837185984806956) (lf 103916265447603) (lf 103916265447603)) (node (lf 1008921229322158224) (lf 1144026463994773580) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023669) (lf 972865489972428814) (lf 2023669) (lf 2023669))) (node (node (lf 14563877013) (lf 1144027563506122759) (lf 14563877013) (lf 14563877013)) (node (lf 33539064504349) (lf 1144039658134208556) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332287348809) (lf 16912449626) (lf 53332287348809) (lf 53332287348809)) (node (lf 1720444884832141374) (lf 1153049057888632852) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 810740302977712260) (lf 98963563118620) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 97926090784102505085681668) (lf 8265060178308352278580) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890896033) (lf 124805576917028) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227943) (lf 990900780007997466) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646737) (lf 3309929) (lf 1153040262869221412) (lf 1646737)) (node (lf 131404458762415) (lf 139648580960310) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306155323533) (lf 8265069188806141919290) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 1153002877862707212) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 113258623778860) (lf 7305766440476973973564) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 1144013269854748716) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 1144027563506221134) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566517) (lf 1153024868229808142) (lf 8389566517) (lf 8389566517))) (node (node (lf 15944730714125) (lf 125353251962980) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685099188) (lf 837765192095285294) (lf 12685099188) (lf 12685099188)) (node (lf 1008925627905540248) (lf 139653412798566) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304291885280) (lf 6936723451720333836310) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 8486285992611741450374) (lf 102262098051100) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 963869282344288308) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280612) (lf 1022413883442593828) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309881) (lf 792724804620124198) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 828759099197292592) (lf 90119)) (node (lf 2751782949) (lf 112156226453532) (lf 2751782949) (lf 2751782949)) (node (lf 127008023060679) (lf 1026919677798596660) (lf 127008023060679) (lf 127008023060679)) (node (lf 134705812644005) (lf 936838890701586468) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1138699) (lf 3285391) (lf 1153018272770555942) (lf 1138699)) (node (lf 105015105872015) (lf 1026922980225876026) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132676) (lf 963872580879171642) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501029) (lf 6936669403027247153164) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013707411) (lf 138547391594540) (lf 7969876248729490063420) (lf 12013707411)) (node (lf 34638441930791) (lf 442412) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510599237843) (lf 9371972923417646891086) (lf 121510599237843) (lf 121510599237843)) (node (lf 16980549845) (lf 990906276760911886) (lf 16980549845) (lf 16980549845))) (node (node (lf 1279055281468424204) (lf 1135033558861054054) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1564735) (lf 11677384750) (lf 1564735) (lf 1564735)) (node (lf 12765696388194831515674) (lf 1022395190134030348) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260675) (lf 6936804516513626652694) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3162439) (lf 140749837697080) (lf 1204363)) (node (lf 15637749925) (lf 7516930076) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 963872580610506806) (lf 7047028805) (lf 7047028805)) (node (lf 135805726941351) (lf 140749300326448) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 42334217805837) (lf 3375485) (lf 8560118009296671146032) (lf 42334217805837)) (node (lf 62125695672361) (lf 963886879093735508) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027448519) (lf 7822347340931912024140) (lf 14027448519) (lf 14027448519)) (node (lf 7449927727) (lf 1153018271025725452) (lf 7449927727) (lf 7449927727))) (node (node (lf 810731505810817156) (lf 98964972896308) (lf 1153040264614051902) (lf 810731505810817156)) (node (lf 101716906541208) (lf 13690830892) (lf 101716906541208) (lf 101716906541208)) (node (lf 9003002018649834406036) (lf 125358553464916) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1040507) (lf 972865490375082004) (lf 1040507) (lf 1040507))) (node (node (lf 12819095707) (lf 113260301500444) (lf 12819095707) (lf 12819095707)) (node (lf 139650796044446) (lf 1008901981559586862) (lf 139650796044446) (lf 139650796044446)) (node (lf 17114521807) (lf 1022424877082640398) (lf 17114521807) (lf 17114521807)) (node (lf 3162383) (lf 1153035863883120662) (lf 3162383) (lf 3162383)))) (node (node (node (lf 188423) (lf 3359063) (lf 972886381901316166) (lf 188423)) (node (lf 26941055082509) (lf 95668115193900) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996995) (lf 963886874261880886) (lf 5167996995) (lf 5167996995)) (node (lf 128108541313192) (lf 1022424880303865918) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 96217938911371) (lf 112159112134684) (lf 990906279042613296) (lf 96217938911371)) (node (lf 12550824099) (lf 1135030262003892320) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192781) (lf 13690945612) (lf 62128917192781) (lf 62128917192781)) (node (lf 974965) (lf 140752253452300) (lf 974965) (lf 974965))) (node (node (lf 3825410071) (lf 1135009369605242938) (lf 140752254009424) (lf 3825410071)) (node (lf 9224227824150620029098) (lf 14362001452) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 135804250415255) (lf 138552827412566) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224522429) (lf 7010609506107596963860) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11476983971) (lf 138546786959388) (lf 11476983971) (lf 11476983971)) (node (lf 5570617411) (lf 7527109350565335220276) (lf 5570617411) (lf 5570617411)) (node (lf 15101304993) (lf 1022401787874983958) (lf 15101304993) (lf 15101304993)) (node (lf 3326231) (lf 6936804518712649908250) (lf 3326231) (lf 3326231)))) (node (node (node (lf 79791760605869320014184452) (lf 3408225) (lf 8560081973902582349860) (lf 79791760605869320014184452)) (node (lf 34637770743823) (lf 918833290633904180) (lf 34637770743823) (lf 34637770743823)) (node (lf 12249124497688531386380) (lf 917558) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941707) (lf 124809335472216) (lf 1941707) (lf 1941707))) (node (node (lf 10805715087) (lf 10604306544) (lf 990899682509619256) (lf 10805715087)) (node (lf 99517816152213) (lf 11677319212) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107619411) (lf 9298113889528636407886) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 7674593210272011567118) (lf 2023635) (lf 2023635))) (node (node (lf 50029725442067) (lf 1035945571099918422) (lf 50029725442067) (lf 50029725442067)) (node (lf 4094074925) (lf 16912449580) (lf 4094074925) (lf 4094074925)) (node (lf 12691760790363645214744) (lf 15033303136) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17249067247) (lf 792721505414152214) (lf 17249067247) (lf 17249067247))) (node (node (lf 1368103) (lf 116553870131228) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 7822347327737772490804) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345375905) (lf 138001327063100) (lf 141302345375905) (lf 141302345375905)) (node (lf 3457325) (lf 1153040262198132762) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548875) (lf 3408193) (lf 936845490254381104) (lf 548875)) (node (lf 3288670245) (lf 1135019264605519900) (lf 3288670245) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 1144013269855060020) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074085041039229124) (lf 1022424878693253158) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9597722763) (lf 3482023) (lf 990896382766727206) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 927853684028194892) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854107422429315212) (lf 9371909862027747311674) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389500973) (lf 846764700271607820) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161207443) (lf 927837189676056622) (lf 990906279847919676) (lf 14161207443)) (node (lf 34638307581975) (lf 927843783054671916) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112149942421) (lf 1144027563506401358) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443416757) (lf 1153049057485979662) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521357615247) (lf 1106032) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228309039) (lf 7896134300734210031662) (lf 4228309039) (lf 4228309039)) (node (lf 139103053717709) (lf 828739303894351884) (lf 139103053717709) (lf 139103053717709)) (node (lf 3547567) (lf 7231970436092025864214) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3342663) (lf 120958896832572) (lf 1597587)) (node (lf 1400875) (lf 123152819290140) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 1135009369000722486) (lf 13490512069) (lf 13490512069)) (node (lf 9076843046387410583718) (lf 120958627897400) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 79174300680324) (lf 3473789) (lf 7305757426680649449520) (lf 79174300680324)) (node (lf 97318457376912) (lf 14228373588) (lf 97318457376912) (lf 97318457376912)) (node (lf 14027448463) (lf 927853680941187148) (lf 14027448463) (lf 14027448463)) (node (lf 17114718439) (lf 990893082486964236) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 1135006071070359604) (lf 1153030369411907652) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 113255738097708) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1761367) (lf 138552693194836) (lf 1761367) (lf 1761367)) (node (lf 2089211) (lf 6936714443421567451156) (lf 2089211) (lf 2089211))) (node (node (lf 7010483411371519295630) (lf 1294364) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228358193) (lf 1144009971320356910) (lf 4228358193) (lf 4228358193)) (node (lf 139653010866382) (lf 124809334865934) (lf 139653010866382) (lf 139653010866382)) (node (lf 3326223) (lf 828750302701617178) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1237127) (lf 3211609) (lf 120960239009872) (lf 1237127)) (node (lf 90671650296583557193433100) (lf 112160789856300) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6107521035) (lf 117655261069366) (lf 6107521035) (lf 6107521035)) (node (lf 893003) (lf 1022431477776384068) (lf 893003) (lf 893003))) (node (node (lf 7600770206283894702214) (lf 139646903238684) (lf 1153040263674527792) (lf 7600770206283894702214)) (node (lf 33538930286629) (lf 1294448) (lf 33538930286629) (lf 33538930286629)) (node (lf 101553901350691461298454544) (lf 9371954907919625748556) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974947) (lf 720658413281001486) (lf 974947) (lf 974947))) (node (node (lf 5973155865) (lf 13691297868) (lf 5973155865) (lf 5973155865)) (node (lf 9224227823600260169882) (lf 7516930092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577650887) (lf 15033172058) (lf 16577650887) (lf 16577650887)) (node (lf 9445872513900345131196) (lf 1153024868632461332) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1351717) (lf 963865983540641820) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 837768492777685044) (lf 14161584323) (lf 14161584323)) (node (lf 17248821457) (lf 1022424877619511318) (lf 17248821457) (lf 17248821457)) (node (lf 3490077) (lf 7010609509406131847194) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1646727) (lf 3514795) (lf 990893084097576996) (lf 1646727)) (node (lf 97318524510375) (lf 12080889908) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082829) (lf 1144052852273938486) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958059) (lf 17181925596) (lf 1958059) (lf 1958059))) (node (node (lf 11879456909) (lf 138549069406332) (lf 1153035866164822072) (lf 11879456909)) (node (lf 134702591025317) (lf 927840484519739436) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 963883577471844430) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 1153018271159943182) (lf 1859795) (lf 1859795))) (node (node (lf 102815008776339) (lf 9060614234) (lf 102815008776339) (lf 102815008776339)) (node (lf 8389107757) (lf 7527082325669036064814) (lf 8389107757) (lf 8389107757)) (node (lf 119311441764553) (lf 15301738596) (lf 119311441764553) (lf 119311441764553)) (node (lf 17114783935) (lf 882793497961725974) (lf 17114783935) (lf 17114783935))) (node (node (lf 88858040197222780681601030) (lf 442396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377247941) (lf 927840486801653812) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876195) (lf 124808529707088) (lf 1876195) (lf 1876195)) (node (lf 3522863) (lf 828752502127525924) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 140749300826160) (lf 1138821)) (node (lf 7046832169) (lf 113257214492700) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489704943750) (lf 9371972909123995729972) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074083391570215076) (lf 846773493613166640) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10403045515) (lf 3391859) (lf 1153035864956862502) (lf 10403045515)) (node (lf 8781505959783715618958) (lf 112160790151244) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197523471) (lf 1008908578629353530) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980484301) (lf 1044923083876270092) (lf 16980484301) (lf 16980484301))) (node (node (lf 1220629) (lf 95666572230702) (lf 140752253845564) (lf 1220629)) (node (lf 31339772813353) (lf 1008908577555300396) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704738771141) (lf 963886874530332756) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800631) (lf 720660612706942996) (lf 8523800631) (lf 8523800631))) (node (node (lf 105014166282391) (lf 16912523388) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216705583) (lf 954858786031042606) (lf 69823216705583) (lf 69823216705583)) (node (lf 138553499295948) (lf 1022398488803180558) (lf 138553499295948) (lf 138553499295948)) (node (lf 3227913) (lf 990895282181341206) (lf 3227913) (lf 3227913)))) (node (node (node (lf 172037) (lf 3490125) (lf 972881983854805054) (lf 172037)) (node (lf 11745452195) (lf 126451354222620) (lf 11745452195) (lf 11745452195)) (node (lf 14027399365) (lf 1144026463994478646) (lf 14027399365) (lf 14027399365)) (node (lf 57731273498665) (lf 140752723574840) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1171471) (lf 3383707) (lf 8560136023695180660784) (lf 1171471)) (node (lf 1466419) (lf 14362591318) (lf 1466419) (lf 1466419)) (node (lf 13893165199) (lf 116561923440716) (lf 13893165199) (lf 13893165199)) (node (lf 17114718383) (lf 7969840193544191967244) (lf 17114718383) (lf 17114718383))) (node (node (lf 118208171532435) (lf 1089590) (lf 8560262135479863541828) (lf 118208171532435)) (node (lf 105016045559987) (lf 1135020364117164076) (lf 105016045559987) (lf 105016045559987)) (node (lf 103367511405016791359471638) (lf 1135024762163773526) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 14020088513050675347516) (lf 6789194534027151147028) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 123156108132496) (lf 3624239132) (lf 123156108132496) (lf 123156108132496)) (node (lf 1441185969646010416) (lf 918833285130797108) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 139652339712158) (lf 124805308383252) (lf 139652339712158) (lf 139652339712158)) (node (lf 3277077) (lf 120957017735194) (lf 3277077) (lf 3277077)))) (node (node (node (lf 335879) (lf 3359067) (lf 127558114082920) (lf 335879)) (node (lf 90673421238057828838834188) (lf 1294380) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893198019) (lf 7516930102) (lf 13893198019) (lf 13893198019)) (node (lf 909355) (lf 140752723673156) (lf 909355) (lf 909355))) (node (node (lf 1187857) (lf 98966650806324) (lf 7010609525898806263864) (lf 1187857)) (node (lf 64324987297813) (lf 1144052854421438588) (lf 64324987297813) (lf 64324987297813)) (node (lf 8265082710607389065360) (lf 126457528238156) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 811059) (lf 792721504877281294) (lf 811059) (lf 811059))) (node (node (lf 14563877015) (lf 113258758275150) (lf 14563877015) (lf 14563877015)) (node (lf 4094124061) (lf 15033172012) (lf 4094124061) (lf 4094124061)) (node (lf 9076770979996205891734) (lf 917594) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089087) (lf 990906277163565076) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414891845003001860) (lf 11677319196) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 7600977391653600460852) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345474265) (lf 1022435873004388378) (lf 141302345474265) (lf 141302345474265)) (node (lf 3260709) (lf 1153024869035114522) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1646725) (lf 3457383) (lf 7674701308757696561188) (lf 1646725)) (node (lf 97318524477583) (lf 10603937846) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724033677) (lf 112162668904506) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056363) (lf 720657313635139596) (lf 2056363) (lf 2056363))) (node (node (lf 14027202705) (lf 95666571690028) (lf 140752253812792) (lf 14027202705)) (node (lf 6936804533563976614036) (lf 98963563118636) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 113257214591054) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 1153022669206519822) (lf 2007157) (lf 2007157))) (node (node (lf 102265185853578) (lf 15033475168) (lf 102265185853578) (lf 102265185853578)) (node (lf 68723570810909) (lf 810743597954924590) (lf 68723570810909) (lf 68723570810909)) (node (lf 8265118743802991411352) (lf 9372081021903331885156) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 141304291885280) (lf 140748227002390) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 127005338443943) (lf 927843783054671900) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670172895966150788) (lf 954862083089530932) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 127558583844968) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 120957286219812) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 936849888300892216) (lf 1138823)) (node (lf 12416524455) (lf 14227767324) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 138550545711156) (lf 5973286983) (lf 5973286983)) (node (lf 131407277777095) (lf 1022424879364341808) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13624369291) (lf 3252619) (lf 7010591507102250238000) (lf 13624369291)) (node (lf 3288719405) (lf 963883580558852174) (lf 3288719405) (lf 3288719405)) (node (lf 12322920480632667160590) (lf 1144016568390123578) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584211023) (lf 6936768482219049484300) (lf 7584211023) (lf 7584211023))) (node (node (lf 83418980732527781374738436) (lf 98964972421172) (lf 990906279982137406) (lf 83418980732527781374738436)) (node (lf 12416614568) (lf 927853678659469356) (lf 12416614568) (lf 12416614568)) (node (lf 134705007206549) (lf 116555749474388) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114783959) (lf 792721505279934484) (lf 17114783959) (lf 17114783959))) (node (node (lf 12819112095) (lf 10603560988) (lf 12819112095) (lf 12819112095)) (node (lf 140200551866527) (lf 9371909855430677545006) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101255839) (lf 1022408384407977998) (lf 15101255839) (lf 15101255839)) (node (lf 3195149) (lf 1153025968278323222) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1220741) (lf 3342673) (lf 972885282389688388) (lf 1220741)) (node (lf 12550758539) (lf 139646433361948) (lf 12550758539) (lf 12550758539)) (node (lf 15638077641) (lf 113257214492726) (lf 15638077641) (lf 15638077641)) (node (lf 128108541542600) (lf 1022435875286089788) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9961593105863934074886) (lf 3506559) (lf 1153025970023153712) (lf 9961593105863934074886)) (node (lf 3959873587) (lf 1294426) (lf 3959873587) (lf 3959873587)) (node (lf 53331750412365) (lf 117661435084876) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129454063665) (lf 1153025967607234572) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 963857191877664902) (lf 102263507779642) (lf 140752253927494) (lf 963857191877664902)) (node (lf 103916399648923) (lf 14227767340) (lf 103916399648923) (lf 103916399648923)) (node (lf 16577667287) (lf 9371972927815693402198) (lf 16577667287) (lf 16577667287)) (node (lf 141304224719069) (lf 1153018271562596372) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 2617548835) (lf 116553870049308) (lf 2617548835) (lf 2617548835)) (node (lf 175925887434800) (lf 98963563135028) (lf 175925887434800) (lf 175925887434800)) (node (lf 23623114832) (lf 1022424877485293588) (lf 23623114832) (lf 23623114832)) (node (lf 3211543) (lf 6936768489915630878746) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598033) (lf 3490139) (lf 6789194542823244169252) (lf 598033)) (node (lf 26941189349391) (lf 95668115554350) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388921869) (lf 15033172022) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176133264657432618) (lf 124809335406672) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288473613) (lf 117658348478550) (lf 990895284463042616) (lf 3288473613)) (node (lf 101716973740197) (lf 954858784151683116) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008921229187940496) (lf 139651667968076) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007267) (lf 120957017636878) (lf 2007267) (lf 2007267))) (node (node (lf 12416458905) (lf 1026937272199315540) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860085) (lf 126451354222636) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332287348761) (lf 17046683738) (lf 53332287348761) (lf 53332287348761)) (node (lf 1720444884832075838) (lf 6936669408524805292054) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1026913085091496068) (lf 12080021532) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681079912863791333380) (lf 918833287546896436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345474209) (lf 124805711134758) (lf 141302345474209) (lf 141302345474209)) (node (lf 3260711) (lf 7969930273233320935450) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384601) (lf 3359083) (lf 1153049058962374692) (lf 1384601)) (node (lf 131403519221903) (lf 918836589168787514) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306960629957) (lf 927843785336537146) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194661) (lf 720658413146783756) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812111379) (lf 116557158711340) (lf 7674701321951836094524) (lf 1812111379)) (node (lf 9002857884217955877012) (lf 102258474139692) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610133) (lf 8412724217184495861838) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852564565) (lf 990896381156114446) (lf 7852564565) (lf 7852564565))) (node (node (lf 33537051025429) (lf 15301910628) (lf 33537051025429) (lf 33537051025429)) (node (lf 138551150198964) (lf 954858784151748654) (lf 138551150198964) (lf 138551150198964)) (node (lf 1008925627771322520) (lf 16912449648) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 17249059040) (lf 990883187553255446) (lf 17249059040) (lf 17249059040))) (node (node (lf 1035920284480454790) (lf 12482723868) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98530627489893313900199942) (lf 963869283820683316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076771388835266596) (lf 1022418281489170468) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359035) (lf 855775199403425830) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 548871) (lf 3522875) (lf 846773497706807344) (lf 548871)) (node (lf 3288670247) (lf 1008918473160097820) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 98963563429940) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108474179749) (lf 124809335046180) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1006739467) (lf 3375473) (lf 8560118003799113007142) (lf 1006739467)) (node (lf 131404458746023) (lf 102265185501242) (lf 131404458746023) (lf 131404458746023)) (node (lf 8117504253868195217548) (lf 963872582355566650) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693645) (lf 738678309214519308) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161191059) (lf 139646903238700) (lf 1153029269363392572) (lf 14161191059)) (node (lf 34638441930775) (lf 138546787041324) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311307530437) (lf 126457662455886) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980549813) (lf 1153035863346249742) (lf 16980549813) (lf 16980549813))) (node (node (lf 10478020865789331144716) (lf 917509) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228341815) (lf 1135002771930923054) (lf 4228341815) (lf 4228341815)) (node (lf 123709890928845) (lf 124805308317708) (lf 123709890928845) (lf 123709890928845)) (node (lf 3416479) (lf 990893083158052886) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 3211591) (lf 855787294031331388) (lf 1335435)) (node (lf 12416589993) (lf 737308) (lf 12416589993) (lf 12416589993)) (node (lf 5973352521) (lf 102260621656118) (lf 5973352521) (lf 5973352521)) (node (lf 135805189808295) (lf 140752723509296) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 80999653353768227677749252) (lf 3391869) (lf 1153022671488221232) (lf 80999653353768227677749252)) (node (lf 7583703085) (lf 116558836482132) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967751) (lf 7896134317226884448332) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735119) (lf 6936804511016068513804) (lf 8523735119) (lf 8523735119))) (node (node (lf 954846693886673028) (lf 12080685108) (lf 140752253861950) (lf 954846693886673028)) (node (lf 1531963) (lf 1144026463994478636) (lf 1531963) (lf 1531963)) (node (lf 9002984002601856041108) (lf 126458065109076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007707) (lf 120957017686036) (lf 1007707) (lf 1007707))) (node (node (lf 10671546511) (lf 116558836432924) (lf 10671546511) (lf 10671546511)) (node (lf 139650795946142) (lf 123156980039726) (lf 139650795946142) (lf 139650795946142)) (node (lf 14430101663) (lf 1022425976594284558) (lf 14430101663) (lf 14430101663)) (node (lf 3211535) (lf 140752253534230) (lf 3211535) (lf 3211535)))) (node (node (node (lf 319495) (lf 3408215) (lf 120959567921222) (lf 319495)) (node (lf 33538393350157) (lf 98966650126380) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107537483) (lf 116554273030198) (lf 6107537483) (lf 6107537483)) (node (lf 128108407095464) (lf 124809335259198) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 113811198697611) (lf 113258623778844) (lf 8560226095687728234544) (lf 113811198697611)) (node (lf 12550824083) (lf 1144037461258649696) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192721) (lf 1144026463994593356) (lf 62128917192721) (lf 62128917192721)) (node (lf 958563) (lf 1153049057351761932) (lf 958563) (lf 958563))) (node (node (lf 5972893719) (lf 1135009369739460666) (lf 1153049061915164752) (lf 5972893719)) (node (lf 9224227824150620029082) (lf 1144031961552699436) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14430134471) (lf 139652339056726) (lf 14430134471) (lf 14430134471)) (node (lf 139104664395965) (lf 7674692292762348781588) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12013854883) (lf 139646432804892) (lf 12013854883) (lf 12013854883)) (node (lf 97322144410151951708749891) (lf 7600896326860307644468) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101272273) (lf 124805308399638) (lf 15101272273) (lf 15101272273)) (node (lf 3244315) (lf 7010591495007622332442) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1187975) (lf 3440993) (lf 1153018272636338212) (lf 1187975)) (node (lf 34637770711055) (lf 98966650437684) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124496039062568972) (lf 139646433361974) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941675) (lf 140752723837016) (lf 1941675) (lf 1941675))) (node (node (lf 11879456911) (lf 1294469) (lf 990900782021263416) (lf 11879456911)) (node (lf 103916265447589) (lf 1144009971319816236) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839151171) (lf 9371900865823608832078) (lf 5839151171) (lf 5839151171)) (node (lf 2023603) (lf 1153012773601722382) (lf 2023603) (lf 2023603))) (node (node (lf 50029725442059) (lf 14362386518) (lf 50029725442059) (lf 50029725442059)) (node (lf 4094074909) (lf 17046683692) (lf 4094074909) (lf 4094074909)) (node (lf 12691792317210438467608) (lf 1144037459111051360) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141304358887615) (lf 828750302433181718) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 30239724216359) (lf 117653515976732) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377182403) (lf 7896134304032744914996) (lf 125908377182403) (lf 125908377182403)) (node (lf 9445746396616225063072) (lf 124807321747518) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3506477) (lf 140752253567002) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 286739) (lf 3440961) (lf 972874287273410608) (lf 286739)) (node (lf 3825541157) (lf 1144026463994478620) (lf 3825541157) (lf 3825541157)) (node (lf 8486430125394151096454) (lf 1008905280094470196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229092) (lf 936839988602601510) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10403029131) (lf 3506545) (lf 1153025969352065062) (lf 10403029131)) (node (lf 8781505959783715651750) (lf 954875281792467020) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898083468) (lf 102262098313274) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315497005) (lf 855771899526365196) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013756563) (lf 927837189810274350) (lf 1153035866433257532) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 954865381221548076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510599237829) (lf 138552290541646) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023543) (lf 720658413683654676) (lf 2023543) (lf 2023543))) (node (node (lf 105014166282395) (lf 138547391594608) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341879) (lf 927837186790375470) (lf 8523341879) (lf 8523341879)) (node (lf 1135030266232471756) (lf 1022420478901846028) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3383707) (lf 7305757412386998288406) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3375437) (lf 1044938478381236284) (lf 1597603)) (node (lf 3154485291) (lf 15033171996) (lf 3154485291) (lf 3154485291)) (node (lf 14027399367) (lf 1144016568389681206) (lf 14027399367) (lf 14027399367)) (node (lf 9076870067985174806694) (lf 124809335210040) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918813498284261508) (lf 3506557) (lf 7674692308155511570480) (lf 918813498284261508)) (node (lf 11879694480) (lf 1144030864188883028) (lf 11879694480) (lf 11879694480)) (node (lf 13893198023) (lf 113263388508236) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 1153022669072302092) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256632912558071889926) (lf 1135006070465789959) (lf 7969930296323065118788) (lf 10256632912558071889926)) (node (lf 94905178124558541550600218) (lf 1008919572671741996) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 48934106488855) (lf 139652204838996) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056379) (lf 7231862348601457147924) (lf 2056379) (lf 2056379))) (node (node (lf 88521290481808) (lf 138549069316124) (lf 88521290481808) (lf 88521290481808)) (node (lf 4228325425) (lf 138550143057966) (lf 4228325425) (lf 4228325425)) (node (lf 123159665295518) (lf 1044959917650018318) (lf 123159665295518) (lf 123159665295518)) (node (lf 3178773) (lf 846764701211131930) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1368199) (lf 3227993) (lf 140751448309840) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 116558836432940) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893214411) (lf 14362001462) (lf 13893214411) (lf 13893214411)) (node (lf 892971) (lf 1022435875822960708) (lf 892971) (lf 892971))) (node (node (lf 7600842263877932630150) (lf 10604306476) (lf 1044956071641022512) (lf 7600842263877932630150)) (node (lf 33538930286613) (lf 139648580960368) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709085573325) (lf 1026932872743518284) (lf 123709085573325) (lf 123709085573325)) (node (lf 974931) (lf 6936651389728249266190) (lf 974931) (lf 974931))) (node (node (lf 10268893333) (lf 1135019265209892940) (lf 10268893333) (lf 10268893333)) (node (lf 1548349) (lf 737324) (lf 1548349) (lf 1548349)) (node (lf 14430036119) (lf 15301640282) (lf 14430036119) (lf 14430036119)) (node (lf 9445872513900345000124) (lf 990896381558767636) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 55528894341157) (lf 95663551791132) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 837768494254080052) (lf 13624729795) (lf 13624729795)) (node (lf 15101206689) (lf 140752723296278) (lf 15101206689) (lf 15101206689)) (node (lf 3522845) (lf 7674692296060883664922) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1187973) (lf 3424613) (lf 8560118002699601379364) (lf 1187973)) (node (lf 105015240155307) (lf 102265185058870) (lf 105015240155307) (lf 105015240155307)) (node (lf 121509793849485) (lf 7600977394952135344186) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859787) (lf 140753059471464) (lf 1859787) (lf 1859787))) (node (node (lf 14026940557) (lf 139648581017726) (lf 990910677626060856) (lf 14026940557)) (node (lf 134702591025301) (lf 954862082686615596) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134467) (lf 117661569302606) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 6936804512115580141582) (lf 1859763) (lf 1859763))) (node (node (lf 102815008776331) (lf 1089626) (lf 102815008776331) (lf 102815008776331)) (node (lf 8389107741) (lf 7600869301964008489006) (lf 8389107741) (lf 8389107741)) (node (lf 119311441764505) (lf 1144039658134306916) (lf 119311441764505) (lf 119311441764505)) (node (lf 17114718399) (lf 972865490509299734) (lf 17114718399) (lf 17114718399))) (node (node (lf 88859811084653856798556166) (lf 138546787041308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7822338331541218279556) (lf 113261777895476) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892579) (lf 124809066578008) (lf 1892579) (lf 1892579)) (node (lf 3375413) (lf 846766900637040676) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 846777895753318456) (lf 1204357)) (node (lf 7046897705) (lf 13825064988) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 126455917625396) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1022420481317765168) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3424627) (lf 140752253665318) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 13691502668) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920481182758551622) (lf 123157785346106) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1957999) (lf 140748226920460) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 11678031918) (lf 1153049060572987452) (lf 46731190542357)) (node (lf 3825655849) (lf 102262098051116) (lf 3825655849) (lf 3825655849)) (node (lf 119311307415701) (lf 117661971955796) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798679) (lf 6789095454835348815892) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805829783) (lf 16912539772) (lf 10805829783) (lf 10805829783)) (node (lf 69823216672815) (lf 116559910174766) (lf 69823216672815) (lf 69823216672815)) (node (lf 1135030266232471756) (lf 1022399588314824718) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3260681) (lf 8560136009401529499670) (lf 3260681) (lf 3260681)))) (node (node (node (lf 303109) (lf 3457359) (lf 120959031050302) (lf 303109)) (node (lf 12550791339) (lf 15435874332) (lf 12550791339) (lf 12550791339)) (node (lf 14564270277) (lf 954876376337989686) (lf 14564270277) (lf 14564270277)) (node (lf 13282128667113555558440) (lf 1022424880169648188) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9961448974183116652550) (lf 3408255) (lf 1153024870511509552) (lf 9961448974183116652550)) (node (lf 3691421747) (lf 1144031963700510806) (lf 3691421747) (lf 3691421747)) (node (lf 16040714383) (lf 9371900864724097204300) (lf 16040714383) (lf 16040714383)) (node (lf 16040714415) (lf 990895281510252556) (lf 16040714415) (lf 16040714415))) (node (node (lf 711652314142883974) (lf 1105974) (lf 1153040265016705092) (lf 711652314142883974)) (node (lf 105016045559979) (lf 1144027563506122796) (lf 105016045559979) (lf 105016045559979)) (node (lf 12618104419007622332438) (lf 1144031961552732246) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1711436586065756220) (lf 6936768486617095995412) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1008894837821472912) (lf 102258474057756) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 175926021685304) (lf 954862082686631988) (lf 175926021685304) (lf 175926021685304)) (node (lf 1843297) (lf 1022407285298987028) (lf 1843297) (lf 1843297)) (node (lf 3293461) (lf 1044923084815794202) (lf 3293461) (lf 3293461)))) (node (node (node (lf 598023) (lf 3391835) (lf 17181671584) (lf 598023)) (node (lf 90673421238059478307602444) (lf 139648580960300) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893197963) (lf 737334) (lf 13893197963) (lf 13893197963)) (node (lf 811083) (lf 124809335324742) (lf 811083) (lf 811083))) (node (node (lf 1140973581) (lf 10604306486) (lf 7231970454783723536440) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 810743593928343596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 941365585509941392) (lf 13691125836) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 679987) (lf 846764700405825550) (lf 679987) (lf 679987))) (node (node (lf 10805780629) (lf 13825515598) (lf 10805780629) (lf 10805780629)) (node (lf 8389107771) (lf 125351842578476) (lf 8389107771) (lf 8389107771)) (node (lf 1777753) (lf 138546787516506) (lf 1777753) (lf 1777753)) (node (lf 1720444884832141422) (lf 1153035863748902932) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 125905424130211) (lf 837768490630152220) (lf 125905424130211) (lf 125905424130211)) (node (lf 1613893) (lf 7896125296833490157620) (lf 1613893) (lf 1613893)) (node (lf 123709890961569) (lf 124809334964250) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309861) (lf 990896381961420826) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253521) (lf 3539303) (lf 1153025969217847332) (lf 1253521)) (node (lf 131403519221927) (lf 1294390) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960662733) (lf 9371864826031473524794) (lf 130306960662733) (lf 130306960662733)) (node (lf 1663147) (lf 6051198665889813790732) (lf 1663147) (lf 1663147))) (node (node (lf 7674638256168252850316) (lf 98964972404780) (lf 1153049060304551992) (lf 7674638256168252850316)) (node (lf 9002857885867424759972) (lf 12080021548) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972369429) (lf 13825163342) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566565) (lf 7010609502809062080526) (lf 8389566565) (lf 8389566565))) (node (node (lf 102264984453258) (lf 15033171975) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570745373) (lf 9297969756748374245422) (lf 68723570745373) (lf 68723570745373)) (node (lf 1008925627905638552) (lf 15435956326) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 17249059068) (lf 6936714444521079078934) (lf 17249059068) (lf 17249059068))) (node (node (lf 127005338427555) (lf 954865381221548060) (lf 127005338427555) (lf 127005338427555)) (node (lf 8412670172896167501956) (lf 116560312827956) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731139018789) (lf 17181728928) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178809) (lf 1044925284241702948) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 972878685319921720) (lf 1204359)) (node (lf 15637749927) (lf 1144030862041055260) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 139650057355316) (lf 7047028807) (lf 7047028807)) (node (lf 135805324288199) (lf 936845486160740400) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7231952435987167510576) (lf 7453250302387237781643)) (node (lf 62125695688749) (lf 1008919576832639054) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858300615) (lf 138550948364346) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584210991) (lf 7010555458514021908492) (lf 7584210991) (lf 7584210991))) (node (node (lf 83418980840614172431630340) (lf 918833285130780677) (lf 8560226103384309628990) (lf 83418980840614172431630340)) (node (lf 12416614552) (lf 112156226453548) (lf 12416614552) (lf 12416614552)) (node (lf 134704470204565) (lf 14227816532) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781975) (lf 828750302298963988) (lf 16577781975) (lf 16577781975))) (node (node (lf 10671579287) (lf 98966650126364) (lf 10671579287) (lf 10671579287)) (node (lf 140200551768223) (lf 95665028546606) (lf 140200551768223) (lf 140200551768223)) (node (lf 17114603727) (lf 1022413881966198798) (lf 17114603727) (lf 17114603727)) (node (lf 3244301) (lf 1153029266813255702) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1351813) (lf 3424597) (lf 120959433703492) (lf 1351813)) (node (lf 837765199679471754) (lf 16912449564) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15638143177) (lf 13825065014) (lf 15638143177) (lf 15638143177)) (node (lf 128108541542568) (lf 124809335242812) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9961593105863866925062) (lf 3539327) (lf 990899681972748336) (lf 9961593105863866925062)) (node (lf 12550840499) (lf 139648580960346) (lf 12550840499) (lf 12550840499)) (node (lf 62127843434573) (lf 9298122895628379537484) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992464) (lf 7969930265536739541004) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 963857191810515078) (lf 102263641997370) (lf 990910679236673616) (lf 963857191810515078)) (node (lf 103916399583387) (lf 1144030862041055276) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384919) (lf 14362214486) (lf 14564384919) (lf 14564384919)) (node (lf 141304224719037) (lf 6936804515414115024916) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11208532131) (lf 6040158236) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 12080037940) (lf 1597507) (lf 1597507)) (node (lf 15101305049) (lf 124809334915092) (lf 15101305049) (lf 15101305049)) (node (lf 3227927) (lf 7010555466210603302938) (lf 3227927) (lf 3227927)))) (node (node (node (lf 335897) (lf 3539291) (lf 6936768495413189017636) (lf 335897)) (node (lf 34637904994343) (lf 95668115734574) (lf 34637904994343) (lf 34637904994343)) (node (lf 42336231399437) (lf 1144037459110920246) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958125) (lf 1044959922079203408) (lf 1958125) (lf 1958125))) (node (node (lf 5435957261) (lf 10604306522) (lf 1153024871048380472) (lf 5435957261)) (node (lf 101716973740181) (lf 963865983540641836) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 7896161339924160348238) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 140748226936846) (lf 2007251) (lf 2007251))) (node (node (lf 14563942553) (lf 116557158940756) (lf 14563942553) (lf 14563942553)) (node (lf 33539064438813) (lf 15435874348) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332287332425) (lf 1144052852273938522) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884496544902529086) (lf 990876590483390486) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8412526037914533249156) (lf 1144013269854748700) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 112162266251316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345441489) (lf 124806382223408) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309863) (lf 990906277566218266) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646745) (lf 3391851) (lf 6789194543922755797030) (lf 1646745)) (node (lf 105015105904807) (lf 927843788423544890) (lf 105015105904807) (lf 105015105904807)) (node (lf 121509793800333) (lf 113262180548666) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389533805) (lf 6936651388628737638412) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812127763) (lf 125353251864620) (lf 7969849227131725791292) (lf 1812127763)) (node (lf 9002857885867424645268) (lf 112155286749228) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308436063486623812) (lf 123159127523406) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852564533) (lf 1153025967741452302) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537051025421) (lf 15301640199) (lf 33537051025421) (lf 33537051025421)) (node (lf 16912982202) (lf 963865983540707374) (lf 16912982202) (lf 16912982202)) (node (lf 1558312547387064394) (lf 17046683760) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 17249042656) (lf 1153012774138593302) (lf 17249042656) (lf 17249042656))) (node (node (lf 1035923583082487942) (lf 1135009369000722460) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217785703672605851654) (lf 117659824472116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132933) (lf 1022420480512458788) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391803) (lf 972868789715271718) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p33470 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x225c36c484f913a213a3d2c8a10f491e76451879ca53703c4041529981e6020a94bc79d11461ef294ac7d10f254a469488794a527213c948c89d10754a3e165831aa51b1cbc1bf528b80960a5a3e9c7a9113a1f4a42ed15b07691d7e0b0808282eb1c4c272858110ba21b440288bd065e19543af417382ea00940b95289828a0534299452ba2ba1be432687328a47148c36f852aa50f01fc26d52858d1a0db439c5283858e0b1422852298e5a1ad49144807900e205c42f52818e5a1c6c3568770a30316f442ad18110a91d76393838b0eb9495692a87709093227c424527fa26617dc83c51918e5205a48c8527d902e201a43ac88d10e94786394839323c109ae14e826a916722cc3fe87598e4a1d64368832aa4f721942dd5279a30a229293bc729070e478293ac5b70efd49ce07a84dd24e30204159526f90c616f2936c191036549ae34191f4a4d322a443251e98bd647a2350c7110d421d5a905c0e7019921ae435920aa4cf4534932c2270649498e05283d908cd49861b6829d0771497e21c8082a4bb13942bf47978f2e019292dc2250c891fee43087faa4b3188c321478f8f1e1f8292bc8570ead49563738344a4a71a6c3ab488191021972928c7230e261d6a3c3c787114d478e25f86c290af1c9c45988b70f1e1e1c452885723c6193439c51fb8e4e111c34591faa49f08dc33c524d87da1212910c72710d64884905524b8dc21bc4292522190aa1d5c3c786c52441492618883bca48f22d442a520b8e4e160c2c0865324154916392875ca48701ec920c07f036148fe43285bca47b1a9c3ae51778e5e45da91dc8a71152203291cc7150eb521ae39188b3116e1e3c3c388a510ae48e23c5c78b10d548e62c185810c9a1b2439952378d3648d638a87568aef1c1429245738ab214ca276c57300fe15da157c4eb09da00c2155c2af00f20aaa919c8550f1e221c36152318d521c9438a83970eb1115622b8455006148be39287110d421d62916c2290c85186e2f5861aa45717bc357840b0e3e18ba914c39b0ee1489e10f82190c1d48962f785f303f521f63c7887d0cb91f9e41a886d0fcd488e3c5885ca4432294399521f8d16487639292190e66486e452878f10aa22cc8b9521988921a9c39286c50d921d5c26c857ea42f22a442b445188a6114401852158eae136626c8856a42700b40b852118de6483e04e83d3022200c2906c2a70d81482e3678756a41317c42f98030a40f1c4c3ab4833911a20ca902c58b0d2a1d42901c683097e110c0528464a4031b048ffc8a7115222228fed159110d47ee45b878710ae22cc3c788a50e661b242bf51f98d3647de3928758a3eb0a9c36151f3914a1e3c4598756a3e3032411b8399052547be11b82928fdb4764459478d8f1a1fb2187c3b1061d47b61198268a3d708bc14f8268a3d30fec30d51e789761b0a8f2c65d10b6223444051e38e4e15fc3648736a3c30af4195449b8c9e196c361825d0935477e334865f23bd1d5e3928756a3bf1c0c30751dd8afe119442a88b5105d476e42a91d9916a22923f5c88d0fd5475e3f5888d117547560fc86b103f91e5e4428796a3a70f2420742ff807e08640df81de85eb0bd437082fea3a303c40dc51cf820e041437951cd857e0d128e5c5390a7a1bca822d043208a106c82551c98222141c2795043883a109c82151c7807a056404151c58c4610cc8d551c3837e07740ed91c18e160be28dfc1bf03b946f617c82f50e16089432151bb85f21c3430183f2a37301441e7844f081946de6f5841b1bd946d625783cf081945462579150a3671abc8d8c44f0cf146ae02791aaa35f040c09251ad8206056409251ab83fa00bc20851a98a9a151c37951a782ba06ba8d2c42f094a136a8d1c769074a0e9c1a186b10521468602884330105467e82c86bd209d46762f7872d0e361bca8cdc0eb035d02b601d80ac8fa3228c3e85195809e46528ccc219009e06fc0fe519781d603c474d519583fa00640414001801a0014000806507fa1e44412c8a110491cee3c788a50e75464e39187fd100a1e3c3c588a510ba16042c186c90c9a1cea8c8c3310dae16128c7c1cf06e209528c6c72b0d221c0c3a64801887a020a3c4c7890e7622943c787fd11260cac32c86d88f13192c32786d9065617f644b889f100109561ec86fd014a17a42fe886f0f121f8c41882550cb6119a8c5c0770ae946261fc918789c215642985185916a1ff28c1d16d0b71460645a886289b31e1c45b44d389a601ec26c517fa1f23ac423090fca2fb12f42de5155853a45523ffc7250ffe20143c3878b116e21743ab86530b0509563478254a2f70c4c1db5179857e0bf2306c5ed0c1945de1a383490dc2199c3a951758f7e22743d451738e4a1a9c22487570d9e15fa8b8c1191e5945be45f83b9102b1e3440a516da2b2218a8b5c7390c9e0caa8b4c5ed07da18528b3c6fb0d1a0dcc39a515f865a1b2c8af5165916e458e45487fe84ab029412a516185720caa8afc32f0c9e1cd243fc72510aa215c3c78787114a22dc39986490ead0c7e39286a9045e1d6432e88b7115221fa18ec31f00fa0c728aec72709c615fa8adc80b22b322d445951578e0a1d4a8aac36b0771454e1b581b5814a06120d9c1b300ee06d28a8c3cf0829453e22183fb092d453603b807d056518fe1a98355138518f631e80810c7d) (ReplayFast.packedGroup 6 0x1c0c3a55317a0a641242978f7487d71a4c1f5860ca62b08dc14b52f58d224bd2989c09501954c461158640a61f1564295927aa61b1e4c3ef81eca6170a4c14a823503f94c261058794a60f08dc1a253058cc21bca981c09501a54c068e78124a5ff22dc90b915ca5fb476c39a52fb87b244e2295d2170f0e14aa3c1c7830f4d4be609992f78f761e1297ac7030c194936349924ca5e71a543a552f1812a033242ac8550b754bbe3458732a5db1a4c38483ed0c194bae8ed8736913712f444d52e9a3b61cca973c0e901a14b9641b885aa5c71a543a652e18d2a16343a552d981e606c294fc53b0af54a16272925d888e15fa92ac58d07e548e6224857ea3d7042409b51dd81ca020a8ecc2290c8947264248530a387039c06851bb845e21828d1c3c908211e063c08784a2bb111c8ae5191834a468a24dc6ab093545ae39391dca2c301048dd515f8e461e228a7c72322d522d602592d89147111c8c841758e5205d2295c7230a55228601f91c2913f1c8c8af489d8e5a495212ac68f04a9226e351914e91331ca48b04893808a4a7a446c72523b1222e393925c910b1c8c942488382a60c6a440c69f23d521ee392923890f314e48e4486d81da0aca197c729065d17e62f485f8823700d408d41d3806e074a0eac03703a9074601b81d087bb00e41ee43db80720f6a1efc03907bd02ae01980aa814f00cc05340a9806602a2099c045026504c60228130825f0114097411f806a047a05bc043016d02ee02180ba817f010c05f40bd808602f20f7c04703dd07c602381f083db011c0f643e180720f820f9c04703e5047601a811c87ff01241ff4401809210021fec04907f9100e02484028eb71c943ad4799916a1e62422c8b51089004e44280129043221441047dd910a1f723eac8850fa91e8644287a09057221443c47ab910a1eaa414c8851055207e44e881e8fb722743ed47bf913a1efa3d9c89d0f65205e44e88288feb205c3fa47e9902e1fa23e7c8170f9d212e436884a908721b4421483590da20d23e6c86d0f9921864468880907f223444543c7913e0f1a3f8c89f0fe1208e44f883e9013202441148539012214a41ec809107920b6404882c903b218443d47df90c21f7a3ebc8610fad1e0e45187829033228c40e478191421e023ecc8a10fb11b6644d86d88f37226436c479991261b6232ec8830cb90f1e40c83c680cb1e6c03247938f3201923c8c79300c91e163c8806480271e1400947838f06004a91ec72524790cae394832a86671ca4199432d8e520cb2198c72906611cce39187328e731c8c39c45838e4e160a2bfc7270afd160639385808b0b1c9c2c245fb8bd217ea8c7c68f231d4b2602892c8a58f012c963520b8096482a8eac04f23a94b7e07680aca2af1cac8ab52278bda489a8e9c05123a547c635b91f0a40b1cac90252dd8d4e481a8e6c72f239945460289150a36b01448da51bf843246fa8d6c03d2359471610f91c4a35f00f48d752db811e02b20fcc04f03f107ee02781fa83fb013c0fe4201809e0802208c051082110560288414881f0144207440d80a21032209c05108251dc6396877083ff013c0ff41dd807e07721a6c72f06991d3e395874e816300ec05841cb8be6072a1eac5f107a904a601e8128824f00f40934125807a0492067c04b019d034e02580d28c5f17bc3174139809a04e209dc04d027504fe026813e827b013409e40d180960342065c04b0195033602580cc815f00ec05740b3807602ca09bc04d026d04ae01e812a8c1f17b430746138bda184a316c5ef0c5918ae2f7862a8c5317bc31441db807e076a0f1c03f03c5077e01f81de83c300fc0f043f180820fc21f7c04107dd0fd602083f487e701041f943f780820fda1a2c72f06890d1e397834686931cbc1a4434b8e5e0d2a8b3c72322cd18462f686108c2b17b430a47538e561d4a3a8c72b0ea11d36395874c8e971cac3a544a38096128a912c04f24491e063c08012a5b3032c04b92d7813219e296ac06502361ec43c952d3975e0a8c6be52d1882217c41e886f2a59f1bcc08992cc89e319c411e823b0de613be27784f100614b36338866f013e4822965d08121360c247c044a381d2128c96352c9893e0f3c20752c781320332962c04b009e0a42961c689039e093a960ceff04c2423a95fc4e90a4d4af60af81b8a4d3058418d48b3803a007c0b8473b8e461cea453d269114d1ff639188b28f1f1e3c3fe52bb8dee1a1439ac7230e693c669568f188fcb22343f252b9a0e63d3416890dea56f11248ae52b582f637428add15b076d4ace11992768e6f1c8c39b516184664582958cf2b02f63a5a957cf2b1d2e05ec7dc51d989ca1602459c73523b222ca41bc88d106d4ab6746817b1f5d1cee39d87fc90e3073c43847e3839e1f8a164c2c90de521c634485e90dfe0d9415b83130bf60b5c438888d0fe521be118835324ed1f8e37f85e90d120a7411783650bf6093c437889f0fc54a9e14e92a68bfb17f436c52a1a5420192955d18510154aa601e80410a4e155c2dc52a7845e09a2952c88d10e102e602180b88f2b22743ca8064899b1334948d29100c94a56032929503a14a8e437889f11551eee45087ba915321d442d48959152225436c4951892614bc4a8484d909a1ec645187b0a5431e743c9529f81f604c294ec36715f30dac57c4897913e)) (q (ReplayFast.packedGroup 6 0x53560af92d8a9a745648fb54d186c61ce21aec6fb06ba1cd2a67d1fd0ead53361f68528a9970d5c39c53a38e5e4e8aa64c6f90e65531e8e794b4a7cf104420691b927cd531609d94c3821a042c37940e3811a038c05654c1905a1eb240bc0db01521e7c40b849307f952fea578784a97b13ec07d811e891f197c3358488890f123c3328486a977120c2378678a9730b1411d834aa96f10641e0811d28fe0f6aa5ac157024d07be30c81eea967054ca58c21d064146c61f983ef0d2646c2a57c7bb025d52b601980df0f0911ce2ff847307e152ae30f8541082152a633386770915529e015802702ed52960ae80e524bd528e3858614a94313ec1e083daa93f17740d9549d872230be1c4838d185d1e8e1ed88090f45524ea498644a93703d426e549988f21372a4bc0ef09b55256040949380fa15eaa48c46d09b94f2e03e93ca801f04bc00781eca88b022ca229410a91f05740dc548d8866104aa45c6db0dca1492a44c15f28fa521e03d81b8a90b197c335848aa9072cf42ac8b44a90316dc0dc547f90121ee2a3ec15f0af551ee03f81b8a8f3461440583b6a8ef10fc322547582c20c8aa39c7bb112551c6040807909b551be07882b100fa06e2a36c0eb257951ae289857ca40319fc9005469883e1e52a33c0810561519633f86fb06d21cd223dc83f102111b6236847b0cf1518e1078037008a05143cb5461829603ec29781328a2b141c28a86f2a8b7050c07d811d28b602e2a2fc10f011e0cf40bb545d85860c82a2dc7b30f51516630383f2a8af043c379545581f60472268c40d09a215eaa29c2e502490bce112802b239e0bcca28c60503bd513e10c81f8a89b145c093544b8c3e190aa24c103024d511e07e817b02395116a1b80aaa88712942a7840ca883023c057543f8c06191aa1ec09b02e150ee18481bd03e150e604380b9015250de3ce87a6a86b021c05d54338a26049aa18c4db285f01dc2bd542d8c0614541f9542b811a038c0664759a2b246143ac5429901a202c8b191590eb1509e394942510c2200c45d8758a84b1b3436a9423a3ee50868b2832aa83f08840ef5201a4021ccaa0ec22303b9506e3d487bf0261497e020925ea833181c1fb52a38e4e1c946ae45f9a54617e2a0bc6d10655505606c900ca82705641748324a823022c05c540f81b63b52a06c035007200dc797540b82b20bf2a04c793103a18e29ffc07927fd501e03c8077064950160a98322a807500c5b283571631500e1b68353193d500660f87011a5d4ffe03b8322a34710b48d153fd837a07426e0cdc105a638224dbc35106ca0d9c4db53fb84f2039c15453f9805202b29fbd12521e20ebc866516da2da16f29fac2bf26a30d2c9a883468f031a3439c41e983d21e029f9c15b02554fc66958cdb183635bc8c78b628fdb1fb439c4189814a06229f7c5590232138428051dda3ba0a4a9f6c0eb016504f60a8813ca7d7039406853e98f621ef29f3c6af0cf14f960478170a7c702540b853e181c602ca9efc6a923ed4f763838379057e1d34333834aa7b71c0418982b727b3046416c53d7a77e330a65dc4bd19754f561688e8a908b15644228572a7a708443cb53d1873608dc91486e706994f3e1a383490dce19b43b853cd86aa0dac58b53cb80ee0ac29e4c23706994f0e3cb93c28f97491c3e553c7853a4052982d3050e994f1608884f3005205c29bbc39b26ed4f0e428856490cf219c2dd53c19a7e156469453bf8d161ce29d4c36f27514ef60848138908b16ec4228862a7771b3c329857ea77331f425e8c72a76f1c3437953b580ee049a9d9c0a508cd4ec6357871f081618a237fc43f0c8d17ee0e786ff0bf54ebe32d8332a75b0d7444c53ab8d5249129d4c6f90e6d4dee383874ca6f34de49bd874ca74f1a143468b56a74b138c2c04bdd97ba12f45f653a3857e13c48e6517b86d245ea9d0c33d0de54e7e26c8582a73b1ccc3f6875aa70f0d8c0b49386a73713c41a553998e1618329cbc6570afd05d61b1816902e94c7637d931ca72b053c09b5393857e0d1a8ddc6ab23754e4611e8348a71f0dd437d8736a71b1e64452538b810201f42be457389c215ca9c4c2bd06594e1e8c9832ca70b055409e538381d612229c0c44f0b5d4dfe03c807d03614df6318860ea6f7197c333889ca6f31b6c37087710cda0d129bbc6b5046e22729bac07b036d4dce2748524a6e3476c2c1536f8e1a0be29b6c15d06454dae1f18520a6d30dbc39c536780ee13729b2c2bf05f14d8e19c8172a6c3054409b535f8f621e429aec0770af94d6e1bc8752a6b30d4c118832ea6af1adc33c53558e2615643ad916d0b754d4e15f86f2a6a308dc1d35291a522132a9a7d223117a1d6a9a6c8b70f0e1cca9a5c6850dee1cca9a4c09701a54d1e11d823d055d4d1604880ac8a57138c2955343879a0fba8f9c68d06da1cd243fc87f0afe193432991f30e654cfe38088968a571be4295887f0afe22dc99f5341a2b215fc99fc6530ead4cf6874852f1f114cee3f68734a6731ac431453378386076a99ac3c9081921064198840a667162c97953318d5a1c6c218843f0c514cbe356871b0c5e18a4996c21f0c8d4cae342921ca65313a429040c184720304149532787e21482992d04f2092124c76f5323843e07e2990c2df02494c7e90b857ea63b0dd439a531b87b6202403253198d22) (ReplayFast.packedGroup 6 0xec0758082ab4703d415955a18876177c26e559f88320f041fe83db1032209a44cc3510712226242ec39f03f11d661c582310eb109f638a838f062621748fb427184e209f433c559d882e01ec40d94a108b602ba9dec19f2779566e2978130ab3303f4168811aa50f0914055425780ee4a1a126c24d0c9e095a3ebc5c5036107460de87df0fae074414e81ecab2f00bc0ef53d3806e051c022842b27a54b1e25892c6a867056ca195595896a10328c5c07b2315564e0af937528f9564610281bd03a9563e25a92f0ab1b4fa408e558b80ee01ec2bc5589812e09c40675587885a12d499a558585de0c92400c0f51001560e13a81fb004e033aac0c03908461e5aabfc43508e2146c1f7557d811602daabdc095241155e602580671bfb0a5c1584db995160e1c53d4a6f87160e3c5374db79b6e37f471482d31b7155de35e8decaaeb050cab9c0fb025d558641f885a99ab18cc66a4c138bda304aa35d5611ca6108472f541f8f2e1ed408e5255a8e61e12724c5ed0be6507a708c15b28d5376603f948696f749541f843298dde19c41a28e411c4639247088dd904be0c141948b7aaae3053c0808126aadf3184631863318c955b6078954582ae06e26ddc19b052d305eaa28c169b6f55b46dd82cd1b6d55b616782d11bfd55ae2ee81572ad303ac0dc55679bc2378c1d88ddeaacb11e4057540b863a502c1915563807200dc7005561885210947265295837a4a52aafc51b08fe0fd2aaec01d00ce02ba771c2eb1dc5556e0ac9559844e0c8aaabc2fd063954a62189528aaab52cc737555180fe5542aa9ce5d0d7a3882aa8c0810649553e0a8954d832a06baaa5ca1d1a3e05a4640554982ae04aa693cd250c66349aaa3c103025155163198c18aa87035c3cb48c1829e2302aa0c5ed0bde08ac321807f06493b8e2f685f31dc51fbe8c287eeaa7f0094057553d8bee37a2a9dc8210f8154e637186ed0bde17c42aa84a5081d54de21f8642aa6b17b42f7863caa671da43be55319caa13ec733552f89ca1602a96c5ed0be2143c1f94a358c321af451a552b903a1e4aa94c5ef0be214ec208552788e210d41f8552198120c4c62b4db3807a36caa59c5ed0bde52665188a390c6628daa18c5ab0b5210eca1852ab82b204aa94dc43501de11d426e5259916e46ae8b1832ca33307f41474f0381de5262771c22303bd3b2e6f08ddb05a236d26d9c103011e48224bfc5ed0bde01fc03e864092ef01e40dc49698a264fca4b1c4490b0524a607a84da90571c0c3a94405870e21bc95583b885ff10cc4b14053808a014c768413f8cbe199c1494057883a0f0427d840100ab1594414885080a70bfc2fa80471dce36c46d980491e0625dc313813f2986188c786861700ae015431b882b10a2014c4b4813a85ff10140238ee729663bd46d88db300923c0c4bb8627027e530c17f8ee31252548416881251d9504fe0248f03008e3b9c4bb86231e1a101409f870929660bfc77a897f1dc525de0238ee700923c0c6d98db112ee07f401581c72332152c8d5813aa333012478180471dce25dc8cc8ee3080a04fc38494b31dea25fc78684330c8525fe384897f1e0224a428f82d11d9525de0238ee723323b8c0238ee7043a3bd403e840512520b4476588c182020492202c0491e06153c4b48405027e1c340238ee700923c0c6d98db1118125a60a88ede80a704fc27a80491e06014c02b852d0a8615947844405827e020403f807b0e1a10124b1c21f24b1182e1e483f2827f0124781854f027d154e4108850827f0124781929b1e1204fc03f842d02763c0408095271d9504fe94d8f0900923c0c2a9813b027e053c765896312d213ec2ac8f0112ee168499a45538aa600b40808ecb0c161c2c1f98f012a4f13ec4b1460b8aa6011c77394b31dea258c49484fb05a23c04771860b07e54a6e0248f0302aa10c42bc48c1827600b4a618627082110160238ee700923c0c6d98db1080a07f401581c70a9604ea202c0471dce0124781804d1b6636c431394c30276230420280828aa73b7c0a880471dce0124781804d1b6636c4a938627298604ec09b8405032a3bfc2a9936d1dea0ebc77688c12535549e0238ee700923c0c6d98db12a4e00b4015810b03fa152c0408410aa4f05440238ee700923c0c6d98db1027604dc2a58195038e3bfc0fe85538436087477683af1de9152e2a585530de525fe2fb897ea35701fc03e91aaaa4b08740fe55238202053c09d5521829e054c76582d11de9547e0df81daa5c31c14970551d858a08ec1a2551b82ae0492991c62f264618a2a8cc615044a18325c5c4c509822e2aa8bc15b235d4e0e0799382aa2b03ac245551381e24af2a88c4e50b09543e0ae8324aa1b1c548fb550b834a16caa84c5ef0e3e4edaa83c52708fe1492a82c37926f54ede27493b6aa07161491188bd25b95406272871310fd53fe1899024a9fb1ccc8ed9238a3ff47cc8ff920ca9f700ac0fc54f9a01a40cc1d7901ca9ef16348ab51b38bde46caa7ad27d117e47da8b4c70922d153ce8ac887aa9e347dc32a832aa9df0a9c12754ed822213caa75c71f0c514836341920ca9d321f43f054e78d360e2ca1354e5871608c4a1154e3a472538691188af0e71223e95583b4906b20d444754df854e0ed2a6ec2310655536e15f917905ee056409354d98cfe4da2a6bc4e90af5))) (q (q (ReplayFast.packedGroup 6 0x94af7544b804a05ecaf78e9c91e3007c0848fbd02f6401c74e81512b49134603d8417086610f421f8439215a42bc85890ab02960bcc2688f8085e710fc858814b086642b420b80f90f720bca268c03500ae00940848fbd02f63a7407180af1dd2116ca9d405f9e6e00d402b8025003e017c7c081091f7a13448038151289652dc478817b1d3a42ccad280eb01c602bc23c95f908663ba422d90af215642b4a9dc0db2b8552de0a8802d09ea516485584fb216242cc21f945d8bae15f2478cf3700be3e04a258605200e0544268805701f2009400f801711e2507c85580d50106468421e90ad215e52dc06f845b2bd5512e70b8e1b02960524858909b2bd2497e2a295fc8c0b00ac30248f180be3e04803815109a23cdc02b80f9003e385c70d944b24be42b406a8049283d22864788e9c8c0b012402390ad2c0e4202268c05f1f0200b470b8e1b082e2284856944b2156108c21090b1215e05542a184d12b99017e0168e171c36017c856944b2156181421184212162571485751c182be03ccae6460580be42b4219802b005a1814a55945d00ee54ec0ed81dd05864702a9dc025003e005c0158e171c3657f427782dd0641517600b96112341181601590b10c0a076a8dec0772b4a03cc74e8461215d18168de86051e6e386c70b805f215a512c8558143008a00d402b801705960b0ca5e82f90f6a51743cb51bd9c36385c02f90ad289642ac2198f3702860114096803500ae03e401581df05960b0ca5e87af0f6a1eec3cb953b237a188c965812eaa77005ca2ec0d52c164682a25c433004a007c00b802b005a516430382af03be0b0c386944b0de5017e79b8143008a00d402b80f9004a007c00b802b005a228402f90b1103642ac21c94590c0e56dc27a82af03be0b2c386811f0a4a541c3da84711d3a1e5c8b0c0df215d206e0a180f900560f0427d8809297a0b2c0ef85f507be1ee440d480981f21ebc3dcc7bb2b35017e450805f1e6e10fc3dc90ab22c2191c2fa83c102860114096803500ae00ac3c28065104a20241ee83df08b613d4a2e953b03fa0c8c965553b887e185c200852d0af1517621f812d00ee058484d92cb060e07f40fc90a90c2e0a141ff8ee90922124c26b90ae9143107420c90b10f7242aa02fcf370286011401a805700be42c421f87b921560f04a2e916100ca202445085f507be13d485985bf09d9458600f801722c1517621f804500ae03e400f80170a5a04cc3e0879722c30354b08808291433cdc02f86ff21611ee621f802b005a516430381df058651748b0405f828603e4015802d28c21ef43d8805f2156516430384f503be0c56165811e80bf51843de87b10286017ca5e85f50596077a179c143008a015c012843d087242bc85594ad2b3a3a7202bc02b0406018c4508f812c0a426c107821720be42d402b8433087e10e485690b121560bcc79b87b905960c540ef85f500bd0bceb02909b042e42d4107905f04124204101802b1c2e386c1794057ac0a426c10b90b5041e417c1049081040600ac70b8e1b00ae0bceb0082f280af581484d82092102080c015805703f94dbe8ba812e80bf13ec1e094612a760f7a02bc02d2c0a426c107905f042e42d49b7945921563cdc104908111423e0402f86170c4642b4ae880572161574601696052136083c82f8217216a4dbca2c90ab0412420431190ad0782185cae885792c23057c80355d191423e04031805f01f214b4200882d0f8a04c2a28c15f2b494dbeb02945105864dbaa28c01f002e00ac01282af2c0a426c10b90b5041e417c10490810406077ca2886070a4e07f4ae896052136083c82f8217216a181c85585f509ea082484080630c2e188c85683c107be206c41284010a5a51f4803545d887200b470d81612bfa50b4934945d05fa542430386428f730f04031805f0f7252f427d85f50f6a20841ef560f8c2e07f2b06d0812c0318840fe47b98a5e018c02f94bd09f61ebc3da87b9104a208442996010ac5015e2978056ac1705748035609804a02b2b03c62303f95816101936d200d580e0fc9080ac03018c10183c107fa10041ed8617097a190c21e90aeabbb05ecaee55ff88720fcaafec161087e57eeae8857aabf305ec74e80eb2bef11fc05755f1abea3a72450c8a12be14a6600f8017086a4a62afac45b2be703ac05748a184060824840820f20be0c44080810b114157c684d815304060c8aaf7c0eb015957b622d84612bd702bc74e55e9821a00aca6182dd28a1579e0fe9080abcb13d427d83ef2155578e1e4842d07dd578621b8574abbf037c23080a8abbb022405455db88360ff2aecc22b0105575e0af80e5036d575623090b30a1e42aaac6c7fb0f8555ce0a1958d2ae5574e04380d7017157462e490b691e3038c77448ef91e223bc04155cf8bc642daa19c103286551a60249468ab9b005c00f8082ab97005400e808285db473c09342dd85da0b7437955c980ee01ec2bd84e90af9571e44a88730c35571621d84a50a761032ae1c04907824c6aae0c43d0bb21372adfc6af0c5556f60888176ab770ba48d655b98122024c33c55b78c0e0fc2a2cc43928b156d613380b6ab670864a8f55b1892602e2ad7c261016d507e01a941eab5b00d40a58427283d4c4e1e0861907fd06860d09312a89b040ca2655ab810e118405555a98b12569e382874eab4b) (ReplayFast.packedGroup 6 0x1ea44128493286a100c12c86192c05139e02f90b1002242d4215810b1e6e206c404905f2a1e52f2190c321215e10d485985db08e21372222c475015d0c8600890b500be42c408583211e6d0f8674e83ddabee42ca190c0450856015c01290b32bee3a74a3994ac84973e04012824b00f610bc21690af215657b417f805f21623cdc27d8045002242d4215810b006a015c01587970f221ed440c94bd03bf0f8416585f50bee077c82f42ff81be036c450424ba00e092c2968f81002242d402f90b10856042c79b80f9004a04c43e288530aca159c27d85b7215642ccafc82fe84973e04190824a878f17140d94321805a011400890b500be42c4215810b1e6e00d402b87c10f2e0b7620684a52b2a42bc06d8ee8849700b4208840d09223e040228011216a017c858842b02163cdc01a805701f200ac09784a52b2a42bc77480db0f0a1e94a0880bd1f7a09640fc9081061a42a48c890b680bf017c80341f181de559202fc10b002242d479b803500ae007c00b815f05e642bc214805f1f0201140f890ad0b96092c16e95a501063a7406a80e5295a3ba43d2849328220bfe9368fbc85bb057c9ba424b8322066c7de8ee901b6022c24994690f5202e20f8c43102be14ec2e5857a80bf057c02f90ad0862150cae7857a80bf04247de8011216a0bcc857842902be042c79b803500ae03e400f8017005a012402f90ab086e23c4ad280831d3a03540449469021b507c3cf84f50152116c1f7405f809204247de8429006a015c02f8e9d02f6022406f92a12bbd017e0848fbd006a015c01280eb00be038c77480db28d21ea4a08410b802242d479b802b028201840a1814b0292401c7c090b1213604240868fbd03e23a740bd8089021642ac16e90ad0782092c85782f38876470216ec4310889042e085802d1c2e386c21b82dd298614541f9870b06410b762a295fa8497385c70d84612bbe1e7c40f83dd07b617d42fb84f520be42cc0ef85d705ba151427641f19e6e050c7c0814b2162401c0308141002242d4012801f005603acad28431086e10ec85690ab215e0f0402f95f503e2209c40c83dd0bea17dc0ee905e83e30f0498983ff2c1e420202fc49109263ba40d380cc80233cdc00f805f0022052c0f8401180be007c00881f1a1624ff48034117823652bc3d7401180be181408b8f3700ae03e400b802d049604743d787b50fb2208417983c708b6512c855842329420f841ed90ad0bea004421991a105fe190c840861703e2401c268c15102ba4b2a1e3cf37022e181402f802d049654fc179c05701f2035407795ad215d092e27a84fb215642cc21c847f07dd017e79b81170c0a3a74179805f078e42c40a5854b01f204743da805709ce1344ae690b10296037c06b9007215e092c774454b80ae03e420b843d22c2507a273c0f9029604743da860500ae0354268d581287e42aa1e3c60500ae03e400f8017005a10fca1690ab078e3e040a19611010603543e8941e878f10fc302805701f2007c00b8155010603541e3941f083242b4222c5432bf50f1e0848fbd0112005c21f801f02aa020c0308149200e426c8e091bd01ca57f48578ee90a5a150c85683c1102d017e79b8e171c36017c0a1814b02923e04858909b24be530a02fce9d05e6045c79b80f9003e005c08e805f01aa037c06b9007215e3ba421e91c1010642c4125c151078e092c85643c790123e02125c0250952066c066405f9d3a0bcc08b80f91e6e04743da87a10f5e1eec302805f20be00d402b8025003e005c015802d1c2a385c70d941f082e134422d94a52b5a108c20e90af215642b41f782af0a96530c3798f81021e3ef4b0380892102029c0de824b002611142318831078e139c098454b9c2e386c373861f0822103c2a5849109523e04774808728b5529679b805f20be045c74e82f309a2116c30280f900ae507c20b802d2162529485583ef0a1e42caa52c4170fa3108485791c1200d134630280f900ae507c20b811d0f6a1f543d0801f002e00b470b8e1b0152002c04480871f7a3ba40848111021e3e0437984d1216252ac856841b215e03a4041816121360b440ea85f50c8d134607c8057283e105c08e802d2b5a202485790ad0952187c20742f38c0a045c02f905f1e6e00d402b80f9003e00b427a82f32162052c27d90ab216610e41f7845b08e242bc06f84270f2e1e443da879d023602a4168808721363ba4a52900685e713d4859843f2b22401a08bc05f20be3cdc26884f5022e046480394b71d3a05ec7de90b3021204440878f8105e61f4485895918bae54ee0af857c8fa30bcc02284f5006a015c015802d1c2e386c27d95e5215611c41f990af0bea180c06f84270de61e443e895912c1952de012801f01d602bc9fe90b109f642aca25c47f21654ff621f945089a313448034541863a426a268cf3709a223c47c0814300be417c01a80571c2e386ca258fbd0222043ca5b8e9d21664ff4ae680d501e642bca9d90b10bae15f42bd85112baa143c37990ab0a821084ae190acaa7703cc85780d50286011401a805701f2109c3cb87b5023e543e16582d12a1e426a9fecf3700be13444788f81296e3a748598143008a417c01a805701f200ac0af815d2162426c17a82d1023e1ed43ea953b27fa42044049607215954ee02b80a3014a1e5cac08427215642bc2388bdea96f)) (q (ReplayFast.packedGroup 6 0x47aa34cc0e525e118e607592da8acf02b4243454b839e417a27ec0fb2ae5015e0a19454800f153c09c4005800e3e0400290072166065c2e2937e800f001403e8081000e14b402b814709f9151618c958d025d015e0038005010214b403e805709fb57ec85844f7aa5618da17fc40d2b7e104216ec11128ad015e003852d000a0204016852f215a1034259841105fe3ef4087810300ae0874111822b0c561b6caab41d5810e075202bd09b000e14bc856802d000a0204296840d094a42bc2138057008a0b7417f8fbd02063cdc01a87970f8204b407c812f25960c1c10c90a920be0bd40d282d114d90bfe003852f215a00b400280810a5a103425290af084e5654774849105ba0114096805701f250443d487bf0f2a04bc01b905f044608649654007800e0bfc80343e18c7a0c86349916885ff0bfc2f290b685ff0014125c07d12ed075606b80a8800f401c8578007028605140a38f37213642c4002808100fa0c7409095cf0af9041e349860e800f0114002807900ae03e4012802d03aa3cdc0828107000e0bfc09887c10f76092ca5683e12155075601a8045000a015c07c802d06421f5417f889304961e5c3de90ab08521ec485a821f044a08ac840905f213606f416881d5023e17d427a95fe86431f0444942f3837a07b2125c03908421e5a002c005200d042e21880828023022cad84007882e10a420d90b5215a385c70d8421084e42ac12590b0800b00140838105003e00b470b8e1b02ae001c85780112b9a569474e810b08521084213841b216a42ac85890ad049750b4a5586f28217040c7de81011f0203947748089006603540228057021642b4ad887a921661e540a3805f2161042e0818fbd02023e04019804500ae03e4016810b2162051c3c287a50f76504409881df892214b4206410ba166017e2eb8e108023004403d95450009004600895cf2161004620b807b000e42bc002815702023e0402281031f7a015c015802d028e0044856842d215600e402f852d05ba1e143d2810b0362066c0ce8ee9215255f412c81f9011656d4840410b8b8a42ca02fc1011f02051c022805701f204c43dd94ad1d3a42ccab590b6802300140808f81028e001c85780f90f72004485581011f02051c20b807b008a015c01294ad07c100460808f81028e105c07c87b9007204047c08147008a015c17f8784800f00140ab81011f0203e400f801700560bcc07992992162020c8558147082e10f421790b5215a14bc1e0959b0f8220a427b400580ae03e4012801f002e3cdc01a8011216a042c02f90b10856092c0848fbd0642401c0a88005215e03cc94c8083215610bc27d90ad0092570ca0f845b02f657aa002c24b200e054402f90b11e6e001427d90ab000e012402190ad1dd210b407295cc800f3cdc07c8025049604247de900700be42c400284fb215642ccafc810b002242d42158057064200d43cb87b502360b2c01581db20be0b44441909a800b401c190824b02123ef400890b500be42c4215810b1e6e00d402b80f9004a00ac00288f102f601ec74e90b32be6038cafb845b1dd242ac02187970f221ed440c81df023d0016125900702a20c8400890b500be42c4215810b1e6e015c07c8025003e005ca0f811d0092010c00280070f6a42b477487a110420394041842d2156577caf883da89a310bca21432181aa092c00f80170642020c0a8900686430c8403f84d089ef151420044d18496035480385cf07bb065c0d8432185fe42ba181c42f09521032125c011216a017c858842b02163cdc02b80f9005a3e04022824b060642ac27d941f064214b429790ad05bb0b7421790af01be036c8038e9d1dd20c2e25a819b28550c0e1258f81002242d402f90b10856042c79b830b0606401a190c11d28e61eba185c045006a015c07c802d0a5a14bc856842d081a0b7424884a50f2a507c857883b0ab2579422d84c8860700941818e9d01d60f72181c4d1215a10b41258f81008a004485a805f216210ac0858f37006a015c07c802d0606426c0ae95cd01aa03943c8941f1dd21e741904303a15a10b4215803500ae03e40168e191c2a139c27a84fd09ee57941f985f5060642bc23890b28607011406f94ad0f261eec40e81330c6e18e4181830906161a64ae344e7823a21342b244d184963e040228011216a017c858842b02163cdc02b80f9004a00b427384d128c21ef43dd87b1023a42ccafb8e9d295a42bc21a84712bc9134679b8011216a042c02f90b11f02011412584e7085600d402b802b0a8a152c74e84d11dd2159c857849301b6100c3e8c82d00c9159e012844489a300ac00890b50a8a092c7c0805f216210ac0858f3701f2159c84092cb09a20c34854831b03320b2ca15811b09221ebc41284028acf3e0401581f9050a42a4183936d2135152e0158011216a3e0402f90b102163cdc2a581f90ace037c06b90af1dd24a64142815d0c0b42a4183909a8acf0114215803500ae49522a5c24b1f02011400890b500be42c4215810b1e6e00d402b80f92596134494c831b215e0b2c06f92d48a8b185c30c95e689cf10ac01a805701f200b403d80d501d60394a34941f1d3a3ba43cf8321abca021c22d80a884973e040228011216a017c858842b02163cdc01a80570056092c856852f200e139c855832101aa03ac07280f328d21e1474e8ee9215e) (q (ReplayFast.packedGroup 6 0x1f40ed864523bd57a602082370e5e19e41e583ef250629ee027928a94c7298c1c68a7a8c1b5464322860cabcb570404084392bc9579ea4283eeabcb076c30755d58c624832ae8c68304a5573e243848b00821142ae1d5c315a1571e39384e311295716307861508724762ae1c5a30eed53de19182fa8bd7039c15945378e3217ac1fd94f70f360c344258536ab831854a8c81da8c3721d430d55bd8e26345aadbc23707320d32ad8c4470cba218493e885b114556be90384e52b5b4c7c45b55abaa1a563aacec08f0161566e43e8886a383162c8e0559986a60d544de558f857e563aacac7072a3a0afc1a3958fab1a040c8bc941d05f1563615f94db03ba01f4111812705f1054e04e81708273054c09c5589846e4732ac2c1010271560e38a9159230a47dc32a9276ab031c54624484d8d3e2132abfc03f00e600f4038832305e955e6a0582f6aae75434a5c55658d360d94153827caaaf0d9414e822f258554b6189838d21a954ae1ab8735114a46141c5871524ee195493c536f914a19549b7550f88661032352c6a50c662132a86c027005605c2a74c6a9054645bc92254dd8dae16129d6c29f045e53a4129533b86e608bc14f916725861fa44585279a67647da1aec35d24f24eb21acc2b906b253728d0c41d234153de2f595c6a92303bca48539b8e5e4e6a9a6c67f26994e3633f938c83a3083c0e844e78296139aa7ac4192b8515160a285449b7301acabc4a6f94de36e2278c72f09e14b4602892d0a2d7111c8b554198e2a5062a5ec07728910f7e20e83de9f1b10ac7c6484d8cfe21323acc3530eb152de04595aea95f06741e3544581ae51129cac101272951de1159476a92710fca4954258ca250929fec2bd27f94e663569398a9571a6ca8651bd828e46f22b4c42b0ad152960a495988023036c008528781ba4a1aa50c0db2b6151ce0a3959aa8d3036cad547d783221f5aa30c1592b09516e0739582a873035ca1c5459883a5282a2bc147297907be10581eea53303b494c4473887a11ca253c433094d205e1bc8816a89b056ca265455887256daa27c21f2c0d512e0d1958ea86b035ca1a541584420772a07c0db28294e9e070940e912719fc9d348798286224a1e6c3cd10f1510e113886ca883055ca24543f81ce5622029c04300a5182e216860aa85f10dca96542d8d2a53da99ac42d26694b2621792c8a3a710b48e951bf807e46faa11c6b701920a5aa0cc39329ea47829fec23107260caa9ccc71b2645223e1a882a3111d4d369a6950ca1030b0c840538da67654329bac7550ef9223e1c4888f11314dbe8c2832aa6a705a42c153138c9a160a96ac4d923ed4b2e324864f28454a8621f857c8ebf089c3af529984420aca2a9c22103b50f7e0a383c10a5e0f7c2a9856485df056409582ef05d9041e1f7810707e5497e21380e10f09495607780b2a44f1c2430951eb887615e28e0c6950ea5147e21784a508251436286851f0de546f629780ff0265468601c8049028e4644ac087a90f8202dc004959a8c5b1c7c3165191808a051c3ca516183b64e640ee50b5810201ec159428984720a2496b50ab8b0e16ca82fc0e9095a3e5e0d192f09f231adc25c4f8f887250627c6c2171c2b05343ca4569829a15a20e9c0ed25b5070e0e18f8d08463e4c2108f911c2a070c7c684231f26074c0af8f6883a7074c0dc8f689ef703cc0dc4f778f3a075270dc0ef08f251020e9c1c31f1a10840e98f908fa74cbc31e41c383863e3c20d8f91083a3e4c3e98e158bbe3e623e9c1c31f1e10747c98e1b0fa5372e01183f08fa7070c7c7841f1f2e106c7c8841d1f26105c3e98f951f324d74ae047d383863e3c20d905f1f21111607992bc8387105c1e490ab038613d482f83ee838742ac82f81c28393056c2be41c39c2a105c1e490ab08e6129c6e58dc9038639fc07795b90889070e855905f03863d7404490ab0792018402e87d3092212a476780b90f521ecca2381c91e25200611488008fa7105c85584d703a703cc7b441c38386074c7894469813a026c33c41d3a1560f240e4d57f1f29070e85581c31f2e10ac7c98f9508e2143caf141c3a16a42ac8b0905f08d2372c20b83c92156129c6e484730cf20104028809b006207147bd823b039206ec73f81c31eee578c1f885f50e12074cade86f2893f03cc26e41d380ba018c20b861f081e476424884a91f023b3c122826103a61f4ca1a4469a1560f24234849f22d3027422c5161a156417c8b044a78c3a129c20751618222045485583c9082e372c6e495e307e21c2416e94ab0a4a3da407995c11f3142d6855808f01de1112856d22703f942ae7c884271f263e5428790ab09da17547cc50ab884e14ec7c95081858200c279bc2290c8d070e1e484171b96372479b8f91084e10a47c98f970c0e0894a5581c328b13cde79b905f88e23e5279bc3c9082e56dc70ace152bc6386e2878f949c3356e405741c38a2a070c0ee4e159f2610ac7cb4ceb81ea135a54ec1bf289d25de397935291e31ad41cf8770916b0b04161845484e309c4450c0e71169220e2218462909b0a8c3604831a63a0adc9c6482d885e103a415c157035d209ea0880ff26dd0a5603d942e851b0a54336828c9043206c54f85a919d5206e2d1859b0b3e2a7240cc6911055205e8e687071013199c3a947d58be217b41f947b982a2) (ReplayFast.packedGroup 6 0x40da636c0fd02351fbe01a80390a05184634986108c7f229492393a4849f0db4a6f41d782d20d546364115ac0609a204ec1d7013a328427a81152802307c5208119049e307c1a882b903ea31ac16c87ef2c49093e0b48d5c822b075c6ae81d71afe58cc6c1858b16ce0a9c04e8ca104621a0c34a863f14821c1c39484e302d2479c19886d5049e1b2c15a8114849f12ec2678d110d3a1124b16411589c60a9c341858110b6216442f87e51046205412795d1039a02842439613022a492417d51e78d06200c40287e5107e488cae885850142479ab1ad1cf02510b26016802f059158ce04e81d71942337452083551aba05a4856885f24fa58946354c6dac4a31b2b18c2ed05f558be39482bd10de1c642fe562dab361b0ab15c6530b0958a61c48233065d589e27d9050836b0d540da5625870e4e22b11d21722c658862c2961f8cb60cbab0ec08f02ed42b60b490acac370ec4817561985ba05dab0bc07f2c2b01f43234187a15a1f2c0c34eb7a166095475b51e78882194c8f3848aac270f5c2815611a48e1612aacd14d2ab158360b48abeac171ab438d862aac0f138ca6d4405854e1012b02c2a7077151e6a3c9388ac070794315445d88ba1b0ab00c35506a627120bcc029005a05e2afec2dd02f157ee36a8860abf3501c8d355f5814a1a3c12955f3871a0ee2af8c68f10c157b611382a8813b075c04e55ab830240b21e5c3cb08b156560ac9448ab1b05f47d654db889216128f1c69d23c5307660e831318d14f261cd8fc1846e0d2279dcf3b1f8205ec751517187364f22856c4e31ae938c69e58a629aeb111c2c24b5ba86e50d2573c34b034a0d12519c2290561027604e877684ab03b4059409d95ce027439784f522e209541558237146617542c5873d0e822d6c15f95c51adf56ac1a54b5ba29a556415584f503ea04ac5b38d7521aa38a486d8f3f04f613ec33c90d707960fd2519c09d15ce2d6c12a9171055628cc38395c509ea56aa519cb67229a28ca5adcae7013a09548b882ab16ce08dc8a6834b057e28ce93281f51aea437212ac5c316b645c427a8e310e0e563c8e0802f00560fd4a6d81cd16ce28cc51e8d6f19b60dac12a4a33854e42cc1b58a33141e0f6485f4e3189ea551c5b38d7521660a9c60d8a3d063a07d408c8f3e9aeb57b46ba4b5ba2e252e427a90ad0b161cf42ee8e31057e56341a5802d046e0fd43cc800516b60dac5204b5b96b62c9c1ec900a9c6338c4aca8b67054e401a856d171215a0afc383880990120d2aacad5952bdb0dac1b38afaa2e31d141bc90ad055607d48a6926522e20e6487055e98d3e1b02856cb671afe0a9c18e81f521452b9e57390ad0eed5796ae095e507dd484e0149212ab8b0e64ac455c39f5605fc744559593be0d944e34d7586ca277a573cae706f21dda032c065107a1322573cd7515ce0e0a9d6c07b258b01fc0d74ae78e8a2b3c18e81f515ce45c6716902095cf0c740fa95f314ad1e663cc8ae716c535d66ba838289ef10a427b4d75813a1d146ba8399063a07d48704d758e8a0c740fa8d749e833d047e4817b1d5935d61558d7f2be62d9a0facc1f062631aa04ec09d03af1dccae1409d870a075ca8e809d09ea07d46ba8b69254608dcac48349184207840e783651486551c8b852a397660e3463641f5870a57c498386e1238213d4aca81f49c63306c5b18a3d1ade463c66d454b86ca152a0ebc1d723be38c2908c0ef25b5477e2d18ad08bd746fc1478297044217aa718c1d70eed38b68a68a6381e206ba3ccc2a7053a2eb231dd01f075e403a307ce311c5a1e620ebc7450e861dcc04e81d7046e57c20ebc379063a0e1427a81d7069a307c5208c6b15a60464189816d02523d0229bc2dd02e1075e1bc81d715a509de8778f4109f643920ebc2c7058a1bbc37382b509ea500439785a10b3a57c40eb92a31afe31ac6ae8d111af6351c271869d0a6d075e358867903ae07d660f8b671ae629048c78cdc83af07d402881d7236907d6358862f0c52013c0fa864703af01d4228409dab86027485640c389c6161204ec09d0ee61d141bc95f5046e0e1427a86910e061cbcaf495b702da05bc094860f0186307c6bf8b67275a2902061c6910e064b7c13b95c52b66154c0eb829701860aca13bc6910e06477c13b90b5005e072c30683ef03ae298a307c5ed0d6219e4962860f056601bc03380c3052e57b40fb92108c1f18ec110860eabef0f4c27952c58bda1ac433c92c5051e56ccaf681f70c2a1bcc020920eabd30c7427a86910e0617b416295c12bca57a435891df183e35fc5b38c6b054e0c4c85155f58ee657c2af9c2a7214557c65d8838d18d5579e1c68c52a75b04641538f3a95cf0a8c5735343897e4282905c0a52759027604e90ad8b862062531c2b301ea521204ec77314c608dc1bc87450d221c0c2f683850e5e13d4af595c12bca4d0c373834d215a027435b86b123be0a34071809525e205c4074802d2bcd027633c828f052e02741e591b1241542b685695edab661884307534386f20e143b98a6309ea1d149a151df8e061a44af291d90aa6477a9a1c7030d2208dcaf595e50ee617242e69342abd70b14a86834ca68708dc34887030bda1cbcae080412bd60d3437988b305ba483c9a181710cf2023ca4255eb8d221c0cae085ed0de20b1caf486b70d6216d48e98555026e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bd46b9838f271a35b264ccd710e161bd464c83571a7635cc38a96929a771c2c6b88c990e1a34ec692515f9ae21bd439b4d3b86ae0e1c8af8d3b0b522b22ba9d1db29e15d4621982250c8d5d3e04e877eae9b14fc2764d718e161c1c6b8574b8d4e1d5a96ad2d511192136456883f10995d263aa809c88cf0904233574788621042974c68b0d9e1b14974925cae8b03c4159574382e63f9aaecc43d2bb15d0622395aeae7f1a6cad7573d8d1e45ae052916aae770a9c8f157398b561df2b9bc39129d15cd622486a72b5d5cce151822f2ba15cc61b787ecae5f1e1c39c572d8ee64ccab95c4b9019216c294ac2052529003e3df87db001d5ca604380b68ebf10dc020804b01ce1d7ab93d0cd1e7a13ec8605725a082414c27d8f2aae47055c8d7535f829603f49af57218f6a047a74dc25527da40423e4c16d0f9245340e991af1cf11f2674d8f350f924b6ab8fc09d266541b63a2906cae3b00943e4c0770249004e00987c902d50b5e8b38373039e0b5c4555357846e4d5ab8dc4e524715c660b48962ae2f405c3a29020ad77148c27583f08f1313943c4564d8bda5aea410c36b2c99206e40d8820abd708ecaf5560186ae5802a5bc0d9296d5b7638996dca80317b4a0045fb8d1217eab8ac5e32a2552fe02394be90631bec418571380f2191a1e5c0990795599e38d96668cb3216442f889724fa196419857118976122a979c70725e55c3e0e28200ae1b1c1c999570ba42e222a29ac049008a14d2b84c4e309c234dab2bc6912cad5c1e3c7832aae0b01dc26a535d80f64d72b81c69d09821afab80c3d70c624bd2b7fc5a3135d478e34091e2adfb0d541ab8a42adf71df48c6538986aa4e22b7cc3c907e14ebe8b19217275d5bde3d980569b7706746dd56f589821b0ab79c4c50d021b0ab78c69b0d7d33662608cd8add31c34290852507d25ba29d7d3af0b0958de3459636addf1c1c3a74cab8982131465556ed898a2f52b75c4370a514bfe97f91f6a84b5094b6e56e98246020ab73c3d70a514e7e9cf96dcac5749f445f880524461394b1591f6adcb19dc148535fa6be047a9c4c16927115b8e5a6816913814ece223868f27655b860b48d74adbf1a9c5f656dd8d4e47dab6bc6a92dad5a4e15e83932d255b6e38f86b10c555b660bf8e96adaf1a9c5c956d58d26114401883e5090935be2c88d6eada74b2c93c4251845e0a7c12854eb8d6253aa9c6c69b27190b5e3f882d6a7c7068c9f156d18cfe1ccab67c6710e5e16a438e82dd28795b368938fa7061a425ab65c57d0aa91f463e895daad9308c4a0c53979156229444b9247272d4d3634d934cad8f08ccb5956c586f247343339504abe31ca411884432be15b0e10f81fead83223426c9206a7471c1c1bc93a2ad7f1a6c90356bd88d205daafdc35f04621a0cafd56bb8bde18f473756b98c161212b5bc67705255ad605a8296ad671aac221887cad631dc435985aea393472445c56afa5d24adab56c67d10c1516e10d945a97d703940664bdb97d62f6a607c74521b12fae60784bf17d55aae38e86f2ad531d643f056a78e8a3ed213bc041007a09dab52c2e10de55a8e3d580b6ab0b08fc33c414f829e5612b50c39127bd5a7e3be874ea42b48548ae56918caa5a425d2cae316a60a745d2569d844e4db289ccf59229213ec89c569b81d6523ab4cc4d9256d5a5e871874521c15a568b296248db31c9436c5693a59654aa44ac72922c622529a7d34f11195a4645b91f6ad1f534c45254f186de1cda799cf330e8a3cc2a12c4d924711b66a1286d9112e49f445c94f0a84b1964a12568d8e8a3ebab45d113220e13ec7a656898d1a0db493c5687810e035c0555685886e15f2b41c21b05515a0639686b5249d57f623495fcac931c0c30a546780f6519a559c2ab21a12a7e19f8678912b592444a482190422a7c2d28ab2904316ac410567f889e1222b3ec43507ed59ee3b481ac90ab05a442a411781f6050c08b531f8cae4c7a433c82310cd59561bc9654acf345348e8567788d25862b3ac1811d0159ce9ff948e8a6f11a429b4ae3854e0a8c57156718556401ab37d2bd02be01ec2be566d90be1f3c0da485590aa4e926b7c37910321c1c1bc8817057e1d4c1ce86671add59ae0af81b6ac2b4a8421f9614acd30e6c98356678d5a18a289fc2a32bd1442e8858745227d599614e90bb0e8a42a2b31c83f10d15986381965f8d221852b2cc2a32cb159768e584ecacb721648ae56598d3e1b0ab2bc041007e1852b2ac39b2b11594e1b2952ca4670a8c34f9232aca3019c018564f836a2c22b26c22f053a57d2b25d5b901611e261ab8723070e0af438c8788a2bf0af437c915eabf757ec19856498cb21b54195515f89c2457ab23c5c30ba240b2b22c34d06920afc1c156438d261222b20cc5b071a2e8ab1fc17b1d25220e1ec8882ac7b1cc43bb563b846e0e641a44a5f857e56da04ec09d0e62297c3bb5639870e3192b1bc44310c1457e38c915eac6705a4b03562da30a491c27181692c41584e02780510c5d49260f687dd8fba1f0252fc09d2492355437c8b6123e62294923859f256e3422529ca53053a297ab01cb4d053a2e7a924d2490139537e2d18a88a8031c2c4bb488183d62202924d2490b462af2924c6f90cfe1ccc45292470b46167c95b8aa2839708d40e5424fa3e648ec12751e7875e) (ReplayFast.packedGroup 6 0x589462e47cba44622f442f927d09ff0e2c27f43cf8c5e18ac1e7950e8e0f08940ee42c5858a08ec1a642d585aa2b0c38383990f9656dc15f831d18ba3044189823706925a5c1c1470796aa2e9c14e8d230e0e358c6b586a918ba35a41bc8d3aa2bf56e496f4d699ad61c543548b5505aa35a48fb88b722a71e1c4424d8da5be3af26b1c7071ac60de46b48ac30b5234e45aa8ac31a9a221445292472e3616ac67f4d6398220c7462e8ac3073a2d545d3829d05aa0c4c155909c8e0f2e9c6918b55053a2b0c3e582d518ba1c1c1ce834721520afc9e592652a5a3042383cc5d1a462d5414e8d6b0d521c1c69dc27d18211c1e3e582bf068e35ac5618d2316aa0a7416a916f0e0d348e5aa836b145d332e35492611a76202c36294d28c37111c30d47cb8f9635324bcc11505fa0be4111936c8f971f2c6b5915f18ba25e46b48b55145e0dac16a8d65054e332c854837918220c74189909c99971f2c6b58c5d12f235a416a82ab229a5564b2a91d118220c4c80c49798f9635ac0b18b55110a229492385810b061394224881a92eb1df43a847cb85aa1f2c45b92170eaa058c4358583274a35a42238d23199621d63be92e08f9721ec62e461b8b061f2c8a942d598ba0e3c6b5932b174e2b0c2d48d390e32353427286b5046e0e1416a8c11057e59548b881630efe4a042d581a31ac6160467f829710b61a8c1fd81e50c350b5662e82cb063a25d44bc8ac3071e35ac9958ba7145e4cb4165838322d645c40b7816d2412058c18982b70b5234e438c8d4d09ca1c9c35a834f046e0e145aa85ab034633fc149829708920a6496f81e50b0a216c42c87e510ea0b540528ccb0d2a5a0422881f71ac61f2635191e885ab0b2c1268d8d112e0b543e4516b92f22b0c4ba838f1ad635349958ba70b5234e4272932d16aa1b9c37792290b561d0c67f8d652d021a0c9418ccb097e45aa996d32b174e08dc1c28b550692562462e831d18220c4c1b2926d202d4cae1c68c5ca61f1d0c9be86c0a4770e743be52338d164c72383c3990e0d48063be91e18e9a1d443828590a2bf0e74561513f811e00c2865c16308924e7a83dc71518b935ee36b86cf0d920d5c1c592cb2da64dbc39a4d799ad615646a34a01adfa28041b78ca29ae70454039803f007a01c4a7b4d7183b235868df862f2ea218aa522c2a7148935168588745219511ee23d83b89a7747cc91d92609a5b1da482b4a798bd229e2687c7292d8d31860e0823e8bf31a142fc934a975f039c5d4c2752d051a660c686989743066c0d74b91871e0e445be4b07a65a18ba565d2472681136626c974a94f31a248dd4861871e29e20f4c35f160d079e0f381e88e1b0e3c43d470b87224eaa383cba7246231722fecb8507262e22233c65b08cd13fe922875b0caa505a139c725057a17f48f04115822a355413984ff0dea1c1c9a68c568e0f0e3c62b46a18c662b2a24dc38f18c9125e91b8a7684e704543838d5a822b13fc386811504e634a4295871518c909ce13984ff022a2ea4386934b114a4564ac0925284e713fc08a8ba91742045427f852b0e2a326462785a714ed04565c884ff0e4a2ea42f487070e1a34b46be8d690cfa1a6c08a8d0f0892130495b95af10b6488c6a28837107e218445e84972e06126c35083f90c622ebca758d78822b13fc5c887071afa2ea438687550eea1c2c08a863d1af218cc2c9914a822b1abc27f8b910e0e35f434d8ba90cfa1c3469684e30eaa1dd437086db022a2d941538273241a222444392170eb24e9464f81632b6e2b42139c6af1ad234b43188d3b0c5635142768c690ab243341c78273224904566be869b175e4b4c1c89245117622dc3f5883f242e44fc2bf86310cb604525c8cb9118c21c1c2d08ad09a7718c431993b11af1318663085991721318627f8c6119322e442d08ab499331c4c2954c6189fe1c3437a8d2918920e3c9a64b9189fe2ea4383870d172213fc5d487071742343cb4c84ff0e0e48f41c78c6897431a1490e934b1a1222948ac9237187d2e46696932b19c518fe34d924489ff18fc5d084ff15461c345568b910b3e16945618ab5261e2af25d0c4ff157a13fc3868aad17222ea434286f52d5d2e4627f870715a118fe56984ff89fe1c1c6c18b91176218fc650835717524aec4528c6b070e29043868d2f2c5a357231fc7071b061c346978ba90dc25714adb834f1aba058c31f92ba972313fc6bf87071b062ea433e870d1a5e1ddc37a82590d3e0a8c5c88d6b2992480445686310c6620fc6bd9659098234449d88d4709da0aac2ac90cc972313fc3838d830e1a34bc37a8a4129e2229492385a11aba4adc68844ff8b462ea4383870d0dea1b6c3bf88f1174216ac27f8d091a5235f427186a58d0a53f227fc5ab17521c1c38686f50cfa13fc6918d692d5e33fa27fcba90cfa1b6c47887070e1a16ac2d484ed09fe34b45d78d0f098248cc95b44ff8b5216ac5d4867d0db623c438686f5269622b445588a5107e208c9238c6109c64adc5c88cef0d4a44fc2ac8d070c6213fc356862b0bee2a7483d4c61972e338c26096589743356c6aa8d4d0d0a4d2c456883f174259642d584c119ed2ea63858c610e1635c45d4836f14612ea664c870b1ae21c1c36d8d3b22be22b441f8d731ac21dfc6b692290cfe2ea4b2c84c11a0616ac5644d738b462b2269dc70b1ae2)) (q (ReplayFast.packedGroup 6 0xc6416582d12a3636f2a10c309060a37347228151032a04da9bec04b0fee505c7008059041219c437794211c8a0c141d583191c6e0b2c1688dbd26fa53261a6837aa84309e415554179a7e387406c80dd1b4a038c6c853af9b4a364404692dea757082418481eca73f17bc2f9825904ce0804706538d8c6606129c3c199035d4a2e10d81fca413482402786690ce20e6494592098dde48229bec03d0be617c404a810300614dbeb0689b0a6b3057c2eb91d0a67f4cfc6f5534d8bda17c4a93534182ba474299fcddd0c3237d2709ce131cdd4cb62f985ed03b94cae212842b1c9d4bfe2f785f32a49384e70986191cb5482690495b69b6736cc1a552b585d20c72959c2e9255549862db877c9c1739bc72a85f71c1535f66be8df4a41305b40b79208a3db572c0564b6184562d828f4c2291a4547766ef82431bc545f62f685ef045645f28c9d50707e1363e6c78e3708c238ea8bec4390c85370ea988dc2a2d7361c6ef82451bb541ee2f985f120e301bcb28506d843e07ea834d2b51b693cd6039806f0551381e7108e07048a364a71ac3d70a4d389e23a83f08a8717bc2f885430821358e28b8d629aff05440d74d7daa7a376a6bbce0b1c6a0b446e14d6d843e48926b5c6e30dda1bbc37486dd032a063c9674c198bda17bc03d8c189ac710dc3ea4d558d7a389a69fc5ed0be6505269cc0e5035d3426aa98e6899af37d4abb8dde9937381c2fb8e50992f19bc37685ed0cc217c436e8435086e122c29283f499270424abd4c658cd219c48ee9224983301e43204c11859e0b448384c0fa6ba2eae21d84da96c310f46914b5581e257b2566cc97116d2b0e33f921c94f33fe474b8245202928e68649079048a3b0a517c42525ed262e14e82a71225262681b8745204d261e7618fe102f63d5a4aad2e10af9254e034806d0af521ee356871b2c2521de22495ae90e70a8c23d9658901b0d9ca7447f586ea30423f4d285191e5afc649426b845e09aa3c6c36d0e2f1a341c887ed27bd1a8e4aa89530061195660790ea893b1d143bf410b80a2042a187c6ab057a0e1c38c81eb0e2e21cc43b91630f1a1fd4959830f23d9126e09b96ca87f7113c23a83c909710a86970942d0e0a1d849d04185830a35520f2d24710d5061613e8a390b6e06146bf877d0fd222dc45f92170f0e20546b18d7d093a058c0b48c9b27ba2d8460c849b06d634e20c2ca3907f60a846328185193605a415e9389270e1a8c4024185854206145d5839b250235dc0f28acc854306145d583fb04fa16dc3bf82a11936595460c887b101a485c32a487b94720d9c69c42a187f628e40b4898910be49f49ac8b60830b0fec51c827d1316261c43d8c9b02d20d54b148805230a488c3c587cd10165c642c185bb0b7a060c0c283b9088e109c0a580df05424a4243dc27d0b6e21ec3bf825907f628e451781b328de0e745b0836b2cc928be51c8acd073a40dc3a2902706d62d824c4c5810b0613942248d3f0b4a342243dca3910f635f41b78b551312229243dc87b1936319412c8a3916c20aac14e8a2f19ae1a5497095051a52306418e811906263cd4aa49004945f28e441087e11313491c32a487b947205a41aa9629100a464c351d2231afa12762c193a5088e34a49708cd687f70fecb1c8c9a87f70e1413e85b718ca0e345d58acd03ca35dc38d92810b562b0c3bf8d09248e2624431917d19ad07962d48d3f046e1ad42d58d090d460fec43d849d03ca5ad2454d407291d21ee224888b0ffb22a438b47e9893621ea368c8b70cbb458c1c583588cab2b342d485ab145d09f656682d504fa28e2197c6a90ff909f613e8c9b1aaa05a41aa9069065e20149118ba71a7e35540b489630b323422197c38b065e0cb432a86d70da247dcb1188b684fb41a413e8d7d1aaa2d84346921d0b42342213ec27d073228e432e83792b111976632838f18320c7418983672d2e435213ed0691ad635f45d58c65072e1aa438a8d5504fa19742c4858b1a524bfc66b465d97564c646b68a7919ae2d843438d55088e17a4393822f0cba1fa44108a3894f32eac632970d18320c741898b6105560a74851427da0d235ac6be8bab18ca48c445d86a91aaa1c9c2e185a11a1211245b0829d14f235b440c834f06f209f460c50698b4635fa6b5ca39175631941cb86a90e2a5a3c6b14d658d1a0ddc39a4d6386de2d526a6c787271d34e61db831318c92d565aa8738893b1124b8d92e50939325e90b896296ab1a345b0487b90f63192199c4e52c564ebcb488332958716a42d58d55145f34fcb8d8d08931b1394a6d4989a4521dccb2a8c191312263434a839b046e319418e8313145e17b4b4092832cd20d343a2926d204128beb2a8c1918ca0c4c18e8b6106ca48a41cd86b5046e35b42f581cf20da41a23e4c29905190b5616a8d4c8e2f1c5c3e446d989c21c4c36c42d5958635ac5aa907b05aa325c5618d6b071628bc0b4935924fa22fc8fc8d6499ff138c99f4ba787161c4c272835502d21614b15961e9587358c67f8ba724465c6c69c85a9158535a62f496ac9ac716ac5614d3b8d065c1ca77473b8e760cc2691c5ef0bda190a62ecc5d1ac91ff63fe8d230d965082691d1f70d8a1ff262ecd6b18ba1a6c33f82d5192e0e4c38a91f7116e1e1c51782d529a2325a608c67f0e692e9e4028a2f1a9a0b5464b835502d2) (q (ReplayFast.packedGroup 6 0x37b425c8deb07ea57fc6f0849308b637d40a68d02827b029c02c87f712a204f428d87d50b8a01ecaa24d559cde3554731413d80b202d44a8866f0ce2027c02086e30dda1bbc37486dd0b8a04f408992cf20f60f1e03481b8827b02d44a883c7032e04f21e3cc97285e1b8c3768555032e0f1a64bc0410dda1bbc2f685ef00a2468c30592cd0a36153c08943dd8b8a0f724a8c83912a23874a4349518cde17b433085f107e2122c07989510bc24af24a8c6ed0faa1b7429286610cde17b42f883f11b4a122a41cc0410dda17b42f8807f00fa01a403b815f0faa325c1f8482b8b9e3dea3fbc0590bda17bc2f880eb0fee474c21691a307e216642d3952908fe389c0d847f780b21fdc053805901d617b42f8882b0b8a11fca3d83f0905703ac41585cb257920ae4a880eb27da116c70680db083620ac0cb8e27037216dc264883b10721efc3d28011294237546e2800928e5389e02086ed00fe01f403487d5192f5ba464b482b81d620ac96287d4905703ac37686dd1056149264bc6ed0dba0fa429281572b9a04924a8c7d70bda17c44a88e0d07e201fc64b4e0d8fae11fc72e4c97aad2174473149518bde12448e984930fef1fdc23f8e568fef17b42f883f507e201fc21b87f72abe395a3fbc0eb0dda1b7429285c503711f5e2f685f1086a389a222c5e1088917e637b85f88f734d346f840a7814e016437686dd0f7210d49a687d50a4a37c42e3819129a91ee605380590bde25443dc91d32346166493647b9832202d4334866f09721f5c3fb92430faa1ee470647f78dda1b742e885c50b9614943ea806d192e1fdc0848dce8faf19bc33480b5097206440968e0d0faa01ec03f92430fae38762e88e6a9c1b064437186ed0bda17c436e8e0d07e238742aa85250b8a16ba70ec66f0cc250bc2e5815f091603ac0d84e0d8dda1b7403d807f086e1f5c292495180b22544a178df09ba718f466b49519bda036c0538db5016a0164334866f0dda17b42f785f10dba37bc0a58951092212e421691a30c160fc4296854f2a0e371c6c380fb010e506c05c49519bda37bc4a880590dc61bb42f791d31bd6124c6e987f7021215546e3852f19dd380637685ed0be21b7421c91932bfd374e02c80a71b6a17b42f88d870302378c6f88dd316f61f541f885871a0f1dfc6fb4d038bda17bc6838d030c6618d49484dd39ba60fa46fb85c31bd31d142c94dd39bee36f62e187450b29029e02c8103014e146c6de8dd31be125466f68def016a19a4337804d00a236446e384b912a237aa6e9c103014e146c33785ed0cc217c40ab81911ba60fc48cd848a9ba7055c0c8807b035d36f608180a70a3636f42e785cd1bed36f66f88db382ae064496c4da596aa179473540a78faa01fc093405980b2394202ed437014d016602e80589b231b8c376804d00a21552485c30d121528ce0ad87d9887615ea02cce511466395402c8dbd0e8a38dc3ec8de924da36946e9817f1b211f6671b80591b7a19c437788cb13860d4c3ec89fd1b6636426fec19b0365373623c92549b4b4fb4075858d015a0094a5a4b5582ae3dea519c77f1ca91f6612482471465016602c8de880bb170c72a40598fb2016470e805d1c562d545b0c19d03652d561d78e4480b3017471585ef0be637a402c928b1c1928ce70e8d3f1c011fde2f985f1007644fa208c21b04ea48920d0c53f0af503f60798d7e80bb37a402e80f301f9066613c81a081fb523c2ed8e5080bb37a402e815d0fb206e202ec0fd1c3a0174208879d01d603946c88da50332021c053817b1ca2374c0c883c68fb3171472841998bda17cc122941d1c0103f697f8e0d0822066401a80fd1b4a510c6c88de902ba1fdc7288d3f16aa380412c82050fb247440ca85d72e52373472791910f511fde6f480f101fa089c97f86690ce237f207ec7f701fa37a23fbc227265903f611392ff1c1a10440cc8e01040a4fec72287d9006a06340c98dd31b9a03f40a1830d297d1f660ae8a628823393407080db01be4ebc70e4199882e1f6202ed2ff0f7a00d47068047033237340a1805d08221e443fb8b611c991fde0cc8dcd01f61fdc3de843b085e28cc7274b6181c23874b4e8de88fef06646e687bd01f61b8c37786e90bde1b743fb8e4f2a724b44519d4731c951fde0cc8dcd0f7a058443c852d0b8e15ea208cdcd0bde17c420b87d916c2394c20f8e4b082214b443c47d98bda17bc988946a8333066472a41ed871e2e0a0cccde9032e02f62e881b280bb082ca9a8e5280b30164078805d061237340a881af032a064c722939f1b49017602e8e530bda17bcab7406185a22efa02ec0f100b2096451940599caa01640a68de92e2a393a02cc05900c201741048d3f008e3804ab181bd261901860cc83091b9a0404a108de880bb08242f685ef082e39540f68dcd061248b40f68dcd00c2017420b8e5328d64cac20f80f50bbe392c26d84910952369405e800f0f5106660cc8de883db17b42f7841703da48b472941ed882e4cac20f85431c95066669f8199060a39141848dcd01e2553a0cccdbd0292082470081bd05a207b43ec87f70631016610480d5282e38040de81991c3a01646f487d9275607b46e6830502a25534722419981b20ebc0708de91b4a39147268e55033217940d940598fee505c7008059041237a49be8da501ae364496f80252842) (ReplayFast.packedGroup 6 0x2e06378852896f71b6c372852896af00f40208b5696bb3c9cb1f8fb496af40fcb138f26946b0f640528ea0909f113c26d440586a610123c4c999109e2d5c4b0878905aa21f62d188e68f1301c403a85b70afa250449a8a350b4a259c4b7887d132a1be43c44a35946a255c2db806f00ea15640c284db0982450a5abc84f12c2250449a809d0efe21f451ac96712a316a4473487d8fae25f437e85e909c258bc481484f92c226641cd823710fa1cc44a8884f0e625d3a4a8d74f27a121f64cc86b5073608dc037803b002a006c020807510fa0d241a693d10dde5d3c3b987450e862544b4082930962136c243845892a301bc03982b290fb08dc4cc839b109e1d8443e8994909f1ad4038806f00e601d49409195109e0a5a43ec6b500de006403980750fae0acc3238293051e512c31481fc909f005c9f1482b8bd221f43f092c28fef00f4020856b0a451f5e38196568f73013c02586770cd60a5a3dbc42d2df11d7e0b682c72b6d182e04b86788bf300cc02195428ac74fcc08a82ec8a87142428c86f289fb175c0dc44c981aa06e2208c19b0b9e06ca0f7c3c107f90746924812e8333107c3cb419581ce3e5a080c42709924a4c2b140a780d6348a046c52f1c71016602c808d014e040441c818d81ca2e82080c08d014e1fdc2ee8dfc814f016405387f7011a04040ca8dad0bba17b42f881b312a2029c02c87f7011a06346ca8d8502f606446cc41959b5a17749a6942f031a365402086ed0bda17c436e8dd91baa1f541f88da709ea541c0ca8da3033205440ae8d971b420c1c27e41999b5636bc2f781b900f2019c0788c651b3e28d46ce418d82ae36b42ee851b037201ec3ea4101811a1fdc02c85ed0be210e4aff83f10202146c3eb81570ba206e2080c059014e1fdc0468101031a10e48f48d9f22fa36842f685f12bfe18c402086690dda19c436e8e010a4a2dec0ca8da3052635b46ce825f060a2e1c2fc8b80832b1774a4f8195031e35ac68183c6831b50bc6d641018fee016421c85ed0be20fc404680410cde1984072810103320744a17815f0bc6122c0c681b683a301643fb808d020206642f685f12bfe1bb436e85250bba07440cd937e83a3016421c8d22833310e42f685f107e257fc33786610a36038c2454101811a03943fb85e512fe06e2046c0a700b2366c080843923d245f43dc8059014e366c0cc81010872348c6f08ddf042637b40708db5029200d42f885ed2bfe13d421c83f10096010433786610be6087c1128ddd1bb63b2c02381ef1bde50bc245808d006203e408f87b50f6e1e5c0e891b70612150c6e341ef808e377c0708db5006a155c2138e0110564a520ccc5f10bda04043af95fe82031ee442781991bda17b42f8810101be361caaf8df08203304c6ed84111bba039c0cc8d631bde37d46f68429042200dc02580410be617c40f78d87011a00c407c81011b8e051ca5f83092ab637820f7cddd008e37d46f684291bb6084401b85ed0be22d743c987df03de37845ab80a11bba37d4108866f0bda1984245851b0c1655c499f943b1b8d07be6fa84291bb608446ee8047006e2d743c987df037a089c8e3842d1bd607bc12c82a896bb358c6f7814d028e37846e38227238e2d741f4957096bb17b42f88b5787ea1d7e28d8df0833337d46f684291b6a305c6c380df16ae06640a4814b1bc21d7c6f741999826376c2088ddd008e37d41088037008217b42f887910f3a1ec40cc8dd12bba34e4a23419988223774073804b0be617c404a8c930062371c07c94bf061a06646f34b57982e37d460985ed0bde335c8b58b57271a2d7269cc4f508b60fd260bcda527c1304e3dc8d3f109f335c0c247f7814e1fdc6fb482b8bda17cc383916a8fef1fdc6fe8db08fef01642e287f7033636c23fbcdb1107234e23ebc66f0cc203cca8a418d8be617c4025808d00621bb43778193031a044a05ac5ef182e304a053c0590bda17bc2f880a70fee12448e980b50fae1f54aff843510551f5e02c87d70bde12448e985ed109d340e37186ed0dde1ba436e806701d64b3a4a8c47f1bb20fc2427c63d105752cc72f84931cb11f5e02c87d70dda4d3436e852501e6178437686dd257a14923ebc157105506862e78db2816b17bc24891d3008217b42f88deb092637b421a934d0fae1f541f88d8709ea116c0ea879f0f66213c0d08d631bde107405a8dc70a5e051c2b240b5816a013408092cd033e4e520d0c4f50dda1b746da852500ae171c6e3815503411fde05380591b8a1fdc6f589510bda17c421683f10c1617bc8d1854f1b8e340c6d2c47f1be1340e22d84f50cde19846c3848b03aa146c3cf96f71b6925462f685f11bd610b44a847f780b2369402c80b50cd219bc7068d030fed383605a86690cde1fdc6eac0410dc61bb437786e90bda17bc2f886dd00a2474c21691a30c1616641f895290a9e541c93692ce9a0719bc2f791d32346169c2f685f1085a0fc42cc860b0cc2146ca8a8d029b8b029c05a80590cd219bc1fc87f71b4b17b42f8843507e2116ca1c87d7269a364a681c8390361325e20e8e1492a31f5c1f88d8708b650e23fbc4b9142d140e2708502827b1da42d940a780b2029c09e87f71be217b42f8847f07e201ec05947f79ba2010c05a86690cde17b42f88d87006641a406b817f1ac637c46f18def269a325c28d92b32086)))) (q (q (ReplayFast.packedGroup 6 0x9cc00a8017019e006403988ad114a20dc41f86c30d7e18c412e84991b520fe4b59966704b607ec772425d897e1a0400b801900e6097413096b303f2383a13ec6770911093e127827384e62662127c017122e093c15185ab11c5093e020801b002e01c403780730562093c48c898f04fa0c6c49c8313071a42741ce888f128909f600d88eb049f093c0c242778b3e1dfa127c04128ca22c440a8369170e0ef2020c01b002e24b44848925123a0e343608b87049e23da01dd167115a1f94961897c8037240c3eb801b2afe00fc00b806f00e60ac44c5897d0a96249a00dc27d00e201bc03a803b022a06e400d8745109e15f400b8f3516ae244447e829d2021006e01d83790eea005c00c801b00ea0104356871b250209dc991404180821f5c03980750c85010613e803b002e3cd43ba84f9105601c403781b9022a1f5c01e804100ea35cc37885ab0b5215ec26d8527030a00f4020919f2026403c78e900b09f6349a27cc017003201cc1d0c1f92c1509de1d085ab0b52103201dc07300e20c943ba827d0fae005c00c807500761d1439f8647109e15f40fc960b170e1f8c13b8d2712bd00ee13e807100de06e400b8f3500e60c943eb8731007600fc02080750c56190c5c390f7200a3fb4745901b048a17dc27c462b80e6005c00c81f90eea1f5c03a86ad0e36191c31547e3807a01042918017170e09dc488895d12461f8c47e482b802e01bc03982b100e206dc46888e3054640523bac27304fa2334038806f03721dd400b891b120e3cd414e836b200e1fde3a290108eeb09cc483827d002e01c4037803b007e3cd40dc8a7884fb1f5c4be8017122e23242f485b704fa19f43ba896100e601d43eb8647002e01bc01f8041055a240c14f87f7129a162c86790bf0bee418a3fbc03b008228d23bac69f12de1c9c464877525c256a44a6834f088e482c48147898e4e56c23bac2730ee62662344c68910551bd61a996c884e70cbc37a82730fae25f419788bb0fca1dd44a089032aae249c1bc957e8eeb061419788bf102a22dc8b183911132249cabf8903069e5812392c17b1f8509ce13989948c2304548bc456b807e010430842738ad609ca119c395046515ae197856b114a456437ad231126915ae2b5934b007e2534190897c8ad715ac0c2867f0e621d54037803b007e01d422d84dd0dea13143ba90791d861c9445687390492240a392c06f00ea15ac0c2845b09ba1bd426287310eaa1dd40209133007e41e434d867f107e1afc31885f70f111bd62b5875518b915ae01e803b008215ac291887d0dea25322b5c7250ad61bd40c2869b0b0e23144a589490e260dbc92b47258dea1c942c3894c8e4b04543fb8725124e459c4814725914a45640c2869b240e259a37ac1850e4a225c37a96d0912f061434d88e70ad6259a392c96f0e4a22948ac80172462245a392c1850d365d0490f89330b3224c2197c017122d08ce119832e8d831bec4934651917620fcb7844f9920a1f5c47f43b58d361b0216cc69b241909063479262839f1f2cb8c4017802e073c120827392c21be448191f31162205445587f106da1a34392807100e624d419187152a560e3c4a0968908be19444938b87056e0b641da8897053213e447d41cf920626544a88273039e090401e803f12c20d9446388c902323cca139c5e90482005c4b089270dfa55fc1bc834f128208c44b784e3126a1c5413949518fae25f2463c961007a00fc4638f2c91f700ec01f804120d63aac122909e918f0464464456b807a0104274856b0a4d09064638241002e23ec2c4896f132a487c4ab89510b32259a4a8d7410d36061247dc2410fee259c46388fb002d24ee34d974091f7061434d88e7ae8225ba463c241007a00ec02088c712991a1602292f888bf0afc6b9424184821a1400b875505aa117c4a685f500de00fc020807300ea061432384dd0eea131493f914688bf1a144a6801705aa1c144b78447030a1a6c26295af12ce13a4954886510c6485c8ac925d0d9e494a120c8e70d0a005c3aa872500de00ec01f804100ea0b544be894d0fae1c2430a87750cf6061426e89030d36131476190792266398435f845f0482566a473c03f008218c43c4d22712f91a1600b87550f121de400b88e70c621e2401f832112fa265437b8685271a260c9d889672a0225ba342c789132a00fc190897d12ae1a1490e896e91cf01cc03a803f0642191c00b803d00763b1c7ad897d030a19f434d8789132a25bc464817b2441231e2c3852310fb171c243484f80e200f40208075109d1e26038803d0076010403a87050b1a4b842918529090e13a42ef857a802f1e2400b8998909f148ca6b852888b3213c2464017802e16ac473401790fa01c401e803f008201d400b899508b213a42bd852312ce255c4b7971b244622bc9a5897d0642165222cc45900e200f402080750a4e25442bd46a586fe55fa22cc017132a1bd438488e70b52259c4ab897d12de1394352401792de239c38287d70d6a1cb4038806f007a005c00a801b008201d42d4839f0af6148c293858d09be1bc437286ed0372116447887450e824c1c33c8177045a061468188c7127623ec0b4835f1825340e393844924721a7442d8d6912f9335e8c0928499274604b8d4c1789ca538a609c03d00763c625d0c67f0e710b4e7f682d3202d2e1e49383131269) (ReplayFast.packedGroup 6 0x57d435d88c498bf03249854c5da20e59f48874c15a30618fa516d2e30b21285637e87011829284e26284bd1429281e5168a07097e284a597c4bf165d092612485f716b101d603a93b9192901d603a8c71098231ba609cfc31fc21af47f4468f86be1a3a53dc6670cbe29ea5c3c039006e00cc74c4b5782d25b0251ad5cb2b9a05da3c4c08100fa15d2347c2310d1e1e224ccc5f7084a5022251c283094619e2489d163242e05a49a985810cb6244a4cac5c327b9202608a82bf06f220224c7c4c522d9262e16081dc930b5a5491b498385720d4419548a78b7a229c39c49818de614841eb805892fb1304649497b8c6617ea0b6c2c702da0d1a4bbc10302e125ce6338c35098a317a22ec69b04620a9c1c583530eb224d4a13888708b925be1c7871506ae0af4447c88f25962294a6546d98e020ae436c496780fe4d9a4b0c22504560bea4afc68f23e9257634594e12509255eb75852492a30bdc16081f8929f00cc06e8796929b01148de894b883a4bda4a4c0e52895239e1c7915b0e191e8eaef84610f451b3e08c818283a31b1436788e6816f1ce439b86490d8a495a007c93d0eb6491491193ba8017216c42f927d11890026103800f0f5202dc004800b03a125160ad85172bc1053e0cb814e9283088417b493d917a18fc0c249398a7616b2196c6d7065924d6118869b054e5aa4ae8493382d224c61aa892dad1a3ed2493c29f2bd1249605880b3004a4ed2491c033006e00e401a8f311cee11fc797491d8cfe1fb4b5f42518d06094248dc357071647dc45b91630f0e1cdc365914e92330e3ca124917adca3e42489c6d706611fbe27187ee92230c74b4b4251806600dc128490d83fe0804040802f081d005600a8c6492130054904410b802a042a483c0152da9241600a93a2916b005445a4903802a4202400c015100123fe00a934691fb00549cd44ef802a13ba278c01509e123ee00a92ce91ef005496645fd802a483a22ac0152505114600a8454872f005422842af802a0aba018c0150061020e00a8082872b17f41cb8395185523ce37696e700b123ae39696aa91cf4bac2c0483b852a5682080c145025d02ee0a3852f09260402055c08701ae1e7c3d4883b015602ec14f84ca901b0e4440648838e4e33fa2b1c15b0ac51a1e0248c9686671c4c199464f8d0e220a233c64f08cd238e38992d485af1bec16b47f58df25aba24cc72f26ad0f760a883dc879f19ac1e744578df61fd208dc14302350bce074849883df10640f7409f88ae027a039c11500e5081610282f291a3035cb9448cd822a4d92464c11512ed0bde08a82f685fb045417e42f9822a0be2463c35f2c09231639495fa90630454ac747238e4620c2450c727272d1f563ea91b091371c049ec48998d0653ba44bd1e72021223e1c7958290bb00e4a7a484f809e36e2426c387271120de17895b2823703ec08d43fd86de0ff2415c70127dd20161a797368fc71c7cb0946df80d20144026806d0db61b7c38296ca8ccb197c33284b88faf1b6c36f85548fa30294748477586f220620dbc06900ce06da399d28525ca226a398c4b7096219e2360c37f07060cf417dc11505f51a9629f93848c872ab416a8559156918ae8e184b7114115ae246848b086a158607484da8a970054aec454382b6150c2b143fd86d20db44d9400d8f5620a405c800d07f905660ac932089f300cc06b8784893312a4066445f8a2e056cb4243db809215842ac87d087431d243a0903086e71cbc15f950886bb01ec03c8644865f032435b839926290c9637c8d1e86371084214912a84e700d40198e7484cb135c21a852284bb00543759283249d096e014802d02ed093e81c83af204907ee21183da818f045416182fc8187051c098409f8472031c04f4075898a12fc63d407386f245e2037c80524fa488c45885850c9a1ce2020d389100e35d201fc17b2949006e37c92fd018500662cf840c802b006400a801b0d4900eeb9788888033117c00a40179daa099c7fd40158036005c00c807304e6005403a86310076263c4a7856b130218cc1d08984807700544a68903002e245c03a86310ad601041b9803f053e08bc01d403f80ea18c42b5801700de01cc1588041003600fc4bd898b0706152a03ac18500ea010400d8995109a519203ac017049e010400d89191226243437d869d23fe23ca01ec03d1e1901c632f8770807b44a41339098802b093c4ab832f03f6005425e897304e6168c471401583f601040378075049e116c26b8015002e033c038803d00e6096c12e8ec905a20c6c778425d83f6006c4c7868b00821bec391806f00ea093c22d84d711c609741318265064a5acc45292ee864b005c03780730562387a12ec01b131e1a2c0378075049e116c26b8273008201c41ae893d073a448488e90330bba06e212dc01b131e1a2c02086fb0e461aac0378075049e116c26b8273002a005c067803f1c063b8447192ef115a2294b1b8d0f04ca24f41ce907483f701bc03a824f08b6135c1398015002e033c00d8019007e01cc25f81fb04b6380c7028ee111d6097483a885d20b60ac4130906084bb1a04131826523c65acc443425b84b6005c037803d00e60ac41518f3884b7010400b806f00e60b4412d82b10546428212dc07100e60c920fdc68100821c8c37d8733097e1a04355844300de01d4127845b09ae)) (q (ReplayFast.packedGroup 6 0x4296330866f090942861d79006a13f1984337848c85eb0bd417c502f8a1e5212794cf29205d36c6153899c939f0e5c4e78f2e91e723cc811498baa3a05b46d842f593160bd284cc33906fd424e1d790b2a0c31cb416e90612ced421e0be8fb4a027240c17c4eeba9f23bac80950839d1a3a241d88e8aa1030c24004507f8b9213b282ec2c105f53aae21f864500fa15e2664d3311992599a6fdcdfb090d3a6674c8eab20ba08448524da98e8259da130c2611b5259d478a507b8baa1272834d0691b0d41e622a837c916b22d480d506fa0de150a83ac72d0bde1c6c8ce906f85c6406a835d02d1d2605fc7da506582c255442bd4d95aa523652769c25f04c63b4a2f1c5e3291140ce2f181b2a03b280c76c4e91a03a40cc1d5902899fb280c80886bd1f6d32ae748817f1f651cce2698e691cba326c65542cf94061ccc16790c69993582c206802f03f132ae6558cfd195612fc664506382b6473ca298542a0c30e740b8505b811e040c0bb5043a85a1dfa2b3c567015d3ca680386bd20513a5679395ab1d25284e8178f2903023a521e5c3cb2cf5281e39696769407281c50984c114053ede7948e9502f63eda81fc5c90efd0b2621b82c8a0471454243501b82b64c02806c313187d00ee01d86c29de33bc4a7c500b851a0a4c0278677046a08e47974ad7854e0a8c56b4605858e00c21f8c6051f010b2628382c907e13cbe01882af07a93c86b3186c29e373984a7c4ae39e5e2b8a167d11f04be424a166c2cf1e363c7c1668f209fef05549de4ff39e4640741688ff29fdb3bc48264fe9887e496a41dc5df10753f8629d82952349397e2e4883b0b4a134a549ce5f1e1e051478f481b8b4a16a42968a8d152612fc40d4a93951a2a4a79cd67b0d412f6e5ed84c12dd93cd621f86470fa601f47964f33a8e2568a798d14d1e613a667558e989ba717bc6e94e519ca2038406e8e9088b310ec29495c908b13cc614a92710af53cbe1518b8a9c2f0d043794dfb887611626c5c0591b16385c71182491bf52b9615182a715c91a863508ac89e5b10c494f431b88360c6a78cc6dd11e52e063708b80859317c41644f0da8ce4f2c2bd4ef1a0221af482a4eeb8d7a586c7434a4585462912772c1c700613b86322863d044a597a76cd00d1dab40741d890289d9b2a3416a4e4b8d6a4c2a713ce271c953b2e3968763066a1bca764c20d04263fb2713c0e11c4d3aae10a820d04263a848374e999d323a86101951f1b893a66107821720c93a1e80286bd204513e627c87a5286939de10782171fed398e0228e629ceb013c10d808285a74f5474342cf85a60b3c1688fee9ce31ebc3d295d29cdf199c11a91609cc7010c7664e619b5a0b5272fc14902863d9a3d0c7b50f42577272cc04f010506f60de93aa9b97045417e82f50de2058429489571b96020a72bc3090631395606b80df1dd5394e110822705e9394674480df2019393e76a80d71d1139367278e4c951b13142608a8c9c9f037c06d8e709c9b3a4406b8ed882270abc2948113139d075621d8f3d1dda3a947c1811b0f6a380c3d081d512cd070608a82fb0de60abc0df81c10521392ea0793a71dd5075622d81d49c8b10fc2bd4ae1854e0a8c570445988b2137256dc2a705462b6a71cc11512c246743224d71a0620ec48124b078dca21ec6b882ae88731b9c21c961312060f241f38b069c6f012c04b81c1055d38ae11c92d70521389e06c8ed888eb11d4a2a4e1f80a210b40414e1d81b20374738405d80ba574a1e8d335081a0f4429441cb8096033c0e582ae9c2b052c0a18f6e9c1f3d6c7018fa891eb0a9c15188f4833301240cc4e0d82aa04ea702c5290792240a701c57b0afa14b427a8e0190f24fa402b4def82aa15ea6f6c0392635259629789649bd719cc331872b0b26165428793828f4710841e087a29bbf1da43bc4ddd8cc219bc2444dd589260044a6081ee9b8f23ac3bc42e5822a0b943794dc59b8a371c10a8207210d371e6e2907f041642926e2c209042e084c8414db9a112081c8534db582065af26d9c5c108ee259a6d8d391006136be4d680a514a936b60c284c5098232ba6d5c71f0aa9367625f8d9c93af26dc4eb8353136536a60be817f1ce909869568f20801309840044da785064d226d2d18b2579368e0ce87709a773bb424990c293a7083c10990668e4b1c9475246fd8dfa571a3c7c78f13d607344e589cd056a26d411883531a751e3e0e689cb030a1e3c4e149d190b6289c94289ad0b5228823c7c23106a621bc3c78898939f0f8c01849c9939227f24e6c9c913970afc4fe49c9870e27b2399c9cf13a227244e589cd0e66274a6d0c43509b9367e09d81ac95bb0a9c56e4d9d88c622ea35fc9090931118e340883f1066118cb8086be8a970574079854a84bb1bbc12e4d9b822a5a926ccc4e90ada149a6cbc10327c93656337866909713616285859287ff124c00894c107fd35ce04a809b052535b621e84da8c0f181c8df4139821204e26b5c15f0ae935a608a935a816f0dbc56588a5016d358e3e58ba69a7312fcb9e4d0f9a7a463c6604d038d6e5caa199c1690665317e35b8c5e99ff071c0fe4c978cc21d2a64ac169150d31ee9b78a8a98e312f45984b2f898a2cba637c69b2dbd319622786af0971231643185ba8d7702943418231088e42b40b4885b10be20cc3f2927d08ca) (q (ReplayFast.packedGroup 6 0x2a7431783cf081a4fe42444d71a9260b3a696d49920b133f60879281021e524ca18829515d34af416749b79f523e0c35e8fa492c31af4894466b936e0dac57445758cd6197c07980eb0ae920ee864909521da3e9441d8f068513431414480d91e0920ee06c81450011184e186830921c5163e7ce8f7f060a3e222bad02f270514262c785de844308842ba84398b4626b2110c5750b7e142421c822120d6562c059460b8ede19e22bac43909d9142621c85cb1b4910e621c85090a2626b42df9593052a0884059826084f309e48e145719ae24052284c641021e10e4ac990568873168c79885a3052a4af43c78221021e415c2ca918d1e6a0b3a144c60b21890886144815b044213b42bc85a30b9616fc998843f086e04ac08a82f10c2610e2110c57512c215c414485090a3241d48ec85cb1076144c0878221263210e2110c57512c215c414485090a3241d48ec85cb1076144c11084398d424152110c5190a2e1cb4309843905560884737876d08a125867988574907715d42d18f308aeb0a242ba85bf02b6043c3968961263220ec21f863d0af254d438d8b7b8a3241ba4b0c28902b620ec21f85792a6a145c28c8509087e41d4322872d20de41d43b6863d2a32199c228483b821e1e3c2ba85bf0bbd15d6087878f0512056c72284ed0a26177a1e8cea51d8e1af4761428987a20a242df8f3087a320ec14483d10e9216fc08794950f1e15d416785bf09da143c2828511292a1cb479a94930c2a1c6c8ce8d9b266d20ee14485bf29111e263c48f3c87a30a242df859485130a2432084ec8513043c14490570b9620ec35a8f0c85131e3c14484ed0b960f42479c6ff0bbd0f4608785df1d5634b49404289821e0a24382931911e61e3c087859f0ae20f443e985de91e70a2408793190f1e22d679a85de9077172c41d8295086e2dec6d1966a9077172ca3e478f8876171c4b3857a8f133d6c35e8f5685130a24320c5cb0a2b043c82b42898512190408785148c830e741bf4289852a0a2408792812926177e8a290d10d7a452a144c43b09b903460688289019915d62f785ed2a6e3552144c6b5051238aa28ac1b30a0f165482b445987060dfca0088c9057e17bc6aa89610c811146b22837e85eb3d54760817b1fbd0b3e8cf901485030a0428885050a1e377437942819e32408a13bc2e1266d043e087815b04ee15d413b958b1076043c0ad82cf0e5a167c3b08e450b261e2415988f284ef043c6fd82cf0b3e043c0ad8e450a26177c81985190e5a1da43b084390efe3cc413b91570cc2150c80d82df050109de3968dd320dd07066ca84b9116a150a089c33b047a08ec089410f859e167c27681c10ec20b3c2cf85df0e5a05cc08784a104ee0a5472f92db285a1a542c6848d067a3c6428a410f83820b3c2ef81730ec21da42cf86b30e5a09dc3828f3105ea1d143a0845102e2043c16e86710689114604a8d9508d10bd62cf94950e0a22cca8692130d661cb478c82dd02e24f8c2288d7308d212e40fc869108623cd417f427784ee0b3a0e0c2cf0b3e070441d877e83830b3c2cf81c105ea1dfc2c68e5e85eb070421d82cf095a1294250859f0bbe06cc359872d1e321dfc14a8e5f0af61c1434a81550cf24d1422c82f507da3cd217ad66725da3ce47db89ac83830b3c2cf85df03661dfc14a94950e0a0704282850f20f61d042c680b304c20bd479a94930c2a46743c7933685eb0b3c2cf8f310bbe06cca4a877f0ed24bd417a90650503141c74841c1859e167ca4a9475059e167c3bf85df1e323cc43b087690d661cb467e8f3529261a446d481c1096a1cc4140862e9b5306cc57290109ac3113c9264cfd859e167c2ef8f3119f9070678c870505260a3409f91ef0cee08e411a804f22ae0dec7c882af1c0a070267ec59f0ed206cc7784b07a00e3a240c08f1c8bbf16ac16745758876177c2ba48f39a12158a41dc77309d91cce22786950915182e7d190eb21223c142f1c145210109f6333827c8a0f3bac35e8f291d0e0eac80442cf859e41fa1e5cfe907c10b3e2e482cf0ed216bc14a80ad004a4b6c07192bd1c1a06b2167c2cf0b9216ba167c2cf0796145c2898dfb090d0f2e2e482cf0a0e0a545d581150e5a1dfc2c68695090e122c21b83e308a615ec03489030ec223ca167c5c9059e0f2a21cc5170bda418c91343cba92a20ec2f18f3128ea398476c42cf8a0e0454167815b1c8a145c178861305c6144c284872d0ec21ccc37942cf8b920f2c3b287610ed2141ca44949510760454396877f059e1414287874105ea17b4a0094a31b521bcc130878e85eb51d417a42cf9e62525414a8e9522ae20643338f351b9617ac8df8d6129320b3a1e5cdbd1e321d943b087690a0e5224a4a883b022a1dfc798874306f2281c1e5947519f90f2ea498e451e6a055478c87650ed2045439681ad079614a4a518e3725ae2c1a1e5c769035a1d943b0872d07961454305843899fb33f4a7c4dfb8bbe28ca283c5070a32144c39685c90ec2406ca448df08bab4cd41f6932e8a0f3c6c2f185d50e0a1dcc2c6942d0d2a0a5479890651e320dec6fd8bab0a0e10dc99a83ed1d9642fa2ead03f0bc60e0c3bf85d5218f3a544d6503f8bc63c6c81f87730b1a50b434a82951e6241941bd8dfb17560e7421b933507da42fe3e98ef09e3717243b4883b052a4af48328f311e35) (ReplayFast.packedGroup 6 0x3424274871d0e5a06cc6d2877f20de177c3a18b5d209a206c39683cb10761ab437f807906d134260e489ac99d71df4680843f03924a8403e80690c8a1ab4396871d0ac64d740d98da50efe1d0c4d6836916ba54342348cea9a03072437581b31fd91bae0e48d0109d206cc3be8da50e5a1c742ef906f1a1226b22a1c6eb0a853426294929b16b934066ca8c0e99d713bc2ef46eb8dc21baa493c5d71bd51176341892682b31a0422e4105820a056266ac36727b5332e1c88cca8b7f03ac2df4ccd8e064c3a4b0d33309ad0a8639782a091e700d49af46739a0212fc666466392c244822efccfd02e514261bc8172893f4124acf904083930724a368db88393127c0e485090a32177c7368e6b0cc5177e3bf872b0a2e14642b68db120de17bc7708d088a1319cc0e4849f02b6177c47992a10a1123ce3bf85df839223cc24f815b0bbd23ce24f815b254207246d88d0911e5325e36e8c9691e71cac2b146738392127c0ad8487086e145c2be41c98392169c26941c98392127c47985170efe111484f85191bf2198e29e906e8393127c21d81c8891b198c339848c91e710ec39581c90a32145c970909f1b6241ba24fcdb919d633546e988f30ada127c2d38e0491e736e46758cd509d220ec70e92bd00f223ca70ec4451b71383ea4c8e0e9c1b280c7aa8e031f4533562d38cd48bbf4a842ef4cd599aa33ac6e98e05090e415c21b953a9c0b45140878a029bf703cc26d438187aa0e026e9cceb0322415a6e5d35d25b536e66759056921b188c4864db18e3a1df26d4cea11d31369639f877e9b2b16943be4cfd8e5e4e82675c5a90ef933562d38c0e985f21e43de87c10f3a1eacb43829f11a12eae80a8edf01b2002256fc24f20290bfe9f381c505fd28ce18383051ef91e8606f87a0935f23241bf46eb8dd61bbc837411382260d324a9c6b72d6e3e4243ed12721ea0ebc868483b8e1253323eacec91fd6083c802478f872a30bc1ca8bb08c830a8c1538ade8c1b3c9c843902c8c0b074c74a41c7809e071c4e7438192060e041628604880f0144adf84071dc9180ea6786c28bc319f43418b588ba7335466845bfaa7e52d22bcc43f0c1a18f22b3c0f30bc22eaa282c43f23b10f8606d80e11dd9032e065883a879b10ec675428f81ba39520eace1d1c9d07062e984d2821f3f9c7ac817b1d8900660e0801902060754047810f289a023ca1982951466159a0eac50503820064a19815b03aa15e48f589ae83ab145c43e81d4821f168c0b840cb9f4a425418490ec80330704065808f003216fc14a80ac8033070406580192b164b6a00cc10f03820a3c1e680cb1e32180c1f0871b27ca10fc396802d05ba1c2479a80191b49180e0e0959d01950f360d285a32502524a147c1c101960f342df828e879b043c1e685c70382032c04792df0bbd0f3606581c12422043c67e428f852a4b6a065c1c1021e141432081a301960f84940828f0b7e4d8c2d781732a1a4ddc25a9398851f0f8421f905f0346121c6ca83cd2b0e0d0499786032339032e0e08641012a417c0d185050f1e16fc2d781732a1a13b414a94950d6612d428780cb2cce09f41cd81fd1e620a3a3c7c1c10c82417c0d18505021e1e3c3b687d50b3e05cc981833926ed1f56396895309d91e3e0e086410346043c3ea859f02e654343c747d58382190482f8505290a043c39681a32952121c3ea8437012a13b414a94950af64b84065816102e654349bb81dd0d811f5621b92ed07ca562c3ea92f09b2b0f8438d86ad0bde1cb42438d951e6a36942cf93349b2b121c34986032bf926be21b84868c83190428281c1021e1cb42769495135e3cd421f94931a461a4c38492810d5a1c6c2349060935f043c0e0850509da36549c08da902e6484c6d8843b25da3f8499789af199136c6359872d09725d1c940871b06820a026d4c5af1b2b168ca18810f038206940c89281292636526d2c43f0fa5141628281c11b4a168c0b94da5838214146d281729ae3398482749af8322172cac945058c8214123c7d2811f2e065498180790d6a08dc8cc45158eda385a282c4ed0a2a14442828da50382043c396878f0eda0ce44d7478f821e1e3c7988da52b264a046b845159b4a564c28a4da5821e07040d29281292606443c78d959e620b3a67ecf310bbd254e140834102e5002680a8edf12a63dd40049002935f05cc2ca83412609254e8128f750612400a1f0c43f1d56191411283e0916b4a0472541c1838219062df86408383070427645d5889e3e421b4d5b9015908864e98db883ab28cc28b8486838308842ea85af0d661cb467e876d12a607540ad8a330a2e14642898f2d0382038c24341d5852a08842ea85af0d661cb445a843b03aa11e478c8da883ab3cc445a843b044217542d784ad2b261cb467e857b02aa0da4165844f0d66043c4d78db103a926be97082611b4a0cdc1bf436984421754ac9810f25c20e0c130899f135e0da481848b59b96038c14a82210baa16bc6e5810f1e623654359872d116a35869a294ba916b358445a4dcb8baa564ca4a8295044216bc227810f05660b3c79a83ed2c8536a69a294909b4b41a433c847716b9368e0bd817d1d7133f611085d5021e4a04a4992ed2926564c664c6a120b11756798810f292a50c414a85ab044233f43b6876f033a0e7c6b893310baa332479a83210d26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ec7e2448d896e251424685428fdb19fc3f646638cc642f2609cd6101650f463c48c1307a1365606b88269af338547924d7181ae3b7a6b3c6dd0dda38d402c4d2d80b20f5c6ee4d09855e15da680c31314ed33ae47f834c98c3408479382d11fe92d4eb5d8576951b42bc87e83af21b1260636e86ef0dda26024e7c6ef1a7e0bf2356c6ad197918ee5fb855917fd072654681c882f323340bc9012896f01641eb909e869352e41a4823d139d052e0a3814b029a3c42138c4b704e10c0e31d903485e70bcc01483028d5b156465a41018d5a409c8509016810f0c1c080405d810e0172597c2af26d600c2590cb21165e2d4a1fac3f707ea0204acb4c2f8ab2288260cc14718312dee0778b7b24a930660a68f66982b00e401b8ff0933326648078edb203e3dbc2f18ffe96f74d142364ad5a2923e9c297913c958f1124a814ac58a5e2092542c6e50a410f2e31883ca8c4b189435c49e58e261c544f346518ca218fa4ecc07b2e2509be1378672935f2fe42ac8c029333403c06c8eda92ff19e4adc8c6092ab07dc148494f8d364852493c69b0e26485248cc9bd13ca2764ab28a1a920755944d048959ee2411c297905086a30ae41a88894912f32e40ac8b4090c31a6cb60484195022a141ec8a7c907735e468d85591a5d206e1378d668a072104281472580fe5c1237fc21113311ab635683ad07564012356d01907624022345cf4f1fae05ec75d467399b612f46864629912e40822bed01101ba3a4a20cc4190926000229fc399055514e634584bd114d144638a89188a0b486490d8736898745648b9448b8626239a22ccacb10c50d76489838b116e003a114d3ed1d89072654a84bd1541025604a81c90bde544c282821f045209dc2d4856d06ba1d142f685ef0d590d761558d3f0dc61bbc64b92291c220decaac82fa845317b42f7877f0b521a84b26421f8efa37da0e4c0950a221cac0e484c30ada13a42b787052a2608a41ae92e12632095410f853f0a7a169c9d8906f0bbe4abc707435d9b2a0722114c0952a261444261870509d215b40e4872b0e921d142c685130a1e095411492f5276214f42d385df255e34b20e4c5110e56072404a85390a7e14f42be85a908b2130c2b6856f0e0a2dec29491cb0bbe544c1ae825516ba38321aec72b07c61a54970835d0ed2457ca54848b109e114c22a890306f515f628881c9012a130ca89877d25c235c222cc4c30a22163404a8e610e8a4d640e4904e845308a42828f370e3e1162288c4c309d214f44d78382898709dc04a435d8d6a0aaa13bd14d26ba49c42be426f898619cc2608cb28393025421d8929293607242d2914d0efa10ec4aa422584de09ec33c41c9812a10ec49484bb069e169411282990aae072456a8ac510c23052112c0950876169c494403b8cfe00ea0e4c67f0e7222b4457883f0f161b0c2dc869b158d02560e4907b012a08946aa84451bed089604a897f183206e46fb40958392089428784e90a2202540af881b28da06e403c892706ba1bfc38f86f30c5216543a482768c53144449386f300ce1114287858d0aea09f434983210cf2366c83c44c3898a19ca12fd2c104be098c77343ff8f7e21e2115d17511a1089604a881b02be4a820e0c41b07fd05567a88ebd02f63f6207bc7251e7902560e4907b044a206c0e480951b961444287959d01ee1c7c26140f78392089404a8dcb09d2144467e808f1bf2586204ac1c9044a206c21f8e1102aa1444274850f01ee1c7c04a85de81ef10fc77094771fd21b0204ac1550392144440d85a90ade13a4112843f0e3e33f431485950e561d2416e967702ee1ac43578095038203dcae5822b07462b7a314c1c90b1a0dfa0aac2250392055440d843f254201f4322871f0b261d1c29c85de82ab07242c8881b087e4a840aa81c9044a3844296845b034620ea112c1c920f608922bcc40b18c9130e31e86930af109de13b861488b3185413b86f2844b206c21f81c91c22130c78186290a2213a428784590b2a14f439587490de6089430a864700f202ca22cc50f09d2144421f858d090615e438f84588c5358542c8847f0906164c39587470c2a08948e544c3903610fc0e48e110a7e130c2b78fb91e563dd49588e02898714fc40d843f039238449508161028214b480a8f2b204a3a5c7ba88790426011431487c108b6253c4b384c3209d10061e084190801303e35b83a295d341046ea9048844b089413b46298a5a405474b80dd0c5128be43c813101fe3c52314cf2b1d2e3ee43148f74907740547958e971eea30bc76f43a9866e0ea240dca2f088a14fc517843b03923c0c708883b15d2143c296881a95d328bc60785a715d1206e40d8f7495d328bc21d81c92b2220ec9ae8c0f09ba11c49d8859325ea3322517c53f107628bca3682ce945f20ec4db81c907a228bc574856d0ade144c3c482cf1c060644609c17b18252ba641d935d15d128be0e4883b07a214f429c89b7145e14442b6856f0a26177c3c48c1302f6380a517d35d2cd60b3a41dd07b0391209643c800d0f810006029879500021e143d48825017207bc780481b84e6011474b8f2b20b24054820814310f2085406e8a2e8c5321e494b95dc879718a4a4c421f8dfe18f410f922a839307241e586eb8366415a1e5c3cb039217bc2f6863d0d5b1a8473443cb83921bac680877d19d6) (ReplayFast.packedGroup 6 0x1c9c27283752e36488c45786c9115e192c8b3871916110dd62728bf3166e310c346871906e91b3e1b78c168d931e0457d46c7864a1cd405b8be7271e22948ac8c39071e52ac676468f864a1b1c6a38d112e36488c4578b670d1e2ec2363c0b70e6a1b1a347c4490e4e1a346b2868f0d92216c91c46c7971a1e3459544d989b2258a325c8af0df64c74325879a8d1f359436391ba864b356c6ae868f0d9e33dc39493a906491b3e67b836f0da622dc3c388bb107e1a9c0c292bb169e227c6a7468f80161ddc367868f112e1ca635388a522b24b74500468f857e32a4674836f277e1c4c45291592d422e3c1cc95b72b3a1a3c3f08ebc8da74b7469946cf9aba1ddc00586d30e520e1445188b70f0e21343678c06909b2134451c6a725ba228c8fb47298e52312c1c78acc8e531ca41b786d325ba22dc3c392bb0706547488193a9071e2e4c602870917e92e4e45b878722ce2c0a566c31d2a42438a394c36f0da61a9c3948bfb197248cc4529159140348d462546d399ea2fa437d94f1114a4564369498d959a1c346284955ab6e058c67884e50b02488c45e870d1881231e1b596d71726481c1c8829d22dd1e363c687151871228e38a8c4a864b2ce419291f2912f0dbc3c08ba1169922362458c50909b353445b47e78c6239b23f0c38f18751ca696e88b70f0e2e849eb46d3a46e30ea367c45718111b3605880b301c6009403b8d9e8d771ac4149468f995202945964659983e1bec6c1400b85aa16840054503846257d43f09247230a228a270c4470d1e0d7c32c435b86be5b22199c25b29d905d68c78d5080170b542d1800b02ea31f464e8c870d4e1c4c3ab88b7242e5c6c6474175801631fc6488ca108921a74ad78c8880170b542d1817505aa327c19984e100162804b86835b1a5e35740b4963310be1f3c93e884d2c9e33721adccf319f62cdc65981692cda3952005c1151a5e5c7c1aa85030d3a193c1ad81692c66112442f800b24fa2134584435b86aa2d446638231054e0d6a327cd211a362cfc65b84e51a71140e67d8ce719661aec59b44e1830a1a6c28184e1118e193c2c5888c8c9f1a6c44b86cd09c63812270c5030d36138496e838b0da62552281c69b191633ba1adc7e72be90cce1998d2f1a220d546ae81692c66217c3e7927d0d9e140a199c33319de138469981692c662ffc42f87cf06b61b3a270c6a71a290cce38983330c9e13846048e051319193e5f28bf506a31a9c36943338c9e0d6c15c83330e021ca467b871307160d44b6e47298e2605a4394433385720ccc68e498d974e2fa2327c98d1a6a351a281c84d17850f661ec85030c9d263634d8c85131a1b4c6994d158da634524c6c69b131a2d5c6b18c08931b1c4c34d8d1f131a488c45e8d7a990b33bc1aa8c849c970d7c35d4d7b871647da1a8c351116d358e1ad838b0db1327e0c28c9f1a221a746ae8d4716ce05a4224800b131934d66888d5d131a217c93e884d18d5327e0ba82d50b121a6c64f8cef111b2234369c16908921b4a446c69b1682225c1aa838b04620a9c34189350d2a2234651d4e70d8602842209710993f327c463d2dd116e22fc90b8815131a0e2c4638b4e993f1a6c645cb570d362cb41af8231071650a44634c859ac633da366c6cd1a6632f43478b4488c712fc2314c798e2a313a5d3c3551ac5280604e8d2a92ab22fc40a88c716711f9e3f39202913f575497647fd918e2c7a32cc6c70cb101060b48040846b08d44aa47ed9d8a44540c08f5886670e2c1994041870e01023e5c38702d2392a0bac1750e77168416a46d58e26322205bc71309ca02da369c3550f965374708406f9af60e2c037889f23b60cb232cc6d30d9a1b5432c85848e6b0dbc282417585aa168c0ba41ebae3607ac3fe41d798ae5c6c61f417582ea075c6468d371a920d8c6a18c530e76461442641d783ae34d467886a7191631441c987151c9e47da0ebc1d71a62321c67683630a09075e33f81d7190a487463c41d786c6075c2828d3283af0d8c61c8ce907261c540b48e8682eb05d439a8d131946357c4c6885f24fa075a39aca011a22061433f8c171ab905d60ba8c9f06aa1f2c5d38d5a8c5f1ac40fb862e82eb05d439a867f0d365cc4903473598fa323c1b7873482eb0e2c1b1871302ea1fb467a86a712351fb63f691f89d0f19fc34d91f924f222dc36591aa9cdb4bb46a8473b914a2e8239ac7130d4e495a1e7c87b0e3617bc3968695079e5a02229d14d02490f3e2c687050bde0f3c22981f7072e473c68446d7aea61b5a196c32d2c411b5e0b493130dad1c2634987088daf1cd4452924702d2160c2c0865b0dae1cea391c7190e450dd637d83750e6a1c8c45286572c2120d6b9d88352405397e22491e52e351c261f687092b81224645c88b7263e220a35fc44f0d7d22364488815118d0d4627083508e53139444686598e5219624c6c1691319395627296e09c9f459442649818dc62602725c4e50081391670e92ae9c6f1d7c09246af8d5e1c821a8c70106a138d601391d5052538765ae874504c138461c592592489383e2c687329c1b49f44588ba09c0b0e2ca124e038a2644526fcc49309f137ae3788cea9bbb010c27c4dd39d7a42f406e8db88bc703642f14dcb9f9a3d140bd8eb09b7342f47ce8eff21c6178c8474da5875e437a6cdcebb02fe3f5a25bcea71e7e)) (q (ReplayFast.packedGroup 6 0xcc415a827318362f4c5f18c0d06aa1314489923e84e70cc415a83cd06620d9c3848331056a0d9c13982d8856b0cc493092e1056a2f4c5fc89af10aa303215ac2b50cb90cc6930846506621aaa232d2e10da2193c2328c80879b327463b83cd098a49ba38bcf210b791c266ac81690da6319a36cc64f1a4234ac4be8ce68da70e1c18994788da31c4c3688bcd179213942ac8acb11891b465d3838b0d9b4d545fa46ab8d562e9c5e7861b17891aae603861b17b119763278c82856b0d9c15c864f1a420ad459f464f90561564433446586ce2e9c1c5864f0c7e1b6445b865d167109ce26286810b7a21a44328833107e244c1398b5108ca194c4af42d998ee2c9c16c8cc686630d9c24583310c3630a4327c713174e0e2c5a686d10eb5186e4c796be86630d9c24587130c362c8c63983311985186eb5f88bf102a308c5d3838b0ff917ee2fd904f27da261a2fdc191209d137e8859142899b133465384c519d913362608cba897b1564671446382c6258a14fc29f0075101e25e8cd887b3328415c83d886e333746ae895d1b050cc61b88231057205a43ff833087b335746c1865909ca05a439b81d111410f368ac92470fd231da192cb9f1aae1c5c5a6431bab3a4fb436642d985720ad611881690662201ca9741c782da357c5a88c0d1ab2459c45688ab254a20fc411882b1a421c2415a8d51174617ec4bd963b065e4c1c3188d5302de1b9c20381c6856b4cec3f3845c84e70ad45a84265aa92043a07ac1632c75033e005801b00ca1cec1a780cf04e64b8418d80f5064a061413284492e7e0b62132ccef0d365d0465740f5969e061467b82a71d36331405284bf1d4a3b0c36480f5079a099218dcd5d16ce34446a384e506350c9619283d915e2122c58043d98d4e5d0457586a72e82122c57f432596622cac49d8b1c8147028c698427380ca033c005873b04e60f640a083ef064a1a9c95b9223117a07943ab4325864a04645f74325864a0a9c0c243efab7a338c224974b116e485c2bf84e51a2d05060a08b3287b32d3c68f8c09030a0a9c08c83259eb21b2486842738e7635746888d471a5e5c6c42c87f1183e3354635417582ea09cc6828bf319662cdc8c78ce682835cd45a240cf85aa006c2c4858b0e760dd4067844902821a9cad78b45030a0b6641a8cbc82830b64139970902820c6e0c28d3919b905062248b47164e2d8cb8d869d08c6216a067c00b00361cec16a80650b1616241ba87470e920f6468883252a921b24394812b02524aac03f807d00ee0504016802b004a1d7c26b80cf07de1034af281e129f6394451c8053170e191c6e2831b059e13321ecc4df166d0dd667b8375030a20d4662437596a20f641ba432589be0c946708bed195a457442c87f119aa30f2192c69b054e186c1928ca717aa5b0408c81631e7a171412a92ae864b0a9c49380a517ce0464192461b99be5d0465244df96622c74594892716550f663538b4d163e2d042218d9d25b90dd65a68af3163e2d6459c8b41097e1c0408c83d8864b3cf412a8e7a85b3193c6954273a7e2193cb84827305b25c6c42c8d390fe22f8c66a8c3485b3343c6014273942a2bec5a38b2716b2046425f83d880cb0b5403283752c8d019616a85d10d56002c00d87450da60e643cd87cd00ca074c3c640658016006c16a87450d561b4c3cd87cd07320194add86c90c5101963a29011064a4534933838f04e640840b181e5277a2c14a908a930c3617242e681a31c9a413473181850d361d5c45d88b7107e485c16c82170852019422496070b0a137c272857718891f361cc875f0f9a038c0d6813b229a40423e6ce1d0d9240423cdc00b00361d1435586d307320c7414c86288f1b4b6ca0386288da71b4c00d82ab0fed1b4e1a786d303091ca6058971d01651b4e56b82a70546122c56c46c98556453471b46ab85aa1aac00d46c7a29a18a2355c74503ea0c742e8902082eb2d446068cc702ea34820f6c39103d91a3e14e8b428c970c7456f437586ce0dac57b432596ba0ce481b42d787224f7c8eb92a6856b029466341e58e2631e200dc2d50b42006a0a4c38305561e6485b40a396822fecab28c4a80370b542d1801b1b06002c051801b064a052415f95b702c607944c68cf083cb028c00583250036052415f95b702c6139456382bf12a9052600d8149064a006c00580a30eee0b54b9a871309ca0e645f88d0b0d365afcb6095af02c6111cadb8cb1056a3104448838f19ca161c89340a380360c943bb82d50146344c6c08bb30d56352439382a316d20aac341822f1c4a397a051d6d7014633c45cd8d4107220a8c92288bb116e20fc90b91e3256e32fc68c85871565028eb6b88770145060e0b188e2829330041b3888c8147231c59a401b864a002c347801b03ca028c15f95b72b8a0d3c6798d4302c611249b88ba081470afcadb81632b8a0d3c051971b244622bcae2834f17421e045b140a392b2256c59b8d0d0d1a13941538781115a229445788b10fca20fc92387cd102a54446ba865b0ca62264129920d0d860844051842900ca060c0a483bc83cb002c05b8735057e56dc0b195c5069e2cac3c081e51149006e005868f073208dc19286c72c8a0e0c1fe8163260e547415a8375180633cc5a38c5308921a348b38313003622b416b8d1b106634f43848cc12406350a1bad307056a) (ReplayFast.packedGroup 6 0x36948814269aa0e09a47ea411386e201940a085a30322065c0ce81e729121cb41c1858d0e0a260415a924b02260dea1bacf3b1e820ebc345437180ca168c0ce88a906ce0dc4478946f2206437c1d790b6811b17c42f78e291b9238f420a808d01450dc603281410b46410a1aed5b92bdd0b4e86d83af21fd0ade1b3837d0b263f4c7a581192a950ad60ab930084d3368c7a6414180ca05040ebc5a305a905261898c48828316dc0a082690292134c26681d71152028c876414984d205042db814906ce134c26682731152028c32a4273a09a1d148144269828216dc13984d3056a22a46d6826921d90ad62db84d31b5a413a139c1410b6e05241b384d304e622a415a8dad0e8a09a486c42b58b6e22a42698dad04d243aa139c5b709a60d9c13987451b5a40a2139c5b709a636b48264269862654846d68c93187d075e2db84d3099a413a0e3c38707122e2c5c141498282006c2db84d306ce16540a481c706fa4434266840703ad071e00d8141029216dc2ca84d300ca0e740e38cbf1a82133467886810d3a451482687170eca066c14c82a323de2e6a0e3c149003616dc2ca814109a6075c20381c683af33e468582cd1961052600d85b70b2a05042698149099a071e3bf914482eb1c947bd4149803616dc2ca938f114a491c37d814106ce0c740eb82b706261c6430784e5198a14e467b41418b560192051c313189d01960a080a302922f4c0328c2106de303432c86d6829301940518141180630841b78c0d18362e8445288b1248e2054a978163178605245bc8399046e59120a4c2a32be505060518065003616dc1b381411a6e352437d86d7191a1dec1c1814920620644b1d414180ca028c1b38371014609a49c788b1102a22949238175028209cc272888b0c9a195c3918c6a82830504032801b014616dc1cc963b2a3a058ca9781c70b5909ceb20917b18b509a60a080650036028c0ba85b706ce1de4818819d24da440c7e092a282eb01941c1414180ca028c1b383d881470194051814102ea09a41b780b717b24efc45291590e1a2eea134cbe118164a1491188bd0e1a2f020a0c0a300ca30045fd836f10ae05020bac0a302ea0dbc05b891d180d05d638980650036028c0ba8c0b09ca2b2c43185bb0b7a109c2ae8af918165cd438984e51596202c22d8bc117e224ac497838f11ce0c5c1dc829901c247c4948973716ed05d6067817517f60d745e5417584d202dc0ba8bcc84d32f445d38c0a82eb1c4c1c5891b24a2192445b878729a105063868bb8819f0d541b78bd0814701941c183670916033c0a0938f0df6229492380a318962c044358ccb02c658ec5bf40a3aa02028a0a0c06506ce122c63440cf86ce122c067938f114a45648c284ff184e02dc61240cf98b231445d38c2c8147247462a40658146019416a80cf240a56a439d918d02ea028c16a873b00ca033c13495a9240a31bc1ba814104e62ff45f3883517ad09cead7974108922f520a0c141169d09a61b380a305aa019406795a9240a002c39d837507de04647a692ab0d9255242b841e780ce0f1a0c4c4ed2055059e35680a52905028e05181670312300c60d8c0d12fa0b345f98be305b22de434f82a315f60dac341871709762f0c1c691551022204c3f2878b2e6616ec0508e0f135d06260b380a303ce350c6ac826919b64a1442f92470f9e205443183670b7a19cc0c48bad18ce0c4c1c683b68313336c1b391f1065e0a6412a821b2b662d8c1de9745014a062418882d284d3059c0f38d430c9e34ac2db887483cf0d9c0b380a303ce09a45ce827319821a0426295e710e509ce0b381e7014609a45ce82a306ce16dc62982b706260ef440787f1113621d468d42698b6e0e6415a91f1065e0b6410d8cc1168e0c6c9399745098a1f420f3c36702ce079c139826919ba0b362628cd684d32e8c6638681098a09a2139c1670b6e193c43a8d2e84d3590443941e782ce028c2db81e70b5a47c4197821b24e6453436495b32e8a49941668ff318c225cc3a294fe83cf059c05185b705b221d436c4167814609cc0b38bfd17f61a6c15c8be703ce2dc4b9b836b15e1079e8f8829905b22f5c34083cc82cf0614139869b2d7e22ec45e87eb0f16130c30d88612b5e5d042dd85bd02ce059432d844b0ab61574263865d1242247c5b68391054609a40f38bb48cbb5afc45e878b0b76156445f88150cba0e3c355834f06d650b457746ab95ae0ee232ecbb716d62014a16461bad7e22ec41f869b16e60e44b9b82a3069e5bcc5ec942d0d99130eb5f88bb107e1a6c13980a3098625f4ba08bdf0d2a1afc5f744c38d360ad48f882992de62f6416cc6950d7d0ad62db85ac84e70d9c15a827301460ad41b3848b101a0b645bf869b189630c415c8681098a30e48f882990e2d119615386830e2d0f36262871685b31a5415a83670146122c4068c4b05722dfc35f8c38856b06141b3848b056a186c61942b58d2a5afc45e878b101a0d9c245864f014616dc2de84c110ea1a6c62395af08822df44848499186d09ce2458c4c814709cc0518c03191a34dc1b3816905b1028e13980a317fa321c698836706b9028e139869b01462f2c5fd8355122622dc3ae40a384e60d9c05182b4857313042de886510c6485c26140a386ce1a6c13982b9014605a4708433192ce3dea16cc6d318a50ad62458c2484e7))) (q (q (ReplayFast.packedGroup 6 0x3cdc31686b901ea13621bec0d90d9200142d480cf800a169c0a0837d019d0366002859d01b11cde2c9905681b31cdc6ec80050b4e49b40cd8197033a37ec1c18141078e3f547cc8efb21be42dc88180d901fe098c043860fa2ea55f2067c0cf0c1e437a39bc141000a16a42b88725800a0d3c0a085a70c1e4092391c1410ae11c6670d81808e1b164c30640b5ac9a35dc05a417d82fa3ee20c0d0311d2e060479547099ae23a5a37dcf7510f23caa36ccf591fce05f488a4425828a109236bc6ab2191193e2f7871f0569146639593f30a3225a464b864e8d5b23040a08fb920923dd48128e970d5a051407f82130066414c4a594728da71e2443c89b68da33cf443c8f828d9b3ee45748ede8d5b05044b4905688333e847cf8ed108323e92355d0c31dda43046ea8fc28bc73e9c84b90f521a2178c785468b883a108c89640099c4e2a4c00446738e524b84094466b8aaa1edc290465d8cba05fc0c08f168cbb39e40be8e828cb3188c836465580d213ba094c12b025201dcb04464f8a7a406a31dd0dd1f9205fc75644d983ea130c38a84d88c3719dc11e8f2e81c30384745460faa4207d42038505183917c6ac68f1e81c305fc7d640d981b2038477c45bd983226622b5c72f153d14e6572818489ff56dc11b828d0d7633fa0f6c1ed175905260a48bf689bf0e3c5c244d98e22318a261d52103ea136420344a9a1763bf48708f9b0bc64232246c1ed0f3109a603a838b04d1122e24580451ee1122e79390511ee200d492f87bb145d120634a959c884b0c1c3424407a01a2fba046c0e901190fbe70a8d79028e3c3a1e7c3d3079e4504212912e86e30dc47d543e987d2412c211903a87d3109c210903c87a7109c1e943d9830a1304688408d895202321e9c421085244d21e7c423085644c2021c04500863b3a1e6cfd11d6a05ec7a443c787fa4a721dec427084244121dbc185098231fa1c4cfcf1e8e05ec759437182fa3c721aeccab04e5050600281410b3a1df217ac21d23a90b4e14680eb2bde4d1471a4281931e003a137c61d0d7109a6137881a83133ecc0be8f22819f0d9c06741418b520012046c42f09b501961aa866a800b01940eb80650b560504046800504d20e740d28189063a3ee4169902484d301942d58141011a00141b8826927a20c740cf9039204a3dd45ff952117de0c1c1ae426984d20bd41404371828202340028189063a40e4812838717fe54841ae8bee85eb0aac9e3428196ea2dc45b9897d16dd050603281d705ea01940a0808d000a16ac0c8819b032e06742db88a904964a041a7948906e206249e882ab03fe4fdc31d92e102ea0a04065437186e2302431d891325c2219414085bc86e33f9416990f085eb01942db88a9011a00142d58191033a4f3c0c483551faa437c169c1692a41050600d8141000a023403285ab063a40945ff952117de25f40c241418706006c002808d00ca16ac0c8819d279e033c0c491031faa0e1c0b48bba811b023400280650b5605041b5826995ea2bc4576897d15e506265e78bcb178e25f45e6414180ca05042d5808d0b6e00140c484d3050209cc0c88141000a023403285ab0b6e0624269828104e6522426f863b0e0a22a432a87690ec21cb41348dbd223a39741d782b5218a095417a42698282001404680650b5616dc0c484d3050209cca4484df0c761c1445487690eca1d8439683711c761d0415a8268850316dc5ed8bdc84d32a347a38fcf01e205ec70c8eb28313050404685b7000a09a49368189050217bc2f680b50c7a37d2140c1410e7e1d14046819f0b6e49b40d18e630d2a01943b487650ec216ac39684692cee0b7419f833d19fa19e4afb83d3063a18a48af884f0d923ccc155902100622a4c140904d090e09641e78297037e0fa499a91d9208a39dc76e8e931bf2411a0c4c5b7285a18ec0c44269828201943b48765011a001439682d304d21bbc33894c884d30504032872d000a02343b2876905a61cfc3a286950ec216ac2db8269063a18a48af8e1d091a408446093012cf601fc9e582750ad640dc8dc889514662ee2134c14100ca1cb4002808d0eca1da4169873f0ec20ad42db824b11521d14134868b1e820ebcba28f3a84d316dca4488a90e8a1a548af82690c76448c87783af1a890b4e2db942d0c7613b471e8fd120564444454954905a63d24858817b056e3ad21b8c5b7000a40b4454819721ba44047ca8307177d0d764be8bbc856f03b46b0426986ba120c2408522828349d4046c06505aa1dcc00d400580ca16ac2d182d5000a0c74046831d028201942d1800505aa0d9c15b838304d25c5a15bc36704d2405a0a0c00500ca168c16a85ab063a0504046c08d2049050618e800500ca168c16a85ab0282410c1c1858d204202361898185014654844be8c3e800b01942d182d50b560504a4488a90322066c0cb819d000a023494082b701d606e403f841304ae09a48788ef521d243b499e849319dd0adeaa488a904d2044e7a18fcb02f63aba046d54911521cb43b28269011a0e0c3a28f4101d606e412b811310724292089c0eb0d2a1cb41b4408daa92092c454948906ce0234089869506ba12da134c3130146193c624411386ce164c15b90dd1e960d1c99b8c10800b01942d1819d032222a4a44814106ce044c36d86e50ec24b841c1826902ae06e409280f1000a) (ReplayFast.packedGroup 6 0x1ca41e387650ec252ec095807726890f1e1e38005036640c2305c38300020c7400281b301eb0d0407a451d800a06cc3bc80050a39178e00285bd8366147618e851c8a6f00141a0451d868240920f1c77f000a0c741a090f48003018406c872f000a14742de93e50002078c29b873d0ec20b7229bc48126f24784237853683c7001406c80610a3a16f400081b30efa074c96d94070ae100069f281110212365ca868e1b090206cc39780e3067e074c3a387450bbe389cace92db25c211fca5d807b00f2501c9ae95c10ed6191c0f18a930b6616c41e78da9281a1244259852d00020d0487445bd80c214742408005036603642f187512a66074c2de45e383661cbc19c81d32b3a4b6c34a94070bc6415c39f87650ec2183a2f1c77d15bd16f68169011075a40da28ec0050efe147418e8341078e437a29bc72f0686182a28ec77f00c2074c06c8339000a12760d9864a88db120c236406180c200140d9831d06824084070849d0366409227fc5bd17550c1627f8307060a3d8a27fcf6b06123ff2095c12b0a3a4c02257d5c3200d0d066808a6c81c3038480b433d828a05347b7422194ee1c54569421f895a4b9a030c0d9000a06cc03086ef0ce219a43718df1043e08841a287691bed088619c849d0ee1018606c872f000a178c11080610e7a1d043be87610eca14da030c33d000a06cc0c091af235a0182110c77f0bc6164c2ca833d000a06cc06c83410302230408191af235a545c28d850b27c650f403e8221113a1acc12b848e84430d1437385b30b6208842aa8cff09660a5c15585708683178c2c9833d000a06cc06c872f0682060408191af0a3a142c0a993e30de61db427f83a6867b00142f181b301b20ce41c18745067a16cc2d7871d245212ba19ec0d90bc60e0c3a28339000a06cc19e86b7095f0aac325433d8bc60e0c3a480d9067e1cbc3988005036617c472687470e8a0ce419e856b02a612bc08481030c26169418e81cf0c5b525414a82b315bd184e00281b31c9a036439785b12396073a2f8c4a1095615aa2f1c0050366178c74a91af2a8e17c440c942d2c2e259c8a69055209a404435e81848be31dfc82b45e381b21cbc00283830bc617c43b087430e7e1d94307c2dd02a615aa2f8c0050dd5178e00281b30efa415a2a9d14d15bd14660d98ade89f3083c27c451181e6469227fc72f0b6216cc8d484990d6e36cc25c44ef88ee11ac2b540d9800a06cc032837b1bc60dec2618005036613bc288872b01b250b434a81290c1a05f43be87690eca56e415b84ff01590366288872b09de0dec261800503661ca430680d90efa1d043b2964a8a230dec032800503661dfc81844ef86f60194261800503663794130906b0a32144409a873d09dd144600281b309860dec28c826100ca379438285110efa0c743b487612602453408045198efe04d2288c37b000a06cc261813489ff501c08044efac6a137e3b0877c89b3423c3098f9c839f4c5c0e744d5874a2b7a261c00502e512de3b08765140d0f4e97083d282fb40c40be8f2a891b10d426a43d187a20612241c4ab1bf5103e30f8c6488174c9424f437186e2401a1e9c70526324c9a0f6cecd158100f653081ed0079025604a8018826b04d4818437d9b5e2a5a141c1850c7a3322137c65d096d08862058daa83eb0a0c39841ed8d4206120edc4f1069907564c5816f0061073e8228f2b1dbe3dd49928825209105960f684c115b5055606b86fe82970b74b0e4005863a00120a0d507255d03d62f89016816b083c10b907c80c345342b8400582aa00140a080b50b3a169c030926d0336065c0ce80f52cf2092c16281db09fe07e411080530b521cac29695492cde033c9fb80eb015a02cc9a2814b0d2a0d3437086e70dde1bc43a585552b72373423f826f1246032c1e983e11b721e143dd86d10da612320aac005028202d42ce85a700c249b40cd8197033a03d412582c52cf213fc0fc8dd90b521cac29692e10e0a05d49f680cb019e374c0ab864f024a00b42f1840f0a361aac12f8ae303d9044e186908881eb050400285a90b4e01840ce819706f601948818f9921be0c1c0fa8c2b18ae073c61f40cf81ee044c1d7815480c3033c00285a70b5202d4395814103aa01840b28163034a05bc36490250302415c81c80f503ea136419e874707220e3c38785ef2352137c67e89370c5e13ba0b2c141016a00142d485a7019e075403082990a5a4abc812813511821464203952103ea3ee47ba905302ca030c3e187df06920e141c882c5035a154c5d78ff9037a400a1a4d16f2479018696f82550ce6009c97090250aa60524203952103ea138c2888ff900c23caa0eac14101b104d6b6c8fb881b30dec0329030819f03643918005016a1cac0a080cf1bee2b7c0d581a5066a014c0ea9057255e1d1c8d486ad202903d6261902481b3050400285a70b3a415c8128dcd05aa101c82784c10309033e1bd8722816b02d400285a9032e1c9400280b50a9e06a40cb819f0b3a16a44608135009a183438685950692033a05ac383000a16742d380d9028214b405a946f01e23764936819b04b206e449483c702ae3d347cc8efb221e3f5443c80db0c1d02d600285a90b3a169c06c814106fa409482b81810b26165494c80ed08fe11bc24184e9016a0c84067872f268a19e457386e12a0e366449c856f1cea)) (q (ReplayFast.packedGroup 6 0x102c17182f105da46a4b24807f00fa01dcb0b932f182602b43b786b5004e07e401e440bae4a2ab21f6c5a5012a14ec9928aa0879f13b43219052878f093c11592e100024bcc0308115255e0ba417182f1272a133481290530c8614b48d490491f723a5c7ba8ff9083a35c407f94630f82030a199d45728fe5162115c13700c2000411585a50e3a0a1c92a81c9209d0a1e957905705c64edc2c8422b849e04dc14385af0d6608acb254287800204dc0308115255e415c17482e3272a133481290530c86142c379876d20723dd4141c30714ed093e09b806106fe000415f9171055640540d1ca4514a504de000811503460de42d881370d2a16cc227828305d20b8c8d4824f04e21352127c44f074a088452a8ad3030a1a6c9298683117620fc1278f9114de0aac52290bc849f12ec12786c28507068c00081370b66018495780e30b624bcc6e6857908fe1a5408a819f05c259241414137a0ae16440d180010b62415c3a4813705c60bc428d9649078d04de0d190570e92018495780e31b9a02c412a80b32c96009c012807700f24ffc09b81eda3aa00220d1c06120ae000408a837f057e16c48d48507033e14b40d1859283a711dca3895a30cf20a1c27f41a388b613d4855851b0922127a0cfd1a90a5a4abc071814b9b9a11fc366904e824715442a488c880c3000408a806105d20b8c1788123239646a40a581a50346067c2d481d306f2416c82b81ed25c2154ca2441ed8b22146c81c8e971eea3b7c8128ff920a64104824949d1ae2083c8d041d38296048c000806105d20b8c0d285a7034604548d4852d20ae16542c9851b09ea116c0f6840a82a73de410784188297048c030800105d2052c38e936302e648a4155851882970004284814b06fe0184081815300020b8c08a81232352415c28d93e50b2a4f8c2d9858f091e12e2091c0610206000417181150246074c39b837906661bcc3b596bd04571d2482b41d380c2048ca24807725b601f403f810300020bc408a873706f2415c3a4857b0b2216b412d96bd236612ac32281072cfd052e030944900020ba484c855282470184081800105c604540e9812306f2415c28587490de61dacb5e41238296074c0d29281034600040308123277a0bc417182e9022a0dfc19f90571b0a133428d85950de60c843b594bb09de2e1c8128e4d067a014c31e83cf016a1e543d48adf05563a5c76f825911a107b67998ade83a70004030810305c604540e9837920ae142c3a485ad0de61abcb5e41d38296068c0d2800100c2048c9de82f105c60ba408a837f0b5a415c266851b0b2a163c0f681d315bd07b6812833d0b5a12440298adf05563a5c76f8ff907d2096427c414b800214240a541c9839207b20a5c5b100c2000417890992502415c2ca832105050186000811520ae0184115814b01c6023c0e9959d25b611fca2f807900ee4ef41f6859306f205cca5381a50c1622d411f43eda5b60a5403d921101c6074c713959d25c2149c84c86e525024b440e7422b8b521c740b988c906f213a42c9414b80c2415c000814b0b2613b41bc817304b606940d185ab05aa4a0420a90531dbe41240c29483097a124c24a846482970184000814b06f24b840b985ab09a639842fd414b89ea018482b8001022a0b2c1bf90990b2a052c0d1819f20723dd47958e971dbe050c07d811f0f5e1e943dd88d1071a04ba0a5c5af2d624e0435986e50ad611f4293949528ea18b2030d057000204541f681a50346067c03083790e92529c11581d32b3a4b6c908847f28be052c03c80d5081e1c7c9ff81fd051a1e3c6dc440f80f201ec00081150b5a103c8b093ff05f5103e2078ee084570184000837907da067c0d181a5207217c4296822a8be30fb40d29039000201841bc82d50be213b4829883b071632042ac8c888be316b424883ed033e3dd400081a3059613d47958e971dbe050c07d8e71023d0d16146862712a508aea4e8e971dbe08ac37d406187da067c0d19057000204541bf85950b260afc19f85f125b6484423f94bb01aa01842d68295068917c61bf8001057e415c2c9859507da067c0d181150be246a48e592bf08e239340e745f1a0ae0fb42ca837f067e06942d685f105561afca118693237e556436045f18b5a164c2ca837f034a058c1a78001202a47c4969879903ca2b7c173832111261ce4452924722b221ac92983248b1f11dc2f843eda0ae000408a81730b620afc1bc91cb0b2a164c95f83ed078d0b3e27f858f059e1884b6142cf859e06122c7c46b08ee19e425586248227163c18381128c1f0c1c7d3460b8e5a000408a959d02961d843b594bb20ad15ee33686750cce36d2286c50d05d90e069a2807700ce01ec33686670cea56e433b8001022a15ecae48f2d0702472a2f1cfb91e565c941f488f320a51336289965c897b12f467743c7aa120a0a0b0c161292a0c8a1a2c4b3039d078e13490ed075e432206cd1252242446c7ce852f099901868e592be8003036400086ef0ce201841a295330bc5018600086710dde018406c80f50bc61d140f1834d0ed20f1a0f1c05907ae567490890a481eb1dfc2f1400180c2001400081e30c1606cc18e80f502531ca4a1681288c170f1c00281e301b206cc030872f0bc61d0c3a287652b7202b4a03851d868240821e3c77d0bc5078e03080d90e5e078c1c1851d0c16) (q (ReplayFast.packedGroup 6 0xafc278409180fa012c01e8009000202d43b0876901221d141bf82bf119233ac2c94091801202d43b4876100fa038c01e8001022a2d7417482e305e21bcc04885ab012604b431482ab01ce2ebc06281ca81271144a1f86288123000400480b5007a01f40718b5d05c60ba43b480910e8616bc25882710c5102461bf845122e2199c315862880fb00f40048001022a01f409d8093057e0de409191cb2352377c3bc82c52c8a1d8411e84f10b260244036806b00ce01a48f68b5c812704ec03e803d001200041bf87450e8602d43b287610b52024c37882c105860b8c5ae8b7b2c9656e4056807b00ce01dc48383972d72126a049c00906fe02d43b4803d000201f43b087650e861d1409d8115239646a44758549025a2dec8af95b9202202b403b82ed209a024c1738136825b1d1408a812d1c39024e82690210426024a09dc07d0012000408a84e902760afc1bc8dc68277000403e800906fe1d143a1813b0efa13a408a876511d6592cadc82c105860b8c5c083e320e202b209dc00906fe000403e84e9007a045470e82e311d61df203ec009000201f41bc877e826f024c1068ff481270fbc44a848a80fb024c004837f0e8600f40008115016a1d943b0967b298604dcadc807d015904de00480b5007a024cb3d837f2a46387205ac77d0011024e004837f0e8a000408a80930b621d843b480b5025b0ba436382ec816b00241bf85b10ed21d9404984ed0e861d1401e8b5d2b72457c056864327fe0c0a049c00906fe1d0c3a2803d000216c43b287610ed2024c1749395204240dc1418f7081272d745bd964b2b7202b49c0924d00f6019c14a89d90b5e121468483fb05fe12e201ec0090002045401e83790e8612dc3be4061a94e573a01ec77f0011009e1bf859308a20b14090851b0c35002600480e3007a069c0d5806100020b2c957903905d20bc48128fb91eea3fe418380ff041e1512004c03d00c2000408a80090352009c29681230aa215242a786f305c60b6c0499057255e052c2c8409386fe4b84957825515bd009e01e8009035204b4030800105aa009cba6957120ae4abc81c8dcd209e414c2c98379012620ec2d580b1897a13049e0409387161b5464088451911009e0048061004e4b84a9192af016202cc012807d80ee04ea013c03d035201340308001022a0dfc228802711fe548c82b92af0282143c1c04027807a06a4030831b2a464aba004c03d00c2000408a81ad004e014c03e852d0b52024c09b837925e61a546e6847f08de002417482e305e213348d483a3044a3ee460a90251c4e02d419e89d302a61a2c3c280ff01a31eec0614009804e024c000813725e611bc23f8dcd0d2a0de401e807d0b52014c03081ad022a0b2c00483a3044a067c71382e105b61f542f14009804e024c000813725e6373434a837901a200f403e85a900c206b408a91cb26ba4e2c16082db06d247541d1827b001104de39b80d1812600f403e85a70b52009c03081ad00024b841bf833707320dcc82b86b9297502d678491372286375489d4093807a01f42d385a900a6009c03081ad00020454957905705d20b8c17884cd204a46a419e80930b260de434a83a304b202d474b8edf208a3fe499284f8816b415c235813703a5024e000811500c24abc1719057099a0ba4812833d20a601f48d482f10a5a014c01384f52a12146c1908b87016901f60138061007a06b4000811500fa024c1ce839f0eda1dbc1bf92f30d2a4b8423794bb2b7225fc1b4823f00ee4ffc1609630812701f4050803d05aa009c03081ad069e000404984ed01a20de497986950b5a11fc237816705d2409419e83a30d6e0894a5d827f1755059e27690532e4a20eca4193c1126a3202068c737012701f401e802700c206b41a792e106fe0cdc1cc853f20ae4054a5d92d30f321a5c0f2925715c20c9203ec02700c200f40d68001022a4abc1718093073a0e7c3b6876f06fe1bcc8e7869525c201f2049c001022a018495782e320ae13341749025067a414c178803d05aa1c240d68385069e024c41d948314f23ee47ba8edf05320ee41a4880b29e6209a049c001022a018495782e320ae1334174803d004e06b4970850b06fe232419b83990a7e0b3a048c5550caa0bb203ec4f32bee00a40179584804f018401e81ad0002009c2d4839d0eda0dfc068807d0b22415a013c06100020454048852d0a0e024c17482e3239646a40b380b104aa02cc92a89250052009c03d807909d254240fe83d30196146c366416785e20ba4296805320ae409414390530e92164419e871f09ea146c5c39649016b1a2c384863d016a4f0a049d057255e1d24058825501664954b25802700f24ffc0f6409180c200f40d6834f0002141c1bc81670162024c0489057074219e460785ac82cf000428380d105e20b8c1748379007a0b540298061022a415c8128749099a0cf482981670a3616b424881cf1c9a3ee476f8e97209e0fa47fc9411041e1e94a56416782ce3a5a0e7c1ad094212ac33c83a3026f089413f84fe81a3018482b92af0e9202c412a80b324aa592c0148e2700f60a540e784b3081901f608a82e30de6142c82b403d8002093c01e80e3026e018408a822b25e61a5497092af05c6133482986430b4a1c741768077229a034201ec22b0002093c97983c708fe373409b92e10d2a04541e7871d07da) (ReplayFast.packedGroup 6 0x17606b805c80cb01944eb4027828a009a06cc3531269033e3588234819747ec9749252818b106c1ed40bb828e253202cc0db017500f6302860c804f082472b4015807a031400a95351cd2009c0679715019e17b42f9824b28da0774065403d802a0314067805907ae03648528b550079036600a86e91302031406780592a6a39a401e85bf1b2603642308b551cb9036600a86e91302033ca208dd72a9201641eb85ed141605fc71f82f119363342067c0151be1032e00a805907ae326c09d40c5802a031464b85cd018a032c00a85c9192d032e3748015130201641eb90a50bde17b431e8e5d1cd200f40658461124a364a065c5ef0bda174c667938d19a5031606280150b9239aa062c027002a17bc2f6863d1cd21ba44c0819f2e921dda01ec5ef0bda18f43748015130201647328e691b7e13ec0cf40279cd6005600a8069007a019c27e8027007a079c00a4027807a00542ee8026807b0054033801d015a00f446540279b22009c028804f009a17bc7338dcf1c26259472d403d82820054034806700d601b433886ef0012032c0624015802a033c0a0803d020e000472489dd02824d04ab68db6819f036401e80150246048469f95350dde0bdc09480ce8243048401e95350282048caaa8ddf0259048e06c803d002a1bbc36e8ee302a904860a08001020f00f400a86ef0bda17cc36e941502aa0bda06cc141002a00f406c8d3f139e05940a540d98dde17b42f98001282a0bf201ec0151a7e0504004953500b20f5c2f680d90e8a00f206ccd3f0efe01641eb85ed007b382c5184015820e050406c8b550cc219a4a9a810701b2055c01e86dd0282069c3a6805907ae19c42f685f32a66092c6ec956b036649b48b080151b76362c09b832302a6048c0b340d98282041c01e9535034e036409041a780121d14aaa403d807a05043bf41678bda17bc5ac938d16bd054e2f785f304020ca4719403d820e054c0a08b550079048602c83d70bda04820a9c1411a0d041e08381410bda17bc31e81530dde17b42f9816703c1054e37782fd000252cc7118e411c12370412189b2820f05040839535001241ecaaa41078352050437785ed0be6041c17c800103c2052a083c1a90dde069c0838152834f05040d38dd90496348a0d3c1a9034e559a0d4c1a91ace05046f441a99ace01641eb8dc3033e59320d3c6ef0bda17cc38382fd2a81067e2f685ef1a4e34a20b3c10705f105062e2814082cb34fc37786dd02ab089ca0541379a5a01641eb85ed0bde363c09b8e410ba6333a0a9c2fd0639052e6db89dc8283170c6fb413b8bda381c5ac413780b237fc2fb8e40825b379c6f083ab1bc5048e12182471b1104866ed8d7d23ba2d62067c0590bda033a083c05907ae19842f9822322c1039e00281b281b33b8cab340cf9bb6378c6c382491be9032e51a8ae7116503166f18d8702fe374205ac5b70b3a002a058c005035d029e1af850281271adc48b409180da019c26e407d803e01a4093402b82e650f48e64009805600240cb81b2801300ac04881572ad200240158b610002024402c83d70cde198493681b303ce2d540cd848911ee04842c8807c812300242f6802b0dde17cc00080912d36024a048c6e30dda1bbc374811524da0242049c2fb04960772048c1b303ce066c47d407d9b26375c723817b1b7e0ba40ab8e2f075e4744710403d8bda17bc31e8d55030900ae0048d0700561d146fb402b9be20022013c06d014d002601e80090002045493681b303ce376412581970336067403e852d0b52169cba2877d1bf64db404982e305e2055c8d495a5004e531ca5a871f005a00ac32281fd020e0a340658dd30dae2e9412f8164804f0bc4171877d2a1219140488379004e21f2048c37f25c2078c3318fd922420244b71807481270024125936d036601f42d38dd91bf616a43be9745033a066c0cb926d000202c407582d3268a024c22880cb06f20f8416a83b71b720e2c1ec40b18efa033a03ec009036606740cd8197049637640f3926d00020454a4482d52e8a4db405a82e305e22d540ab81b92b4a01f42d580b10efe1d943b087430e8a0de48e7850d298e1bcc243861509d627642069667201607fc25480e7051102c645a928103fe104c06283790162036406580e7838e01d203ec5ad000200240d9819d04965d149b6877d291249b40cb82d527ee37640f380b502ae56940dc8b5505e20b8c0cd8115018a0de403e92e1298e20eca418721068a0e54048407d8efa4fdc062887d0e921644285851b0de61854390834513b21e3c03e40c588a221f42c985950a3609f205ac00904964db4ba281b305aa52240ce819b032e37649368001016a16ac6fd80c501d64fb416993450126114434a83690eca02c697093f70162032a062c0091bb206cc2d58dfb04964db4ba2819d24da03143bf874506e90316940864507a102d6004824b26da5d140d982d5291206740cd81971bb249b4000877d27ee02d407593ed05a64d14049845108da032c1bc92e107c220ec1ca8db8816b00240d9819d04965d143be926d016901f65c3866300fa3af205ac24b26da033a049ca9d20ba07e2048cebd20ee091485e407d80a63e748948eff20ee44640a381548013002401ec72b251900260008009007a01f402580e3012202d43b087690126387417193b70259024e08a837f08a2))))) (q (q (q (ReplayFast.packedGroup 6 0x9a424881c321360fc47748fbd1f0205146ca41c383be070c7c28f5d1d9e084c0bd82631bba3c4c7ca85130651077e0ef83af1f89077e019817b075e3cfc31d8eef0a26146cae990db077a435c3d487ad08c2464441e9445054a132a055d0d9075e42ba032c19d033600140c8939302ea02d412597450086500c3c7813f2401010e154826f000a06740c89393016a092cba293ed02ea0cc46ec81970336010c9c9824b2e8a4fb43be8064808713d40218eb11f163f3477b8dcb215243f488090d500660a3c07f81450a26146c10990ff077a45fc87c925f0f2a21746f687bb015643ec1df81df01850aa69f68005033a06449c980b505520c842c89100864302d42c88d9a855300140ce8191272602d4125974502ea066c15494030b2204543a9813f0f1d0aa61378005033a06449c980b504965d149f6859121660ebc31d4065a806019409f878f1d7a05fc7ec426f800a06740c89393016a59ca0bac005033a06449c980b5049616ac0ba936d04965d14137417584964db412597450662398454640bf84964fb47588e7f1ce63a1475380ff075e022c0438e9d0f82474407882a90f56055c12c957d017e036c2488175071109be9f6826f064205fc1d583b11d3d0c861d5832484df4fb4137832102ae06e419b83ad1f750cde0bf83ad232d0ca60a681451f250c961d88fbe86433aa40bf8fc686372a744a8430f8e26481c27291c8860716242e485cb20ad0bfe52881731fce05a452542fd83ea29020e6c1cd19990bee43789ec85db0014404800a802f3b4c00b400d81b6124c00642e5842241ca143d3c5050d0a7e08a957882331a7c14f40418082046451341a78206031ca0e82f881972b84b0140418082168c06540998132048a065c11901960b942c58589030a28740d38a0a85cb046452041f5830a270c4f6956513b9069e0d3894e836b0c8c466417d85462b7208cc041016a010400280cb06f257142c485c306f254149ee817d055656542b84041819607d408c8abd135a162c54b858905da138c1728169215a010442f87cf036a2922172c58905da162c5438a4b06d60a9c17e80a510661f949d9824d07ae0b9442042ed9502166c53987cb1549090615380a68233032c0fa858b0ee6061c15581190b1206044d589a3133e268452283130b3e26942e0831d2685061e3b9858b26ee4f443a492130b3e45a40f241198ee616242c5818102322a9c5488a5114ce29d48c78cd515721fcc348870304421f949e8882114b904662c487730b16060417682fb06d6046454a8a65054e061c4078859274a058c9e88a5b14e20e3418983b2830f1fc466a8a7082330dac3b980a5048204640c3816327a2457442d88590fca1fc44108cd514b109061b58a6b054e090417ec85b22b90906052844710661f949d98241049a0f5c1728a6885f70604526965b148e1fc466a8a4885db2aac5478a4f106a167c54d4065869e4dec0324221a4265434af241f5819608844d685c305da162c0fa8a9115062aec0ac8a5083eb0bb40b98a89071605a40fa42ed9362162c2c48a99157e2abc5678a8b1c96295a110c5c30442032c1768589030226ac4ce8903133d0bb652082218196162c1108a9683030de4ab981808443170c56980cb0b12088417683791576299c528956514e90bb6ab9818120620d9c1b58af284432b4c0658589155a061434d8221242906068c682ec82fb05f4240818085df3a3412a900685db20c49ee42e5839a5982170c71902f90b760b48a8085b728dc4f689fd142e0c3c51042d7a5ce090e145824283eb0e947ec4015802a07d2095c01502550b4e00a850c856f005415b42b5802a0ad2167c01526010b0600a82e4854300545bd4295802a150a144c01506d10a1e00a85de85070054b25427f802a531213dc01520c109c600a9676849f00547154243802a128a11fc0152d7908d600a87308457005424c4225802a23aa106c0150ac5080600a82a083db005423441e5802a5a020f1c01505dd078600a88c883b70054adc41d5802a0b720e9c01505d9073e00a93b683530054a634141802a46a2091c0150cf1032e09180cb145205042d189a8828328ac0d488a522b226a42d08140835322144df40cb824606a4b7f81a90246032c2cf85a30b0e269c4d287f50cfe26aa0d4c123147e032c09181a9039e3264510859d1359073e2c38a1c8353032c2c38123143e138c37c81a883970e4c4f741a9835221fc4d6859d13c906a64d88a3d0b4219fca7e8a168247048c2d18abd0246477c09185a30246032c2c3859f155a2a8c95b9223115e53640c241238246054c56841238352048c0a98abd02a616640c2867f243a2a8a0e3c115057e076a0d4c15315a5048e06585b70036161c0d48ad102462af20d4c5b700362b4a091c1230a562ab20d3c71513d906560ca8ade833f005439687631c2d059e0b484e082cb0f9c0ee4155802a1cb428a4141942227a43539234826f54740ea40cb830a05042d180cb02820554521869b0b3a04da065c1410b46055451380cb02ab05040a9c5b70b3a006a0a0c185028226b2065ca0b019629020a0cad1157a19fc0a0814b8b3e166c55a86cf1545050654b80cb15a504ee08193e280df05a4037413794522834ba08a22825b48a44ea4129ae9e2ab2091c7131569028e0518bfe82431aa416b406f86ae01ba083c5cf0905) (ReplayFast.packedGroup 6 0xac41ab80b501220d14a9992f2868b232c00e81f10b1a0d121abc06900ce007c036835f06ae049c2c6858909b90d7e472806700d60acc46782a720210ac607b8069003e04941bd82b086af0ac4465801d03e21d1495742b19196098430684792ab903de4658067003a01ac07b8357000a0e6415880ad066a12bc80883790b821dec008435781ee0e14034806700d601b447788e50d3612ec31f88bb107e49ac46740f7873a0bd43b488e501ee234a1a4c051009a3f8c7ed852f1ebd07ae46b88e111ba236c46981eb11bd0d1603e8e4486771a6c301433788b216e219ac8f512020a7448a432b8e264d3a17ac39b05e9033e0a280ce86371b7c3a6430d809601342d581ad073e0c32085c04b00a2042c992430d81ee243a17ac7b914f6079207bc06700d6096415180f685c71a74b7a42cf86260842164c885147d0b1e14e89c085031a3c5cc426f85462752134c23106c2383419542678a72070211fc103047d04661bb8118849f289ca978a208473130434e846480831714020421194da00144ee40d98d361a0c15382310eb20d4c06c88871945072628d847f0b7d062653b8a6d2aca295209ec9ad05aa081409e81b30b1a01c410885a504de134c0e48239069e0d540c48a7d14fe2a1c16f86810d3a3b5438b4239801240a2108c3a514de3ec463d80ab06aa2a0c53e8281150d027e0ed809e827b04f40fec009135904f6382969f0e0a1c74108942d103204f49b9939503f904f638285a504221d3c09e881904de1c7403884e90a7615b42b787d30e0a1d4c32f8819285a1cac11c82c9059e14a211cc4d31032093c11c8184849f06cc835860d04aa0b7c0804239939a0f2c501911e8183134c21a84db1252030459740998132093c066421180e209bc274837b05c6061404a857680e31c14108871d04de08e4133833504d201c43a5426984221c1411c8267036609bc19a833b058e13a438e81e10b4a1cac3a1876500020c740918269030a134c04a8a0326e6114ca7c426991961152133d1770ed21d3a11cc21109d21c740f085a50b1a06cc11c93c909a60aac000831d203a26aa11cc4e904221c740f0826f0e8a0cd49e882ab0e8a1272108c211057e0812108c21126a21d141bc85bc84232024102c001135907f6274866a83830aac00840d38716034a0ddc6db150906de034806700da01ac8f64199884e52b2085c19d036d03de1588010819f082418486848173109c0a6879280b7011c9844011a02a00440cc40578a5a13b201cc61d09665232008d01506ae3e0c0c8819b033a3f0c77690bd01fe0044842828d04ce0c3401c87a90f7e1f6c0439575040a429c79e906705d600144ea403986ae3e0c0cd81911f86067485e80570022421401c90cd02be3bb4133852d066e55f41f087d9219100e61868eed04ce14b40a3852f0636430c3e187c10fbe1eacabe805b07c207cc86486170a3d004602b852d06ae3e0c0c88fc301fe067485e819b1dda01141af8337009e02e445a8039005e06ec16280cf038a06fc1498c5f20ce105401b90c30a5e43340af85670022020c8648d6b0aea09a201cc0570a5a0cdc01c80f728fa433207bc05706ae3e0c29790c3066e0d7c16a855b0ab2051c0ce819b0172096477681911f8601140fe944f0d76434c11c85112bde432475283e1006623443d487b31f1a4644a2390a704223cf40ae8349296100e605c825900ae0d5c7c181911f86066c776819d008a0d7c20b80f7219a14bc861842f086610b486490d321820f8401c957d0f523e348c890a704220bd48338e6f052503de0cd835f03223f0c776843b086e10c486490c121860f04b0781c081730d7c0fc8191033a0b1405c4011811610ec21b90c9218200441e087828173067485e835f03fe4a043c7405783223f0c0cd8eed01160d5c7c180ff033a42f407b90cd01861f043d5805721920f8400895b52afa02e4861908504b2124448681911f860d5c7c180ff01ee433406187c10f56066c776805721920f840ce90bd011656d4842957d04b2434c9e98a9d20cd015e0c88fc301ee015c86640f786ae3e0c0c8819d217a066c776835f02be0dd408580f301ed042e0c8819b06ea057c7e1819d06ae3e0c1af833721920da4028810b0a7651448c58ea5068a43042308cbd04fa4b84b228451280642da1a2c53b066e0d144a287a907fe3cf21b4c19b21920f841ab8f8303223bb419b90c30dae0dcc20d882506d10dd621d843708621b5a07bce590106421414682671215015e1ab8f8301fe030c3de87b101e6058c2ab83371bb22d5407b8f3d00ae4344b9384711b410d7e1af901486e7066c69d436988be3cf21afc33704950cf6256856081ef0cdc19e80f686af065c0ccc3370365062e10b8198821304240c59360866f0cdc02090d086930bac8334345ab0e4cd477683e10922504219ecf0321a10cde2e290d085a303eca3182d12e410ca60b4952e864b0e2c9aa43218e2a4e7218dc0ff061a04ba176c6b70d62474a15bc1ed02e10aa61478134854b086c18d428f856e0952137c4e90e0a08920efc775106220220e1c379000905d62ce82d4822f0a9c592401b85da006a069c3532c0902fe25d8d028157262481c4099a6920264069406589ca15cc2ac81170a01010e0ba8005033a06449c980b50662092c0cb819b27da5d1413782a90086019405f828f0156)) (q (ReplayFast.packedGroup 6 0x148a68a63204a1df4020902082f308ac09b8d2512321a4438180110efa01040bc825d800a088474d90112a923cea115c137018234920e8d3dd0b862022060c37901825bea09bc1371a5e08ac16a85f50ee608cc0e8839b2502010418e81490c7a349c87941d18ee60742119c7732d8a0e740c0422b826e34bc68f8b3d0b6e08ac0d8823300122872119c447054e19f49e481630b06216c41f82e319c616ac556422b854e2e5c34f822f036219f42f48727088e566cb7941ad889e08aa09bcd1f0cfa17a459e81ad088e04dc1bc8aad2b8a2e5c5c89581063d08960028aaa80e7598428d807283e306140f88c9115120b342d48c8883e3537c16a413d8b5205cc09e41c1854e07020f3c2d5185e28720dcd2b72ac20b8a0d8c1ad196a06c450e8005155e052418e800500021dccb9686db037248a40e8c17d038106e668f817305ba3f2a0d8c1ad196a06c450e41b78b5226b20d8c1b1022a06dc15f837923821df4b2a81b8838f19b43b391cc837305f40dc967106d62cf20dcc1b3073a49b41a341b7990206c40db87731a5d06deacc82d51a3e1df40b481b7037216ac2d48913097a49ea0dcc1b302e624b20dbc4c123025c620d8c1150d2a4ccc004874c835b32d40d681b0836b26f406989f683631d543be8b3d0d3606c4640838b0eb20d4c405960483631a54a828136835b32d42c581790d2a320406c8b3c82f3162c34a8d69143a00145564127854e049a09bc2112aca3122093c9bd000a293a08cd37702171dcc00040f58d961b141a994e481830de43ba85c32319005e00b80c0815f005c09b4093802e071a048c0170a95018600b80608107005c6f5407d802e05e2037c017202501b600b825c80d7005c4824069802e2002033c01711fd014600b88fc809f005c2fe404d802e0e5a025c017055d00c600b80308077005c04140238e5a1c740e78592804315742dd401f82d219fc9b488a5248e4614196401d86aa0dac586401b849637643224017809a23a402585ab00da069400b801b0076007c00e80210046042c18686a28097012c03680690745012e474806d003601bc01d806700a2013c025806b073e16b4159809280db01a40d688e880d301ac0338069055a005c19a801080d323a400d806f009e0bd419785ac809b006c0f34017802e006c3be4017803601a403381b90ed223a40348067009e012c026806b00da59ec51a82f5055a0cd480480171ff6242c7b2401b9196006c03e800502a602d40d288170b865b1203ec8b3003716dc03788cb11d200140a980b5132a006a037c8e90b3a01bc2d488e880df1df4465800900de265c0f3807d119640c41b1894280fb01bc03e809111d20afc034801f024e079c01d81b720ae165428d827d15cd0246037807d00d201ac0da407d81ea232a037c1e71196019c00e802100d601b436f831b25c6463432f80af0c8e07743f1806f00fa01cc50980050d42239203ec1e7003a019c36f92e3015e01f401d804b00a20c6c332874f00d2007c09381250a165b1415f82252a1501f64658069003e09849ee812480df007446580670dbe4b8c05781e7026a01a4033806b00da28d201dc06900ce04640dc803b0232024434a806f00ce01b426d872b1196007c00e84ab0b4e05c409e807d068a0a245ae411980de173401d806700a2013403685c70b321f5c4b0406f80d2019c0e881af00de07441af406f8b8201a403381d10076007c00e8091036201bc0b8834480df0744048806700da136c227803b0d2a07c411588d311ca01a4035811911de232c0378817101a23520f8c1d111ba2394034806b00ce01b408c88ef11965afc45b921711b20ca446f41d1807601bc465806900ce07440f881b9035b01a4033804b009a01ac0368a35035907c6465806f00760744002811903d71df4b6241d1800a16dc00596c50bb2205a08cc8e90b46019c03685ab09b500ee01d811903a208cc14681f110f6167c0f541f1807604640e8828d0466234c2e6806f009e012c12f81f0851b23b433f806900ce01ac036859b0b3223bc46f921d11b508ce0e888ed023200ec034806700d601b446f82330b3616644778ac311b508ce0e8801d1196007c037804b009e0a3414c817111be00ec2e385c111ba07c41a482f502d223620f8c06900d6019c03681d111de2374389811911da19fc25d833a83a30da401d41198076232c0a988e48077232c033806d09b604640f8803b132624fc4c8836312da08cc0b481d10c92495a01dc06700da136c08c81f10562266c34d89470076232c2d3896b16ae25c2158c8cb02320b84158837711f10b864658363056319fc119c4bb114e0b5201dc06700da136c08c81f100de12ec4658069009e012c03588ed11de236433f869b06c608cc01d87c911a507c646585ab0b4a239447688d911be237433f832923b6534208cc06700da136c25d88cb03e20bd42d588e511da234c08c88ce83e3019c037804f009601ac3bd82b3051a004412f88f5122903de170905680df01bc45981a500df01bc2e781e700df01bc2e0801d119601bc0f882b101ee377c1bf813480df0ac407b88cb00d2019c035806d06ae0dcc26b837506d2236447688df00de23ba1bac5ab11d10dce2db84cf06e6075c4744373919601a4033806b00da0da447688df11de1cd446d436982a6232a1abc2b11bbe415a158c0f71196) (q (ReplayFast.packedGroup 6 0x42681881090a2e10dc88a815728b90426818814d02123ae4889852d2062053c0a881a11fa9054681880071f32055c07f808901861f043d5815125b1053e889910f222a109c28d814e82a340c40ab819b033a3bec88180d711a256d4131908b216e03c410d8e591c3e10d488494a1221d053e0038f99206251047ea80ff0066444c0a3852d02ae011488780df01861f043cb8203064607da0a6c5c52229042681881c9222903f60e087c481f34454054ca2d0b2501a6721853d0419014e28791148093368c7ea403f836a2d52016c5d72229001e81881970d4a40c40cb8007005a3ae406f80fd221d001e0038eb9005b40c41179114800f08b486f9113029a04241198fd5206205440cb803f2212153c0f78007029e00b407c8f4d09a2443c02481ad08c2441c02981f7283d012601990df2226053427a968b00a6561c0fb95e31df61e4422d8f76807f04247ea8089006608b486f9113029a08cc81881970092107403486870f2e1e4c3cf87b5103a02a422d825109ea4e547a6968b007e31b483982cb1f1e0fd4ad991170bea422c30c863684a308b486f9113029a1074019804900d21e5c3da81091faa40c40cb9447272a3d32034c1091faa0224119822d21be40c40a881970426085c9ca81f7216e445c1158069221d04260849030846740c40cb93951e9a3f5436c8da3045f03ac1ee422da062065ca028079234d08ae883968b0f4507de86f820f03ee41ca112c2cb000107be21381c509a2443a06ed18d0b2d015688383df008a445c883852f028e107c02a80dd216e107c019840103de185c30c86350922422c9e1945b01ae3bea06ec41f0066037410a93c28417038c77d404d809a590a0fbd0df0412085c8458607222d014e02480532b0e44220fac6010e0d071620e842322120f2488341c190a615920dac5db222906b63d0944682cb00bc0b241838b6e06ca0bec3c9094e11cca278623038a4b24091416f82fe3a3a0b5cb5b2d0d052601089c4804f048450b80270d3a274441f895f138504b601089bc8243024c52040d3869e285c221869d012629041109319144e28c439389c30bd20a9c06989fd06f2084434489ed045e21c4096871b2931034eaf8880305f5024e01089c280b738b41559745043636ea023c9bf004228aa013c4bf142d008601088b7044900868a98093144206b4013816f008e008406989fe80430b5434182a70e260cec26296bf11761f940a484c102fa22e442484bb135a008402d81c125c203242ea91890369008616a8683054e1c4c19d84c52d7e22dc8b1814911722124411869b285a00840da838b06a608c407a941906b2019202dc6950e56113c341834f0e8a1ccc05082532e6608b44ea86b702450086461809305aa1a0c153871306761314b5f88b7029213040be844f09ca22f43c5921711722124263822b085212ec3aa942d036a461c2b9888b0b0200841fc80ff089a340c0b589d50f8e016c090414981a627ca023c0270eaa0524023416f804e0b5434182a70e260cec26284c1035a26b40b789d5030628a450282d91421060e06989f882fb034c4fa416f8eaa0964023c77d0381009e0d6809304561a6c2db816f13aa05f49358a270d360e4438996a111761fac13580db0fca094445c8849085222dc090820b008e0a9c272973706ca0eec94487970ff2214418c802711020c0429984f70ad217a437e416f82de05260c189ad0eaa052417e418382de08dc4d683990d3627bc5149645071e060a0d6c0931016456491b823282eb1a4c0d64093812608ac3188175142e4ec451b4175844a22fc40a88b70f0e08ac3aa861701a627f4a4c82fd01820b22049c09313aa07d40ba89ac83eb1a0c15382e323fa1c2a049c9ad012605be34d89fd0dea27b2049c22b0c621d540498a370e2227b417e8a27071e432c52f409387321d7c38f93392db610240fb803102de024c0fa4233ad7e279a115c683054e0ed44439159044b48dc4f6417d910e45644ea96a10e2605f2110c773148106c62d589ac815f05b4057417da46e279a0a4c3792b89042e520800515a5025604a85d125c1025627a806d275a202438283030e56025415a8157024a1b9401685d107a502569f684f500da2024afc89ad06823d02041c2cf13d901b6085801782f2005c036800527264f740e8923a80db005cb1d806d073a28f44ea82a3055605244e389f113be0c4c1b2854080db005cb1d93930556275418e806d04de05f2036c9db1382594c4f54017830a0de40028017073a290200bc1b1044256dc373875f058a020c1bc80050e0a1cac2d586b50b464f4418e80950e8a1d0c292852100da049415a801714064534a7c422186f2001417e41b186f200144ea826f05560c740bec9ed071a0b3c84e417982f200140fa41798eaa05269ee81d10ef9042e68f810b024e0de40a495c502f22e541c88b3b001e22fc40a9155143505e60bc924710c605240938379022a042c6958233073a0b549c991cd2d9e4f042dd41798292049c1bc810b1a3e34ac1ce85ab2726118c670414982162aaa093c10b044a286a085c127021608cc0d8845b1add042e0858a1c826f06dc50c410b800a04dc554810b08b606c2085c6910e060014093822102160aac0be801104ba1dcc2c8410b82164f42093c22b024e287c0028aae824f08ac48c831d0292097c093817884bf) (ReplayFast.packedGroup 6 0x3fc44a80ce80ab00e40244015807237cc835800d00a6167c00a40538356003200ac015075208d2024c5c920ad00e6006803501ca055c9c3402f992a2aea006c049005e00d4006804911820ba402980388093003401c803500760154828805700923a4a02bc21d2825015601c800d006a0154174821d24d1015601c803b00a72ebc3144049806a00e4006803b204201247b880ff206e021c3dd8145008a066482680e9175200ec3144049841e20dc7fa403b807600d2006c03520d603940ab80b1009200e400682750549012601a906b01ca00e410e8105234e518400282eb2815003631d800d02fe424c8804039806a00ec024803920d6002405a81d102a5012601a803920d60ba481082f11fea083c16593951ee20c1407f8544807300e418e80050a3900e601c8034807f292c0b48a508077055c0c6403982ae0394058403596ba043c0cd80bd16b900be07281931afd00b6a0381ae801b3a8c75d83af1d59001e81880071c86003477d80db01ae443c75c85cf05423764083400d81c6001c75c80df0822443a003c02d21be03f4006911300721564818803f1df616dc0038f99005e3d3407d9341002200d40c8819d01863f5488187c10116098cb51403581fa060c818402d805e003401c968b01fa444c2ac802d221e109c88a9031000e3e647a680fb006a0c440fb8425295e440a01cc0fd206216dc0038f99005e3d3407d81430076003488980071f32012429791090a5a00b48878427005e3d340a18035008a390c3da879700a6437c16882090426085c839908b216e445c0df86230cb200e40fa915104da048a029c0071f3201140178f4d006a050c0069113005a443c21387b50f2e012429791090a5a03f481885b72682004410a8207028101260069113000e3e640178f4d01f6012406887ae8093001c7cc802f1e9a050c07d80fd0b6e40c401dc11d023e0b2c073402da06203f42db802d0a224422016c02d01fa16dc0069113000e3e640178f4d01f6050c022841d0a5e0124034805301e600ec883805509a6116c112833280ab003488980071f3214bc20e802f1e9a03ec2734053805e3d340038f9901ee3802024c4bb001a444c0178f4d09ea5a2c27d911508e2037462e402d807e3bec0069113000e3e640178f4d092200b42528ac5221100b607e800d222600bc7a680071f32156c2af802d1c0100ee21a803a807f03f42db800d222600fc20b8427067a443a01fc0fd0b6e00fc8848053221e40c40cd926d01ca3f5402f849101c63ae402a804901fa0034889802f1e9a001c7cc803b01f6050c01a804502f60224a0f8057077e031202fc0e5001a444c0038f99005e3d345f5942b0052021475c8da30456015402b803b840607dc0ae803a80af03ec0a18035008a4644086405581ca03f42db924080a7003488980071f3214bc2db802f01d212b4029819b28560cf475c8435087a5a2c02a40538b6e00340178f4d000e3e6407b91151c025a2c238848c807f40c407e803f096a16dc072830b033625245f592c71d724fac7ea8097011a001c7cc802f1e9a03ec0a180451c86443c88a804905da048c23e95e30f6e13d42ff86090256507a024c00d000e3e640178f4d0286441cb458461035900fe818802f1e9a0c2c4a48048805b003488980071f3200bc7a680fb0286018c2138423085610740e2910f220e445c88480f70122437c01681330f861fec01f92b9063100fea2a847508e21fb2016c0071f32390c184817d21150036818802d00a6017c01f910f000e3e640178f4d028640c40af8f2d221201e477d8493036606440068fd500ae209a03cc19b2bad015e18b816121bd014e02f8057007e443c0038f99005e3d3407d8143008a01a420d84212212441c29d805309d9017e02f903080d300d4a0f879700021ed418a405f807e443c06a80db2cd6066c77d405789ea00fc0038f99005e3d34034807f010210c421f9109222a017c02b887880bf445c88780071f3200bc7a68143006a1ef43e087b100f2062c86f805f251e046a03cc0df01b6082c75c406989ea54ec818400d800e3e640178f4d01f6050c296853b026244243e0841b0019017e0548115000100fe2229030805f40c4017803f221d00be0349031000e3e6407c8fd50212035407880e501d6004477d8eb90066017c8898147084e053c248849322124cd4883802f0f7a1f043ce87ab0bf251a414d957c805f01a407c8fd50212035481880f10022039477d80eb1d7200cc02f9113084e053c248807b09264424206802f000e3e6403c80ff01860534abe94b704b207e4845414da06204240758eb900d203e47ea80d501e200440728efb0066017c8898427029e12442499109266a441c230807b081a0efc3d4881f03f605342ac82d4829f001c7cc80ff28221ea43df919128e6085410391090283445c8e2908a80bf40c4084807b00be4452095c2e5222d04268188157290203f688a804105a903e688a9031032240c40819723295e00aa034d031021201a407c97232882045499485c5206206cc818819101f340c40a68fd501f2442488a854d0a8e001c7cc80ff0212441c0349113084614b481881571c8604ac08a82c10186050483987c105be437c264946281f3001c7ea806907f21f5c07e84f501f103f60849107000e3e6407f80692226108c0a3852d01fa030a034ce0300d1)))) (q (q (ReplayFast.packedGroup 6 0x18400f963c80c30184108801f15a61a6c03c8ad1135a0dbc55e80b70a0a01a455a407da2b2125a03cc9ad00665c3452a8589152e060455e816715110186165801f00c22b4a00fc9ad157a007c568867f0295007e00f89ad157a01e410880332e1a099c52a8a97030e09040f84079803e26b41b380070596099c52a837b030e0e6c98c8a7725022b243508870809f500c03c4045808a0042015c185003f00ac3b9801f18d210145b2401f8056013c1c3807d1386007c5a7407d870e0af4134404f8b4629da015c5a31512168c2e18769009e1744015831106820afc8b8807c80572af42cd8ab50ee6013c2cf859b01321d84396811503aa1d942cf87690ee605c401581ed069e19ec5518c1715a102660b18185183a101ca9084490146544491188af0422115c041404f8ba2013a03ec2ab0c51013e03e804f0b86168c28e407d809e0c7202cd28b052d013e02785a301560afc3b481150b861dcc39685b70b9217342cf87610b361d940ea807d239a484c0b8828727c613d404c80a91ae60a5c8a6821b056601ec206805927fe1b0202cc1d502e2023cadd82d31de643bc8758f871d5a4394873846100b102669ca81390d8101f63b081e100ce0262027c7690156168c02785c3013e0cfc04d943d020601f49ff92db218d027e8e682e7013d013e3b482370d6a17ac0ec958905e2166c08a85c30b921d840f08287009e148c30481e48157168c2e182bf22e202a615580a18346404204fc2ab0346428a04cc7730eaa04a2001c0031db9022e2ca800f0b25021691d80052b8a099a00dc1b3000a01cc00d93dd031e5b12039c817031e202200dc1b3247606cc00282bf0496547404481b3000a473415f808b272619dc0b686392a3a02bc026806703c2092c3a0807307ce4584042861f00350136418859107ca013204bcc7518660d6c59240959f6205bc0554091898a31c2046d18d03b9022e2f28b5512f102260ee829e810f040c063822305f102160b283d48103087410c82f680ff089c4a0407986fe001a034c5991545018e00280618312061202fd56514ed00be01f82a7005d00b602f802d000a06cc29b804121e9017e00280bc805b001401640259ed239f47b68f7304923d82005c1c30015008e5128021137d003e5138023001e2902011c025064e01844e5805f0b0e1634011877f00a64ddc8b8834f02c6018c4529247049d018e3c089c280c3017c2c6838307fa161c3bf800680bf163451f40258b1a28fc0078a4113fa00944e1868d06c206dc5108c17142d009600789ad0b562902007c9ed1386009400789d5246222ec45b883f0f0e4d2c51892ed0c6211740c2400f804a1a34007838f144e27f490e83210dee285c0ba8a30804b163451d858d0291003e2c680251452271402f8061001e22dc8b193fd13dd01862c680250395017e2c69600804b0c9c2c6802528060e4c15e8715111d009602f83270b1a27a44d689e3004a01842d38a2080c31c4c2728acb114a1ce4324864d2b5d017e2c6896f13d20c9c012850480b715643899187061e211c329970a80af00cc00281271a3e0b74ba14047808e028482b8057006600140d982650066569c04a837a80af415c023805b00660014052845b00ae4c649d683f716b24bec093405b8066130a02bc0332e46001498c81b3275a0c0c5a9404788b608a482b4033830a015c01980472dde0de417f405780660a9c02b403380665bbc1bc80b5008d015e008914d14c6415a023d2f314165bbc019818501a616844d6403380660e14b77837925e6015c1d280091416061401385a71442011c9429223127a290202bd6ef001200cc02ac053073e26b2029c2ab00aa0042019c033229a474482b403380665bbc1bc8053022a1d2c333865f052637f482b405593aa09bc16340538f1e449a019c033022a1d2c333865f2dde0de494085ab0b52002482b805b0496066c45a82db13a900ce0fe96ee804b009401940498b3604f200fc363003d011632082808077595408c403983da027a01bc5ab14ed00d634a8060806727844f7836113690096012836303d1009657e837718590056893860f21e9003608984d88007038c001803b1f69000e01a803920d64ad401c906b001200e48108df320d6003401a801500a6012413c90110006413402a8025052a14f42da40259be6015410982790afa4e547b8804520a2179c3a180251fea00dc05c87df00660e9a012c2f10705000e01c800d04f24044109857d006a4e547b8814501fe03a497380cd04b20a140149001061200948288003208e0bcc416852d0c2e04cc3ee81f2800702ec8de80032491009601c8035272a3dc400692e7050a400418480e9019a021401282790afa40440a280ff008a41ac0ad812505e204bc02b8ff48093166425a80392042014c01a93951ee212b4826859f0922411c02f852f0092414202fc039006a4e547b8814501fe00341c2841b156e2ac409887c11052576c20183c3078a56b4917401580a6005202bc20f006e1ef43e0879d0f2e105c26b845b250e3a4a019c259050a06f48004015802a00e46f9906b001a00d416b803300ab1da43b682950bcd00ce01c8df3001a00cc121821e806700e48108015001a00d49ca904d00aa41442138f7101fe09e42be8da71be60e9c142828b20020264091807b0066033c02b852d236900ce0198e9280af) (ReplayFast.packedGroup 6 0xfc00582a301c601143a28741005e01545c48053163616ac2d48b0d12fa2c42029c0e30e560ae458686b7050650b402985d4805f003c153835502d209cc26084c5165a2c7c2d5942d005d011682782a7001e00fc1518005008a01545c48b15098213145868b0b0b5617549708b1b00a7169c1fc8b0f00b62c42022c2a7001e05a402284c1098a2cb458f85ab25c200be5a885a71a3e0c945a04003801e000c0238134800700bc00780051c3a014c02b8b170546000c835805d00be163408b81f10ef9017e002872b09be078a02ec02f00a6015402b8b170546000c0028b89001e2c54070908302020ec41cf8afd163648dc15c898f02d606ac76b4003800a2e240078b15162e3874011874505d23a4c001862911a20e7c3d38afd16361e7491b898f2d0d015e002802f00a60a745c4877d001e0dac70e8023073e011c0808e8d05d609147f7405596260a9c6474053801e3874017802306aa00a402980cb073e011c0808e8d204e0bac7f78387048a2c0a029c933001d011e0078005001101160028b49054e352a017c045001e00bcb538fb8808b003c0178e811f5e091c00783551495009e39580b3015a1a540ed4023800a000400740218e5608fa007c9c30046009c0108a1f001e04da013c045008e009c002800f285a0dec51084e90b5208040384045808a011e0108a40808b003c51084e90e3a078402440398efa00ca010c0210309008e0028a2705aa06143418093054e29040dc81b1142d006615580448027001402b400f8026003c00282d5030a289c4e184e50d060a9c4d685ab142e0b8c2248889242e4adc2c2816300da2722009c00f13da0e3c520400f944e004c2968023007206140028019008e079c4e1800f054e42ec002914d23a240da023c00513860a9c85c914d23a240d201cca0b030a001416682d4804700a400282d5004600e42ac804725c201f450f40479416008c009800505aa4a14911893d147a271c26282a7008e448201cc01300460014029852d05aa16b42d880c91dfe018402a89c7054e004401c805f24e6131489040398d6e1244395845b0d2a50e401c8d8c80ab01840098023000a014c29685ad0b62032477f86b709221cac49e869b0042488c187805d250a0fe475e805500bd01860098023000a014c29685ad0b62032477f86b7092213943958a3d0e2624f4911884b250a14c4a1c8a0907f23af402ac2a10ba9008e011801313fa5b149bc80831221008e00282d5030a270c03980610b56285a009c9c300aa001416a93550026001402a8755004624f491192850042282434a8975069e1c4c3ad89ad116e458c04b8065067205e2032c65b004201944fd409780aa1d540028023127a488c94280211412004c34a8975069e26b4389875b116e458ca88816300da27ec1188065a4ee27aa009c0550e261d6c45b91630046139449e884b24464a14421809b002615fcb8d865b0882194c4c1800505aa139438987550a5a014c04b8559230e019419b83f9017e26ea009c09b0046015449e922309ca15fc226844b0cae0cac4d687130eb622e4425884313fa058c272800505aa4f7403682110ab215cc38088830a6a03fc3f782bb0025026e04d805480cb1c4c43780f500c9026e0029374812f01f40078a0a8047008c02aca410ed20152013c9ad0b56009a00dc0050035009e0138184812318cc328407580ea0d4c5908091163a1304591407386a61a7426082a708f649aa031c2c30d221d240d340578efa0042023d273002100a6002877c803f2b94008400b85aa0016002843900c5001602080290016018c0198005003d00a60148041001600cc0238005152900a600592e10b16015cb86802880c701cc085809b00e6018a014c02920ad01f60968a1a80e7002c020803280bf283c01089b88017061402f85c300fa002c110800506f201ca005c07d013a00ac69781851942002ca168b6719ba0a9c6ae80a70441002e0c2805f00fa16dc2ce800b044101f603e8097016a026e0498184812f017c0c2407d830a025c03e805f06f200140104097813601f40c28b1906f2025c4e1409b871601f41a781850d36028c04d809f169d028e04f8185054e2d3a04fc07d069e061404f82a701462c1204fc18500fa0d3c04f8b05069e028e4c281690125027e1c5869b013708c4a1483b880fb0614049807d030a168402f409986aa0dac58c407380e6001203ec18500fa470408a8097800a017a03ec18500be170c0c2807d000a025c039d5c500e60aac29c9010812f2c6463f883518e901f634d8327012e05645998351169d009e0138a0a805b0de4ab981de805300b40af84f52a9200149d6931922720fcc01492132bde043a03cc77700561dfa034c05f00c21dfc5688a5506da07f40034061935a2954153805f00c22a5c1b580a503660024177406180be295415380610b1a26b40d9836b0012401c155914d04ee06cc4d6872b000e40ac3be873d0c861ad401d871d051e05cc0e9826080c3017c1028695022a07f43a9405f80d22b4403c8a970d2a01842e1801f15a6295406c8a891ad2017c1084079803e2b4c24b88bb107e1f944d6868108b601840348ad10b86007c569869b14aa0df403c836b054e2b2412681cd1d6d01e641f87e5135a01e422d801f15a61a6c52a837d06d60a9c906824d2bea17dc2334079803e2b4c03e882e80d3)) (q (ReplayFast.packedGroup 5 0x1a546b4942d000e08ec11e801f00262c1c081944912ee00c42d582570099004e001823b00460de4a16801d1062007c002801b05aa004c34a8d69057e4b6c23f807b297a4bd471c93c50b56009c002800300460de4007801b00760aaca16801309da001c807401f8046000c1bc801b001e00ec29c401d8046000c1bc811525c6006c3b493928037008c001811506f200a497140138046000c34a8379285a045497182bf0e56002c0f080510222004cab982b71062071c06040138046000c1bc806b001e0014042400b800a36c2003c02300060de400d800e8007001400181b3000e16a4002801e800f003c002800303660b540038dd900460454395947d004249b400485ad0026010ca1687610eca06a40128027079a002c01784c1003900be7ee8f5302f63afa013d3c1290608e425e402581d6009a010c005000606cc2d5801f8efa004e002800f0366008c08a800925c6010a003c00f000a000c6ec81b3004604541988dfb0b561df400492e28007003c0028009001e000c0b98005002600942d58007003e0aac79986b5004200f4826902d020600d400280748043000c01181150e561d04017401f800e003c00180250026007c8088b070e821d94010402f8ec209c200fc185000605cc0128007004604543958ae50d6a00bc0bb876103a9001e0018173004a529c011811500661d348c6865f00c605dc003800b034a1dc4373808900fe007c017c39f1ae5009600780050efa0264818401384b6008c82d808f25b64ffc037400380060aac023802f0d6a004c07680268027000c0238039001e00bc009914d00460454395906b004a16343b081d2804b011c00780050006004c85a906b00721d0401782d5229a008c08a872b0b22526c28d850b06ba1d843b480492ab209fc160809501c2185479b8025060e00dc6d64039801e00bc15586b500461cac1548032805f008c08a800f000a1df497182550269004e011800f04c2394c43640038006004c0018011001e011c25783710046045439587610eca009c80880770e82074c2c6828280174f340074003830a000c153802f0016292c00789311f71002e007800500160d540048fae80170a9c0058fb9054601545c4892d1f6a0d3c1d68dcd0e823ec4029839f163500be15182a700061cac005802f054200e402a8b890d6e1ad458682b9163500e6011800f01de495439582a109760a9c08a800502d2032c35b86b50d62525c6b68b5116960fac1c585e101222d62017c2a7001e00fc005800301c6008c08a8005005e01140b480cb00720e7c09f80090ea500e60028039004501160118033054e001482684c12e722c32017c00f054e) (q (ReplayFast.packedGroup 4 0x1c74373800d22e200840b08ff70029003600f80090ec21db438d871d0dce00341a6970f003a5b32006c7610eda1c6c38e802102c252547fb800c80431d8400c871b0e3a06eca4591a32a462b5200fc7610eda1b9c1a3926d20ad007637286db2a46007427689571bdd0076a45801b83ce452200cc01903ae1c7455a40198e3a006437396690b6e1c740048a208033001c00c400d83fe0032001c0030115005e00181528027000c634400f80d20612005c7811609001e0018078800b013c001c0050046000c1bc82bf0026001c9ee880927260d2c2c88067002e07843b193f4800f000c0078343000e008c15f8379000a1cac0d2950b0b6255cc1d386b70036073c00580c1003a022409d807f01020a4200dc0130006008c00285910059003e0038023000600140f540078046000c1bc8013022a00146b780070cce019c3a6876103c1001e001802306f2003c01d82ab000e1cac8e6839d0036007c0e381ed0e82028200fc00300460de48e6839d2ae600140098d6f022a00cc00e850b02a90076011800306f2233430882230119006e001802306f20e74ab98005002635bc15f8115009605c40cf8103018e021c04640138046000c1bc81150e561a54971801b038e007400981ed239a1d8c13d4013803a0014001802306f2003c00d803b0556) (ReplayFast.packedGroup 3 0xb0002005c0074001801e001c0048001000a5714001877d04cd002e0c2800b0242000e0068003000e48a2005c0070009000e3b680030b3e00ac373800b22e2168c00880152bd6004a00ac6990329004e11b86b50e3601648f740118006002c2d186e722e208dc35a859f0e364ffc7cb95eb2a4a0a5a005c003008200ac82b8011001638c2008c003005600440d1800b8b46000e0018b05003227b40098377001622949238c572e3600dc61f400d800e099a001c00d0ec21b9c13396690012000a006c7610e3a007c004800d09da006a006c7610eda)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33470 : (runProg 6 (evenMask 217) (s33470,get4 s33470 0) p33470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h32 h46 h60 h64 h78 h86 h91 h96 h109 h111 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33470 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R (R Z7419 u16 16) u46 46),(R u1 Z4 1)⟩,⟨(R Z969 u91 91),(R Z4825 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1789,Z5388,Z1789,Z1789⟩,⟨Z2599,Z6370,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z173 68),Z3806,Z7568,(R u68 Z173 68)⟩,⟨Z1167,(R Z4969 u15 15),Z1167,Z1167⟩,⟨Z1969,(R (R Z5548 u60 60) u124 124),Z1969,Z1969⟩,⟨(R u53 Z2756 53),(R Z6764 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4176 u86 86) u120 120),(R Z7737 u46 46),(R u65 Z415 65)⟩,⟨Z1343,(R (R Z5093 u86 86) u91 91),Z1343,Z1343⟩,⟨(R Z2159 u46 46),Z5737,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2956 57),(R Z7015 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z669,Z4686,Z669,Z669⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5216 u91 91),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z5871 u120 120),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3317,Z7228,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3637,(R (R Z7440 u16 16) u46 46),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z4873 u60 60) u78 78) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),Z5417,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2648,(R Z6478 u46 46),Z2648,Z2648⟩⟩,⟨⟨Z228,Z3866,Z7637,Z228⟩,⟨(R u32 Z1187 32),(R (R Z5008 u15 15) u120 120),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u111 Z2005 111),(R (R Z5585 u60 60) u124 124),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u53 Z2817 53),Z6821,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z476,Z4267,(R Z7786 u64 64),Z476⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5131 u86 86),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2183,(R Z5767 u109 109),Z2183,Z2183⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7072 u16 16),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z745,(R (R (R Z4736 u15 15) u78 78) u91 91),Z745,Z745⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R (R Z5289 u60 60) u109 109) u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u111 Z2436 111),Z6058,(R u111 Z2436 111),(R u111 Z2436 111)⟩,⟨Z3376,(R Z7277 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3712,(R (R Z7467 u16 16) u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1082,(R (R (R Z4902 u60 60) u78 78) u124 124),Z1082,Z1082⟩,⟨Z1871,(R Z5462 u91 91),Z1871,Z1871⟩,⟨(R Z2715 u120 120),Z6562,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z310,(R (R Z3963 u60 60) u124 124),(R Z7666 u64 64),Z310⟩,⟨(R u121 Z1270 121),(R (R Z5038 u15 15) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2038,Z5679,Z2038,Z2038⟩,⟨(R Z2881 u64 64),(R Z6870 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z546,(R (R Z4410 u60 60) u124 124),Z7835,Z546⟩,⟨Z1485,(R (R Z5157 u86 86) u109 109),Z1485,Z1485⟩,⟨Z2223,(R Z5812 u120 120),Z2223,Z2223⟩,⟨Z3198,(R Z7124 u46 46),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4764 u78 78) u86 86) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),(R Z5325 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2482 111),Z6162,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3427,(R Z7339 u46 46),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3756,Z7506,(R u4 Z156 4)⟩,⟨Z1135,(R (R (R Z4934 u15 15) u60 60) u124 124),Z1135,Z1135⟩,⟨Z1937,(R (R (R Z5496 u60 60) u91 91) u124 124),Z1937,Z1937⟩,⟨(R u117 Z2738 117),(R Z6669 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4104 u15 15),(R Z7701 u46 46),(R u4 Z353 4)⟩,⟨Z1319,(R (R Z5065 u86 86) u109 109),Z1319,Z1319⟩,⟨(R u57 Z2086 57),(R Z5713 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2934 121),Z6953,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4578 u60 60) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1509,(R (R (R (R Z5187 u60 60) u86 86) u120 120) u124 124),Z1509,Z1509⟩,⟨Z2255,(R (R Z5840 u60 60) u124 124),Z2255,Z2255⟩,⟨(R u111 Z3243 111),(R Z7188 u16 16),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z4799 u78 78) u91 91),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1738,Z5361,Z1738,Z1738⟩,⟨Z2498,(R Z6306 u16 16),Z2498,Z2498⟩,⟨Z3527,(R Z7387 u64 64),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R Z7425 u16 16),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R (R Z4845 u78 78) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1805,(R (R (R Z5394 u60 60) u109 109) u124 124),Z1805,Z1805⟩,⟨Z2605,Z6394,Z2605,Z2605⟩⟩,⟨⟨(R u1 Z180 1),Z3827,(R Z7587 u64 64),(R u1 Z180 1)⟩,⟨Z1174,(R (R (R Z4976 u15 15) u60 60) u124 124),Z1174,Z1174⟩,⟨Z1973,(R (R Z5556 u60 60) u124 124),Z1973,Z1973⟩,⟨(R u53 Z2760 53),(R Z6781 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4190,(R Z7753 u64 64),(R u65 Z424 65)⟩,⟨Z1349,(R (R Z5101 u86 86) u91 91),Z1349,Z1349⟩,⟨Z2166,(R (R (R Z5747 u60 60) u120 120) u124 124),Z2166,Z2166⟩,⟨(R u121 Z2980 121),(R Z7030 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R (R (R Z4710 u60 60) u120 120) u124 124),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u32 Z1555 32),(R (R Z5232 u60 60) u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2386,Z5974,Z2386,Z2386⟩,⟨Z3333,(R Z7247 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,(R Z7447 u16 16),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R (R Z4881 u78 78) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),(R (R Z5427 u91 91) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2660,Z6494,Z2660,Z2660⟩⟩,⟨⟨Z250,Z3875,Z7643,Z250⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5015 u15 15),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2010,(R Z5655 u109 109),Z2010,Z2010⟩,⟨(R u53 Z2821 53),Z6830,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4303 u60 60) u124 124),(R Z7796 u64 64),(R Z491 u78 78)⟩,⟨Z1450,(R Z5138 u86 86),Z1450,Z1450⟩,⟨Z2187,(R (R (R Z5783 u60 60) u120 120) u124 124),Z2187,Z2187⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7080 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u111 Z750 111),(R (R (R Z4743 u15 15) u78 78) u109 109),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R Z1605 u91 91),(R (R Z5300 u60 60) u124 124),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u111 Z2446 111),Z6077,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3385,(R Z7292 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3719,(R (R Z7473 u16 16) u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,(R (R (R Z4906 u15 15) u86 86) u91 91),Z1093,Z1093⟩,⟨(R u53 Z1885 53),(R (R (R Z5470 u60 60) u91 91) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2721 53),Z6594,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z327,(R (R (R Z4038 u60 60) u78 78) u124 124),(R Z7677 u64 64),Z327⟩,⟨(R Z1282 u91 91),(R (R (R Z5044 u15 15) u60 60) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2052,Z5687,Z2052,Z2052⟩,⟨(R u57 Z2917 57),Z6895,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4478,(R (R Z7845 u46 46) u64 64),(R u4 Z560 4)⟩,⟨Z1497,(R (R Z5165 u86 86) u109 109),Z1497,Z1497⟩,⟨(R u111 Z2228 111),Z5816,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3204,Z7132,Z3204,Z3204⟩⟩,⟨⟨(R u65 Z854 65),(R Z4772 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z5330,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2486 111),Z6194,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3446,(R Z7349 u46 46),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3761,Z7512,(R u68 Z161 68)⟩,⟨Z1151,(R Z4946 u15 15),Z1151,Z1151⟩,⟨Z1951,(R (R (R Z5506 u60 60) u91 91) u124 124),Z1951,Z1951⟩,⟨(R u117 Z2742 117),(R Z6694 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4112 u15 15) u60 60) u124 124),(R Z7717 u64 64),(R u68 Z367 68)⟩,⟨Z1326,(R Z5074 u86 86),Z1326,Z1326⟩,⟨(R u121 Z2112 121),(R Z5717 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2939 121),Z6972,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z609,(R (R Z4611 u60 60) u124 124),Z609,Z609⟩,⟨(R u32 Z1513 32),(R Z5192 u86 86),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2268 u60 60),(R (R Z5850 u60 60) u124 124),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u111 Z3247 111),(R Z7192 u16 16),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z928,(R (R (R Z4805 u78 78) u91 91) u109 109),Z928,Z928⟩,⟨Z1749,(R Z5365 u109 109),Z1749,Z1749⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6318 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3534,(R Z7397 u64 64),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3617,(R (R Z7430 u16 16) u46 46),(R u1 Z17 1)⟩,⟨(R u4 Z986 4),(R (R Z4851 u78 78) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1815,(R (R Z5400 u60 60) u124 124),Z1815,Z1815⟩,⟨Z2609,Z6442,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z207 65),Z3832,(R Z7619 u46 46),(R u65 Z207 65)⟩,⟨Z1178,(R (R Z4994 u15 15) u109 109),Z1178,Z1178⟩,⟨Z1977,(R (R (R Z5563 u60 60) u109 109) u124 124),Z1977,Z1977⟩,⟨(R u117 Z2784 117),(R Z6787 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4214,(R Z7759 u46 46),(R u65 Z431 65)⟩,⟨Z1394,(R Z5106 u86 86),Z1394,Z1394⟩,⟨Z2174,(R (R Z5751 u60 60) u124 124),Z2174,Z2174⟩,⟨(R u57 Z3010 57),Z7042,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u111 Z735 111),(R Z4716 u120 120),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R u32 Z1562 32),(R (R Z5265 u60 60) u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R Z2396 u78 78) u109 109),Z5998,(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨Z3351,Z7251,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3674,(R (R Z7452 u16 16) u64 64),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4891 u60 60) u78 78) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),(R Z5445 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2666,(R Z6519 u46 46),Z2666,Z2666⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3879,Z7647,(R (R Z279 u78 78) u86 86)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5021 u15 15) u109 109),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u111 Z2018 111),Z5661,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 Z2845 117),Z6839,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4326 u91 91),Z7806,(R Z515 u15 15)⟩,⟨Z1472,(R (R Z5144 u86 86) u120 120),Z1472,Z1472⟩,⟨(R Z2210 u47 47),(R (R Z5792 u109 109) u120 120),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3158,(R Z7091 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4750 u15 15) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u32 Z1617 32),(R (R Z5311 u60 60) u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u111 (R Z2450 u109 109) 111),(R Z6098 u64 64),(R u111 (R Z2450 u109 109) 111),(R u111 (R Z2450 u109 109) 111)⟩,⟨Z3413,(R Z7298 u16 16),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3729,(R (R Z7479 u16 16) u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1099,(R (R (R Z4913 u15 15) u86 86) u109 109),Z1099,Z1099⟩,⟨(R u117 Z1903 117),(R Z5479 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2726 53),(R Z6614 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z332,(R Z4054 u15 15),(R (R Z7684 u46 46) u64 64),Z332⟩,⟨Z1302,(R (R (R Z5054 u15 15) u60 60) u124 124),Z1302,Z1302⟩,⟨Z2065,(R (R Z5695 u60 60) u124 124),Z2065,Z2065⟩,⟨(R u57 Z2922 57),(R Z6916 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4520,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1501 32),(R (R Z5171 u86 86) u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u111 Z2234 111),(R Z5827 u109 109),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3208,(R Z7144 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z885,(R Z4777 u78 78),Z885,Z885⟩,⟨(R u65 Z1700 65),Z5338,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 Z2490 111),(R Z6234 u16 16),(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3489,Z7357,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3780,(R Z7527 u46 46),(R u68 Z165 68)⟩,⟨Z1158,(R (R Z4954 u15 15) u91 91),Z1158,Z1158⟩,⟨Z1961,Z5525,Z1961,Z1961⟩,⟨(R u117 Z2748 117),(R Z6716 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4120 u15 15),(R Z7726 u64 64),(R u68 Z377 68)⟩,⟨Z1331,(R Z5079 u86 86),Z1331,Z1331⟩,⟨(R u121 Z2125 121),Z5723,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),Z6986,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4644 u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1517,Z5199,Z1517,Z1517⟩,⟨Z2279,(R (R Z5860 u60 60) u124 124),Z2279,Z2279⟩,⟨Z3259,(R (R Z7198 u16 16) u46 46),Z3259,Z3259⟩⟩,⟨⟨Z941,(R (R Z4812 u78 78) u91 91),Z941,Z941⟩,⟨Z1761,Z5371,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6334 u16 16) u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3566,(R Z7403 u16 16),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3625,(R Z7435 u16 16),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),(R Z4859 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),(R (R (R Z5412 u60 60) u120 120) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2623,Z6455,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z214 65),Z3840,(R Z7632 u64 64),(R u65 Z214 65)⟩,⟨Z1182,(R Z5001 u15 15),Z1182,Z1182⟩,⟨Z2000,(R (R Z5574 u60 60) u124 124),Z2000,Z2000⟩,⟨(R u53 Z2807 53),Z6798,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z459,Z4246,(R Z7775 u64 64),Z459⟩,⟨(R Z1418 u60 60),(R (R (R Z5112 u60 60) u86 86) u124 124),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2178,Z5759,Z2178,Z2178⟩,⟨(R u57 Z3015 57),Z7058,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z739,(R (R Z4726 u60 60) u124 124),Z739,Z739⟩,⟨Z1593,(R Z5281 u120 120),Z1593,Z1593⟩,⟨(R u111 Z2432 111),Z6038,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3357,(R Z7256 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3689,(R (R Z7460 u16 16) u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),(R (R (R (R Z4898 u60 60) u78 78) u120 120) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1860 68),(R Z5455 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2692 u60 60),Z6542,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R Z303 u15 15),Z3883,Z7655,(R Z303 u15 15)⟩,⟨(R u57 Z1242 57),(R (R Z5030 u15 15) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2026,(R Z5672 u109 109),Z2026,Z2026⟩,⟨(R Z2857 u120 120),(R Z6847 u64 64),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z541,(R Z4362 u91 91),(R (R Z7814 u46 46) u64 64),Z541⟩,⟨Z1476,(R (R Z5149 u86 86) u109 109),Z1476,Z1476⟩,⟨(R u111 Z2216 111),(R (R Z5799 u60 60) u124 124),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7112,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4756 u78 78) u86 86),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z5318 u91 91),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6126,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3420,(R (R Z7306 u16 16) u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3737,(R (R Z7488 u16 16) u64 64),(R u4 Z152 4)⟩,⟨Z1129,(R (R Z4922 u15 15) u91 91),Z1129,Z1129⟩,⟨(R Z1919 u109 109),(R (R Z5486 u91 91) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2732 53),Z6646,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4068 u15 15),Z7691,(R u4 Z340 4)⟩,⟨Z1311,(R (R Z5058 u86 86) u91 91),Z1311,Z1311⟩,⟨(R Z2080 u120 120),(R Z5703 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2929 57),(R Z6940 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4549,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1505,(R (R (R Z5180 u60 60) u86 86) u124 124),Z1505,Z1505⟩,⟨Z2243,(R (R Z5834 u109 109) u120 120),Z2243,Z2243⟩,⟨(R Z3233 u64 64),(R (R Z7169 u46 46) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z899,(R Z4789 u78 78),Z899,Z899⟩,⟨Z1729,(R Z5355 u109 109),Z1729,Z1729⟩,⟨Z2494,Z6286,Z2494,Z2494⟩,⟨Z3498,(R Z7369 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3797,(R Z7556 u64 64),(R u68 Z169 68)⟩,⟨Z1163,(R (R Z4964 u15 15) u91 91),Z1163,Z1163⟩,⟨Z1965,Z5533,Z1965,Z1965⟩,⟨(R u117 Z2752 117),Z6737,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z387,(R Z4136 u86 86),Z7733,Z387⟩,⟨Z1337,(R Z5086 u86 86),Z1337,Z1337⟩,⟨Z2145,(R Z5730 u109 109),Z2145,Z2145⟩,⟨(R u57 Z2952 57),Z6995,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4664 u60 60) u124 124),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1533,Z5207,Z1533,Z1533⟩,⟨(R Z2292 u124 124),(R (R Z5866 u60 60) u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7214 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4818 u78 78) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1765,Z5381,Z1765,Z1765⟩,⟨Z2581,(R (R Z6348 u16 16) u64 64),Z2581,Z2581⟩,⟨Z3585,(R (R Z7410 u16 16) u64 64),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3594,(R (R Z7422 u16 16) u64 64),(R u1 Z6 1)⟩,⟨Z970,(R Z4838 u78 78),Z970,Z970⟩,⟨Z1790,Z5389,Z1790,Z1790⟩,⟨Z2600,Z6377,Z2600,Z2600⟩⟩,⟨⟨(R u68 Z174 68),Z3809,Z7576,(R u68 Z174 68)⟩,⟨Z1169,(R (R Z4971 u15 15) u109 109),Z1169,Z1169⟩,⟨Z1970,Z5550,Z1970,Z1970⟩,⟨(R u53 Z2757 53),Z6768,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4178 u60 60) u86 86) u124 124),(R Z7740 u64 64),(R u65 Z418 65)⟩,⟨Z1344,(R (R (R Z5094 u86 86) u91 91) u109 109),Z1344,Z1344⟩,⟨(R Z2161 u46 46),(R (R Z5740 u60 60) u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2977 121),(R Z7021 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R Z4698 u60 60) u124 124),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R Z5218 u91 91) u120 120),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z5872 u60 60) u124 124),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3319,(R Z7237 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,(R Z7442 u16 16),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),(R Z4874 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),(R Z5419 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2649,Z6486,Z2649,Z2649⟩⟩,⟨⟨Z242,Z3868,(R Z7639 u46 46),Z242⟩,⟨(R u32 Z1191 32),(R (R (R Z5009 u15 15) u60 60) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2007,Z5586,Z2007,Z2007⟩,⟨(R u53 Z2818 53),(R Z6825 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z482,Z4274,(R Z7787 u46 46),Z482⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5134 u86 86) u120 120),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2184,(R (R Z5771 u60 60) u124 124),Z2184,Z2184⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7076 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u111 Z746 111),(R (R Z4739 u15 15) u78 78),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5291 u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u111 Z2437 111),Z6066,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3380,(R Z7279 u46 46),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3713,(R Z7468 u16 16),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1087,(R Z4903 u78 78),Z1087,Z1087⟩,⟨(R u53 Z1874 53),(R Z5463 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2716 u124 124),(R Z6568 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z315,(R Z3993 u78 78),(R Z7672 u64 64),Z315⟩,⟨(R u121 Z1271 121),(R (R (R Z5039 u15 15) u60 60) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2042,(R (R Z5683 u109 109) u120 120),Z2042,Z2042⟩,⟨(R Z2883 u64 64),(R Z6873 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4412 u60 60) u124 124),(R Z7836 u64 64),(R u4 Z548 4)⟩,⟨Z1487,(R (R Z5161 u86 86) u120 120),Z1487,Z1487⟩,⟨Z2224,(R Z5813 u120 120),Z2224,Z2224⟩,⟨Z3199,(R Z7127 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4765 u60 60) u78 78) u86 86) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1672 1),(R Z5326 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u111 Z2483 111),(R Z6166 u64 64),(R u111 Z2483 111),(R u111 Z2483 111)⟩,⟨Z3428,(R Z7342 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3758,(R Z7508 u46 46),(R u4 Z157 4)⟩,⟨Z1137,(R Z4936 u15 15),Z1137,Z1137⟩,⟨(R Z1945 u46 46),(R (R (R Z5500 u60 60) u91 91) u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2739 117),(R Z6670 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4106 u15 15) u120 120),(R Z7704 u64 64),(R u68 Z361 68)⟩,⟨Z1320,(R Z5066 u86 86),Z1320,Z1320⟩,⟨(R u57 Z2089 57),(R (R Z5714 u60 60) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2936 121),(R Z6958 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z599,(R (R Z4579 u60 60) u124 124),Z599,Z599⟩,⟨Z1510,(R (R Z5189 u86 86) u120 120),Z1510,Z1510⟩,⟨Z2264,(R (R Z5844 u60 60) u124 124),Z2264,Z2264⟩,⟨Z3244,(R Z7189 u16 16),Z3244,Z3244⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z4802 u78 78) u91 91),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1743,Z5362,Z1743,Z1743⟩,⟨Z2499,(R Z6310 u16 16),Z2499,Z2499⟩,⟨Z3530,(R Z7388 u46 46),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3614,(R Z7426 u16 16),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),(R (R (R Z4846 u60 60) u78 78) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1808,(R Z5395 u109 109),Z1808,Z1808⟩,⟨Z2606,(R Z6398 u64 64),Z2606,Z2606⟩⟩,⟨⟨(R u1 Z186 1),Z3829,(R Z7596 u64 64),(R u1 Z186 1)⟩,⟨Z1175,(R Z4978 u15 15),Z1175,Z1175⟩,⟨Z1974,Z5557,Z1974,Z1974⟩,⟨(R u53 Z2761 53),(R Z6782 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4196 u91 91),Z7754,(R u65 Z427 65)⟩,⟨Z1351,(R Z5103 u86 86),Z1351,Z1351⟩,⟨Z2169,(R Z5748 u120 120),Z2169,Z2169⟩,⟨(R u121 Z2981 121),(R (R Z7033 u46 46) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z732,(R (R (R Z4711 u60 60) u120 120) u124 124),Z732,Z732⟩,⟨(R u32 Z1557 32),Z5247,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2388,Z5982,Z2388,Z2388⟩,⟨Z3337,Z7248,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R Z7448 u16 16),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R (R Z4882 u78 78) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),(R (R (R Z5428 u60 60) u91 91) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2661,Z6502,Z2661,Z2661⟩⟩,⟨⟨Z251,Z3876,Z7644,Z251⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R Z5017 u15 15) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u111 Z2011 111),Z5657,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2822 53),Z6831,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z492 u78 78),Z4305,Z7801,(R Z492 u78 78)⟩,⟨Z1469,(R Z5139 u86 86),Z1469,Z1469⟩,⟨Z2188,(R Z5785 u120 120),Z2188,Z2188⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7081 u16 16) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u111 Z751 111),(R (R (R Z4747 u15 15) u78 78) u120 120),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R u32 Z1607 32),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u111 Z2447 111),Z6078,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3386,(R Z7295 u16 16),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3722,(R Z7474 u16 16),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1095,(R (R Z4907 u15 15) u86 86),Z1095,Z1095⟩,⟨(R u53 Z1888 53),(R (R Z5473 u91 91) u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2722 53),Z6602,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z328,(R (R (R Z4040 u60 60) u78 78) u124 124),(R Z7678 u46 46),Z328⟩,⟨Z1288,(R (R (R Z5048 u15 15) u60 60) u124 124),Z1288,Z1288⟩,⟨Z2053,(R (R Z5690 u60 60) u124 124),Z2053,Z2053⟩,⟨(R u57 Z2918 57),(R Z6900 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4482 u109 109),(R (R Z7851 u46 46) u64 64),(R u4 Z561 4)⟩,⟨Z1498,(R (R Z5167 u86 86) u109 109),Z1498,Z1498⟩,⟨Z2230,(R (R Z5819 u109 109) u120 120),Z2230,Z2230⟩,⟨Z3205,(R Z7133 u46 46),Z3205,Z3205⟩⟩,⟨⟨Z859,(R Z4773 u78 78),Z859,Z859⟩,⟨(R u65 Z1692 65),Z5331,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2487 111),Z6196,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3451,(R Z7352 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3762,Z7514,(R u68 Z162 68)⟩,⟨Z1153,(R (R Z4948 u15 15) u120 120),Z1153,Z1153⟩,⟨Z1952,(R (R (R Z5507 u60 60) u91 91) u124 124),Z1952,Z1952⟩,⟨(R u117 Z2744 117),(R (R Z6698 u46 46) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4114 u15 15),(R Z7719 u46 46),(R u68 Z371 68)⟩,⟨Z1328,(R Z5076 u86 86),Z1328,Z1328⟩,⟨(R u121 Z2117 121),Z5718,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2941 121),Z6976,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z620 u15 15),Z4616,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u32 Z1514 32),(R Z5193 u91 91),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2269,(R (R Z5851 u60 60) u124 124),Z2269,Z2269⟩,⟨(R u111 Z3254 111),(R Z7193 u16 16),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z935,(R (R (R Z4809 u78 78) u91 91) u120 120),Z935,Z935⟩,⟨Z1750,Z5366,Z1750,Z1750⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6322 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3540,(R Z7399 u16 16),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R Z7432 u16 16),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),(R Z4852 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1816,(R (R Z5405 u60 60) u124 124),Z1816,Z1816⟩,⟨Z2610,(R Z6446 u64 64),Z2610,Z2610⟩⟩,⟨⟨(R u65 Z208 65),Z3833,Z7621,(R u65 Z208 65)⟩,⟨Z1179,(R Z4995 u15 15),Z1179,Z1179⟩,⟨Z1984,(R Z5565 u109 109),Z1984,Z1984⟩,⟨(R u117 Z2785 117),(R (R Z6789 u16 16) u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z436,(R Z4238 u120 120),(R Z7762 u64 64),Z436⟩,⟨(R u32 Z1395 32),(R (R Z5107 u86 86) u109 109),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2175,Z5752,Z2175,Z2175⟩,⟨(R u57 Z3011 57),Z7043,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z736,(R Z4720 u120 120),Z736,Z736⟩,⟨Z1566,Z5266,Z1566,Z1566⟩,⟨(R (R Z2397 u78 78) u109 109),(R Z6014 u46 46),(R (R Z2397 u78 78) u109 109),(R (R Z2397 u78 78) u109 109)⟩,⟨Z3352,Z7252,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3675,(R Z7455 u16 16),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4893 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1854 68),(R (R (R Z5451 u60 60) u91 91) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2667,Z6526,Z2667,Z2667⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3880,(R Z7648 u46 46),(R (R Z280 u78 78) u86 86)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5022 u15 15),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u111 Z2020 111),Z5662,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u117 Z2846 117),Z6842,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z517,(R Z4334 u91 91),(R Z7807 u64 64),Z517⟩,⟨Z1473,(R (R (R Z5145 u60 60) u86 86) u124 124),Z1473,Z1473⟩,⟨(R Z2212 u47 47),(R (R (R Z5793 u60 60) u109 109) u124 124),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7094 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z4752 u78 78) u86 86),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u32 (R Z1627 u16 16) 32),Z5312,(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨(R u111 (R Z2451 u109 109) 111),(R Z6100 u64 64),(R u111 (R Z2451 u109 109) 111),(R u111 (R Z2451 u109 109) 111)⟩,⟨Z3415,(R Z7301 u16 16),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3732,(R (R Z7482 u16 16) u64 64),(R u4 Z145 4)⟩,⟨Z1100,(R (R (R Z4917 u15 15) u86 86) u120 120),Z1100,Z1100⟩,⟨(R u117 Z1907 117),(R Z5480 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2728 53),Z6622,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z333,(R Z4056 u15 15),(R Z7687 u64 64),Z333⟩,⟨Z1305,(R (R (R Z5055 u15 15) u60 60) u124 124),Z1305,Z1305⟩,⟨(R Z2077 u120 120),(R Z5698 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2926 57),(R Z6933 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4538 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1502 32),(R (R Z5174 u86 86) u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2235,(R Z5831 u109 109),Z2235,Z2235⟩,⟨Z3209,Z7158,Z3209,Z3209⟩⟩,⟨⟨Z887,(R Z4779 u78 78),Z887,Z887⟩,⟨(R u65 Z1703 65),Z5339,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2491,Z6262,Z2491,Z2491⟩,⟨Z3491,(R Z7358 u46 46),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3786,(R Z7530 u64 64),(R u68 Z166 68)⟩,⟨Z1160,(R (R Z4956 u15 15) u91 91),Z1160,Z1160⟩,⟨Z1962,(R Z5528 u120 120),Z1962,Z1962⟩,⟨(R u117 Z2749 117),Z6721,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4122 u86 86),(R Z7728 u46 46),(R u68 Z378 68)⟩,⟨Z1334,(R (R Z5080 u86 86) u109 109),Z1334,Z1334⟩,⟨(R Z2131 u109 109),Z5724,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2945 121),(R Z6988 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4658 u120 120),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1518,(R Z5200 u109 109),Z1518,Z1518⟩,⟨(R Z2289 u124 124),(R (R Z5861 u60 60) u124 124),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3293,(R Z7200 u16 16),Z3293,Z3293⟩⟩,⟨⟨Z942,(R Z4814 u78 78),Z942,Z942⟩,⟨Z1762,Z5372,Z1762,Z1762⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6336 u16 16) u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3568,(R Z7405 u16 16),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R Z7436 u16 16),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),(R (R Z4864 u78 78) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),(R Z5414 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2639,Z6456,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z218 65),Z3841,Z7633,(R u65 Z218 65)⟩,⟨Z1183,(R Z5002 u15 15),Z1183,Z1183⟩,⟨(R Z2001 u47 47),(R (R (R Z5581 u60 60) u120 120) u124 124),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2808 53),Z6818,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z461,Z4250,(R Z7781 u64 64),Z461⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5114 u86 86),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2180,Z5760,Z2180,Z2180⟩,⟨(R u121 Z3036 121),(R Z7068 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u111 Z740 111),Z4732,(R u111 Z740 111),(R u111 Z740 111)⟩,⟨Z1594,Z5283,Z1594,Z1594⟩,⟨(R u111 Z2433 111),(R Z6042 u16 16),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3359,(R Z7261 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3691,(R Z7462 u16 16),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4899 u78 78) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1862 68),(R (R Z5456 u91 91) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2696,Z6546,Z2696,Z2696⟩⟩,⟨⟨Z304,Z3884,(R Z7656 u46 46),Z304⟩,⟨(R u57 Z1244 57),(R (R (R Z5032 u15 15) u109 109) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2030,(R Z5676 u120 120),Z2030,Z2030⟩,⟨Z2869,(R Z6852 u46 46),Z2869,Z2869⟩⟩,⟨⟨(R Z543 u91 91),Z4378,(R Z7826 u64 64),(R Z543 u91 91)⟩,⟨Z1478,(R (R Z5153 u86 86) u120 120),Z1478,Z1478⟩,⟨(R u111 Z2220 111),(R (R Z5804 u60 60) u124 124),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R Z3183 u46 46),(R Z7114 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z811,(R (R Z4757 u78 78) u86 86),Z811,Z811⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R Z5319 u91 91) u109 109),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),Z6130,(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3422,Z7332,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3738,Z7495,(R u4 Z153 4)⟩,⟨Z1130,(R Z4925 u15 15),Z1130,Z1130⟩,⟨Z1924,(R (R Z5487 u91 91) u109 109),Z1924,Z1924⟩,⟨(R u53 Z2735 53),(R Z6650 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4080 u15 15),Z7692,(R u4 Z341 4)⟩,⟨Z1315,(R Z5062 u86 86),Z1315,Z1315⟩,⟨(R Z2081 u120 120),(R Z5704 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2930 121),(R Z6941 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4551,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1506,(R Z5182 u86 86),Z1506,Z1506⟩,⟨Z2247,(R (R (R Z5835 u60 60) u109 109) u124 124),Z2247,Z2247⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7172 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z4795 u78 78) u120 120),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1734,Z5356,Z1734,Z1734⟩,⟨Z2495,(R Z6294 u16 16),Z2495,Z2495⟩,⟨Z3501,(R Z7379 u46 46),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3799,(R Z7560 u64 64),(R u68 Z170 68)⟩,⟨Z1164,(R (R Z4965 u15 15) u91 91),Z1164,Z1164⟩,⟨Z1966,Z5535,Z1966,Z1966⟩,⟨Z2753,(R Z6747 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z389 1),(R Z4146 u86 86),Z7734,(R u1 Z389 1)⟩,⟨Z1338,(R Z5087 u86 86),Z1338,Z1338⟩,⟨Z2151,(R Z5731 u109 109),Z2151,Z2151⟩,⟨(R u57 Z2953 57),(R Z7000 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z657,(R Z4678 u120 120),Z657,Z657⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z5208 u91 91),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R Z2293 u124 124),(R (R Z5867 u60 60) u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3314 u96 96) u120 120),Z7217,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z966,(R (R Z4822 u78 78) u120 120),Z966,Z966⟩,⟨Z1782,(R Z5382 u109 109),Z1782,Z1782⟩,⟨Z2582,Z6354,Z2582,Z2582⟩,⟨Z3586,(R Z7411 u16 16),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,(R Z7423 u16 16),(R u1 Z8 1)⟩,⟨(R u4 Z973 4),(R (R Z4841 u78 78) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1799,(R Z5391 u109 109),Z1799,Z1799⟩,⟨Z2601,Z6379,Z2601,Z2601⟩⟩,⟨⟨Z175,Z3823,(R Z7577 u64 64),Z175⟩,⟨Z1172,(R Z4973 u15 15),Z1172,Z1172⟩,⟨Z1971,(R Z5551 u109 109),Z1971,Z1971⟩,⟨(R u53 Z2758 53),Z6769,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4182 u86 86),Z7743,(R u65 Z421 65)⟩,⟨Z1346,(R (R (R (R Z5099 u60 60) u86 86) u91 91) u124 124),Z1346,Z1346⟩,⟨Z2163,Z5742,Z2163,Z2163⟩,⟨(R u121 Z2978 121),(R Z7023 u46 46),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z4702,(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1553,(R (R (R Z5219 u60 60) u91 91) u124 124),Z1553,Z1553⟩,⟨(R Z2320 u46 46),Z5954,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3323,Z7238,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R (R Z7443 u16 16) u64 64),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),(R Z5422 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2657,(R Z6489 u64 64),Z2657,Z2657⟩⟩,⟨⟨Z248,Z3873,Z7641,Z248⟩,⟨Z1195,(R Z5012 u15 15),Z1195,Z1195⟩,⟨(R u111 Z2008 111),Z5653,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2819 53),(R Z6828 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4298 u120 120),(R Z7790 u64 64),(R Z487 u78 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z5135 u60 60) u86 86) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2185,(R (R Z5776 u60 60) u124 124),Z2185,Z2185⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7077 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u111 Z747 111),(R (R Z4740 u15 15) u78 78),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5294 u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u111 Z2444 111),Z6070,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3382,(R Z7282 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3716,(R Z7469 u16 16),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,(R (R Z4904 u15 15) u86 86),Z1088,Z1088⟩,⟨(R u53 Z1877 53),(R Z5464 u91 91),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6570,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨Z321,(R Z4002 u78 78),(R Z7674 u46 46),Z321⟩,⟨(R u121 Z1279 121),(R Z5040 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2044,(R (R (R Z5684 u60 60) u109 109) u124 124),Z2044,Z2044⟩,⟨(R u57 Z2914 57),(R (R Z6880 u46 46) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4414,(R (R Z7839 u46 46) u64 64),(R u4 Z554 4)⟩,⟨Z1495,(R (R (R Z5162 u60 60) u86 86) u124 124),Z1495,Z1495⟩,⟨Z2225,(R (R Z5814 u60 60) u124 124),Z2225,Z2225⟩,⟨Z3200,Z7128,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4766 u78 78) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1674 1),Z5328,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u111 Z2484 111),Z6170,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3430,Z7343,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3759,Z7510,(R u4 Z158 4)⟩,⟨Z1143,(R Z4940 u15 15),Z1143,Z1143⟩,⟨(R Z1948 u46 46),(R (R (R (R Z5503 u60 60) u91 91) u120 120) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2740 117),(R Z6674 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4108 u15 15) u120 120),(R Z7708 u46 46),(R u68 Z365 68)⟩,⟨Z1322,(R (R (R Z5070 u60 60) u86 86) u124 124),Z1322,Z1322⟩,⟨(R u57 Z2095 57),Z5715,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2937 121),Z6965,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z606,Z4604,Z606,Z606⟩,⟨(R u32 Z1511 32),(R (R (R Z5190 u60 60) u86 86) u124 124),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2266 u60 60),(R (R (R Z5847 u60 60) u120 120) u124 124),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u111 Z3245 111),(R Z7190 u16 16),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z917,(R (R Z4803 u78 78) u91 91),Z917,Z917⟩,⟨Z1744,Z5363,Z1744,Z1744⟩,⟨Z2500,(R Z6312 u16 16),Z2500,Z2500⟩,⟨Z3531,(R Z7391 u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3615,(R Z7428 u16 16),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),(R Z4847 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1813,(R Z5396 u109 109),Z1813,Z1813⟩,⟨Z2607,Z6418,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z202 65),Z3830,(R Z7601 u46 46),(R u65 Z202 65)⟩,⟨Z1176,(R Z4991 u15 15),Z1176,Z1176⟩,⟨Z1975,Z5558,Z1975,Z1975⟩,⟨(R u53 Z2762 53),(R Z6783 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4210,(R Z7755 u46 46),(R u65 Z428 65)⟩,⟨Z1358,(R Z5104 u86 86),Z1358,Z1358⟩,⟨Z2171,(R Z5749 u120 120),Z2171,Z2171⟩,⟨(R u121 Z2982 121),(R Z7036 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z733,(R (R (R Z4712 u60 60) u120 120) u124 124),Z733,Z733⟩,⟨(R u32 Z1558 32),Z5259,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2391,Z5985,Z2391,Z2391⟩,⟨Z3339,Z7249,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R (R Z7449 u16 16) u46 46),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z4885 u78 78) u120 120),Z1023,Z1023⟩,⟨(R u68 Z1848 68),(R Z5429 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2663,(R Z6517 u46 46),Z2663,Z2663⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3877,Z7645,(R (R Z275 u78 78) u86 86)⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R (R Z5018 u15 15) u60 60) u124 124),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u111 Z2012 111),(R Z5659 u120 120),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2843 117),(R Z6835 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z493,Z4306,(R Z7802 u64 64),Z493⟩,⟨Z1470,(R (R Z5140 u86 86) u109 109),Z1470,Z1470⟩,⟨Z2189,(R (R Z5786 u60 60) u124 124),Z2189,Z2189⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7085,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z752,(R (R (R (R Z4748 u15 15) u60 60) u78 78) u124 124),Z752,Z752⟩,⟨(R u32 Z1608 32),(R Z5309 u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u111 (R Z2448 u109 109) 111),(R Z6086 u46 46),(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩,⟨Z3390,(R Z7296 u16 16),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3726,(R (R Z7475 u16 16) u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1097,(R (R Z4909 u15 15) u86 86),Z1097,Z1097⟩,⟨(R u53 Z1891 53),(R (R Z5477 u91 91) u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2724 53),Z6606,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z329,(R Z4046 u78 78),(R Z7681 u64 64),Z329⟩,⟨Z1299,(R (R (R (R Z5051 u15 15) u60 60) u120 120) u124 124),Z1299,Z1299⟩,⟨Z2055,Z5692,Z2055,Z2055⟩,⟨(R u57 Z2920 57),(R Z6902 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4502 u60 60) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1499,(R (R (R Z5168 u86 86) u109 109) u120 120),Z1499,Z1499⟩,⟨(R u111 Z2232 111),(R (R (R Z5820 u60 60) u109 109) u124 124),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3206,(R Z7136 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z864,(R Z4775 u78 78),Z864,Z864⟩,⟨(R u65 Z1694 65),(R Z5332 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2488 111),Z6202,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3456,Z7353,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3763,(R Z7518 u46 46),(R u68 Z163 68)⟩,⟨Z1156,(R (R (R Z4949 u15 15) u60 60) u124 124),Z1156,Z1156⟩,⟨Z1954,(R Z5508 u91 91),Z1954,Z1954⟩,⟨(R u117 Z2745 117),(R (R Z6700 u46 46) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4116 u15 15),(R Z7722 u64 64),(R u68 Z372 68)⟩,⟨Z1329,(R Z5077 u86 86),Z1329,Z1329⟩,⟨(R u121 Z2119 121),(R Z5721 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2942 121),(R Z6981 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z637,(R (R Z4636 u109 109) u120 120),Z637,Z637⟩,⟨(R u32 Z1515 32),Z5196,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2270,(R (R (R Z5857 u60 60) u120 120) u124 124),Z2270,Z2270⟩,⟨(R u111 Z3256 111),(R Z7194 u16 16),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z938,(R (R (R (R Z4810 u60 60) u78 78) u91 91) u124 124),Z938,Z938⟩,⟨Z1755,(R Z5369 u120 120),Z1755,Z1755⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6326 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3543,(R Z7400 u16 16),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R (R Z7433 u16 16) u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),(R (R Z4855 u78 78) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1817,Z5407,Z1817,Z1817⟩,⟨Z2611,Z6453,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z212 65),Z3835,(R Z7622 u64 64),(R u65 Z212 65)⟩,⟨Z1180,(R (R Z4998 u15 15) u120 120),Z1180,Z1180⟩,⟨Z1996,(R Z5568 u120 120),Z1996,Z1996⟩,⟨(R u117 Z2787 117),(R Z6791 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z440,(R Z4240 u120 120),(R (R Z7765 u46 46) u64 64),Z440⟩,⟨Z1396,(R Z5108 u86 86),Z1396,Z1396⟩,⟨Z2176,(R Z5753 u109 109),Z2176,Z2176⟩,⟨(R u57 Z3012 57),(R Z7053 u16 16),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z737,(R (R Z4722 u60 60) u124 124),Z737,Z737⟩,⟨Z1568,(R Z5273 u120 120),Z1568,Z1568⟩,⟨(R (R Z2398 u78 78) u109 109),Z6030,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3353,(R Z7253 u46 46),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3677,(R Z7456 u16 16),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z4894 u78 78) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1857 68),(R Z5453 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2670,(R Z6530 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z281,Z3881,Z7650,Z281⟩,⟨Z1235,(R (R (R Z5026 u15 15) u60 60) u124 124),Z1235,Z1235⟩,⟨(R u111 Z2021 111),(R (R Z5669 u60 60) u124 124),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2847 117),Z6843,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z532,(R (R (R Z4358 u60 60) u91 91) u124 124),Z7810,Z532⟩,⟨Z1474,(R Z5146 u86 86),Z1474,Z1474⟩,⟨Z2213,(R Z5794 u109 109),Z2213,Z2213⟩,⟨(R Z3180 u64 64),Z7107,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R (R Z4753 u78 78) u86 86) u91 91),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5315 u91 91),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u111 (R Z2453 u109 109) 111),(R Z6110 u16 16),(R u111 (R Z2453 u109 109) 111),(R u111 (R Z2453 u109 109) 111)⟩,⟨Z3417,(R (R Z7303 u16 16) u46 46),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3733,(R (R Z7484 u16 16) u46 46),(R u4 Z146 4)⟩,⟨Z1101,(R (R (R (R Z4918 u15 15) u60 60) u86 86) u124 124),Z1101,Z1101⟩,⟨(R u117 Z1909 117),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2729 53),(R Z6626 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z334,(R Z4060 u15 15),Z7688,Z334⟩,⟨Z1308,(R Z5056 u15 15),Z1308,Z1308⟩,⟨Z2078,(R (R Z5699 u60 60) u124 124),Z2078,Z2078⟩,⟨(R u57 Z2927 57),(R Z6934 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4540 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1503 32),(R (R (R Z5175 u60 60) u86 86) u124 124),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2239,(R (R (R (R Z5832 u60 60) u109 109) u120 120) u124 124),Z2239,Z2239⟩,⟨Z3211,(R Z7159 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z888,(R (R (R Z4781 u60 60) u78 78) u124 124),Z888,Z888⟩,⟨Z1706,Z5352,Z1706,Z1706⟩,⟨Z2492,Z6274,Z2492,Z2492⟩,⟨Z3493,(R Z7361 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3789,Z7533,(R u68 Z167 68)⟩,⟨Z1161,(R (R (R Z4958 u15 15) u91 91) u109 109),Z1161,Z1161⟩,⟨Z1963,(R (R Z5529 u60 60) u124 124),Z1963,Z1963⟩,⟨(R u117 Z2750 117),(R Z6733 u16 16),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4124 u86 86),(R (R Z7729 u46 46) u64 64),(R u68 Z379 68)⟩,⟨Z1335,(R (R Z5084 u86 86) u120 120),Z1335,Z1335⟩,⟨Z2136,(R (R Z5728 u109 109) u120 120),Z2136,Z2136⟩,⟨Z2946,(R Z6991 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4662 u60 60) u124 124),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1519,(R Z5204 u120 120),Z1519,Z1519⟩,⟨Z2290,Z5862,Z2290,Z2290⟩,⟨(R (R Z3311 u120 120) u124 124),(R (R Z7201 u16 16) u64 64),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨Z950,(R Z4815 u78 78),Z950,Z950⟩,⟨Z1763,(R Z5374 u109 109),Z1763,Z1763⟩,⟨Z2560,(R Z6342 u16 16),Z2560,Z2560⟩,⟨Z3579,(R (R Z7407 u16 16) u46 46),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R Z7438 u16 16),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z4865 u60 60) u78 78) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),(R (R Z5415 u60 60) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2645,Z6462,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z219 65),Z3854,Z7634,(R u65 Z219 65)⟩,⟨(R u32 Z1184 32),(R Z5003 u15 15),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2003 u47 47),(R Z5583 u120 120),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2809 53),Z6819,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z462,(R Z4254 u91 91),(R Z7783 u46 46),Z462⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5127 u86 86),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2181,(R (R Z5764 u109 109) u120 120),Z2181,Z2181⟩,⟨(R u121 Z3037 121),(R Z7070 u16 16),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u111 Z741 111),(R (R (R Z4733 u15 15) u78 78) u86 86),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨Z1595,Z5284,Z1595,Z1595⟩,⟨(R u111 Z2434 111),Z6050,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3373,(R Z7264 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3696,(R Z7463 u16 16),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4900 u78 78) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1863 68),(R (R Z5460 u91 91) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6550,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R Z306 u15 15),Z3885,(R Z7659 u64 64),(R Z306 u15 15)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5033 u15 15) u60 60) u109 109) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2032,(R (R Z5677 u60 60) u124 124),Z2032,Z2032⟩,⟨Z2878,(R Z6855 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R Z544 u91 91),(R Z4406 u120 120),(R (R Z7829 u46 46) u64 64),(R Z544 u91 91)⟩,⟨Z1479,(R (R (R Z5154 u60 60) u86 86) u124 124),Z1479,Z1479⟩,⟨(R u111 Z2221 111),Z5806,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3196,(R Z7117 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4758 u78 78) u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R Z5323 u91 91) u120 120),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),Z6138,(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3424,Z7333,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3739,Z7501,(R u4 Z154 4)⟩,⟨Z1132,(R (R Z4929 u15 15) u109 109),Z1132,Z1132⟩,⟨Z1928,(R (R (R Z5491 u60 60) u91 91) u124 124),Z1928,Z1928⟩,⟨(R u53 Z2736 53),(R Z6658 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4088 u15 15),(R Z7693 u46 46),(R u4 Z346 4)⟩,⟨Z1316,(R Z5063 u86 86),Z1316,Z1316⟩,⟨(R Z2082 u120 120),(R (R Z5706 u60 60) u124 124),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2932 121),(R (R Z6942 u16 16) u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4566,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1507,(R (R Z5183 u86 86) u120 120),Z1507,Z1507⟩,⟨Z2249,(R (R (R Z5836 u60 60) u109 109) u124 124),Z2249,Z2249⟩,⟨(R (R Z3235 u47 47) u64 64),Z7178,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R Z4796 u60 60) u78 78) u124 124),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1735,(R Z5359 u120 120),Z1735,Z1735⟩,⟨Z2496,(R Z6298 u16 16),Z2496,Z2496⟩,⟨Z3503,Z7383,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3801,(R Z7566 u64 64),(R u68 Z171 68)⟩,⟨Z1165,(R Z4967 u15 15),Z1165,Z1165⟩,⟨Z1967,(R Z5538 u120 120),Z1967,Z1967⟩,⟨(R u53 Z2754 53),(R Z6749 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4150 u86 86),Z7735,(R u1 Z392 1)⟩,⟨Z1339,(R (R Z5088 u86 86) u91 91),Z1339,Z1339⟩,⟨Z2152,Z5732,Z2152,Z2152⟩,⟨(R u57 Z2954 57),(R Z7005 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z658,(R (R Z4682 u60 60) u124 124),Z658,Z658⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5212 u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2294 u124 124),(R (R (R Z5869 u60 60) u120 120) u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7223 u46 46),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4823 u60 60) u78 78) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1787,(R Z5386 u120 120),Z1787,Z1787⟩,⟨Z2585,Z6358,Z2585,Z2585⟩,⟨Z3589,(R Z7414 u16 16),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3596,(R Z7424 u16 16),(R u1 Z11 1)⟩,⟨(R u4 Z976 4),(R Z4842 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,(R (R Z5393 u109 109) u120 120),Z1803,Z1803⟩,⟨Z2602,(R Z6386 u46 46),Z2602,Z2602⟩⟩,⟨⟨(R u1 Z176 1),Z3826,Z7586,(R u1 Z176 1)⟩,⟨Z1173,(R (R Z4975 u15 15) u120 120),Z1173,Z1173⟩,⟨Z1972,(R Z5555 u120 120),Z1972,Z1972⟩,⟨(R u53 Z2759 53),(R Z6779 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4186 u86 86),(R Z7747 u64 64),(R u65 Z422 65)⟩,⟨Z1347,(R (R Z5100 u86 86) u91 91),Z1347,Z1347⟩,⟨Z2164,(R (R Z5744 u60 60) u124 124),Z2164,Z2164⟩,⟨(R u121 Z2979 121),(R Z7026 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4709 u60 60) u120 120) u124 124),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u32 Z1554 32),(R Z5220 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2385,(R Z5970 u16 16),Z2385,Z2385⟩,⟨Z3331,(R Z7244 u46 46),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R Z7444 u16 16),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),(R (R (R (R Z4880 u60 60) u78 78) u109 109) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),(R (R Z5423 u91 91) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2659,(R Z6490 u64 64),Z2659,Z2659⟩⟩,⟨⟨Z249,Z3874,(R Z7642 u64 64),Z249⟩,⟨(R u32 Z1197 32),(R (R Z5013 u15 15) u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2009,Z5654,Z2009,Z2009⟩,⟨(R u53 Z2820 53),Z6829,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4302 u60 60) u124 124),(R (R Z7793 u46 46) u64 64),(R Z488 u78 78)⟩,⟨Z1447,(R Z5137 u86 86),Z1447,Z1447⟩,⟨Z2186,(R (R Z5780 u60 60) u124 124),Z2186,Z2186⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7078 u16 16) u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u111 Z749 111),(R (R Z4741 u15 15) u78 78),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5295 u60 60) u124 124),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u111 Z2445 111),Z6074,(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3384,(R (R Z7289 u46 46) u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3718,(R (R Z7470 u16 16) u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,(R (R Z4905 u15 15) u86 86),Z1090,Z1090⟩,⟨(R u53 Z1879 53),(R (R Z5465 u91 91) u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6586 u46 46),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨Z323,(R Z4006 u78 78),Z7676,Z323⟩,⟨(R u121 Z1280 121),(R Z5041 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2050,(R Z5686 u109 109),Z2050,Z2050⟩,⟨(R u57 Z2916 57),(R Z6883 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4416,(R Z7842 u64 64),(R u4 Z555 4)⟩,⟨Z1496,(R Z5164 u86 86),Z1496,Z1496⟩,⟨(R u111 Z2226 111),(R (R Z5815 u60 60) u124 124),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3203,Z7131,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4767 u78 78) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1680,Z5329,Z1680,Z1680⟩,⟨(R u111 Z2485 111),(R Z6174 u16 16),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3445,Z7344,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3760,(R Z7511 u64 64),(R u68 Z160 68)⟩,⟨Z1146,(R (R Z4944 u15 15) u109 109),Z1146,Z1146⟩,⟨(R Z1949 u46 46),(R (R Z5505 u91 91) u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2741 117),(R Z6686 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4110 u15 15) u60 60) u124 124),(R Z7714 u46 46),(R u68 Z366 68)⟩,⟨Z1325,(R Z5072 u86 86),Z1325,Z1325⟩,⟨(R u57 Z2097 57),Z5716,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2938 121),(R Z6970 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z608,(R (R Z4610 u60 60) u124 124),Z608,Z608⟩,⟨(R u32 Z1512 32),(R (R (R Z5191 u60 60) u86 86) u124 124),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2267 u60 60),(R Z5849 u120 120),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3246,(R Z7191 u16 16),Z3246,Z3246⟩⟩,⟨⟨Z922,(R (R Z4804 u78 78) u91 91),Z922,Z922⟩,⟨Z1746,Z5364,Z1746,Z1746⟩,⟨Z2506,(R Z6314 u16 16),Z2506,Z2506⟩,⟨Z3533,(R (R Z7394 u46 46) u64 64),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3616,(R Z7429 u16 16),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R Z4848 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1814,(R Z5399 u120 120),Z1814,Z1814⟩,⟨Z2608,Z6425,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z206 65),Z3831,(R Z7604 u64 64),(R u65 Z206 65)⟩,⟨Z1177,(R Z4992 u15 15),Z1177,Z1177⟩,⟨Z1976,(R (R Z5562 u109 109) u120 120),Z1976,Z1976⟩,⟨(R u53 Z2763 53),(R Z6784 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4212,(R Z7758 u64 64),(R u65 Z430 65)⟩,⟨Z1363,(R Z5105 u86 86),Z1363,Z1363⟩,⟨Z2173,(R (R Z5750 u60 60) u124 124),Z2173,Z2173⟩,⟨Z2999,(R Z7038 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z734,(R Z4714 u120 120),Z734,Z734⟩,⟨(R u32 Z1560 32),(R Z5260 u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2395 u109 109),Z5990,(R Z2395 u109 109),(R Z2395 u109 109)⟩,⟨Z3341,Z7250,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3671,(R Z7451 u16 16),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z4886 u60 60) u78 78) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1851 68),(R Z5430 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2665,(R Z6518 u46 46),Z2665,Z2665⟩⟩,⟨⟨(R Z277 u86 86),Z3878,Z7646,(R Z277 u86 86)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5020 u15 15),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u111 Z2014 111),(R (R Z5660 u60 60) u124 124),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2844 117),(R Z6838 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z514 u15 15),Z4307,Z7803,(R Z514 u15 15)⟩,⟨Z1471,(R Z5141 u86 86),Z1471,Z1471⟩,⟨Z2198,(R (R Z5787 u60 60) u124 124),Z2198,Z2198⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7087,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4749 u15 15) u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u32 Z1611 32),(R (R Z5310 u60 60) u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u111 (R Z2449 u109 109) 111),Z6094,(R u111 (R Z2449 u109 109) 111),(R u111 (R Z2449 u109 109) 111)⟩,⟨Z3412,(R Z7297 u16 16),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3727,(R (R Z7478 u16 16) u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,(R (R Z4911 u15 15) u86 86),Z1098,Z1098⟩,⟨(R u117 Z1900 117),(R (R (R Z5478 u60 60) u91 91) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2725 53),Z6610,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z330,(R (R Z4052 u15 15) u86 86),(R Z7683 u46 46),Z330⟩,⟨Z1300,(R (R Z5053 u15 15) u120 120),Z1300,Z1300⟩,⟨Z2058,(R Z5694 u120 120),Z2058,Z2058⟩,⟨(R u57 Z2921 57),Z6907,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4506,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1500,(R (R (R (R Z5169 u60 60) u86 86) u109 109) u124 124),Z1500,Z1500⟩,⟨(R u111 Z2233 111),(R (R (R Z5825 u60 60) u109 109) u124 124),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3207,(R Z7141 u46 46),Z3207,Z3207⟩⟩,⟨⟨Z882,(R (R Z4776 u78 78) u109 109),Z882,Z882⟩,⟨(R u65 Z1698 65),(R Z5336 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2489 111),(R Z6230 u64 64),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3458,Z7356,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3778,Z7520,(R u68 Z164 68)⟩,⟨Z1157,(R (R Z4952 u15 15) u91 91),Z1157,Z1157⟩,⟨Z1959,Z5521,Z1959,Z1959⟩,⟨(R u117 Z2747 117),(R Z6710 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4118 u15 15),(R Z7723 u46 46),(R u68 Z373 68)⟩,⟨Z1330,(R Z5078 u86 86),Z1330,Z1330⟩,⟨(R u121 Z2123 121),(R (R Z5722 u60 60) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),Z6982,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z639,(R (R (R Z4638 u60 60) u109 109) u124 124),Z639,Z639⟩,⟨(R u32 Z1516 32),Z5197,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2272,(R Z5859 u120 120),Z2272,Z2272⟩,⟨(R u111 Z3257 111),(R Z7197 u16 16),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z940,(R (R Z4811 u78 78) u91 91),Z940,Z940⟩,⟨Z1760,(R (R Z5370 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6330 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3563,(R Z7401 u16 16),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R Z7434 u16 16),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),(R (R (R Z4856 u60 60) u78 78) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1818,(R (R Z5409 u60 60) u124 124),Z1818,Z1818⟩,⟨Z2613,Z6454,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z213 65),Z3837,(R (R Z7629 u46 46) u64 64),(R u65 Z213 65)⟩,⟨Z1181,(R (R (R Z4999 u15 15) u60 60) u124 124),Z1181,Z1181⟩,⟨(R Z1998 u47 47),(R (R Z5569 u60 60) u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2806,(R (R Z6792 u16 16) u64 64),Z2806,Z2806⟩⟩,⟨⟨Z453,(R (R Z4242 u60 60) u124 124),(R Z7768 u64 64),Z453⟩,⟨(R u32 Z1399 32),(R (R Z5111 u86 86) u120 120),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2177,(R (R Z5758 u60 60) u124 124),Z2177,Z2177⟩,⟨(R u57 Z3013 57),Z7057,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u111 Z738 111),(R (R Z4724 u60 60) u124 124),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨Z1571,(R (R Z5274 u60 60) u124 124),Z1571,Z1571⟩,⟨(R Z2400 u78 78),Z6034,(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨Z3355,Z7255,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3684,(R (R Z7457 u16 16) u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z4895 u60 60) u78 78) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1859 68),(R Z5454 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2690 u60 60),Z6538,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R Z302 u15 15),Z3882,(R Z7651 u64 64),(R Z302 u15 15)⟩,⟨(R u57 Z1239 57),(R Z5028 u15 15),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2023 111),Z5671,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u117 Z2848 117),(R Z6844 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4360 u60 60) u91 91) u124 124),(R Z7811 u64 64),(R Z540 u91 91)⟩,⟨Z1475,(R Z5147 u86 86),Z1475,Z1475⟩,⟨(R Z2215 u47 47),(R Z5795 u109 109),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7108,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z4754 u78 78) u86 86),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5317 u91 91),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2454,Z6114,Z2454,Z2454⟩,⟨Z3418,(R Z7305 u16 16),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3735,(R (R (R Z7485 u16 16) u46 46) u64 64),(R u4 Z147 4)⟩,⟨Z1102,(R (R Z4920 u15 15) u86 86),Z1102,Z1102⟩,⟨(R u117 Z1913 117),(R (R (R (R Z5485 u60 60) u91 91) u109 109) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2731 53),(R Z6638 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4064 u15 15) u91 91),Z7689,(R u4 Z335 4)⟩,⟨Z1310,(R Z5057 u86 86),Z1310,Z1310⟩,⟨(R Z2079 u120 120),(R (R (R Z5702 u60 60) u120 120) u124 124),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2928 57),(R Z6936 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4542 u60 60) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1504 32),(R (R Z5179 u86 86) u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2242,(R (R Z5833 u109 109) u120 120),Z2242,Z2242⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7162 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z894,(R Z4785 u78 78),Z894,Z894⟩,⟨Z1712,Z5354,Z1712,Z1712⟩,⟨Z2493,(R Z6278 u46 46),Z2493,Z2493⟩,⟨Z3495,(R Z7366 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3792,(R Z7538 u64 64),(R u68 Z168 68)⟩,⟨Z1162,(R (R (R (R Z4963 u15 15) u60 60) u91 91) u124 124),Z1162,Z1162⟩,⟨Z1964,Z5531,Z1964,Z1964⟩,⟨(R u117 Z2751 117),Z6734,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z384,(R Z4126 u86 86),(R Z7732 u64 64),Z384⟩,⟨Z1336,(R (R (R Z5085 u60 60) u86 86) u124 124),Z1336,Z1336⟩,⟨Z2140,(R (R (R Z5729 u60 60) u109 109) u124 124),Z2140,Z2140⟩,⟨(R u57 Z2951 57),Z6992,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4663 u60 60) u124 124),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1520,Z5206,Z1520,Z1520⟩,⟨(R Z2291 u124 124),(R (R (R Z5863 u60 60) u120 120) u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7205,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z956,(R Z4816 u78 78),Z956,Z956⟩,⟨Z1764,(R (R Z5379 u60 60) u124 124),Z1764,Z1764⟩,⟨Z2576,(R (R Z6346 u16 16) u64 64),Z2576,Z2576⟩,⟨Z3581,(R Z7409 u16 16),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R Z7439 u16 16),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R Z4867 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),(R (R Z5416 u60 60) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2647,Z6469,Z2647,Z2647⟩⟩,⟨⟨Z225,Z3861,Z7635,Z225⟩,⟨Z1186,(R Z5005 u15 15),Z1186,Z1186⟩,⟨Z2004,(R (R Z5584 u60 60) u124 124),Z2004,Z2004⟩,⟨(R u53 Z2810 53),Z6820,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z464,Z4265,Z7785,Z464⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5130 u86 86) u109 109),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2182,(R (R (R Z5765 u60 60) u109 109) u124 124),Z2182,Z2182⟩,⟨(R u121 Z3039 121),(R Z7071 u16 16),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u111 Z744 111),(R (R Z4735 u15 15) u78 78),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨Z1599,(R (R Z5288 u109 109) u120 120),Z1599,Z1599⟩,⟨(R u111 Z2435 111),Z6054,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3375,(R Z7271 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3710,(R (R Z7464 u16 16) u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1070 u86 86),(R (R (R Z4901 u60 60) u78 78) u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u68 Z1864 68),(R (R (R Z5461 u60 60) u91 91) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z6554 u46 46),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R Z307 u15 15),Z3886,(R Z7663 u46 46),(R Z307 u15 15)⟩,⟨(R u121 Z1268 121),(R (R Z5035 u15 15) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2033,Z5678,Z2033,Z2033⟩,⟨(R Z2880 u64 64),Z6869,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4408 u120 120),(R Z7833 u46 46),(R Z545 u91 91)⟩,⟨Z1481,(R Z5156 u86 86),Z1481,Z1481⟩,⟨(R u111 Z2222 111),(R (R (R Z5811 u60 60) u120 120) u124 124),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3197,Z7118,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4760 u78 78) u86 86) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,(R (R (R Z5324 u60 60) u91 91) u124 124),Z1659,Z1659⟩,⟨(R u111 Z2481 111),(R Z6154 u46 46),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3425,Z7334,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3741,Z7502,(R u4 Z155 4)⟩,⟨Z1134,(R (R Z4933 u15 15) u120 120),Z1134,Z1134⟩,⟨Z1931,(R Z5493 u91 91),Z1931,Z1931⟩,⟨(R u117 Z2737 117),Z6666,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4092 u15 15) u109 109),(R Z7696 u64 64),(R u4 Z347 4)⟩,⟨Z1317,(R Z5064 u86 86),Z1317,Z1317⟩,⟨Z2083,Z5708,Z2083,Z2083⟩,⟨(R u121 Z2933 121),(R (R Z6945 u16 16) u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4574 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1508,(R (R (R Z5184 u60 60) u86 86) u124 124),Z1508,Z1508⟩,⟨Z2253,(R Z5837 u109 109),Z2253,Z2253⟩,⟨(R Z3237 u47 47),(R Z7184 u46 46),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z914,(R Z4798 u78 78),Z914,Z914⟩,⟨Z1736,(R (R Z5360 u60 60) u124 124),Z1736,Z1736⟩,⟨Z2497,(R Z6302 u16 16),Z2497,Z2497⟩,⟨Z3505,(R Z7384 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3803,Z7567,(R u68 Z172 68)⟩,⟨Z1166,(R Z4968 u15 15),Z1166,Z1166⟩,⟨Z1968,(R (R Z5539 u60 60) u124 124),Z1968,Z1968⟩,⟨(R u53 Z2755 53),Z6754,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4166 u86 86),Z7736,(R u1 Z398 1)⟩,⟨Z1340,(R (R Z5090 u86 86) u91 91),Z1340,Z1340⟩,⟨(R Z2157 u46 46),(R (R Z5735 u60 60) u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2955 57),(R Z7008 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z660,(R (R Z4683 u60 60) u124 124),Z660,Z660⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5213 u91 91),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R (R Z5870 u60 60) u120 120) u124 124),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7226 u64 64),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z968 u91 91),(R Z4824 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1788,(R (R Z5387 u60 60) u124 124),Z1788,Z1788⟩,⟨Z2598,Z6362,Z2598,Z2598⟩,⟨Z3591,(R Z7418 u16 16),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33470 ok33470)
