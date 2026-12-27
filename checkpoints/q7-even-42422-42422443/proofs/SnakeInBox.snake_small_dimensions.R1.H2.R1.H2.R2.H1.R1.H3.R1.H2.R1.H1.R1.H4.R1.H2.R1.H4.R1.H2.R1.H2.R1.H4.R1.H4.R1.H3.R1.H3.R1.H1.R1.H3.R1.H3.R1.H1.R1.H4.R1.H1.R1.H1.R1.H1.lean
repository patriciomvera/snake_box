import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s23833 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8926396468) (lf 90117) (lf 90117)) (node (lf 11745452171) (lf 17046683712) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132676) (lf 936849882931986444) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 111225344864161882050265136) (lf 1153035867104346182) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 13624270987) (lf 16644087928) (lf 13624270987) (lf 13624270987)) (node (lf 97318457409704) (lf 1135032458745249888) (lf 97318457409704) (lf 97318457409704)) (node (lf 14564352197) (lf 7674521155976508391444) (lf 14564352197) (lf 14564352197)) (lf 14093884496544902398014)) (node (node (lf 10268893333) (lf 9372062969021915398174) (lf 10268893333) (lf 10268893333)) (node (lf 4362575931) (lf 140752723296278) (lf 4362575931) (lf 4362575931)) (node (lf 69825498701855) (lf 1153040261929697302) (lf 69825498701855) (lf 69825498701855)) (lf 3277119)) (node (node (lf 794649) (lf 6442975284) (lf 794649) (lf 794649)) (node (lf 97926681079912863791333380) (lf 1022439174357893188) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117020816129425608) (lf 7674674293757002055728) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3506557))) (node (node (node (lf 1335435) (lf 524293) (lf 1335435) (lf 1335435)) (node (lf 130304007577765) (lf 927853679867445324) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929432590) (lf 990906273405468684) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 137454121795762)) (node (node (lf 6420178585566483398790) (lf 138547525812320) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64324987297813) (lf 124804636262412) (lf 64324987297813) (lf 64324987297813)) (node (lf 65427317923927) (lf 1153012774004375572) (lf 65427317923927) (lf 65427317923927)) (lf 17249059064)) (node (node (lf 221205) (lf 1026915279751872556) (lf 221205) (lf 221205)) (node (lf 8389107765) (lf 1022418281489170468) (lf 8389107765) (lf 8389107765)) (node (lf 6510321753) (lf 8117396139432208695322) (lf 6510321753) (lf 6510321753)) (lf 3359055)) (node (node (lf 125905692598437) (lf 917556) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 1022439175700070488) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958115) (lf 8560172052492199690288) (lf 1958115) (lf 1958115)) (lf 86870344597534))) (node (node (node (lf 188423) (lf 13691297868) (lf 188423) (lf 188423)) (node (lf 34637770743823) (lf 139651802185806) (lf 34637770743823) (lf 34637770743823)) (node (lf 8191291231262545068174) (lf 6493947546356924235790) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13872496543863466164280)) (node (node (lf 14027202705) (lf 9371720695450234617886) (lf 14027202705) (lf 14027202705)) (node (lf 101167016493206) (lf 17181925388) (lf 101167016493206) (lf 101167016493206)) (node (lf 999917878962077846) (lf 7674701299961603538964) (lf 999917878962077846) (lf 999917878962077846)) (lf 3326223)) (node (node (lf 2080595991) (lf 1144008871808729132) (lf 2080595991) (lf 2080595991)) (node (lf 69823216607263) (lf 1022418282294476848) (lf 69823216607263) (lf 69823216607263)) (node (lf 1062977070778040516) (lf 7674593222366639472676) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3424613)) (node (node (lf 1384489) (lf 7600977394952135344186) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 846758097832804364) (lf 14027399367) (lf 14027399367)) (node (lf 7315693645) (lf 7674728341350577111096) (lf 7315693645) (lf 7315693645)) (lf 927836090164428844))) (node (node (node (lf 1187973) (lf 14362402902) (lf 1187973) (lf 1187973)) (node (lf 8781442908838841073806) (lf 1035945568885276758) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553310987325458780586000) (lf 1153024868229808142) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 14020088513050675347548)) (node (node (lf 10256524826167014998022) (lf 113260301500446) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105016045559987) (lf 1022420479438716948) (lf 105016045559987) (lf 105016045559987)) (node (lf 136903762043033) (lf 6493947550754970746902) (lf 136903762043033) (lf 136903762043033)) (lf 3522861)) (node (node (lf 122606218076303) (lf 963865984212058158) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738356228145) (lf 1044959920468590648) (lf 35738356228145) (lf 35738356228145)) (node (lf 1908841) (lf 7674701308757696561188) (lf 1908841) (lf 1908841)) (lf 3482023)) (node (node (lf 12416524453) (lf 1035940071326974016) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 140747823333388) (lf 13893197963) (lf 13893197963)) (node (lf 7584210991) (lf 8117504245614475083838) (lf 7584210991) (lf 7584210991)) (lf 1026916381478387758)))) (node (node (node (node (lf 286731) (lf 139646903238708) (lf 286731) (lf 286731)) (node (lf 24741897609229) (lf 138546787385408) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097464516) (lf 936852081955274764) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 974965) (lf 8560280156475442823248) (lf 974965) (lf 974965))) (node (node (lf 5167751181) (lf 125353251864672) (lf 5167751181) (lf 5167751181)) (node (lf 97318323159184) (lf 1144040757645852768) (lf 97318323159184) (lf 97318323159184)) (node (lf 14832836757) (lf 6936669407425293664276) (lf 14832836757) (lf 14832836757)) (lf 141304358887615)) (node (node (lf 14563877013) (lf 9371729710346070769708) (lf 14563877013) (lf 14563877013)) (node (lf 68723570860085) (lf 1022421579353014298) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699579599) (lf 1153049058022850582) (lf 140202699579599) (lf 140202699579599)) (lf 3522881)) (node (node (lf 10625756967207314849808) (lf 138546787123252) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 8412634141899923931268) (lf 1022438074980466758) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117020816129196200) (lf 7010609521500759752752) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3408255))) (node (node (node (lf 1597603) (lf 8926265408) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486564) (lf 963882476886474828) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405666967751) (lf 1044956066809085964) (lf 131405666967751) (lf 131405666967751)) (lf 8389566565)) (node (node (lf 1187857) (lf 1035953267547095140) (lf 1187857) (lf 1187857)) (node (lf 12819308723) (lf 124806381305868) (lf 12819308723) (lf 12819308723)) (node (lf 103367511432038939215151126) (lf 8117360107336654782484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3547567)) (node (node (lf 1812111373) (lf 9371864818334892130348) (lf 1812111373) (lf 1812111373)) (node (lf 138551150198956) (lf 936838889090973732) (lf 138551150198956) (lf 138551150198956)) (node (lf 827491) (lf 1153024869035114522) (lf 827491) (lf 827491)) (lf 3342673)) (node (node (lf 1026915284114751620) (lf 7516979252) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 1044959922884509788) (lf 1646665) (lf 1646665)) (node (lf 1859787) (lf 8117504237917893689392) (lf 1859787) (lf 1859787)) (lf 10604306462))) (node (node (node (lf 1237127) (lf 1035940073407561804) (lf 1237127) (lf 1237127)) (node (lf 105015240155307) (lf 1144027563506270286) (lf 105015240155307) (lf 105015240155307)) (node (lf 8781650092016033906830) (lf 6493992582353198022670) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 136904835801273)) (node (node (lf 10134659219) (lf 783713203023888414) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023605) (lf 936826794463068174) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526963769431) (lf 7674728321559367811092) (lf 66526963769431) (lf 66526963769431)) (lf 3293463)) (node (node (lf 2080563215) (lf 837765194645454894) (lf 2080563215) (lf 2080563215)) (node (lf 17114325179) (lf 1022431476434206768) (lf 17114325179) (lf 17114325179)) (node (lf 1062975421309026468) (lf 7231916400593078714404) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3457383)) (node (node (lf 7046766631) (lf 927843785336537146) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 990873288056143884) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 1153025970828460092) (lf 7315497005) (lf 7315497005)) (lf 1026915281966759980))) (node (node (node (lf 1253521) (lf 117656804655190) (lf 1253521) (lf 1253521)) (node (lf 1450033) (lf 15301640288) (lf 1450033) (lf 1450033)) (node (lf 941365585509941392) (lf 8191237152325639897102) (lf 941365585509941392) (lf 941365585509941392)) (lf 114852565098911132447113276)) (node (node (lf 10671546515) (lf 10603986974) (lf 10671546515) (lf 10671546515)) (node (lf 103916399648923) (lf 936830092997951508) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810525) (lf 7674584207470803320854) (lf 1810525) (lf 1810525)) (lf 3260721)) (node (node (lf 122608365592727) (lf 95665028595758) (lf 122608365592727) (lf 122608365592727)) (node (lf 4362575929) (lf 1022431477239513148) (lf 4362575929) (lf 4362575929)) (node (lf 57731273498665) (lf 1153035864822644772) (lf 57731273498665) (lf 57731273498665)) (lf 3375481)) (node (node (lf 15637881001) (lf 113257214492736) (lf 15637881001) (lf 15637881001)) (node (lf 42336231399437) (lf 999889283538255884) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735087) (lf 1153049060707205182) (lf 8523735087) (lf 8523735087)) (lf 1135002772535476270)))) (node (node (node (node (lf 1138821) (lf 102263507648570) (lf 1138821) (lf 1138821)) (node (lf 33538124849165) (lf 1117018059967332416) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232238784583) (lf 140750105313292) (lf 52232238784583) (lf 52232238784583)) (node (lf 811059) (lf 1153049061915164752) (lf 811059) (lf 811059))) (node (node (lf 81604190059559036492267526) (lf 126452763508832) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1466531) (lf 9298194966416557129828) (lf 1466531) (lf 1466531)) (node (lf 120960776290452) (lf 8191048004439824875540) (lf 120960776290452) (lf 120960776290452)) (lf 1153061709118554302)) (node (node (lf 102815008776339) (lf 1135001672419278892) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738221977645) (lf 1022435873004388378) (lf 35738221977645) (lf 35738221977645)) (node (lf 139652943757518) (lf 6789194537325686030362) (lf 139652943757518) (lf 139652943757518)) (lf 3342661)) (node (node (lf 12013838499) (lf 112157702848564) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 1022435876628267088) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892971) (lf 1153024870511509552) (lf 892971) (lf 892971)) (lf 3539327))) (node (node (node (lf 172037) (lf 8926396480) (lf 172037) (lf 172037)) (node (lf 1062952877965025444) (lf 1144026463994642508) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 131405666967695) (lf 5682263785514463297550) (lf 131405666967695) (lf 131405666967695)) (lf 8121147495)) (node (node (lf 5435957263) (lf 1117018059967332359) (lf 5435957263) (lf 5435957263)) (node (lf 12819308695) (lf 124807723646988) (lf 12819308695) (lf 12819308695)) (node (lf 122610110881943) (lf 7674674278363839266836) (lf 122610110881943) (lf 122610110881943)) (lf 3227913)) (node (node (lf 499733) (lf 11543511084) (lf 499733) (lf 499733)) (node (lf 16912982188) (lf 1022438072698765348) (lf 16912982188) (lf 16912982188)) (node (lf 1859779) (lf 8191291202118238208026) (lf 1859779) (lf 1859779)) (lf 3277145)) (node (node (lf 88859811084653856798556166) (lf 1144039658134208564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 140754334498910) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 1153040263674527792) (lf 1663147) (lf 1663147)) (lf 86870344990750))) (node (node (node (lf 335879) (lf 13825515598) (lf 335879) (lf 335879)) (node (lf 131403519221927) (lf 1144027563506401358) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843434569) (lf 7674593210272011567118) (lf 62127843434569) (lf 62127843434569)) (lf 136904768684216)) (node (node (lf 10403111059) (lf 9297996769550045495326) (lf 10403111059) (lf 10403111059)) (node (lf 16711622825) (lf 1044959917650018318) (lf 16711622825) (lf 16711622825)) (node (lf 12691900407449987498008) (lf 8117504222524730900500) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3162407)) (node (node (lf 6375596047) (lf 11677466670) (lf 6375596047) (lf 6375596047)) (node (lf 12819226783) (lf 1044959919931719728) (lf 12819226783) (lf 12819226783)) (node (lf 108203214782563847118798886) (lf 8560081973902582349860) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391851)) (node (node (lf 3825606697) (lf 1026922976333529146) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 140747554865164) (lf 15638143177) (lf 15638143177)) (node (lf 16980484301) (lf 8191291220809935880252) (lf 16980484301) (lf 16980484301)) (lf 1144008872278605868))) (node (node (node (lf 1646745) (lf 1135024762768031830) (lf 1646745) (lf 1646745)) (node (lf 62125695672361) (lf 16912449632) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912656949392) (lf 1153035863346249742) (lf 114912656949392) (lf 114912656949392)) (lf 139104127525053)) (node (node (lf 204823) (lf 1035914782559698974) (lf 204823) (lf 204823)) (node (lf 9224227824150620029098) (lf 1022439171136667668) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369933) (lf 1153018271696814102) (lf 8389369933) (lf 8389369933)) (lf 3277113)) (node (node (lf 999903581552459926) (lf 9371981913024715604014) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4765294659) (lf 936853182742134846) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642341) (lf 1153018272770555942) (lf 66528037642341) (lf 66528037642341)) (lf 3473785)) (node (node (lf 3959791659) (lf 117654187327552) (lf 3959791659) (lf 3959791659)) (node (lf 51132458639373) (lf 882802288551657484) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911023) (lf 1153030369411907652) (lf 16040911023) (lf 16040911023)) (lf 112159112134708)))) (node (node (node (node (lf 1138823) (lf 1135009369605242938) (lf 1138823) (lf 1138823)) (node (lf 97318390292645) (lf 1117019159478976576) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232104501263) (lf 999906875724562444) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056371) (lf 1153049062720471132) (lf 2056371) (lf 2056371))) (node (node (lf 96217938911371) (lf 8926396512) (lf 96217938911371) (lf 96217938911371)) (node (lf 33538930286629) (lf 9298276032309361573990) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761367) (lf 8191093040436098662420) (lf 1761367) (lf 1761367)) (lf 141304291885304)) (node (node (lf 102265185853586) (lf 918828887084367916) (lf 102265185853586) (lf 102265185853586)) (node (lf 68723839311917) (lf 140752723329050) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510338141) (lf 8560081968405024210970) (lf 6510338141) (lf 6510338141)) (lf 3260743)) (node (node (lf 55528894341157) (lf 14362001460) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486173379) (lf 140751447810128) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941731) (lf 8560145030894435418160) (lf 1941731) (lf 1941731)) (lf 138547391594503))) (node (node (node (lf 1351813) (lf 139646903238720) (lf 1351813) (lf 1351813)) (node (lf 26941189349391) (lf 117661569302606) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609439662223) (lf 6124994650483552600078) (lf 122609439662223) (lf 122609439662223)) (lf 7986798679)) (node (node (lf 663569) (lf 138547391594608) (lf 663569) (lf 663569)) (node (lf 12013854871) (lf 124809334456332) (lf 12013854871) (lf 12013854871)) (node (lf 122609976533143) (lf 8117414150532183326740) (lf 122609976533143) (lf 122609976533143)) (lf 3195149)) (node (node (lf 761917) (lf 1135001672419639340) (lf 761917) (lf 761917)) (node (lf 35738356146207) (lf 936839988602601510) (lf 35738356146207) (lf 35738356146207)) (node (lf 107598678076773038304280644) (lf 1153042461221421082) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408225)) (node (node (lf 127005338427555) (lf 102261024358458) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973352521) (lf 936826793187459084) (lf 5973352521) (lf 5973352521)) (node (lf 8389533805) (lf 1153024871048380472) (lf 8389533805) (lf 8389533805)) (lf 783720902088310828))) (node (node (node (lf 1187975) (lf 1026933973664432206) (lf 1187975) (lf 1187975)) (node (lf 96218744414351) (lf 14362214486) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192781) (lf 1153018271159943182) (lf 62128917192781) (lf 62128917192781)) (lf 2072827)) (node (node (lf 14161240211) (lf 1116979577060065310) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665770) (lf 1022401787740766228) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384969) (lf 8560280123490093989908) (lf 14564384969) (lf 14564384969)) (lf 3375405)) (node (node (lf 87421577519247) (lf 7600977388355065577518) (lf 87421577519247) (lf 87421577519247)) (node (lf 1144019321196232862) (lf 1022424879901212728) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1071984270166999238) (lf 7674692301558441803812) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3375473)) (node (node (lf 11879653543) (lf 1144016568389992506) (lf 11879653543) (lf 11879653543)) (node (lf 13893214411) (lf 936833390257324044) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 8560280145480326545468) (lf 1957999) (lf 1957999)) (lf 927837189676056622))) (node (node (node (lf 1006739467) (lf 15301910628) (lf 1006739467) (lf 1006739467)) (node (lf 91880723694654925561987088) (lf 139653278580836) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728659) (lf 1153049057485979662) (lf 1728659) (lf 1728659)) (lf 1139548160517701820)) (node (node (lf 3825410069) (lf 9150611968144450551838) (lf 3825410069) (lf 3825410069)) (node (lf 9224227823600260169882) (lf 1022424877619511318) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690001999) (lf 1153025968278323222) (lf 53332690001999) (lf 53332690001999)) (lf 3391803)) (node (node (lf 532511) (lf 1026922976333217844) (lf 532511) (lf 532511)) (node (lf 14161600707) (lf 1022425980218163268) (lf 14161600707) (lf 14161600707)) (node (lf 108807751456828358694338600) (lf 1153035864956862502) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391869)) (node (node (lf 12550774955) (lf 15435874368) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114897932) (lf 1044931877552914444) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1144045712428351662) (lf 8191345268403510935620) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 8926265396))))) (node (node (node (node (node (lf 548869) (lf 136348368306228) (lf 548869) (lf 548869)) (node (lf 12550758563) (lf 125351037239360) (lf 12550758563) (lf 12550758563)) (node (lf 990906280989769924) (lf 990893079265738764) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13577312605488510795824) (lf 1153042464174211142) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11476885643) (lf 17046741118) (lf 11476885643) (lf 11476885643)) (node (lf 797232803100295312) (lf 1144039658134208608) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564352149) (lf 1153003977911222292) (lf 14564352149) (lf 14564352149)) (lf 14093884496544365527102)) (node (node (lf 12416393367) (lf 9372080983420424912926) (lf 12416393367) (lf 12416393367)) (node (lf 68723839311931) (lf 1022413882771505178) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364418639) (lf 1153042460952985622) (lf 69825364418639) (lf 69825364418639)) (lf 3350935)) (node (node (lf 532497) (lf 125351036977204) (lf 532497) (lf 532497)) (node (lf 13758931139) (lf 1044959921273897028) (lf 13758931139) (lf 13758931139)) (node (lf 1117020816129425576) (lf 8191183127821809025072) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3539325))) (node (node (node (lf 1597579) (lf 1089600) (lf 1597579) (lf 1597579)) (node (lf 130304812916909) (lf 8412643151291691417676) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609573945547) (lf 999913472794427404) (lf 122609573945547) (lf 122609573945547)) (lf 8389599349)) (node (node (lf 7600770206283894702214) (lf 139646903238752) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93091568025198314593337380) (lf 124804904730636) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232775720983) (lf 6936768486617095995412) (lf 52232775720983) (lf 52232775720983)) (lf 17249042680)) (node (node (lf 221197) (lf 1135001672419377196) (lf 221197) (lf 221197)) (node (lf 8389107757) (lf 1022420480512458788) (lf 8389107757) (lf 8389107757)) (node (lf 6510321745) (lf 1153022670011826202) (lf 6510321745) (lf 6510321745)) (lf 3408207)) (node (node (lf 774711505958748292) (lf 16912449588) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8486466154191170060422) (lf 1044959922616074328) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056431) (lf 1153029268558086192) (lf 2056431) (lf 2056431)) (lf 918821194328277022))) (node (node (node (lf 319495) (lf 112159112298572) (lf 319495) (lf 319495)) (node (lf 34637770711055) (lf 1026933971449806926) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781587041621250719886) (lf 7010456380421731205134) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 141303956185305)) (node (node (lf 114361021636750) (lf 783713200876404766) (lf 114361021636750) (lf 114361021636750)) (node (lf 104465954029718) (lf 1022398488803180558) (lf 104465954029718) (lf 104465954029718)) (node (lf 999917328870719638) (lf 8117423157731438084116) (lf 999917328870719638) (lf 999917328870719638)) (lf 3162391)) (node (node (lf 2080595983) (lf 95661807009838) (lf 2080595983) (lf 2080595983)) (node (lf 11732696719620923834398) (lf 1022420481317765168) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1062977070778040484) (lf 1153012775078117412) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3457381)) (node (node (lf 2751782949) (lf 918836585008037946) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 855765297221763084) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 1153035866164822072) (lf 7315693613) (lf 7315693613)) (lf 963864887183458348))) (node (node (node (lf 1253509) (lf 117654187327493) (lf 1253509) (lf 1253509)) (node (lf 8781505959783715651726) (lf 117655261151318) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553901350691461164236816) (lf 1153025967741452302) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 14020088513050675347516)) (node (node (lf 84023517438318590189256710) (lf 927828391100006430) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105016045559979) (lf 1022421578950361108) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711885001) (lf 7010456384819777716246) (lf 16711885001) (lf 16711885001)) (lf 3457327)) (node (node (lf 122608365592731) (lf 11677728814) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592313) (lf 140752723574840) (lf 4362592313) (lf 4362592313)) (node (lf 62129454243941) (lf 7674728330355460833316) (lf 62129454243941) (lf 62129454243941)) (lf 3359091)) (node (node (lf 15637749925) (lf 112157702848576) (lf 15637749925) (lf 15637749925)) (node (lf 927853687049044106) (lf 792723697592205324) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523735143) (lf 8560280146579838173246) (lf 8523735143) (lf 8523735143)) (lf 1035923580733145134)))) (node (node (node (node (lf 548875) (lf 102263507386426) (lf 548875) (lf 548875)) (node (lf 33538393350181) (lf 139646433230912) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062970472298815684) (lf 990895278289027084) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 958515) (lf 1153042464845299792) (lf 958515) (lf 958515))) (node (node (lf 81000834017446539126980612) (lf 125351037239303) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 138546787516512) (lf 1466419) (lf 1466419)) (node (lf 14564237461) (lf 7010456383720266088468) (lf 14564237461) (lf 14564237461)) (lf 141304358756543)) (node (node (lf 14564139161) (lf 837764092583641132) (lf 14564139161) (lf 14564139161)) (node (lf 4094124077) (lf 1022424877887946778) (lf 4094124077) (lf 4094124077)) (node (lf 122609976598687) (lf 6789149501329412243482) (lf 122609976598687) (lf 122609976598687)) (lf 3547567)) (node (node (lf 2617548835) (lf 139646432968756) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 1022439174492110918) (lf 1630279) (lf 1630279)) (node (lf 1117020815994978472) (lf 8117414165925346115632) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3441023))) (node (node (node (lf 7158066364012550996100) (lf 9060483136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693907620) (lf 13690994764) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912858267791) (lf 140752253059084) (lf 114912858267791) (lf 114912858267791)) (lf 8389566517)) (node (node (lf 1140973581) (lf 1035953267681312868) (lf 1140973581) (lf 1140973581)) (node (lf 12416606375) (lf 124806918242316) (lf 12416606375) (lf 12416606375)) (node (lf 122610110882003) (lf 8560081965106489327636) (lf 122610110882003) (lf 122610110882003)) (lf 3383707)) (node (node (lf 6241345557) (lf 9371873825534146887724) (lf 6241345557) (lf 6241345557)) (node (lf 16912982202) (lf 1022431475628900388) (lf 16912982202) (lf 16912982202)) (node (lf 843875) (lf 7674728324857902694426) (lf 843875) (lf 843875)) (lf 3424599)) (node (node (lf 1026915284316102788) (lf 138546787385396) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4899528773) (lf 140752723869788) (lf 4899528773) (lf 4899528773)) (node (lf 1859755) (lf 8191291214212866113584) (lf 1859755) (lf 1859755)) (lf 86870344859678))) (node (node (node (lf 1368199) (lf 112159112429644) (lf 1368199) (lf 1368199)) (node (lf 97318524510351) (lf 9150611994532729618510) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712209) (lf 7674584203072756809742) (lf 1712209) (lf 1712209)) (lf 140754200363224)) (node (node (lf 10403094675) (lf 86865713987614) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119913) (lf 1022431474152505358) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332287348761) (lf 1153029266679037972) (lf 53332287348761) (lf 53332287348761)) (lf 3277089)) (node (node (lf 4228112407) (lf 837765195719196718) (lf 4228112407) (lf 4228112407)) (node (lf 105015911243935) (lf 936845487771353136) (lf 105015911243935) (lf 105015911243935)) (node (lf 1892455) (lf 7674638258362913259556) (lf 1892455) (lf 1892455)) (lf 3309929)) (node (node (lf 3288670245) (lf 117660227125306) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 999880487445102604) (lf 15638012101) (lf 15638012101)) (node (lf 16980484325) (lf 7674728343549600366652) (lf 16980484325) (lf 16980484325)) (lf 94566926385196))) (node (node (node (lf 1384593) (lf 1026938371710943318) (lf 1384593) (lf 1384593)) (node (lf 35737416622125) (lf 15435874400) (lf 35737416622125) (lf 35737416622125)) (node (lf 941365585509941392) (lf 1153029266276384782) (lf 941365585509941392) (lf 941365585509941392)) (lf 141304224653533)) (node (node (lf 14429708439) (lf 125354929586206) (lf 14429708439) (lf 14429708439)) (node (lf 103916399583387) (lf 1022431474555158548) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057741) (lf 1153011674626949142) (lf 68725987057741) (lf 68725987057741)) (lf 3309873)) (node (node (lf 122608365592719) (lf 1135002771931267118) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362575921) (lf 140750105632828) (lf 4362575921) (lf 4362575921)) (node (lf 66528037642343) (lf 8191345250811324891172) (lf 66528037642343) (lf 66528037642343)) (lf 3408249)) (node (node (lf 8560118009301034123428) (lf 1135020364117164096) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 51132727140421) (lf 936839987327189004) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449731119) (lf 7674737355146901635140) (lf 7449731119) (lf 7449731119)) (lf 102263507337268)))) (node (node (node (node (lf 1204357) (lf 1026922978548154426) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651620) (lf 1135032458745249856) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523106831) (lf 936853181466918924) (lf 44535523106831) (lf 44535523106831)) (node (lf 679987) (lf 1153042465382170712) (lf 679987) (lf 679987))) (node (node (lf 81605370651179753903570950) (lf 126450683084807) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1466515) (lf 9371981942711529554020) (lf 1466515) (lf 1466515)) (node (lf 118761350267028) (lf 8559982885914686996500) (lf 118761350267028) (lf 118761350267028)) (lf 1153061709118423230)) (node (node (lf 102815008776331) (lf 837764092986343468) (lf 102815008776331) (lf 102815008776331)) (node (lf 4362575925) (lf 1022438072027676698) (lf 4362575925) (lf 4362575925)) (node (lf 122609909481630) (lf 6936768489915630878746) (lf 122609909481630) (lf 122609909481630)) (lf 3162439)) (node (node (lf 8338730055520019054755) (lf 113256140750900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 1022438075651555408) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909355) (lf 7674701315354766327856) (lf 909355) (lf 909355)) (lf 8926265351))) (node (node (node (lf 303109) (lf 136348368306240) (lf 303109) (lf 303109)) (node (lf 1433647) (lf 9298185946023162839116) (lf 1433647) (lf 1433647)) (node (lf 122609439695047) (lf 7674512145478718750734) (lf 122609439695047) (lf 122609439695047)) (lf 8121147479)) (node (node (lf 139277) (lf 1135032459349426276) (lf 139277) (lf 139277)) (node (lf 12416508055) (lf 124807857881100) (lf 12416508055) (lf 12416508055)) (node (lf 119311441649815) (lf 1153022669609173012) (lf 119311441649815) (lf 119311441649815)) (lf 3260681)) (node (node (lf 761877) (lf 139649520484396) (lf 761877) (lf 761877)) (node (lf 1564735) (lf 1044959919126413348) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 1153035864151556122) (lf 1859747) (lf 1859747)) (lf 3342681)) (node (node (lf 11745435815) (lf 1144040757645852724) (lf 11745435815) (lf 11745435815)) (node (lf 5436416069) (lf 140753059471464) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023323630321834) (lf 8191345257408394657840) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 1116979577932939294))) (node (node (node (lf 598023) (lf 13825531982) (lf 598023) (lf 598023)) (node (lf 105015240155279) (lf 14362083414) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192783) (lf 1153012773601722382) (lf 62128917192783) (lf 62128917192783)) (lf 1024123)) (node (node (lf 12013723795) (lf 10603724830) (lf 12013723795) (lf 12013723795)) (node (lf 16711622809) (lf 140752723230734) (lf 16711622809) (lf 16711622809)) (node (lf 12691900403601495359512) (lf 8191291198819703324692) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3227943)) (node (node (lf 6375858207) (lf 95663954591790) (lf 6375858207) (lf 6375858207)) (node (lf 17114325167) (lf 140749300326448) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563297027211302) (lf 1153018272636338212) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3441003)) (node (node (lf 7046832169) (lf 1035930175722487866) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 792718200033984524) (lf 1663051) (lf 1663051)) (node (lf 16980484269) (lf 8560226102284798001212) (lf 16980484269) (lf 16980484269)) (lf 95666437521454))) (node (node (node (lf 1646761) (lf 1089632) (lf 1646761) (lf 1646761)) (node (lf 62126769446957) (lf 17046683744) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839151171) (lf 1153040261392826382) (lf 5839151171) (lf 5839151171)) (lf 1153060609606910172)) (node (node (lf 3825410071) (lf 1134993975838244894) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150620029082) (lf 1044959918052671508) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353229) (lf 1153022669743390742) (lf 16980353229) (lf 16980353229)) (lf 3309881)) (node (node (lf 999903581552459918) (lf 1144009971320356910) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 13356277955) (lf 1044959920871243838) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227529) (lf 1153025969352065062) (lf 62129454227529) (lf 62129454227529)) (lf 3187075)) (node (node (lf 3959808043) (lf 1144031961552699456) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939109294114947140) (lf 936845484885409804) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718415) (lf 8191291225207982391364) (lf 17114718415) (lf 17114718415)) (lf 113258623778868)))) (node (node (node (node (lf 1204359) (lf 112159112134720) (lf 1204359) (lf 1204359)) (node (lf 103915728511147) (lf 1144040757645852736) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644900102929465414) (lf 140750642249740) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1859795) (lf 1153049062854688862) (lf 1859795) (lf 1859795))) (node (node (lf 113810124955787) (lf 7516979207) (lf 113810124955787) (lf 113810124955787)) (node (lf 33538930286613) (lf 9372063008604333998182) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232775721043) (lf 1153011674492731412) (lf 52232775721043) (lf 52232775721043)) (lf 141304291885304)) (node (node (lf 102265185853578) (lf 927836086473326636) (lf 102265185853578) (lf 102265185853578)) (node (lf 8389140541) (lf 140754333941786) (lf 8389140541) (lf 8389140541)) (node (lf 53332690018385) (lf 1153018271965249562) (lf 53332690018385) (lf 53332690018385)) (lf 3342663)) (node (node (lf 88253503491431971867082756) (lf 117654187327540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023044291) (lf 140752723771472) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056429) (lf 1153025970023153712) (lf 2056429) (lf 2056429)) (lf 783713205506916382))) (node (node (node (lf 1613957) (lf 139646432968711) (lf 1613957) (lf 1613957)) (node (lf 34637904994343) (lf 13825212494) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405532684431) (lf 7010438366023221690382) (lf 131405532684431) (lf 131405532684431)) (lf 2039929)) (node (node (lf 5436219409) (lf 1135043454465704056) (lf 5436219409) (lf 5436219409)) (node (lf 12819161239) (lf 124809468690444) (lf 12819161239) (lf 12819161239)) (node (lf 999917878962176198) (lf 8191201126827155750932) (lf 999917878962176198) (lf 999917878962176198)) (lf 3162383)) (node (node (lf 4093812749) (lf 1144008871808598060) (lf 4093812749) (lf 4093812749)) (node (lf 69823350956079) (lf 1022431475763118118) (lf 69823350956079) (lf 69823350956079)) (node (lf 107598678076773038304280612) (lf 8560289133987883630618) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473761)) (node (node (lf 15503515811) (lf 1035930175722225722) (lf 15503515811) (lf 15503515811)) (node (lf 7047094345) (lf 693635708220506124) (lf 7047094345) (lf 7047094345)) (node (lf 7584194637) (lf 7674701319752812838968) (lf 7584194637) (lf 7584194637)) (lf 94566925893676))) (node (node (node (lf 1253511) (lf 113258624057422) (lf 1253511) (lf 1253511)) (node (lf 131403384938639) (lf 138552827412566) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843418129) (lf 1153022669206519822) (lf 62127843418129) (lf 62127843418129)) (lf 2089211)) (node (node (lf 7748434236364146507923) (lf 1134993975837982750) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 1022407285298987028) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885015) (lf 1153042460818767892) (lf 16711885015) (lf 16711885015)) (lf 3391789)) (node (node (lf 105014032031895) (lf 918829987938271278) (lf 105014032031895) (lf 105014032031895)) (node (lf 35738356260921) (lf 936849884207251512) (lf 35738356260921) (lf 35738356260921)) (node (lf 1071984270166999206) (lf 8191201135623248773156) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3408241)) (node (node (lf 12416524455) (lf 927853678659469376) (lf 12416524455) (lf 12416524455)) (node (lf 13758980291) (lf 990876586591076364) (lf 13758980291) (lf 13758980291)) (node (lf 7584211047) (lf 1153042463503122492) (lf 7584211047) (lf 7584211047)) (lf 963865986695086126))) (node (node (node (lf 1812062219) (lf 15301927012) (lf 1812062219) (lf 1812062219)) (node (lf 91882494649641645356941328) (lf 136354877866086) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 14430134467) (lf 5682272796012252938260) (lf 14430134467) (lf 14430134467)) (lf 2089087)) (node (node (lf 466969) (lf 9150620975343705309214) (lf 466969) (lf 466969)) (node (lf 1548349) (lf 1022425977131155478) (lf 1548349) (lf 1548349)) (node (lf 69825498701911) (lf 1153029266813255702) (lf 69825498701911) (lf 69825498701911)) (lf 3473723)) (node (node (lf 794655) (lf 1135009369000722484) (lf 794655) (lf 794655)) (node (lf 8338874188302428700867) (lf 1022431477776384068) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136904835916005) (lf 1153040263003439142) (lf 136904835916005) (lf 136904835916005)) (lf 3416479)) (node (node (lf 11611234443) (lf 917568) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301387) (lf 140749299908620) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129454063665) (lf 1153042464039993412) (lf 62129454063665) (lf 62129454063665)) (lf 125353251864628))))) (node (node (node (node (node (lf 90119) (lf 136347495333895) (lf 90119) (lf 90119)) (node (lf 12550758539) (lf 126450683084864) (lf 12550758539) (lf 12550758539)) (node (lf 1062963875027697860) (lf 140749836845068) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13577312605488242360368) (lf 1153049061244076102) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13624369291) (lf 17046757502) (lf 13624369291) (lf 13624369291)) (node (lf 97318457409680) (lf 126451354222688) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832787653) (lf 6493947549655459119124) (lf 14832787653) (lf 14832787653)) (lf 115457101795695841518534718)) (node (node (lf 14563877015) (lf 95669054717996) (lf 14563877015) (lf 14563877015)) (node (lf 33539064504365) (lf 1022418280818081818) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418591) (lf 8560289131788860375062) (lf 69825364418591) (lf 69825364418591)) (lf 3375425)) (node (node (lf 794641) (lf 126450682822708) (lf 794641) (lf 794641)) (node (lf 15369543875) (lf 140752723673156) (lf 15369543875) (lf 15369543875)) (node (lf 1049465172316979368) (lf 8560118009296671146032) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359103))) (node (node (node (lf 1335443) (lf 524295) (lf 1335443) (lf 1335443)) (node (lf 130304812884133) (lf 9150512914241415659596) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858300559) (lf 140751447654412) (lf 114912858300559) (lf 114912858300559)) (lf 8121131109)) (node (node (lf 7600842263877932630150) (lf 139646433230855) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93091568025198314593337364) (lf 124805575901196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 7010555462912068419604) (lf 48934106488855) (lf 48934106488855)) (lf 3416479)) (node (node (lf 499739) (lf 1144008871808335916) (lf 499739) (lf 499739)) (node (lf 139100906021037) (lf 1022424878559035428) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510288977) (lf 7674692296060883664922) (lf 6510288977) (lf 6510288977)) (lf 3457359)) (node (node (lf 8412490009117514285188) (lf 17046683700) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489772093574) (lf 140752723837016) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958091) (lf 7674737344151785357360) (lf 1958091) (lf 1958091)) (lf 927828393583034398))) (node (node (node (lf 581639) (lf 112159246516300) (lf 581639) (lf 581639)) (node (lf 91277957943850287122169894) (lf 113257214640206) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125297806) (lf 7674539167076483022862) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 141303956185273)) (node (node (lf 1543675923) (lf 7527055295275178770462) (lf 1543675923) (lf 1543675923)) (node (lf 104465551376534) (lf 1022424877082640398) (lf 104465551376534) (lf 104465551376534)) (node (lf 1777753) (lf 8560145015501272629268) (lf 1777753) (lf 1777753)) (lf 3227927)) (node (node (lf 4228112411) (lf 11677368366) (lf 4228112411) (lf 4228112411)) (node (lf 12819325103) (lf 1022424879364341808) (lf 12819325103) (lf 12819325103)) (node (lf 8707908163813707907236) (lf 6789194542823244169252) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3359079)) (node (node (lf 3288670247) (lf 918836586081779770) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 882786895388639244) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 1153040264211398712) (lf 8389501005) (lf 8389501005)) (lf 11543814188))) (node (node (node (lf 1384581) (lf 117656670437462) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715618958) (lf 1135024762163822678) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858316945) (lf 7305793436785970806798) (lf 114912858316945) (lf 114912858316945)) (lf 14020088513050675216444)) (node (node (lf 10256777031044749778950) (lf 9371873817837565493278) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 105016045559963) (lf 1022424877485293588) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711884953) (lf 7674539171474529533974) (lf 16711884953) (lf 16711884953)) (lf 3211569)) (node (node (lf 105014031999119) (lf 1026916379263762478) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592305) (lf 140754334187576) (lf 4362592305) (lf 4362592305)) (node (lf 66527500755045) (lf 7674737337554715590692) (lf 66527500755045) (lf 66527500755045)) (lf 3424627)) (node (node (lf 12416589993) (lf 13825065024) (lf 12416589993) (lf 12416589993)) (node (lf 1679437) (lf 846766893925957644) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 1153042463637340222) (lf 7449927759) (lf 7449927759)) (lf 95666438012974)))) (node (node (node (node (lf 286739) (lf 918836587491065914) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 1035953265466703936) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 999902477677985804) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 8560289163674697580624) (lf 974947) (lf 974947))) (node (node (lf 1171471) (lf 125353386082400) (lf 1171471) (lf 1171471)) (node (lf 3959857203) (lf 139646433362016) (lf 3959857203) (lf 3959857203)) (node (lf 14832672917) (lf 7674539170375017906196) (lf 14832672917) (lf 14832672917)) (lf 140203773386943)) (node (node (lf 1269787) (lf 94562295382060) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 1022425977399590938) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699579551) (lf 7674593216869081333786) (lf 140202699579551) (lf 140202699579551)) (lf 3195205)) (node (node (lf 11208532131) (lf 927853678659469364) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 1044959921408114758) (lf 56630687899719) (lf 56630687899719)) (node (lf 909421) (lf 8191201142220318539824) (lf 909421) (lf 909421)) (lf 3473791))) (node (node (node (lf 1089541) (lf 125353251864640) (lf 1089541) (lf 1089541)) (node (lf 1062952877965025450) (lf 138552156323916) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 131406606508239) (lf 140752387293196) (lf 131406606508239) (lf 131406606508239)) (lf 7852564533)) (node (node (lf 139279) (lf 125353251962980) (lf 139279) (lf 139279)) (node (lf 12416606359) (lf 124807186710540) (lf 12416606359) (lf 12416606359)) (node (lf 119311441748119) (lf 1153018271562596372) (lf 119311441748119) (lf 119311441748119)) (lf 3178761)) (node (node (lf 4093861901) (lf 117659287601196) (lf 4093861901) (lf 4093861901)) (node (lf 138551150198956) (lf 936838890701586468) (lf 138551150198956) (lf 138551150198956)) (node (lf 1876195) (lf 7674737332057157451802) (lf 1876195) (lf 1876195)) (lf 3178841)) (node (node (lf 1368103) (lf 139646433230900) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 140754334482524) (lf 5436416071) (lf 5436416071)) (node (lf 2056395) (lf 8560226095687728234544) (lf 2056395) (lf 2056395)) (lf 86870479077406))) (node (node (node (lf 1630343) (lf 1117004866700378188) (lf 1630343) (lf 1630343)) (node (lf 105015240155303) (lf 9150621001731984375886) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750412365) (lf 1153011674090078222) (lf 53331750412365) (lf 53331750412365)) (lf 140754200363192)) (node (node (lf 12013707411) (lf 86867861471262) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119897) (lf 1022438071222370318) (lf 66524279119897) (lf 66524279119897)) (node (lf 12691900407449987498056) (lf 7674737328758622568468) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3178789)) (node (node (lf 6375596055) (lf 918829986595995694) (lf 6375596055) (lf 6375596055)) (node (lf 140200551866543) (lf 1022435874480783408) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273252903) (lf 8117360116132747804708) (lf 57731273252903) (lf 57731273252903)) (lf 3342697)) (node (node (lf 3825541157) (lf 963872581281824826) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 1044916484389896204) (lf 14564335817) (lf 14564335817)) (node (lf 15906676941) (lf 1153029269363392572) (lf 15906676941) (lf 15906676941)) (lf 1116987274514333740))) (node (node (node (lf 1646737) (lf 1035945570965700694) (lf 1646737) (lf 1646737)) (node (lf 62125695688749) (lf 917600) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912791199888) (lf 1153030365788028942) (lf 114912791199888) (lf 114912791199888)) (lf 141304224653501)) (node (node (lf 7895918115861830975622) (lf 139648580960286) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015911276699) (lf 1022435872601735188) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321741) (lf 1153012774138593302) (lf 6510321741) (lf 6510321741)) (lf 3424565)) (node (node (lf 855771350710796430) (lf 1144009971320225838) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362543153) (lf 140752723607612) (lf 4362543153) (lf 4362543153)) (node (lf 62129454243913) (lf 1153043561404153892) (lf 62129454243913) (lf 62129454243913)) (lf 3424633)) (node (node (lf 1400875) (lf 1144027563506122816) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 828759092217905164) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 8191246189211708604484) (lf 17114718439) (lf 17114718439)) (lf 8926003252)))) (node (node (node (node (lf 1335429) (lf 102263507779642) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651596) (lf 1144039658134208576) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232238784527) (lf 990896377800671244) (lf 52232238784527) (lf 52232238784527)) (node (lf 111830139851395718072385586) (lf 8560289170271767347292) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 87420906365067) (lf 126452897726560) (lf 87420906365067) (lf 87420906365067)) (node (lf 12550824099) (lf 9298276031209849946212) (lf 12550824099) (lf 12550824099)) (node (lf 120960373522580) (lf 1153006176934510612) (lf 120960373522580) (lf 120960373522580)) (lf 1148555359906676926)) (node (node (lf 837756402512576650) (lf 837764095133827116) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723839311925) (lf 1022439171539320858) (lf 68723839311925) (lf 68723839311925)) (node (lf 139652943757470) (lf 7674638252865355120666) (lf 139652943757470) (lf 139652943757470)) (lf 3211591)) (node (node (lf 1351717) (lf 113257214492724) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 1022439175163199568) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288176133264657432618) (lf 8117423173124600873008) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 125353386082309))) (node (node (node (lf 565253) (lf 138547391594560) (lf 565253) (lf 565253)) (node (lf 26941189349415) (lf 9371981929517390020684) (lf 26941189349415) (lf 26941189349415)) (node (lf 113813078204559) (lf 1153002877996924942) (lf 113813078204559) (lf 113813078204559)) (lf 8523800679)) (node (node (lf 3288473613) (lf 126452763590758) (lf 3288473613) (lf 3288473613)) (node (lf 12819259559) (lf 124808529051660) (lf 12819259559) (lf 12819259559)) (node (lf 122609976631495) (lf 7010609506107596963860) (lf 122609976631495) (lf 122609976631495)) (lf 3293449)) (node (node (lf 499725) (lf 1026915279752134700) (lf 499725) (lf 499725)) (node (lf 35738356244527) (lf 140752723410980) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876069) (lf 8191345245313766752282) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 15503532199) (lf 1144050653250650164) (lf 15503532199) (lf 15503532199)) (node (lf 5973286981) (lf 140754334580840) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 1153042462697816112) (lf 1941613) (lf 1941613)) (lf 1134993976442454046))) (node (node (node (lf 598041) (lf 113258623926350) (lf 598041) (lf 598041)) (node (lf 131404458762415) (lf 125358687682646) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843434513) (lf 7674638246268285353998) (lf 62127843434513) (lf 62127843434513)) (lf 1040507)) (node (node (lf 14161207443) (lf 86867861569566) (lf 14161207443) (lf 14161207443)) (node (lf 136351858360472) (lf 140754333843470) (lf 136351858360472) (lf 136351858360472)) (node (lf 103972048137830297584074776) (lf 1153035863748902932) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3260711)) (node (node (lf 17044242358287) (lf 95665028333614) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325151) (lf 140752723509296) (lf 17114325151) (lf 17114325151)) (node (lf 128108608413863) (lf 7231952429390097743908) (lf 128108608413863) (lf 128108608413863)) (lf 3457387)) (node (node (lf 7046897705) (lf 102262098362426) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 828746997589819404) (lf 5302231115) (lf 5302231115)) (node (lf 15906480301) (lf 1153035866433257532) (lf 15906480301) (lf 15906480301)) (lf 95666437619758))) (node (node (node (lf 7379454317793767374980) (lf 786439) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 62125695672337) (lf 126459138850916) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761491) (lf 1153042460416114702) (lf 1761491) (lf 1761491)) (lf 1153060609606910140)) (node (node (lf 5972893719) (lf 1144001175227203614) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150619963546) (lf 140752723279892) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16913244364) (lf 8117414151631694954518) (lf 16913244364) (lf 16913244364)) (lf 3326265)) (node (node (lf 999903581552427150) (lf 102258876825652) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 13624713411) (lf 140752723623998) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227497) (lf 7674728331454972461094) (lf 62129454227497) (lf 62129454227497)) (lf 3219847)) (node (node (lf 11745468587) (lf 786496) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 990888681219162124) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718383) (lf 8560226106682844512324) (lf 17114718383) (lf 17114718383)) (lf 117656670355508)))) (node (node (node (node (lf 1335431) (lf 113258623778880) (lf 1335431) (lf 1335431)) (node (lf 103915460059301) (lf 136347495825472) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364581849158054887438) (lf 936857579513495564) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 1859763)) (node (node (lf 113811198697611) (lf 9060614240) (lf 113811198697611) (lf 113811198697611)) (node (lf 31339638464533) (lf 124804099325964) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 6789149498030877360148) (lf 48934106587207) (lf 48934106587207)) (lf 141304291885304)) (node (node (lf 102264984453258) (lf 11543248940) (lf 102264984453258) (lf 102264984453258)) (node (lf 4094074925) (lf 1022408385884373028) (lf 4094074925) (lf 4094074925)) (node (lf 6510338137) (lf 6936804518712649908250) (lf 6510338137) (lf 6510338137)) (lf 3375437)) (node (node (lf 88255274378863047984037892) (lf 786484) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023109831) (lf 140754334384208) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941707) (lf 7674728336952530599984) (lf 1941707) (lf 1941707)) (lf 86870344499230))) (node (node (node (lf 1105927) (lf 927853682350473292) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 126457662455886) (lf 26941189316623) (lf 26941189316623)) (node (lf 131406606491791) (lf 8191029986742780477454) (lf 131406606491791) (lf 131406606491791)) (lf 66527500640313)) (node (node (lf 11879456911) (lf 1144050653250650119) (lf 11879456911) (lf 11879456911)) (node (lf 104465954128038) (lf 127558583386124) (lf 104465954128038) (lf 104465954128038)) (node (lf 999917878962176150) (lf 8560136008302017871892) (lf 999917878962176150) (lf 999917878962176150)) (lf 3244303)) (node (node (lf 6241296397) (lf 9371972904725949218860) (lf 6241296397) (lf 6241296397)) (node (lf 69823216705583) (lf 1022438072832983078) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076771388835266596) (lf 1153043560733065242) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490145)) (node (node (lf 15503581351) (lf 102262098100282) (lf 15503581351) (lf 15503581351)) (node (lf 7047159881) (lf 792714901499052044) (lf 7047159881) (lf 7047159881)) (node (lf 7584194605) (lf 8191210153817619808312) (lf 7584194605) (lf 7584194605)) (lf 94566925991980))) (node (node (node (lf 1384583) (lf 1135020364721520718) (lf 1384583) (lf 1384583)) (node (lf 7010555477762724118670) (lf 139652339056726) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192777) (lf 7231970431693979353102) (lf 62128917192777) (lf 62128917192777)) (lf 2056379)) (node (node (lf 83572884127876) (lf 7600977379558972555294) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124558541550600218) (lf 1022413882368851988) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384921) (lf 1153043560330412052) (lf 14564384921) (lf 14564384921)) (lf 3440941)) (node (node (lf 122606218076311) (lf 918829989012013102) (lf 122606218076311) (lf 122606218076311)) (node (lf 35738356260913) (lf 1022431476971077688) (lf 35738356260913) (lf 35738356260913)) (node (lf 1044962122311188646) (lf 1153024869706203172) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3441009)) (node (node (lf 15637749927) (lf 13690830912) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 999883785980035084) (lf 13758980235) (lf 13758980235)) (node (lf 8523751535) (lf 1153043563014766652) (lf 8523751535) (lf 8523751535)) (lf 11678031918))) (node (node (node (lf 10403045515) (lf 15436128358) (lf 10403045515) (lf 10403045515)) (node (lf 97318524526761) (lf 1035953265466703968) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 6789077440436839301140) (lf 14430134419) (lf 14430134419)) (lf 14093884496544902529118)) (node (node (lf 729113) (lf 9371981904228622581790) (lf 729113) (lf 729113)) (node (lf 35738222026805) (lf 1022431474689376278) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701903) (lf 8191291199919214952470) (lf 69825498701903) (lf 69825498701903)) (lf 3522875)) (node (node (lf 6510092319) (lf 113254932676660) (lf 6510092319) (lf 6510092319)) (node (lf 1613893) (lf 1022435875822960708) (lf 1613893) (lf 1613893)) (node (lf 136904835915945) (lf 1153049059096592422) (lf 136904835915945) (lf 136904835915945)) (lf 3441021)) (node (node (lf 11745452195) (lf 16643981376) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301381) (lf 846777889042399244) (lf 121510062301381) (lf 121510062301381)) (node (lf 13577312605488510992464) (lf 1153043563551637572) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 125351036878855))))) (node (node (node (node (node (lf 155659) (lf 138547391594548) (lf 155659) (lf 155659)) (node (lf 1417261) (lf 7516979264) (lf 1417261) (lf 1417261)) (node (lf 1062970472298815690) (lf 855787287454646284) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 13577312604388730732592) (lf 8191345275000580702288) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 909820593553129611) (lf 125351037239301) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 97318457376912) (lf 1135033558256894048) (lf 97318457376912) (lf 97318457376912)) (node (lf 14832836805) (lf 6789095454835348815892) (lf 14832836805) (lf 14832836805)) (lf 141304358887647)) (node (node (lf 12416393365) (lf 783720899605282860) (lf 12416393365) (lf 12416393365)) (node (lf 4094124085) (lf 1022420479841370138) (lf 4094124085) (lf 4094124085)) (node (lf 69825364353055) (lf 1153043560464629782) (lf 69825364353055) (lf 69825364353055)) (lf 3473729)) (node (node (lf 794689) (lf 7516717108) (lf 794689) (lf 794689)) (node (lf 15369609413) (lf 1022431477910601798) (lf 15369609413) (lf 15369609413)) (node (lf 9150634525732254580904) (lf 1153022671488221232) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3383707))) (node (node (node (lf 1597587) (lf 1105984) (lf 1597587) (lf 1597587)) (node (lf 846773498580123812) (lf 9371873843126332932172) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 122609573945543) (lf 999920069864292364) (lf 122609573945543) (lf 122609573945543)) (lf 8121131061)) (node (node (lf 7600842271574581174406) (lf 139647037456480) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 93091568025196665124454420) (lf 124805710135308) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641372183) (lf 7674638249566820237332) (lf 52232641372183) (lf 52232641372183)) (lf 3514795)) (node (node (lf 761883) (lf 918828888426643500) (lf 761883) (lf 761883)) (node (lf 12685099180) (lf 1022425978070679588) (lf 12685099180) (lf 12685099180)) (node (lf 12986944728738600517712) (lf 8117414153830718210074) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244369)) (node (node (lf 1026913085091496068) (lf 125351037239348) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486466157489704943750) (lf 1022439175968505948) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958059) (lf 1153030368069730352) (lf 1958059) (lf 1958059)) (lf 10604290078))) (node (node (node (lf 1171591) (lf 1026932874152804428) (lf 1171591) (lf 1171591)) (node (lf 91277957943850287122169870) (lf 1135020364117311566) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125265038) (lf 8559982882616152113166) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141303956054201)) (node (node (lf 1812127763) (lf 7600842271570151194654) (lf 1812127763) (lf 1812127763)) (node (lf 1515577) (lf 1022425976594284558) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 1153025968144105492) (lf 53332287348809) (lf 53332287348809)) (lf 3277079)) (node (node (lf 6375596059) (lf 95663954493486) (lf 6375596059) (lf 6375596059)) (node (lf 12819325087) (lf 936845486160740400) (lf 12819325087) (lf 12819325087)) (node (lf 1044961022799544484) (lf 6936768495413189017636) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3424615)) (node (node (lf 3825541159) (lf 927843784262795322) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 936830091722391564) (lf 14027399365) (lf 14027399365)) (node (lf 8389500973) (lf 7674701321951836094524) (lf 8389500973) (lf 8389500973)) (lf 94566926254124))) (node (node (node (lf 1646725) (lf 117654187327495) (lf 1646725) (lf 1646725)) (node (lf 8781505959233624260750) (lf 1144031961552781398) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912791199944) (lf 7674728318260832927758) (lf 114912791199944) (lf 114912791199944)) (lf 14020088513050138345532)) (node (node (lf 10671562903) (lf 963857188119035934) (lf 10671562903) (lf 10671562903)) (node (lf 103916399648939) (lf 1022425976996937748) (lf 103916399648939) (lf 103916399648939)) (node (lf 1117012018962432152) (lf 8559982887014198624278) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3244337)) (node (node (lf 122606218043535) (lf 1035923578652721198) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738222010417) (lf 1022424880169648188) (lf 35738222010417) (lf 35738222010417)) (node (lf 57731273498697) (lf 8191291207615796346916) (lf 57731273498697) (lf 57731273498697)) (lf 3252619)) (node (node (lf 15637815465) (lf 113256140750912) (lf 15637815465) (lf 15637815465)) (node (lf 44535388921869) (lf 936838887815544844) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735119) (lf 1153043563148984382) (lf 8523735119) (lf 8523735119)) (lf 1116988373152940039)))) (node (node (node (node (lf 548883) (lf 12483338298) (lf 548883) (lf 548883)) (node (lf 33538393350157) (lf 125351842578496) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232238784587) (lf 1044938474622779404) (lf 52232238784587) (lf 52232238784587)) (node (lf 974899) (lf 1153043564356943952) (lf 974899) (lf 974899))) (node (node (lf 43433863667727) (lf 126450683084805) (lf 43433863667727) (lf 43433863667727)) (node (lf 1532083) (lf 1144052852273938528) (lf 1532083) (lf 1532083)) (node (lf 120960776290500) (lf 8117261028144852451348) (lf 120960776290500) (lf 120960776290500)) (lf 1153061709118554334)) (node (node (lf 3959676955) (lf 94564442865708) (lf 3959676955) (lf 3959676955)) (node (lf 8389107771) (lf 1022431474957811738) (lf 8389107771) (lf 8389107771)) (node (lf 140202699514015) (lf 1153012774407028762) (lf 140202699514015) (lf 140202699514015)) (lf 3227973)) (node (node (lf 11476967587) (lf 112156629106740) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 140752723689542) (lf 56630687948871) (lf 56630687948871)) (node (lf 893003) (lf 8560136023695180660784) (lf 893003) (lf 893003)) (lf 3506559))) (node (node (node (lf 106501) (lf 125353386082368) (lf 106501) (lf 106501)) (node (lf 1062952877763674276) (lf 1026932871938179148) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 122609573945487) (lf 140753058463756) (lf 122609573945487) (lf 122609573945487)) (lf 8523817079)) (node (node (lf 3288473615) (lf 1117018060839911524) (lf 3288473615) (lf 3288473615)) (node (lf 12819308711) (lf 124807320944652) (lf 12819308711) (lf 12819308711)) (node (lf 122610110881991) (lf 6936804515414115024916) (lf 122610110881991) (lf 122610110881991)) (lf 3211529)) (node (node (lf 172045) (lf 963864884700430380) (lf 172045) (lf 172045)) (node (lf 138551150198956) (lf 1022435873675477028) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892579) (lf 8117504225823265783834) (lf 1892579) (lf 1892579)) (lf 3227993)) (node (node (lf 10846892702916925472774) (lf 1117018059967332404) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973286983) (lf 140752723886174) (lf 5973286983) (lf 5973286983)) (node (lf 2056363) (lf 1153035865627951152) (lf 2056363) (lf 2056363)) (lf 1026907585385365534))) (node (node (node (lf 204807) (lf 1135019265209892940) (lf 204807) (lf 204807)) (node (lf 97318524477583) (lf 9371981930616901648462) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434573) (lf 7305658328797149446158) (lf 62127843434573) (lf 62127843434573)) (lf 140754200232120)) (node (node (lf 14161191059) (lf 837756398552432670) (lf 14161191059) (lf 14161191059)) (node (lf 11511308769138242289688) (lf 1022439170734014478) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 12691792317210438467608) (lf 1153030366190682132) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3195173)) (node (node (lf 4228112399) (lf 927837185984954414) (lf 4228112399) (lf 4228112399)) (node (lf 140200551866527) (lf 1022438073504071728) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798918) (lf 8191147092427720228900) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359083)) (node (node (lf 7046766629) (lf 12483035194) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 140747420631052) (lf 15638077641) (lf 15638077641)) (node (lf 15906676909) (lf 8117504244514963456060) (lf 15906676909) (lf 15906676909)) (lf 1135001673023848492))) (node (node (node (lf 1384601) (lf 117656670568534) (lf 1384601) (lf 1384601)) (node (lf 62126769446959) (lf 16643981408) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912791167120) (lf 8117504219226196017166) (lf 114912791167120) (lf 114912791167120)) (lf 141304224522429)) (node (node (lf 1677910037) (lf 1026907583170740254) (lf 1677910037) (lf 1677910037)) (node (lf 102816351084699) (lf 1022438071625023508) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389402717) (lf 7674638250666331865110) (lf 8389402717) (lf 8389402717)) (lf 3473717)) (node (node (lf 999886538786652302) (lf 1035923579323858990) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11806208975238779568176) (lf 140754334220348) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 66527500754985) (lf 8560081975002093977638) (lf 66527500754985) (lf 66527500754985)) (lf 3449251)) (node (node (lf 3154485291) (lf 14362001472) (lf 3154485291) (lf 3154485291)) (node (lf 51132727140365) (lf 846773490995822604) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911055) (lf 8560181070686570725444) (lf 16040911055) (lf 16040911055)) (lf 9060220980)))) (node (node (node (node (lf 1597573) (lf 1116994971095728186) (lf 1597573) (lf 1597573)) (node (lf 90673421238057828838834188) (lf 126451354222656) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 43435743043599) (lf 140750239547404) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056419) (lf 1153043565162250332) (lf 2056419) (lf 2056419))) (node (node (lf 113810124972175) (lf 7516979205) (lf 113810124972175) (lf 113810124972175)) (node (lf 12550824083) (lf 9372063007504822370404) (lf 12550824083) (lf 12550824083)) (node (lf 120960776175764) (lf 7674584206371291693076) (lf 120960776175764) (lf 120960776175764)) (lf 141304359002361)) (node (node (lf 86871821664394) (lf 9297996777246626889772) (lf 86871821664394) (lf 86871821664394)) (node (lf 4362575917) (lf 1044959918455324698) (lf 4362575917) (lf 4362575917)) (node (lf 139652943691934) (lf 8117360110635189665818) (lf 139652943691934) (lf 139652943691934)) (lf 3227975)) (node (node (lf 55528894308389) (lf 1144027563506122804) (lf 55528894308389) (lf 55528894308389)) (node (lf 118211393167559) (lf 1044959922079203408) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958125) (lf 8191210149419573297200) (lf 1958125) (lf 1958125)) (lf 126452897726469))) (node (node (node (lf 1220741) (lf 139646432968709) (lf 1220741) (lf 1220741)) (node (lf 34637904994347) (lf 1144026463994773580) (lf 34637904994347) (lf 34637904994347)) (node (lf 122609439694991) (lf 5682272792713718054926) (lf 122609439694991) (lf 122609439694991)) (lf 8523800663)) (node (node (lf 401425) (lf 1135033558861054054) (lf 401425) (lf 401425)) (node (lf 12819259543) (lf 124809065988108) (lf 12819259543) (lf 12819259543)) (node (lf 118211661586583) (lf 7674692292762348781588) (lf 118211661586583) (lf 118211661586583)) (lf 3326217)) (node (node (lf 761869) (lf 94565516967980) (lf 761869) (lf 761869)) (node (lf 69823350956091) (lf 1022425978204897318) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731139018789) (lf 8560280126788628873242) (lf 57731139018789) (lf 57731139018789)) (lf 3375457)) (node (node (lf 11745419427) (lf 12482773050) (lf 11745419427) (lf 11745419427)) (node (lf 7047028805) (lf 792711602964119564) (lf 7047028805) (lf 7047028805)) (node (lf 7584194661) (lf 7674692312553558081592) (lf 7584194661) (lf 7584194661)) (lf 1134993976576671774))) (node (node (node (lf 79791760605869320014184452) (lf 113258758144078) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131403519221903) (lf 126458199326806) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843418185) (lf 8560081961807954444302) (lf 62127843418185) (lf 62127843418185)) (lf 1007675)) (node (node (lf 12013756563) (lf 1035914782559436830) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 1022399588717477908) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987383320) (lf 8191345242015231868948) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3309863)) (node (node (lf 52228882882575) (lf 1144009971319963694) (lf 52228882882575) (lf 52228882882575)) (node (lf 140200551768223) (lf 1022420481854636088) (lf 140200551768223) (lf 140200551768223)) (node (lf 131407143297191) (lf 7674674287159932289060) (lf 131407143297191) (lf 131407143297191)) (lf 3285391)) (node (node (lf 11342766245) (lf 1135009369001033786) (lf 11342766245) (lf 11342766245)) (node (lf 5302214667) (lf 846761396367736844) (lf 5302214667) (lf 5302214667)) (node (lf 1135037413527748780) (lf 1153040264479834172) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 918829990421299246))) (node (node (node (lf 1138699) (lf 1106016) (lf 1138699) (lf 1138699)) (node (lf 62126769446929) (lf 136354743648356) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728707) (lf 1153043559927758862) (lf 1728707) (lf 1728707)) (lf 1153060609606779068)) (node (node (lf 204821) (lf 8486529181489698734110) (lf 204821) (lf 204821)) (node (lf 9224218816401005428890) (lf 1022407285433204758) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826911) (lf 1153024868766679062) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 8191210140077751713934) (lf 102261024309300) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13624729795) (lf 140754334236734) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738601) (lf 8191291208715307974694) (lf 66527500738601) (lf 66527500738601)) (lf 3375485)) (node (node (lf 11611234467) (lf 15301640256) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114947084) (lf 999895880608120844) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040714415) (lf 1153035866970128452) (lf 16040714415) (lf 16040714415)) (lf 1089588)))) (node (node (node (node (lf 1204363) (lf 117656670355520) (lf 1204363) (lf 1204363)) (node (lf 103915728511141) (lf 139646433361984) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929465358) (lf 140750776483852) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1728691)) (node (node (lf 113811198828687) (lf 138547391594592) (lf 113811198828687) (lf 113811198828687)) (node (lf 33538661720085) (lf 124804502028300) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775721031) (lf 7674593213570546450452) (lf 52232775721031) (lf 52232775721031)) (lf 17249059068)) (node (node (lf 837756402512576650) (lf 94564442964012) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570810925) (lf 1022413883442593828) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338129) (lf 7674674281662374150170) (lf 6510338129) (lf 6510338129)) (lf 3457357)) (node (node (lf 125905692565667) (lf 15301640244) (lf 125905692565667) (lf 125905692565667)) (node (lf 7896134315035445444742) (lf 1022438076188426328) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941675) (lf 8117450194722365145136) (lf 1941675) (lf 1941675)) (lf 837756401035460638))) (node (node (node (lf 122887) (lf 963882479369502796) (lf 122887) (lf 122887)) (node (lf 34637904994319) (lf 138552290541646) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092566125297862) (lf 1153003977508569102) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13872496543863466164312)) (node (node (lf 14026940559) (lf 774706001621647390) (lf 14026940559) (lf 14026940559)) (node (lf 104465954128022) (lf 17181728780) (lf 104465954128022) (lf 104465954128022)) (node (lf 972895731106496662) (lf 1153024868632461332) (lf 972895731106496662) (lf 972895731106496662)) (lf 3260687)) (node (node (lf 1302559) (lf 9371981911925203976236) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 1044959919260631078) (lf 69823216705567) (lf 69823216705567)) (node (lf 128108474179749) (lf 1153049058291286042) (lf 128108474179749) (lf 128108474179749)) (lf 3391845)) (node (node (lf 8486285992611741450374) (lf 1135009369000771642) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 828743699054886924) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 1153025970560024632) (lf 8389501029) (lf 8389501029)) (lf 918828890909671468))) (node (node (node (lf 1646727) (lf 14362386518) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715651750) (lf 1026938369496318038) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192721) (lf 7305757407988951777294) (lf 62128917192721) (lf 62128917192721)) (lf 2072701)) (node (node (lf 1237015) (lf 918821191845249054) (lf 1237015) (lf 1237015)) (node (lf 94905178115550791936065562) (lf 1022418280415428628) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136903762043081) (lf 1153049057888632852) (lf 136903762043081) (lf 136903762043081)) (lf 3457325)) (node (node (lf 105014032031887) (lf 927837187193028654) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592317) (lf 1022438074040942648) (lf 4362592317) (lf 4362592317)) (node (lf 1071983720075411622) (lf 7231979450987862016036) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3457393)) (node (node (lf 11879653541) (lf 112156629106752) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 1044919782924828684) (lf 13893198019) (lf 13893198019)) (node (lf 7584211023) (lf 1153049060572987452) (lf 7584211023) (lf 7584211023)) (lf 95666437881902))) (node (node (node (lf 11476787339) (lf 1089648) (lf 11476787339) (lf 11476787339)) (node (lf 97318524526737) (lf 125351842578528) (lf 97318524526737) (lf 97318524526737)) (node (lf 14832836819) (lf 6936651393026784149524) (lf 14832836819) (lf 14832836819)) (lf 14093884496544902529086)) (node (node (lf 5973155865) (lf 1144001175227334686) (lf 5973155865) (lf 5973155865)) (node (lf 35738222026797) (lf 1022438071759241238) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332689936415) (lf 1153035863883120662) (lf 53332689936415) (lf 53332689936415)) (lf 3244351)) (node (node (lf 532505) (lf 524340) (lf 532505) (lf 532505)) (node (lf 11953832472922519257092) (lf 1022438074846249028) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136904835899561) (lf 6936804530807277813808) (lf 136904835899561) (lf 136904835899561)) (lf 3473789)) (node (node (lf 12550791339) (lf 16912449600) (lf 12550791339) (lf 12550791339)) (node (lf 130306960662733) (lf 855785088431357964) (lf 130306960662733) (lf 130306960662733)) (node (lf 13577312605488510992432) (lf 1153049061109858372) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 126452763508788))))))
set_option maxRecDepth 524288 in
private def p23833 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28e02380a28a8714b42a145478a5a151a2aec52f0ab9156e297855a8ab314bc2ac41a38072068a0d5c0390355069e01c81a6835300e40d4438980760e22178c65d05e10bce32e82f285eb197417a42f78cba0bda719c6531c65151629685448a9314b42a446798cb219e233ac6590ce919ce32c8672803b00e400e4e8d80963a3272ac03b1ca93cd6050807f1e6702042d94d0f9a1e050c6294f31874614c41bc86209e5f16ac2d480871d053bd677a82bc9e5b36e41b68d909e57178c2a84f2986ee0e82793c5c30332084a792c28f068e3a6a791c5330b56069c115441f87aa113420f4d7398c608f46b94f1785a63c5a790c36d1a36048c5fd4f1f89b6193a78ec4750925305660a812f19853c6e090812f17b53c6627084be890b12143104f1785a201d278acf15026604dc5e54f1599ae04bc613401d80ba00740d34eaf9d5e236c0bd8a089d5f05e40c388f28e87138c32540e785a6039c15f46fd8dfa1c2c3a147858ca63aba3bcc1f3067a1e1239cc7390ef11e162f486f78ca61e1207cc0f90de11aae35586f69e2718a42df86638ca6198a36fc7610dbd35766ae8cbf053a36e2717c38f1715199632986649a1707cc7174c9d9a16048464e4e65843616ca3c2c6631cca1e12392c7610e493c46090812f17ad3abe75786f695c706647884aaf806e2b8c0978aae8e871e4474b46ef85461d0c3b086ee9e2318b429485c304d607bc188853b04261b763a0876f0db92cfe0e18b3e9e1f169c11547058e6e1c12786c28f05793c2e3b087429e13196c32e825306b11ac62f1854e83371d9c3588056800b015c002819a9e0f09340df4f05895e12cc0ba4f038e5a1b0e3b986c29e033bfc489830912193bfe186831f12e93bf606280e294bb28ec2818a529483297427c8a40947313ec27e8a38871b0e343784efb8092012c162491186260c5c4884ef98c5a1d963b787650c291cbe3b3872e8d771dcc35d4a5b94b613ec2818a469def1d2437d46b98eea1ae277ac16905813bce024804b05813bc61e6864a92f30c5418189789ddf1394327487b90f621e403a488d9112223403a4eed80ae0674002c0050d5d3bae26b86b380ae1acc3984e5d9cba124a774c72f0ece1c9a773c04704cd3b9605f80749c47388c1b74ee3821601d208dc4db0979046608d801f02313b8616282bd01a2040c0764edf86f20dcc2474edd852e0a541ed4e918cb617d47484edb8cb617b4348472b8ede1caa3a8c5df089e16543a8841a9adb37f429b8d6c9db3030403a4ed78e161bf276ac59b0b2e1a3a3a4c7610e913b4e14586208f0b1e1437b867f8caa19fc30782d89da31cdc3bb4ecf8bfe09a412f4ecd8b36165c1aa86949d9703042388ec980e60a2239cc77b0e711c863c387208aa714ac2a94ec78c6a178c33e4ec5817a028a761c38f0a9d3b062b185fe9d7f13b42e4808907ed3af60f282d49d770f2c03a4eb98d66015a75bc1e30b111d463a8877b0e451bce39a86f28d571aac36c4eb58bba19f23aac7550b291a9635287789d67113c3014eb1851e39b2757c6ab0eee198a756c1ff0b653aae04f84449d5307e47344ea788ea12f2752c65d069a17d434a46838caa1a0a751c39d1c3d1cf62f386828d4f1a9c39e4e2d8cba38b2750c20502263a061a38e809cd319741478e689d3f1974147834705e511e623b847900550a1632e834f0d290a06142806b05013a7632e83490d293a6e07582c49d330f841ef802a9d2f195431a85e30cfd3a5629785ef073a157a749c3d91ca53a461a686909d1f0d4c3484e8d8a5e14cc0df474f8d561d3c2ca43db87ba0f6c0154e8b804e045a744c3250ba608a2743c24d050d3a163a3878a9d0714c4299802a9d03197414782f89cff18dc281867c8e3f1d8438f4e7d8bfe39ee3bc877b0eb539e671087589ca717547294e778bba39d632a867e9ce714b42e58542982f331c0978c169ce3027c0ff834b04c539be0ff82629cdb03ac15f4e6b9cca1e123a3c76f0e8d389e71385948aa70e3c2a94e69868e0bc233ec6550cf9399e08582d49ccb1e1c3bb46e38ec21b8a378c2cf00ae1bc4359c7570d65398e149862101aa0afa730c3730741033e01c81d7031a069a066c0cf019a188272fc0370526037272ec037020e01d272dc52f0aae16ca72cc18d0345395e0c681a49cab14b429883889ca719740fc85b29ca317bc1ec85b29c9f032c06e4e4d8196041c06e44b5896a1882725c3c1084e11ba724c0d9022d391e29786cf8cb61882002c7750d9d000600580050002015c1c886ad0e271dcc3894e458cb2172c33a4e43879e01d2720c5f708911cde3c386f688db1cdc293446788ce01b4236417781d605da1fbc44d07aa0fda718c5c91c6138fe32a833d0bd207cc3418e3705b938f623a80eb0979150629685408e131b143b386bc8d531aa43844e3b851e188239bce210e6d38e629683870a9138ce31585c7063e198a715c65d051e0bc237cc6551c661aac3bb8e2b0df21a943c486810d0618242c686629c570b6c3058e2a9c6f1e2471ac77b0df138ce32a86f70f0a0b6c30786809c63022410b4e2f851a0b62716c28f03fe0bc2715c2dd0b22198a714c3cb0b11389e3bd87509c4b09ac2f4833b06de19fc711c7051c431e1c3c24e1f8a5e17c40de855e9c3b13e41ea838f0835160e034806f051116062c080730b05) (q (ReplayFast.packedGroup 6 0x17f2814c3d50835409e2b8863ea04b17442798678a04711d471d4e518a5e3942810c1bf0579407e2b1901d8bb6405a372c6b90dc91c6631f87190a9d164e73a859305b1406e32090198e821d7280bc5bd04e617fa80ac5dd066e1832809c57b0ca11c16382836ea0230d5434a500f8bba16ec22c85fca01b0cdc805c1f105b140262b08f2aa00f3ffc3c64945928a258a39fc73f0eb53ee67dc878a8ed715c429d876b0c81401623a84e6a00715c429c476b8e7e1daa800c5cd081125162dc84ef0cc218ac4a24fff8e9617fa7fec62b0612198a275c45909d6149a7fdce790bf93fe61aa80ec9fef119c23880bf0891035632482b30ab5034e06a80d30c411c6e1ec85f71dd91b0638d86c09feb06e42f8825e9fe7041425980ec9fe3165c2d284048817157c2c244038816167420142f7852a080c17b4fef8b9e150a366c3cf08e1111e32282d48883110422346b78bda1a522b6c761050d06760218033031615b40d886b70d9a1ab42b9819c9fdb16247f5c06f09cd3fa61aa86929fcf03042384fe580d2139a7cec06f1f393f8e070800d035d3f863b082809fbf165c2d284069ddb17544ca456d806615b42b18eec9fbb01cc035846e9fb7158c1c04e7d8b7239f27ecc3b103353f5e060846f00e60a1a7eac5b90c560c543314fd38be206f42ad4fd18ba619e27e7c4810c413f3606b86209f9706440d34fc98a7e162a156c2ad0c413f1e15c86209f8b01a42344fc3852600aa7d9cfb30d7919fe71087370cfd184630e82c08c1b195c306874d0df61e3433f460d8c1a18447e0ce751f7f38dc16c4fbd83be069a73ece7d0cc13eee0a480f100f6031c35e86c501c53aee01d8eba9f731d043204fb789f629a27dac10705a901ee03d80929f671b140704fb187722e5a7d7c6351d2e3a14358424783e6091a70ec3bf1c393eb63a0878a9e030c1c18e831312251d8e780876306060c544854fab8b56188271dc65d1c753ea60fc82f49f4f39ac3334f9b851e3e6a75fc5e90d091db637682a48e430a3c15f471d889a3afc3b687210e393e867c7866f1f413e9631186649f1f0a3c1a48f8f1f213e8e17a85a70d213e86147834905e53e7e14682fd05b53e7603482869f370d140ff82f89f3317a44b44f3b9e7619d27cbc5d3064a19d27cac1bd0589272606880ec938b272422689c49f27144c2f98f9186921a427c7c5a705f13e362e986749f1706541be85489f1317bc1ce85589f0f0f442c54f85833218b429d4f8386121d527b7cf6f0ce91d862fa87608ecb18c43b24f81852206fa7bfc1f504c526560fa85b29323264422689949efb0ba43104f7b8b8e19824b7c5e912dd3de62b0855a811b02341314f77864218ac33246158c2a1dda7bac6231e6d3dce2d8822c9ee30f642894f6f8b2e1a427b6c06908e13dae1728118844b08942d94f698b9e15227b3c2ff03e20b727b2c5f70b653d8e2df86290cc13d86101820508f13d7e2f6868e9ebb171c18c86629eb715841c585589eb339ac3314f578322068a7aac373073d3d4e2f683c307a215627a8c5ed0abe15640ee858a9e9f172c3394f4d87860f143254f4b9a16110a7a4c76f0c7e1c6638c87689e8f07fc1334f458b9615027a1c07d01413d06271864e9e7f07a42c246eb8dd61ad279ec10701b93cee2cc86209e73033406e4ec580fa3b12051c07d01453cde2758f358b8a1982795c5cd070e1502791ced105b93c6e2e884f30ce53c1e25784e69dff052c61f4efd83be06aa770c1e70b0909ee35a86eb04f53b0e264863e9d1f079c2c44e598be61a3a712c0bd014d11062d284409c3b0dcc1d1475187aa1d42685c0471e691e1e2968f228ef73bec7704775807239623b9c6551c491dbe31c8ec28edb179470e47678a563caa3b1c3191dfd1d8632d8e8e8ebf04cc78d475782623c423aac6571a151d4e0208efc8d6314ac358474580963c1a16ec65705b914e629485388a9f14ac2a7419d806606721c0c03507010dfe01a837e811700bc04540e38082038a072c04101c9038602080e0812300fc0484093807e024a0d8c043036106be02181ae872701141c94391808a0e421cac04507291a0632a86808aa314ac2a846db8ef61b6a39fc77b0e7d18563c386148e331e1c3a246d58eae1b52374c7570dd11afe3ab86be8e2f1d5c38c470f8ece1c3a369c7670da51b163b386c48e171d9c38b46e18e161b823a6c7610ea91d2e3b0875e8e831dbc3b646ed8ede1bb2388c76f0e811c0e38187108e6b1c0c3a647338e061cca394c7030e511c6e381871a8e1b1cd43a546eb8e6a1baa36bc7350dad1b463ba870c8d6f1dcc36846158ec618522cac7530b29015e35b80568d6b1ad402b46af8d5e015a356c6ad00ad1cf632a873c85b3195c16c42db8cae0b6a16fc65705bd198632986608cd3194c33446678ca6199a342c6550d0914ee294853a8a7b14a429e4f29809a3ca2762c0471d8939860268e609d1307e47444e718bee39c273fc5e71cfd395e0eb8e569c9b00dc7264e4f806e393a0dfc04b037d0e8e02683a2874f01341d343a1809a0e821cfc04d073d0e9602683a48d27196c34946918cb61a42347c65b0d1d1a5632d8694834b00e40d242f98cba0be233bc6590ced064e299819286f714c41bd40dd806e0372052c0470149157e297855e81db012407640a7808e029a050c0470141) (ReplayFast.packedGroup 6 0x138c326852d10ae2cd45c28bb30a6e20bc4168f1690af3c6c72a47e780da04ac152866f0ba627444498b9b0a3e2ebc44b848915ea222c19285a10b52048458c87e702320584221885693a3018403580c10f0d225644a83d11125226e296852f1e7e3b8463648978a5e14c425783a291272e942928b9a911f0ff41e3838891170a94337852d0a5e16044158a1914222874434c563176520ae0c3812a8fcf1684348868f0e87058c08c45758c3a3bca16dc61d0a5e14cc15f82c106a206fa152c12b054a061c16d45698a1e14341e68fe508dd0b6e297852d0b0228645088a1d0ac62b4a152c5d30ce604ac0c382a483d706cc0f542a593f60a9432286430ae90a9656982db0ac60a9216dc52d13ed0a9629789f882570c94296852f0ba629bc3f382db0cde0a940958a03140a281c2b185ab15a61914415822b03c61e1a152c52d0a5e019c0328585054904ae09585690e8620ae30d852d0a5e05fc3288ee10796123a3d6c7ad157204bc57747ad826604dc54f47438ae6190c2b985759396186c296852f0922123c06e80c9079616140ee86108ae72d841b68b508ad315840bf86508acf2d7c1b68b4e82ff05fc55c812f02462bbc8018b1282ff04dc09381331546400c54f412b85f619143238ad302fe0cdc09542a58b5214b4297803b1122222444c84090ac6210c5d48abd07e22e0a0bfc52d0a5e274c4e8856313a904ae2ba8743058e14bc2b9889713aa26a4542828d0c5a05fc0c18e970ace15a475c878b0f121cc43768e3509ae0a947cf812b173d15d62968a688ae714bc2b185730aea223c0bf81831d721cc426b8b9f024e04cc5888e4d15d91d0e296852f1116224c2b1889a8c031bac13c42db95aa0b6c3a185d30ce60c94296852f0f5a01b40398f411e9a22543c382871056280c5028a070ac618043258abd091204bc57946018a5a280c2978a050ac616dc2f1863504d216842d485ab0c920f2c20289df161221a41338443035a279c3b3844f0e8e1d7430048698c3a093c43482c4961314bc50285a10b52186c25d843f13e2297471789e690d3059c46a8119021e0cfc58447ad85b62b5430e85d30f5a2dcc77d886896e71d0c296852f00d61e1c770882b1406281450389530ac60cf45b948698f5a2b5416d87430b56187429785330ba621a477890210c9a0b6c30e81dd05793bc60858075155f079481f48698e863c5c327482b866e2dd23d6c2db15aa18742e9882b1df61d0c3d6482b8b4216ac296822b100b033c12f47ad8a5a14bc13f8f171dc219323a1c829066e2aba16dc5ab0a5a14bc29985d30e860b6c81d81a704563b843268351100a20ac0bc87ac85b721a43a182db0cf60c942d085a90a5e14c42e983591de205ac28582d110e60e8c3c38443018221dc78b486985b619ec28b835110d140ee2d585d3207609f481fc1e1045521a629787430a620e8416d867b064a186c1ac816910d212fc2884ef185b60c9433d835902d218742978533207606fc160486985b619ec42bc4db0a211d0e3a18f41056222547a682db0cf616842d4861b0c9212fc42b844302d6145242bc67b0a210b6e2d085a905b63d0415888691e9a225421f8856912b0f3c77848698c36137c25e485794ba2eba37ac5a10b52186c2978049008e013444a84c3089221a437a8856900b14b429982d1034e201413f8f17105205e43d548058b5608aa37ec1e1034d0b6e81f83330ba619cc296852f1e7e192c402899d15aa0bec14682db0a5e29aa16dc1210dfa0b6a81fc52d0a5e19342c2903b8c9a079c4fa8c6d96c60db45aa4c538a5a14bc2c24c4d83ba161256ac325139d1f9e53783250b421f9c4dc89d90d2e1a441aa8179119d1f9e53787e7021e2b5434b8a7295ab1684539869106aa23a23f3ca6f0b421f9c53986970d221a3c0b18b1895a72ea409b8abc939714b4297807100de1612458cabf025e2bd2402c48915e91f9e3f38a0b0ffb05e447a47e794de0c9434b811916311bd62818e2e8d6717d434a454b879e12de060846e857317cc2878694836b17743178e7481ab272c27d89ce809f01040278c3e80a71acc26740518b2e167c131404f808a010c6368c53096e15542ab804f0c960354326404f95a62b540218c53008a31b425b85550ffa013c63982b9036a3f3c2a085470b9e1dd2027c7fd0a6a010c62982b318b6011463684b70aaa31e42a5804f00a6014431e85790e6a1bd415d82cf18c63b6c3f347fd8086314c1598c5b15a62b540228c6d096e034c2aa8c79019e31343fe8c730c7a201481d829d01ba30d23fec04318a6033c6268ad315aa011463684b70aaa31e415c86211f9e120c63587fd186912de0218c53008a31b40248ad515a60ae415984b7008a31b470e8c5b0086314c56a8f3100e60f0c1e28f4118e622c40678775207b173c2a048b198f231ac6268547116122f606480dc916318f429b88b08ffb0a7429b87fc8fcf010c629804518da15540de8c790c7a22f419d87e6896f12dc310503b8202040c61a829d18b515760ec81e70ab940e614a820305e140de2a481e30a81256622c845312b140d62ea822ea00704247274d8d8c4a400a6adcc0d1ab608346c65033818210120d5c1e1035540c67ac867c8edf14ac3b742858be6143c142502f9eba39ec80b419d839e06727a4c5df0a5615ac7a4502d8be61a52815c77f0e96))) (q (ReplayFast.packedGroup 6 0xe7a760c26f1d813ef62ea90351f7a08b285fc021004a045a80dd01b0bfd42f618f81ef04da38cc370cf270dc21e0a7accf591ce942967fe8ed11f05402e1468305201542860f390a0a10f0efc8434baf80ba2eba781c0451e053d2631c8f489e63013479847518b761d42846c3bd21493d762dc8f5c9fcb16e47f2407b82aa01ea823c2ff208d41f6746907ca0b718bc8464231818e08c27f6c3d11fd91e1e2cc8786a07f02d481f40b18162416a5ffc0bd17fd42ae1e290aaa1770f74845506f820241ba7ddc1e31f7514fe1e5853e9b1b16dc6c64b3f8b322cfa3b7c5e50edd1d9e31a87668ea703bc3a946b18c6a1ac23a2c1d90e893bce05e8ef2809f00fc02750b986aa0ae27aac3bf1ea939861df8e609caf00e472b50b78bee027c133470585fa09bc38250b5869238aa657c12f195d1c1619a8705209516462c685911f813b8e28686b689a3079477144cd83ce162a02ac4cd00aa1342859c3c1084e0e92051c159014542c6039806d050d42be05e80a51de63cca856c50b098142ae2aa83a0a153058405150a78bee110a852c1d501fe066a7a1c0bd1e85428e2d385b1089142867f38e390b151ba67a885808453165c2d382288d971ba43654e4383ce390a84fc085010616ca84ec08507c5426e2fa83570d21426605e8d0a9ebb09cc7ae90979cf6180a7f2c26f0bfd3ece298852f0c3612ec1e083a080f701ec0638fb284cb01b47f2425d84ca169c12e50958af63f4a849c5cb0cf1424674183730c420a54015508f8efe3c2c29e508d8c4640c2845c1fb010d296e52d8a8ea11306646a35087896a3d5225cc4b901d9135675c873109a93f361cf90610745036606c8fcc9c73173471c5085876e3ae2841c03507663ae2840c3c300e908c601780b901e205040208eb90d8e0382113c2270b3e08c283fc42b08dd41f61498620a0f70f141d1507987a2139a83bc1a3207a069a379c50920591b2637986c8a0eb01e4839c0ab01250ade15b8620a0e30f0c1cf506f81920594076506d85521882835c3cd09cd3f660228fd8a0d3004c00d8074a0cf004400c8074a0bb057482e506580d201b48024f4d81a63d32831c375071141862f7855aa0bf036408e505d8962272229fc53f0711416e20a905982a2024a3bac1d70ee9415e11e809080f7055403d505581a603b2829c15f1e8541461118280939304144e4504f88ea130a212c425086216ca826c3cd08e11c561d5837107220dfc3688714a0970bf419a8754a093188c3315047866e07c433f50458a123962821c435087616ca12bc24b04ae16ca820c15d139140fe106808aa07701bc03885550b113f261e285551e513eee1e58fc89e9b041425880ec9e8311d426d84929e071c5c75c800307213bce03f824b0149390e0608e4297ff093c0df802101490ed601a83b51d711d5e3ab8bbb024a2f025abcb5706d20d8c6034b5797fa0d7c5ff4b4196822d0c1b68b569407280c2b18a0496830da41b58b409ddf01f47414e5d815a3eea59fc5ab167d38be129824f05792ebe023805904ce0a1a570cae116422d5c14f8ade959702b45654b3f845e2c8c1164b078c360df42494a0f8a5a14bc5088a0f141b15ac50641c983922cfc5994aad975e2c1c0918aac825704ac2d585d31c5e08bc0ef822c9c5f174c0958e2e9cab00e41174e2f8b5614b429981a7045d2ebe09a812515452c8e29685331f792c76279838895c32c74570829915b52c7614d829d164507260e781c91639062e01a8033164900160c58004974f02cc05c8ab4974302f4129828696e72dcc556812f15c12dce0988135153d225e1e18896962b2c545c8851d17292c56292851f17412c26576852515d52bee36380e295af2b9c2528ad6955f01ac03482d4950b01c403982d494332e4c2fd8b4e942f2e9c0938b14917b038c78184ce8fdf158c50c42a5820222f2095c7ef0256225415249d18a5a14cc37e482b96be18f45cf42a5854a20aa44ac52d112a15942b58a7e912b14b42978a7d0ae22a12415ca1715a50a96095863b05491fbe3f7817f1055222e06786108fdf1fbc41583cd0ba62744557482f808a010457d427b86da09ea415c7ef025620ac03983cf078e20ba415c5d30fde2744095863b0c360a9441588950c7a2c24445848f155f13cc238488b8b56174c72a84f3155e222a584c8950c7a18ec30d882f1caa13cc2488fb5111520be31d861b091e124c3378fb5105d20ae095863b054a20ac5d14895912a285e3378bb2912b14845d4488b8a422d7a42bc61b0a5e14c425f84bd084e0e82417cbb3174a18f45b147ef82561fbc31d852f0a5a16044158bb28fdf04ac31d866f054a1fbc415c82b0a5a14bc0c38a170aca283a415c52d0a5e15ac2b8818714191fbe5d48523172d025e04b84448fcf18742978533037e0d4c15f42a58a5a14bc2c041e983d214942918b9e83d32e4c2908b90825704ac152866f111620bc44a882b10460a94337888b10561f9c417885703d2193c2448af516e62c243f78eef00e92dce2e9882f163216ac0f3822a963314b429981e3034d2c26296852f0b0a078c59a829d16c52bbe0f1822a83d3186c32481e90036016c06e849283d307a4324861b1cb920be2e9888b054a19bc3f385ab0c9a192c417807300ba01947784ad595b204bc551482f911620ac3f382a50cde14b429981a70c96) (q (ReplayFast.packedGroup 6 0x17a419d8684a39f05c403e8174812f119404b51bb9cae157c8dd855aa39b01b42604c5b98b605246794005808600128e5ce7b2321091629491770eb2091238cc633071e179438c4ec38c663b0a122c5df048947261e283a0a2ef195c8bb51c79b4614dc6a951c59512061c50d430386060cdc7ac47198aca1c621b0c5dd0c5e1dfc3be87770e961d0471085ff0c820d840da43418bd20d02122c571048902d610b80b50425409e31791751f5a409a735ce6b0d0523ee2b188faa387177434151c18ac61dba8d7d1af1e6946fe1aa8edaa37b114c8924ed186063de47689048a3770f140f1858a9f7318bc7dc9174a3731dfc3a58fe4a36f39ec7894a958ad6158c54a51b58be610fa8d9c43f23630f0c1d151af9cf64492683cc770292341a8d6c2c90c4e190272cc50f1cb146ae27d8eb58c6e3ad239cc4530b72149c39c8660a35318bc33e51a7813e0d440ba49d39c42454a4ddc9d3030e26ea8d2cfdf090e3fc208dc47502353f8e01080250239070e21f8443013e1452002c1c300091b4e36286d31fc5468e1e4803b008e02f426851a1864a3f426dfc3651b7d3d960ff8f64a33f1d2c37d516d8a5a45b288cc3172231434619d90d0932b19644ca511b8b56446a519c5b914653e162e18f848dfb064437e5091809a42428cec4c1017a05d28cdc08106e946662e59122a32f15c48c85195813e39028c9c5b7203315c481390192323177c22985fca31f0df42b08f44a31b07cc16c4eb38b763aca8c5c3730711462622c85bb0c0540a62ee85fc8dcb1b9413c48bd889a40a207ac0f5117944562e29114a30f16942044f8b9f1638c2813c625204d288e22984591445263622c898ca2ff19648bf51818bee46028c2c4c90a4d460e2b5876ea303027c1304221997e04d45e74219843208842d9517f8bee26528bec56b11e145ee2dc8660948b17742f38a44a2f30124023816c8edb1db43be4f5b87aa17f47ad841aa2ef07cc8b150f587aa43d28bac62f1d6945ce84f811ca2e3033c161516f9c6e06d28b6c52f0b022eca8b5c5b704da3e1436ec6dd1e4d45a614682a686830d0473a490f860e0c2c4875167851a18bc7e0c33d0bd207cc7e049278b7a16ec49351658b62098a8b1c5eb07aa1d3a8b0c6910d2617cc2894f238b4e08b22c9ce210e6e164a332cf230cc9457e0f982de94fb15c453e4ffd8d463b6a30ac28d0c2a3ff28aec5b70e992ffe0ec8bfe9327264c4c7515b832218827e1c2911f851be619b86f8932726a42278992a2b3411c36c4773859218bc3b951579c421b628aac6bf0121433e08090cea2a70cec8a351518d4219da0bbc35102ed453e893895aa29b24dc1358968a2970c044bb514986360c4c4d551478bd239d23b9c3110ee5330e65a866f1985451619d8948927323a45398507147513060ba817100fa029218cc31913560c4449c4319862a0c64487447b897a130423d83a0a2870cdc19a896c9d5b196c2fa8eaca283336c0978c2aa27f1434349513d86aa1a4288bd11705f144ee1fd85b2a2730d542868694920f09cc1378906a26f05b4345816ea26b0f6485c8d0b089144ce1ab82b88c1f427c307453b859214ea898c5ed0ab126562e9812b132944be13790e8a25b19bc6c4511f8bea447a895c74b0e7544a62e58548a24b09bc892512785921c1288fc50d223d44962f08602a24700ec01c85488a770c4429d51218bea447e1ab8694a23b0d54075850d02e91d9629587649a3b0db468e511b851e0d1c74081131df60444741511983de09ac10a511783f20cc217ac33105e944561ea874c9ecf07c41398f670246437a889c04b009a157a887c5b104551b5688787e0835f06bc36a86c6a1e7176c879463180e606fa2a8c5db0ad618c42a8511183fa064a887c5cf0a8944362b586310c81442e2e685449a430a3c6904e2b869238aa884c1f92169433614890cc9f2b0d447ca4f79866a07cc16e476b81d605ba377c08107c5183e06c811c8a7716f40cc85710ed614ec30786ee848b113c2fe41ad8dc61d2c12285ff035a3de2883c1ad216d44162f6855aa2071114880c59d0b6208ba87fc039044d43f635b858086a717d41a98694a1f70f9c3014a338b7616dc51950f985f638b210ac0890b92085287bccb9025e302a87ac5c90e990dd61ba83e29d67177c75950f38ad617fa878c311059235fa877c5f31d392a662b88a989a430d2417c85a71d39347e68f81231801300e690812318051dae2db876aa1db04c409a8bcca1d70c9475449738b2e16942004941928204cc4b950e98bc217fa716c3451c593a2e0118e8aa1cf04d45de4c15982a04cc09b8bc292e7049c64249419952048468b490992e624244a0439b809a0e6c01550898622422239fc5b70ac6407c39f8f849e97169c2d585b11e9525ce139826b12e543962b58a92a1c701240238174a1c30304144490984de242281bd0370b121502715ce2b0b4e1a5286fc5bd04294376201840700760f6a714c5431c52152286dc549206e068a755c5f71d5543660ff834b05f1435e3a78758a1ab3c2c3a5853b041617fa869c5610bfd43461379006a19f032407650cd83fa06dc0c94fe58bc23f9285fc5d508110bde85f82f6a1973ee40da50078bba16dc0da8571200d4326188826b218f07bc7934ecf8be23f4c0de85611d9d43160fc8e2aa187387c7e990c1878a) (ReplayFast.packedGroup 6 0x14cc15f87450c21026e04d8444813b02748f7852d02ca1a7c350812b13a219140c58a150a2a24940d9898a8317059434f812b23de14b4297818715062a244d6873f1275059604e852d0a5e0e342c08f3f0c920f3c449809d0a5e14b41c6858113a23cfc1e5818b078a0ea431d86490ac205948f78a83114a2a244d685b70bb62e9459a8b8f0e7e065c49d812b151e3f543bf874b0bfe09dc07e836509aa2dd425282b116010e360b291ef0a5a14bc0c38a8310d22a220d9c1991665059604e91ef0a2a2ecc505852d0a5e160479f8649079e224a04ec5ab0a5a1664297838d0b0215cc04e864f07a216140f1889b0456249459a8b55041a2afa04ec52f0a5a0e342c086430ae618ec2b091ef0a661a7c09591d9013a285450d883b106e24944c585b70bb606647c28b21163e2cbc38880ff04ea07443ae86f1077217f204ec69f013a19bc2b98b40813b0e34297852d0b02190c13089cb0aea186c34d838d0ae614bc29685810d3e166433c812b120202743ad86db1c6a190c8f7861d03ba0af41998165068a1ff40d98273118207a23fec2fb025624ec7b389d882cb05941c685730d3e04ac297852d0b022404321890903661ff20b2c38d0ae61a7c095852f0a5a1604480809d0eba1d1c32185610aea168430e853102ca161403281dd057a0b0477a835101d203ac4848e8320f606cc7df892882cb15d430e852f0a66019c03982db01d23a0c495816501324082495c07305b603ac1c683c5079e15cc297852d0b021a7c0958901013a1d743a386430ac216842d485ab088624a40d98b15121205a4131492994ce2a243b78a4884c314b4297806d04c123062b9838d0b5614b429783cf0b0a07747ee918102fa23020d9cb4d0a422d3a04ec52f0a5a160432185610aea47bc30d861d127a16dc495893f225e24a401d83cb092216140ee82c101923a0c4ab8a8912e246440d9809d149d255e49e85b70b5216642ed85fd0896101a49ec52d0a5e24f480e8a92927f16a42cc852f0b6e24ac4948401089617f430385db04e624fa495c5b712562a2449f845904e6181a495c5b70bb6407c2fe8459127524a651a901f125124061c6852d0a5e1604321861b091e47bc2968a150a5e0e342c0869f141604ac49288390c8615cc2b085750c3618741e584910b0a077416080c91d0624043ae87111f0a262a480c52f1436176c2968a150b6e17fc8c8826d13da255c04e81b28d373aec24746178a5e14c48e445738a5e14b41c6858103ce3b8403683d10512193c095869e871b47bc480838d0d411456296852f142a158c50d438da3f21a6c328863b0c3a185c29784e309b63cc454d8a9716c22ccc5c68033039a145457a8b51008a2d84297857301f602dc50d838d13e5145654d8a9723f22ccc34d8515124a06644c54515a3de1a6c328861d09b6185c29784e31e622a6c54b892b0b4216a44cb846f089215cc14481d91dea14524cbc0c10ae524ae5688b8d0b4216a42978443172e104c52789ed12561cfc4cb4af59c5e0a0254dc52d142a061c5414a97a3de14bc2b191c4920314bc3268bb3120215c42b18a9a920314b429790e5152d23fe2fd8b548d3704ac8fa852f02561a6c8f78bb323f247dc4808af50aea2d8c075817911fd2d8e064803716c6433c1b18b7520de056c7974af58c3a14bc29982bf0c221d1463649018a5a14bc5d98b3516c62bd414e8900a3f347bc2968533164606a409591f50d3631b48fbc69b0a5a14bc50a8a1b0ac645b28fac69f0c9938be30e8e2ea3e714b4299821f03be069250cca19175147c633c869ea3df287c0c38a8ca3db0f242484eef9562048c58540d181a23bba8f5c64f22d70f442c249b58a5a14bc130c06b0b0906ce2d085ab036609824d9c3cd08dd26c60f7916a920326d44d88565136523fe48088ff0ad623f28f4c127026e2f828f3ccc7195a08fc61a51e5826604dc5e74ee5879a3b928f1c6c701c9478619d826f1b35477e4a8826d12394776705851f1c2d47360ed911b2045445e6d78d69041a3092792d11705e53ac61a38eb101d60a1488f8ee30a1a44fc32391cd08f5274e1988e2c83b70d1c031803700763c9475881db1e820b523b6c5cf0af6150a3b4c26b04e61f92391c9d30ed1107e3b68668811b1d6c39185df1d66107c134808c9c03106470051a9984a34cc0948cd4a093179c8d44fff8bda444a1b0c3c3079a10fa1aeceab0c7246521adc6230b72177431783611ffe0d6c1ae901a9fff0d8431185b90bba18bc0da90cb0f1a0d9c7ff43618b72188c1b09048982717c40de90c11329300619091da97d72fac60982af1801296652c84fb14d9467e024804d098542061488620943b0134840421394de061c50e40b58f1238d43c586ed0f1a1b7c78585c303e20a34182900b0c5a06647c28213054602d415383370a7a0edc0e980f88d57412c35590c88c1317a4304515d857a056c16051478c6e451a603c12f180d18e61e083a28aa718e42a94fbf87c2026c22447859f86188237bc52922b9163e1aa913e8053430c70f802906e6436a1fcc78505bd0fd61fc858f07e9182e825919f225d161e297852d0b0d182637b86090c163efa304ce750c121bda8edc5b90cc543062af855b06ee43028ecc1e30349475e14a820305f117960998ca48aa717942a951d58c6e40c28e9c1dd058547467108e768d0b)))) (q (q (ReplayFast.packedGroup 6 0x65c0e481e9000600f407e803100ae1ca43998735025e040e07e80550db613a42978ab51566118c20985fb153a2aa405e81e50512230414384cf112a081c0958aa704660e3c0ce85790aea2a1a068c033005e15da01ec925056620ba001c0fd00aa1b6c01d852d072a0e9c08184610e4e1ca439784d7007a000c2468ae70062048402b8b0d007e20bc0688ac680071c2c7ec80030726159444341038932015436d8b87093e12945ca8afd020641045878121091a2baa1d3c0550db62e9a1cac0fd099e1cb438983a7017202dc4808b8716920e54460869a874f133c39889291e062e1a0f4c05501361b6c296852f0a6239841df8e1d081a0e2424c848d07ca0e9c5d381e8874f026c02a848d0db614945848397825e2ad20f4c0fd12522ad40978aea8393026c0e48abc832f065c55e81971556065c3288ab70136015436d863d14de149455a41978136065c0e4c055025e12345794197813601540cb812f091a2b7a0cbc1970ca2015404d812f0a721234576419780aa026c36d8181025e2c220c0c055091a026e30d84910392148409b8123162639340cb81c9030206140bd861b00aa1244297802f026e048c5cf8ba916be2c4c1de863d03aa026c566803f00f2423402b86bd0e6641cc269840d1cc20a9436641c98c3612441d3802f016604dc0918b9f162603f404d8e4d159a2d7c01f819717520ef431e81d51dd5065e09b861b00aa07241e3849102462c4c04d8acd00f239345af80b30a5a14c41c483e5072e07a458c8b4f0ace2cf40cb8b31047a0834372903e874f186c02a81c9078e124455c8127154639341d38c5300de393a1d3caab156e2af4328853883d30f1c296852f189907260e48b9f026e2ada0e4c56f0172015429685310b3216a42038389077e0ea4038863903d203f40e484cf0e620e9c3ca8137024e393c551479595722e240178123008a2c4c75c8e4d03aa2d7a1d3c0550a5a14c42cc85a9080e0e241e58ad2839315bc02a852d0a6216642d4840707120efc1e583a900e601c431c8ad3074e07540e78577039204dc5af41c993a2072459384a505662bda2bbcaa513a22aaa1d3c5770a5a14cc1d381a7121115de0228576874f03f405c81e91d721cc426b863b074e3ed441543a781360e9c2bbcb89026e2aca1d3c49903d2129424f83a720822a8409b8afe874f16a42d08443159e0e9c51d456f972604dc55a403d807a14b42bb85650ade1e5402b4577807a14b429788ab0f2e15dc02b482b91fe049c41549298772118477484ce8d971b2c13c4521956e148455c4925808a010c59b46cd8d9a2e22484c033005e2a92480c0b9159523fe5888b170c7a2c1244dc66f0d4503d606380f49077103427e89388ffb293441d8a4a8d9b2e7c2528afe8c73186c296853123da0e222b9cbb311fe2e6a29eca3b09de28fa29cc63d14dd0f3e51c8a5c874f2e542098b8a872f14b42978ee0839719bc27a41a580d211ba0c5c22b066102c6084906a80ab15cc57280b116fe062c2448b7d034a061c0bd852516f62e145588123161639345ac81cb00aa1a7a0e5c52d0a5e18ec31e85811705015602a81cb0ca20f3c13088d30a1e11ba0e5c52d0a5e084c2c08a7b14ee158c5c141a5831602c4296852f14d229ac53886290b7e3d8c3bf8f0b0a72158c536418b81622dfc558813511362d9a080c4ed09de28b2058c137156101565588055026e2dfa02ac57315ca122402a8b810a3a2df204dc0470ff901560588b7d01362e042b98ae5006e186c2968533074e126425e919f1f6612ec08080c908560e5c7418ac5007e015409584f3156200bc055853d034a419c59280c1136a03f45a28b830396062c029453d956202ac017803f00d6070407e805303161b345c140558162186c5c0809b074e12ec7d9842b158a467c2b98ae5006e12f40648e8300ee103424c8b7d156202ac02a86bd20b1015639780550c761a8c5c243a796fa13a429684a316f2127c52f83a714ca14f44978639032a15d231cc52d14be16fc314852f14c216ac2cc822f05f619a43bf8f0b0a72158c531453d8a5a297c2df86291ef61dfc785853d0332266a1d3c12b09e60e9c55844a38a5e14c431c43a7925e022451440b18ae61224572409b9dde128c5bd8b810ae62b9401b80cb09122df407e809b074e1cb435d86c3120201240688e83158a01dc058490196fa03f45c0890101ca2be2251cb7b170215cc572851b09122df21d3cb7b170215cc57283b9099e128c04d80c915f1026e5c0857315ca00dc2d085a90a5e14c424c84a3093e2be45bc8049219e0e9c04d8e82920315cc5728037029a054457c8ac500920342460c1d9049e3a32452c22b064d226e3378b849127094c8294573825e2ac2251c4990a5e14c425184a716fa46c45bc418b875215cc1d8818b16f1223e079807a90d327dc0cc891c907715942b18212906f17fc73d91da8a2b145402585a10b560d2c77385158c3a14523fec0370a6614c403e80cb0055107e0938121083d1d160978aa48e232a0c2b18a8c8de31bc41de83bb17211bc67d88ba28db714b4298888e8d372e5c2a68b3a8aeb16fc314908f1ec515ce1db83bd16f9145615890d889ab0794870438d97662e1429b8b34856304440898e8284ef04bc0918ad883673e14388877d1c65065e0e681d1163d062e297853109660e8a0b2c61d0a5e) (q (ReplayFast.packedGroup 6 0x23401c878d0f121d2c3528e330ffe178c18687fb0a8e158440090170fd90c362e386291e2643e418641b38b8e0824032806300c2019c0bb808d212a3f4c2b081b30f1a1e243528e3310021fec2ee862921aa3c4a0d9c5050366200475a87f48a0b22b475a886a89af18e426b88410a0a00ec10480371e8221940c3881e8a0b21cc04686370b820194031806100ce05dc34d867d0f1a1d2c43f84590bfa15842b185048d3702342ee887e8c734664031806100ca019c43d4631807200ec45685490b9e1f2a2bbc6291e6d15d642f84fb10e5159e12682c0861b38cc331830d0fd5159619b900a8a531fec2b888008a3722cc2b888b884e335b470d420980ca019c10485350b1614a4138884304122204312808d0c5e018c03080370076019403381771fa621242b28ec70f161d0431f8ec3098a3c7441f45059fa621f2138c873011a2204104806300c20194033817704e221fa13ac1ff1f360a3c75181bd216e1dea138c5c10bba15c422c8ffb22e908262b38529011a19ec32a8061007200ec033827114de22bc42691990a921a642da85cf042611c410487cc84e3159c294808d0cf6018401680390076019c317851b0f26222442191990a921a6444f85070b3a173c44c84710c4613a43e385dd1cfa3dec134827104ea1df43bb91170e82388422784570c7e19048ba885501fe014c27b85051d561eaa28dc08d0c5e159c294867b00c200e401d806710f246642a486990a0e16d42e7847109d215d442787bf1096188c7bd85dd1cfa1df43bb82690e82388488b863f0a3645d22bac655007200ec2ba8577117208262ee8459184a35a46fb8b990bfa0fa410490d68aef18bc01b803b0c463dd43be87410c7e3b0c262849308ea217a2bac7cf0f963dd42ee84592055159e01c803b0ac2151c45788ad0ad63f4c4544529811a19ec294869d0acd15be7e988b68acf159c44080391c7221fc2b888788acf00e403280671c72162c01b855599be04bc617452980c600dc01d80670a5114e6164901a8a0f018c01b803b00ce141a294c4f30a0f125c8028494811b023444144d780c200ec03384f30ba2100c20ac4150811118e2948ef8841f083c6a7408d89ae02348998506811b0234440885110e6155429c846308ea00dc01d8063011a019c273849709d2188c26b80390ace151c2a485610b6a19848e5887e88c7155429c808d09ae018c01b803b00ce124c24a84c509ce13a488f87b30f4a1eac31184630e721ec22b3c7a7224213dc88f856710b221ac26487391159159e4288f630efe1d2c2df919710fd15568cc808d09ae1e9c439888110a221e488f885f099218cc8c9887e8a73023426b8063006e00ec03387b5113e217445d911f09ce21c424b84c90c6613e427488b9007200ec22991930a4e22cc39d85470a921d2c2b085b5232102362fa852106ae426c89991210d2e208c0468187113d023629c887310a221fc2ef8453011a167c0fa91230f8a21e43148f5c811b21fc27b87f708a6177c01c862b1faa3d743bf86a50f8a1d2c0468603108209a423045398b6a16fc2dc91231159148626b85078f42061c3d544ff8b72199a26bc17909a705ec41444cf8c3e1252231c4ff0f4d11862ea822a882b0f6423743a99782048c64443979026466440c41ed8b7e171c3e44177872e01d4231839700ea0ea4230817703d90f1e04f85f706a2098c12e85b1037a0d720f6c09f002e13dc0f681bd07460d7422083d908e10f06294874f0db23c9a0f6c09f06a2005c01c84f706a642dc12e81ed0b6207d40ff826906ba3aac06a8fd32142158484a87f7082a0f041e387c2882b3edc43541778752118404f839700ea13dc8339069082a05da230c39700ea11841cb807508c713dc1a9888288c321cc27e8850882b076c08e43c78fa213ec3e343c19f0a0c1436e43a9872e01d427b835311061e9c2808872872f13dc1a9839711090e9e02580490c3e0b121cbc397074e214c2818860874f0134025804909ee130c30f82c506a21ea42838852872f01340258047009213dc2fb90a304ce0d4482787a90a0a21820f4c1dd078a15542c241898d9606220e7c3bf231501fe0528023004201fc0408e5b0c620e820e4c111052e43620d7c3c120fd0676127904317fe155c8574197847a09e20c5c6590cba0caa0c0c4830c41040e0818df3082637b2081c419082a37aa07ec61b097e0f0442b40e1960e000a068caa302422a7a04dc371072101560d780e080070154001848709161eb2001c05500060f2c297852d1dc2015404d8003079614b4298848d163a16ac2cc8b7318a6078c0c540038302000c0e481cf032e074c0688b7323e61d1456d40d193a22c7a01ec0bd1125000e02a809b091a000c55b8003025e2bb2001c0030a4a015404d86db072e000c02a809b0db612345844003832e015404d86db0de207a401e80fd058e14b4298800307ca0e242468071074e0344029849902062b9c54f8ad7093e2bc48208276820700f407e82c701a2014c038812109322b540978ab3094a127c55090411575000e02a809b0db62e9c04d80550db61bc40cb81c903d2000c01e80fd058e0674068810300ae1ca409183a9091a2b9a1d4c6db091a10345758ad908c6104c20885fb15862bc456e8395817a42a2081c03d01fa0b1c06880570e521ccc39a8102833b026c02a86db0de2) (ReplayFast.packedGroup 6 0xc44137833b005a01840328287038604f401b84d707820fa41cb44d788c20c44137833b005a01840328287038600dc3f583e987d232b45fd91e102520b9468d43e9806e19bc60a82e512810f0618885bd08c207bc137833b005a01840328287038617a432a803900762b8c86481990782471c36c8be31a920f4c337866d1c420fa42048d4d108614648e14311805a018403282870386466423085e90caa00e401d88ad09ae205474488010f960c440f785c315c606643b491c717c635246a383c10cde19b41f483d30812212a26bc4d708c200dc01d880105fa14d431b856e89af22042ff85c10bfe135c440802d00c2019414381c308c200e474487cb0ee620022ffc4d7110200b40308065050e070c8cc8461027a00e486885ff072e3a243e487730ff517fe26b8461110243440e19199224e1fea26bc8810c5e18243c6874b005a018403282870386466423085e9007220c441685b70ae217fc13687bd21fe3a243f684d705f614d2304c46122a6208a2e3c5b7067617a47608e791d2d17063178461102a20042acc3070a69070e0e1802d00c200e403285c1050e15646a945c1827a22e42e08460838704f445c84610386170613788348387156409e88b908c200b40308037007200ec0328835050e0cec656880703860a7c14e87cf06de023438388b30e9616dc8e381768b6b04a468d41c38ab204f445c84610bd2195401680610076019410381ef0b7a066414188b31b462fec5a985b503861d6c42783e91c4d16d601c803b2246151c2da90d28aef0fbc6ce4575853e0a745fe45598cf61a7a29ac28d1f81141623081ef0bd21fc44068f27067a19fc36c44eb8cde141a26bc461027a205c40583970fd618bc31282c90e4619021a0c18710210cfe3de81870f8d0c3601c803b22150b662ea85b9007200ec113910104d2102420284e90896425c8bd4237805a018401c80650baa07e40edc287045506d619e84d6827b0b640168037007608dc09e87771c420c343eb8843235620fc7a0884d0c5e06d41a0833d0f46076c406430d90e60c3431482d90b72118419f880f061e1de2230c02d0fb90cfe09e87771c420b648d5885f007201940338e39007600dc7a0858b061a197c33d8699071a408a186c0391c7221e209ec237027a13a416c803922f63d8c31587f11c721fea11bc87308c208dc3bf833f1e6d08de030806705b20f94238887308b2197c33d84610d32309401d8df707d200e46b48b990bba04f4274830d0b721954016874b0e9a17f430185610a6e151c45787e1046e06d2230c87305b2177409e84e9061a46ac22c85b9005a00dc01d8f410fb61fd431591af103d0c3622c85b9005a00e401d878d0f121d2c35285fd0c0615dc333856104d20bec2a390ff0fc209b43e4413d8a0e04f401b803b092e131416c8f410aea0c343c786a709d621ca09ec841006e00ec09e85751e82141a09ec03b0806112c16c85b9006e141c7a084612052158409e446185b21d64710830d9d6a217a09ec03b006e018416c8067080611bc1ec84090b2e00e471c830d10f2158c43e85591c962fa46b5813d19310c3616c865f0cf6018443c85630a6e21f42ac8e4b00761a7c6fe42d9900218ac01687e50bd2118444c8f370eee388439b82d9102a141443786370619141601687e5006e00ec7a091cd04261ec4317834088c3118401b80390076212c40087cb1c72175445685bf0a6a14143178637042615be7a0886e8a6b00b43f2833b10611416315802d0fca17a48528f59102a0bec0fc8e5489af07cc3044461805a00e43f2884b100220c40f78e39062a38cc13586e111590cfe311862b10050c3627d867c85b30cf47c1427181d60b0a104c7cf23321f220e1c039007617342a441b39c461a0a0bbc5dd0bfd02d60c387f8811b00e401d8f68805b082404680370076135c7a081b310e218dc186878d0e9600b405a889f02ee1f3c0fa88b90bba16dc0e185610ac615ba0e1c0390bfa17fc22c826908c2213a0bbc207066102d60d9808d0076082401b8f4110e218dc186878d0e9600e445988b90a8e15242ee85610b6a173c2ff87cf04e620d2016c1b3011a00ec10480371e8221c431b830d0f1238d43c687490386201c3cc806500c6018403381770c7600b401c8e2d10320a3413887cf03e202d445982d90a8e15242bd8333067e15842cf88b70f6a1dbc3b3910710b90c36032806300c2019c0bb808d0cfa177445c4271811a00ec10480371e8221c431b803903ea40d487f8e551172213c13485b50bba19f43c6874b0c06116444f41c3900e0bec716881905fa20d20d9c1c30076082401b8f41036618c42dc830d04e20bec716876303ea39542e78979105909c6331862b0fed070e0d98209007600dc7a0806500c601840338177002616fc1868f631e2613a417d8497092a38b430f8505002e019c1d182fb0a6a023433d8061007200ec032876303ea40d48808e550b0a1a7c23885970386144413845059fa6387c0de864905820af41a88ff2861b0194031806100ce05dc046877f0eee1d2c7108ec7061a14142ee8eb523861f0c19981f51d9d141600b90c300ca018c030806702ee023443786370d0220c4199833704ea2052186c505011906ce104803b006e3d04032806300c2019c0bb808d03660c34763850590da3ad445a430d8076082401b8f410366))) (q (ReplayFast.packedGroup 6 0x37cc6118cd3041a359a081c02d03de1f9422785df02761fa42e280b50c560184033801307ca11ac00880a5006e005400b8039007601940df83a10fc6040c12082350832308c6698d671aee0fc41414235805a07bc3f2844f0bbe04ec3f485c5016a18ac030806700260f942358011014a00dc01c8c4b186608d46288283853e19a42a6902a848304ec01687e90b8a18ac01b8039183a33346b2820d87e20a7c334877f0e9602342fe85370fc1082601681ef0fca113c030806700260f9423581b3002e3d7c1d082091c02383a104c02d0022018400980a518e107be104833900c200b403283150506019c00983e508d6004405280b503de09b4120820d067e2ee20f7c5c903de01840168065062a0a0c2f583d500ce004c1f2846b016a04ec01b80391696329c6a58b4705420a7c71390f50eb61dfc30186631171082618a813b0f9608243e74339889e0ce219fc03700722f1c5f38bf3053a08fc11e8bea8673113444c4315862a21fa120c13b1172171405a862b0ca617ac030806700260f9423581b3002200b4052803900762ca46b18c4b17ce023c1f887b11e6a1dfc3bb911522ee090440a834f1ac10c56030806700260f9423581b3002200b4052813b0072113c104831516522cb4625808f0f6a0ce41aa8d60867316ec11f82411d66458c3ac4315862a04ec0168061006e0194143883504de329a18ac0b5027600b40308065053a0c54143883504de360218ac315027600b4031806100ca0a1c41a82d504de02346d788b30c8a14dc6d64315827600b4030803b00ca0a1c41a826f1b39082622785bb00c2019c00983e508d602d401b80390076194c31582090cc6198411c83f11ac60a7c6644239806e00e45e3829f17cd08d601d8c6707e22ee2104c44f0b7617ac1ea806100ce004c1f2846b0366004401680a5016a0054032877f0eee1c943a586030bfa1584104841d15920e2c8b19131046a06fc6284209889e16ec01b8039047e08e411e916316722dc45748b29055e0a745ad41db84da431a009c1b3005a004c3ee41c386920caa009c013038609bc85c84d30f41070e0e188308027208c85c801302761ed40be889e802717cc05a802d002a019418a81c30b723f543bf87830e961aa40ed836f058e42e4104817d0fbe42947f28013102108267ea877f0e9616e4016801500ca1e6c8528fe50f3e004e2b0813d002644c40df41db86660ae40c3802d0fbe0ce43d541c3913242e40be87b0816b02d440481c32172200401687d30fda09bc0308065050e178409d88070b72194c05a8809006e004400b803b00ce02943f987f908de114c8928c551b5e2d1c3ad86a31e821fd41cf84f91b4a36ac20b868b1c4e09046c941c3867e1e720d6c32b21fd004e031801306923a7414784b9057d04f61a48f0c827704f409d87ec827b06b4030806703b6070c33a85d108e200b403285d3050604ec8cc80390faa20b441887bd10360664136813c835b01840ed802d00ca070c33a85d305061f7c44c81ad0f8d04ee016806100ca0a1c016813b0ed2070c0ed80391b222fec1088d528277076c01c82270f96076c01c8227005a1ee40e1803704de3644656813b17f5070e0ed81b32332197c016806300c200e403280670d2e162c14382d5044e070c1cb87cd04121ee43dd87cb059209bc2b88d84872f46640d9869703b600e4016806100ca0a1c11381c30ed20e5c457908910050e5e0ed806503661a5c03391990b1600b403082870072089c0e18769072e018c16a90f10a510e5e01c8d5117f208446c741c380ca019c2c5802d0faa20b43f687bd106620c42b881c2862304bc0908bd283b70c4433883e703660e5c19381db07821a420edc02d00c200e403285a703b50c46188850687d319cc2e9832687cf0c4427542458b6e09121e0c3550a410e5e18884eb00ca018c18882d5036600b400a8f91051e0d242f69020862306cc34b8311072e17b47c84397862206cc1a4801500ca00b40df839703661a5c8cc865900ce1a4c34885850b42192c7a6828f05890e5e0d9869723320194033834f1db61a442c285970b42192c339834188fe38ea188c1b30d2e00b4030803900ca14841aa8310867f05ec3fc43118d220a1c2cb85a71149070e016806100720194103826d03320a0c6a841b3816a228c0c388388207040c6338c69082231920d6d19900c200e401d806704da22243fc819917c6352478d847110860fb46a5413d88b2352a05ac82300c201940e1919900c6019c05a8187111902d623080b503e60cec2f4802d00c20194143813d0072070c2e9822b0b4e0c4413785c70b6e06cc3c68789035a38d482587fe83671184188802d00c2019414380b503e60cec2f4813d21fe0bec33f87590b6e44bc2b09125202a171c8a991c30c6e103c28f885511223e24432413d88c202d4188833b027a06cc10487bb0b6e412c37d8ed70e961e443e391250a3e470a0d9c461016a07cc16b831104de070c8cc85e90b7a0bfc82390150db21d641e990df224a0f9c22581b30a0a211a0d9c03b0ba2101205ac02d00c2019414381c3007202d47448340816b0cfc18b831108c209bc016806100ca0a1c01c83c11a8e06cc0cc80b48367070c016806100ca0a1c230831104de0f0401b8ca30072351c19d8d89233217a409e83970ff6222414e81b3068e14043d743c188c2) (q (ReplayFast.packedGroup 6 0x17bc22145c58092012c16145c38096077403a459f82423372236c46d238508460c881a8841f267427d89988417356c107820b04222fda107c20f17d114a62cf81310a5117064b4844f12bd16be606812f1975140601689c513a900b601689c308a627021d5cd1b1a6617ec69f42df85be140447041978756065a1e7c3cf148229ca2cfcc0719690b760f9833d05b9153e310848f06fa000a24ec921030e24d2179c6330e8e1d043b2854f093a18fa14bc29702220bca294c13517850bfe2ee81f104e60cdc17f90470a5218343ac90fa8b0b3b6c8f5864c8aef01c47b64463851a118a2b7c4fb14e107f60de81fc8a9b0cdc73a8e371f3d145626d8a6e86cf082c1b38299121913c62f185dd12dd134651583e509e213421ccc52b071e1d42135c5df08a61452133c26704e609b44a6426793c609ac4ae42018a5a18820e2c4171d01015646b818711e100260e286d30d7a0244003800900a903960a580e483fb17bc2af8399013e0d44133820103fa11e401580e91f2914ee19e8ebe8a5307c42ee827322b2437a290d1cf08f1146e384907487eb022438f86df1f160fd228ac527225617f2283c26d21d114161c8837a89d716e47d391aa89a718ac26944d78ede3a1473f44d3806600c4184916889a30404538401180223b9225cc0110a290ac600882b0896b004450e44a780221e1223cc0111f8511ae008911a873700441cd446180221342223c011212110f60088e42883b0044778441780223d82208c0110f0d103e0088f2e87cf004478b43db80223b721e0c0111d310e5e00883da8723004423c402b802200aa03ac01100e90dbe1b783911b520fb46cf439187e215da1b7cbf517e60fac5f8434585ca0caa19fc26520990ce673591da837f17d42f681be863f00441e68ed8862b053c77f419d91820672002c03300090c363128718854f16bc1534103889e040a182c65d1ec90b7e33d883a85b3169486042cf8a66420215dc62b1801025e1ec8096841b17d4106409b8756026a13ac34504e908d623a8234855f0c2c7b342a78b3e3d2a0abc6270a7503be31790ca818b012c5d7400b82ae03bc06284a700162bea0a9c1531bce053c63b415382a6054463142a186c636e2141c32306360c844864243861e1992106c29106aa07f40db820d04cd090672f8180847311d426d8490846f165c2ce8442832f07143758196846b013402484db097d085e21e84370b6508361a981670589082641d88ec83df0504071400b8d7e1c5c049800b072107b625d84bf01d6145a0d9c2c31f020afa0d6c09f0bee0d2c7a34199879a3f9a0c7c3b3077637ba09dc5b70c66132480c41298bbe1d2c392844f1eb5040e1ea85df0835014e05d8052816b0b3c36480e4811f0c140f8828d033218b42e1877f0efa1ddc36f86ed0e6e085c153812905bd019e0de90b71825019665f812f1821018e0118027023901861b68dbe807317540fd822a805b116422789c6802f174c113822d031e069a00ac01100ea13440f3864c8027165c2d3822e802304ec01680610022005c01c806500ce02d400980a50366005414380630ac206b43f488b910ba213c41a830d020609bc459851b0f9e158c0cc86ab117622dc62488192262023c1cf8eb10f6906b600a81ad002620f4425881b005a1f5c2dc80b51faa1dfc3a5912508a6210a0d6c0630ac200b400980b5061a040c0f681ad0f961ee43de87c11faa1dfc3a591bd0f8d06b605a862b005a004c0d687e50fb21f542ef8f5d08a61f7a0d6c0b500c6158418681ad03de42f441641ef80c6158418680b5035a178431580131eba42f442c8453111106b608180630ac20c34016806100ca0a1c05a813b007220c4456876906624222031c015016a00e403181ad109620c408187cb15c638e445641ad80c6005405a813b0bc206b441a881b0c5616e408187bd063e09b441b41ad80c6005405a813b0072023442781030f9e2b8c71c88b2820700b40308065050e04ec11b81ac811b46e47ea4063805a005400980b502761fa43f287d90fae1f5431585df205e1ee411b832b05b100ee62b8d99048635ba01bcc791bd2090c6be40158026005440e8013005a00543ec885b0bc204ec42e85c5016a3f54137877f0e96180c22c8854802b07bc01687e50bbe02d409d87e90c56113c00a87b91eba1f5200ac02d03de1f9422785df02761fa42e283d500c2019c00983e508d606cc05a80150072019408184f7006e08e43bf87250e96106c2fe838b0ac208d489881bf0fc615346a04037836602d401b8039007601940338d6319920a746e08209041a018c76d808d0b09018e0318065088d08360d9803b016a00e46b1803719920a746e080030cb6004c00b80671bea08348989105073e0aac25a420d805a005400b803b00ca019c0df83a10fc635d42a68dea841300ec3458df6820700b40f787e5089e0184033801307ca11ac0d980b500c600dc01c803b00ca082408186b7041a358c664829d1b820b5432282af2209083610681b302061adc01681ef0fca113c2ef813b0fd21714030806700260f942358011014a02d401c82390efe1d2c2fe8561046a441462582bb06aa33a40ab879a8473171431586630cc20fc411c4235805a00e401d85610a6e1b52106c02d03de1f9422785df02761fa42e280b50c560184033801307ca11ac01b80390076) (ReplayFast.packedGroup 6 0xd4c05381430156181c2b580548c0f181c384836511a903b608284e7150a00943f180ec8fef1acc3facf9d2162139a3f9c10509ce3af4858912101d90a76351829d022b174c09591a10cb61a2484f80d906aa045214ec6a30fe609948d0835309820462002c29d00091fce08289c909ce18e41a9802521621f8a3f8d12109810e263f4806307111fbe1aa811886ef196c882913106ee396a3f6c79d0bf61fae1b683651b751fa62ea84068fcb1d7c3f08cd88fc740447668f0e8fc304cc09b8bcc8fbf17ec5ef47dd8c5218ac4d747d386da0d8c6cb4375a13a0dd43e947db8f5e43f23eccd471afe0a7465147d786921c823eac59d221d065e0cb8c328fa711dc24a45379ab2374c29b8dca8fa325f422989808f9b16e42db8a128f7b0d4c1aa81b287530ea45374639820a2a1407584e68a0b141401542678ae215ac53a425d8c8641e201ac7bd1b760d7c6db4033806a00cc4108d5506c6357a01dc25d00761d143e6403b84ba18e422e803b04ce1c1a012c10520f2139c03983c90eea41dc0128ff90f9f064415e47cd9b5a364c6c087cb86c61e723e0c6430f810a6665381211a29010e14c8043196e0a746ac429980860a6c14c8c968f932a5454c8a908ef714bc57087b116562da45ae877b172d011631591da8087355c658829f1b6d00fe0228043007e313a3e3c21f0f8b3d5c31047c3843e0a023e0c3d11d6d00c67a283d10b1100be0188035005e2f123dfd037033e12547ff83908a6741dc7e5853282fb1e74302817d0e651ef61b183691b8d1eee25782651c951ee619f850908cd1ed605988de8f6744dc0a187328f63264c229898c8f5f0f442c586e900de0eb23cec79d141a28423d5cfdd21c11e962c187a4848b1c2412247a9874646d23d3c3cd092a419420a47a584ca3b2427347098f4a383428c8e0884cf256413782668d97230c13688be86df100c1b7876313be263c4e1914f14dd05063658141028e3412365cce7029a34ea2f5c6cb0bd61c242fd87948f4b147c2918e148f430f3420a479988820f0c3cc45e58f4217923d1c5490b2e1a523d0c7a10bf633040998de08f4333140998de28bcb17946ca476788a611644ed47338e6623e42b588f6875b0f0c783418f875a063a399c57111f5052639987670292054467e424594de237c46788c911c60914477479f86aa05d23cec5710fdd1c263848c468f2b1e540a0814719f91dd63ba903d019d1e6e469826f118e113c462477980821de22c4c5890b02078c89447998be611143cbc44107be0e8a3cacd31029a33923c9cfcd08820f8a3abc0b70ead1e1e02e847884af095c14047858de61adc3c2476581ee1d923c2ce6109851e0e32d83bb85c218820a5c3bb0295084610881a90a6714cc31043bb87660eec6d0437786ee0e7a3bdc3690532260c2b189848ef3010c01f8c3884630eec11847519646077c8ad90768097012c0ec80748e9f31640a48cf0862b0c54631814919f112ee25d84be8c731d3c302c75114dd17ae302868b0c71053e02385ea829736b41db8d9c828b190c3514143828605140a7814b186d117e64383631915116e15c869e88ab117c22d8455144102ce22c845311b902b605980b9015a2ee23b4cd8106c6364a06dc391092a036c33447298d961ca23b3c13318dd1d9607d80f118f91d8e3b18db30a3e36a23b1c5230a3236aa31cc6cb0c7103b632d80ed0e4e398a3abc0ad017231523a8c56b14f91d3e1d4857114451d3605980ad176d181e65581211a3118160a186388b1b181c2c686048e8f16e431188368e8b477c139826f12090f2e1e58373039e15ec1d04415882a11c239ac59b0b5a101a399cc81029230ca398c26906d63cb2397c5f122251cb6504826b13d51ca6618814918f5170622789e688bb25642e0895a84cf099c48c844f1235099e1368267089e253a22bc45708ba277a393c65b01a63fe2391c6470d451c1e48387068e333d541cf837909291c5e89080a48e1f011c052911107211c2e684814918f11c260a881491a091c1e48f826d12a51bc63d686a30d3e194427282390dd7196c82a46e599a2146466946e186e600aa107c20f13491b761e184b3020a139a30cc619057d1b6e84191e28db316642d484048dab0ffc2bb44bb82ba12ea11ec23d026a1d5a1d4c21308b2114c512423d9e220ea20a2cce30292310a0a1c1450286050461d4009847a0022369c4ad056d1b360918121179d1b2e0a18141028e30f2364c8e302f2279a318c6311a791aae3558179030e2332355c8cb02f626020cbcccd1992065c64f44199a5634340cb8d2c8017106400546a98d521aac61583eb18351aae1f683ef1bf51aa66fb8c2507e2382a34dc37b08f11a0603581b286cf36bc6b48dc306ce375233fccb3186a32544478c828b6b16d45fd4669870600aa332c4b906090fce2dd874b0e3e0fcc8c785fc877307d429685cf0b650e4e2f88994815723640c38a6e8023011c008400b8156002a1b8c3710e161c3c7ed839281eb0ee407a46618b4616b4221465f8b521684221465580fa020c1314653849e42ba30ac6530c2918e6620814919c118c628f8d328c5b049c306c12119ad1826498893309f624b22ffc16d02e2027c28845eb817a01d22f4cc9502462f3a087c8e9021e273a2f1cdc50a4a370a2e4c4db08ea0a9479c811b097e142c30b45c787b2))))) (q (q (q (ReplayFast.packedGroup 6 0x174c14e4219829600c481680cf0d46045419f82190fea093412990610f310866186821887c30f8423c436d92821f942fd86070f2a234a10cc9410fca17ec68f875f06da1b944fa40cf8f5a00c42f98697019e3a4c195821c83330db45fe40cf89ca138c32187ad029600c42f9865b08be086437481990eb6073c2678f3120c20764067814f22051d6e8da84412202077c0a746e98cb6089c12782a7039e133c79880cf20c10a9e2f982a6843317cc34a84e509c6190c32d903d1fde06841c28fcf0dd2066410c814f07c20ad43c946e98cb6190c81e8fcf070a17cc34a84e3049e0ad47e682a688bf052c34b80310be61d6a153cff72369052e0a580310a1e1a2c32d86a30256174c7a6830d02e20a9c1ec87e90e3610241e687bb070e139c374913100de06ca186c10b150a139a153c14b0062143c351865b02563d348d081190ba619e434582a707a241e43ed805b0e1e0c3410d82170286234c08c81870ebe043c22f430d82560c32387c5d30cf204ac2f9865b1f7605041f087be854f052c018850f0d46196c0958f4d234204642e986790d1617cc15387f5043e086c4ca8e73042e10cc0a191310e661f92153c14b067e00c428786a30cb604ac7a685d304ca1a2c38791710faa08ac8bf81fb03ee0a9c02681cf07221252387c0310cb604ac2e9867902961a2c2f9870f0a86016c0cf81411cc60f0238ccf390cbf225c32f414b80621c64245814b0de30f6485f414b8de200c438c814b09ca138c32d81990f6a1f8c79c47b582e2077c44b814f0cbd1c660a587190d2e138c018850f0d1617cc32d821d0f5a088c10d85b307c20f6483184cf092a39243ee414b8cb61bc40a5821c8de31a5c272868b0cb61fec34b86470c8600c428786f08e3314b432d86ef09ca00c428790550d2e191c38c821c81030c1c19089be80ab268c1878974806300c43218055207a1204245821d0a5a1c2202ac0550cb602040a5808104391e6e01a804312fd052601a804313ee268c4ba830f0a6d0206040868b00621a5c272865b0ff600c43d6814909021c2634b86c99c760caa0a4c03101021a2c34b8647099e1c6482e87dc816702cc0a4414b8bca05c2040c03109ca020415280550c8e196c79c85ab0b32222c1154081810208720a4c7b5089e1b22040c79b0295002e20183e30fc202040a487090015181e30389408fc325042fd87e482971a5402a87e10489002e0a58dab194e31545f98da5001633ba3f0c7e100621a5c323832b019e04f23f0c6950b2e169c11580558062190c32d87f30906122c02a81df0a650156018869700aa1a2c3f987fd0fc600c43f984e50fc11ffe22c89e08ffb139432d87fb9e7218743fcce4f0fb91fce02a86870d1600c434b865b043a1eb427184b70446086c2d980c50fe63f3c83187f787b60caa3f9c4cf092a100c23b909d0fbb3c9419540558062139432180550fba1fcc241848b0cb61d423f9c7e10fc716642d5822e8fc3196c79c47dd843a015601884e50c8e196c02a82a502ca3ce202ac0550f3700c434486970eb73a7419545d981b20b948b940558062190c111821b00aa1762378c6f10e331f5c19545d98d2a17d47eb8fdf0bb209a434b86430e321c9e3f08cd9025e30a238cca331e2a1c642b185eb13ee180c3ad86a5133e3f540c38a808e33295c51e84f914d500c60188fd10d451c3e12e84e7079240f2377c52d02e1099e3e482670fba1f24133860509de1ce43fe45eb9446290c511844f145d17962cc85ab0459045e1a7811686ef0ddc607813918510dde09a81371bb1093e2ce8f72848b165c791421d843a04d409881391791087687b8133026e2f02018c65b0062042406e80cd02561a8a04cc9410fda1f9202acf5306ed00c63d6805504ca26cc343865b0d4646842e98031074a08747a98fff0e3244c47a88099048a3eec186421d80aa1a1c3d686a32342174c1d280310cb63fb41278f451ce63cac10e85b30a26466c89b424f80aa1a1c3d686a32342174c1d2803104ca26cc32d8099048a0f247e784e700de3f2c12791370a2509162e987ad0d0e196c201849508ee144c89b8245049f174c3ea822b132a07ec052409980aa1a8c8d085d30062087c28987f50d0e1eb41d282650d1644dc12780990bca468c16145e5899e1c3c24a43a58cb6183a018c1050dba417412e84e722620f2401883a50f3a1f921d2c7e506df061c302430d8b9e0a762a4822b1f9e0e140fd8478848b087437785b2844b0f0c1d24141843a0892076cfcf0805029e082872680ab1a8c095865b02e20d4c351812b0ba6099414e8055028203b418689b32342029c122821d0bca3d4c7ff8377083a3eec201836f0e121d7c39445e584ca04ac2e980ed061a029c4d9865b098a3fb42f28f451e56120483685eb12821c26469879b0c0f0db468f45e58d5617ac0be80ab0e12189c47386c91e9223c2122d1a10256174c13280ed061a1a244d9865b0faa08ac3f481fb03ee09147a98fff0e320e442af82b50c41091613280a713663fb473985eb02fa0912186c6890cb644dc1ab80a503f63cca0a0c0550d120a7435182651366174c095865b098a087c10d87f30fea16cc1ab824d04fa0b647148fed02fa050438480ab11ce1b24478830d11dd0156351812b0cb601540b8c1091e71015635186b71fda0a7413289b302561fdc07681710bca) (q (ReplayFast.packedGroup 6 0x4e4055402b804a0a6c2fd802a83230c0418d8317122d05fe30284ef0f91056e126813702662ef2021c36f0f3900ee3f386108017002c244865b02fe05c2015c1450042324a012c2270622048c5de4021825e2f7a005c0430016004c32d802109e640942e88265064e0a744d983c9080e139c02d83db01d9008602186a28017010c18680210d12002c0218073067e004c32d823d00561a8c10e802508fe121c33582f705da068c86d86211f0e1dea015c6a30d12196c1a78025843a2dcc015402180860c340ad86b70322002c021833f00261a8c010823d1392010c0ad81be80431e9435b865b00420094739877b043a11fc11e81591f8e00ea010c2650fe1002e0e587ad0086056c039833f0026196c35187a5061a0c9c33682db049e0bac34482e305c20b943c1834d0b663f3c23b907107c6002c01090db1f0d0bae3d68043049e06fe03986b7037d0b6e0218265067e004c3d286a30cda0c9c18687ad02b6196c1a786b703223484174811306ea3ab426080251f9e1e8c39386050fda1d8a14dc29b178e048c646429b824204bc5ec424d97ea04bc654415b80861a8c0ad85130cd619bc23f830d0d0e01cc11e905d05b6196c310828f0749056e10e8013064e010c35187ad0cb61a2c343866d02b6120471d415b8f5a133c24a84770a26056c8eb82f922f208141c8415b85d642742d9413d9e72029e2cc85a90801010e02184890916029c272865b01af3ce4048c5990b521022021c0130c86191c2728697014e3cac02180910662035c09e8fdd00220464031907122621e7c0ad8529049a03140a4c9f70ac627e209ec043014e024406b8119027a121c7f89010827b04647ef901081af010c0098697066238aa048c23d00861a5c0098d210659010e3218013014e191c34b868b0d0e0a7c09e8f2b0122035c3d58efd006a010c4c48983043a0a0c243853681af04f40488f2b0cb6035c14d821d090e05241ff83a516822b844bf429b83520844010905e81af40e40d480d70439063e1cb86690a09035e23f80d71f560bc206bc61d05de1e6c1ff913a812341743eb829b050208cc795839520ba0f9433d821d090e0464031813f20e244c415f852901ae047403b824d031e112c05687d106863c0437f8701018a1afc501809108a6317c1b88c5c8537112c795865b06ee100c23f821105350dde243821c853714a414d824d0fa10a6e06285fb0fb20a6c87340ed8f5a03b214fc01303ab1a5c198823c814f0fec05384e51c9d029e1fd82a509121a5c3238643053e119c08083771806075405344d1955a05c222fc1011a5e373c0968c20882313d410e43fb8d2e13d410e829f8d2e004c19841018202134208bc65b01b2045c307429b8fb20a7c14d8d448747158c3ff435f97de0da45f641bf86a606ca0c6c18d037d0a763d0840284ef088c732425f8ebe323c0918bc8849f0414375423186420c4c18389be827b0cac82e87d6805719ac3074013805604f41188012849b2d5c1af8363195d08c627986a2802700ac1188489002608f429785ed09ea19ac88483a4846300ac09e889a844f0c4464241fb97aa04bc643413d805611fc0098f53090e196c32184e5220a07ec113804b0ea2440409e85d52065089e0fd8227005507ee01580130a5e11fc38440c5a1da303c0978cbc803b04c409a8bc68027004c01586a3018a01cc00e8487032240f400b83530fe9004e118802b090e0644062848908fe196c59f8751002644040fd423180560314113c4890cb61794127824503f707ec2ea8e530c1e08f20fdc13d0055007600e81918c863fb200ec01d0d0e0314015848708fe06442ea865b167e1d443109101206a1014776903303f642cc143837b0f0d064600e80c500561a1c243847f0cb61d44880813d0d4626543fa413d8d2e13d200ec0c50056121c23f865b044e1f0481e801d0a6601ce0398fea803b1a5c32d802b08fe03142f28621044e121c3e0903d0322093c00e813d0baa10147de90b3038707ec34d413d89ea00aa062c02b090e19bc062813d0d46138c0e581c30d2a40b425b8ff0827b08c409e802a828b04840918bcc827b17543378487028a1c8c19581f904561dd409e40c5805619bc06284e30d450316343868b005619bc243865b049a13d41ec85d5080a119412f821b018a118435185b309ca187402582bc84bf0934015866f09ea121c34586870baa0514391832b03f23a4c115861d0eea0af2126c687005619bc1268fdd08ce12dc1fd832b0822394a126c6870d1600ac337848708fe196c11885d5080a144c2d885a90c42093406287f6849b11fc2d4862107ba16c42ea848704561f043ba8191207a097c83b801d00d60e5c05280d301b205b2118c1cb0055034613b80d0843304dc0938bd6829714c42d487a8821f173c81b403183ce053a015c0310be6052c0158109021e139c1b085a9022b196c0b8410f806200ac24586f10296138c32d8171019f14c429785a907460a9a053c0a7024a02ae09a8bda814f373c6058d27046233d2015c14b006217cc32d87ad019e099405383d90baa1c6c1b084090b66139c2408387070607ec0fb806f00b6162c015907d220a387489a40a7819e1eb40a580310cb640b4351830d022a029c10c83d120f201bc02d858b0e1e09343fa835704a646843af86ab0e5202ac46982c9030e043c643424d8f5a) (ReplayFast.packedGroup 6 0x264008800b09ca138c287802b1e3613dc1aa846f0016426c26291790d223e8c00a807501a61584324857f03c608a40ea829d0f9a080427487cd0f361cb43e883231ab9034e1f3864c8133143c008800b00560d5484d84e509c63c6c32d8edb22f21a44112801500ea169c2d0809903c61f7401f8039014a05b40698291031d026634885a709ca138c8bc8075002a426c78d864d03c2026401f803901490046287802b0016196c03580590022070c324826101f205a40698edb0d2216141128e39031a1f3c0d190bb031d0806491891f123613bc13541d59e5a0c040e5cf01062e242a0e1c02b0016196c32680f902d21a442cb85a50b420ab423f8481081103e6005802b01f2004603584e5002205ac0e0d1a50d2106fe2e182c2815f36bc6bc8dc319fe31c4004c0af0011065e2e089de82cf45f45374155a0da19320a5cc711a66055467f414584a63892019c7311e5a0da46c3402b80661224015823c81f30d540b64087840240f42a381e11ead00ce055802b805600cc04340b997f630bc2fd8c24805700ac0058033067e01cc05c811481e71d840d9402182fa05140108c94805700cc015808780e60994043405f80be016c273402b81e600cc243865b001601cc19f80b901f219c40b385130be611fc01587af1fda15247ff8e4702960f7c1f04167801600cc0b391bf1fd9059e019833f005503b60768cac81f313d4079c03300e6099404380f3001600cc7a7833f0f5e0eac09380f881db337c2fd8cd4806700cc24480ec829705047ab40ed8066002c32d80ec81f3382c6da85fb1c3103b60848f390b3219cc0808baa817314bc296916b0ae5021e005856c8067002c019808680770f9c23c864d0b860b02019c0330076093c09584f50f5900ee076800b0cb603cc09585d30ce611fc24386210076011c21b84390386085a01dc65b0016138c01980cf0d1a03b407985d30ce611fc243803b0256174c339847f0c42121c271906d056a193414d84710846109c03581411ed2102a01dc65b0d1a1d8409586210ba6103431d906d056a193401d821b043e079c2d98f690866102a01dc0b90ef200bc012867f0076343c62d81c702f2115c07c403b807609bc46940f3801613d40808cdb024234e2076c0330a25033e0059160806700cc00580879f1e0c9a01fc2f5065900ce00584e509c600cc023816b02ce1a442cb85a7007e01d400a841d0456078c326403f8016396476d82250d2216942d385972136011c03580bd012a08ac0c6803f0c9206ca01fc64d058a0a4c37e829108f20e142824033810e033c103835509ca138c2e186490016396484d863b0d223b6c8bc8597044a01d400a81c103c63e3c1958673090e00cc01f846701da072c14c875701e632c407d819681e700fc07b812108323112076c45508ba035c137845723ce35cc07c823b1939035e2da8cac810f033c13086490016016403583551cb2196c3488edb0b0a169c2d282251f1e0cac7a7847f090e18841bd808708f1033e00583550133193432d869102da165c2d08f8f055a0cac23f86728077232422c88c4804703b423f84870db21882009c1330272049c644400b849a008c867803b0162191c00587d70231002e32d8023007602c408483cd0016122424580130132035c32d80cf1e71026634b848909061a2c04c832d0155036e245810901ad00ee01190030cb6002c01d85f30046042406d84e706c216a42ce824d04ca01cc25a844106a6342a06dc023001600ec084848309c6397c06d403b8046093486780f300e600ea0a1c59902e100ee32d81711f6a00ea079c65b00460424244848b037e004c34b865b0046120c3458099065a1bbc00585d7028610dc0798aad04ad03ce009802309121a2c084825d0d2e120c04c832d01e5050e084871881330bd42d58e3a804709340118099001617cc74e811881b7196c3108e470295008e00585f30026196c0ea869700460f3419f84e707b240942e884f300b604143d685b3064e0b9c102820301b5008e00981d50d2e01cc126809900160a9c01183d11fda162c2e582db08fe121c0a142dba12643bc19342a78be6093c36e85a9087d008e0ea8023053f19bc11e40238016075409680130132075434b87a500e609941268023226212d4085836c80471eb4005809903aa1a5c132824d06a617cc32d87991a1602842ce802306c246c415341d580260754196823c83ab002c8778099813209340ea86970232272418687d683ab093404c811913921c8c3eb40998026026414f81d50d4613cc3dc429f81320f34005842f084e1a2c14f86a30f72139c2e881050f4e0b6c1c387ae85b744c479587b30fc9026614f8099113608f20a1c5491eae391a04cc29f061a002c14f86a30f5a004c3d2868b0be6196c04c87af1fda172c14e81430872085c12c855e853b1d144a0409980160a7c351824d0f5a093c00987a504ca1a2c2f98099028608f421b87ad0d4619b418283268287014473783270cf10266351868b0be6196c0a184391a1644c42e580988287050c4a087e103961b2a126d0b90015089e1138bbd026a328a096c3d90ba2101a079c10108be04b42fd80f2825b2fd46c5812d1a2d03ce69b8c29025a3762004c0f30011089e097813117dd086638b816e83971fac3b440a7814e05c20dfc0a7048102ae05582191816048c69340ab824a))) (q (ReplayFast.packedGroup 6 0x5c4177c0db03a90bb63118e7c85d7177419c42e783b23a1a072c0f101c90ae62de8506855316ec17f41ef81e207ba14cc5b923210a4632f8290831b075c0c642198c56107a0acc65d088d051e524844f1461046658d81471761045e09381231571036e135811880b3016408b80db1e7a007c26d82a51c9a1a84557850d2172086208bc05901b61eb426d84750d42125428686cf055218e43c240dba39a0732064ce050e2a37fa02cc1590572016406d81170532056415c80590191028632c80a0822f136c35180c98cb2136c24584d902e214bc2c481171431016615c815901b641342338059017e142c0b780c90966103c0b885a30b5a112206dc4db02b20ae406d86a301e50b8e2cd85ad0811036e32c80da85c3143434742db9e9e19cc24a90630b2e073c21f42c18a161104259816e857305640ea429d82da12c40b9429982022eb45d5817082b313740ac8e4f03ed02c66158cdb18ea340c28d875280c301840588d9a82b30a640b0815f02b201f414e82ad89b61a82153c0bf13650a7615c91210d6e1a0405240878cb20c94043429989b6447435042918b5216842224087810e047213fc4db0d421a8c32d86890cda1762135c65d1ef9099e4f284fd1401098609b8c2c84bf17dc8b290a684af032c2458091023a05c4042859b081108961128e07184e0fb46fc424f8b6e182a126c7d31b060d946de423b94aa3edc53c41779cee39e40bb42298a6214bc2d485a1236508961128c1907d6308a112c3ef07e237ca08bc127026e08945ec40c38186045a03ac27f04fa01d2112c7df17a5004e11282290026049464742298262089611280131971089600981211a4d085e10b862d0266324210bc60d1a69065e3b38196838b071471d42058c6e14d20d0c1a11fdd080e2db85bd0939045672f82be81e747a461581231a71004624180ec80170044005868f01e6168408a415187a23a3a0a6c151029a30fa0a5c26f01ad02be0a580ae813304cc04c41fb833e15220fbd1e52281078e0a98732839b0fa419541c39bfe0fb461741bf97a204bc641418f839a071c6a14155816e1d320a4c13502622f3a0a1c3b7076237c208fc1fb024604845df40f38016004434780f30cb60554349811f02170bb43f740f38022002c08f80f30d1e168432d8693021611fc1018620823f002c07c411795de01d2085c1c30d1d03ce008800b1fd103b671d8118819f1224050c1430ce500b6185830f0602248a008c02d20060042016c011019e002c016816100fa09940508e910231033e076802d0022002c32d8073019e1ebc1e88fed0b0e173476d85ed213e045a067c02d0016004407680cf1ee203cc08c8e8b023e0f34273810b1e561eec7a8905d02920c54172834d0fea06fc3ce870a82931ccc2aa411f8be6196c22191b11db60bb401140f3819e144a076c011023e1d0c008811f0232002c008802d067e047c0798edb1fda143c031909d01721fd42fa89950f4902e605c812f01d9047e067800b1f25033e016830d019d03ce08084f52281033e005801102c63b6c82e802d00e603ca04cc139197d00b6016800b031e0042016c0cf0c92047c01683cd0022002c32d850f02c6119c2378fdd0d22161413083871c72026423f87c4819f00440a481e3019e0526016800b0c9a047c26a80110cb6143c0b1909b08ce3b6c3488f1b1e5605540fb80c5044e1c1c0c3814883ef0ba419441558b423f3c310847f0131047e0058011005a0f3408f864902aa063e0f1916082ab196c287816308ce11bc2a58fdd1db61a442c28f1b00b2098412290b31c72067c06c818f02260caa08fc00b0c9a139401683cd002241740fb815501820794143906720d23a4408f41558016004401683cd20ba07dc8b081551ed617920aac00b002200b41e6905d03ee458432d820502aa11fc10e4205805a0f34008800b20ba07dc7b5916083ef1934287816308ce12dc7ee86911e5617542d3822b031a1bf416241bf9e5a0dac3a7402d805a06fc008865b03ee008c101c2ed023107de01681bf0022002c32d811905ca080c33b847f03ed080e08c82e5082100b601686490016004482e8edb23a603ca100c12f17f506fe01680110016058c76d909b0c9241740df81e7036506fe008802d02c613940b0864907a2417406181be810f04ac06c402d810e00b40f1801083ef046427a82ed1e75078e1a48118810f033c016c02d0022002c0b181c0805b00440b0800b02c61a442d085970a1e3b6c84d865b0c9a078c23f8487010e188432682c709ea19d417482ab005a00de612812f19a900b622e802d0bd61ec43828037074627d20f1c00b0022058c34881c38b2e19cc08091408347068c66d8127192904f609081311a5102c61b18d86807702c4015c48b080500460158011038602c424584890805004601580110a260f640e1848b090604f4213846506f6433c27284e30016037400d801f007504f6244848b09ca196c09e41c3838600aa0eac75f04be049c09b8bba8387002c78d8f8f065608f20d1c121026634e2069c5d50fd2121c2024011802215a4015800b01a6122c2448973227903e62f48121025e2f82069c355005600440058edb1fda3cac287909b0ad23c6c27b87f507563fb426282670242337a053c5d503ee08aa04cc597230d0046271850f0056196c008846f0132122c24480a68133) (q (ReplayFast.packedGroup 6 0x2ed470d8e1102e23abc28f91e505da1452024c00109b611041ce815102a61ccc0b38f2b09ea012201fc0bd008e3e743e190b1050200c411180e304ed003e01180430002142c007831108b602f404f8287050207640f38e950162068401e84f5009204043028e18807b0f64069400f8002008c2858043007e02f404f803d17420b9c14081e71d2a136c0d086a3001e1224079400fa352003c36686051a7d02c605e804701ed00fe0118043068a0b02011c00109b2137401f810f007e008c25884db0d4611d4021808b062a036c35180b10382145a058c0b3173a05c48d4403f804612bc00084db0d46137426c850d0162011c05e8ef302d60e54018814f007e077c13e855d0446050a058c023027e12bc258800109b61a8c021849901160a740a684f502022eb40b880b0829b11d48d28e3b065a088c06981458b5a183a045c4750231008e26e84d90002008c045810f808e05147798ec5021d022e01184db0d46022c7b5869302a60824051cc2d04c204bc051408b8046136c351808b0d26054c10480a59a7a048409380a399ba122470b408b89b61a8c076802309b61a8c02191a50d1e03cc244808b029a08242cf8d3c8047000426e847509b2008c02380bd014a00f4051919d028f01d471d832c814b000426e84d90046136c3518043014a03b20a1c0e30bf242ba052cef3017a011c0a1803f01a601d41ee80a4828702f4129828102860292011c4db0d46008c0fb834902e1008e3b58043004613d20a1c3dd01a5008e26e818b0656393c17480228233062c1dd832a821f389404dc075007d022e28b86d30136022a03ec07d028e114c51340c3818600da07bc4df09c20052078c48b0d5103b627a80f2816331d47018e0b082602c2061c51f017333740978c2c8093477429185191c1d010e00083cd096e3f9c1ec80490086174405c86f3055a3c6a05cc65901820b9c04982870502079410d8325018609dc2148359084a10b4261861f22ba05ba049c24904aa16ca021c04900020f3425b80c108960bec02186f30d3e02e407884f709560a9c18a809309d203b407940f1817200041e684b70086012417d80f1079a12dc379869f1fce0f642258269062a03dc26d81511e56078c475858d236e3aba049c269098a024c3db88db120623cc230846d066e1c8446840f7873a17bc22440b980020f3425b80430092142c0788174808700041e68fe7096e0f64021869f0a12030c1408ea50659010e00083cd096e03041738e95009210347f38499008602e426d81511e563dac0be8d09067234fa021c001079a12dc06082e71d2a01247f3850b008603c6215904e8087000426d81511e56142c0b782e50086095c0fb40438912010c2aa40b984a63c242189051213102a62dc909709fd012600083cd1fce12b4024865901d605c478d866f05dd0126000810500920c7c0ef84b30aba10f41e68fe7096e02e4379869f01e203dc05484db1c720b7c01040f780020f3425b86f30d3e041402484b3018210f42308fe707fa193406440f180020f3425b80b90de61a7c0828049063e12cc2ae843d1fce03c405481f681e300041e68fe7096e0f6425984b1232a0a04111810500920c7c0ef855d087a0ff424485450aaa136c02140e388c22d945bb8bb5002a150c3e540b9896612c400083cd1fce12dc1ec80b90502030c07583590cba1b4a061c65b208a1a2413b40b984a63902054c17109b63cac1a140938b72199c3bf87810e961a9c30185270bba23d2008c5dd0bb623f2000c0110002136c44d40018022000424488b080fb11640a34019852a0c9a000c0110002136c243801907a216242c0810f06610066008800109ba11d404983d104d602a427a86590ce20364307811d0b4e17bc00c807d08ce030c19340a9802213cc195408b84122ec203cc48901f1003e28f859f0c6100166418cf319f633ac67683b30009001e0978c048003004426d8079001e02e40038467081a413405f80a9027e121c244849901161b74000408b802201e400780b9000e13d4338865908ce142c206904d017e02a409f8487091212640f7817505ca022c000400780f2004400780b91e5604fc24c80eb091206fc003800c817311d406d8092813712c408c832881270044244800f01f1022e214860e80f3003c00884890171003e26d889b00210006007800117f6369c6d1807918b1003e6178e051bfe01e463c4001805e050c0e9800f000203dc5e78ccb186a01e604d80790d82024a000c04f0336000435686bd0e26024c04d8c6a8083306c0978cca801f333c0978c1e801b080465640078aaa02dc078804107fa00bc1f281d3069a2f3c66583b70d6a1abc35686d70d721b4436180e3000e0034007808b207e0e04103826d1936158c72b81b119410d3607880410ea604bc3639085183507be8268467017e142c0b740c7818e07ba188cf0508810046188801086932eb409b8ac086872eb40bf8bb4829b053468342a7885e0a9a194c6d302a5032620683e509323cac7c4817d01910b7e25680da83bb065c16487b080b33e1c0ee858080230ca402c801105bd0ce672e8c7885bf0b7c079432985be07da0eec1dd1d290b7e16f831189b60164297852d0b020c160be8ad285ff11e415f42f782e2075217ac17104ff09fc0ea42df80b2136c17a4209841224e416f88e485eb11d4350865b05e3) (ReplayFast.packedGroup 6 0x28ac078c0f103ed085e34f83cf014508461508dc882a727c4505850313cd046678a866f057e16ba052c949128e25840a9896c802f029432c80170232035c00b84890135046605281191e36196427183cf027205c400b80a503ba27d408c8f1b0cb208440ea84e308fe0f3c09c80d084230f3c04f82c1004904660528659002e084408c80d781ae085a108c017014a196410884f304ae0f3c0ee89f50f5a25040d4826f0e36258a108c017014a0f3c32c84e309ca04640ea8241027316a42d0822909463fda08cc489053d035e50b817081a305cc15b816e814b1a7c00b89f5014a452409e40a5802e1a7c0798017091211fc4fa869f01ae03441b28119182d028634f80a481330f3c78a4017802e026405086771f1a12240f540a182720c9c80180a108fe09120f5c0b90352003209cc0170132400c7cb806301720f3c1e389f505b6003204cc0170132038c09c8d910352377209cc331013302640fc8e690132005c80180a108fe07da050c2e521c60ac471d4099802e0cac0f5809901960474041822d027217541304099813202846ed41eb8656005c24481eb13ea0f3c06484f5060236445b78b6d0e360b6a0f5cddd0262337200bc69f002e07ac14e82110912120c33c85991c75084634f865909ca0974323821d044e19ac23f84870a82084413f834b1ce20f3c105824d123d0a7634f866f200609160ad8f15035306a44fa41eb8ba60c940fc822c8353182413981dc802f1394122869f0cb20c9c7f18063002e19e410e85990481005e34f865909ca0974323866b0912121c1138541035209fc1e381eb079e005a13fc29d0e0e09fa122c69f0cb204ac2e980d9048a19bc0b8815b1e2a45cc4fa83cf0bee0b6e53682c184de258a122c5d3025619641229172857f04d40988bca827b34a409e8127197e12246ed4043a1c6010a13fc20b126d005e34f91f108fe121c7a28533002e09fa153c6211f9e11fc204429d83ba258c1368608853716842518448852b26e4505833d12a509fe1058930828b11041e1822900c63f348d88557088a16740a2427d92da282c19a89d884ef1c4454442618202376a12bc09109160b8c0b842558b723e9a129c1c703a235c2125c19713d211344f142239c760a3c111424987221242111c41705f1086e30e861b0a9d069603881a484132f042ba8be48123000c1be809084030ee40fa880483f7159c15f41ef858607a4328419986be0dac0cc41e783ce344c1b48d1083cf0dac68e41cf839e38740cf876c83c70e1c80041df83fa0d720eeca591519070634c8ddc836318dc7e041a1948a19f20cdc5cf03f506463198a6682fb18ac14683f882eb340c2528e02827304d409c8c2a814302640988cda80fb01f40504167837a0b0a0a9c6370a99054627689dc829f195c231414d9e020c2c486414780fa2a320a1c5bf2061047e8a48a0906422602087c28312460c744c4402d832200b44898323137d042e0388fc481ef1a746ed40e386322824191891e81b7453450340d5826e3042069c1271a51032606a89d88187030c18d89b906122602061c9d713560bf450440b38a1a44e407585ed0f7902c64a989811416459c4dc40a1946e1134528409b813632440918bca813704bc0908bdc81173c4c534405981d60d44161404d93aa281c19b8a8c808f011c026844080931a5c74840438a420afa01fc34f227d00c62778f7680470cd48c6402180420cdc19e8954804326f419d894a801f38dc29d40018002003c29791f309b60544010802302560a0488f80310cde14b42978304806304ac7f040238b4214b429786a305c205f48b6402180060df4296852f0d4245b41c6836f141d003e021800f0cb200c426d8475004601247a7803f00b2142c7c4817101b60082024c0310046003c26d86590d420bd437940238002003c23a84db09b200c432c86710cde122424380231e8a3e24024850b01b6136c010404989b6000400780310cb2136423a8671090e008c3378f450912010c7c480c30c0a155201fcf1b08ea136405082da8063003c32c803f095600c428682f1007e00c428684af0956003c32c80010ce219bc06d817109b2136c24380231e8a44c40104031807e13dc00786590086131401884db02e21a847a78f1b006e0ea403e90270bd5001e0038cb2807f02c404d80010116003c32c804902e200fc23a86cf099e13640218325043e3fbc831838903a902c60248001050202c4359409b801e012400084db02a21adc01f809b0cb20bd2058c03f001e1964024817104fe026e76a86728117003c32c804902e200fc23a86cf099e467c02183830ba2101c1ee8478809300fc00784db0d4202840fb403f801e137423a84db00860004279866f091200c434986cf1d7a042c14d83a903ba047a018c00f090e000432c84d909b611d433880231e8a13cc244866f008609a401b8197075201f42f585dd0c5e15c4803862506c616dc80d402383ce13343e38548802317c4307400f8002137426c8011008e11d40078023028e3d0a011c0230002137426c801100623e24023808b09b61a8c0078049086a10ec01f824b0135012626d86a301e6136c3518487019213d2008c02309b61a8c000800f00860044257866102e207dc26d86a3090e13d42e3815101910046045802309b61a8c8228001001e010c134815308820e740a880110092)))) (q (q (ReplayFast.packedGroup 6 0x1224023809a807700ec023807901e5011e00a86a08077005400b86a11e360cfc02384f70a22058c0b0803b0ce607dc11b8109075900ee3508f1b067e19642748487091202440328c170ce2013402f803b0a81017e350807314de13147c3805f14622a0c2b881c280bf409c53440478d423c6c19f80a3145603c44fa86a114de1224186820f0592001a01dc2911fda17bc307401780760bec00b8ea901c500ee00a8a6f0d32011c27b809d09d2040401d81f6808f005434c804701e600541328699002e02841e7807309ea12241ec805f1d560ffc332405f83ba27d4143814b12c5011e00a8a6f00be1a6400b865d0562011c0e0809d02660ba40c08cdc808f0054537805f04ca1a6400b8227056201cc0ee8a710c46476c3bf874b008e025c0d482891b6a04dc5fd409783ba29c42dc83cf13ea197434c826500e63a4c38d85ef050e258c7f6826f225e3cac0bf8db4808f005402f82b108fe12241358064802f005434c80470186005c27b8a73021a025c4e7409d94e602745328093151502767d287771c4245d45364017802a1a6400b80f3002a29bc05281dd14e203242dc83cf13ea099402f810d00c6089c76883d903be258a00bc0150d32011c00a809d09d21a64537810d017a0f3427380a3020a469c00b40bd802a027427a83d909d229bc7558017014b0cac0e0401793ea03244b1833514e203244b18623002d02762448699079e02e204dc131044102467058489006d005601e801514e5022e14a9143228901ee65f81211a5101d631b863514c1011e06180bc80571c1c06d400f867a003c3aa4015808e005417d8e9f004b27d418089ce802b022c00a8511008e13dc012807509e60f642e891a103c6199414080a513ea00ac3c686830cfa0cec31b896080571b7c3a5802b12d226a449b90c914fd00ae48382030c062504225802a80eb00940458015008e13dc1a380751f3627d45298637013501d61928fa8804b022c00a8511008e13dc01284f307b201ec1a8807480f7131403a85ff22fe037c4fa8a6d0bba01ec4e68117122901ee19b91c30f1a1e2436f8e35013901d632c809101d90096536801509ee01d449880250666470c3c687890dbe38d44e782af13e90096262801509ee29b403a893100f6037c02385ff004901ee08c89f4804b011c03a8a6d011619641408707004a1224076407594da022c32c801509ee174c09580750666470c3c48e35139e27d403d867308fe0d444b18ed3004501ee00a84f702d2144420684e5008e191c1a883332386273c3c686e30256177432c89f512c609041378e3f0eca03641238183024201ec63f40d98cde024203ac0150a22138c272804722f201d406c8a528233177408b8a290552273208bc6370cfa1e2c3c4872b1c6a12a44e78613201903b653682810e0e25040b8811716050306060823c81b318dc4e780d192c6031629a899c818319bc0ea40bd865604f203ac09f00e902962ee8f98808b01144ce409b945624c44b1868522ae446204bc09713e9011e536804714e501d62fb80751efd012e22584f30259011e02389f506262672023ca53002a13dc0b1816109ca138c288808b008e012c82e8877139e0ac404d8341200608740fb82e90c8e07ea04dc9f502c60a044b183250676400c294404b8cb2058c43b89f5139e0ac4738896304de0cec025912d1b35011e16b86370bba1964086867d1c7e1e343c486df1c6a011c2fb809b10ee27d403a8337013b0abc498409b85ae1954131811d0b560362045ca6d14e6047c2ee801509ee294c31b867d0f121a94288809309d204041ec81e3011629c204bc6f914e1024e31b85dd0cfa0954538404b84de0cec6ca813302e23292023c0a512a5005600a803d801629b200bc1f30485005600a8659002e027401e8047009617441ec80910502027c75581730536024a048c65902560bda025c4e30272196417b4047807a027427184e5002a005c279847f09123f9c09c8047047a024404d8281009627d2048c659013e0342025c66f0d9a031201ec03d0096400c78a404b807a025c00a403d802e005404e84e309ca19640ee80bd01da3c6c81285d1007a0f64048864305f6030420a82a71e5605c4025838305160ba411d872720c20d74064856304ee29840d8896281db02f404e84e3002a005c7f380ed1fa2046433c40ed813a138c00b8fe7008e005407682811d56027c0fe879681db27d408684e309ca031205ec9f5013a138c00a801709e63f9c05e80ed1f1a19d408cc2810b3a3aaa076c09d09c6005c00a84f31fce011c09c847f13ea043427286590ce2031414085f71c76183a062c2fb064a01d4064896322863de476b879114a6451c53940bd89e628ac243847f0912138c27286590c8e190c337866b1e8a031405e86091dfa0c5c0448209041d02f60ee823b0ac63f9c05e804b20c229aa05ec06b017a05140fc8533045d02762718015002e0f3c25b809d1e2a122c2018225145502761e78097891204640514015802e1a7c04b80ed09ca138c05089f503ba0f3c04e8a71002a0c6c079826909d202a4225803c802b17744538014813b0304079803d09e9025e00b869f09ca138c10b80970452027437a801484531a7c114822da00607da114c69f091211fc364811f00c900f61ec803d1d560a02113c69f209a089a04bc0c1044e469404b422789ea) (q (ReplayFast.packedGroup 6 0x29a41c380730336398c1cb40738baa1012033c6330efe3c2c3be814f1b1a11cc1bf405f8ac215c47958a68809b188c8ed877d0e821bb41518641032a15c471c8a688047005400b80c32172008c84d912100f229b44ce8a71008f0aec3bf87250e9213dc5298a3b14d60e3c3b791c102061584022ca691e5628aa011ca6d14e2267415d8777139e1cdc1468963004627d2012c5e10bb6259a00bca7314da005c012802b868e0a3c2358efb0445005e4ce8025002e38b40128045008e005c81289f5126209cc18e811305022d0c5f78347011240e471d88450721005e0128045008e005417482e50056005c78d86a109e612e408981111c76039c1d3839101ba43340db8497057a0e1c0d54017808e24c4012804513ea09cc015804d002a028401284b905ca0ba4089811110ee29ac39f8a691e9e1a8471d80e7072203740db81ad002d0136088866f0ce221dc515808917f6160c76580dd006e113c51d81ad00ea1992015c025008a011c015828105ca24c44fa804d00be29bc350877302ae3d3c4b2405f85ca0ba408880e701ba056a026c66f1b360cec4b14047808a43ac0124045808a011c4e98024808f0114071869f06620a040158d90808b294c01281f9068e4314235828f13ea1a7c8a4865d008e019c537804d09d229b4039871b079e14f48ba878d0f121d243529183008a017c535407392c647847ce87f903ed013653785d52292013404e856103ba0f3c7958e510c09019e0238025068e4314235828f13ea1a7c32e801501ce192c3fc856123ca01368a4804d0e360f3c0498a6c809b29c4536899d011a258a023c637004a0d1c4fa869f2292005408084f51bca0cec0238a6f013a258c0ee856f079e025c13a8a6a808f384c1a390c51d4211ac14781f901ce38ec327864b1df61fe423b8391092e14fc0c981cf056605d2014c5bb025100964e78a73009a00943508f1b14de011c487807300ce028c1a88028808f013401286a114de011c2e98f8d0ce60bec53680c512c627d41a88337133a026c31382c914d615ac07740a594a629ac8c18a3a80e7011c48780c500e624c40f8899d051a189c0528a6d0cae249c2ee8a5314d614ac2b582f30eba1e2c2ca902922ea0f4c22584f71d55029632b83cf14a629b45158a6b073228ea039c90f00e6251a051c01500ce028670f8fd30e5e07f41e28edf073d00a6014809b809a13cc0128a6f008e00540338e1f1fa61cbc0fe83c51eaa0e7c1e7851108ce06841bc8e0f0f16264c3a0862700a500a602680250cd619bc49880670be2387c7e9872f03fa0f141e78511005246ec266820a80cf0094537804701a1009601280668117073433b4075836e0f02033ca730142013400a809b0c9e0b4c04583510cb237245ba83271e7207d466389f514da019c2ee8075024215344ce409b81160134529809b01430cdc4fa409b802a01e44fa899d01363b5c3c88e9714d5026e31b828d0b261d642c8835114d629b404d86510ac23ebc26b817720520e2c51d82690896027c12f409b85a619647cf8565126204ac79c81270242330a03cc3511fa6387c0de872f0c8a0af40fe81670c3e3d5403c408b802a022c53189f112c2266c3828535058e01d4809865114be1584127408b8c6e0342039c53512c5017e4d5862706a22a3c5328637114200540fe8e1f14b6291c8618f5520920de47d680539fa615840458640809b013402989d906a22a3454785b9066625b485289ac80a70134199805313aa27344eb85dd0c6e01cc73a405394e229b4187804d066616e40da835112c2251431b91d10eed01365398a6d00be0134537805313ae26ec2b5835b1371025e2dc86230bba476c818877f0efa1d243a0809680a7014c5384099867a45bc16e405380be013453780470c4616e418786630efe1df43a4874b0e820264431886714c215ac886855121e61ac4814863f038e03fc1d7805281330c3c31185b90cc61df43a0877f0e9217748188303140a025e2b586b1093e18fa02fca6d009a29bc02f89d7018616e42ee80c920b5017e0268a6f00be030c4508047002a26ac313853512d63f4c70f81fd0ac20f147aa839f14b63ee423b808b858e059c03cc2a50925017e0268a6f061e16e42ee81b5008e188c181805f0bde444c0fe896280bf16e42ee815320b50136539804d09ee01e4536805f009a29c403a84f70bba19f43c486a5061e011202fc04d09ee017c03cc9d5139a275c75a80738f121a9415d897680bf013427b807314c62a2c1878637113a26a402f862b212a07f453f8a45028501ce02684f7018601cc53288a1135618dc29a896b03fa1442039c5dd0b7206d403c909500e60bac81883370c6e27c203cc94712c218ac8ea404d8d3e030c03c8015065637746e48dd716d6013404b8a6713b22a3c4d6849b094216e40454097818600541958dc916d6375c6ee807501920cdc50485b9066e27c44c0849b011718ac30a407981861a7c03c852f002a0b4c1958dc916de00ec79c8e1f0e5e07f48618f5506f2124a03cc69f002a193a039c62b0c52269a02fca8d13aa25a410289a8807b11ac0e24015807a0052023c62f032100ee045827c802f144404c4015802a00ec00b86a101e500ee00a80170d4208b200bc03b002a005c13280730912011c7cb828903d600342888e71005500ee00a801700760bec8a8803b05f6) (ReplayFast.packedGroup 6 0xa4c0288f411e723cf40b680690586096c03f405185260efc1e58e6106e62c74328839b1ce60b441f38f57012a422a026c659001611d416780eb09b64094285804b091a05b45568f3900d20b4c32881ef0586152486d865300fe3f24100404b89b63d0407090870796398432882ab0ab50056118801500a9004e00584750a1a196c00982a509a212f2022c2a5007b122425e40318496065c503402b807a072c4ba40238046264a012c00b21720d54075911f0a1a13041aa8ee3217203ac286806d00d611ec05986471ccd008e3d88990802b0c0418d897a8017002c00a401782460662007c05d00b60b542e2400b830e27bc4bf8017002a012c018800f0d2e3c6c34b800b069e3e5c76d806680171a5c84d84f9136e27ec4ee89510cae0c1c2ef800b07aa07cc325839913f215ec76d89f706661bdc37d8754801f27f400b800f002a012c26480450049003e00b8015009600c400780230496054427c802b009a149a015c1510e7627f44fd89dd0276177c1ea802b13ed008e32c902509e60c9c095805113fa209c4fd89f90276002c2f689f71c720e1c0a0819f0046123a028c045009b13244fe404593fa27ec3138f48802f25fc0268015009613e4018800f0a22005c1938f01204a092c2338dd0802f003c01880150096013450086370a2213e402b8e7f0f1a1d2441389fb002e01144fc91c100a2135a022c4f30256174c32c83930be2011430780d680af081c00a804d00ea2802026c04b002a00c432c800f0a2228042f3804d0ba213cc8d08e7f0f1a1b7c3a4874b104e27ec48e805708a616f425c834b03fe0724301919104d2158479589f7238227e42f88ff5072e16ca033c9dd123a1c744fc404d82a213e412584671c0e0134707866f1ba20c7448e404d82a213e41928dd11cfe27ec3c6871f13ba04d42dd83f6808f1f444c3403192fe27bc4ff89fb00ce012c00a80310f021a9c3bf874b064218ac27784f900e6002c2ef845305321ce48c280a9077a132c0c289fd03a615842dc85df0eee1cdc3bf8321027e208441289b70d5a1ad414686bb0e1a194402682c70af20864047804680cf012c00a807313f600c441288210efe1d2c190862b09de13e409f85df08a60a6439c80a9077a132c0c281d30d5a1aec012804d8e921c941c78553083610841eb9056804b00944fc404b801e2792023d15f0c01003e85c89ef008e0054500800f009a17441ec806713f617748d5878d0e9601e448689430b7a09b4025860280f346ac3c6874b0dbe015e48e8951063a076c15c8051a01227da026c10f13fe13bc27589fa808f0054500800f008e43ac1ec917f09f618dc00b4047808e0bec02689891d520202026c2fb06420c3c7548974808f005434f8a0109f618dc007804706562dbc5b6871b002d011e2ea84fb0c6e0f6432e81f90cca3944278867d0f121a944ff84ef0099005e4db801712a1003e4f78a01002a25fc02b807913f625fc780863702a246ac00789b70f1a07c402389dd0dbe0854718809f08b20d44134886900a20fd203cc20700eb27ec007c4fb0c6e05442ee91ab136e1e343c7800f0e961a9c410882513ba403c8c4845903a6149c26384cb030a180202bca0100e643ac4fd80150bba46ac3c6874b00ae46244ee405784d239c402b407393de0054500897f13f646ac3c486a5057627fa033c665064e409202fc0630b8a047407482fe80af1d144fd405382c6034a026cf7709fe2682024c1f7200603ca023c97f0ab2254201ec301029900ae22783f2805330440918d2880470f741c8401792fe003e183800e802b005c85c801514de005c0118029069e00ac7cb8edb007900ae00b802300520054537802b008e468401eca5314da29ac4fa86330ad600f2023c34f0cde40e41a7846b051e3a8471d8efb072100ae00b8029004b0a3c29780251c75005600b80230052005434b864b0ac21a5c1a786910b2e19cc2d086931ede0bec7cb80490cb63e84147815d058a0634242854914da258c4ce8931136229a2014c0172172294c00b8023005600544fa80290ec21a5c537863314da29ac052856b0e921dc48d6899c8053273c5368a6b1476258c023802914dd011e34b864b0ac226743b78ef7209500ae00b90b9002e0d54015404589e614bc16c83dd03720e5c06682488057008c00b80150056430c70f802706f23d5424982a51e7a059a01eca6d147624c44ce85df0b7a09cc313853880573b6c34b8a6f13ea273c53689630053449c4ce40259d420d3c7ff8028804729b4538802b004a29bc00b80230b72188c85c803d0cc60bec1919109126100f63bf8749014900ae012801700460d3c7fe4029807a00a41c8402594da29c400b8023069e0a3c77d8ea10cb611ac3108391041a00ac0148015082e42d417d80e7050a3ce4012896313ea0114274810114d6125c4ce808d0ac60e1c534404584de16e427f80a90efe1d2c8978561147629ac2278563008900a635b81bb02ba0b12011c017004629bc061802914da29c400b835321720d5c06180150c46476c4ce877d008e1d048618e1f08ee3d54029863314a500a65378355217229b45388963133a273c31191db0efa1bb43bf874b0e9217842dc865b051a134c529887510ee029451d86330a5e1adc2f684f7005228ac02682c7059a0b2c02f87470bfa0ae405d844b08a224c402b870300ce))) (q (q (ReplayFast.packedGroup 6 0x305a00bc0090006005c0c38a6f0592267200ec32700560842004c0090016142c0098003239a00742e985d10f560c9c01580311ba90076004800b003a058c13881d91cda187c8e6805f0106021407581650a16143400986590006427c3398251007206cc60b8e5b1fae07b424384050033006401b401d80164734001801d00520c9c00980030016002407c865901d6059400e8f1b019a11d4286850b00e607b41c585d3006a002c8e6850b0a1a13dc199835100ce28044f2873d0bce1e3439288bd13b90076092813517c1002600591cd0011005e00e8d228013005c005850b00261964001832702560024030816301f23ce403880691e3611a4790806c8013002c0758013002e0c9c2e982070a16143432c8003093200240b1816100be39b41388155010a020c30f822b0ce6075c01c8c17001a001c0e88021046609e437386c500e900860d98e5b03da00040108a1e8013002c0758013002e0c9c09585d305f6142c2868659000603e423a80730c423ce40f6807100d23c6c234800902da09c403f825b04b2059c0354009827e05ac1a882b50012019a00ec1231809005e00180470016473400980031c8a00cc005850b002e393c7f1808b0cea3c6c03781a70ba61b540188366802f004c00180291f1a00aa009c057001601440098003008d004e0058013008a000c005805d01e5004e005803f0016143400991cd0006002c78f801c8027002c8e6800b09ea12242868013002e1754140858306a2045201fd1cd000600f619580468077473400ec32b002a035407b4017801613d40098003065600545b68b6f003a00a2009c00300163c7c001800b0b1e002c028800b239a000c0198013021a00ec09f80151b7236440e880fb016e005c5038a0b137228245378981013216e40be81f10311005e0e085190a3a03dc03c8dd6802700ec001800b002e00fc19580150026011403d40178016014401d800b002e000c0058d2900f6049c1528475007a03da01dc00b00a2002c8e6803b02c205740b1800b0006126409f801500c636446e48cf718c202dc072823f001e0bfc363807722a900ee01d8053009a014c00580030a1a00ec01984750a16126409f8db91b2201ec09e81d101f60a946eb82c303da33dc02c81152076377a029c0030016143401d8499002e05ac0278db91b2201ec09e805303a203ec05b80651bae03dc36383b5091a3732036c0031b86348c093800b093204fc1528cf300da37142f180f4809b00547d4804c80f31224023406582d2058c67b80c71a51011e0a48064806b03ac30c81650a1603740b88071006a011c0b6407581ca06fa039c659019d00262f180af0a4a31cc6d88d01001235ea036c00309122eac036402d805a00a2036cbad02e2068a035cf290b65011623a804480cf02c4537405d854a016e8018ea680b318f405a403980c6122472780cb1c9a07b4038811d05860e840418e5a804b47343074017a39a0052001c017004a002c001803900d602ac15682a501fa016405f81af215a069406e847d097d0166152816f0a1606940c58f388077014400540398006005c012869f0cb200e48f885990ba208742bb8f38800700ec0018017004a1a7c8f886590b32174c10e85831e7100ee0018017004a002c34f86590d42136c01c80c1054a11d408d821b091e12fc2858f391cc2041c7ce90130ca207a402c40398016009435084db0d3e19b432c801700d60a9472684750236086c01d848e8033140402d83370061000e00b80250016000c10e82a50156400c7268e4f00ce11d408d8f190a16123c328805d0795000e012800b055a01ac00b800b08ea123c1be800300323cf40c580cc8033019c00b800b08ea123c1be800300d60a9425f811b0a16398411a80250ca2404c1e5857d0e6a03343108fcb00721a7c00c866d21b901ae01286a1002e08e40054067804a1a8201cc7d50baa00e405386e10809015e075800a802f0094350800b002e03ac08d40118a5e004202ac26713e901468e6832a80573c04015404d821e0a0c488404782ba058c28591cd058605940f6860f00c6155c1d0403b82ba058c28591cd058607b430785571cc100d677982c3033a07b200ecfe302ba058c2858e6d0586171402f8e630c1e187c12881d903660e5c0418e5b03d9005e005850b004a1a7c337801700aa058c00e8e4d1c9e40942bb8023006a25fa00ec0550016058c00b80250d421a7c337850b00ae008c233804d00a200ec023801c80bb409434f4057804a1a7c337902480ab005c00580250d3e19bc28590250046119c02e8125026a2f6201dc1872295005e012869f0cde00ec02a834700ce002c01286a109b611d40b1869f204a1964285835100ae19442e48f9d002d019e1898307136d005e23380170062017669281231811005e00b81e680b701f40a340578cb22ab483640558016009435084db08ea00ec0b484bf0a161a7c33790250cb23d0407083cb20da194201dc00b239a00ea026c2971e820304025c4db08ea12ec08981588077002c01286a109b61a7c337902508ea19ac32c850b01d607b40268063009600ec726865121560b0a01dc47509b607b42338f410a5239842f8803b00aa0c4c018801c80ab119c0c3803100a332dc0978c088097136c025860f1c9a185c328404d8cb2002c23a82cf01d608d426d90250a1601342d285a10c42) (ReplayFast.packedGroup 4 0x140058003000211d479e80270036007c00383270cb219d42cc84a6800f0014001832f005900160058003001a0024286850b000a00047268006801b002c0048005000239340018047065604440258f4080130024001800b0002001472691cd007a04ac2e9865900c62abc5428163001e142c04380250106107400681e5050e004412883a10025003600280011c9a058c001800b0a1a473401e85d30012021c0418c170a1608ac0f0800d05a9004e25d861f1d35003678d810b003100260018001000a3934023400789b6192c23a8f1b1e820f2c0f64005800a000c07c40058002041c002865902563ce2002c00b239a00541958001020e000c5b78b6d1e710006010800b001203ac00e805b239a004c32c8003093211d4827808b097a018c243804302be005c2e9812b1f1a183c3108001085200dc0568041076600bc1038007008e1d9409f815f056a013c002821f001a094c13d4005831e1b6c002402180160024075801d00b6000c2c791cd002611d478f8f1b011612f403184e90086005c7c6800108ce084c05c8007012201541648022803b0024001800b01e6011407c40178006011c17283268013002c0018f1f0006002c00491cd002e058c00e800b02c639b430f91cd00be0214075850b0a1a004c32c80030ba619cc01c800706c6)) (q (ReplayFast.packedGroup 2 0x5ec4fa400382f2061c47440018002000c02480068003001c244800b000647340758001000a002432c847501f2011c193812b010e41b48e740098016001c26d80090016000c2c7803a8013002c8e680070006122401e4007801638f4002c00b239a001c0008e4d000a000c1938046800f000c07c800b239a) (ReplayFast.packedGroup 0 0x800311a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23833 : (runProg 6 (evenMask 217) (s23833,get4 s23833 0) p23833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h45 h64 h70 h78 h90 h91 h96 h106 h109 h112 h120 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23833 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4298 u90 90) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1065 117),(R (R (R Z5631 u45 45) u96 96) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1971,(R Z6833 u70 70),Z1971,Z1971⟩,⟨Z2882,(R Z7822 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4638 u45 45) u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5841 u112 112),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u106 Z2164 106),Z7047,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u68 Z574 68),Z5055,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u14 Z1503 14),(R Z6230 u64 64),(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨Z2411,(R Z7286 u64 64),Z2411,Z2411⟩,Z3610⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R (R (R Z5345 u90 90) u96 96) u112 112),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1735,Z6618,Z1735,Z1735⟩,⟨(R Z2713 u120 120),Z7637,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4437 u45 45) u96 96) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1115,(R Z5656 u112 112),Z1115,Z1115⟩,⟨Z2002,(R Z6870 u70 70),Z2002,Z2002⟩,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z328,(R Z4668 u112 112),Z328,Z328⟩,⟨Z1308,(R Z5962 u70 70),Z1308,Z1308⟩,⟨Z2195,(R Z7106 u64 64),Z2195,Z2195⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z5121 u96 96),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R u14 Z1519 14),Z6358,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u16 Z2467 16),Z7349,(R u16 Z2467 16),(R u16 Z2467 16)⟩,Z3680⟩,⟨⟨Z903,(R (R (R (R Z5393 u45 45) u90 90) u109 109) u120 120),Z903,Z903⟩,⟨Z1814,Z6678,Z1814,Z1814⟩,⟨(R u117 Z2742 117),Z7665,(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R Z4070 u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4482 u45 45) u109 109),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1143,(R (R Z5731 u45 45) u109 109),Z1143,Z1143⟩,⟨Z2025,Z6920,Z2025,Z2025⟩,(R Z3074 u64 64)⟩,⟨⟨(R u68 Z379 68),Z4920,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z6028 u64 64) u70 70),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2240 u123 123),Z7139,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3390⟩,⟨⟨(R u16 Z706 16),(R Z5189 u120 120),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1573,Z6450,Z1573,Z1573⟩,⟨(R Z2607 u122 122),Z7495,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3778⟩,⟨⟨Z970,Z5521,Z970,Z970⟩,⟨(R u68 Z1851 68),(R Z6738 u70 70),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2759 53),Z7706,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z4146⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4592 u45 45) u109 109),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1178,(R Z5797 u112 112),Z1178,Z1178⟩,⟨Z2052,(R Z7000 u64 64),Z2052,Z2052⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z514 u27 27),(R (R Z5004 u45 45) u109 109),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1474,Z6130,Z1474,Z1474⟩,⟨Z2278,Z7176,Z2278,Z2278⟩,Z3534⟩,⟨⟨Z746,(R Z5278 u112 112),Z746,Z746⟩,⟨Z1611,Z6526,Z1611,Z1611⟩,⟨Z2666,Z7533,Z2666,Z2666⟩,Z3830⟩,⟨⟨(R u68 Z1010 68),(R Z5593 u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),(R (R Z6778 u64 64) u70 70),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2810 53),Z7783,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4310 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1082,(R (R Z5636 u96 96) u112 112),Z1082,Z1082⟩,⟨(R Z1975 u70 70),(R Z6842 u70 70),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u57 Z2914 57),Z7838,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4650 u112 112),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5846 u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u106 Z2175 106),Z7058,(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3246⟩,⟨⟨(R u68 Z587 68),Z5072,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1507,Z6258,Z1507,Z1507⟩,⟨Z2444,(R Z7292 u64 64),Z2444,Z2444⟩,Z3619⟩,⟨⟨(R u16 Z783 16),(R (R Z5350 u90 90) u96 96),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1761,Z6638,Z1761,Z1761⟩,⟨(R Z2717 u120 120),Z7643,(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4442 u96 96) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1124,(R Z5673 u112 112),Z1124,Z1124⟩,⟨Z2009,(R Z6879 u70 70),Z2009,Z2009⟩,(R u57 Z2951 57)⟩,⟨⟨Z334,Z4674,Z334,Z334⟩,⟨(R u91 Z1368 91),(R Z5982 u70 70),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2212,Z7114,Z2212,Z2212⟩,Z3339⟩,⟨⟨(R u14 Z657 14),Z5137,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6377,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7361 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3696⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5399 u90 90) u112 112) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1818,Z6694,Z1818,Z1818⟩,⟨(R u117 Z2747 117),Z7674,(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R (R Z4092 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4494,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1157,(R Z5737 u112 112),Z1157,Z1157⟩,⟨Z2029,Z6947,Z2029,Z2029⟩,Z3098⟩,⟨⟨(R u65 Z415 65),(R Z4930 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1407,Z6077,Z1407,Z1407⟩,⟨Z2248,Z7146,Z2248,Z2248⟩,Z3428⟩,⟨⟨(R u16 Z710 16),(R Z5228 u112 112),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u91 Z1592 91),Z6470,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2611 u122 122),Z7504,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3789⟩,⟨⟨(R u4 Z980 4),(R Z5538 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),(R Z6744 u70 70),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2763 53),(R Z7740 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z4166⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4596 u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1182,(R (R (R Z5817 u45 45) u109 109) u112 112),Z1182,Z1182⟩,⟨(R Z2078 u112 112),Z7013,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3183⟩,⟨⟨(R u91 Z531 91),(R (R (R Z5029 u45 45) u109 109) u112 112),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1479,Z6145,Z1479,Z1479⟩,⟨Z2348,Z7209,Z2348,Z2348⟩,Z3548⟩,⟨⟨Z750,(R (R Z5294 u112 112) u120 120),Z750,Z750⟩,⟨(R u16 Z1618 16),Z6546,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2670,(R Z7556 u64 64),Z2670,Z2670⟩,Z3858⟩,⟨⟨(R u68 Z1016 68),(R (R Z5604 u96 96) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1931,(R Z6803 u70 70),Z1931,Z1931⟩,⟨(R u53 Z2821 53),(R Z7796 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4394 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1093,(R Z5640 u96 96),Z1093,Z1093⟩,⟨Z1982,(R (R Z6847 u64 64) u70 70),Z1982,Z1982⟩,⟨(R u57 Z2927 57),(R Z7842 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z302,(R Z4654 u112 112),Z302,Z302⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5855,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R u106 Z2185 106) u122 122),Z7065,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,(R Z3259 u123 123)⟩,⟨⟨Z637,(R Z5086 u90 90),Z637,Z637⟩,⟨Z1511,Z6274,Z1511,Z1511⟩,⟨(R (R Z2448 u109 109) u112 112),Z7332,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3641⟩,⟨⟨(R u65 Z845 65),(R (R Z5359 u90 90) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z6654,Z1787,Z1787⟩,⟨(R u53 Z2725 53),(R Z7651 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4454 u96 96) u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1128 u70 70),(R Z5692 u112 112),(R Z1128 u70 70),(R Z1128 u70 70)⟩,⟨Z2013,Z6885,Z2013,Z2013⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z341 4),Z4683,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1373 91),(R Z5998 u70 70),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2222,Z7122,Z2222,Z2222⟩,Z3353⟩,⟨⟨(R u16 (R u14 Z664 14) 16),(R (R (R Z5165 u45 45) u109 109) u112 112),(R u16 (R u14 Z664 14) 16),(R u16 (R u14 Z664 14) 16)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z6386,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7385,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3729⟩,⟨⟨Z940,(R Z5407 u90 90),Z940,Z940⟩,⟨(R u4 Z1828 4),(R Z6708 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),(R Z7681 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4106 u120 120)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4522 u45 45) u109 109),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1162,(R Z5749 u120 120),Z1162,Z1162⟩,⟨Z2036,Z6965,Z2036,Z2036⟩,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u65 Z424 65),Z4977,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1429 91),Z6094,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2265 u42 42),Z7159,(R Z2265 u42 42),(R Z2265 u42 42)⟩,Z3498⟩,⟨⟨(R u16 Z714 16),(R (R (R Z5239 u45 45) u96 96) u109 109),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨(R u91 Z1596 91),Z6486,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2635,Z7510,Z2635,Z2635⟩,Z3803⟩,⟨⟨(R u4 Z987 4),(R Z5566 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),(R (R Z6763 u64 64) u70 70),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2787 117),Z7756,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z4186⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4614,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1195,(R (R (R Z5821 u45 45) u109 109) u112 112),Z1195,Z1195⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7026 u64 64),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3204⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z5037 u112 112),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1495,Z6158,Z1495,Z1495⟩,⟨(R u14 Z2368 14),(R Z7237 u64 64),(R u14 Z2368 14),(R u14 Z2368 14)⟩,Z3585⟩,⟨⟨(R Z754 u80 80),Z5306,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u1 Z1663 1),Z6577,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2677,(R Z7577 u64 64),Z2677,Z2677⟩,Z3862⟩,⟨⟨(R u53 Z1032 53),(R (R Z5618 u96 96) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1942,(R Z6821 u70 70),Z1942,Z1942⟩,⟨(R u117 Z2845 117),(R Z7802 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4414,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1103,(R Z5644 u96 96),Z1103,Z1103⟩,⟨Z1995,(R Z6860 u70 70),Z1995,Z1995⟩,⟨(R u121 Z2941 121),(R Z7851 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z321,(R (R Z4658 u112 112) u120 120),Z321,Z321⟩,⟨Z1299,Z5866,Z1299,Z1299⟩,⟨Z2189,Z7092,Z2189,Z2189⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z5115 u96 96),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1515,(R Z6290 u64 64),Z1515,Z1515⟩,⟨(R u16 Z2458 16),Z7341,(R u16 Z2458 16),(R u16 Z2458 16)⟩,Z3647⟩,⟨⟨Z882,(R (R (R Z5382 u45 45) u90 90) u109 109),Z882,Z882⟩,⟨Z1803,(R Z6669 u64 64),Z1803,Z1803⟩,⟨(R u117 Z2738 117),Z7658,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3967⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4466 u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1132,(R (R Z5717 u45 45) u109 109),Z1132,Z1132⟩,⟨Z2021,Z6904,Z2021,Z2021⟩,(R u57 Z3013 57)⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4714 u120 120),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u91 Z1381 91),(R Z6014 u70 70),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2233,Z7133,Z2233,Z2233⟩,Z3373⟩,⟨⟨(R u16 (R u14 Z668 14) 16),(R Z5176 u112 112),(R u16 (R u14 Z668 14) 16),(R u16 (R u14 Z668 14) 16)⟩,⟨Z1561,Z6425,Z1561,Z1561⟩,⟨Z2581,(R Z7394 u64 64),Z2581,Z2581⟩,Z3759⟩,⟨⟨Z956,(R (R Z5514 u96 96) u112 112),Z956,Z956⟩,⟨(R u4 Z1836 4),(R Z6725 u70 70),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2755 53),(R Z7696 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z4122⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4530,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1167,(R (R (R Z5792 u45 45) u109 109) u120 120),Z1167,Z1167⟩,⟨Z2044,(R Z6981 u64 64),Z2044,Z2044⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z431 65),(R Z4988 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1469,Z6106,Z1469,Z1469⟩,⟨(R u106 Z2270 106),Z7168,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3527⟩,⟨⟨Z742,Z5247,Z742,Z742⟩,⟨(R Z1603 u96 96),Z6502,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2660 u123 123),Z7525,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3826⟩,⟨⟨(R u68 Z1002 68),(R Z5571 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1900 117),(R Z6773 u70 70),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2806,Z7764,Z2806,Z2806⟩,Z4210⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4626 u45 45) u109 109),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1203,(R (R Z5827 u45 45) u109 109),Z1203,Z1203⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7036 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R Z3209 u122 122)⟩,⟨⟨(R u4 Z560 4),Z5044,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1499,Z6202,Z1499,Z1499⟩,⟨Z2406,(R Z7264 u64 64),Z2406,Z2406⟩,Z3591⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R Z5334 u90 90),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨(R u65 Z1700 65),Z6602,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2690,(R Z7622 u64 64),Z2690,Z2690⟩,Z3874⟩,⟨⟨(R u117 Z1058 117),(R (R (R Z5627 u45 45) u96 96) u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1950,(R Z6827 u70 70),Z1950,Z1950⟩,⟨(R Z2857 u120 120),Z7812,(R Z2857 u120 120),(R Z2857 u120 120)⟩,(R (R Z4286 u90 90) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4302 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1067 117),(R (R Z5632 u96 96) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1972 u70 70),(R Z6835 u70 70),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R Z2883 u64 64),(R Z7829 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4646 u45 45) u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1231 u120 120),(R Z5842 u112 112),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u106 Z2166 106),(R Z7052 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u68 Z580 68),Z5056,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1504,Z6246,Z1504,Z1504⟩,⟨Z2418,(R Z7289 u64 64),Z2418,Z2418⟩,Z3613⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R (R Z5346 u90 90) u96 96),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨(R u106 Z1743 106),Z6622,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2714 u120 120),Z7640,(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4438 u45 45) u96 96) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1117,Z5657,Z1117,Z1117⟩,⟨Z2005,(R Z6871 u70 70),Z2005,Z2005⟩,(R u57 Z2947 57)⟩,⟨⟨Z329,(R Z4670 u112 112),Z329,Z329⟩,⟨Z1310,(R Z5966 u70 70),Z1310,Z1310⟩,⟨Z2196,Z7108,Z2196,Z2196⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z5125 u96 96),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R u14 Z1520 14),Z6362,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u16 Z2469 16),(R Z7352 u64 64),(R u16 Z2469 16),(R u16 Z2469 16)⟩,Z3682⟩,⟨⟨(R Z911 u90 90),(R (R (R Z5395 u45 45) u90 90) u109 109),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1815,Z6682,Z1815,Z1815⟩,⟨(R u117 Z2743 117),(R Z7666 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z4074⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4486 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1146,(R Z5732 u112 112),Z1146,Z1146⟩,⟨Z2026,Z6923,Z2026,Z2026⟩,Z3095⟩,⟨⟨(R (R Z384 u70 70) u80 80),(R Z4924 u96 96),(R (R Z384 u70 70) u80 80),(R (R Z384 u70 70) u80 80)⟩,⟨(R (R u91 Z1392 91) u123 123),Z6030,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2241 u123 123),Z7141,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3422⟩,⟨⟨(R u16 Z707 16),(R (R Z5195 u90 90) u96 96),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R Z1578 u27 27),Z6454,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2608 u122 122),(R Z7500 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3780⟩,⟨⟨(R u4 Z973 4),(R Z5525 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),(R Z6739 u70 70),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2760 53),(R Z7722 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z4154⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4593 u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1179,(R (R Z5798 u112 112) u120 120),Z1179,Z1179⟩,⟨Z2056,(R Z7008 u64 64),Z2056,Z2056⟩,(R Z3180 u64 64)⟩,⟨⟨Z515,(R Z5005 u112 112),Z515,Z515⟩,⟨Z1475,Z6134,Z1475,Z1475⟩,⟨(R u106 Z2282 106),Z7179,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3540⟩,⟨⟨Z747,(R (R (R Z5285 u45 45) u109 109) u112 112),Z747,Z747⟩,⟨(R u16 Z1612 16),(R Z6530 u64 64),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨Z2667,Z7540,Z2667,Z2667⟩,Z3833⟩,⟨⟨(R u68 Z1012 68),(R (R Z5594 u96 96) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1919 u109 109),(R Z6794 u70 70),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2817 53),Z7792,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4370 u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1087,(R (R Z5637 u96 96) u112 112),Z1087,Z1087⟩,⟨(R Z1976 u70 70),(R Z6844 u70 70),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R u57 Z2918 57),(R Z7839 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z251,(R Z4651 u112 112),Z251,Z251⟩,⟨Z1235,(R (R Z5848 u112 112) u120 120),Z1235,Z1235⟩,⟨(R u106 Z2177 106),Z7059,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3247⟩,⟨⟨(R u68 Z592 68),(R Z5074 u90 90),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u14 Z1508 14),Z6262,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2445,Z7321,Z2445,Z2445⟩,Z3620⟩,⟨⟨(R u1 Z814 1),(R (R Z5351 u90 90) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z6642,Z1765,Z1765⟩,⟨(R Z2718 u120 120),Z7648,(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4444 u96 96) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1125 u70 70),(R (R (R Z5680 u45 45) u109 109) u112 112),(R Z1125 u70 70),(R Z1125 u70 70)⟩,⟨Z2010,(R (R Z6880 u64 64) u70 70),Z2010,Z2010⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z335 4),Z4676,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1369 91),(R Z5986 u70 70),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2216,Z7116,Z2216,Z2216⟩,Z3341⟩,⟨⟨(R u14 Z659 14),Z5147,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z6378,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7371,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3719⟩,⟨⟨(R Z916 u90 90),(R (R Z5401 u90 90) u112 112),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u4 Z1822 4),(R Z6698 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2748 117),Z7675,(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4094 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4498 u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1158,Z5740,Z1158,Z1158⟩,⟨Z2030,Z6953,Z2030,Z2030⟩,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u65 Z418 65),(R (R Z4939 u90 90) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1409,Z6078,Z1409,Z1409⟩,⟨Z2249,(R Z7151 u64 64),Z2249,Z2249⟩,Z3472⟩,⟨⟨(R u16 Z711 16),(R Z5231 u120 120),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1593,Z6471,Z1593,Z1593⟩,⟨Z2613,Z7506,Z2613,Z2613⟩,Z3799⟩,⟨⟨(R u4 Z982 4),(R (R Z5551 u45 45) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),(R Z6745 u70 70),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2784 117),Z7742,(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4598,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1184,(R (R (R Z5818 u45 45) u109 109) u112 112),Z1184,Z1184⟩,⟨(R Z2079 u120 120),(R Z7015 u64 64),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3198⟩,⟨⟨(R u91 Z538 91),(R (R Z5030 u45 45) u109 109),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1481,Z6146,Z1481,Z1481⟩,⟨Z2362,(R Z7214 u64 64),Z2362,Z2362⟩,Z3550⟩,⟨⟨Z751,(R Z5296 u112 112),Z751,Z751⟩,⟨(R u16 Z1620 16),(R Z6565 u64 64),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2671,Z7561,Z2671,Z2671⟩,Z3859⟩,⟨⟨Z1018,(R Z5606 u96 96),Z1018,Z1018⟩,⟨Z1935,(R Z6812 u70 70),Z1935,Z1935⟩,⟨(R u53 Z2822 53),Z7797,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4258 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4398,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1098,(R Z5641 u96 96),Z1098,Z1098⟩,⟨Z1984,(R Z6850 u70 70),Z1984,Z1984⟩,⟨(R u57 Z2928 57),(R Z7845 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z303,(R Z4655 u112 112),Z303,Z303⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5856,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R u106 Z2186 106) u122 122),Z7066,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R Z3260 u123 123)⟩,⟨⟨Z639,(R Z5102 u96 96),Z639,Z639⟩,⟨(R u14 Z1512 14),Z6278,(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R (R Z2449 u109 109) u112 112),Z7333,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3642⟩,⟨⟨Z859,(R (R Z5366 u90 90) u112 112),Z859,Z859⟩,⟨Z1788,Z6658,Z1788,Z1788⟩,⟨(R u53 Z2729 53),Z7654,(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R Z3947 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4458 u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1129,Z5696,Z1129,Z1129⟩,⟨Z2014,Z6895,Z2014,Z2014⟩,(R u57 Z3002 57)⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z4686,(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u91 Z1375 91),(R Z6002 u70 70),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2224,(R Z7127 u64 64),Z2224,Z2224⟩,Z3355⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R (R Z5171 u45 45) u109 109),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1553,Z6394,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7387 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3732⟩,⟨⟨(R u91 Z948 91),(R Z5411 u90 90),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1831 4),(R Z6710 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2752 117),Z7682,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z4110⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4524 u45 45) u109 109),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1163,(R (R (R Z5789 u45 45) u109 109) u112 112),Z1163,Z1163⟩,⟨Z2038,(R Z6970 u64 64),Z2038,Z2038⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4983 u45 45) u96 96) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1430 91),(R Z6098 u64 64),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2266 u42 42),Z7160,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3501⟩,⟨⟨(R u16 Z715 16),(R (R Z5240 u96 96) u112 112),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R u91 Z1597 91),(R Z6489 u64 64),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2639,(R Z7511 u64 64),Z2639,Z2639⟩,Z3805⟩,⟨⟨(R u4 Z989 4),(R Z5567 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,(R Z6767 u70 70),Z1871,Z1871⟩,⟨(R u117 Z2788 117),Z7757,(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z4190 u90 90)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4622 u45 45) u109 109) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1197,(R (R (R Z5822 u45 45) u109 109) u112 112),Z1197,Z1197⟩,⟨(R u57 Z2097 57),(R Z7030 u64 64),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R Z3205 u122 122)⟩,⟨⟨(R u4 Z554 4),(R Z5040 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1496,Z6162,Z1496,Z1496⟩,⟨(R u106 Z2391 106),(R Z7247 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3586⟩,⟨⟨(R Z755 u80 80),(R Z5309 u120 120),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u65 Z1689 65),Z6594,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2678,(R Z7604 u64 64),Z2678,Z2678⟩,Z3866⟩,⟨⟨(R u53 Z1038 53),(R Z5624 u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1945,(R Z6823 u70 70),Z1945,Z1945⟩,⟨(R u117 Z2846 117),Z7805,(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4270 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4422 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1104,(R Z5646 u96 96),Z1104,Z1104⟩,⟨Z1998,(R (R Z6862 u64 64) u70 70),Z1998,Z1998⟩,⟨(R u121 Z2942 121),(R Z7852 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z322,(R (R Z4659 u112 112) u120 120),Z322,Z322⟩,⟨Z1300,Z5867,Z1300,Z1300⟩,⟨Z2190,(R Z7094 u64 64),Z2190,Z2190⟩,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z5116 u96 96),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u14 Z1516 14),(R Z6292 u64 64),(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨Z2459,(R Z7342 u64 64),Z2459,Z2459⟩,Z3651⟩,⟨⟨Z885,(R (R Z5383 u90 90) u112 112),Z885,Z885⟩,⟨Z1805,(R Z6670 u64 64),Z1805,Z1805⟩,⟨(R u117 Z2739 117),(R Z7659 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z4054⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4467 u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1134,(R (R (R Z5725 u45 45) u109 109) u112 112),Z1134,Z1134⟩,⟨Z2022,Z6908,Z2022,Z2022⟩,Z3052⟩,⟨⟨(R u4 Z353 4),Z4722,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1384 91),(R Z6018 u70 70),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2236 u123 123),Z7134,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3382⟩,⟨⟨(R u14 Z669 14),(R Z5177 u112 112),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1562,Z6426,Z1562,Z1562⟩,⟨Z2582,Z7395,Z2582,Z2582⟩,Z3761⟩,⟨⟨(R u91 Z958 91),(R Z5516 u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1837 4),(R Z6732 u70 70),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2756 53),Z7699,(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z4126 u90 90)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4538 u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1174,(R (R Z5794 u45 45) u109 109),Z1174,Z1174⟩,⟨Z2046,(R Z6991 u64 64),Z2046,Z2046⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z436,(R Z4989 u96 96),Z436,Z436⟩,⟨Z1470,Z6114,Z1470,Z1470⟩,⟨(R u106 Z2271 106),(R Z7169 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3528⟩,⟨⟨Z743,(R Z5251 u112 112),Z743,Z743⟩,⟨Z1607,Z6509,Z1607,Z1607⟩,⟨(R Z2661 u123 123),Z7528,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3827⟩,⟨⟨(R u68 Z1004 68),(R Z5587 u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),(R Z6775 u70 70),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2807 53),(R Z7765 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4218⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4628 u45 45) u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1208,(R (R Z5829 u45 45) u109 109),Z1208,Z1208⟩,⟨(R u121 Z2123 121),Z7037,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3211⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z5048,(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1500,Z6206,Z1500,Z1500⟩,⟨Z2407,(R Z7271 u64 64),Z2407,Z2407⟩,Z3594⟩,⟨⟨(R u16 (R u14 Z762 14) 16),(R Z5338 u90 90),(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1706,Z6606,Z1706,Z1706⟩,⟨Z2694,(R Z7626 u64 64),Z2694,Z2694⟩,Z3875⟩,⟨⟨(R u117 Z1059 117),(R (R (R (R Z5628 u45 45) u96 96) u109 109) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1952,(R (R Z6828 u64 64) u70 70),Z1952,Z1952⟩,⟨Z2878,(R Z7814 u64 64),Z2878,Z2878⟩,(R Z4290 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4303 u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1069 117),(R (R Z5633 u96 96) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1973 u70 70),(R (R Z6838 u64 64) u70 70),(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨(R Z2884 u64 64),(R Z7832 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4648 u45 45) u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5843 u112 112) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u106 Z2167 106),Z7056,(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3237⟩,⟨⟨(R u68 Z581 68),(R (R Z5065 u45 45) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1505,Z6250,Z1505,Z1505⟩,⟨Z2420,Z7290,Z2420,Z2420⟩,Z3614⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R (R Z5347 u90 90) u96 96),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨(R u106 Z1746 106),(R Z6626 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2715 u120 120),Z7641,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4439 u45 45) u96 96) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1120,Z5660,Z1120,Z1120⟩,⟨Z2007,(R (R Z6873 u64 64) u70 70),Z2007,Z2007⟩,(R u57 Z2948 57)⟩,⟨⟨Z330,(R Z4671 u112 112),Z330,Z330⟩,⟨Z1311,(R Z5974 u70 70),Z1311,Z1311⟩,⟨Z2198,Z7109,Z2198,Z2198⟩,Z3331⟩,⟨⟨(R u16 (R u14 Z655 14) 16),(R Z5126 u96 96),(R u16 (R u14 Z655 14) 16),(R u16 (R u14 Z655 14) 16)⟩,⟨Z1535,Z6370,Z1535,Z1535⟩,⟨(R u16 Z2472 16),Z7356,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3684⟩,⟨⟨Z913,(R (R (R Z5396 u45 45) u90 90) u109 109),Z913,Z913⟩,⟨Z1816,(R Z6686 u64 64),Z1816,Z1816⟩,⟨(R u117 Z2744 117),Z7667,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z4078⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4488 u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1151,(R (R Z5734 u112 112) u120 120),Z1151,Z1151⟩,⟨Z2027,Z6926,Z2027,Z2027⟩,Z3096⟩,⟨⟨(R u1 Z389 1),Z4925,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u91 Z1393 91) u123 123),Z6070,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2242,Z7143,Z2242,Z2242⟩,Z3425⟩,⟨⟨(R u16 Z708 16),(R (R (R Z5200 u45 45) u90 90) u109 109),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R u91 Z1590 91),Z6462,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2609,Z7501,Z2609,Z2609⟩,Z3784⟩,⟨⟨(R u4 Z976 4),(R Z5528 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),(R Z6740 u70 70),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2761 53),(R Z7726 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R (R Z4158 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4594 u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1180,(R Z5800 u112 112),Z1180,Z1180⟩,⟨Z2060,Z7009,Z2060,Z2060⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z518 u27 27),Z5011,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1476,Z6138,Z1476,Z1476⟩,⟨(R u106 Z2284 106),Z7182,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3546⟩,⟨⟨Z748,(R Z5292 u112 112),Z748,Z748⟩,⟨(R u16 Z1614 16),(R Z6532 u64 64),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2668,Z7546,Z2668,Z2668⟩,Z3837⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5600 u45 45) u96 96) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1924,(R Z6796 u70 70),Z1924,Z1924⟩,⟨(R u53 Z2818 53),(R Z7793 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4238 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4374,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,(R Z5638 u96 96),Z1088,Z1088⟩,⟨Z1977,(R Z6845 u70 70),Z1977,Z1977⟩,⟨(R u57 Z2920 57),Z7840,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z281,(R Z4652 u112 112),Z281,Z281⟩,⟨(R u57 Z1242 57),(R (R Z5849 u112 112) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2180 106),Z7062,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3257⟩,⟨⟨Z599,(R (R Z5075 u90 90) u96 96),Z599,Z599⟩,⟨Z1509,Z6266,Z1509,Z1509⟩,⟨Z2446,Z7326,Z2446,Z2446⟩,Z3633⟩,⟨⟨(R u65 Z840 65),(R Z5352 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,Z6646,Z1773,Z1773⟩,⟨(R u53 Z2721 53),Z7649,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3884⟩⟩,⟨⟨⟨Z35,(R Z4446 u96 96),Z35,Z35⟩,⟨(R Z1126 u70 70),(R (R Z5685 u45 45) u109 109),(R Z1126 u70 70),(R Z1126 u70 70)⟩,⟨Z2011,(R (R Z6882 u64 64) u70 70),Z2011,Z2011⟩,(R u57 Z2955 57)⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4678 u120 120),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u91 Z1370 91),(R Z5990 u70 70),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2219,(R Z7117 u64 64),Z2219,Z2219⟩,Z3351⟩,⟨⟨(R u14 Z660 14),(R (R Z5157 u45 45) u109 109),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6379,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7377,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3725⟩,⟨⟨Z917,(R (R Z5402 u90 90) u112 112),Z917,Z917⟩,⟨(R u4 Z1825 4),(R Z6700 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2749 117),Z7676,(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4502,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1160,Z5744,Z1160,Z1160⟩,⟨Z2032,(R Z6958 u64 64),Z2032,Z2032⟩,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u65 Z421 65),(R (R Z4945 u90 90) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1410,Z6086,Z1410,Z1410⟩,⟨(R Z2263 u42 42),Z7152,(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3488⟩,⟨⟨(R u16 Z712 16),(R Z5235 u96 96),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1594,Z6474,Z1594,Z1594⟩,⟨Z2623,Z7508,Z2623,Z2623⟩,Z3800⟩,⟨⟨(R u4 Z984 4),(R Z5552 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),(R Z6746 u70 70),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2785 117),(R Z7747 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z4178⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4602,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1186,(R (R (R (R Z5819 u45 45) u109 109) u112 112) u120 120),Z1186,Z1186⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7021 u64 64),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3199⟩,⟨⟨Z541,(R (R Z5035 u45 45) u109 109),Z541,Z541⟩,⟨Z1485,Z6150,Z1485,Z1485⟩,⟨(R u14 Z2363 14),(R Z7226 u64 64),(R u14 Z2363 14),(R u14 Z2363 14)⟩,Z3566⟩,⟨⟨(R Z752 u80 80),(R Z5297 u112 112),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u16 Z1623 16),(R Z6566 u64 64),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2672,(R Z7565 u64 64),Z2672,Z2672⟩,Z3860⟩,⟨⟨Z1023,(R Z5607 u96 96),Z1023,Z1023⟩,⟨Z1937,(R Z6818 u70 70),Z1937,Z1937⟩,⟨(R u117 Z2843 117),Z7800,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R (R Z4262 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4406 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1100,(R Z5642 u96 96),Z1100,Z1100⟩,⟨Z1986,(R Z6852 u70 70),Z1986,Z1986⟩,⟨(R u57 Z2929 57),Z7849,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z309,(R Z4656 u112 112),Z309,Z309⟩,⟨(R u121 Z1279 121),Z5860,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z7067 u64 64),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,(R Z3263 u123 123)⟩,⟨⟨(R Z646 u78 78),(R Z5108 u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1513,Z6282,Z1513,Z1513⟩,⟨(R (R Z2450 u109 109) u112 112),Z7337,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3644⟩,⟨⟨Z864,(R (R Z5369 u90 90) u120 120),Z864,Z864⟩,⟨Z1790,Z6662,Z1790,Z1790⟩,⟨(R u53 Z2736 53),Z7656,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3950⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4462 u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1130,Z5701,Z1130,Z1130⟩,⟨Z2016,(R Z6900 u64 64),Z2016,Z2016⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z346 4),(R Z4694 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1378 91),(R Z6006 u70 70),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2226,Z7128,Z2226,Z2226⟩,Z3357⟩,⟨⟨(R u16 (R u14 Z666 14) 16),(R Z5172 u112 112),(R u16 (R u14 Z666 14) 16),(R u16 (R u14 Z666 14) 16)⟩,⟨Z1555,(R Z6398 u64 64),Z1555,Z1555⟩,⟨Z2560,Z7392,Z2560,Z2560⟩,Z3756⟩,⟨⟨(R u91 Z952 91),(R Z5416 u90 90),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1833 4),(R Z6712 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,(R Z7684 u64 64),Z2753,Z2753⟩,Z4114⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4526 u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1164,(R (R Z5790 u45 45) u109 109),Z1164,Z1164⟩,⟨Z2040,Z6976,Z2040,Z2040⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z4984 u96 96) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z6100 u64 64),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2267,(R Z7162 u64 64),Z2267,Z2267⟩,Z3503⟩,⟨⟨Z716,(R (R Z5243 u96 96) u120 120),Z716,Z716⟩,⟨(R u91 Z1598 91),(R Z6490 u64 64),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2649,Z7514,Z2649,Z2649⟩,Z3806⟩,⟨⟨(R u4 Z990 4),(R (R Z5568 u112 112) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),(R Z6768 u70 70),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2789 117),(R Z7758 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z4202 u96 96)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4623 u45 45) u109 109) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1198,(R (R Z5823 u45 45) u109 109),Z1198,Z1198⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7033 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R Z3206 u122 122)⟩,⟨⟨(R u4 Z555 4),(R Z5041 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1497,(R Z6166 u64 64),Z1497,Z1497⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z7253,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3587⟩,⟨⟨(R Z756 u80 80),(R (R Z5327 u90 90) u96 96),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u65 Z1692 65),(R Z6598 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2679,Z7606,Z2679,Z2679⟩,Z3868⟩,⟨⟨(R u117 Z1053 117),(R (R (R (R Z5625 u45 45) u96 96) u109 109) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1946,(R Z6825 u70 70),Z1946,Z1946⟩,⟨(R u117 Z2847 117),Z7806,(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4278 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4426 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1107,(R (R Z5647 u96 96) u120 120),Z1107,Z1107⟩,⟨Z2000,(R Z6863 u70 70),Z2000,Z2000⟩,(R u121 Z2943 121)⟩,⟨⟨Z323,(R (R Z4660 u112 112) u120 120),Z323,Z323⟩,⟨Z1302,(R Z5954 u70 70),Z1302,Z1302⟩,⟨Z2191,Z7096,Z2191,Z2191⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z5119 u45 45) u96 96) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u14 Z1517 14),Z6350,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u16 Z2461 16),Z7343,(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3671⟩,⟨⟨Z887,(R (R (R (R Z5390 u45 45) u90 90) u109 109) u112 112),Z887,Z887⟩,⟨Z1808,(R Z6672 u64 64),Z1808,Z1808⟩,⟨(R u117 Z2740 117),Z7661,(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨Z88,Z4470,Z88,Z88⟩,⟨Z1135,(R (R Z5727 u45 45) u109 109),Z1135,Z1135⟩,⟨Z2023,Z6914,Z2023,Z2023⟩,Z3072⟩,⟨⟨(R u68 Z366 68),Z4727,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z6022 u70 70),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2238 u123 123),Z7135,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3385⟩,⟨⟨(R u14 Z670 14),Z5182,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1568,Z6434,Z1568,Z1568⟩,⟨Z2585,(R Z7396 u64 64),Z2585,Z2585⟩,Z3762⟩,⟨⟨(R u91 Z961 91),(R (R Z5517 u96 96) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1838 4),(R Z6736 u70 70),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2757 53),Z7702,(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z4138 u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4546,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1176,(R (R Z5795 u45 45) u109 109),Z1176,Z1176⟩,⟨Z2047,Z6993,Z2047,Z2047⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4991,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1471,Z6122,Z1471,Z1471⟩,⟨(R u106 Z2272 106),(R Z7171 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3530⟩,⟨⟨Z744,(R Z5254 u120 120),Z744,Z744⟩,⟨Z1608,Z6510,Z1608,Z1608⟩,⟨(R Z2663 u123 123),(R Z7530 u64 64),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3828⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5590 u45 45) u96 96) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),(R Z6776 u70 70),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2808 53),(R Z7767 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R Z4222 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4630 u45 45) u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1209,(R Z5838 u112 112),Z1209,Z1209⟩,⟨(R u121 Z2125 121),Z7042,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z5050,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1501,Z6210,Z1501,Z1501⟩,⟨Z2409,Z7280,Z2409,Z2409⟩,Z3596⟩,⟨⟨(R u16 Z768 16),(R (R Z5341 u90 90) u96 96),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1712,Z6610,Z1712,Z1712⟩,⟨Z2701,(R Z7632 u64 64),Z2701,Z2701⟩,Z3876⟩,⟨⟨(R u117 Z1062 117),(R (R (R Z5629 u45 45) u96 96) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1961,(R Z6829 u70 70),Z1961,Z1961⟩,⟨(R Z2880 u64 64),(R Z7816 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4291 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4306 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1076,(R (R (R Z5634 u96 96) u112 112) u120 120),Z1076,Z1076⟩,⟨(R Z1974 u70 70),(R Z6839 u70 70),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R Z2885 u64 64),Z7837,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z225 u70 70),(R Z4649 u112 112),(R Z225 u70 70),(R Z225 u70 70)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5845 u112 112),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u106 Z2173 106),Z7057,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3245⟩,⟨⟨(R u68 Z586 68),(R Z5066 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u14 Z1506 14),Z6254,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2421,(R Z7291 u64 64),Z2421,Z2421⟩,Z3617⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R (R (R Z5348 u90 90) u96 96) u120 120),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨(R u106 Z1755 106),Z6630,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2716,(R Z7642 u64 64),Z2716,Z2716⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4440 u45 45) u96 96) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1123 u70 70),Z5662,(R Z1123 u70 70),(R Z1123 u70 70)⟩,⟨Z2008,(R Z6878 u70 70),Z2008,Z2008⟩,(R u57 Z2950 57)⟩,⟨⟨Z332,(R Z4672 u112 112),Z332,Z332⟩,⟨Z1313,(R Z5978 u70 70),Z1313,Z1313⟩,⟨Z2207,Z7112,Z2207,Z2207⟩,Z3337⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R Z5131 u112 112),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z6374,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R Z2475 u64 64),Z7358,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3691⟩,⟨⟨(R Z914 u90 90),(R (R Z5397 u90 90) u112 112),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1817,Z6690,Z1817,Z1817⟩,⟨(R u117 Z2745 117),(R Z7672 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R (R Z4090 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4490,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1153,(R Z5736 u112 112),Z1153,Z1153⟩,⟨Z2028,Z6930,Z2028,Z2028⟩,Z3097⟩,⟨⟨(R u1 Z398 1),Z4926,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1394,Z6074,Z1394,Z1394⟩,⟨Z2247,(R Z7144 u64 64),Z2247,Z2247⟩,Z3427⟩,⟨⟨(R u16 Z709 16),(R (R Z5201 u90 90) u112 112),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨(R u91 Z1591 91),Z6469,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2610 u122 122),Z7502,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3787⟩,⟨⟨(R u4 Z978 4),(R Z5535 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),(R Z6742 u70 70),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2762 53),Z7735,(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4162 u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4595 u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1181,(R Z5801 u112 112),Z1181,Z1181⟩,⟨(R (R Z2077 u112 112) u120 120),Z7010,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u91 Z525 91),(R Z5022 u112 112),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1478,Z6142,Z1478,Z1478⟩,⟨(R Z2293 u112 112),Z7186,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3547⟩,⟨⟨Z749,(R Z5293 u112 112),Z749,Z749⟩,⟨Z1617,Z6538,Z1617,Z1617⟩,⟨Z2669,Z7554,Z2669,Z2669⟩,Z3854⟩,⟨⟨(R u68 Z1015 68),(R (R Z5601 u96 96) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1928,(R Z6800 u70 70),Z1928,Z1928⟩,⟨(R u53 Z2820 53),(R Z7795 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4390 u45 45) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1090,(R (R Z5639 u96 96) u120 120),Z1090,Z1090⟩,⟨Z1979,(R Z6846 u70 70),Z1979,Z1979⟩,⟨(R u57 Z2922 57),(R Z7841 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z301,(R Z4653 u112 112),Z301,Z301⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5852 u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R u106 Z2183 106) u122 122),Z7064,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,(R Z3258 u123 123)⟩,⟨⟨(R u14 Z602 14),(R (R Z5081 u90 90) u112 112),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u14 Z1510 14),Z6270,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2447,(R Z7331 u64 64),Z2447,Z2447⟩,Z3635⟩,⟨⟨(R u65 Z843 65),(R (R Z5356 u90 90) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,(R Z6650 u64 64),Z1782,Z1782⟩,⟨(R u53 Z2724 53),Z7650,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4448 u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1127 u70 70),(R Z5687 u112 112),(R Z1127 u70 70),(R Z1127 u70 70)⟩,⟨Z2012,(R (R Z6883 u64 64) u70 70),Z2012,Z2012⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z340 4),Z4682,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1372 91),(R Z5994 u70 70),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2220,Z7118,Z2220,Z2220⟩,Z3352⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R Z5158 u112 112),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R (R Z1551 u78 78) u90 90),Z6382,(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7384,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3727⟩,⟨⟨(R Z938 u27 27),(R Z5405 u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1827 4),(R Z6706 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2750 117),(R Z7677 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z4098⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4506,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1161,Z5746,Z1161,Z1161⟩,⟨Z2033,Z6964,Z2033,Z2033⟩,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u65 Z422 65),(R Z4972 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1419 u27 27),Z6090,(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨(R Z2264 u42 42),(R Z7157 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3489⟩,⟨⟨(R u16 Z713 16),(R Z5236 u96 96),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1595,Z6478,Z1595,Z1595⟩,⟨Z2634,Z7509,Z2634,Z2634⟩,Z3801⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5559 u45 45) u109 109) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),(R (R Z6747 u64 64) u70 70),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2786 117),Z7755,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z4182⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4606 u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1191,(R (R (R Z5820 u45 45) u109 109) u112 112),Z1191,Z1191⟩,⟨(R (R Z2081 u112 112) u120 120),Z7023,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3200⟩,⟨⟨(R u4 Z548 4),(R Z5036 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1490,Z6154,Z1490,Z1490⟩,⟨(R u14 Z2364 14),Z7232,(R u14 Z2364 14),(R u14 Z2364 14)⟩,Z3568⟩,⟨⟨(R Z753 u80 80),(R Z5303 u120 120),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R Z1628 u64 64),(R Z6568 u64 64),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2675,Z7576,Z2675,Z2675⟩,Z3861⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z5617 u45 45) u96 96) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1939,(R Z6819 u70 70),Z1939,Z1939⟩,⟨(R u117 Z2844 117),Z7801,(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R (R Z4264 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4410,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,(R (R Z5643 u96 96) u120 120),Z1101,Z1101⟩,⟨Z1990,(R (R Z6855 u64 64) u70 70),Z1990,Z1990⟩,⟨(R u121 Z2939 121),(R Z7850 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z316,(R (R Z4657 u112 112) u120 120),Z316,Z316⟩,⟨(R u121 Z1280 121),Z5861,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u106 Z2188 106) u122 122),Z7089,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,Z3291⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z5113,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u14 Z1514 14),Z6286,(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨(R (R Z2451 u109 109) u112 112),Z7339,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3645⟩,⟨⟨Z879,(R Z5372 u90 90),Z879,Z879⟩,⟨Z1796,Z6666,Z1796,Z1796⟩,⟨(R u117 Z2737 117),Z7657,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3954⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4465 u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1131,(R Z5704 u120 120),Z1131,Z1131⟩,⟨Z2018,Z6901,Z2018,Z2018⟩,(R u57 Z3011 57)⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z4702,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u91 Z1379 91),(R Z6010 u70 70),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2230,Z7131,Z2230,Z2230⟩,Z3359⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R (R Z5174 u112 112) u120 120),(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨Z1557,Z6422,Z1557,Z1557⟩,⟨Z2576,Z7393,Z2576,Z2576⟩,Z3758⟩,⟨⟨(R u91 Z954 91),(R (R (R Z5513 u45 45) u96 96) u109 109),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1834 4),(R Z6719 u70 70),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2754 53),Z7691,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z4116⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4528 u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1165,(R (R Z5791 u45 45) u109 109),Z1165,Z1165⟩,⟨Z2042,Z6980,Z2042,Z2042⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z430 65),(R Z4986 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,Z6102,Z1447,Z1447⟩,⟨(R Z2268 u42 42),Z7167,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3505⟩,⟨⟨Z723,(R Z5246 u96 96),Z723,Z723⟩,⟨Z1599,Z6494,Z1599,Z1599⟩,⟨Z2658,Z7516,Z2658,Z2658⟩,Z3823⟩,⟨⟨(R u68 Z999 68),(R Z5570 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1887 53),(R Z6769 u70 70),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R Z2805 u120 120),(R Z7762 u64 64),(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z4206⟩⟩,⟨⟨⟨Z175,(R (R (R Z4624 u45 45) u109 109) u112 112),Z175,Z175⟩,⟨Z1202,(R (R Z5825 u45 45) u109 109),Z1202,Z1202⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7035 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R Z3207 u122 122)⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z5042,(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1498,Z6178,Z1498,Z1498⟩,⟨Z2401,(R Z7256 u64 64),Z2401,Z2401⟩,Z3589⟩,⟨⟨Z757,(R (R Z5333 u90 90) u112 112),Z757,Z757⟩,⟨(R u65 Z1698 65),(R Z6600 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2681,Z7620,Z2681,Z2681⟩,Z3873⟩,⟨⟨(R u117 Z1056 117),(R (R (R Z5626 u45 45) u96 96) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1948,(R Z6826 u70 70),Z1948,Z1948⟩,⟨(R u117 Z2848 117),(R Z7807 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R (R (R Z4282 u45 45) u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4434 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1113,(R (R Z5649 u96 96) u120 120),Z1113,Z1113⟩,⟨Z2001,(R (R Z6868 u64 64) u70 70),Z2001,Z2001⟩,(R u121 Z2944 121)⟩,⟨⟨Z327,(R Z4666 u112 112),Z327,Z327⟩,⟨Z1305,(R Z5958 u70 70),Z1305,Z1305⟩,⟨Z2194,Z7101,Z2194,Z2194⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R Z651 u109 109),(R (R Z5120 u96 96) u112 112),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1518,Z6354,Z1518,Z1518⟩,⟨(R u16 Z2463 16),Z7347,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3675⟩,⟨⟨Z897,(R (R (R Z5391 u45 45) u90 90) u109 109),Z897,Z897⟩,⟨Z1813,Z6674,Z1813,Z1813⟩,⟨(R u117 Z2741 117),Z7663,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z4066⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4478,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1137,(R (R Z5730 u45 45) u109 109),Z1137,Z1137⟩,⟨Z2024,(R Z6916 u64 64),Z2024,Z2024⟩,(R Z3073 u64 64)⟩,⟨⟨(R u68 Z367 68),(R Z4908 u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z6026 u64 64) u70 70),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R Z2239 u123 123),(R Z7136 u64 64),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3386⟩,⟨⟨Z705,Z5186,Z705,Z705⟩,⟨Z1569,Z6442,Z1569,Z1569⟩,⟨Z2602,(R Z7397 u64 64),Z2602,Z2602⟩,Z3776⟩,⟨⟨Z966,(R Z5519 u96 96),Z966,Z966⟩,⟨(R u68 Z1848 68),(R Z6737 u70 70),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2758 53),(R Z7704 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z4142⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4590 u45 45) u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1177,(R Z5796 u112 112),Z1177,Z1177⟩,⟨Z2050,Z6994,Z2050,Z2050⟩,Z3158⟩,⟨⟨Z493,(R Z4995 u112 112),Z493,Z493⟩,⟨Z1472,Z6126,Z1472,Z1472⟩,⟨Z2276,(R Z7172 u64 64),Z2276,Z2276⟩,Z3531⟩,⟨⟨Z745,(R Z5261 u112 112),Z745,Z745⟩,⟨(R u16 Z1609 16),Z6518,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R Z2665 u123 123),Z7531,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3829⟩,⟨⟨(R u68 Z1008 68),(R (R Z5591 u96 96) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),(R Z6777 u70 70),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2809 53),(R Z7768 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4226 u112 112)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R (R Z4634 u45 45) u109 109) u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1211,(R (R Z5839 u112 112) u120 120),Z1211,Z1211⟩,⟨(R u106 Z2163 106),Z7043,(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z566 4),(R Z5053 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1502,Z6218,Z1502,Z1502⟩,⟨Z2410,(R Z7282 u64 64),Z2410,Z2410⟩,Z3609⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R (R (R (R Z5344 u45 45) u90 90) u96 96) u109 109),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R Z1734 u42 42),Z6614,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2707,Z7633,Z2707,Z2707⟩,Z3877⟩,⟨⟨(R u117 Z1064 117),(R (R (R Z5630 u45 45) u96 96) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1964,(R Z6830 u70 70),Z1964,Z1964⟩,⟨(R Z2881 u64 64),(R Z7817 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4294 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23833 ok23833)
