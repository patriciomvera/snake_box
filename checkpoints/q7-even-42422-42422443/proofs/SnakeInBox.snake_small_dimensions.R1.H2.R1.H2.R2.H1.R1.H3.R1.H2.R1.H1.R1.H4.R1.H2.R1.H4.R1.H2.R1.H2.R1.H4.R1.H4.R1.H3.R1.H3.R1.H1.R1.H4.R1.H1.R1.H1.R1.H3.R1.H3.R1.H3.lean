import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s32742 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260741) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 119858445107246) (lf 1400995) (lf 1400995)) (node (lf 44535388872717) (lf 1022425976460066828) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052578913616040) (lf 990899680093700116) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 16174686377) (lf 139652607492186) (lf 16174686377) (lf 16174686377)) (node (lf 14698569875) (lf 124809335013408) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488510992464) (lf 87971265249306) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161207443) (lf 16644087928) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119897) (lf 1144013269855010868) (lf 66524279119897) (lf 66524279119897)) (node (lf 190221619183642) (lf 127558584336488) (lf 190221619183642) (lf 190221619183642)) (node (lf 8121147495) (lf 8560181053094384680996) (lf 8121147495) (lf 8121147495))) (node (node (lf 1288063580436086798) (lf 125353251864660) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 13624729795) (lf 1080983764853276756) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 7674566188674247294990) (lf 1876069) (lf 1876069)) (node (lf 3416479) (lf 990906280519008326) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335431) (lf 3490127) (lf 1335431) (lf 1335431)) (node (lf 846773498378748044) (lf 131953475846196) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 130306960629901) (lf 1044959917650018318) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941675) (lf 990876590483390486) (lf 1941675) (lf 1941675))) (node (node (lf 9887797105876965343236) (lf 3449251) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538930286643) (lf 136355548954736) (lf 33538930286643) (lf 33538930286643)) (node (lf 122610110882003) (lf 1022421580158320678) (lf 122610110882003) (lf 122610110882003)) (node (lf 1085498367650955440) (lf 999917874867535898) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5838659603) (lf 1026916381478387758) (lf 5838659603) (lf 5838659603)) (node (lf 136901614280873) (lf 1135019264605585484) (lf 136901614280873) (lf 136901614280873)) (node (lf 139103053766861) (lf 990873291277369356) (lf 139103053766861) (lf 139103053766861)) (node (lf 66528305946681) (lf 122060556075056) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 8338730055520019054755) (lf 1035945568885194759) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 1144050653250650196) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 8560117990604973473806) (lf 1892455) (lf 1892455)) (node (lf 3195157) (lf 15571058792) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1613957) (lf 3211609) (lf 1613957) (lf 1613957)) (node (lf 91277957943849737030778894) (lf 14362001486) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434573) (lf 1044959918052671508) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389501005) (lf 90170020102166) (lf 8389501005) (lf 8389501005))) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 1026916379263664174) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061472918) (lf 16845766704) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007251) (lf 6936804522011184791584) (lf 2007251) (lf 2007251))) (node (node (lf 5973155865) (lf 1026919680013271092) (lf 5973155865) (lf 5973155865)) (node (lf 16980091061) (lf 9372026965513663807564) (lf 16980091061) (lf 16980091061)) (node (lf 139652943790294) (lf 127552744914956) (lf 139652943790294) (lf 139652943790294)) (node (lf 1121531562716496056) (lf 108864268189756) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10847144907794660253702) (lf 1144034160575987717) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 4899528773) (lf 8855464095949909688410) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243941) (lf 14899331086) (lf 62129454243941) (lf 62129454243941)) (lf 3277089))) (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 8781505959783715618958) (lf 16912449620) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1080987069898653896) (lf 1022407285701640218) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8523735143) (lf 108861718052886) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879456909) (lf 688135) (lf 11879456909) (lf 11879456909)) (node (lf 16577405079) (lf 8486529190285791756334) (lf 16577405079) (lf 16577405079)) (node (lf 103972048137830297449857048) (lf 1022431477910601798) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121131061) (lf 990900780410650656) (lf 8121131061) (lf 8121131061))) (node (node (lf 119857170497674) (lf 1035940073407561804) (lf 119857170497674) (lf 119857170497674)) (node (lf 12819308705) (lf 1144034160575987790) (lf 12819308705) (lf 12819308705)) (node (lf 123709890896033) (lf 999881590177972238) (lf 123709890896033) (lf 123709890896033)) (node (lf 1139548161054572732) (lf 14899724350) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3825606697) (lf 1135033558256893957) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 9298240002412830916708) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404873) (lf 7010501419716539875348) (lf 132506789404873) (lf 132506789404873)) (lf 3424565)))) (node (node (node (node (lf 155659) (lf 3227975) (lf 155659) (lf 155659)) (node (lf 11879669925) (lf 131953073193006) (lf 11879669925) (lf 11879669925)) (node (lf 12249124496039062568972) (lf 15234859020) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 892971) (lf 114359142055956) (lf 892971) (lf 892971))) (node (node (lf 9597722763) (lf 3457393) (lf 9597722763) (lf 9597722763)) (node (lf 16174686377) (lf 136354475212896) (lf 16174686377) (lf 16174686377)) (node (lf 12544182333624451366932) (lf 16845635616) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 13577312604388730732592) (lf 7674692296060883664922) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1220629) (lf 16912523388) (lf 1220629) (lf 1220629)) (node (lf 11511308765289616048152) (lf 8855473082258443518004) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610379350227) (lf 1859806) (lf 122610379350227) (lf 122610379350227)) (node (lf 7986798679) (lf 101166210285606) (lf 7986798679) (lf 7986798679))) (node (node (lf 6509830161) (lf 131950321729620) (lf 6509830161) (lf 6509830161)) (node (lf 55531042021443) (lf 1035953265466703956) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304280612) (lf 87970459942926) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211529) (lf 14899789894) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3342673) (lf 1597579) (lf 1597579)) (node (lf 1062952877562298508) (lf 13690847308) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8707854109071898132620) (lf 1022401787740766228) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958059) (lf 6493974572352735019030) (lf 1958059) (lf 1958059))) (node (node (lf 13758505101) (lf 3219847) (lf 13758505101) (lf 13758505101)) (node (lf 33538930286613) (lf 139654620758136) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110881943) (lf 1022431475763118118) (lf 122610110881943) (lf 122610110881943)) (node (lf 958547) (lf 14899429402) (lf 958547) (lf 958547))) (node (node (lf 14429642899) (lf 1080959575597105159) (lf 14429642899) (lf 14429642899)) (node (lf 4228358171) (lf 8486484170782192386124) (lf 4228358171) (lf 4228358171)) (node (lf 138553499295962) (lf 7674566187574735667212) (lf 138553499295962) (lf 138553499295962)) (node (lf 13872496543863466033208) (lf 103366441533496) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10773348927599102173188) (lf 1135024762163740677) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 56630687948871) (lf 9298140915524447191126) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563297027211302) (lf 7969849201842958352398) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3326229))) (node (node (node (lf 581639) (lf 3359067) (lf 581639) (lf 581639)) (node (lf 97318524477583) (lf 15435874382) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192781) (lf 1022405086409916438) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974509) (lf 999895884366217238) (lf 1974509) (lf 1974509))) (node (node (lf 5435957263) (lf 11678031918) (lf 5435957263) (lf 5435957263)) (node (lf 6936804533563976614036) (lf 8043744282121173909550) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106603593) (lf 1022435875017654328) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023635) (lf 8560118000500578123808) (lf 2023635) (lf 2023635))) (node (node (lf 14563877015) (lf 1116991671687872519) (lf 14563877015) (lf 14563877015)) (node (lf 516143) (lf 131948912214094) (lf 516143) (lf 516143)) (node (lf 193520556769312) (lf 999880490666328078) (lf 193520556769312) (lf 193520556769312)) (node (lf 2056411) (lf 14765490236) (lf 2056411) (lf 2056411))) (node (node (lf 127005338427555) (lf 1035953267547095140) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416069) (lf 9371981937213971415130) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755017) (lf 6789077440436839301140) (lf 66527500755017) (lf 66527500755017)) (lf 3260709))) (node (node (node (lf 1646727) (lf 3457381) (lf 1646727) (lf 1646727)) (node (lf 62125695688721) (lf 125358687682646) (lf 62125695688721) (lf 62125695688721)) (node (lf 1080987069898621072) (lf 1022431474957811738) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8523735087) (lf 118757322850326) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027202705) (lf 14362402902) (lf 14027202705) (lf 14027202705)) (node (lf 12819161239) (lf 9150620984139798331438) (lf 12819161239) (lf 12819161239)) (node (lf 136903762043081) (lf 1044959921408114758) (lf 136903762043081) (lf 136903762043081)) (node (lf 7852564565) (lf 999917875270189088) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214813719) (lf 1135019265209892940) (lf 2214813719) (lf 2214813719)) (node (lf 12685025441) (lf 1117019159478976590) (lf 12685025441) (lf 12685025441)) (node (lf 1013431976714764448) (lf 6789095451536813932558) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 210015244697710) (lf 7969930296323065118788) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 11879653543) (lf 1135039056419192944) (lf 11879653543) (lf 11879653543)) (node (lf 8560262142083443769540) (lf 9298276037806919712880) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803301) (lf 90169885884436) (lf 136905372803301) (lf 136905372803301)) (lf 3309881)))) (node (node (node (node (lf 548883) (lf 3391821) (lf 548883) (lf 548883)) (node (lf 12685025445) (lf 112162266251316) (lf 12685025445) (lf 12685025445)) (node (lf 121509793849485) (lf 1022405085873045518) (lf 121509793849485) (lf 121509793849485)) (node (lf 811083) (lf 127553281785876) (lf 811083) (lf 811083))) (node (node (lf 10403045515) (lf 3391859) (lf 10403045515) (lf 10403045515)) (node (lf 417827) (lf 131956697071716) (lf 417827) (lf 417827)) (node (lf 1761367) (lf 1022421580024102948) (lf 1761367) (lf 1761367)) (node (lf 132507057856721) (lf 990896381961420826) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10182981059645284720644) (lf 17046741118) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1515689) (lf 9372062981116543303732) (lf 1515689) (lf 1515689)) (node (lf 122610245001371) (lf 5903597691702104670220) (lf 122610245001371) (lf 122610245001371)) (node (lf 2040055) (lf 127554489745446) (lf 2040055) (lf 2040055))) (node (node (lf 123156108083344) (lf 138546787287045) (lf 123156108083344) (lf 123156108083344)) (node (lf 97926681079912863791333380) (lf 1080990361923141716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644005) (lf 7305658328797149446158) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326217) (lf 118761215164496) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3473749) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189349391) (lf 123158993305676) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523106831) (lf 1022413882368851988) (lf 44535523106831) (lf 44535523106831)) (node (lf 1663147) (lf 7305631311597431685142) (lf 1663147) (lf 1663147))) (node (node (lf 5301739535) (lf 3441021) (lf 5301739535) (lf 5301739535)) (node (lf 93091568025198314593337380) (lf 8412634127599762243630) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 1022418282294476848) (lf 118211661586583) (lf 118211661586583)) (node (lf 974899) (lf 90170691190816) (lf 974899) (lf 974899))) (node (node (lf 2214797335) (lf 1135002771930857479) (lf 2214797335) (lf 2214797335)) (node (lf 1414164371881738282) (lf 9371954907919625748556) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 123710025195735) (lf 96766418878476) (lf 123710025195735) (lf 123710025195735)) (node (lf 136905641238745) (lf 118759604551736) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12148088997) (lf 1008926172224684122) (lf 12148088997) (lf 12148088997)) (node (lf 127008023060679) (lf 8855464093750886432854) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143297191) (lf 104463134605326) (lf 131407143297191) (lf 131407143297191)) (lf 3293463))) (node (node (node (lf 1630343) (lf 3490139) (lf 1630343) (lf 1630343)) (node (lf 105015105904783) (lf 17046683726) (lf 105015105904783) (lf 105015105904783)) (node (lf 101553901350691461164236816) (lf 1022425977131155478) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16980484301) (lf 101165136543766) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288604689) (lf 12080021511) (lf 3288604689) (lf 3288604689)) (node (lf 9002857884217955877012) (lf 9298122879135705120814) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769429) (lf 16845832248) (lf 66526963769429) (lf 66526963769429)) (node (lf 1859795) (lf 990896382364074016) (lf 1859795) (lf 1859795))) (node (node (lf 12416458905) (lf 1144013269854748679) (lf 12416458905) (lf 12416458905)) (node (lf 1564847) (lf 1035945568885194830) (lf 1564847) (lf 1564847)) (node (lf 123710025212121) (lf 5903633721598635327502) (lf 123710025212121) (lf 123710025212121)) (node (lf 208915598835772) (lf 990906279982137406) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 1384489) (lf 1080989262411497479) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 9372081016405773746266) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738601) (lf 7010456383720266088468) (lf 66527500738601) (lf 66527500738601)) (lf 3359023))) (node (node (node (lf 1646725) (lf 3424615) (lf 1646725) (lf 1646725)) (node (lf 1450159) (lf 138552827412566) (lf 1450159) (lf 1450159)) (node (lf 6107603027) (lf 15234973722) (lf 6107603027) (lf 6107603027)) (node (lf 16175194287) (lf 6493974574551758274586) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812111379) (lf 15301910628) (lf 1812111379) (lf 1812111379)) (node (lf 855785096216887446) (lf 9298276001523035996206) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1117015867454570696) (lf 124809469624400) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712114405) (lf 14899478560) (lf 16712114405) (lf 16712114405))) (node (node (lf 4228128791) (lf 125353251864654) (lf 4228128791) (lf 4228128791)) (node (lf 104466222612640) (lf 1144046255204073550) (lf 104466222612640) (lf 104466222612640)) (node (lf 827491) (lf 7969687072256372719630) (lf 827491) (lf 827491)) (node (lf 1720444884563640382) (lf 114362363281476) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12416524453) (lf 1135043454465704056) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 1022399588180606988) (lf 6107553867) (lf 6107553867)) (node (lf 136904835899561) (lf 7010591491709087449108) (lf 136904835899561) (lf 136904835899561)) (lf 3473723)))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 1335429) (lf 1335429)) (node (lf 15906349233) (lf 119858847760436) (lf 15906349233) (lf 15906349233)) (node (lf 121510062301325) (lf 936826794463068174) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958125) (lf 7010456384819777716246) (lf 1958125) (lf 1958125))) (node (node (lf 13624369291) (lf 3252619) (lf 13624369291) (lf 13624369291)) (node (lf 12148170899) (lf 131956831289446) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419557713788998) (lf 1044959919126413348) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1085498367919587536) (lf 107762474844186) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 98966046916740) (lf 918829990421299246) (lf 98966046916740) (lf 98966046916740)) (node (lf 16711622809) (lf 1117004865827618892) (lf 16711622809) (lf 16711622809)) (node (lf 9224362949183415074970) (lf 78074720927756) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16577781975) (lf 107763951239216) (lf 16577781975) (lf 16577781975))) (node (node (lf 11208532131) (lf 139647037456468) (lf 11208532131) (lf 11208532131)) (node (lf 125907840344261) (lf 1117024657037197396) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229092) (lf 999895883829346318) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260685) (lf 14765719640) (lf 3260685) (lf 3260685)))) (node (node (node (lf 565253) (lf 3424599) (lf 565253) (lf 565253)) (node (lf 34637770711055) (lf 136353133035596) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920481182758518798) (lf 1022431474555158548) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8389533805) (lf 999887088273063958) (lf 8389533805) (lf 8389533805))) (node (node (lf 783705509597364358) (lf 3359103) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103916265447589) (lf 1035923578652573742) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571270) (lf 1022435874480783408) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13651122103079349665842) (lf 91270202834976) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3825410069) (lf 98964972666932) (lf 3825410069) (lf 3825410069)) (node (lf 1414164371210584090) (lf 9150621000632472748108) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 123160269373654) (lf 114358605185036) (lf 123160269373654) (lf 123160269373654)) (node (lf 1121531563521933528) (lf 127555697705016) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1368103) (lf 1080983766262743130) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 9371981935014948159574) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8781695141208057757862) (lf 114358739402766) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490079))) (node (node (node (lf 598033) (lf 3408225) (lf 598033) (lf 598033)) (node (lf 7010555477762724118670) (lf 15301640276) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085556881) (lf 124809469149206) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584211047) (lf 999903580947726358) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715087) (lf 638981) (lf 10805715087) (lf 10805715087)) (node (lf 12819308711) (lf 9150566940944269787182) (lf 12819308711) (lf 12819308711)) (node (lf 66526963769417) (lf 972881979761164350) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007157) (lf 7674728328156437577760) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 981896877879017548) (lf 1269787) (lf 1269787)) (node (lf 12819341497) (lf 1035947767908483150) (lf 12819341497) (lf 12819341497)) (node (lf 123710025179297) (lf 7231799294908138962958) (lf 123710025179297) (lf 123710025179297)) (node (lf 139104664527069) (lf 999917877283455038) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7046766631) (lf 1144039658604183652) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 9372026976508780085344) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404901) (lf 6936696429023057936404) (lf 132506789404901) (lf 132506789404901)) (lf 3211569))) (node (node (node (lf 1384601) (lf 3359083) (lf 1384601) (lf 1384601)) (node (lf 11879702673) (lf 126458467762266) (lf 11879702673) (lf 11879702673)) (node (lf 14698602707) (lf 1022413883174158368) (lf 14698602707) (lf 14698602707)) (node (lf 1144046262788341934) (lf 7674566195271317061658) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12013707411) (lf 16107044869) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287171734) (lf 1080962874132250676) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9150593986187843141784) (lf 124809469689944) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16443547829) (lf 7010591500505180471332) (lf 16443547829) (lf 16443547829))) (node (node (lf 4228079631) (lf 138546787237893) (lf 4228079631) (lf 4228079631)) (node (lf 4765294659) (lf 1035945568885194836) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 6493974567954688507918) (lf 1876195) (lf 1876195)) (node (lf 1148555360443678910) (lf 1044956072983199812) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 15637881001) (lf 112161863598126) (lf 15637881001) (lf 15637881001)) (node (lf 13758980235) (lf 1022408384273760268) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063144) (lf 7010609506107596963860) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3547567))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 90119) (lf 90119)) (node (lf 1400971) (lf 123156980039726) (lf 1400971) (lf 1400971)) (node (lf 12249124497688531386436) (lf 1022431474018287628) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909421) (lf 107762072190996) (lf 909421) (lf 909421))) (node (node (lf 1006739467) (lf 3375473) (lf 1006739467) (lf 1006739467)) (node (lf 1450129) (lf 125359358771296) (lf 1450129) (lf 1450129)) (node (lf 48933972369477) (lf 124809469231136) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577312605488510992432) (lf 90170288537626) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013756563) (lf 16643981319) (lf 12013756563) (lf 12013756563)) (node (lf 1405154423310975000) (lf 8486529193584326639668) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 190221619118106) (lf 1802339) (lf 190221619118106) (lf 190221619118106)) (node (lf 8121147479) (lf 118758262374436) (lf 8121147479) (lf 8121147479))) (node (node (lf 1288063580033433614) (lf 125353386082388) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 14161600707) (lf 1135026961187029076) (lf 14161600707) (lf 14161600707)) (node (lf 59930430971941) (lf 7969714093854136991758) (lf 59930430971941) (lf 59930430971941)) (node (lf 3514795) (lf 114362497499206) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (node (lf 1062952877965000868) (lf 136351522422836) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 8707854109071898132676) (lf 15234875406) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958115) (lf 999883789738131478) (lf 1958115) (lf 1958115))) (node (node (lf 1207006482650996740) (lf 3473785) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 31339638579237) (lf 138554572243056) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748119) (lf 1022424878693253158) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085497268139327664) (lf 118757591285786) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10256777027746147745798) (lf 1035923580733145134) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 136901614280857) (lf 8486466156383682871372) (lf 136901614280857) (lf 136901614280857)) (node (lf 139103322218701) (lf 82472767504396) (lf 139103322218701) (lf 139103322218701)) (node (lf 66527500640313) (lf 14765391920) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1351717) (lf 1080981567239487574) (lf 1351717) (lf 1351717)) (node (lf 1026932878649892996) (lf 1144052852273938516) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731273252903) (lf 101164599672846) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227925) (lf 15571075176) (lf 3227925) (lf 3227925)))) (node (node (node (lf 122887) (lf 3227993) (lf 122887) (lf 122887)) (node (lf 97318524510375) (lf 14630469710) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535523155985) (lf 15234924564) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175177957) (lf 6789149499130388987926) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140973581) (lf 3506559) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025301) (lf 1080959575597416494) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 1022425979412856888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007219) (lf 7969822190140798730272) (lf 2007219) (lf 2007219))) (node (node (lf 10268893333) (lf 1026919677798285319) (lf 10268893333) (lf 10268893333)) (node (lf 2072765) (lf 9298276018015710412876) (lf 2072765) (lf 2072765)) (node (lf 1843297) (lf 5534689832924518449166) (lf 1843297) (lf 1843297)) (node (lf 1121530463204868280) (lf 114361826410556) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 11745435815) (lf 1144034160575987719) (lf 11745435815) (lf 11745435815)) (node (lf 5436416071) (lf 8855473103149164445786) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755045) (lf 127552879132686) (lf 66527500755045) (lf 66527500755045)) (lf 3293473))) (node (node (node (lf 1187975) (lf 3375461) (lf 1187975) (lf 1187975)) (node (lf 8781505959233624260750) (lf 17046683732) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1008921229187940496) (lf 1022408385213284378) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7449927759) (lf 990906277297782806) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940557) (lf 1106004) (lf 14026940557) (lf 14026940557)) (node (lf 12819259559) (lf 8855464071760653877294) (lf 12819259559) (lf 12819259559)) (node (lf 123709622509769) (lf 1022435875957178438) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389566565) (lf 108862389141536) (lf 8389566565) (lf 8389566565))) (node (node (lf 14631002258) (lf 1035940073541779532) (lf 14631002258) (lf 14631002258)) (node (lf 12819243169) (lf 1117015860944044110) (lf 12819243169) (lf 12819243169)) (node (lf 123709622460577) (lf 82472901722126) (lf 123709622460577) (lf 123709622460577)) (node (lf 1139548160517701820) (lf 127556100358206) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 7046832169) (lf 1135033558861054054) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 9372026978707803340900) (lf 14564335817) (lf 14564335817)) (node (lf 132506789404841) (lf 7231862348601457147924) (lf 132506789404841) (lf 132506789404841)) (lf 3211577)))) (node (node (node (node (lf 286731) (lf 3293511) (lf 286731) (lf 286731)) (node (lf 12685025451) (lf 136351119769646) (lf 12685025451) (lf 12685025451)) (node (lf 12249124497688531337228) (lf 1022398488803180558) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 909411) (lf 118757188632596) (lf 909411) (lf 909411))) (node (node (lf 10403029131) (lf 3482023) (lf 10403029131) (lf 10403029131)) (node (lf 16174686353) (lf 138553498501216) (lf 16174686353) (lf 16174686353)) (node (lf 12544308436063486623764) (lf 1022408385884373028) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132507192074449) (lf 103364428267546) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10182836929063844724740) (lf 16912449543) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1515701) (lf 9150620987438333214772) (lf 1515701) (lf 1515701)) (node (lf 122610379350219) (lf 2056414) (lf 122610379350219) (lf 122610379350219)) (node (lf 17114800375) (lf 103365233573926) (lf 17114800375) (lf 17114800375))) (node (node (lf 1297089471455625232) (lf 131950455947348) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 55531042054213) (lf 1080989262411497556) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076771388835266596) (lf 999889286759481358) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227913) (lf 127556637229126) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 1062952877964951692) (lf 13690896460) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 8707854107422429315212) (lf 1022405086275698708) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859787) (lf 6789122477532624715798) (lf 1859787) (lf 1859787))) (node (node (lf 918813498284261508) (lf 3375485) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638464533) (lf 139654889193596) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415303) (lf 1022435873809694758) (lf 135804250415303) (lf 135804250415303)) (node (lf 958515) (lf 127553684439066) (lf 958515) (lf 958515))) (node (node (lf 963853893275631750) (lf 1116988374025961518) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094058539) (lf 9150566957436944203852) (lf 4094058539) (lf 4094058539)) (node (lf 1135030266232520908) (lf 990879888347234316) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 113643491687329514818043960) (lf 7969849224932702535736) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12148056227) (lf 1135024762768031830) (lf 12148056227) (lf 12148056227)) (node (lf 98530627489893313900199942) (lf 8486511197877514797142) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 990896381156114446) (lf 131407277777095) (lf 131407277777095)) (lf 3162391))) (node (node (node (lf 1171591) (lf 3391835) (lf 1171591) (lf 1171591)) (node (lf 131403519221927) (lf 16107044942) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843418129) (lf 1022407285433204758) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980484325) (lf 96767089967126) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214731789) (lf 11678048302) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424759972) (lf 8412679163596036030510) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882133) (lf 124809469427768) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023603) (lf 101165807632416) (lf 2023603) (lf 2023603))) (node (node (lf 10805780629) (lf 1135006071070359604) (lf 10805780629) (lf 10805780629)) (node (lf 8523341871) (lf 136347495596110) (lf 8523341871) (lf 8523341871)) (node (lf 193520556703776) (lf 8559955861018387841038) (lf 193520556703776) (lf 193520556703776)) (node (lf 2072701) (lf 14899707964) (lf 2072701) (lf 2072701))) (node (node (lf 15503515811) (lf 1035953267681312868) (lf 15503515811) (lf 15503515811)) (node (lf 5973286981) (lf 9150666044325327929434) (lf 5973286981) (lf 5973286981)) (node (lf 66527500754985) (lf 7010438369321756573716) (lf 66527500754985) (lf 66527500754985)) (lf 3309861))) (node (node (node (lf 1187973) (lf 3506533) (lf 1187973) (lf 1187973)) (node (lf 1369121227842846736) (lf 126458199326806) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8855446076609772716176) (lf 1022435873004388378) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7449731119) (lf 14765178902) (lf 7449731119) (lf 7449731119))) (node (node (lf 7674638256168252850316) (lf 14630838362) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16577454247) (lf 9150666020136072118318) (lf 16577454247) (lf 16577454247)) (node (lf 136903762043033) (lf 1022435876628267088) (lf 136903762043033) (lf 136903762043033)) (node (lf 7852564533) (lf 118757993938976) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214813711) (lf 1144026464598868044) (lf 2214813711) (lf 2214813711)) (node (lf 12416589985) (lf 1135033558256894030) (lf 12416589985) (lf 12416589985)) (node (lf 1013431976714698912) (lf 7010456380421731205134) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1720444884563640382) (lf 990906280384790596) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12416524455) (lf 1135039055815114759) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 9372081028500401651824) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 6789149498030877360148) (lf 132506789388489) (lf 132506789388489)) (lf 3359035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440973) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879620749) (lf 12080234548) (lf 11879620749) (lf 11879620749)) (node (lf 121510062301381) (lf 1022408384407977998) (lf 121510062301381) (lf 121510062301381)) (node (lf 811051) (lf 5903651740395191353366) (lf 811051) (lf 811051))) (node (node (lf 11476787339) (lf 3424627) (lf 11476787339) (lf 11476787339)) (node (lf 417811) (lf 136354743648356) (lf 417811) (lf 417811)) (node (lf 48934106587207) (lf 936838889090973732) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507057856689) (lf 999903581216161818) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 810731505810817156) (lf 17046683655) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515673) (lf 9372080995515052818484) (lf 1515673) (lf 1515673)) (node (lf 9224371956933029675210) (lf 6493893502061884063756) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114783975) (lf 101166881374256) (lf 17114783975) (lf 17114783975))) (node (node (lf 2617548835) (lf 138547391594580) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115941660810297348) (lf 1117019159478976596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474179749) (lf 7674593210272011567118) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178765) (lf 14765654096) (lf 3178765) (lf 3178765)))) (node (node (node (lf 106501) (lf 3490133) (lf 106501) (lf 106501)) (node (lf 34637904994343) (lf 125358016593996) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920481182758551622) (lf 855765299705135124) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9224444023323630321834) (lf 7674566193072293806102) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5301985295) (lf 3473789) (lf 5301985295) (lf 5301985295)) (node (lf 93091568025196665124454420) (lf 9150503890549486485550) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976533143) (lf 1022424879364341808) (lf 122609976533143) (lf 122609976533143)) (node (lf 811091) (lf 6789149504627947126816) (lf 811091) (lf 811091))) (node (node (lf 3825410071) (lf 1144009971790233646) (lf 3825410071) (lf 3825410071)) (node (lf 1414164371881738266) (lf 8855464088253328293964) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 140202833862875) (lf 101164465455116) (lf 140202833862875) (lf 140202833862875)) (node (lf 136905641238713) (lf 122060556140600) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15369314469) (lf 1026940570868416602) (lf 15369314469) (lf 15369314469)) (node (lf 127008023044291) (lf 9150611998930776129622) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 999906878945787918) (lf 135805189808295) (lf 135805189808295)) (lf 3326231))) (node (node (node (lf 335879) (lf 3539291) (lf 335879) (lf 335879)) (node (lf 105015105872015) (lf 14362001492) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709085556937) (lf 1022431474689376278) (lf 123709085556937) (lf 123709085556937)) (node (lf 2072813) (lf 103364159832086) (lf 2072813) (lf 2072813))) (node (node (lf 5436088337) (lf 12080701492) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424645268) (lf 9371909855430677545006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287332377) (lf 15235252284) (lf 53332287332377) (lf 53332287332377)) (node (lf 1859763) (lf 999903581618815008) (lf 1859763) (lf 1859763))) (node (node (lf 14563942553) (lf 112159112151116) (lf 14563942553) (lf 14563942553)) (node (lf 2089151) (lf 1080981565829988430) (lf 2089151) (lf 2089151)) (node (lf 123710025212113) (lf 6493929531958414721038) (lf 123710025212113) (lf 123710025212113)) (node (lf 208915598770236) (lf 999913479236878398) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 2751782949) (lf 1117018060839911524) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 9150621011627589025888) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642313) (lf 84672327663636) (lf 66528037642313) (lf 66528037642313)) (lf 3408175))) (node (node (node (lf 1253521) (lf 3457383) (lf 1253521) (lf 1253521)) (node (lf 16174686383) (lf 139652339056726) (lf 16174686383) (lf 16174686383)) (node (lf 6107619411) (lf 16845586458) (lf 6107619411) (lf 6107619411)) (node (lf 17114718439) (lf 6789122479731647971354) (lf 17114718439) (lf 17114718439))) (node (node (lf 3422724115) (lf 15301927012) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974287270054) (lf 9372080992216517935150) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1008925627905540248) (lf 1044959922079203408) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16712114357) (lf 127554087092256) (lf 16712114357) (lf 16712114357))) (node (node (lf 4228128783) (lf 126452763508814) (lf 4228128783) (lf 4228128783)) (node (lf 104466222547104) (lf 1135043453861691470) (lf 104466222547104) (lf 104466222547104)) (node (lf 843875) (lf 990876589946519566) (lf 843875) (lf 843875)) (node (lf 140204310388959) (lf 999917877686108228) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15637749925) (lf 1144050653250650119) (lf 15637749925) (lf 15637749925)) (node (lf 6107521091) (lf 1022401787203895308) (lf 6107521091) (lf 6107521091)) (node (lf 136905372803273) (lf 7969822183543728963604) (lf 136905372803273) (lf 136905372803273)) (lf 3506491)))) (node (node (node (node (lf 1597573) (lf 3408207) (lf 1597573) (lf 1597573)) (node (lf 15906250893) (lf 123157382692916) (lf 15906250893) (lf 15906250893)) (node (lf 130306155323533) (lf 1022431474152505358) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941731) (lf 7231817313704694988822) (lf 1941731) (lf 1941731))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466531) (lf 136354877866086) (lf 1466531) (lf 1466531)) (node (lf 12618104419557713788950) (lf 15235055652) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1085498367919587504) (lf 108861986488346) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 98966248267908) (lf 95666437734446) (lf 98966248267908) (lf 98966248267908)) (node (lf 12416622761) (lf 1135019264605536332) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956382669815962) (lf 5903624713299868942348) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023655) (lf 108863462883376) (lf 2023655) (lf 2023655))) (node (node (lf 11476967587) (lf 981902375437156438) (lf 11476967587) (lf 11476967587)) (node (lf 918844288368394372) (lf 1135039055815114836) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8707908163813707907236) (lf 8560081961807954444302) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326221) (lf 14899937368) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1155205) (lf 3473751) (lf 1155205) (lf 1155205)) (node (lf 91277957943850287122169894) (lf 138552156323916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920480632667160590) (lf 1022435872601735188) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584194637) (lf 87970996813846) (lf 7584194637) (lf 7584194637))) (node (node (lf 79174434898054) (lf 3383707) (lf 79174434898054) (lf 79174434898054)) (node (lf 103916265447573) (lf 1080959575597367342) (lf 103916265447573) (lf 103916265447573)) (node (lf 8191327264458147414166) (lf 124809335144496) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023669) (lf 7674638256163890004000) (lf 2023669) (lf 2023669))) (node (node (lf 5972893717) (lf 98961684070407) (lf 5972893717) (lf 5972893717)) (node (lf 1548349) (lf 9298194953222417596492) (lf 1548349) (lf 1548349)) (node (lf 1144037465621479638) (lf 118756651761676) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1121531563521933496) (lf 104466221613116) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 56628003282983) (lf 1135026961187028997) (lf 56628003282983) (lf 56628003282983)) (node (lf 1035945575462789254) (lf 9298239994716249522262) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9076843046387410583718) (lf 999917874062229518) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522847))) (node (node (node (lf 335897) (lf 3440993) (lf 335897) (lf 335897)) (node (lf 8781505959783715651750) (lf 15435874388) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579089) (lf 1044959918186889238) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523751535) (lf 8560145016600784257046) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456911) (lf 638983) (lf 11879456911) (lf 11879456911)) (node (lf 12819308695) (lf 9298140893534214635566) (lf 12819308695) (lf 12819308695)) (node (lf 103971162662587912732344344) (lf 1044959920871243838) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8389599349) (lf 990899680899006496) (lf 8389599349) (lf 8389599349))) (node (node (lf 221195) (lf 981896878013235276) (lf 221195) (lf 221195)) (node (lf 12819341489) (lf 1080983764853276750) (lf 12819341489) (lf 12819341489)) (node (lf 123710025113761) (lf 7305586271203111387150) (lf 123710025113761) (lf 123710025113761)) (node (lf 139104664395965) (lf 118760007204926) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3288670245) (lf 1144039658738401380) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 8855473108646722584676) (lf 15638012103) (lf 15638012103)) (node (lf 136904835916005) (lf 7969714097152671875092) (lf 136904835916005) (lf 136904835916005)) (lf 3244337))) (node (node (node (lf 1646745) (lf 3391851) (lf 1646745) (lf 1646745)) (node (lf 16174686383) (lf 131956025983066) (lf 16174686383) (lf 16174686383)) (node (lf 14430134467) (lf 1022425977802244128) (lf 14430134467) (lf 14430134467)) (node (lf 1974385) (lf 7969714100451206758426) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 16107217008) (lf 14161191059) (lf 14161191059)) (node (lf 1107989973884518550) (lf 981883680853753908) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1117015867454455960) (lf 1044959922616074328) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1135043461982748852) (lf 7010609514903689986084) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 4228046863) (lf 138547391594574) (lf 4228046863) (lf 4228046863)) (node (lf 5570617411) (lf 1080981565829988436) (lf 5570617411) (lf 5570617411)) (node (lf 1892579) (lf 6789122473134578204686) (lf 1892579) (lf 1892579)) (node (lf 1148555360443547838) (lf 14765555780) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1400875) (lf 11677581358) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 1022418279878557708) (lf 14698504387) (lf 14698504387)) (node (lf 8855486620552901755048) (lf 999902481301864468) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3178821))))) (node (node (node (node (node (lf 155655) (lf 3162439) (lf 155655) (lf 155655)) (node (lf 11745452195) (lf 125356003328046) (lf 11745452195) (lf 11745452195)) (node (lf 12248998395249496195084) (lf 1022435872064864268) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 893027) (lf 8560181044298291658772) (lf 893027) (lf 893027))) (node (node (lf 1812045835) (lf 3408241) (lf 1812045835) (lf 1812045835)) (node (lf 1974449) (lf 126458870415456) (lf 1974449) (lf 1974449)) (node (lf 48933972254741) (lf 1044959918857977888) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312605488510795824) (lf 96767358402586) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161240211) (lf 16644104312) (lf 14161240211) (lf 14161240211)) (node (lf 11511308765289616048152) (lf 8855464075059188760628) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1558295504352788506) (lf 1859804) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 8523800679) (lf 127554355527716) (lf 8523800679) (lf 8523800679))) (node (node (lf 1318945) (lf 126452763508820) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 1080987063388209236) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 990879888481452046) (lf 57731139018789) (lf 57731139018789)) (node (lf 3383707) (lf 122060556255302) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3244369) (lf 1204363) (lf 1204363)) (node (lf 1062946280492531852) (lf 138550545711156) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8117504253868195217548) (lf 16845488142) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056431) (lf 8559982887014198624278) (lf 2056431) (lf 2056431))) (node (node (lf 9731940491) (lf 3506553) (lf 9731940491) (lf 9731940491)) (node (lf 31339638579221) (lf 139654083887216) (lf 31339638579221) (lf 31339638579221)) (node (lf 122610110881991) (lf 1022425978204897318) (lf 122610110881991) (lf 122610110881991)) (node (lf 974965) (lf 122060555894810) (lf 974965) (lf 974965))) (node (node (lf 118207768879251) (lf 1080959575597105157) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622825) (lf 9150548943038434689100) (lf 16711622825) (lf 16711622825)) (node (lf 1135030266232520908) (lf 84671790792716) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 13872496543863466164312) (lf 14899609648) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 55528894308389) (lf 1080981565829988359) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 8486484176279750525014) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 8560136005003482988558) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277077))) (node (node (node (lf 188423) (lf 3277145) (lf 188423) (lf 188423)) (node (lf 97318524510351) (lf 15033172046) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412361) (lf 16845537300) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980517101) (lf 7305658333195195957270) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214731791) (lf 3539327) (lf 2214731791) (lf 2214731791)) (node (lf 103915996881045) (lf 1116988373153251374) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 936849884207251512) (lf 1777753) (lf 1777753)) (node (lf 2056439) (lf 990893083829141536) (lf 2056439) (lf 2056439))) (node (node (lf 10805780631) (lf 1035926879268028468) (lf 10805780631) (lf 10805780631)) (node (lf 16980091061) (lf 9372081008709192351820) (lf 16980091061) (lf 16980091061)) (node (lf 53332287299617) (lf 5682263785514463297550) (lf 53332287299617) (lf 53332287299617)) (node (lf 2072827) (lf 999917877149237308) (lf 2072827) (lf 2072827))) (node (node (lf 15503532199) (lf 1144034161180262490) (lf 15503532199) (lf 15503532199)) (node (lf 5973286983) (lf 9150621008329054142554) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498665) (lf 5682272796012252938260) (lf 57731273498665) (lf 57731273498665)) (lf 3178789))) (node (node (node (lf 1253511) (lf 3391845) (lf 1253511) (lf 1253511)) (node (lf 1450033) (lf 119861129461846) (lf 1450033) (lf 1450033)) (node (lf 1080978823225868432) (lf 1130507970409906202) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7449927727) (lf 114359276273686) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879587985) (lf 14362001413) (lf 11879587985) (lf 11879587985)) (node (lf 12819259543) (lf 9371972905825460846638) (lf 12819259543) (lf 12819259543)) (node (lf 136904298930391) (lf 124809335324742) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389566549) (lf 990906277968871456) (lf 8389566549) (lf 8389566549))) (node (node (lf 14631002250) (lf 1080976069681348684) (lf 14631002250) (lf 14631002250)) (node (lf 12685090993) (lf 1035953265466703950) (lf 12685090993) (lf 12685090993)) (node (lf 1013431976714764496) (lf 5903651735997144842254) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 9335178535360133824700) (lf 999907982081310788) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7046897705) (lf 1135033558256893959) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 9298240003512342544486) (lf 15638077641) (lf 15638077641)) (node (lf 136904835915977) (lf 990882087907393556) (lf 136904835915977) (lf 136904835915977)) (lf 3227961)))) (node (node (node (node (lf 548875) (lf 3342663) (lf 548875) (lf 548875)) (node (lf 11879669901) (lf 138550143057966) (lf 11879669901) (lf 11879669901)) (node (lf 114912724082829) (lf 1022399588314824718) (lf 114912724082829) (lf 114912724082829)) (node (lf 909387) (lf 14765162516) (lf 909387) (lf 909387))) (node (node (lf 11476770955) (lf 3506545) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 139653010145376) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 1022413883442593828) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507192074417) (lf 7674701303260138422298) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10182981044251920580612) (lf 16912539772) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416622761) (lf 9150666023434607001652) (lf 12416622761) (lf 12416622761)) (node (lf 122610379350171) (lf 15570108515) (lf 122610379350171) (lf 122610379350171)) (node (lf 16712130791) (lf 104464745218086) (lf 16712130791) (lf 16712130791))) (node (node (lf 15100813465) (lf 136348368306260) (lf 15100813465) (lf 15100813465)) (node (lf 55531042086981) (lf 1117018059967332436) (lf 55531042086981) (lf 55531042086981)) (node (lf 134706081112293) (lf 8560027918612425900046) (lf 134706081112293) (lf 134706081112293)) (node (lf 3260681) (lf 990910679236673616) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 117661435084876) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 1022407285298987028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859755) (lf 7010483406417541988374) (lf 1859755) (lf 1859755))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 33538661720085) (lf 810743596075876398) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 1044959919260631078) (lf 119311441649815) (lf 119311441649815)) (node (lf 974947) (lf 6789140497428692369440) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 1116988373152940039) (lf 1253401) (lf 1253401)) (node (lf 4094058523) (lf 9371927886321861476428) (lf 4094058523) (lf 4094058523)) (node (lf 138553297944780) (lf 87970325725196) (lf 138553297944780) (lf 138553297944780)) (node (lf 13872496542763149099064) (lf 104465953177656) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 15369281699) (lf 1135024762163740679) (lf 15369281699) (lf 15369281699)) (node (lf 98531217785703672605851654) (lf 9371954913417183887446) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 999903580410855438) (lf 131407277777063) (lf 131407277777063)) (lf 3227927))) (node (node (node (lf 1237127) (lf 3440987) (lf 1237127) (lf 1237127)) (node (lf 105015240155279) (lf 16643981390) (lf 105015240155279) (lf 105015240155279)) (node (lf 101553310987325458780586000) (lf 1022408384944848918) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906676941) (lf 6936804516513626652694) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473613) (lf 12080021509) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 8855401021365870575662) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769431) (lf 1044959920468590648) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056419) (lf 103364830920736) (lf 2056419) (lf 2056419))) (node (node (lf 12416393365) (lf 1144013269854748677) (lf 12416393365) (lf 12416393365)) (node (lf 1040447) (lf 138546787287118) (lf 1040447) (lf 1040447)) (node (lf 1585320401054597152) (lf 81373390077966) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 208915598835820) (lf 127555966140476) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 15503581351) (lf 1080989262411497477) (lf 15503581351) (lf 15503581351)) (node (lf 7047028805) (lf 9298239996915272777818) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642341) (lf 82473304375316) (lf 66528037642341) (lf 66528037642341)) (lf 3162407))) (node (node (node (lf 1253509) (lf 3359079) (lf 1253509) (lf 1253509)) (node (lf 11216124826914795094032) (lf 131955757547606) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728595) (lf 138003608715290) (lf 1728595) (lf 1728595)) (node (lf 16175194343) (lf 14899396630) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 15033491552) (lf 1204243) (lf 1204243)) (node (lf 16577454231) (lf 9298239972726016966702) (lf 16577454231) (lf 16577454231)) (node (lf 136904298930377) (lf 124809335406672) (lf 136904298930377) (lf 136904298930377)) (node (lf 7852433461) (lf 122060555943968) (lf 7852433461) (lf 7852433461))) (node (node (lf 4228128795) (lf 9060384846) (lf 4228128795) (lf 4228128795)) (node (lf 855787295642878112) (lf 1144040757645852750) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1013431976446263456) (lf 7231817309306648477710) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 210015244697662) (lf 999913479639531588) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 15637749927) (lf 1144046255204073479) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 1022395190134030348) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388457) (lf 91269397528596) (lf 132506789388457) (lf 132506789388457)) (lf 3391803)))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 1138821) (lf 1138821)) (node (lf 15906250917) (lf 12080283700) (lf 15906250917) (lf 15906250917)) (node (lf 114912724033677) (lf 1022413881966198798) (lf 114912724033677) (lf 114912724033677)) (node (lf 614443) (lf 6493947550754970746902) (lf 614443) (lf 614443))) (node (node (lf 13624270987) (lf 3473779) (lf 13624270987) (lf 13624270987)) (node (lf 1482931) (lf 138553766936676) (lf 1482931) (lf 1482931)) (node (lf 48934106587159) (lf 1022435873675477028) (lf 48934106587159) (lf 48934106587159)) (node (lf 132507057660081) (lf 8560145018799807512602) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 83572884127876) (lf 17046757502) (lf 83572884127876) (lf 83572884127876)) (node (lf 2039993) (lf 1035940071326990412) (lf 2039993) (lf 2039993)) (node (lf 9224371956933029675162) (lf 7674485122781442850828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114783959) (lf 103365904662576) (lf 17114783959) (lf 17114783959))) (node (node (lf 2885984291) (lf 138546787287047) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115943860034904068) (lf 1135033558256894036) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 134705543946405) (lf 8560036925811680657422) (lf 134705543946405) (lf 134705543946405)) (node (lf 3195149) (lf 14899871824) (lf 3195149) (lf 3195149)))) (node (node (node (lf 172037) (lf 3359063) (lf 172037) (lf 172037)) (node (lf 26941189316623) (lf 126457528238156) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364581849158054887438) (lf 1022425976996937748) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1941613) (lf 7969714098252183502870) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723237347941498886) (lf 3506557) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101716973740197) (lf 963865983540903982) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068439) (lf 1022425978875985968) (lf 135804653068439) (lf 135804653068439)) (node (lf 811059) (lf 7305658338692754096160) (lf 811059) (lf 811059))) (node (node (lf 5972893719) (lf 918833288956182580) (lf 5972893719) (lf 5972893719)) (node (lf 1414164371881672730) (lf 9371972922318135263308) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 140202833862871) (lf 103363488743436) (lf 140202833862871) (lf 140202833862871)) (node (lf 136905641107641) (lf 14765457464) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15369412773) (lf 1035947769988956250) (lf 15369412773) (lf 15369412773)) (node (lf 963880284776317062) (lf 8855473100950141190230) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076870068535266394310) (lf 107761669537806) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359007))) (node (node (node (lf 204817) (lf 3318163) (lf 204817) (lf 204817)) (node (lf 131403384938639) (lf 14630469716) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178579145) (lf 1022435872735952918) (lf 132505178579145) (lf 132505178579145)) (node (lf 1941709) (lf 7969849206241004863510) (lf 1941709) (lf 1941709))) (node (node (lf 5436219409) (lf 13690830855) (lf 5436219409) (lf 5436219409)) (node (lf 12819308723) (lf 8412697177994545545262) (lf 12819308723) (lf 12819308723)) (node (lf 66526426865737) (lf 16845865020) (lf 66526426865737) (lf 66526426865737)) (node (lf 1728691) (lf 104464342564896) (lf 1728691) (lf 1728691))) (node (node (lf 14564139161) (lf 112159246368844) (lf 14564139161) (lf 14564139161)) (node (lf 17114325167) (lf 1135024762163740750) (lf 17114325167) (lf 17114325167)) (node (lf 123710025212065) (lf 6789077437138304417806) (lf 123710025212065) (lf 123710025212065)) (node (lf 1711436585663037500) (lf 114361960628286) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 3288670247) (lf 1117018059967332359) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 9371981940512506298464) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642281) (lf 6051252713483388846100) (lf 66528037642281) (lf 66528037642281)) (lf 3457327))) (node (node (node (lf 1384593) (lf 3506535) (lf 1384593) (lf 1384593)) (node (lf 11879702697) (lf 123159932829786) (lf 11879702697) (lf 11879702697)) (node (lf 5839151171) (lf 1022407286104293408) (lf 5839151171) (lf 5839151171)) (node (lf 16040911023) (lf 7010483408616565243930) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 15436128358) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974287270038) (lf 918833285667848244) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1117015867454570648) (lf 15235416144) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16980549861) (lf 7674593222366639472676) (lf 16980549861) (lf 16980549861))) (node (node (lf 1812127759) (lf 131950321729614) (lf 1812127759) (lf 1812127759)) (node (lf 104465954111648) (lf 1144052852273938510) (lf 104465954111648) (lf 104465954111648)) (node (lf 811075) (lf 999883789201260558) (lf 811075) (lf 811075)) (node (lf 140203773386943) (lf 8560262135479863541828) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12416589993) (lf 1144052852743716988) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 1022405085738827788) (lf 13758980291) (lf 13758980291)) (node (lf 136905372803241) (lf 990893083023835156) (lf 136905372803241) (lf 136905372803241)) (lf 3522875)))) (node (node (node (node (lf 1138823) (lf 3440975) (lf 1138823) (lf 1138823)) (node (lf 12684927117) (lf 125356405981236) (lf 12684927117) (lf 12684927117)) (node (lf 130306960629957) (lf 124809334865934) (lf 130306960629957) (lf 130306960629957)) (node (lf 2056429) (lf 7674539171474529533974) (lf 2056429) (lf 2056429))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 1466515) (lf 138553901154406) (lf 1466515) (lf 1466515)) (node (lf 103367511405016791359471638) (lf 1022413883576811558) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8892402629997261095088) (lf 990906277566218266) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1237015) (lf 95666437783598) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 1144026463994495052) (lf 12416622745) (lf 12416622745)) (node (lf 123709890977997) (lf 6051198665889813790732) (lf 123709890977997) (lf 123709890977997)) (node (lf 2023639) (lf 114361021104176) (lf 2023639) (lf 2023639))) (node (node (lf 12013838499) (lf 1035945568885194757) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 1144046255204073556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003056068993060733092) (lf 96766553096206) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162383) (lf 127557845188696) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1220741) (lf 3490135) (lf 1220741) (lf 1220741)) (node (lf 91277957880799342247591950) (lf 139651667968076) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1712209) (lf 124809334915092) (lf 1712209) (lf 1712209)) (node (lf 8389501029) (lf 6789140491931134230550) (lf 8389501029) (lf 8389501029))) (node (node (lf 95667176464518) (lf 3408255) (lf 95667176464518) (lf 95667176464518)) (node (lf 134702859493557) (lf 1135002771931119662) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002144061571222) (lf 1044959919931719728) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056437) (lf 999895885037305888) (lf 2056437) (lf 2056437))) (node (node (lf 3825475609) (lf 963869285229969460) (lf 3825475609) (lf 3825475609)) (node (lf 8389107765) (lf 9371981929517390020684) (lf 8389107765) (lf 8389107765)) (node (lf 139653010940122) (lf 14765096972) (lf 139653010940122) (lf 139653010940122)) (node (lf 1121531563521802424) (lf 999906882032795708) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10846892702916925472774) (lf 1135026961791287386) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1035945575395639430) (lf 9372026971011221946454) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870067985174806694) (lf 118756785979406) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211553))) (node (node (node (lf 598057) (lf 3473761) (lf 598057) (lf 598057)) (node (lf 8781442908838841073806) (lf 16107044948) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353737) (lf 16845553686) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211023) (lf 104463671476246) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940559) (lf 1105998) (lf 14026940559) (lf 14026940559)) (node (lf 16577454265) (lf 9371927869829187059758) (lf 16577454265) (lf 16577454265)) (node (lf 103972048106303450790821912) (lf 16845881406) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121131109) (lf 107762877497376) (lf 8121131109) (lf 8121131109))) (node (node (lf 745499) (lf 1008918475643289676) (lf 745499) (lf 745499)) (node (lf 12819341473) (lf 1117012562409111630) (lf 12819341473) (lf 12819341473)) (node (lf 123709890961617) (lf 7674521152677973508110) (lf 123709890961617) (lf 123709890961617)) (node (lf 1139548161054703836) (lf 14765506622) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3825541157) (lf 1080990363332509798) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 9298194966416557129828) (lf 14027399365) (lf 14027399365)) (node (lf 128108608659657) (lf 990879888884105236) (lf 128108608659657) (lf 128108608659657)) (lf 3260721))) (node (node (node (lf 1646761) (lf 3457387) (lf 1646761) (lf 1646761)) (node (lf 132503030849681) (lf 136354072559706) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430134419) (lf 1022431475360464928) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 990879889286758426) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10403111059) (lf 16107044871) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 1026919677798547508) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 15235481688) (lf 1794139) (lf 1794139)) (node (lf 2023543) (lf 103365099356196) (lf 2023543) (lf 2023543))) (node (node (lf 1288063580436119574) (lf 139646433083399) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 13356277955) (lf 1117010363385823316) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 7010483402019495477262) (lf 1859779) (lf 1859779)) (node (lf 9408965512754617893054) (lf 14899773508) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 385067) (lf 11677630510) (lf 385067) (lf 385067)) (node (lf 14698504331) (lf 1022421578413490188) (lf 14698504331) (lf 14698504331)) (node (lf 9150634525732254580904) (lf 103364025614356) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3195205))))) (node (node (node (node (node (lf 548871) (lf 3211591) (lf 548871) (lf 548871)) (node (lf 11745452171) (lf 126455514972206) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386380) (lf 1044959917515800588) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 893003) (lf 990906277163565076) (lf 893003) (lf 893003))) (node (node (lf 2885787659) (lf 3441009) (lf 2885787659) (lf 2885787659)) (node (lf 16174686353) (lf 131956428636256) (lf 16174686353) (lf 16174686353)) (node (lf 12544308436063486623812) (lf 15235022880) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13577312605488242360368) (lf 101165404979226) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7748434236364146507923) (lf 16912449541) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405189058262794264) (lf 9150611980239078457396) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1558295504352788506) (lf 2056412) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 8523800663) (lf 96768163708966) (lf 8523800663) (lf 8523800663))) (node (node (lf 6509830169) (lf 126452897726548) (lf 6509830169) (lf 6509830169)) (node (lf 1613893) (lf 1117015860944044116) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 999887087736193038) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178761) (lf 14765572166) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3260753) (lf 1335435) (lf 1335435)) (node (lf 1062952877965000844) (lf 139650057355316) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 8707800064226900869260) (lf 1022399588717477908) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958091) (lf 84672461881366) (lf 1958091) (lf 1958091))) (node (node (lf 13758472331) (lf 3187075) (lf 13758472331) (lf 13758472331)) (node (lf 33538930286629) (lf 138555109113976) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653084887) (lf 936839988602601510) (lf 135804653084887) (lf 135804653084887)) (node (lf 958563) (lf 14765211674) (lf 958563) (lf 958563))) (node (node (lf 14429659287) (lf 1080959577006932014) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 9371909871923351961676) (lf 16711622809) (lf 16711622809)) (node (lf 123160135155916) (lf 6493974566855176880140) (lf 123160135155916) (lf 123160135155916)) (node (lf 13872496543863466164280) (lf 7010609525898806263864) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10773132748219717271556) (lf 1117010363385823237) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 56630151028807) (lf 8855419057754612645974) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563847118798886) (lf 103363622961166) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293461))) (node (node (node (lf 319495) (lf 3342681) (lf 319495) (lf 319495)) (node (lf 105015240155303) (lf 15301640270) (lf 105015240155303) (lf 105015240155303)) (node (lf 62128917192783) (lf 1022401787874983958) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177933) (lf 91269531746326) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473615) (lf 98965106622469) (lf 3288473615) (lf 3288473615)) (node (lf 134702322458773) (lf 1135002771931168814) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348821) (lf 1022431476971077688) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023651) (lf 999900283083882528) (lf 2023651) (lf 2023651))) (node (node (lf 12416393367) (lf 1080962875541815348) (lf 12416393367) (lf 12416393367)) (node (lf 1564735) (lf 117653516222542) (lf 1564735) (lf 1564735)) (node (lf 193520556769360) (lf 5903624714399380570126) (lf 193520556769360) (lf 193520556769360)) (node (lf 2089211) (lf 118759872987196) (lf 2089211) (lf 2089211))) (node (node (lf 11745419427) (lf 1080987064797626464) (lf 11745419427) (lf 11745419427)) (node (lf 7047028807) (lf 9298194960918998990938) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642343) (lf 5903633724897170210836) (lf 66528037642343) (lf 66528037642343)) (lf 3195173))) (node (node (node (lf 1384583) (lf 3424613) (lf 1384583) (lf 1384583)) (node (lf 62125695688745) (lf 123159664394326) (lf 62125695688745) (lf 62125695688745)) (node (lf 1080987069898653840) (lf 1022425977399590938) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8523735119) (lf 999917874599100438) (lf 8523735119) (lf 8523735119))) (node (node (lf 14027071633) (lf 14362001415) (lf 14027071633) (lf 14027071633)) (node (lf 12013854871) (lf 8855473078959908634670) (lf 12013854871) (lf 12013854871)) (node (lf 123709622509721) (lf 124809469542470) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389566517) (lf 114359947362336) (lf 8389566517) (lf 8389566517))) (node (node (lf 119857170497674) (lf 1117004866700378188) (lf 119857170497674) (lf 119857170497674)) (node (lf 12685090977) (lf 1080989262411497550) (lf 12685090977) (lf 12685090977)) (node (lf 8302034753247350751392) (lf 6493947546356924235790) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 2089087) (lf 108864805060676) (lf 2089087) (lf 2089087))) (node (node (lf 11342766245) (lf 1135039055815114757) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 9372081023002843512934) (lf 15638143177) (lf 15638143177)) (node (lf 136904835915945) (lf 8560027921910960783380) (lf 136904835915945) (lf 136904835915945)) (lf 3277113)))) (node (node (node (node (lf 286739) (lf 3375437) (lf 286739) (lf 286739)) (node (lf 12684976269) (lf 139649654702126) (lf 12684976269) (lf 12684976269)) (node (lf 121509793849541) (lf 1022401787338113038) (lf 121509793849541) (lf 121509793849541)) (node (lf 909355) (lf 14899380244) (lf 909355) (lf 909355))) (node (node (lf 13624254603) (lf 3359091) (lf 13624254603) (lf 13624254603)) (node (lf 434227) (lf 126459138850916) (lf 434227) (lf 434227)) (node (lf 12544308436063486509076) (lf 1022418281489170468) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 132507191877809) (lf 7969849208440028119066) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 83418980840614172431630340) (lf 17046683653) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16711622837) (lf 9372026952319524274228) (lf 16711622837) (lf 16711622837)) (node (lf 121510733439131) (lf 15571116136) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130775) (lf 14765309990) (lf 16712130775) (lf 16712130775))) (node (node (lf 15100813457) (lf 136347495596039) (lf 15100813457) (lf 15100813457)) (node (lf 97926090784102505085681668) (lf 1135032458745249876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134705812644037) (lf 90169483231246) (lf 134705812644037) (lf 134705812644037)) (node (lf 3293449) (lf 8560262142076933308496) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3424597) (lf 1597603) (lf 1597603)) (node (lf 26941189349415) (lf 119860458373196) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523139655) (lf 1022408384810631188) (lf 44535523139655) (lf 44535523139655)) (node (lf 2056395) (lf 7231844335302459260950) (lf 2056395) (lf 2056395))) (node (node (lf 3154255887) (lf 3416479) (lf 3154255887) (lf 3154255887)) (node (lf 64325524299797) (lf 8855247898978539700270) (lf 64325524299797) (lf 64325524299797)) (node (lf 122609976631447) (lf 15235072038) (lf 122609976631447) (lf 122609976631447)) (node (lf 974931) (lf 6936714450018637217824) (lf 974931) (lf 974931))) (node (node (lf 1677910037) (lf 1135002772535476270) (lf 1677910037) (lf 1677910037)) (node (lf 4228276267) (lf 9150593979034708475980) (lf 4228276267) (lf 4228276267)) (node (lf 138553499295948) (lf 7674638245168773726220) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905775456473) (lf 114361557975096) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 125906229436579) (lf 1144031961552699399) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821732469624815622) (lf 8486529212276024311894) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608413863) (lf 8560145012202737745934) (lf 128108608413863) (lf 128108608413863)) (lf 3277079))) (node (node (node (lf 1368199) (lf 3473755) (lf 1368199) (lf 1368199)) (node (lf 131403519221903) (lf 16912449614) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553901283135817486237712) (lf 1022413882503069718) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1941733) (lf 999900282412793878) (lf 1941733) (lf 1941733))) (node (node (lf 5435957261) (lf 12080685108) (lf 5435957261) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 9150548926545760272430) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332425) (lf 15235219512) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056403) (lf 7969849211738563002400) (lf 2056403) (lf 2056403))) (node (node (lf 14563877013) (lf 1144013270325116980) (lf 14563877013) (lf 14563877013)) (node (lf 8523341871) (lf 1026938369496236110) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401054597152) (lf 5682272792713718054926) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1711436585663037500) (lf 108864402407486) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 8486285992611741450374) (lf 1080989263820882020) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 9372026973210245202010) (lf 5973352521) (lf 5973352521)) (node (lf 66527500738633) (lf 5903651739295679725588) (lf 66527500738633) (lf 66527500738633)) (lf 3309863))) (node (node (node (lf 1384581) (lf 3408231) (lf 1384581) (lf 1384581)) (node (lf 1369155862660448272) (lf 136353804124246) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 5839167571) (lf 1044959918455324698) (lf 5839167571) (lf 5839167571)) (node (lf 17114734831) (lf 127553416003606) (lf 17114734831) (lf 17114734831))) (node (node (lf 1543675923) (lf 15301640197) (lf 1543675923) (lf 1543675923)) (node (lf 16577257623) (lf 9372026949020989390894) (lf 16577257623) (lf 16577257623)) (node (lf 136904298930329) (lf 138003474939984) (lf 136904298930329) (lf 136904298930329)) (node (lf 16980582645) (lf 14765260832) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214780943) (lf 119855693643854) (lf 2214780943) (lf 2214780943)) (node (lf 104466222612656) (lf 1135039055815114830) (lf 104466222612656) (lf 104466222612656)) (node (lf 1013430876934635680) (lf 7674539167076483022862) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 210015244632126) (lf 8560226106682844512324) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 11879653541) (lf 1144046255808168048) (lf 11879653541) (lf 11879653541)) (node (lf 6107537483) (lf 1022398488668962828) (lf 6107537483) (lf 6107537483)) (node (lf 136904835899593) (lf 96766955749396) (lf 136904835899593) (lf 136904835899593)) (lf 3440955)))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1204357) (lf 1204357)) (node (lf 12685025421) (lf 117659824472116) (lf 12685025421) (lf 12685025421)) (node (lf 130306960662733) (lf 1022425976594284558) (lf 130306960662733) (lf 130306960662733)) (node (lf 13355938164704931299370) (lf 6789095455934860443670) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 11476885643) (lf 3506547) (lf 11476885643) (lf 11476885643)) (node (lf 12148170915) (lf 139653278580836) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 124809335046180) (lf 48934106488855) (lf 48934106488855)) (node (lf 132506789224625) (lf 104463939911706) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 810731505810817156) (lf 810743599364210734) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711622825) (lf 1080976068271784012) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029609626) (lf 999877191997177868) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2089207) (lf 104465416306736) (lf 2089207) (lf 2089207))) (node (node (lf 3422855203) (lf 138547525812308) (lf 3422855203) (lf 3422855203)) (node (lf 125907840311491) (lf 1144040757645852756) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229124) (lf 91268994875406) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244301) (lf 127557308317776) (lf 3244301) (lf 3244301)))) (node (node (node (lf 303109) (lf 3408215) (lf 303109) (lf 303109)) (node (lf 34637904994319) (lf 131955086458956) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920481182758551566) (lf 936830092997951508) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584194661) (lf 990879889018322966) (lf 7584194661) (lf 7584194661))) (node (node (lf 96216999387275) (lf 3539325) (lf 96216999387275) (lf 96216999387275)) (node (lf 101716973740181) (lf 1026916379263615022) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 1022431476434206768) (lf 135804116066455) (lf 135804116066455)) (node (lf 679987) (lf 8560036935707285307424) (lf 679987) (lf 679987))) (node (node (lf 2214797333) (lf 98964972617780) (lf 2214797333) (lf 2214797333)) (node (lf 1414163271698956314) (lf 8855473095452583051340) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 140202699612375) (lf 104463000387596) (lf 140202699612375) (lf 140202699612375)) (node (lf 136904835801273) (lf 14899675192) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8412526037914533249156) (lf 1035947770123173978) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035937878814244998) (lf 9150621006130030886998) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266394278) (lf 108861181181966) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408159))) (node (node (node (lf 335889) (lf 3375457) (lf 335889) (lf 335889)) (node (lf 131404458745999) (lf 15033172052) (lf 131404458745999) (lf 131404458745999)) (node (lf 132506252353741) (lf 124809334931478) (lf 132506252353741) (lf 132506252353741)) (node (lf 1957999) (lf 990896381692985366) (lf 1957999) (lf 1957999))) (node (node (lf 9731956877) (lf 13691314252) (lf 9731956877) (lf 9731956877)) (node (lf 12416606359) (lf 8855419035764380090414) (lf 12416606359) (lf 12416606359)) (node (lf 66526426865689) (lf 936853182742134846) (lf 66526426865689) (lf 66526426865689)) (node (lf 9224480056518695862450) (lf 7305793446681575456800) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7969822190145161576596) (lf 963882479369502796) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17114325167) (lf 1026940568519524430) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179345) (lf 7010438366023221690382) (lf 123710025179345) (lf 123710025179345)) (node (lf 1711436585663037500) (lf 990910678028714046) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 3825541159) (lf 1135032459349426276) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 9150666047623862812768) (lf 14027399367) (lf 14027399367)) (node (lf 108807751488355205353373736) (lf 6789122476433113088020) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3506479))) (node (node (node (lf 1646737) (lf 3309929) (lf 1646737) (lf 1646737)) (node (lf 132503030849705) (lf 125358956118106) (lf 132503030849705) (lf 132503030849705)) (node (lf 6107586579) (lf 1022408385615937568) (lf 6107586579) (lf 6107586579)) (node (lf 17114718383) (lf 7231844337501482516506) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403094675) (lf 15436144742) (lf 10403094675) (lf 10403094675)) (node (lf 1107986675349635222) (lf 9371864822732938641460) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1117012018962432152) (lf 124809335472216) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980549813) (lf 91270471270436) (lf 16980549813) (lf 16980549813))) (node (node (lf 4228079639) (lf 131950455947342) (lf 4228079639) (lf 4228079639)) (node (lf 103366442483872) (lf 1026938369496236116) (lf 103366442483872) (lf 103366442483872)) (node (lf 811043) (lf 84671925010446) (lf 811043) (lf 811043)) (node (lf 1148555360443678942) (lf 118760409858116) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15637815465) (lf 98967723868206) (lf 15637815465) (lf 15637815465)) (node (lf 14698520779) (lf 1022407284762116108) (lf 14698520779) (lf 14698520779)) (node (lf 9150666052579048063176) (lf 101165002326036) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 1204359) (lf 1204359)) (node (lf 15906152589) (lf 126455917625396) (lf 15906152589) (lf 15906152589)) (node (lf 121509793800333) (lf 124809469083662) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941707) (lf 7969687076654419230742) (lf 1941707) (lf 1941707))) (node (node (lf 1206973497100812292) (lf 3424633) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1482805) (lf 139653412798566) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 1022418281623388198) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1085498367919390896) (lf 114359544709146) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5838675991) (lf 1008901982968873006) (lf 5838675991) (lf 5838675991)) (node (lf 16711622837) (lf 1117004865827668044) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218715) (lf 7231790286609372577804) (lf 139103322218715) (lf 139103322218715)) (node (lf 2039929) (lf 118759067680816) (lf 2039929) (lf 2039929))) (node (node (lf 11476983971) (lf 1035945570965700694) (lf 11476983971) (lf 11476983971)) (node (lf 1026930679425286276) (lf 1135043453861691476) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074083391570215076) (lf 999900281875922958) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178773) (lf 1818844) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1351813) (lf 3178841) (lf 1351813) (lf 1351813)) (node (lf 91277957943850287122169870) (lf 688206) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750412365) (lf 124809469132820) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315693645) (lf 6936714444521079078934) (lf 7315693645) (lf 7315693645))) (node (node (lf 95667109314694) (lf 3441023) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973625493) (lf 1144009971320078382) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 15235153968) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007267) (lf 96767761055776) (lf 2007267) (lf 2007267))) (node (node (lf 5972959257) (lf 1008905281503756340) (lf 5972959257) (lf 5972959257)) (node (lf 1548469) (lf 9298239989218691383372) (lf 1548469) (lf 1548469)) (node (lf 139653010940118) (lf 14899314700) (lf 139653010940118) (lf 139653010940118)) (node (lf 9187586568371679461560) (lf 107764756545596) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10847144904496058220550) (lf 1135026961187028999) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1646665) (lf 9372081014206750490710) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 14765113358) (lf 1908841) (lf 1908841)) (lf 3244321))) (node (node (node (lf 79791760605869320014184452) (lf 3490145) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959783715651726) (lf 16643981396) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132506252353681) (lf 1022405086678351898) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584210991) (lf 107762206408726) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715085) (lf 688133) (lf 10805715085) (lf 10805715085)) (node (lf 12416508055) (lf 9150593962542034059310) (lf 12416508055) (lf 12416508055)) (node (lf 103972048137830297584074776) (lf 15235317828) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121131093) (lf 7674737335355692335136) (lf 8121131093) (lf 8121131093))) (node (node (lf 10403070090) (lf 1026932874152804428) (lf 10403070090) (lf 10403070090)) (node (lf 12819308721) (lf 1135026961187029070) (lf 12819308721) (lf 12819308721)) (node (lf 123709890961569) (lf 990874390923231246) (lf 123709890961569) (lf 123709890961569)) (node (lf 1139548161054703804) (lf 1044957172092174398) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 7046766629) (lf 1117019160351539302) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 9371981942711529554020) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803303) (lf 87970862596116) (lf 136905372803303) (lf 136905372803303)) (lf 3309873))) (node (node (node (lf 7379454317793767374980) (lf 3506539) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450153) (lf 138553095848026) (lf 1450153) (lf 1450153)) (node (lf 14698569923) (lf 1022435873407041568) (lf 14698569923) (lf 14698569923)) (node (lf 62129454063665) (lf 999887088541499418) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 16107233392) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119913) (lf 1135006070466052148) (lf 66524279119913) (lf 66524279119913)) (node (lf 190221619183690) (lf 15235530972) (lf 190221619183690) (lf 190221619183690)) (node (lf 8523817079) (lf 104464611000356) (lf 8523817079) (lf 8523817079))) (node (node (lf 1288063580436119566) (lf 119855827861588) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 13624713411) (lf 1135024762163740756) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 7231844330904412749838) (lf 1859747) (lf 1859747)) (node (lf 3162371) (lf 127556503011396) (lf 3162371) (lf 3162371))) (node (node (lf 1433771) (lf 117659421818926) (lf 1433771) (lf 1433771)) (node (lf 1679437) (lf 1022424876948422668) (lf 1679437) (lf 1679437)) (node (lf 9150666052579047833768) (lf 104463537258516) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p32742 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4439d51198af2446288fc03b007e08ac19d833f129608940fd834b0ee20a3c88ec8bd1f8e0cc2438c8711142207288dc2850d35446637885e90b2d21a64458868a22f0c5416751158cc216923c5c8990f16017a871d0e300bd439602f90e5034d444e16982f6a2231d3c887c867114222c2886c247039d43be87890ef0e791eae45387aaa21707f4824510989de01fa877c15121dd224645788910d714416882810d220f21043d0c8a90f4144161e584e0a207017c04f91018f2a1e22421c843113243fe3df818a8fb71f943ed50fd89de43ee22f807ea1f3013402782faa1ef1bac449c8a111261ae287ac89910851e76453879ca1e70c5439e483b8e12126441d85a49047208c3cac8a90f2943c60a990ef81ca01fa876c04d009e0bda875c0e700fd1b1635e86c5062a1cec2f9873d21da43bc27290eaa1df13cc68385511a1543b635e86c5062a1cf427790eb9a0e43a63a48528a1cf0e1c24350e58f8e1e223c6c05f0f1a2112871c78b11322092870c28700fd437e06e807ea1bb06e417b416582aa01fa0b1c165004a058a86dc28b051201fa86cc27321af19c412f50d59f661b94869c6070e99141e19a90c90a0d434623c83830769433e17d82f301fa051c09550cd83b6069a865d0a70a3218cc240847f0406080401850c98fea1fe44294fe78e8e1c4c339877890f73f9c4244839914220e230bc65d0882185c43d8432a18f218441050c581d201fa861c7f90fe94306138825aa17f0fbc27f50bd84e2097a439c88b10e542ee45c87eb21731dac85bc6b1066142d642c8548a1673fac45550b18d06099412d50af82ba140a856c8af10b1206645d8818a09715cc82550ab8e0a19843b450a981b602ea853c62b0da21462852c3a90b4941a627a9068a14719143af50a189660bea84fc43d0b7e1a6284ec78d00bd426e3df87e591321f9243dc87b115e206a3f4c8550fd14266239849aa12f16bc2fe509586ca0bca849c65b0f09424632d8768a11f19c434f487d90fa185a846c66f0eed1d8628f87610d82144a845c7150eed1e063c088aca07f41c4319478589ea41a442487690f0a1a9481f508991762122834c5030a021834834508780ee01ec0c850858cce1dba42fc0b31b5913d645c88bd0f0a1e04455884b09e91e0e3c1885e89eb140c28086070d521d32278c4f100f613d2260c641210512ee26086c90975420e3a69081a0a641fe38286610ed516a62b985a88eaf19043728756a0fb07b40f38598a0f715ec2bf81ce90f31e1443c8616a0f3185c45588bb10f141de3248ed9044609cc0e748518f06214283ac6411fb341d43a688ab0f0a212445c8fd8a0eb0fc433386a50d521da423384fea0e722bc425507187f20fd4018506f8ed2119e233884aa0db17042d3506ba0a222fa834c6af0ed1419e2be857f006141963838768a0c722cc40ac88b1029418629186510ec5417e341905d915a22bc442505b9f5a220a82cc65b0ed5415e455878511721da282ac7e30611414e81b88b8a0a32284438504f83fa08ea826c3431ff5412e1d485a8907721cc445883aa0631dc4818823aa093185c427888b10f9411e1428222a08b182430a8685046210da821c46f0931410631c874ca07f22ac3a6503d909222ec407503b888e152a81cc849206f22ec455503591161f52819c1fd069609043b890318faa222c460502f817e02f40128073025540b618a873ea0570c1c02f87e70f1b22043c65029853a1b5c08082f4a04f0df41db424b809e16b412581ce85a700fc0f38199036d0b2616486c305a5409623c8514a04703ec07c86d6a0431c74095501f852a0bd2089c03d052a0a74089501d807a1bcc08d4fa78e363e9a2d8c57b0b6218ca76fc04f03fe08040e74ed983d2079c1114ed79dae0f0c1e08ed89daf3b7c1e48ed6a0370e041da501981ee044a80bc1e1060540562888632a02707fc32a901187ee18ca807c05107b601fa806cef30cfe3b9a805c35f1d7d40262bd87470e261b5a803c0ab0caa088a3e3c8a90f8d000600680030002017c1d58787100b229c40250058e8e1c2c7ff500388a601fa3f6c7ed115e1eda3aac78511561d52800c7eb0fe61e143c188ab10a2140428186a90c0e1d527ffc67706aa1de27fec349016605fa7fdc7450c961bd43af4325864a0c9c03f4ff9862a0d441b84ff787ca01fa7fac89311421fba7f9c0f502313fc603984f290ff205c30b878310fd3fbe23784c709313fb623c87490a360fec1db4feb91761faa7f4cfcf0a8d3f9e45d885688cf1e0445e446188c201dc2334fa99f52146a7f2c43f0a953f8e1a5866903fa1dbc7e483349fc3131c2a34fdf8af2165a7eec71d0dad3f6e3a483f70a313f6633383f10ed21abc27f4fd78e8a19441fb87650d8214627eac31f05993f4e1ef87389fa3057419c4fcf9f5a215a7e6c7450ec13f2e3b6876f0d4a180c3a74fc59f8a1e1445587510d4a1aac3b683331f9322f47e3c8af0fd93f163f588b906661ac43b64fc3851e0cc27e0c43f0a8d3efe455878511723ef61a6876c9f77212442587850f0222ac45e8fb98e9a180c3b44fb782ba07f428086b706713ed636d86410e9d3ece23884fe9f630df41ea86f1073d3ebe0ae83349f5b22ec45c4fab8f06230a7d4c47f090200c27d3c57b0cea07342de4fa587020ef22fcc7170ef917de2fb807d0bf1) (ReplayFast.packedGroup 6 0x22a63a48fa8914f00ec80345978af2165a450c70921491d863a48760913f19a4819489980a23fb2410c57310410c663878318912f15cc88a48958c92451a445c04f2219222601b90cc91030134817411b8076046a436c36120152196045815e8b0f15c42c3410b806a042a2d2c5730b49069e01b81a6872300e41c8438f80720e3a1c9c0390725027e019809e814300cc05040a38066028a091c0450245043e01a810e816b010c05a41bf808e06fa0dec0470379044601a8110872b00e41ca41a9806e06a20e0c0470381043601a810c875b01241d643af80920eba1d5c0490755169e2b985a6902322bc408482d915e20b2430c8af10c91e4645d8790906b22ec4364827917620d23dac8bb0f69200644088008f9322043e4479991021e623eec8810fb9202644088268fff22643ff47ad91321eb23d1c8990f451fe644c88088f771fe43dd483d90c220f2419c8611065205e43088168f7321843dc487d911621f243bc88b1111219e450889e8fc322843f0482f914220ba401c8a110cd1fde3fb8802908f1fdc42348298fee20a2406c7f71019215642a88768fbf21543ef47cf90aa1f3a3e5c8550f951ff645487fc8027229c00947cd914e1f3235cc8970d71223e44a86b88f23223c35c405f8f22017a3c7c78f00bd1e263c4805e8f0f1e1c02f515d871a18fc3748409013a08a40d1858a8feb1fd43fc88c50ed541b632c857320d9212e1a6815d06661adc19a86150d62183c3b588bd115e212c28245898ae216222c5c5710b1544ee028913aa26f012c89b51418e8e4502895c747225542a602590a8a24f15ec89346c58e8a1b12868c05121a143660ff90d8a1471d14851508d8e8e4232845c747211540860269020849707a4125507d8af241f2813c051204d41863a29060a2b7199c83250258e92409280dc0512035406601e90189fff1d1c7ff41cf809e073a1dcc05107710ef602883bc876f01441db43b580a20ed21ddc05107753e960288fa48ef71d1c3bd47798e8e1de23bbc7470eed1df63a3877c8bf31d1c2fc45178e92145a28ac7490a29146e3a4851a8a271d2428945198e9214627ebc5211fad02ae01d80aa834315fc0d043858afa0e1208cc03d0231045601e8114817f012c05f45bd8af616f27f9c03d1fe504ae026812a817b012c05e40b9809602e205dc04b0175045e01e8116a2b300f408d45998af216622cec5790b3916ee2bd85ba8b7315ec2dc45b78af616da2dac57b0b6906de01f81b6873b01041ce439b80820e6a1d0c04107410e7e020839e874701041d1459b8af2166a2cfc5790b3d1d963a287648ec71d143b1475f8e8a1d7a3aec7450eb94516025914493b300fc4ec51198c86446288bc649222d429e3a490a6a0f7013c83d4fb180823ec23bfc0b3075236da009c77f0025455e05c809322ab025431951538a66058a8a8c50d02c5453e6e1816b1d5545361dc857d07061b5a7d5c6d7020e3eaa23dc47b08fa00c28a5cecd1e8615147a34fab8c5a3eaa4f1c13b0072278a7d5c62b0136419a410c6610b4d1dc633384370ee23eac410514581ba44da89dc381076d44de04a80baa213012c027825ca19f15ec0e6913aa15b1bc42f487389fa7014425d4bdd8ae215cc5ee4e7787da10fc21b47439b6208d478643198632049c17b45978de23f4c2cb47418e821aec3a14e378ade38be27691089b0b05240a3873c862f1c4487c82fb05e6433c093831700fd35fe38885f5062e1cea4ecc067004206da4a0cd7f1c5e05d473b49339cfa38dc0ba8d84923f007400f81608fd71fd43fc91368fab3eb44314061a22e27d43628061008244648a487eb22821f5448b8941129e18f437181fd069645123eac6c500c245243f591410082446448f892113b20d2c3ea491f8c7a1b9c01d803f00de24cc14282250e220c5489486291dbe0dd434f82f3030a10f4361873d098a158c48f874f0a9e22b685688ac92670d2431e86e7228200ec01f89330cd20a1411281fb206d1fae03087eb229300ec01f833b228f0a1411551458cd240da47ac13920551fae8a288cf068e1f563738041223200ec01f8285044a44a40fd862d0faa248431e87ea8fab1c443ea88f50c7a1b9c84048b9917622e483f5145a28a0d4c4a75145868e0d4c499c041223224cc4ec51438dc618f43a751418e1644aa89fcefd1bfa0aac794513d87e23eca7e1c1fd1f8544ee2ef870d224d082e10586328fab19a4020911903fa0a3c19887f10fea222c3fc87d5118a41fc4e485df224e44a489cc1b904ca08ea894c5df220b19b434d50bb88e6140281bc74f206e42ea40fc88b103d24ce31e86e7126607f43f5c28f0eab0cc43aa87eaa10342043a749e3890a4412030d11713c60c54388806f00c244a42ef8019039e44e417986c30e7a01b4035803b007e0a1411286290d3e158c0c85139807600fc1b1835d045544de462907e93c7278c89ac27b06a2447e18a8374a22f00ec01f827303fe08924f1c9e3125d27d6379911693c744a42ef89e3050a199418a837506a627d4382911ea26718a434f5131a06a1fc27facff50d71445e01e803f052a445a3e8c8bb0fa144be0e98caca203440402f512d80be44040515129850a44a2895c66f0ef144a601d803f0d3618a411251278cda16da424c8491176215c2a351258e1e139439c51238ce209ec34d5121862a)) (q (ReplayFast.packedGroup 6 0x4c3e32a9260a61b1fdc3d4530b8cfe3e8a984c07d00ea11a2983c5c107214c1639b85fea0bf18e482f5303878e1e2a980c7170ef54bfe38d8675039a16da97ec61f0c62088a97dc6530dee1d9220dc40d083618ca17cc1dd006e0114099909c85e30be436582f0a5f321cc44752f782061b5a97ac2950dad06760ce81b6a5e7157427952f18b2206da977c5930c014bb60858009013d4bae24884f2a5d303dc08a52e785c20b5c36b52e585ce1b5a971c593073d4b8638e84bca5bf03c408652dd89660ed296dc08b01554b663e587a6a5af0a7401852d58e2a1de2969c08901ae02ea968c6d30d8e0bda85cc87d0fe2230485c52cfa23a1daa966c08d01c602aa965c1ef036d417e82f874ca5931c4417952c790ce1c9a962c6030ed53fd67fa8fc2a5871e4444d52c1a21e161a95fc71b0b794af61e78cf29743338c65585a319f52c4695e8b110dda2e8295ec6df0dc22c0223dc47b0979225e382907f20d6225a95dc1fd047d4ae61cf8426a56f219c45f52b58326069a959c6e321054ac60a79158a55f054c279807703214ab61d28438a55711bc24552a981b202f2953c09102c14a96334876a9afb05d46be52a38c7e162a204c3ef08114a7e84e929ea5431bfc3b6529f908a137294ec71124694a6e0e682faa53303f409552978d5e183427f519d861e467294ac1fd1f5d4a4e19d8750a5230574942528f8dfe4952942c85310a2430c4619284a51b194c93850318cd240c2945c61506714a261a7876ca50f0574942c34d0ede1db430786b1067149fe1a7927ea50718f43a65281867a3f0a93fc6690edd467614a919ca4fb0c541b8527b8dca1d4293cc7171ffd49de3808892a4eb03940c852738dee0d043af527186861d7a937c29b039d3f461a481fd1fa149b619e8a20a4d70d240fe885321863f42934c6090e9d499e0ff8226a4cb07fc12f52638df21b5a930c1ff0c65497e0ae8336a4bb0cf4557525b88e214022c5c38d0b1549661f8866b0875495e373917ca3571be48d552558e9a494e829876ca4a320b445e524f89ca48fa926c7190dad492e30884fea4931c2c3bd5247811200c2903c677240d491638685bca48719a457352418e1a48d291fc70f246948f638c85bca4771c2c91a52398996126a91bc4cb090d48d6379831f0e793eee7dd9068a46706d42cc523189ea1db2917c41d0c6548b60ae83390c2a42ba915c265245302cc335823e9cab05a40b68e54a44f1e8c08552258db61b945cc52238f2222aa910c07d00f213ea90fc6db22f93f563798fd4a43b18c4113521b87e202cc3358436a433037c213521780ea01e40c847db8fb609ba90ac07308d5399e733816f1b75481e1aa877c9cef199c842843f240e39da909c1b52423193c2cf520f8c9a0e7a906c6e522fa40e47d9520b88de121a904c707098e1db47e78548a40f05cc2a542a5905e219c449848b054a1ca2902c3d103ca438c22751f38dfe1b6c8f95203917a48063c0874ca3ff18f4371874ca3fb024c05f51ed88e247b28b1c3f722c547ee3728707098e47e67dc8548a3ef1c4c8fac6730eed47ce7dd84ff0c0e183482b874ca3e31bb444951ed8dca467c7dd84ff117a47b27dcc85910ae1e047d68fb8a3df3eb427f91ed8c1a1da2418c38d0c7e1ba42378487106220ac43488270b0e12648f5c5bf074a16d28f4d0530e9d479e41988b4a3cb0df41da51e3a2fa10fc8b3d167116947860b4849aa3bf18fc26386e908de0e342438403102a20c28eec6dd08e6132c89651978a46465a8edc6730e260f648ecc3e70b69475e27685e50e7147560b48e5ca3a71ff41c851d1916a1d328e7c0fd204147362428e0ea3971b948be51c9871e1fdc02f51c78c961bd43ae51c58dba161a8e1c43f071a3dc28e0c8a10e4a46fe41a889a8bdf3bac77184971c75165e2f78596a37b19341cc8fdea3770d34147876b112222f28dcc2fd059546663259198a25b0e3489651b7812202e28dac781113942d636e85c30e4d21d68cf90b4907b0fc4239886f10ea41cc863883d0a0a10ec0ba849ea3671f7c3c751b1829a045a3fac34d0fea212a8d7c091017d09b63c787df04d946b62e190a58c7e4292896d12d1f6546ae0da82caa35322f48398fb2a34f04847d151a5a0721d3a8d1c1e503ae20828d0c38d1ef5467e839878121a9467637982cca337048c3d58786a3331bd47ef51978ca21d728cac0912151464e04880baa32303f40af518f8b863d7a8c6c70b0eed462e38488c1231622fa13cc27904ea01fa8c5c8731072225c24c85bf098a1d028c4c6772115461e1aa86770bf146161478338a30721ec2a451818b0e45fe243883310d545f6320874ca2f71944290875ca2f3132c7cd51778c8245948bad0390e9945ce06e80bca2e3207c427516f8ca21d7a8b6c4d10a8d45ae0738190a2d305ac2a551678f06151a8b2c473217d458e28e8512a2c336240b88d62a2bf07dc2fd515787e213fa8a3c28304fe01fa896c487105e213288ac6df09a21c92886c78f0fbe09ba87ec53108f2144a866c1f721971bc42fd50a5871a161a83bc1fd067141160b78ef0a067036c05e41219e6e1c8c7cd4013823e04840098786a05f132c3924fb387de3eca805c0332259401e3a490ca8c2f0fb430b4fed8cd641127dbc3491f6d3ea60259156907715cc41d48bb88ba43f2457c04f20ed) (ReplayFast.packedGroup 6 0x48caa0dc0d122193146024804518a12de60558025022d2dde2bc857b16f2170c5bb54198d8e1b442bd857d076e12fa67ecd0f19fa1c8c667541787ce17f2a0ac5790af6504e54c85c315214fd636386d327e950462bc857f03e606daa07c1f30449460631f838d2301503666f848519f9502e143869ea81315e42be839ea80f08d4136540599fa33d42a28c86a807104c1ee839ca8030a040fc869aa1db1b1c36990eca7ff15e42bd93fd95262a842e08a9aa7f705348ac53f98af215ec03480670bf51fae1a587eb1f854c5e0719316a36746cc13553f785a6096a9fac12905ed4b960718462a46707c40db4c5999ce33e424b8c58a29b15e42bd909780f601e42fd4fb190a6430c199450387e2140a4f9c0e908d1275637a8764931f196c37f876a92931be491942c7808a0b1c6b1478d8f1a136a4a1c78f0fd2405a496c6190c42097a400c2ab05df045c6a642e78c9e3f7a163c0471b2e01246db82e705be368c17786f30df224ec6de880107b60f546e182c71b69200637c86f3008e365c0248db70b2a36d44968dc3058f1c8c400898f1b1e12141638d4c92770524256838387b213da177c0471b2e0b7c6d182e7009236dc7f98d4d070636f40a484ad07b213dc7d886f10e6236d416982ef1b850e0e7f98d4d008e365c16f8da305ce01246db893b090a36d41ea83829277011c6cb893b0556363c16985910de2370c391898e87073fcc6a682e7009236dc7d8837d0b2a163c1c18dc2925b07b484b48018e4616144ea459586fa0e7a25bc80110890e0e17380471b2e0b7c6d18723131e252424282ab1b6a363c2ca839e85df363c155858512850b9e0238d97009236dc6128383029212b41ec84f7009a0bbc17382df0e7616bc8a64383808e365c0248db7184a308c1c184b1096e4b922d9c7a102150e0e6de80471b2e01246db83830b5e16cc6e182e905be07346d88fe71b461c8c496834f13e50e0e0238d97009236dc6128c2307060ba417782df205204aa1c1c07b07720e0c17792e48b6716bc2d98738a043408497253f38b3e07cc7ef53538dba4d4a90cc0e724314d1e26886ff268e15229f8c6950d1e18ca9f7c3f70a3a145a9f6c4730a094fae350836b0e814fa6192807f0bea1d029ecc38d26f544ee272870f27b2117c22e83250e7a1d0436085df227612e29ecc6270c3e15b434f8699031a4f629f3d1ed13f94f961fb8512a0af199c82b53e38cda177c34c53e1a2ce4cfa9efc63d0b8646e243ac4d110e94f7644d8728a7b71c4417a53d98be6436a9ebd27b13f94f569ea874109da13bc351d0db0d431a8c30c86a0a7ab117c2ab845d064a1d029e9c64708ae1a62450c57311414f460a2812aa79f1d3481c915690f721ec8b653cd8e9a4f2e8da8724a2d3111c1f8865d0c721d3445988ab116a207c8448783086e45a428153c98e2a1dea9e3c5a50e4a0e9426284b88efb14dc3be53c58dde45ea9e1d3950d01470632e85730b8e47029e0c83511554efe45988770d014ef62308f94a77711e425c53b9a0ae1d3a9d5d3ab115543fe3c590fea76f16fc34053b58b9a1c929d9c639240547367be91cd1f354ec61a98fe6a75f057475353ad917e219c39253ab9f5a42aa9d4c6f9036a4e9e19f82caa74b073c1795351a6a216229d1c53122c54e863ac8a0ca73f1e5c04f47d9819a09ac04f87950fb14e4e9a88724a7131c948df85a48eb34e7494686f713ee0a3c37a8a0513fa0d0c83089f9071a18fc3778a0b271215c49b587590a3e280423883ef0f22218c2c385cd272628229cec3432737194c3b153998ed6183c19853978e4e4e564338886a72716fc9b585710c7e0e342e1888f140e20543368403087a1a629c8c5d9271f19b434c538d8cde422a9c4c7012712281a9c5c15d0a094e2638186ff13fe283c9c3c53523ed4e1695b876aa707139439e537f87de11c49bf538190d2213a9bfc863211213fa9bec36b0e794dee2c3840310d7205c43553798a661dda9bbc3e107454dd62ed873ea6e70ea48ad88c126e3207c219536f86a61de29b6c3a910754dae9b58a050dd227f29b5d36d26d627da9b6d36d141a192c9b6927314194db637289fca6d71bb44fe53698ca249ca9b3c5bf04ca1a0a9b2c71b0dad4d8e32d86ff0b9a4d043b55361844608a414180aaa373230445f886910ce162439381a323714d7e36582caa69b4d34460535d8a6212e29adc1b50c9e088a9acc31f0e8121864308884a58f4b1c45f53578b9a16249aad3510e4d4d4e2e68586a6a3218444e534f9f5a1daa9a6c8770d054d2e388830f203d4d26373833d0e9d4d1e7e78768a68b416c3b453438b463e82919c64f24654d0682d8680a67f1b943a6533ba676052409584a305ca4ce299ec5f500c201fa99dc0ff02024ce6398872f0dad04960158025024a11ea99bd023264d4cd615581a6a667040407f86d6a66319d412d52458c32189c213442d8bf649143004425885a187c212442188421044319532f82164cb6181932b8fd21e9a994c3c106f20434986838ea64f052c08a41bd8f9a06f411680b8a47b13c427d8079247a17fa992c6210c6210a2991c02b004e057a421c05d00b6015c42184daa6431cdc982931f8c8617f23d9c80d0f654c76339877ca63715147cd5319871e1e6e3fb879aa62f1064235531581c611a2989c3db07754c4630c86270851))) (q (q (ReplayFast.packedGroup 6 0x4cf62f9933ca20f04ec88347cf83b21f3a15bc14d056d4cbe09c932ea3831c248e046178c76185a25bc3c5096d028e1e480a28f3b05043ce520b8dca482a9b2d07b26c9049637f94d480db01b409253738cce4dca896c6e9225943ae02690eaaa070c2ca815479827251e2931c57924c553961fd94e4a8b7036ca2d54018c925002a9dc13702194cd60ee9334a6430f9c990530583f24c128ebc70d23ad42d638090b4aa730f7c27b479b83e61e6aa8dc1f32a354bc60f992f085bb050c16e54818aae5202977c1f325dd522e2b1948aa56b074c95a53538c6e4d4aa1bc61b286d228633188a0a723190c9c852dd87ae4b728d1c705234520863828820911707a4445411b8296046aa2ec14b25d1165606d945c858f010c16343d587aa1652a9bc3df28114c76389931ca4271be4909502787aa409aa9ac16f1b3d0a5e14c8296a8cb04eca32526784e6499aa99d0c3116e1d42a98c70b211954be7f58330a37b17ac8de552da95616d2a95d0c9066d54a63018609259d4ea614a830b2751549e2f486f12241549620c869eaa4702cc335834f0ed6230481a881f0482185421d552187ce13ea850cfa7039a42820b2c1f502c912de09a8379092e0e4c25b84dca8af0534a2b54cd873653341cf551f879e03543c354bb87ae0eea3cdc3e12975028e0678401072a1e6c0515457a8ae0b023cec723060d1e4e02281350f1516663788598816b10c406487970f261fe43ce83ab001a02d212ac20704aa4552a8ec0dd2325546e2c981b6aa3305043c555178c921a72a8ac11522b206c4a47400780721ffc3c58007071d544e06d91b6aa23038c20c92daaa1f18643148222aa1b1c3c2614ff783ee3fdaa85c099012e18ca20ac0e308290a5e14b8030aa13191c31950eb828a43aaa83c24501b63ea2a82c3ed0805540e14a93a6aa031bbc8cb54ff8d821b2439e426187ae0eda12cc2610c52096255cc6770ce62ae2a7ec5db25fd275632589d4a9b31c44a6c54fb8a2e146423c853ea9f309c41b754f78bbe1d02a7ac655084553ae0a294eb0256120428954f386a61deaa78c353225553be9078428a9db03648c954eb828a518c94c8518a9d311e429b8512a9cf0c2c80f54e5805200b423f815f0a31538e22394dca9c31b0c17a54df8e2e44aaa6ec0b31b71536e38484cb2381536618a82f4a9af18e49a454d58db64ee2a69c2030135534633685b4a5ef0ea42e1883a908b12cc09544dfa13a211426f4105820a4bdaa67c08301860282a66c64d0b31532e01c83c9213953261ec807ea98f012487f5107821a441c26e4415882a02aaa1cc0e3287153161ec8153094a156427954c38f2e02841ff839aa20302140679101294d51861559460a983054c27d422b87ce52f2110c2210c4208aa3d9c1230f660ebaa5fc02d25c552f60a9947aa6cb00ac0e7829d26c952ee2c985fca9730f5c1da54b78a1a14a2a5ac3e1073d52ce17381b6a963107c05554af82aa1cdca56c3e709ed201e06f80aa8b6716cc4035263852a498aa55c37d07aa0e6aa54c3df09e5529e06784010141529604280a0a9470f0c1d554a183f201faa4fd3330255527617282ed0dad526e1ec83b4a9331ef40c554978112035c05542dd81ea04aa16ac2dd05aa1b5aa4ac1f3201d524e04c815ea92303dca2f530380924c0aa47c017003e01faa43c015003a01fa811d48702290b068118114856b0b0415a86d6a5db1e54976532ba6560442a46c07300ee13eaa45c3e301ce118a1cec37f0739522608b9487a03a408a161c1f90bf90ade08b82b705861b5aa42c13725bd023e046808f0c65520e254947ca9030f8c0a484a909e54b8e1f092e2a89300d4a24547f943a0cf454a540b8c92502aa3ec149253151ee01d80df00fd4bee36d874e868b0d1497d4245848a093c319547981e20aac085547780f201ec2d785fea8eb075c18152ef87c24bbaa39c555032151c62c882d2a8df0524254812aa8db011ca35c78f28d31fa418147cf808e0f1c2d1878f037f1f3c0df546780ee01d41cf802f036d5196086910709b5518e2578101025551860ee8302a8bf053c08a4ff180ee3fc2a2ec093048a02e28f2c3d523c93fde0748ff6a8b709240e780270171516601c83cb2139515e16193faa8ab1bdc37a81b6a8a7125c62d4ed99db2222c17a54518122419aa27cc6b0a8a31a2a1bc62d286d51360628c1aa4e3194c35f9270a86f08a4965822698570c3ca0e4b89985604ec63f4b078b8e2e22582c2a90272042a581c5790af62c0c58385c7160944bea1b912f1931512e09f81371875512684e87a50219509e06b9426a88f00fc01d8228a8774274391943aa88b021404f52cb8af215fc9655443829e13eaa20c0d5018e306aa1fc3df073d50f616682f5161b050c07a811496172c34585543b8fce0c12a1cc419015550de0ef81d9191550d60c990e4a867032c0698c02a8631e2c3c4879725db1e849764b7d883e0e825bbcb7716f950be111942d857e5072a15ccf30a8a33eaa14c22306165072a13c0890171327664e8cbd03aa32b264ec1e303b2327267cccf10a8a33e2a12cc3b0a8a30e2613cc35092e309a4f1c0f113c5508e9ff8d0ea6c718dc9b153ff8af215ec9ff54218ac21d725c9c14b22b12e365c685c11725505607b8118a7ff4ffca0a941f8b8e17345474b0d8b822c32a0ec5790afe) (ReplayFast.packedGroup 6 0x4cbab23d263151959163248226ac6709c411392d324c916a633085a8a1a741cc3c090d32ae1552e1a6833d051e54a4aa59348a4c70d4c54592630e2e58cc89586df14362a1c5228a67067a18e4a6d874f150a22c43399642ac675814b195263ac66498ca78871f09e20a5438b8a87148a299c18594e729b6132c1798a85039a280c95cc8812c81498e14a87170e8e11e429b91870efa498c98e912b0616539c30c862705e604a4a7496250a5e56340af80270116073c03e9309257158ce545871722561b7cb2288ab211258cc53a56458e9a18e454356438e06132c237883910ce12648f5902eac830d240598da8aa670cf4a99563f851e488c9a4563d83fe09c49985039a072496ab1dc8ab211258cab1ccfeb24bd516e0f4945aac6f0d24859563581b202eaa78c71729e14a561a49294ac67057492d51878a6e461a96bc29b25ad58c6329874903fe19c413992612212088c113963105a64b4c12e5631a4e2194c3a486f5035a1b5c14e962aac5f53a431395fcac5b3d1c7a687231e5156a631f95a8ac5718c41fd83fd288e00c2b14c6450eb9589e41788b122f9589623c85370a35588e3a484790e3a1bdc97a477d8e2a1df2ad4c2fd071a1b7c401882f0b1642940d1872305920424247506fa0de3eca3eac98f0faa56a2942c15d250a1402b10c4cb1f31587e7068f99090a3deab0ec1ff0c9209ccab747658a421d92925c89320e6492ab0dcfad131d586638d9126ac2f079c0e756158cb618e48f4534fa69e22aab09c7490ce2404ab08c46722ad583e0ae960da50a496ab05c15d250a44f2a99d5331f8558267a38f3f090a37f2aa4c6712a91581ea8595b2ac0b1c54b01c5370ef558063a38677202545d68ba913cabff1bdc8bd55fd8a6e422a86ec11d21b957ae23784cb0e0657aaafdc0b31b7557e61ee83a2a307460c89e55f7899657aa0b3d50b02cd57d643995bc90f7111c43d913c8c0354841f38600abe719cc2da52c38e064b0c81752618ca649c493055f187be0e8a43fc87f2a0957be43b885ca2ff134436f95a90b9a45fc43486af11461c92af6c041007e167a8bfc6df071a45fcad450e78dbe20bc433872d0e5216fc35790e71fbd44b6238912cab2f11bcacb55eb8752126291cc46f247157a60ff92652ada4b4caf3c1990449579628e95e387ee10a223ec12908fa041aaf0c5d925fd49de2b99276abbf52ac7ef55dda07247faa9ac4292a6a10aaaedc62b0dad57663268428abaf1b94acdc46f2b354d9e0ae8a80839307249b355d587a21e2aae9c6c10a3157461c69504ab9f16fc1c38fdeab9b1c342da55cb8272122aae4d18715ad571e335887cab8b1c942419352ab87013c02885bc924318c4112444b88962482ae0ca37274629b2411c823089956fe0cc81ceab7b19642e387010b4d56ee38a93ba8897193c2cd44078896032c342860d080d56e601a8039091956de2e387010e4d566e2b9959aab6b1104a8255b3820a057a33ec38d0dd215c41f7863b10d2205443e90a50cfa100a419c7010b491ae624388330d7156c62b9866310f956be23c86d6ab5b14c49dd502f8dbe40baabcc6df2af148de2379236ab571974ace55a9871a4d4aad3c39f084956960e682f2ab471c6c0e682f6aac74bfcab18fa69c0f1004703502f8e0640baad0c07b0c0301e4300559f8c6e1734340559d88821a02ac2c65d0b9a18dc1c6844110c34d4c4308680aa5754acac246118c22224aacdc709112556660dc82fd05e54126238865f03fa18ecac290490d5a1ad4aca55978996122aacac84d10a6224c86186130671564e1ef839a907b0ea441e88a0a0930fbc8245591807e00ec110558f82ba29fa9f7c53327dd5636014802d02bd48e63819238aa6b114c1cf4167820a059a808c6472021412682495849d8f48a4ac490730fa5393e76395351c9d562e0a692e8ab1311c41f8850497c32f842e18be4ab0b11c4ac2558790d220548ae53578c6e4d5aac2c3ef0a09560e04780aaab034e8c0b05361a6c2022c114557f8c32189c211437f86fe0e82abec6e90c6e1734238838d07de161c9c08504aaf700b408c55798e06132c3945577829e045a8ecc051076600c20f5c1eb039d0e0e27b838323b155d60a4812aa6630734998529b8e364a6aab9c227292e0962ab8c4710a0955be113949724c955b612d90a904c555ae01480baa7e74fcc2ff8fdea0fb41f40e755698cc60ea441e85a8aacf11c444854db8dbe536aab2c6f72519558e0fc83db0c015586142955f8c921a7a89cc66d0d3a44e4893535f8d764d7aaa2c1cd2a8a0bec179802d2abb051c09553678cea096c9b385b6a31314d48c4555b8c1e1daaaacc63d0dc61622aabc3fd0061555623f83fb0a25554e32a842aa00711648015551a69a263c13382691182554481a804700860902aa8c98f118221a49a988bf10ce4d342e686ff2a9e1c940a094590fce405aaa7c5cd258f4b1c4c7534d8cb618dc4c785cd269955363858778a16319d497f81cd0b7e42c2aa5d1e92a5f22ac307952eaa9307fc3248632aa8f05743b7876d0c1e18343578506aa8b3e9c97f954387b60ed29d1c4792745550630c86bb0ef11d863b1861f0ec154fe35b8504a72f4e5c341553d804e08049b054d5a56e263a8f4d1e90ed543ee22e90faa1674d248599280960f17345834013808a004a91ec3e72479)) (q (ReplayFast.packedGroup 6 0x58f61a8963ca5471ba495145a98e0a16a2930c74524c1429637490a4a60b0f9c98252738c8a49ca9efc6e327bd46e636e91b8854b1b84152546d806e51b2b7bc5bf0b8616d45f356f58c8e1a6ab79c63f2dbd5a3e299851f2de61d74b4786bb0c4e4de2b79c5330c32187c9bc86c90a255bc63138512addf0f8c23155f38e2657ca988c4570852109498883f5296a4f4ab76c3f70ca21484b4756eb88ae1a7a8b1c53322c55b6603d96d8add302cc6df56e78cde4f4a203c0d1080d1276024804509394ab695691fe8fa307f43e856e58c9657b29adc5cd2dad1056142833f242606d49ad950f112a080c20a9560adbf0e34b6f56e38bb2166ab70c8b3102a5b7a956c5c3255921fe1f6887eadbf10fca8256dd8c6e5b6e2e693b5272a5b5ab6cc07308c94f0e32c85c727855b5e32e84470d015b5632c8680ada7173454b56d18ce616dcaf981b9074a090421c87d7a18e1f5a956d1b522291f4632f844701661f442a381b910ba16f440f92ac8fa302cc2a382410fa2215a8ccc3870b7e46629e1d3c322295a8e3fb87a902154426324954903fe445c13991090d361a7cb5192fca71b14d49c6559f8cba111cacf56cfaaca289a945cfc720e64a2ab66c64922455b2e2238684ad93112431d8684ad8f196c34056c58e9215ec33a9012ad87190431e8a329f733ee42a352c5913a226c3c08fad25895b062df9516a5174a2c28256bf8ae218fcb5ec66903fa21f29dac6dd27695aee3339346a35346a43b55611ac225ac22dcc66d0b714c860fc9320aadf07fcab752cd8c920a14110950f04464b34ab047618a3e1d82aa3c4cd0a8d212e4258fc92a8d5ae60ff867104e6096ab5bd0c3118a1fcc42884730ed6183428256a988ae5aa2b5ac4470a8d5ace3229122ad63199c3b556afaac21a6c2f190fa957b19a455e56ad8c3e189c34d56aba92e0972b54c647211d5a9e10482150c652af63338abcad4b07fcac886490ce2423c891822322125a8aa8fc6830d02547c39256a383e643eab50c4570d411ae62b8838d0d715a7e1d28432a1a71e04869832d0ea15a760599258ad3719442908762ad3314bc28951e9aa5247a2b4bc47120c95a562d584c2ad270424164569183fa1d52926c57b24995a3eaef875cad1b414c8ff5687803e5a1ab2ec6490d354d3e336965ca0cb4194302860b269e1d32931c6df071a498a430c5cd10c15a2e3369642a3b347642de55978dbe565ab44c6192d1142f633b90bcad134c4421583dd08d15a1e0328116a44715c491191fead0b05440c845b98c8617642dc55bb84e256eab41c7151ffd493623c924cabbf1b0428955c5ab8a263aa00c1f12a1e50022dcd5df0b7159f640294a2a3d70fb434091eb086559e68be905322b5081623c851b2cf240920e4c205039149a67e3878124d20cc2b3cc3f70a5d59ce29b931ca403480444e565d8c865972b18c3e508c5588e0fe965aab7707fc9ad53538a6e56ea931c5cd27264d4a66cc46f0996336444951ad8dbe46b2832c891112622f445892c4975742ec23390648c23498cb398bab08e21b7c50d8a67051e1c0cb11834706a218445015623975613f493196592c45498eb398bab08e21b7c50d828f24c60d1c1a8835314062a3437f8610a4c759cc50d828f0e3a2eac23886df24c6588e546960f1755492e3b488bf249622f2931cfff1fce280c54283490e0218425d6c14b03212eaeb3c85712c621734b11967d2c622eb437f96232cf2173431b92630dbe0a5437b830b06820b3416591b9161a068c4c78589068e218c434943d05e220d4451871b037240bc8368baa975b2eb4b1196312cf217342b8967ca5871b7c961567d8dbe286c533828f258711bc9614bd586923f0a5d6d6232c6259e42e6863724c61b7c14a86f706160d0416682cb161a068c2c4886310d220d44518bd506a640bc5d64bd58616539c17887170e3606640f38bd5039d588e9318a752cf2588cb18967d14360a8e1519681869a263ab3fc57b0bee343ab3eca752c062a32b3dc4a905e9588e9389622acf359e454156038e3a0d4cb015679a09a498ab3bc08b100d0ace14782b2ab9f219c41786df091e573c392517b8dea45eab3ac3411ff559ceab29262acdb0d2c4c75631acda29d454392630686194c36f82852146599493986bb0d821484b1885711462280c31f858b03fa218cb2d8a448ecb19443b256718cda1c6cb21566fa9e22a32b36d263068659b2847c27b211d4b3e1a5866903fa4b3ab36ca8324c61bd48518a86acd7542c0af42a38b9a18dc37f86df118222fcae2886910ce16241518726acd319a483756679126213427f55c58b9a15c437f86df118222fc43488672b8a224a2c5c63f0b1642940d185bf2a1e1a6ab32c6450ec5598e14a830b05e52f560dc81cd2b7a2f52b30c28f24ed18460ae8fd12b2a1fbc3088504acbf1df431394e8acbb176434d565b8cd60fb443c554bab8e213a45bc15d1f5e1fcc8618851116e552aae3c3f12b8d596638b96478a721deaaa5c74f0c0e55c2931ca8b24c61b7cb238a8d0dfe2a34aa58a1aacaf18a411356558c920892b27c6d525ae0fec28d52c5a58a1d32b23d6470dfe1b7c9d4964e872f0e5c1c243018dbe135c1808728aca71954b28c2710449555eaaa95570a25593e1a692550c7a2a0aab6c1c72ad959363338768ac97170c410564983ca) (q (ReplayFast.packedGroup 6 0x204e89c83910c7a434c3798ab3165e0e345b195b50cba11041f68813101e200c40c90a50b7e170455b8bd29567434c89c90d5072218f43798ab316ba2cac32e844107da0e34a828813101e200c40c90a50b7e17045e28ab7ad3e57ca559d0d30d7644e41c886f90de61b64360853326f247dc30c86290c4e19dc2fb851b235e4b149b08b391566170455b53618c7a0e34ada8813102a200c45992a30e9e068c19d9360a58b1bcc52651398de62a82888d1ff072143561c895dd0de63ecc51c5039a0724cfa869c6f31551428688890a4a1231704b6a43918de60e4437c8a92971b42247f58fb696cf0d2419a4b579162219c45988730e021b6436186bb0b4e56643934ae18d763ffa1c8c6f9072229622e4c67120210e461c886f915c228121c8c3910dfe5ca45ab861109a2172437c86d90d7619a45b392c50ed6445446088bd118616fc81a87810f064cfc30486350c72151c21e913915212d9e1a7839096af2d5c4558fad07221bfc3b6834d07212d5e57083910dfe5ca437c86d916ae281453b866906964244b4b4b57ae52472c37c8a330caa1be4b94839115c2472c51993a30d8214747ed83f729ca54d4045815f01fa1bfc36186bb140a291c534834f01662d5c44f957903722e325abc6d925892d3eb2188be95c317243e8c30b06a249621c8d0d30b920e448fb44ff91621d321c8c3910c22434c29985350b9219cc37c86bb14ee057492d90d510990e4637c97290b92434c1c884ff0ce61aec3e8853715c22d3cb2194f111622d9c56ac639267d1f4626885430ce61b0c35d8b5706a614e485094f115aa2f041a487d095c313fc37c85c921a61aec29b84d10ce64eac2a3844715c14eae42d90d5ac8629a2571c3f70a3513fe86991f70b910fce213852e87231344b94829f0db221d41f988ab21120e421f9c6f92e521724869919f10ea06143e986bb24f64cfc19d86030c7253c4b1e83530616598c571836d03720d249e6439188e2467c86a925b1f6613fc42c88b107e6151c417848709160f2407881372d460e42949c4d1116222ac41788671fd60ce435b86b10526122c88a96490e51496636186bb2b49434e37c8a968d271a4c3195065909e207c92c45a98092011c2d44be38cca1c042b984710c72171cb9689cd0e9a417c90080470376135c45988b1045e21cc43b95c710fa20bc43385a50d020fccadc967d2a3d2f7e01a8039091d172637c8a8f0df217245f18a968b9317240fe870117be5ca437c86d9069641fc45f88bd1072219c3c091cb25261844268927b0e520cec9d54bdf8df229dc36c86f92e5217245f18bdf152e0d2c8694bdf88e22f7c37f866906964194848d0910ed54f36132904ea757291c17e86690dfe1dac46090352d7606149158376a5271c0451993a314d211bc26584990752291a869c7012d2e41fc848d0d311792f8e35d936f17c61dd433786bb2e521be436c966303722a44b968a8e97c71aeca794ae58a92151c09e80d328d52b86a788a90959746d48e54ab78166370a558c66f26f1172637c85c90c222ac45f18ae115ca1aec37c8ab706a653c43bd8ae30a6a536c5654be3a4f20d4455897290df21bcc36c86bb17be598c0dc8fbf2e5a2f8a7dfc6712d72192413981c30d361a7c1f285fc97b714747ed4ab195621724308834d2e521be45ed8fbf117a1e048e586bf212228cc53b93a32c2629a454894db148d424637c8a8e9f7f41fc5474bdb8dfe47b4b944ab18df25ca42e4861115c21bfc8f690ab15aa22fc45e88390f02472c55893a315962adc23795f68b93172437c8a048b93172437c8bdb152e1b64b9484d1139a1be4548972906a20c2c8fc827b2e5206141b6833b275649ea5edd7290df22f7c8fc81850dfe1b641a8830b17b62a6413d836d25261bfc7df4bdb8db22d9631c874d11563eb484845c989a25ca437c86d90b9253c45ed86390e9a22d43c18547088e2d92599c4a909e1273638086390b8e4f322e4d7290df21b6436186bb06160d4ca7882f303725cb457186f929e21b64b9486c306a61aec18582f303725cb44e689d10e02134414f8b3310b222742a48547222a1ca409e80d30b92172ca354b338d7e1e048cf91cb17825804599572d8c7256f49e0874cae570d247b157298df21bdc54a4b8d85fa0bda55fc65d0cbe2afa5c5cb8b1732170c5c84b07960e2e32b93cb9b173e17345c757258e160c541a9873d0aa24922b91c2852e4317a435051df887e0fb48ef571fad0211247f4571d8dde4a329c0cfb327024a8a8fcc6e509a21bfc8fc519181224642b8dc3d907715c662999716a6831c3c39f52318cb64d0484851d1850a5912834c3532cb113d627a906924621dbc42886a50c064742b8bc353260152861f294a0ae2b1c1c8485713888e18e42a388ad0e995c4618a87110e795c3e3c091feae1b1bfc3b4570b8686428ab84c76f233e22f2b83d05323955c161fb9624a4031b7c31c9201205d50d60e994349e333c7c6f784851e315c0e76e8eeb090a377a80cc14b2031043e3d2810eae0316fc2cd56ff88e6455ab7ed5592df7443c8ff509f899a151c84f8724ad5719c40ff82732d56089ab75c6472dd55be61f7887c90970d34425540185025002b3fc5792cfd404e3a49012a0231d2480840b5878602d23cec1e50f3901b6032806cab770cfcadd56b18e0e5ac2926c7492499) (ReplayFast.packedGroup 6 0x5fc26b86f7015e18444a1834d132a2cfc45f899110722eec08f923882ff1bdc1c8840d126202bc3088943069a1bfc14f86d90d861aec0bf89eb04d60c2c4ca88bf10722cfc3e8899115da2eec91c811d05ee06e444f80b316dd2cfe4ca88bf10ce103437f86f90dee1b645f0872493d71bdc1c8840d12860d3435d934d132a230481a887313d62f94b2581b92cc60d4457681fd24522dba4f5c9430dee0e442068931015e18441a6934d132a22fc41c830b0dfe1b0c35d87d113222bb45dd81fd2062437491c417f8dee0e442068931015e18444a1834d0df2132c0bf934d17762654460899110d22f848528b3f2746279e5e6960b16dd265620686ff0dee1dac944866115da1f445f2417f9286103449884cb0dee1b6414f8391015e18441a6826b17761bfc3b688c1117e21cc433899117ca42d48d1817e932322f483988c107221bdc3e88aed16de44f45e693a3167e0cae1f696be82ff230c3dc88c110d2132c5dd89eb13ce13543919017214a1f9c59f909d274603440638bcd02ba05fa135c6ff0cb65714aa793630656078480b80d52aa21f9c3ee826a92f31be437987d106a23efa4a1c34d081a1bfc1c8863d0db24952498c6d9072210342da834d0dfe18f492a45b58dee29820ddc6ff2d024adc9da40af87222d7445e878123fe24c45ae88c30f7222fc43388c110ee207c1c886f90de61bdc4bc81bb172a02bc3368b9b2e4e2d3431b96d6815f103437f86f70d7602bc2df85b70b6a06e41d29523169902be0fe8669069a1bdc4c88995081a1bfc14f86d90e4e1c9417e814109b22f5c0dc9031113e0784057894297af1bdc36186bb0b7a0bdc1d2811d169a02cc21c8545030106ee5ae88c1117e219c46187b912621bdc4bc834d13222654439840d0dfe0e4414f86d90d861aec2e1964b216a225c39281b903760bf40a083c505ee047418187e7213a0624057818092f31bdc439840d07221b0c35d8ac712f22e54b2590b503720bf41a882f292f31bdc3e88ac692632d744618783117a1e0445f8391178a25e4206839110ce1bfc88a85d10b86173c36c84d10e5220bc37b829f17ae2f7c57287d112612f5e20684d10dee0a7c5f449798d761bdc2068b5d117e0e4445e8781178a1bfc43384d1276a44542df85c3069a1b6439485d10b9e230c3c188c1206a0a7c33481fd12f202cc120804703723ef42db8bd69f7b1bdc14f8bd70dee0a7c33689e715c925e61c8840d16ba22fc43386ff222a170c26893b5117a1e045e286f712f22dac3368b6e92f310341c88b5d117e219c37f91150ba2170c2e786d909a21ca445e8781178a230c3c186f7053e25e45f4c9e517af278457249798d761bdc2068b5d117e0e4445e8781178a1bfc43384d1222a16fc2e885cf0db21ca44618783053e16dc0dc889f008625e45724b5d881a1bfc7de4ac58ba22b92206cac507222d74206914317a722ac574cfeb1f5a0d345c3440d881a2b141c8863d16ba2ba499f88ab1f5a1bcc1a6876f0cd2282a409c70714dd103656288130ce20e4431e8ae9267e22cc40a886906761bcc35f86bd04f61924aa481ff07d64bf4113915d034628e4aac840d2d812f2e829876e96bb1bcc5ae4bc58c7a4cfa435c86b2dbd2e7e26392aa96bb2d745544b998a36155428c42b58df21bcc36086bf0d7a1aec32482852b220ddc15a831b063a2ce4a8790fb08ba1a6cae185fc8b171924142833f0b152e1e3b7876d0c1e42da5b9c1fd2b8d2da68d2913c96c75654282487f871a18fc43f4b5da9e2204a5a5c5fd0d412d0e460927e891b11c41c6848c96731924a87869e965f199c1f690b890ff10fc43f47c98f921f9a595c52f1f25204e37986f710262a9a592c30b06dd2bc632d8af09027204c89c865b07222c94b46876e964b0d344094af191563eb4575c34d0edd2ace31b838d1566472a570c70723d92b6645e8fc720e63eda567c70523d92ade32d876e90274b141c88ac50c7a204c86985710de61b045678ab717322f5c8b1927917962bac89e83f10cd6442a55bcacf21a61be437986bb156e08b4059834915b22e1c1a994e70ef63f9c29a85f7160e2b7e4408dae95b30e445628ab703fa2b3c31e857115b2552c89e4ad99026434c37986c115b2458c53e4ad98de62a2255bcacf07222b1431e881321a61bcc36c86c1156e45d45708adf22c62b6255bc6f30d762ada567cacf15d31bcc52f4acf87222b1431e90d30de61b6435d8af1227219748b48447267e22cc45a881f10ee1e0cb6b85470b7e17042628acf01660d240fe84392da20e945e29353176d2b3e5928b2b15d22b3c1a9967296571b0c35d8357230e55145db4b2595b24bfc5e24b1f888e4cfc4568fe095e32b141c8863d0de64cfc45a87831fc2111c5504ac58de61bdc553483d8e1220f2409d0d30de61bdc35d8813158a3ffc5784ac58dee1bcc4098be90cbe1bdc3798b9f07222d0c1c6863716e61104562881b102256d2562c0b307da10da409d0d310261bcc58f8ac516952c660748464958b0fb43798b99088219741c88ae1158a02cc21b970f10352ade7ff8ac49567418cada4813a272435486983910df21bcc37b88130a862acc5958525071a11247bd95f91f252ace8ff88b50f0622cc40a88690a8618f42308ab31632111c7ca8fe10a6e2c92559c38d08924294b6f8f710b7e17041ea95f316d1))))) (q (q (q (ReplayFast.packedGroup 6 0x532c3f38abc96af1c9426b9089167a270e89e89c2967b1a0406a803721c92c9e226897d21c52b4e20688b110ce1b641d88725066a20c481788ab211205fc3da49c182fe22cc43483910c7a0ec436c85870302103445888670e4a120c19a8831205e22ac84487b510b7197c057885b17721f44569485ba746197430680af27162d823dac0af0f69060641883910c7a0ec436c88b310d2161c20688b110ce40bc455908902fe02bc38088350e4a184424181810c1a19645de93a327162f3a0c0c6d9072210344588867076222cc434863d0e02161c39284d7106a1844418838b205e22ac844887702fe02bc0c086810f6b2ef49d1885b179d06062068701076222cc43985a5074a169c45888670db21c94262839110d242d44bc955911561ed4057829f0d821aeca3680c901aa034c82f8bbd097e2d5c08e8347030120c61c8863d07621b6445988690b0e0e2caac88b110ce21dc439858b02fe02bc206829f16822e6c59e87010cb241b485a87250d061a040e984d701aa51b20bfc3b107222e5c2c58391172e05fc057840d17362cf441a8611106222ac8ff48358e024ab2418c835081a02bc0bf8b9b167a1c044188391172e0ec436c89c1164e47fc45888670e4a131408f83a50b4a198c58e49c197b640ba418cb9702fe0ec4057839123fe22cc455886921124294596913d16391f5e2988f7c856b4dfc852417f815e1bdc555840d056a20c41c38b71066a18441c8817f0c62191c1d886d90c7a2e7499f88b50f061f5c21e854690630ec41c886d9172e18f4960933e856b0ec405783910dee1b6415a8bd10c7a2dd405786f7056a2f440bf86310c52191c1d8840d07221b641c389c1173a115c418869e93830e2c1c38bd1053e0cec8a188b3116222d443488670f062f2430883350e5a25e44e189c115c92f26318864708ae1f5e21187d7084d0ad615a86f7015e0e4436c8aab174718f48ba42b5815e29420bfc0af072205fc15a8ba316c258ec8ff4bbf8e024f1a5d1c391056a02bc0bf91ff1156422489e8a80856b0ad40bf8162856b1bdc057817f17a21b641c8840d07620cfc5d1815d1d523a9c2aa82b497472e74555417f867e1afc1d8840d07221b6480886570cda05fc5cb8b9d866a184431e933f116622c4434882f10ce556488a872d03461abc17e9693091505fe1d880af081a0e4437b86d927462dc41c3817f0c7a2dd6b7d858682ff2dd45f3817f177d2e5e05786f715552dc6323845713292d165b6913d179126561fb851d08451f5e3148647042e54922c5c99521490ec620683910b9a02bc5a283b10fae2d045ce858b16e12d161c8840d0b8602bc5a28b6d07620e4420685c3015e1f5c5a28b3d0b162e5a5a2c66d0b7e2bce324911a90b744f45b848318d7e1af4319820d084d1f5e1c8840d0b8602bc54f840d072217340578aa50b7e191c9c783b1015e10f422b8a63072218f42068611066a4f821d8c40d015e1bdc5d18fbd066a18441c885cd17d6170c5f3866d0b7e0ec45e88b75227a44b48448b9b10ae191c34c843d22d90ec605786f716ea103405786f717463ef419a86110df21aec1c88be907aa0e942e68beb0b7e170c5f391270cda20c41d887d70d32191c8e18b448faf02bc37b86bf2cba10f40dc826501d2118c80881fb04862bcc33580b308721f5c11e4831874a1aec33680af0dee2e8c20683910db22efc381846f093220c441c88271736216c44d8647213d20c6265870310613ef637b840d072217340578beb0b862f9c7de866d2ac13ef605786f7081a0e442e68beb08ae2d145ba8ba30c7e10f42df96cd2ba21bdc0578af30cd60fb435d840d07222fa41d2880f103202cc21a4be98b8617345f58be70cda5bda2c5c39123fe22cc4348391081a561405786d90b162a925edd70f11392f5e8da92fa973702bc9d88a3c800b13445e288b1105e2f7c45a878310ce22cc434863d222a161caac872d0d5e0e2c0ee848b15ca00149974b3f8dfe2cfa5aec38d2396479c9054b3fa9aa4ed256dc5c327112af64bc8302932b443c8e549918b9a56724bcc5d103ba55624a1c5cf0e46151c2a480d3089d1ec6a3487b0926342248f74467a27a119cb26433589a218420bfc4cb08de4bda08fc6c10d764d72057c11f081a1bfc1c8834d015e494c8a140af815e0d3420686ff07221bdc35d8a0d06a21f44b318a9d0372170c33085a720d61daa057c11f081a02bc49886110dfe0e442b886f70d8219a40fe834b0ed622f47e38781066a05648a1958f17b628ec31f8b2f149d05f609e818b21360c0a08fc40d015e24c43088943023e05fc4c881850dfe25e494488c30f722304434817d09960e4437b86d90b1629c451d8a4f2746563c7fe4979823e1bdc4a189791419264619d826b86160dda0bec17d02ff0a1408f417d881a02bc4988611023e1bdc1c88943069a0cec37f86d90d861aec4ca96a92dd62af4336876b1322230445f88c304d621cc41c87b905fa592c1bb81b9030a0bdc08e817d247206040ae817f14e126564ca840d015e24c4308811f0722250c1a6833b0db21aec13589910cda570c1858377031a27ae33686492b225aba4cac11f0dee0e44206893112860cec37f8a3b12f2283494495a9117d264637b8a9c84d71bfc2e18661270a1caa0bfc6f727462d7c0598ada823f0e44206893102fe135c0dd840d1262) (ReplayFast.packedGroup 6 0x2cea379c66325ed12762378703099618f45e288b3116222d4434882f1072219c3c1838b17be12748178ac52af1173e5f284d716dd161e05793b11651113e2b8887e847b368c728816f1d9506060239434800b02bc1a986bb015e10342da80050c2244ac1c886f90de649e43bd8fe70a6a14cc2fb818115922e942e1972a83030e440c080af081a16d400286110d761dec29a8fe724f244ac36c8ba3156a2d4c5f18b50830302bc20685b5000a184435d877b0a6614d493c912b072215c437b8ad117522eec5aa86370f75001605794f10b0e1bcc2a1823d0f9a113c278840d0b6a13441c8829f0db2060431e8bc5116622c445a8869105e1e0c1c58bdf061600142e685d1134a2b3457283491e5506062da840d07221bdc14f86d9135a26a45dd818116a9161e11e87cd089e16d420683910dee1aec4bc96630fa206e42c387010b8620d488a8bbb2bea228a2c3c5b5081a0e4414f86d9176a26844ce818116a1113e20685b509a202bc1c886f7089e173c396918729e2161a396c5cf089e02bc20685b509a20e4437c86f30dee0a7c36c86bb12f217dc2c385372cc606e43968b6b16de1c04ade91bf27691cb6268872d13ca27840c08be48e5b1c042e196dd1ebe0d24576458796be2f1c2c38bcc8b9f113c057840d0b6a0e4437b829f0db219cc3be89bf13762d7c0c094f11799113e057840d0b6a0e4414f86d90d76113c98e80050b7e57cc25994e6889f0e4420685b5178a22d43c188b310ee20d431e80af09a20a7c36c872d0b9e17e4313866f0f6a58940ac844f15724d6c573444f8692113a3dacb5926b62f0a2e7c5370a8e2d6422385ce8e5b461c5ac935b0b9f53c45e145878e025b72227c1fd25250e2e1c585cf0b0d060626885cd030108f605783530b6a1034268844f230644f4844885722da034c223884f206a11c436c8825105e122c09b83911746121c1c4838b0f6a1c04adc886710060a7c404866b076202cc02483af101620143f487870ba21cb40ee901728ea1624304823c901302bc37b94f106162f9492c8aec889f20942da840d07220a7c36c885b09a211c441784870716122c89691ff10ea467c455813710b242248b6925b01a603c408587a51012113c2e6800490b71bdc52748258b6a0e4437b884d116244f45e28a4e8f6b16d423884fd081a134405783910dee0a7c36c86c30d7620bc43384872b724454394838b0b7e170c2e882fd05ea20945d1913d2112215c2a187b52be64c742598538904b1b0c35d840d0db216d426888670e520bf417a8391222a170c2df857108e2224c417848b01e64ed405786f7053e20945aa885b16d520962688471091604e4896919f10b2250c913882490b757cc259931c8f6b279457245b58f6a216c2da839112f247fc4559089215e0fc45a447b590b602bc3da94f117011ed605794f110b602bc20683910df21bcc1a987b516f61df429b91870ce62b0c2fb8b910692463a3dac6bb015e216c1a986c306160bd45a4840d12fa1ed41c886f30db2124426684f109ae2e443e892b9158526462e188a092fb02bc3da885b29e22e124bcd4f1015d21ae0ae925f0d6e140242dc5b5081a0e442e687b50c7a28fc42d88b310ee5b5c52b485ba22216d2418d1ff034622cc43495588f9b0d4c05747cb88e64e2a3dac0af29e21ed20bfc17f0a091ed635d80af1ffe27f451f8349015e1aeca7980b30d7602bc1c885b50c7a10342b886f90de614d429987bb170217343da47bb82ba0fc45b987f1109e1edea9f8fd08f6b3ffc9d8835329ce17dc56f454d869205741f887550f6a1fc4427854c8f6b061c059866b069207f42b89035103e2dcc9148241243618dc0ea844528351d560ae83f11ffa1edc8398fc70a9b141435b907689af1c0c1d4866315b505fe42987bb030502be0bf80af14c5120e32e8990876302cc832913c857b19942d241c18c7e21ac85241978c92499a0bfc6f7015e05fc55541818c6e5b5c2238887111a200c43387830b0e1624396854d071607740c3818928d505fe1c891ff072218f40bf83b1015e103414f86d9116622c445588b510d2219c84487832ab2161c8178037071620c40c089ed0f6a2f6419a872d12f22b920c0c40d032e1ac4357818110620e441d886d91162219c81788ab2112070442d8b9d06760af432e860f072218f405786d9157e2db492c83470ea9070620688b310ee0ec41c8863d09065b5c30886830d020354434955903b6065c357818110621b642c3838b070e00dc4588867205e22ac844882f206a02bc2b8829f09ae25f4a6587870f1e1f9c3e687cb135e21e41f889c1157a10341d8817f015e1be437986d90d861cb424281c093830e4431e83b10d0210f432a8994838307045a249af83b606560ca81a683831a0c0ed829f03822b7405981a7256a06541a48240838308b4ab195a3039a07045868dea92fb26bc9d189c2890710340cb86af076222c4433882f116621dc43480af07220a7c36c84d712fa18f4341868101aa55640ed8587071600dc2c5878b104a113426884830e59135e26b95cb0e59120e31e86830d020354aac81db16c2161a0cbc831072218f41d886d9116621a42c3838b2ab200dc20688b110ce21dc455858b015e0a7c3928727222a135c24189792446065c56989c120be1a0406a8b270e4a135c19a902f16ae2cf49d189ae96c3)) (q (ReplayFast.packedGroup 6 0x2c2c58150f58d32508a430c63710c143962bc857d074233b41ff841f299e300a870c5790af64382871c3c52a31438634b915ea1bf33dc24b8c56a10318f43719080a1bb15e42be8b7ca1ab33f45508b759a1e2dd467a50d38af20f52659c6230af2186c2bd85f719661a7a85cd0b91a11339e678843119cd432e07390c182a6064285cccdf190e502403b807b28e6341285bc0df032142d636386d1213f013402884bea137012c923430583ae0c1284cc4190a5d41ee1f19442a0f303d4833506d81ea51ba42cc57b0afa2162832c0d90321418e0f4824920f5417e44e8724a09704e4a305047867e504281bc63f26f5405e12691b697b30c143e481a697031b4c35f8211059a4b2a140c6230c360a045ec8b810d352f665ec861b2246423c808c1ed16a92f6613d86c70c4618b4369861b0d7e0c54847835105ea097c1ba8d8501ba2f64a10819096cf1b1c35f8b670e753f762e185c1154130367ee816902d630327f0c68320ba173a5b7c6c70af215ec35f8b6f0e753f76624817518213efe5138fbd867a2aaa795cf2b19c132166428c7a9f5f3ebc1e983d119d53ebe95e8cfa9ebf15e42be94029e5733cc2d18ca8990b31dc2d18c84985b32542428c2c97ff2ffc602848517dd37ae15d93fa9b5b343c66f858519352f9e3748be6972f2e5c65c4ccf827e43fa659c1f70e59328e311861b06ca1a6a645c62d0c36411a623c62d0c3608a2607c34721f12fa6311861b0d3d2f9e31e90a097c750346214be18572089a5ebcbd70e4d2f7e6238c0f02de317a5edc1ed039d2f6687686c70da60bd417981450c4615e430d857b0d3e1a6c1f280e703da4cf42fe4bd183ba07846464bcf850a0dd25e6c35104f60dd25e4c63d21652f1e19f8376977b0784068826e977700fc0f790e09773322c2c28ca2976b1c8c8154ba985a60bca445c6c70da615ec2bf82f511164b425d2c62d0c360894140c273050241ea55cc2ab265d10b60f98ab907ce10b25cec6bf22412e6e068817c972f30c42428cb29723326c66782ab18852e060f6907a96f715e42bd807700ea17ea5bac67f197d2dce36386d3049a09241794b71801254ea5b7c73d07ce457a5b6c0fd28a12dae0f4837495df0d245774b678d8e15e42bd86bf0bee07b439e8b6187ce17ea5afc35106e92d66a468b5787c611a25aac3e50e592d4e5548a970b862a7a5a8c6210c521a6a5a4c5350ef52d1654f8aa90b8e2a9259ec3e321f613ea59dc3e321bd2cde3088a8896533bbc7cc85451f252c9e01781cb076d2c9637f86df066a24c49ee4b1b866a1ca258bd2d71fb92c5623991f295db190436d85c7277e45f2572c5f30bea01fa56fc04d15bb36fc735816f1ddd273636d89cc95b73e547c484311b812b4e23c93e495a30fb49b94ac98cce5c32562c6730e26570a561c06500d213da55ed14f1de52ae601f9494835b193c0d6953c92ef25dc4ba8030956b432c3a04ab18e9614ba4f6c71d05361b5a4f2c34d25123f2483b49e1892e39b24e1c0ab0c92023a4e0c051299126fe0598daa9377518c28c49af869a2cba35cc6e90d7126b62788f9893535894313877c934b03f495349a1828e4a624ced0f509c125f633486f892f30d0c83049438a6a4c0243fc50d0a4921d60b58dac867311ccb5b928b067222f4aad485ba0d6208242cc3d7077120d619f8b24893b1c2424e48278e92576c28d482588e247c2404c1fd245244c47d747d18ae218f483c91428f9b07f45b3440b843a167a202c40b0c0e1012396c57b0af217f237cd0370df21aac88e46f98ed61a9481b46f79fce073a2e7c6390e9d16de14793988b6b1c1c3b545b38b7a16dc1c095428b0f18e4859439183fe0e4226bce5302de369a24ec6632095103638293b8875b07b417843918cee43021c5c63d25650e263a495ae81e754a48f4952f0e9d02be002803f007a0b3a002c29f0db20e4420680050b6a1c0c23784cb093a02bc31e91ff244622cc45888ab10d220bc41c886721120e2c243848b0e521c941c480f30272170c89e846f093216cc1d640af893a10342da800509961c0c36c80af0e4a226c41387d1213102be1c8840d0b8616fc24e84fd0b6a001424880af0d76477439684d70cde4f4c29c877689af10341c885cd015e1be437b93b117c1127626b8587000a02bc36085cf22c610342da861107221bdc36c829f093a293a2e7c40d0b6a001426583910f9a20245ae85ce90131f3420685b5000a132c38183910dee1b6440445cf962a20d42e7861090132dac58d85c3272646b22e7c40d0b6a00142658703015e0e4437b86d90d762ac4404926316ba173a404c0af0d762ac420685b5000a132c37b86d9162a2c6c4e68b168b0f161c20685b5000a02bc33986bb1012590c4584809a2221bdc26b8b5e8fa3047405786bb0f6b0d4ca73458789ae1bdc5ac8b5f081a001438186d90b6a132c1c885c30e4a22743c0928289af10342da8005099611bc38180af07221b6436086bb053e1ed424e861109ae2d743e8883910ce126439293b5074a16fcaf988090b0e5b9c5e148099562458c59b47d187221ed436c863d09fd1f369d880ae8f6b02bca7886d9072210342da80050996135c05786f70d821aec3da86110f9a5614396916327622f1a3e6c4cb179a173c29991f48f6b0e4420685b5000a132c38186f72dba2a8a396c6f71736) (ReplayFast.packedGroup 6 0x64c02b80c1053e06f495a41bfa7f6222a02cc03b0afe15f484d4055981203345918baf17ee2fb442c8055196a313c0668cb9092e1f1463c80c1175a03340008387172e294a02ac88b1812030c3e2805520c60dac608405591162fdc5be8baf17da21643e2805500b2015c0008bfd06d631fc63b8c8518f60de424b83af0f66202c00781be97fb222c3e2836b18912fb636386d117da12fa5d9c0010af230b424283351882309c2c28bb297ef302406680cf0f8a31f45b68cb6975f2c8c06090c1175d2fc6311861b15ca1a6a5d7c7c5190d2c8e60487c516462ebc2b1855d19012ebe0678cf49647302406786c70da22c8c25f8be119e92c8e60487c517e22fdc5d78bfd164631242b08c5697fb31fc2b08cf6975f00041c3862b0c3610ac2b08c869647150c06680c30f8a015402c80010af215ec5fc8c1118f231ec5be906306f2125c64283af16462ebc402838d107e136a5fcc5611a092fde60480cf0f8a31f4676855519e12fc62bd857d07792fb61eb941896e3052ca394b6d86d6222a3e2c0cb018a300ca198bed0f8a2fc4a8e816917e51f160658c0316e250cc5be8c07018a2fb48318bf917c230042d18bf700962db43e24bf7800215e42bd803f139216145fb47c58196300c5b880c517da50cc5f9816d17fa09348b941bd837a1f12602c7c70fc60c0a601c0c5184602248548b7097c315ec2be8260976f093405c4b7d87ca43825b8c0d1197d269e2bc857f03a2076c0db8c9689bf1e543d08b7101410f56068818a87430f0c84e4197878e427202dc1110f425262000ccdf2a6e337c2bc857d296a15ec2bf84df0002074402d8cfb0742078c0ec8cb91956084c0cb81ce80b7337c68285790afa2df402d414d993a084c897405b80020f540ec814d09be337c6828f5f2172269c654854500b5269e00083d503be137c0e881e3176e0b7c4d34bb78c5a186c6468be12839269e2bd857f039e0b6485c8197192205c46254197842230ac0cb93fe80b7016c64e8c4d02d2318c0b7817118261134650405b80b6015c16f8c2f17f244bca0e829f176d0f560a6800100b6015c26f8cdf1a0a3d7c85c942b18820f54a0e829f134e301c5dbd2ed2931113606d901687ab42e489782d905be336c0b88c5a829b000426f90b9285a053489792e905be31bca16912f05be077c625816918c10e8667d81df1929000626f90b900020e840a692e918d605a45868c54874300048a78ce3074242e466f8d051ebe33ac0698cfb289630ec01a930308990e8666f8d051ebe42e40c294048003337c6828f5f21722edc85c800109be337c6828f5f1f5e453c5fd83d5027e15e42be8c05006a1e243ca83a119be34147af914f2172151467c8543027e010436386d107fe107c6019139299e143460d804b16da12fc29c4c05a17200042a284df19be34147af8faf229e2fec09f82fd0af215f4a128b7d029a0e846648c0518060ffc3c487952949000666f85790afa443c66f8d051ebe42e45db8d0519be3d7c7d784df07aa453c0008bfb217204fc17e8c2118a63014604878900be1e5441494a5181630d4ac58c6698173d7c605814d25d231c2605cc3918521144218867f181646546184c53a1ba337a610cd0519be3d7c7d784df229e2fec85c813f006a1e2c226c7bf031642e2000cbfb217204fc17e8cdf1ebe01042bc857d28120e84034841f286630143c4805f0f2a20a42268ce11806529463480a1299e000460d849716da314a602c035006e00cc8958bee97f7329416f8c50976f03048889433011252c21eaccdf0af20f5485c8cdf1a0a3d7c67980d3027e3ebc2bc857d19d201244d38c0700661e243ca9409074201dc1ff80a1299e020405d8c20934f337c86e8d0489bf337c68285790afa32645db84df16fa301a481c0f12891137e66f8d0519322edc36386bf0e7e42e488d8f5f1f5e15e42be83a107aa107c6028c0317f61c8c2a280d309be2c345f780351205137e6008049180a1b1c36884bf17e2125c4d384de99331b1c31686d30c3615ec2bf8c9903c607940ef81d91962323c64f821117022c3476c4c99999a07840ee8cbd19322e04586888a976f2edc85c911b19be34147af8faf198642e4065803319be15e41ea94c719d1330e66f8d051ebe331c5db90b9019600cc88d8faf21a6531c6614cc998724ba463449038e46240c85c4cc7976e42e406580330d8e1afc39f911b19be34147af8faf21a6331c3918903920643fa663ccc719c52ede85c911b19be34147af8faf0af250ac5db8cc9198e0f546714cc783ca42e40658cdf009215e42be83a107fe402a5dbd0b919be34147af942b19f2150c06580330d8e1afc39f911b1f5e0104368857b0a8a331c39181e5227214348a78ce100924c0c02f8797108e457426390e52812306c034807d16da3f7425f8f2b176d457626e84910a71453e8698cdea27342e466f8d051ebe032ca27913921a6338289cc085006615e42be93030f2e443c050513188b62dea895cbf7285a2fea893ca5314b60ea451f5079809a41e288ec13f02623152652c049008e329288dc13f027a3322888c0d3289931be637816918b53f7636386d30af615fc0e7825305e92c2e67d945319d12c262bc857f242e06da581c57b16062c2c7ee85cd1611443e1ff83a0a217418c36386d305f50b161629410a1f30d749644b0b8af6))) (q (q (ReplayFast.packedGroup 6 0x24f60308717129d1dfe49e81bb122e01844a7806b002a006c03880b9126e4ec41da877f1289244603094f11221255e1a188f10e2e0d4c3bc86190c52511a48ec71726dd240646489c880af015c6d948fba0120b8c2de48f180c22442464c5cd0b862772292c33b12950186292971d1202149403088c904ca2472030c06111f523262928b2311e2255c46448c5a186231455b45258a4a24224abc34b2699254e15382a91bd1252e14792ce80c300ec01f88950a4a0d0c324894b00c227c24a5c6ff0676232429292cf051e0cfc4a548c98376232248ec3432b21149648e852492730cf448d45258376149405789168a4b149457894d68df30d3437c491d8a4a18e4057834b119f42cc467491b8696255a411c4491f25149648d80af12ba14940dd834b1239149632481bb12a618f449c891d130214944c2907f117a3f1c411495392721b9c4ac920312a525663a586ff12b1257648d898892b31924030898c92af07f44be491b8e9623ec48d864900c124d63728b68923724d448d86ff120124d645e8fc70f02472c4ab80af03762464411893492af22f43c08647229249ea48dd289037624ac564891a92a706ec952876b0cce246a411c34b2501149601f80412dc506ee0dd803b007e26aa0ddc9530a4a208c4b481bb17fa47b457086fd0e0a48344ae895712c20d4418a8c2c92a7264c4ac8993137a06ec18a83510e2214944d8882312d22ff48e588ab1f5a42ac3b489b50e0e49649c1899a8a4b208c2a189930e9601ac0388c1b0a4a254c231897b1f25254e60d8823132625a44b7920d12a525ee4bd8823132625a4372843f12b22e8c4fa4c1b92f6208c4c989690dca0ffc4fa863d183626e48ba89749837208c3a58c1b037525ee411854313261d2c035803b008201c433d8469185e01ac038867b0a8611a44c9882312d22b5445a87830c721d2c0208525186225ec2248f6b090a151a618c99312d2208c372895922ea254a617c529084930b627292590e7930a618a874096933eb4575c65b15d5264e88b8c2911f6208c5a4833b12d21b944c985ce985300fc01d81ff2ca2187c00b801508f230a40af851a985300fc411874b007607fcb2886550c3e2ff43b38017002a14c4297815f29f527d60dd8c29139e259437889f49853208c3a581bb00824464030864712bd306e32380609047208c4844c03800a0c7c39d4bf788e258424fac03f008219342cf49d78cb61a0a4cfc03f0082300a4c9cbfd11563eb4855963d17fa267c88b971513b925a6411899313ae06ec4fa89390dce2ff40ff91171312196c31c874f277222cc455870510ee3eb44c289690edd275e0dd89f5067a24e24dec1bb17fa196c33089b9219e26d24b3c6e322f906ee5fb8bfd0376259c36d86ff137a275c600c65b0c724ee24ebc03b007e07fc88b8271180225924decbfd0376259c36d86ff0c82306c92a4967837600ec01f898d0dca07fc88b8b4904e22a8419d82250c721954327896713a642842e0963d13bd25a61a390b08377208c0dd803b007e25a44d5c1ff2ca506ee41181ba92f700f401d80411a42381c70041bb985a27c44c981bb099626ac4bd871d098a275c4de93bb00e2005c00a963d02be22624ebc9f113262ff47d9885111865a0461441bb932627c436f8bfd0dfe00fc020911713d25a040dd88bf13ae219c32797010e4930b65fe89f113262cdc19a971f1853445c4f4497b97fa27c437f89930a6225ec4de866720dd309e022919a984700ec0208d411efe10047cb4c219f8230767e78ac898370d345fe49c98b8e27225ebc6db055a0aac5eb4c158ae243da609c6390ea521ae857861510d530460ba8e388eef15443bb4c0b9d5a0ab47604c099cea35f47164c079f62140258fc639163d300e3789210980319541124bfda4f224425fcc13d1be52fde19d8b4897db0ea48214bb38e02171c88a4baf925a423a5cdc6e923012e5e1db84c296ef00fc020864d2bda166c37885fe95972b2c81743898e3a001414a8388969309c4ac84b238dea5b92057c295061602ba411c34310452c261a6828f067a47a2411c1ff0ca6511a131c04f009618c431382628863533c218882287570de402f880d25d60eaa571c1ed07b616bc2fd4995a66a4b64a3c426d8cfe0f441364859a5620014160480b83d20d8c17847b383c22e6a39fd05722f906fe1a98b48837b18fc9ec40898a5e2b8c29440579eda10c47b2405580ae02245fc805700aa03048604055837e06f4044805700aa1b1c36986bf17da21643d98cf719ca437c405821316fa0b2c39f8d0117262ecc5bb480b80ae1ecc0de80c10c3618b411186d30d7e2eb41668b088f6706fc02a82171976031c9698c1c837f49c402a9099011106f602b808917f20304b42408980ae01540608089037a06fc00083870da21b4c30d8059292e041cb42899502c506f6445805525a606f2044c0570da61afc0448b93274e015402b808917261b1c3698213036206f47ee82f68113015c02a808900b206fe1b581bda88230540648cb6811350b402b8055018218b4012836706d6229a02bc7c50182015c0448c7d019203546088c79202e442a044c05500ae1f14a888c8080af01543e2805700b2303462f405780ae1f1402a80252872320202bc7c500aa1b443698c7d019203546088c79011201641098107037e1f1463a906318ee) (ReplayFast.packedGroup 6 0x318e39b8376856700dc01a833d0565318628f939c98bf0c9c3a04c5b8a4259925f8c2a9265d005600a8bf098ab005483c4b3b802a2cea59ec01516792b9600a8ae4938300544e04b17802a2c5a351c0150d45314e00a91d8989f005496b4c4d802a555a625c0152c9d30ee00a90029873005487d4c37802a43aa14bc015052d059600a8164986b00547fb4c31802a4fa2617c015227530b600a93d488f7005423d4279802a09e2611c0151f55306e00a91469833005471b4bfd802a38ba5ebc01521dd2ede00a90f09177005445d4317802a0c5a5d9c015200d2e8e00a90da96ef00548384b69802a419a454c01511512c9600a900e80630054018407f802a01fa192c01506492c8e3a4816287570f041d54abf844e080c0af449d893a41acb5849f59796173a4f8c6770ce6073a37bd2790ded27b6a2a875e93d700541f190c493d345840bd81731c75277e04180c30f2e02824eec5431649274e14289ea880f18ec2034977800a25da1d0c0490741137e06584de939f012487143398e0e0ce2404c34910111d561a48754830300dc0c049c98c7e5742241c6370905271e3729174937b1924b5546cf8d9e08ba038c44100e126e60a28190936b0514a3945b38c4e16ca4d8c57f13d926ae36f9236891b1ba4246483d8cc620f20fbc6dd03ed268e0788b04933f037405d499b81b62eda3dac7170f690e461aa8390932b196c55f400d86aa003223ec29d08f9264e00295028597001416542d1800a0b42166c00505991bee00286fa931b001497842b78d7a1afc36086bb056d262600293de930b00148dc498183fe58ca4bec0272bd125ee0ff957292ef0a54a1e49758e024f0a4b9c647262125c6313968892df09ccb5249698e0e478245bc6e5116d2596373953292c3187cb15495f8dba4d5a4aec6ff258d07de37f954e803318ecada400d83fe42f2003c01507ce07dc87840038802001c3cb80a10006003400c4959a8c640824abc00528e10e8606983a0929f3bc47b081731b81251e3c08fc7051e4d24304833086af0d5c33b9264928b0bec17981012ab924fe0b58d5e927b05a473549378d761b0425f492f80a2013423c870f097d110e09f813d0e5102c61f68443016210da495c6ff275a5932493c01f003a057a491c051009a11e4a8649199b824114736491795aa2446829971492130b9436b490183262652167c005059d23c60a3946325cd233e863888c91930054814903e90e3178c882486fa28a02f405d846908c6024c338950890b30054a50439386f20f041c947d180ea01f4a8a4161811614340b0459d81fa21922cdc71d0a7a12e2247c07700ea17fa244c5a510e210ca225c2f124de0bd221ac65d088e171c5d993950d0d08c601a80331a3508be0a78858837718dc38184cd2db5066e38184cd276902be32e8877103e11048f5407187da1974219406f8caa080c053822480d7022cac092da80c3123c354848880af194c11082270083066c0db403f802a01fc0b281f70e7500f637291a52ae100ee90d91712b11006e2f08698803300e420083c9239100560578014802f08c46e1401580ae23c40308957037600f401f801700763f9c038801900d600544978919124618e400d892b0e0238445eb8f04803300fc020859d2a82166a00ac071003201bc0dd88f100763f9c0e78231002901c6478803b1fce24440378071045e17ea118cf6304723c42035c8f100763f9c00b805712222404035801b13be17044e9401b807623c4488801a80d725842e0895e802b00ec00a806b037602e46d7801900de06ec478803b1fce073c00a806b0172018401e803f1b2a36346a58233055a0aac6cd8da506ca368201dc35311e1005e47883531222005c21a89cf11e24ec44648aa100ae259400dc06b0076010403892492a9a186431392450856154c23440179222255c4f48435139e18f400c8015002e006c4bb88f100de01c411893b1076e17ec4ee844b134606fe38a81be88970184373803d007e22841d4886f1c0a3c043c082ad0e9d08c64888435139e006400a8017003625dc0dd89270cd601ac0388469046110d602b891112ca23c4037807127622dda118c0410076015c488896512ae27a40dd892700c21954213833d03fa0fac3e8405791e24ec402b891111e24ec4117c03f008201bc038899f0c9e17fc2cd405780ae25cc488897500d601c41ff846500de17ec4b885c11845015e0dd891100ae249c220865d12ae24bc32083ed00d601c41ff846511e2018400c803f00de08c492b88b3103e21dc2198681074a16fc11795f3039e248c2d18ef4846301047b8422f837600fc02085bf0b0a112a02bc8f100c224444ab822f13d21b9c118843f138e10d41a380b300ae14d429989a322ee26e202bc06b00e224441ff846511e200540dd80b90076006c020931d076e015c2008d16886b08bc488895713d219044674231922201ac03883ff08ca00540dd80b929b908be1178957121108be31d80610dce1d34220863b0cd60fb4035807112220ffc23288f1002a06ec05c8061003201bc45988ab103e21dc34286810b7e08c421a8c19074a596caf9822f039e364a118c4410c7600f401f8237046208d4b2d8ca719ae30dc64982d9055633123bfc6392c6d01860308015037601ac05c893f1222251c48b807108d2538c49b4061927a01844a781bf0efd)) (q (ReplayFast.packedGroup 6 0x1dc03984f69db70f9c2ff8e7d80f213da4f8cdfb1c4108660cc89f0841708641054d2b9bba34ac7628ee51cfa3b6c770813900923c9a726c1491c993f0650d833d15153ec6553833d144538960b681711c493ebe01381b69d6b46740ce91129d67186c31682269c9b1d1c09587172665391630f921c9b2b1864b2b48918dc2224482f4d4f8cf63912689cd131a9d10fe33d8d95087e111c5144e45a83e4ff26ecc3d90775375e32a84289bab03aca434dc78c6e1b749a893b49243187c4904c0b981637546eb82a71bb1240e09b89028b9f1b9c2e74d918092011c0218d909a3f00d401c80331a3d34a6a59819d1c99345668a8d289ab701246ad4d4f9d6a371c0998dd69a2b034468a4d299a2a03540668d289813353c6044e3f8e2e112a70dc1e103aa3aca6b6cd6d02de386a709c0d307a243fa6b2c03901a639126a8c0451c7d30266048d511aca05ec7094f5f82d205c47494d13826e344a757c043010600cc8814e4d8afe1b5a722c3c921fd37161548dc49c7f01240238e449c7b38fc71e82ad1c99302e60582a905563aba71fc2a9055638fa764cd9d1d0a05d47254d459d7e05a472549e993d236c476a816f1cb9350e6a18d449d77033c0618db89d6f07947af4bf99c6e2fe270fce1f02e23a3a75ac139026e04bc7154df99d923ada6abc7a50f3252926a3c04b1bf1350e6a3816b02d2350a6a3cdc702ea351a6a7cd511aae05cc0b88d4e9a5f3b2c76e8eb51d023b9c09c8f269a4f349c7cb83c71f05349e1e883c31f15345668a80cb01a634ba68acd27019e3aea344c6891af2030c6934d119a2a3ebc06780c91a213ebe69480c31b01345606580d3018a34526e4ce811b1205d471d4c038e22300a6ccc16f1b31344e09e81311b91035e02580d700fd016e09b805a8d13032c0628d128d0f1a2430186869f5718e436d8fe09eff187431784289eef3a7c77381691cc9373e8d780ea9b8b04e499583089a8b35146e7816f1b890976103915504b93dc62ff8ac500fd38760b78e1c9ab7010c6ad4f6d818e03346884f6b81de048a7b2ce6f02de370a0cbc049032d3d7e1e9943a822304e499681109e8b193c3788fde925b448c13d892c9e7b052427c4f2f82a652a2795c36b04260b2a793c3c922013c463a387490a7532e61e4837919713c2630d862b084d3c0607a93269df73fcc00289089d6b01240238eb49df33c240ea8f129d9307640f28eb29d6f3adc0eb8ec89deb0aa41568ef882cf18cc28881669ceb4c341c94e19829227026b0c1e52ba9277623889dc9aaf386473a816f1ad535466ab817902da05dc6a84d57981205ac0b48d569213128c4844c119dea30440b48d6084a309448fe4ef59cfe30446c34e4383aa07847214d3d9f2634f42008f7a9a7734ec2008f7680070f240014849899a2124b7f44118822492a235c3dd08d52efe2e38bbe99db33b422e845f11760c9414483749db318ec43b8815080646643404ec1800a15ec38d92f490b3054407388589d5b07fc2bc864f0c652cee0258b3a9ce340cc29f824f049a1de2005c00b013d38de09d813f0282375a717c025017138b601a943096ef0364ab583b48b27107c96d439d8332092c02783e10b265a9c5bb839c9c2b4ccc9e84e0782a613ca60ecc1d2d6930460b58c109acf359c738816f1c2938161a983749c0315cc38484c708de20de1d48891106e410a6fdc11d126605a40b78d728c2f07f430b4df981b601fa6f9c15d14e937967658f310a8a3cba6f1c0d901b60dd26d9c04d009e0bc22a4c8570a9136be02781ed00fd369679f95f91e851bbe3778fcd1b4345bc293477181661dc26cdd31b1f2910fe224843f149536565438a31088229122c4c6e90b110b2618f935f059208bc91a4d939e7a37ec2428f449b1b111c5094d7d9d0a3a7c33f8eaa9a970c546534d218782443268ece7f1c4605bc6ba4d1b80fa01e427948b9a14a22e44314d1784a245143194d01851e559a67cc32d112533de383925499e73bec79382ab1bf113d61a6815d09e92096412884c99e3063c0c68cf115ca13b42b186a299e3063c0c68c3115ca11749f54ced88be117419287410d2e0dd241dd1c10b8e1aa441d4ce983c243fa456c54b115a1d4a66fd371109d169614a830f059d124e381905110ce49dc2d284930e492c6e36f8b1a99b71b7440188670b121c9c0d182fd0595335e28f8344999b01ec90a4cc9a7665c5260ac28f1829331e330865b248533160fa81f104412ae60788ab8998703bc5824cbd8066033484e4c93819e529230bc5730752185a4a3c33d128d201e7d696808c1b034c394872508864812305c65d088e324a208c60d0c16599a047c61f0c4e104404788069973529c2009318996f15e437886d6996b32843b6876f10a24a5a2ccc64f0b3132ae14a82ca84db078c1364ca98e1a4bfc18a83511ff2179c2f2925917ae0dba653c70d0bb61bc439d4ca191861fcc9434c9f8e0e4a9264ec14128d532663228698992f079cadf45e38e8a19b43228632838b07142f19618992b0f942354c938a8e57bc3404c91806600dc01c80351bca347420f8de285671b9c1594c8d8e1e13948564c858bd22522640c3dd08c931ee450906b22b531de330936c98eb164c7584c5f8de217a4b5091bd174613bc62f4c6f8b7e4482635d3b3215531a6272870f0de243ca633c70f2b59) (q (ReplayFast.packedGroup 6 0x349469181771a6d39966ff8dd302ee37326ebcd5904562c5e33d8b588f5711e47ed479f8f3e1eac7b5422b9cca39ac02690170e6e0dd458b92170456375c27c4e6b9cca405c39b837509d6064406c8f5d1cd605ec6df503f926639c62548eda9ccb2c5c38784e91cca1d2423c90170e6240fc7538e7109f140fe7ed84f8a02f2c5c6ac4e6586ba5c7458b870f1cca1cc4683890902c624f2807cc4f05e9403638a874712112cde59b8a568007033c00149f58cb627d24a2c6d5128910c61e1843097f304dc5fc4c1182b23042804c6392dad202e188880aa00f1c24ab44103820621927b5c12f1ed518be0a590b6811f18bc04745e38af6178a1cbc3f5072d319e2728c668d9f1b2436741b38be206ca10cc1e7043123266d988c8a00719c488449898e0226227f0c14f2045122633184888863033c218426d81aa09b2584c6e716112f660ee8bd895db19645764c538e32314a738c7491ce20fe4ad94b179a0a13a433d8461262a3f8458b4ff79d72391c0b78d969fc30fdca728fe1062a11e47ed87490e1e04140af94e507ee1cec32a806f25c610aa7f0c6f1287e554a199c34d06652c5e33d8f6d16ae2c5a56ec4a915b935766ae8f549fbb14f47cf4b978a7a2e5a718cd2b1c613a9e0828864962f058c75348c5809a128c58b4333918a0cca7d7c745045d2e6e2388b9a9ee31bc42f8873a9d4f3a9c777816b1b7d3db61f18f6781ce11a27b2cc8918ba05bc6124b5781ba2d5a718cd131bbe3b2c7738e311dc600d40f080d5078640aa77bc3e70e5e13da6abc0cf1aad3b6e7ca930b1e49275e82c905b13ad37d630c862104b51dd607587748b3304dc6fa41b38366166247ac03511e9044e08982f4914f009c0cf88a69d7b3bc475481691cd93a761f393f30bed39f618f83769cf31b0c17b4e5f819203546ce42c985925c5a726cd171f51392606680cf1e39390e31c863b147538f60ee81d71ded36666cc8ebc8d13397c3444e1b8aba11826cccd991c9138161e683c71ecd37de09b813d1bed35966898e1b1bf63a1c74c81e11ac91dd6a07807e89af135c76644f19eca3bca164c2c922a613c43ba91530591338600090ff1aca0f046704d8d818a032c68c49f18c9e3eba1d6cfe7075a38223bacd1b27620b24a4189ba89f310fc7c942c99b1a13e416485590aae15444f88ee11cfa4b4c1a98c0928de0524a47871707be1dd26c6c2c913e215646a184ef09da156418a83531c860dd26a1d2d31acd27c627c82c90aae154421283df13e20fe477080bb09ee052416485591acd27c627c82c90aae1544212838700020f7c4f8946f1c9a00b4378839e93e30b2427c85570aa210941ef855907f2401405f8d6685930b2433d8ff116ad1dd6abf87788def19fc6e142c989e20c5495784f11a361bdc802870b09f21d1c33d8e0516de08bc819853907ee30244f88d430eea0d6cb5382c91b1a302c71e816f02d235da702d2af1c0939c67ed84252bc611fc1ef920e9ccb14a46ac4e1b9dba34b475f8e811c363c9a6ebc425264a19546eb822507ea4b8c6ac4c0d8d7e1b4c3688c2297bf30345ef4e5f81a23db272dcfe71c113876098813d1ca135be7378e4b0cfe39926aec67f1ec527c64f88d5d02d638726aecd6f02d235724ddc31506a6382237bc70b28de00ac07f831506a61bda27cc9bb0aa213e41a98f491d4e0ca47ae49bb89e236047f884f10e16396c834835313761de433b80bc9cb715649574e338882293a6bcc24d206524ce74a8d7d02d23ddc49f867f1cdd13e66bc8933029e13e4278855905ba045401290a91c65384e6958e811c7605dc76a44f99266053c33d8d7909f2384c2a894ad1ab138966b38d41804a02ea69ccd311a8219fc69c4e139af213c2704d2791c7d34ae6958e9702e2389a695c16d23a91bde37b82f2926724cc6bc855109e123ee7f3871311f533367048dee926735e427885590a86333433d84f9042e24cc8549033049a092401480251fce564cb8d95751db6347c6a883651a2634ac7128e5b1c260764787493389e2156473e893328de052401580ff09ee49e438b91db039e0d6c84a4e3386b63022666c67b1af213e427885591dc239f433d8d5907ce3dc40a4893c89f30f8c2ab8ccd09f13826708867f1c1138a60b58db09adb0d945b742bb800a0aec39d4d599f263c8c33f8fa0928325046b6816b02d235626bccd7909de13b42a885591c5238cc4998e43809a306a719cd4704ea40ca6b3cdc91aa7354c6b34e299af215442ac8e29127a49e44404e299af2155c2ac83532a9a0dd431194af0e6a3a546be8e4d1aa537ee68f81691c86348c7938e5e9af335e46c0d71d0a5d35e629c870b1af23604738853906b626ee3bc8c090c4e05244dd4d818a7235e48538ff10e163ffc05e843f0cf611846c087311c9a3dda6c0ce951afa05ac6dc4d798e16381c1f3835d06ce1cec3bc86c10c4e14626b3cd7702de389a6a9c16b02d2358a6a2cd671a8a05ac0b48d529a8b35e40ba8e28927b24f477749f19c6636040ba8e78927f3514742493d927a3a9a499c9f11bf624fc49945e78bce01fa74ad00d1d7d34ae68f8df91a55398e36a82f69cb73a740b48e629c4b389474a81691cb53f3ea9b922e87f3109401483f929dd36366c68a1a9dcb0a541664297852e0b326adc0451ab539f603e8e7c9c6301240228e309dc3) (ReplayFast.packedGroup 6 0xcfc486842d2d9a289454e87eb14190e5e19f83f507be0cec1cb440b8c92423c8b59134872f1924275870f09d2298c48a8a27081628f421686a12246116c8b58a0f064a01fc1cb8f71216618f454b442d8c9217a4572845b0152558492286290853519c112440ba2522a7c2b986e50c821d3c455840b2246283cb118a50881716fc2f48be7152d0fd6b8e8aaa87bf0f7c037833b07ea29741fccbd324f50fd6b8e806f15450f7e0378aa4872f0d1c88f424f8c6e4e5a037c34300dd08de89b8244820b0414214422b849e40ca082c3f52b4d01be037822b0a5e13e2037c06f06b60da41b2822b046e378c1fc83d907ce0f7c08284a9232642a481992d3004a0924a2f8396820b01bc8ca92d3020a10921fcc06f04560d941b4835b046e16546f1804b0cf642a48ca903325a644dc127824904f2053c275814907f214a40828749094a3f3c91e83979a3e34ac73283971a490eae0b68f60872f37e46974237846e12a4037835b06d227a2128c639212508de037835b06d2253a115c67b00de0f8c4f9408b8d860bca037c08b24e208ac045806f296e3422119c5790af619ec6a7967e80df08cc33d808b00de2dd45ab8f6d17bd08ce045822b0d8e1b4436986bf0952209c294406f8cf608ac04595370d7e186c2bd8e9d229a0f9c5bd8daf0af2188c21693f9260a5c74297806f27ea2da2118c05917bd02d63a18233046e365a045c22b011602d40a9952104621c3c398971d0a5e14a41fb90c10dee563432a806f25c64862118c0b50116054ca90971d045602d404581532a42041439a84a906ba083e107823102ee05e46b142319aee05ec713420f9b6239740ba8e96811708c404580b5045619ec12883e7291a548430092db0b26087403c81490c9a167c10785ff0d761af4360875b084252dcb4a42518456102c11880b50116548433d83e700f217fc38c81490c0208ac3268b2302c6454423c83f709862d642d584270b1e581a118c0b50462022ca9081491a8508c605a808b07ce54840a4948d075608c41cd80290176359a118c0b507ce08ac04594430cf60eac30083972a4205541ba8149291a0ffc1188d67081e129c12880bd04ae3f3a1d5c397016a022ca90867b02921804a46822b0756102e1a1852e8757193421391371acd0e5e0458b1685c70de41e083ae816f146c1fe8c4a8117022c6c0822a811702d439887370e1e0f9c115867b016e022c20b83ab0bf6102c8a88b230dee542c2d685ab072e0b8a205c22b119219ec04584eb07562cec28843ab811619ec984439792120dd2171c70f1cc6130a075cc111a39022e05a873109d61c3c1f3808b072e08ac46480b7016a19ec1f3808b0bf608ac387873108161cdc275871f1d7a24fc6b384a1094a035c71880eb0a7a19cc47d40eba49a0b8c2de92450cea52d401480be81171c3c05a873103e6022c03786f68117022c25484a301d608aa045c0b50e1e1cc41d58d4301161bda1d5c22b0756359c8a88918875708ac38780b50e62102c05b84ad1a2a07b40f9873709d63ddc75e84a50756377c7658e811d72240475844ad81221bda205cfe11f5e43a21d5c1f3192207b40e8807507ce0eacab594b48757354449f8d131bf6359474d8e99088e0eaa1cbc6f70116231205bc0b50e6202dc326822b083e102a082c2050a5102de32680b50bb617c4398873709d61c3c1f3822b0cf619fc25184ad05760e5c05b8b3b11922c8c37b81051212542c81082590cf1232625484a301d75c7404440b789d6013403f84a909461c3c46280eb01121d1405b467f816a17c4275822b0cf619fc59d891922a214466a985108cff08ac05a83e70bb6232432685f107fe1cc439b84eb0e1e19ec46282311a56359c128867f0e920fdcb82863304ae19e2464c70f1fc2517c36787470e9200b45cb48c58dee02446ea46f7964656ca33fd71d0a5102de251870f121223144d880b7012619e446442bb89520aea118cd1304623b9c75f8ddf1d9634b47408e3b1926078402287971e4e1e8c76e947918e9129e639816918b90aee806877a816b0aec33d80b516b10aee76d822b016a52348609151207d02d627584a722d608ac6c08e71094e02d47b18d38816b129c49e8add04561cd405a91511d9102d672484a7127a2b74693870f057633346b7812f008a1cd41ff803509221bdc33f8f971f16277c3c58267016a533a33fce4904561c3c15d8ccd025e00d433f81e31f064c0c3cb94a522a235f256ec70f09861b041b3873a927b129476d46f78dee36e239ac4eb20c9129e25384a90e6a3bc21d5c04907551cd633d893d08c219ec274822b127a4c5c25384ad09521c3c15d849107fe104c7c487351f463c9470281e301a2012468f87870f1220143fe8f7d06f24c1c1d74735894604dc6fb8c450e6a4b9a49ece71094f129c115867b127a45445ab8918927b129c11591511db5129e33d84a71d2a14465ab8dc8894f19ec81f84a702d205bc5ab8d76894f19ec713816b16ae358a15dc2bb256108ae682822b1bae129c1f394c0894f08ac56e84a70a22523496d8ad302c514461158dd7094e54840a48ebc894f129c56e8dd707ce08ac33d9315127a2c8c753948d0c024b6c2c794f50a22058a56ecf9f15ba375c115867b0c0224f40b185112bb213e249ec4a912792b767cf867b16ae2b727b1c0df218139ae2ea8f629a4b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22624c1c62b130511ee25d805108f518463088b848bcf04c461343cd9aba179c7c783cd1ed12bfe57f85af091d35761e78d5c97f32fe471b8ec3027204f46ed4d5d87920f447ba45e787960f4c7b745e58bca179a6a9cef51bc20a9c6f84d518e022092453c199114d351e2d5867880db456408c92b100d9083610684209a73052ca444d2f8ce258725f6c70917d9152649885489a4f01dc0554d25a82a04642408fda9093111c4244825904a44f2690c4cd238134760f2946a96cb1bfc36d8b648def4b6c37b8ee10ad90ee601783b89a2b30e400d4ce58cea5732666d13d10a2230c5644cc58b9a371a65dc7071295328e41789aa992700146494c958db61c92649c3210e79324619f8c1b1cf931d6185836d19563b940f78b0d2b7e0bc262bc28f0dda3fd2628d70722b5312e2df8be6988b1bfc9524c3d80fe2e8c4384c118752462a448c28f11213026002924123ae39f42778c1a8aeb480c8ad42cf98360dd210cc219059d11d62ba847511252faeb8e8b368d971b2c39e426387fa0fec131803097bf1ba40de4bdd8e1a19d4057c63b015d2f4e2208ad089130ea42444339851e0ce22f0c66d0e361784a8b83d729a12f2e2e38faa972f11bc97c4b8f8dce58fa5b5cb0d059d0226044851496d31c3437893748943128434f4b578ce209ccaaf46999f921f7230fc61f0c4e1a625a5c6cb0e752cee6ae8f1693071d2430f862707ee560a3f5c7eb13063b4a11ac083046a1f62597cdb3201d2c860eb81e11e0d2c5e6c680c31b112bfe1ed94771b5d2bf600083871e112bd60f882f088d301ec039846887f30fe46d58e5702ea3a421fcc3f91ae605dc6af496592ca39ec76781771c692bbe3a28e451b2a49c49308fa895bb3ab40ff93f68fb307843ec4ac79b363bc22f5c5ed0bd601fa49ec93d158e3b3a1d5c3ab1de12b1e49e8e7b02f2360a34ad1450d2a1a3ca834ac19dd205b47ac4aad81aa078480547eb93061faa518cd952ac127ce388864c93df1c4473c873c93cf04d409d8dca93bf267c01494b8936336ec0b58ea0932f07548d94875932e05b443a49979d2605cc6ba49839306265a4d3c27b2a25265e7af8e228d2f03a434b8c94821704ec085498b9d0236240bc8ed4930705b40b48e5892db4fc423049659caa387a49ec93d1d1e05ac6d4493d82da05cc6b849239ec205c4736490986160b32480c5cd130923ee3a0873d0de24dda0d5c30b035632aa464c571237523162638a6e904f209c52f489583ca4c0a437c4d1104f133452947eb9cfe05dc71c47dd869641da020c2850c9222541138cc50081167e372859e8eb71aeca704743ad025c54537473594420cf455146f781c64b6a36ec6e51601112e388844a8cff0d34577464d800a4bd2300c1411d6d17ee37286e30dce2bf22f8c30b12ed16f691a86cb1fa9167e37f84d11f71165634b83768b270c4c188807e8b1f3d5c7a885451da1153e36d928e8a231b74393432389a23082190c3230641116e22d845500fd0806100803089f3187c313869e8837106c34f44e98152116c03744ad86a63f9c7048b6b05e11286336827d169510b62388410881b037443743f982f205ec71043f59c2e35a40b78e7287bf0f9c1f1869c84fb0f9c1f186a084eb0d244b2406f8c8e0fd200ad71d00de1c3c13a86bf07be1cec14086230c561b4c30d84eb09d20fe413e869f21da0bdc00a84a9226210321fcc2750a5234121efc737194501be03782750c4657f41ef406f84ea01bc19f8d6d0a524ac465d8c3d134e33fc00080390952129402a8c5718a233940978d20872f0134025891f18110aee7c393431e1d09d615d8275072e13ac274827d86ca0d6c6d98ba284ef09dc13e807e84eb5c741cb84eb09d201bc1b4835b04ea0fe4216427584ea09e46a3804d13d10fe61cb836906b60fe4254903313d10fe619d806f09d213ac1cb83f91246306a1fcc4a107f227bc60d44a193ce2faa216c98b1835103623c96988817198438291a887eb491434f4321864201fa1d6c93110ad0e5e1cb82bb8e1e0aec18a835322424f24361967a85771c3c398873705760d4c1d64397867e0fd41cb870f07be1b14117833b081a10b4a938649225213ac20596cd0959102eb8e852f0b7e1cdc2058e0d1e6a13e455684a1158113e61a5891b12ca190457a44a185565bf2216d5270c9244a4b8e84eb16422e3c5ee863f08162b1c5a6834b03fa2cba206c3f509d21c3c1ef95272be25c7432491290a5e1b14117806f081a1a845a896ef25ca522c03a80c101ba089416981b71a3e00bc1db8d911e463dec7068fa11b7e3bbc78781e3079a04dca03440d87be5c741fa852f0e1e1b14117806f067616fc2f4840d085a28c45f38a82885b1cdc38f833b098a49ec7918e0d1e6a22d409c81e10f060c1c3f387dd04de2ef406a854e881b5c74545971d0bd216fc51d8a950382293a1fac3df072e0fd419f84eb06761314250840d0d4210f452b91210db210b2256ca1514b61fac4fe442da2ce1d42206c647225217a4216896d1306261c333863d0dc61032250c64722525c7457f8997172a0a3c21687052d9a4b3c56343f5867e0fd41ef83970676128435096f508b6195c18a90c106ea0d1c5e5927a89430fd437283df0c8e44a41cb84eb067617a421688dd11e623dc333863d08190fd61ef864722520e5cb8e84eb0676) (ReplayFast.packedGroup 6 0x10c02a80590d8e1b4c08381d280b3015402180590135041e1b1836b05e9026e3698eb3286e0dac166405580861b4c04d8055020e3fcc7958426820f026c021862303b61b4c08395611e560dac1098b02820f18b430d94290461015602180552cee14740b140558086155436886c7097a026c02a814b03b600041c386230af215ec2be95610bee109c60d83bd07d1026e021805986ce0da411840558da21b1c25e86d30af615f40838059077a316460f8001070e2f8c5a340438ada0604021805505723acc623942d22a2026a15cc6d3121250da0c0c05515fa15b415c805500860604759888b285a311a0c0c6d300aa1b1c36886cd0d7e308c1f990631af20bea02ac2d1161a0b4402184271116076c311861b21ea010c168842727f60a7c2bc857f04262e5402a862d1712076c2bd85f7115e0602213c62d0c3650bc11842d180861b4c1f9821305a2109c0ed84518c46186c87a44278af2076c2bd8d7b0bed0fce0ed80010c4615e430d857b0d3e17dc9ff8b7519f631042428a5c829b076c2bc857b1715010e2b6814d15fa010c15cc50d0a59010e0a6804303a60d94445809b8c5618b462a809b01b62dcc05e41d38c5a186c118942d0449010e57e856d03b6188c30d857b0afa14b42868531077a0ae402190f515fa0ae41088b8903b600041c385790af632cc2fb807704e62e9405e8d1117c6074c5f742b983b6188c2bc861b0af60fca0a6c14d1bd62c34445823183b6188c2bc861b0af61a7c2fb90d4829b15b42139151042e0ffc5bf8b890a86076c00083870c4615e430d857b0d3e17dc5ba8aa119fa0ae411882df029a114402389d1177232b2228c1db0af615e4311861b0d3e17dc5ba8c49000200e402f882908a233d2118c6d10da6041c118442783b6188c2bc861b0af6085c1f9c69f0bee0fca0edc42721da109c032801f03b60d9c18f941d11a6045c5c04427884e076c5bd856321952dee21381db0d8e1afc39c88590e79109e6fc81db0d8e1afc5be8bbb1bf22e742138b7d16f6076a5cecdf903b61b1c35f8b7d173a2eee003873a973b37e40ed855f16fa2dee0a986c70c46186c35f873b0d3e2dec0c84b7d83b60dac5be4b6f83c23272213c1db0ab233fa0edc31521da109c36386bf062a1cec6fc83e716de076c5ce86d3059a0b2c0a78bba973b109c18a8b6f03b64b2c6454b8199a6310c1568c9a96fb1cdc5f48b75185600041c3857916cf36b45484b6195c229721f9cb7507e5109e5ce81db18c637e20edc1db1a090fce000857914ba2a441c68a3683b737e400a86c70d7e076c0a78deb187e0fca00ac4e500290fce27983e70e75076e36386bf062a076c5be86c70d7e0c5439d90471bf2076cb8e855d0c5a186c84c822483b70c5436386bf0e7637e418a83e703b600041c3862b0c36085c2138b612e3a00041c3862b0c36085c1f94b6196de37e4000857909de305c5d141db9bf2188c2bc861b0af61a7c5b081db002a346a0edcdf9062a188c30d869f16ce31245c081db17f52e0631185790c3615ec5c081f30d3e2d8261fcdf917ff15446844bfb8af615f42a184e50aa25c6c65280010072320c6658c3f027233825f9c62d0c3608925f7cc871886240c63840438086418c652438b943a287c1c58a24857300041c386c70da21b342bc86bf03e20ae469447c58f8a000401c838717f62f443c4900b0f422ffc5f7948517e52fd63e28c79019a2fd2624c7c518fa035463c4c1791e6238c1c688d697a3338c00041d39936074c65741819936060465741db99622f440ed8c8e972b447462440438092010c60b4b8980020f241e58cea97071b1c366804f20c60b7c6064b7fa8962e225a6cb83169a2e5441e8b7e96fb2df439d45398a1a14e2673d271213132c65e88cb098ff525c0754c1f99ce307a624cc7f026a31226fcc6c70d7e43ca08ac01f00ca04526f8c0e30832270a6f1c50d0a79378609a910c9bbb407c65582f10e36585a6edc30b195521fe1e9879288ab050c62a804d00020e1c315862d0c360a1c1398ba308aa109c43f80bd0135115622a917310fe534a1efc6230c360f7a6ebc06900ce1cb26eac71d0c9a12bc80f45278712149a349cf550a8a3d6a346c68d0d25372e099813d1c75372622d820c9b8f2c343da43df89520f7a6dfc749202935ee3118c8b050a5044b2e4b2196423be24c5c98b02e605b46bb4d559b9a05bc6a643df87be3cf21fac3f51aaa35ec0ba8e2a9aab05ac0b48d549b775584350866d05851d76ae9875c9b5705146be4da9883211826cdc6a1263e1a7a671c3c10796338a6c8c69f0d4219b42fe406f80de55822f5c04d293a049c2f54b7980ea01e45bc4d8d81ee21926c1d2d50a712e4e5c983769b03037cb4249f1a86e088456e80b913e23ea2089c1131c7d35f6095802b01fe4e92089c079022535d6a4690c09ae71bfc9c287289adf3fec02b48a7914e073a6b6c0350072380a44ccff3282a4ac48ac807b11312e46350869f07b619b41db45eb8bd61bea581d67f17222c0a58bcd8d162e34b26b4c1d71acb04cc613423f8cd208fa6afc0b51e2e3c1c11c8d9c8f371c3ca7f84be8c435bac22b806f8cda01bc106c621226501be350864900de1e6c11240e181c20834ac1419f833e579a6aec5af17b52e1683991568b332e1409e8598970b3b1409c8ddc913311e425d84bd0e32)) (q (ReplayFast.packedGroup 6 0x41cc2c8921f0af9142e285852c805f00a401783fb1151181613d908f0d42190c9bb45bd8e3a4eea284c7c9209513a611982d5862a1c4447d42a58ae21eea119c2a529e208ca152c52d09d214b4119856d0b7a1d242868509054a28ec5388a4f14c211bc38382d5154e132cb2688bf105e20e44d58bed071a2a749c88a9485ab199c5309119152a15c437491bb253a2892152c2d50dfe1b6c30d8623239647fc3a68a2d145228cc302964d08de132c90988bf054a2842311c8b1115620e47d68ac9148211bc2658eeb12d23a8a30dca2b0e7e28fa2fdd05322f90b562fd84551472297c526964d117a1e043ab833b050a0b5435045fba2325b0c94e8315226a17eca7b8741069a16fc2ed861b145a28a45198a110e0e11bc33388c88c37186c311907f2d6229aa311c8c1117a21a43c090a528fe1d5a30dca4714260cf45f345db942a42cc4fe45bd94e615b451e8a630a1a16f455484cb1dd63a8c7c8816b1a76525c6de45bda2322a5c51e8aab14c64a7418a8fbf18961d022bec57d145d164651c8a7d22ca29ba2c6c33d142d0b560008285259a0ddc1b982d50b221bea2bfc46f182115f651e8b1514590f361aa867704e202b493242fba06608de00080db046d08ce296857d046628dc17d850b15490bee52e8aa315420bec8e54289961a456408c941500e6009405d80ea84670a2411983cd0ad90fce7338ee8879b2c34296850d07e624ca144c52d0afa142c144857e85f722ac7d683cc85130bec2be856d0a5a142414442fb8afa14b428582fb0aff2a845528a371546489437f917d11563eb4b268a4a879b2b2452542fb8afa14b42858233079a150c2b6853105f615fc6b684550cb61da446088bf117a207c43387810af62a9c51d8a61144a242c52785d52e060c0405890fe8aff2aa45398a3d14c6294426584411f210a2600085310a661d243268ec10dfa0a245a283de851314cc298857f2d020a2445e85c70f0215ec54e457f94722aa45378a4d17a62a6a0cfc19f039d15f61198c2887e7359c6bc8e12846708cc2bf852d0ada142428687490afa2c347098d6706a20fcc05e457f846614b42b6850d253a15f65869159023201cc71245798696282a119c52d046613a6298856c891f4174ad54233846616fc296850b07be123c2bc84270cb6115419d8769117e22f44338781182613a2144c65b0ed222f414487810af7410437286db14bd15e62df82330a5a142c17dc3df091e115416882fb0ed1142e299856c89d32a9c530902f14e1123e5508a37154629745658a6c88ab1bfc409445188a221d473f81791b0d114643a8ed2884f0c2c77243f39d82123a1f4c001293a03f437d858d2cd50f7e5548aab14e628f45658a62877b16fc3b5907f0e0e29ac2ed8304846708cc2b64305945a294c538858b14d10ae6000949c85030ae417d8aa30dce2882119c52d0a1a150c299853104661c7c2df82810b7a1cd47df82d105f62adc1a3927c85f722f43c0828905eb4104a6b86e514290a066fe8f471d16278c79f4233a53a00042968749062a0b1428585bf04660dd410582710cf21c341404233867614b4284874904650b4632d8667149508ce1a382c506a21c4439e8cb70db20bd4168823285eb2824551827514410b464ca82b9156d0b1636186ca84672aac51e823314c50ae645e87810ea20a2651d8a6115460a1e31d88c1117a21dc3c08681239638ca140c5ad05e508ce37286410b162a5c67b8a6884630d1c4c541db89a25c7a0e9ccf119d906ae14384e8830304cc18241658d9225120a6c33f0355041e3888eb4813701e43e84059806a3c9a02acdf512f5010e0ee8ab880033414938800103b615e42bd890d120a23cc47b80430db647fc38085c3098a4f2a021d0b503b6375c028804d0af215ec474890511e623dc2e18b0a8003342402a800101ca26d45b6400180b2186c35f875f00aa041c0a68043013600040ed907b02ca084c0ed823319fa2a8422a888a8003026c02a814d285a076c00083870af208cc1428b66829b016430d86bf0ebe041c02c86d3030205341669436829b0154021810703022f8404d814d16fe14bca5b83ff170632bc64387c503b2343a0a6c0e9029906060218ce680b3015402181db013601641b2810720f608440b2c1db00020e1c2bc8cfd1b5a2a4a02cd15100b105361f1816480b3026c0838be100aa085c36386cd00b20d94144827b050205344f5814922e630320a6c1db000215ec67e8a9b14be310c2428ba0820f076c228809b8af615e402a81db050a17da02ac0550136052c021916b020e015404d804303b605348439442829b186c311869b03b62dd45508cfd285a18bc5f9410780aa026c02181db0af615e42fb814b0c46186c8b5869e8137026c02a862d0c3650bc1bb409b80aa041c0ed86230c36026c34f82c516aa18b430d833f044a10645bc410783b615e42bd85f70135015602a809b83b6188c30d869b284501560ed805507ce1cb40f680430af615e42fb83df05864b4202ac61b0c460154021861b03b6188c2bc857b0bee1a7c5aa8be119ce485c04d40558d36015204dcbf503b615ec2bc85f716fe188c30d869f16aa0744808867b000200e45e88ca5221a32fa021c0430aa6342202cc1db2845010e5ff804280ab076c000838717c659fc0ed85790af62c1c0a64043a4e2010c58680588087) (ReplayFast.packedGroup 6 0xedc09382f484af29bc51c8a5f18a229320e9c03b0aa601bc0e982810e92115c22e845f07be00bc1cd825708aa0fa436d8ebd0c362c348e643e987d2164c5e643e9869a16e212bca7314c62aa451e84cb1d423ba47b98ac113620e348b982571192190c54b43df8076154c03781d30502143ca8e83df2a3a1d241f98919234e253c34583e887e754741f9845508ae10f451c8a4d07da2f34505834f869e1dc21f9ca7314c6294455484cb2bf60fcc50789a117990f7e4d08918860b07843ed83068503074c01d806f0142115c5328a8114861c1c2be88bd2c99074e037803b08ae117422f843d0e220c9485687410b7e0c142ef85e90b7e115c22e845f064a074c1408594863745cc12b888a85030d1c19d831b050229ac8408a68863728fc5148be7148d0c165318a51152e28f4372838d07da40da140d6b1118222f443987811142450c547406f814200ec03782810a3a0c1453d8a81148629f42bd86ff20ad0c162298459087a0c6c53d8a810c7216f445988772d8e16fc16ac3250e810a06037803b0aa6164429682810c5622ac7d6838911321c749dd83d72956119406e82d505a21dbc1a3894e85ab4734531428180de14b423c8749007610f4633870f07ae0e2458c82d505a20c541ba837706a20b143a08347067632dc2df86d30502421216ac591147a2a945318a510a162acc32e88b3152e21dc37886810b7e4492037c0a100de147453d8a6514aa2a0452186390dca15d2037c5910076154c2a1806f0c5622cc45888ab102a21dc41788671f5a0b543a18a6d14ba45e455042d5921e28f44898a73154a298c1ef8aa9099655e42ea85d32b2e3bac09c840721fd01be01d85530a5a137c3a4929d0e220c5416a8289058a1d04a7f8cb70b7e0c1403791cd14b9137e51e8a63253a1c4418a873d0e821bc42df8a971f7e2f9a20cc2f702ae36ba119c4df1081028601d85530a8608cc1ff845908323bc47cd8d3f027e032c0c587bd0f2a0284a678081017637024b6ca3f15c22902000c0011b7d25660008dd48a4f00042934945800237c22f5c0010bd51a36000868c81c30004070493d800234e2499c00112d91a560008694921300044f945c980021722326c0010c99106e000841a91e30004a4f48c980023932105c001041522be0008efa82cf00040b3425d80020972445c0011a2d21d60008e14873b00041ce408f8002023a414c00112b1204e00088f08fa300047f047c980025a9a206c00108191f1600095b28d9f0004367438980020e22117c001045d1d7e00089c28ea30004801473f8002584a396c00120251bf600096008dd30004aa442558002095236ec00128ad091600082448daf0004a4442c180020b02368c00120451b3600093368d97000498746bf80024cea210c001084118ce00093388bb70004814456d800259aa2a7c0010c6512b600086d6863b18e4b63431b8e1e324a17ac1c5187108ce27e852c82ff0c6c18e8c38807708cc28e803b14fe29540bf856d0a6a29940b19279095a0d4c36384cb14f905fe2b6851d15020d340bf8a7d0dfe153c301863d161229dc9d48a1882ff1474540834d14aa1b942a0923f14320cf4147926913ea22f453d907f0c8e4f8c53c406f92220bd201dc2330a3a00ec0378a610ada14d45278a71227a213441c8163095a2a9c2659239023a0d4c4b2406f807608cc28e856d0a6a058c03785db02fe44f44e388510c7222d493d833b24f253c49d8835318ea1cd22edca3f14a6297c23986db279e18e41d3d4f114b905fe52086cb149901be35f803b8466147401d8aab14c20e9c0378aab154e1bfc53086cd2d52283456c928880df05fc0378a70874f19a432d8a0d2d522a8a0bfc471247e2894527828f227a563c1a68c0710a60cec8618ff90fba2832037d58f175500ee11985db0da211c494284710a3a243c4898a5102c64d9c1f8913d109e214481a881f116a1b7433d96a92ac20a1450786570cda01bc0fe87552d3a02cc1a48ec700762a7c96980d3074e05fc1208d7103aa378236ec57b15491b465318a5f0dfe1b6c0ae8fba8bb708cc2b685db2c1e1b42369c9fb148e2f2450946d18bb61b445528c5f152e18f4369851d0a811b4631c86d114e61b4e91f8fbf126a2942368c6390dca057485d8851253a22d47df874e8bb7147453186d114ba317cb548a5913fa18f41a585db249e1502368c15d04a11b365538aab15465a0445e9073227a293a365c4cb24f20d4c363c93d1102259235fc56d0a6a12b6385900529e25c949d88353062a1bc43a084ad06ea425c13f8d7c87630ea41d8447b825211ea34dc1d52835188e32393e284d70a1419f826a8c1b226c30646058cb619845f245bda082535c3728afa8a174104a6b86dc8467142c11944e987da0064220880f103210da119c2330a5a52ac2de82330a5a13a43118455070e18b430284550c5a0d3434d8a71154e298452789ab24a25ac234dc4550b721b6c2a792a10c36190445f8ca3145916e622a8a3914de2934505864107da5ac40fe90b301662304511889f065656c400281b9152616e454d462d85a21da446088bd102a1e04316869b1476293c00c8aa28d37164499f462d9456297400c8a3e8c4752ac3118a730b7b14c42de46239556298c3728a3d070e0b543118aa88c571d342bd92248c47589c4d545918c72190451b457d8f02))) (q (q (ReplayFast.packedGroup 6 0x283419e89f704c2283c9b5834d27520e2450289ff0c7a33da1efc14d084e2c341ef42a5854a09845748a0e854b0984507826f113622ac9eb8a0d2e3a282c37f89fd066a0a944fc85210afa28249da91c7140915f645593d7141a15d615289f909bf0d0c62d42a584c2283cb8e8a0b04de280c4fe8335184227ea130c26f140627eca788a09088e098426f89ff05920a942308f9104de280c266971d14150a9626f89ff04c253c450482a513f609bc5018521278a471c50581bb1409137eb0182a484c30a944fd826f140653c4504844726d6232c50689fd163e5c4c4ff84c50a6e4d4c8fb8f95005e0982152d4f113fa2804504826f14064dac4fd887b22d2282cb8e8a0c84df0a94500971904de27fc507834d27424dac26f8a092e2a27d4460833d10d227dc00289932752068c50295590b7e17348908a0a89bf283c1a6826f13fe1c1c9d088cb13f6199cb5888c110e60a1432484df14162c244fb830b067e10540e98a05031a26444e98a0689bf09bc4ff834d2d620c5489489fd0afe281a152c2a5141253c427e816304de12f60ae85411d510a9627e816302ba09bc9d084bd06760cf44fb84df054a283c285c3531d2d0a9613784bd06764e8419e89f7054a137e1a38427029a0b741ef44bda74218e44fd893513f909be1378a0102ba058c25e8a0f0a6a3aa225ec26f1402212c1378a0127420cf44fb924f14161bfc9f342a5854a27f2137d3a126d60e244fb833d037e283c1a6826f13ea2822137c1bf141e0d349d0838913ee0cf414793a313f219049b588cb097a09bc3a7926919e222ac45e8a0b1fd61bfc2db44bd837e283c9d0838913ee0cf49d189f90c8211e429888cb0a2627ec6178667024a282a244c29523550f7e1858ddc85ab1154539870315510806101820084df09bc16a80410627138c2738ba285ab01040d5826f05aa157427384e30aa20c4c28e86a10e96058cb7586250c42509c054845101d6128c2f5431389f21d2c29684790a3646bc3a5852d09f211e428d820d0d421c7401786490eea2e442ce84c285ab2f3413d8311062630e484782d50d424c8402043bd82c64d9c754426f84de5c5c1d5c55100810e0e1d58ea885ab09ec8478351039a37d2137c1ab00821544137947d12323b848c9426f8356010413782d51dc215742a88ebd029224ec09584f7005600941f388a90c4e44dc22882ed07062b6c55e8a4b149a171c52442d59dc215742a881631d7a052449d812b1a822b6c528896d148509be020855d0aa206ac3a583bd0a3a09bc0a49299025613dc015802507ce187c454426f805e564c16a8ee10a860f7c37b848929360a146ad8d111a3e19ec3508d99295e344c72781e1221a09bc76b83d58fbe1f0c1ea4489a36e269c5e694af0d410f7e07587eb06a202f21decee10aa214b41de83df02c603aa1efc14909ee0a1413e43bdad5202f216ac749029e08bc97486cf1dee187c28d42cf87be3af20d5c1ab00821544b8b84ed09de0b5455282cf068e18e418a82792e2e283c8598c91144d0b5616a8639008213b4277831504f21c44272855d0aa2150c1de84891de23e5468580d3045e0b3c707834713fa42cc02d44898dca41044558fad2e2a583c53243bd85aa196c02084ed09de0c5413c84e50a3a0b3c1a383bd091222ac7d6876b0e0e294a244c6390ea60cec60d8376877b196c3a586e5208222ac7d6876b0e0e0ef44ff877f1806285a167c315059d0b560d5804109ca0b545b08a6c85ab06ac53d81ab008213b427785510a3a5c5c18a82790cfe164450490b31922288213cc27916bd06ae02084ef0356177c16a84ed0d450b562ae845f08ba0b52214c46f18ed06ae020855d09da13bc5d186a30e6e1cbc1ba86c50fa244d435f81ab052a1694112cc9705ed06ae2778ae50bea1574b90820d0aa21b143248225015210a40d542258e5e1cdc3a5852d005e114c31982f70a1e0b4c63f822488a7313c0ce80a50449101e5ab83f38dd2451486c43e98dfe56521d8c5bf037900f60ae86e5051e0cf43a7803d11561854b1c42a58cb65c22090d2ff14f1025604a854e8083048402094f1050f148c28f828714f628bc93c93b1037e290c3ac8a790c2e2992143c523050e28ac93c93b1037e28a43ac8a35076228b2143c28702ba3ecc42990c32aca49e43ac81fd06923f448c286ab20922882143ca5d0c764a3435d86f51ffe296451f82a50eb1010609082870a465594322971d251a0a141a186f506ee4b34020940113da009ca1c8d271b750a1e09085230a3e0fa41438a2b2c1e28ba143d71d050e29f453d8a55069a1f548268a76850f0fcc948828687e70fbc1f99681117a41cc85743f38cb65c7452f834d02ba46a4352870520922a6cb1e875887d35c7451e8aa915022a94531815d2afa0d3e8268a9685130c2c4ac42879f662972090c03b00de154cb8b40a1ac36220a037c06f014200ec2a98a7f0a3a28ec52783ed1556298421e83e9154e1bfc090845f08ba164c5e6834f141904865558aa70dfe293c3338a3b14c22a8c3169681070e0a1c8e6812106160a221f4c3ed0e924a743888315144a0b143a094ff0dda32dc2df81bd15290f7e8db891885eb1c24244402fab1a00ba0e9c285178d01be01d806f03a6115c296855305ea00bc14042f5807601bc0e984570a5a154cac6828188f2117438e93bb097a) (ReplayFast.packedGroup 6 0x3c541948f16856f04e419d82fd05520dbc15b830285af08846ca8e4515b9051e1f28dae826f1efc17f899c82630be475f80bb830a02ec49f810182023c92069c4a523c902ee7928147026e02ec2598f1b096a12bc2488cc102da3c5c16d82b701a637bc3268ff281a705ac6ce8f1f078a012466081091e46034c0c4854505ae240a069cf1f078a3c8c078810902623304a3280d305af3c6406e8f1c856f0ba459040d381a600d41e294c681bb154c1ee840c817702ec660812b00f6037478e82b7081a154c79142b79b3a05ac0a3ce850203454479140dd817604ac03980dd1e2e05b40b98e852326367206ec1371e3e0f3c2a280bb0256051c16e813105d23c1c590804701a637bc01a90fe817703f4742816b1b3a061407a8def020203fc0768025005a04dc78f804d198202ec05f807701ba3c742a283cf056e124425a94651e463c64020839f196e2cda15bc04d24f216e429f41379e4a520ca3784a91d0a00940b58d9d017e49e429f85511e4504c6660813f027a04c409b8f1f1e26392c6f780f505ba0b8416b82b7094612b217ccf250aaa3c8a087c0ef05f20aac08742778ce230e413b869e864f063c0c6807e864b117ca0541f59f6621344179381055a12320abc4e50e1e055c89286c1213e1d041d3832509ca055c3a081f50e1e4494360909f064e010461c8742864b13940ab874106d613940ab87410d42117422f855b0cfe0c921d3c6a108ba117c1924397864a049c3cd4157ae3a13941cb85f30bea177c678924f0076117c61c8325024e1e6c0ab957b076d0e5e0828c8d0b7e1394497938d07f201343878051097e1b5423685df072e25544b1895b0e0a303cb08439789ca04149c68c8d0b7e24bc1fc804d0e1e014425f846d0bbe0e5c1a383a7217e213c4288869118641fc4c390a513950e9e4d989b7117225fa1cbc4e5074e24bc1cb43a789ca24bc33f804d00a21e6c2aa83a687f325ac4cc89c5056a276a1d3c04b009a0d8448f83f8820b04141d387330ea217a42df84570c465404398803b098a13944b9851d03562d345558a71149e10a454e4105874e1ccc3a885f30bd2115c32395012a6219bc01d8555020919be33787330e221d442f4877712e50e9e18a875309ca013c02687110ea217a42df84570c4654041d347338eaa1ccc3aa804f009a1c443a885e90b7e115c311950109ca52bc1d3c2f7051a243447488f711e6238c46e86e3074d1d563a884570e6217d40548754807700ec2b74755aa0230645fe803a8e6333c439896eb0ea217a422b80230e66157ca5a957e8e670c543a947318e221d442f985f50e622f5c39984e5295e0d8c6d947338e224df4398c7510e621ccc6788753809a013c4f74751850a5a823a1c74106d615ba39bc6770ef11cbe86885148e0719d481346f782ba0fc43db46d389ca0b2210dc0410ad1038610d80e08d4b3614478467f809a3f4a316c437103e2d0a315c2c92475189600a929c8c43177c579461f8e92185a30dc7450c2f0d44203461183fa0d247fe87ed230917ae81e89c88bcf031406984368bab19645e545bd82ba11c494542198f6a1c5c1a9891d2cc60a5418582dd043116e6020856e8b6f1b6c37f96148aff1bfc480898e8acf01042b3457d867e371c2134575869a152619e8ae9128e22ac45e8fca8a0f0424772447788e2152204ad1fd012a02fa0c1c3f10cd602cc94a81fd0692057440487550fe21fcc28380d1206a207c3dc847704825a7490d818303aa0f0c2f3450b8dfe4a8495b91148a0b09ec847835126620734103899f04b1102e33683431ff615f21f4cc3917461a7a143d27303765c7420583e90cda0a1c38d95c2850f191414343e9946a296c54f8a1f15363ecc238834d02ba1b8414783e88817063493981bb2e3a1d140ae840b14c62854382828f06861d444f28260881715cc238840b147a28e450886610e0a1b7c8dd440b88e23ecc42682a51552289c5889660854b0d342054287831e063433681c51a2a30f20ddd3b1054a06ec143960314f10a1e0dd96830a1506ee1528a49054a53c454c82c92e3a2a6c0dd8a7914d621245428575151e0fc42398703050e05741a28505143e30544264575854a23dc8e3857f008106ee54c82c914d65a3c5428447099a06ec7c88a8f22f61182152c57329e25c741528aa12aca49e41a1928d144609847fd86d9051e29346a78a9314be18dc1d38a6f2c061eec53e43a78ae61c245cb88a0854b15cca788701054a0e9c1a1939d2aca3fec5108a91051e292c4128a7b2d1e580c290861114da477c51b42a5a9e25c742e38343273a3fec2fb82a5059215d41438b368aff1554b8b42a5a51a1aec7ff82612e3a15fc0df9603166e0a94521457fae2e4a3435d8fff04c20d0c7fd971d0a6e14d459b82a5088e295453b863712e915f693986450e8a0d0c9ce82852abe21c44a280568a17098427e816306920574285457590de3e72152c34303fa55947fd82a510a6430c1a4815d230a23344688a130a9a2872152c15d0a06496c51f426184c2283c1528a0102ba58344fe42a58aea2824152833b04c2283c1378a030afa27dc19e8a0d2e3a282c4fe81db054627e450286f50ec915f62ba8a0904c2283c9b5857d14165c745068cc9071227fa2bec57514120984507826f14061bfc4c993a90712068c50289ff099a33122bac2a50aea)) (q (ReplayFast.packedGroup 6 0x1ed43928a9d03762a7c37f87b7146a498c8268a8e8f6f06ec54f86ff0f62139426293a30a464da453c91c7143e11c45478d4f0ae22242392c7b10f6a1b7c26285730e02171c3dc8725113a1edc9d187df03764da45408d01144d1ee62e387010f621ed436f84c50e4a228c43b87b90fa218ecad587db0fbf06fc55547db837629423e8ca3b0f8706ec51e47b98b8e1ec436f84c50f6f0d3425247b58f621ed40df8a9f0dfe1edc8f68a788f6f06fc54f865b0dfe0e245848a1e8f6b13144e647b18f6206fc53147b189ca297c3d88a610db60d3437f84e709c613142d587b514ba28fc333876b117e22f443387810e4a16fc350845722fa28aa3dac6db167e12942db8a590b7e252419e8a148f630d342728a5f09ce138c262928d068616ac9ce86f50aba157c52c8377167e36ec52e47af896614fa3d3c1490e850d660279234802f005c1ac41cd802e073208bc017022d0e5e00b839682f3005c0bc43ab802e0eaa10dc017043500ee00b803a864f005c1934567802e159a13bc01704ed080600b820088a7005c2294279802e09e20bfc01702fd00be00b802e8503005c140406f802e01ba0d5c01703550fa600b83e88083005c02040b7802e02da3bcc0171b911dde00b88588bcb005c2f24775802e30f23acc01718110c8600b83208b27005c2c94755802e1dd214bc017052d1d4e00b8cf08ea3005c6544743802e27aa399c0172979001e00b8006807f005c01f4731802e2cf2351c01715c91a6e00b86a28d27005c627467f802e2582337c017189919ae00b8c3a8c5b005c61c4623802e51ea2ffc0171869170600b8c308b73005c61645ab802e306a2d2c0171831154e00b8bfc8a2f005c5db44bb802e22ea1d6c0171765057e00b8ba28063005c018407f802e01fa08acf590a8a3d4a034d663192e2daa033ccdb110d01969df92fa80c71564028c55f1f3d013e11782cc809b18dc848404b875a151a011cf9b13c23e22010cfe90ed1007e37f80f2803b0d348424017802e24341a1801d002e243400f971d120a06ec48a804f068e008c025804d00d23fec83088e311e60e7c46b838d0faa250447f891f0a3e599200ec017121a007c0278063003a019c1ae836306c2418408a80ab1dca35ba00fc06500c6064400f801d009601340af8d66802f005c48a802111fe196c02783470ede22f43c08ad511c5013e00f801d009601340af820e8043013c010806500c6007c00e804b009a06440af80ea809f012c010804d009e249c075404f80a2012c01088dd009a013c47b8adb1f12158c1d484bb11d1008628b855300ca018c2d288eb004223a429881908043154c0c28017122a008447691fb11c500862a98017122a0144025804d0ab623741d48c7b004239842df817b0d420d8c7a745a5802e245438291ed11c5154e025804d1ace247c286804b15bd145e47b804f80a2013c33692be802f005ca7888fe802f013c00b83911195005e0338ac50cf601a428b85ff120a23dc2e3804f00960d4c00b4517958a013403389ba89f71904b70933e80e34024467807089d71974b6544a58dfe4eb44c744a38b822f7a22dc335118910a6376959a87f314cc28b85150c4e1b249bc43b9898e3e321d9c65d07da110421b43a78cce02cc31643a1816619ac914869b04810d662aa83aa86531fc44608b86862719dc1aa898085ff0bb445782dc85df04f40688ce8839b0c4c27384e30d465ab42ae90fc83930f5c98a41b383c2079434141978d263b520c0ced51c523a5a0bcc70f03665c8c85684eb08b504c62d292350d8a08ba08bc71d216207347d386750392081c1d98c53189e04a494d40399cea0432010c0391b12019400f8131022e353446980211b4e0ab46c789d91ff60cf448640218042368c0268d6306b205c46d8413180420c2c6d140398042368c027836b06c202ec12c80b5119500860278d97009a358c09981d70072008408a8d4d0f623daa010c065003e0a7c0bc8d8f004208746d382a905dd008614f802102f2363c01c804f009a365c0eb8d63026601446db82c71a3200cc0988d4d1ed60aa43d78da7042202ec0668cbd032e0f046e1951b1b6905e614f817882630a7cb434039809a358c0288db7092e36f42488ac30262060414f804d05fa013c011871f0e220bdcb4386c31a9a1cec15580391b1e4b8c6da4181826201346b180511b6e125c6de84911b722b0c0288db70786013402782fd05e2358c6cb81d702660b1c38f871103020bdc3f38295118e0ca484e40399b72013402782fd05e2358c0288db71b2e075c09982c700720bfc0c087e729960ca61d08e5f06c6362217fc03900a236dc6dc83c3009a358c17e804f05ee0a546cb81d702660b1c17f82a71b1e40ac75d8e5f0426346217fc0511b6e0de401c83c3009e365c0eb804d1ac604cc03382c71b4e05e46c7819d042208742c08e5f1a321e2420091d282f3019400f8800826301446db804d1ac6125c6de806900ca12446e0855709e50406a4680151fe102ee05d8ebf02f2392c09881011d923a140bb8f1706c23c4c06c8cc1210e0d745d692d3081a3c546f78d311c92330c3d2879928890be62d5931285c30f6c6ae85af07710ade00a84fa82f305140988191056e0d7478b81011d0a03640bc8d9c856f04047428f011bde061478a82e110da3c4c4d187a70fd20ada170c1011d0a) (q (ReplayFast.packedGroup 6 0x5c749398a7314de0b5450b964d12960a3c460833b13ca21a42058ffb02ba29ac5298a6914ca46b462d8a2c843311dc539877f0432285a23bc77f00ce285a224c34907e205743dd86b30d4e1ab435a8b6283b716fc2e392ff14d5019e2248a6f0ece0b5419f8295275229a431b81db0b9a019a224c33f000a0c7c0e48295029a109c186871114ce2c342f882f706a2073c8eb83270eb1076eab28a710c720a7c32d876711ca239c53782d50b9a264c18e868303460354662895f079e2dba0e4c1c9145a1124b8e8a6f03b6294a0e4c4490ece150c0e4444994e210265298af115a903465b284490c76196c42b88831156151c2a586850d02472c1e9813f01a2078c94f4403910622347d688190f0639da15ac5610081077e13981ff2ca90656294853d1d4904ee53181952e3a04ea0caca27051e065453185711552077c09dca2702762aaa0efc40b153e354452841a5ae3a288a0caca63010e289c552863708ae00f4555413b8c7a00f2043ca3d056a20ac40781df08ee16140ca81a50b0600dc14786eb07de298c2388409091a04ec2438403019e0ab41e989130f121e54a22809f010e54aa23bc2b510c628f49518a62856b28f48448fb314c5077e53182b5147906560ca8af6827711c41c6848d0276121a0cac63f16020e341f7894d12a215c47d982b5225a4e04427884d10a216fc0ef83d3102a20bc45a84030812123421e80cf02761e243e381952df219f432b8b0f193247fc589404b9542297453d88fd11f21bfc26884670dbe11c402584768ad7111c38292308aa31b6c26691e2809724c4306804a89cf206c3548b8488af25e40e4c1c926d20d0cb4d845689c71a6493f445797d65c7422b8a23142a284c43d8a1888af2facb8e84572c1e29f452183351839115e5f5971d0cb6297c52a8a3f0dfe1b84b40828f088e0fc4460881f08660e9460e8411098a116c236859a83935c740e4442b88de15cc384883683930d0c5548a510cba19ec3298a6320c22fac223887b150214841fb876508ae3f5c4ea853f152e21841c38423085607245ac859d126d130e58d87290dc2285222dcb3708b6209a244c65325a62bba23ec3351ae5115eaef8fcc83cf079c57a42299dbe325c11443e995e60f94ab0430d861a06c465543a38e3a19320fbc1f714b10c96185966305e21c7416e42d18e0a2c22161c6f52e150a9605986650752228421c843b0b7e10f430a922b0d4109de2c98bcc84df006c336877500ea0fa200dc66d08ba006a0fcc4bb0ad507363368620835b4a1435b834d2459060e31b85cd0dfe0a544c2968082bf08343bb8b5081af2a7c9a78a9680af139c271815f251a16acab28343273a1bd42af85510a3e0dcc1bb831105b6058c02b80d701d5057e0c184e502be1314b1e826f039a07e45518aa70dfe07f41a59059167e22f454a8fc727524ac4512894b230a0cec0ac847d2b1e14c49d184790a3606b433f41f9839a057cb1e826f030613940fc8aa1149a15e431c90b314460e247ec8a7c83f31ec40c181cd05a213140fc86ff0dca0d348f68d7314f60bf45848b3f0b6e286453b833b091107e60e686ff02be58f4137818309ca1ec42489289117a1e048e5857b2b8107360af963d04de060c9c387b1154a2aac31c81bd07121dfc51341bd955629444e38a808307057c0e284e709c6057c336832500fd057e27384e309ca06f40af81830ce207343168d9a839b0d4433881c3062237d41ba85630d3d060e0e682a5037a139c271815f271a124413781f90d3610f42b1845708be060c53c8a81148628bc1a5870107da1dc20c1c26f0b260ddc19d818283f307e419d85bf04de07343d882a50dbe06f49c684c50922060c540892b1485060e0c186ff0cd21fd20c1c90f030629420fcc1bd09ce138c0af827706de0dcc0fc832684ef138c0de84e702be0d1c137827706ee158c19381f3167109de2df81cd0f620a9436f81bd271a138c27284c505fa0b0c1858ffb04ee1f7c5408fbf03fa22da13bc6ff25124adc39541cd837a139c271815f039a14c423c83a30c8617b419382770c5a083427c84c30a3516464328dce898711e48d787550b3a1c74261802f076d0e8e0de8479274614c40e684e709c6057c272941700ea07cc1d1855d041a13e428d92db2ca90e8e23c93a30a62139c271815f204a144c96d8920854b06f42728a9b054a3184272938d15521c141d18a390b220fb4526459189ca4e345548705074628e45538641054a07342df85730f62139c27183891f621d5c5f388b315265af432185ed04ee0982152c4e5271a2aa438283a314721ec41528a7c874713949c68aa90f625aa49d1857914fa2fdc52641bd8f6213941d18a9b037a4e8c53e847112f206fc2728aa7154218e42b98aa90e0a2e3c3928a22837b13941d18aa1153628e42c887b109ca13143da8a230dda0a3c54d81bb15521c1435c8a7d0a3e29348e383ed08822a4c6a781bc8d7311c435c904d15251ed666b967514fa2a4c6a78b9a8b231644392c4e5154e1ec40df838915522b3c53e459189ca288c0df8aa90e0a2a9c5508659037e2c2455443a38f621b7c3928a990e0206fc55283a315461ed42c8834d21051ed60df8aa5274647b453d43a392f21c943d88a9909c6139451b87b5238e0e8c2fb8a910b860e347bc47b5837e2a943d8851f054a29ea392c7b1098a) (ReplayFast.packedGroup 6 0x19a232c09d07da1974151846480e301c45384465918222f440f88770f0210cc18e91cb074a16fc6729126887f106415183ff0cf606d4297407187da456c56883a711822a745ee826080330fb432e843300e2206c2df88110f0200644b383871e8a2a5a1a2c419068a0ffc29780172e2d101631d848f23950d1615183ff0cf6101421f8419068a2a9c3858a610e8e027415186d307f3197431d83ff0cf63e4cb6c86d12c3e0e1cafc95050de2205c39c888d276d0d1621f809d0cba0a8c31d83ff068a11948e588b31156205443b908900321a041c385bf08ce0fe47d98a7c87f319ec7c983f92c5e5b6416492e92c3d119e3a3870b0da61d0436e961e88cb10fc52f809d05463e4c802826122e65ba222aca891e8a2a0a21fc419013a0a8c38f843f08aa1b7c2328b37066a21ec8f18a7e88cb0a8c04e8419087e115431d97170a6a0b247cc84cb14e2271c532443f8546027420c843f08ab298436d8aed22fa296c45987130ce602ba21fc2a307fe19ec2028419054614cc21f8aed2c5e47dc164962114d510feb178a710592588220cc1bb07730d0cb8e874b013a197415183b91552106413f8a5f087e2a4cb79838d101e20542748fad10ba1dbc0b98fe4887f0fb432e8ed91182007220cd39b0a3e29f452f8ffb227a17ac54943b985460ffc33d83b9273a06d60da80171f290ee63a5809d07da1974151827f07723b6442e88c11592298c204c3350a8d0ee63a5827f013a0ee452c8323152d0ee68bf83b92b3d10162308f928773220c7d68ac914c50d161ff867b08c20a8c7c94319a68211e49dd8813097d06d62308e1b056902760da8a4f068a06d452782a30c760ffc18c840914a2194c1dc82610696263c9b188c1148e205443b86f50d0a1a0413285bf0b8e0d0c7ef8a49070e1c6c202809d1b2a54b21dcc40914a20a8c31d83b92d8e201c4414409836a06ec5274319836a293c32d87da836b0c64526874b05460ffc33d81b508c2291490f88b50f061024aa3854b0a8e10fc0c284c50a562ca20dac319149a1b6c20481b50a6a14cc52091771485102618c8a4d2e2e06d652886ff0db60a8c31d840904c20ee4b638887110a219c3c0872729ae3ed417e8a13067632ac14a8cdb036a291a204c319149a0a8c31d834b12724d8c50993a9148d0ee62df85c725fe292218cc2a307722944204841909ca0c64459887709a20c7220cca41077229441518419063a16fc61484c5147e472c5ae88b1148e20bc9058441870e3d1220cc7070cb64d121dcc3ff0cf60ee42308a451562208a1dcc1bf0e160ee415183ff0cf60b24204918d0c3210642b2856901ce32042328597148e468451f4419835615847ca440987720a8c1ff867b27790ee63a582a307fe19ec20c843f0922102429982c908c2291429783b9147d102620c843f0812294221fc8db11b229042988537148a29445a480d08833290c9068a3e85470ffc21e843f08820a8c3a5841914a21154299853514860b2401d855502c64eba22ac44108325c5c5284419888210645268455100e22aa22ac2a308820c6220cc4410546106452083ff087e1c3c2728c29062a28fc2df873d0b161bc452342a38882293c1518345ae3a2932151c441149e1f6c2208a4f0546290c32d86ff20de28fa151c44107fe10fc28f82a3068a284a151c44107fe28fc21f968f14a2147c8e382a3148d1066220840992220c668e58a3e84ff2fac545423b9a4634640b78d2c84330c54141827f0aa60b143888c29050a08ec10c83e500821cf437894ff246a0c64a72846507ee195469283979fb654d42ce841886330a1418a8711050609fc2a9873d0de230a411d82190bfe425c9d882c5008215a41cb83190a810e5e18a828304fe154c3888c29050a08ec10c85ff008215a439e86f1212e4ec41f28ae3072e150211dc28304fe154c61483150e221cf437882c5246a0a141388265031a0d8c2f28b250eb64b246d581b9037e319c1308349047609ce54b813b150108ee13081fd198e40c411d86af0d621c143e98a7902ba4a2a10cc553008216920efc73b0e7a07cc27783270b560dda0edca3d0aa229420e4c1fd04c1071e0e38a6d038653c453941c78392071c13041c9838649e453941c7838e086453841c7890e070e0338a6d08ee019c5368a710386191c14281c72252290453586670e0a1da445e8781039216348a1952714d107265388c850391071e0338a6d038629c453781c704c20d2c62288bd0f02251c50b93a9039347fc53441c78e7e119a0e1ca7100ce29b451681db04c209cc324867103920d44b5c90d92ade070c0e39497067e06dc0ef41db839229a4371806714da0d2c324828503b629bc89484c114d5076e1a581c914d21b8c2fd8c448393019c53681c90cd2198413095e114d50726320806714da07242df85e90bb2115453581db04c224e420a8a1683b719041a895bb2d72285c0dc93492782169a0e4c6430392448c13041c99272252450b406780ce07245338a1703b609841a5840914e2123419d971d20c229bc7fd8a2d14a61f54534448d92965c7422a41db80ce285c0ed8a6f2e3a29c4a6b88ab1f5a1232268c5bf185112361a6963d20fe29aa0edc65b0dfe076c0338a170dc20d441a68b0912ba29c417e834329f111de52084770c360982233c6ff14ca29042338a52890f06ec53944778376))))) (q (q (q (ReplayFast.packedGroup 6 0x452c9698f491b4e54440b58e8a85cf37f47a383c509223d241739609083e0c7647d8041166d0b9ea3280ed01e20584745417389520b9c8a5817305a30b4418cc2db1e7505ce76682db2a3a3cec0b98da685cf12a466a8813000a0b8e7a480af808202ba168cecd02da3a2a165c8430f190af606580c51a6a4b4c6d342b7895e3354151c3a31fe503d60a180f519aa075c0f281dd1e163d3477e8957105103ee1e780fb25ba3d0a11acda71e5202ec26b82a3046a3c2a151cecd02e60ba479d42999ff614ba14bc135092e3cfc7a683c70066011414b8f1505460e4c25b87fb0fee201417185a10b46172c785829900bd0a8e0228f4d1e7e125c09a82971e2a13141e380330546201441f84dd2c5a17443c380cb06d63b32151c2971e2a0f1c01982e30b42168c2e185c51e164a7c14cd45b0186369a14bc3c7006603340f187890f0e4a7c3fe88050726170c171427f9e5233540eb81e103ca3c2c78a8f4d297e0e7212bc04923ca3d02128c5591c0d091e14c82ca81f70f141e58f4106fa3cfa051c0fb01460dac79440fb92ae07bc66a80f501ee03ec9b28249048e083a051c0071e8e0bf41e58025005a0664125838703de335414b9609036e084c3e485811a6a028c7a1825107fe1a5c2b08f4884a30e543ff8797299e45146d340a39a6a06640db8581014508de6ab92de839b0de41e0838e837b06d42b18153056d06d61f185631c0d0656386871909ed04861f192f2823f07a428b41178d2a11848b98417046d034601683b4816302c42be80ae8163045c04e8a87151a196c13f863901621e1453a40b1815e0a5408b80b104c20274546827f150e18e41c480d114ce2a0cb8a8707069a3f1419d842706a2240416e934b1511045e54680af1be60e2408b870714cd045e04e8a87151a02bc13f87490712299cb8a88bd0f020344541914306760cb408b40d1a75202ba058c09d150e2a3432d827f0c72246c1a5833b0162299c2da870701a20cb46f98749022f22fc057827f013a2a1c31c93a9052a2a0c2b886e31202224c544846d12110346546809d150e196c1a580b114ce16d446088690e0e09fc31c891b067602bc271828d1bb64ea418581a315062404aac8a890b7e1c449ac804f16463c4463640b184fe02745438a8d015e02c41c4825114e902c605783891be502be13f809d150e18e45f58fc101620984057891b151902be058826114360a3c13f86e717d63f0404e8a870c7202bcb4840b1943609fc04e8a8717d63f0406885cf116621dc43980b10c1e07fc31c8355200a0e4454481b92b7a42c454240d18162183c13f8a1b151a58f41688a84816309fc5f58fc1013a2a1c31c80b1151a196c37c40b194360a3c5f58fc104fe027454385cf11563fac19880af815e0d2413040afa00a2cda04ed66f166e1d9c04e8a67151a0d3405781cd04fe2a1483f88bd1f8e187c13092810712286a057cdf302c62fac0ca409d8e0e0d3452b846f062a549c5418571013a2a1483f918b0752291204ecbeb0bbe433c601826114363f0462b4071853e1d1435d86dd050a0d0c5c9406787aa2ef200cc419068a019c31d8019037a298a00cc2a3013a10641a2801900ce01c483a8a7d015e0984058831d0b7e171c09040af80ce02741518419068a0064038907514fa02bc058c8850f02472c52a40afa0ea18ec241831d14ee16fc4a48939143101c632e8aab154e29fc37f906f14c1019e20c8067068a006431d82a3013a0fb45558aa70dfe59345558aa70cba230443b86810b8e2a74b1e83a704c1019e04e82a30c76019c0388ac9118222f443b878109060c748e585bf14b225249a48a1480e3019c20c867b003202741f682a30c760ffc52f825723962acc202807111662a4c2df8815103e54141c380570cba0b9cb4f811e80cf0d1453184190cf60a8c1ff806700e3118459540678cf60a8c04e8345003210148e5865d11660fb440f8b4500ce11e402b85310e325a7c25c40678cf60d141ff8913121e02741518a73036a01c200cc419013a0a8c0338019015e298446f88e120ea295400e849107da19744608fad103e03442198a57074a319a057c0b1015e027400c841907da0a8c08b82bd152a128c54e42bd8dca2acc6358a8e822f006438f809d054618ec2c081172396101445988ab116a16fc40a881f1f5a1e0ca828e77070e115208bc419015e027400c82a30c7609fc54e856b215616fc460881508825412057c01900ce1c3c04e82a301620fb432e863b074e098433a80af116623048e5876f04fe0d1c201811681630274033870f054613941ff867b036a341c1fc4019868a106404e8aab14c6006454f8d4b15662a5a00cc419068a2aac53186e505460274033870f07da0ffc33d84a3152e1bc463484610a5e2a346778405003245a48f185bf074a2a04262831880cf0d1420c809d0cba0a8c21f80671556298c5398b1f151a02c413080b3076613a440e838d20a22a5c3788d4b153e1c241d48c6f057902c653186e514e602c4459875706760ec423287511bb24c4c61444659f0a3e042ad8ff887630fb41d283a9153e53f467283b1152d02c61f68815103e27242198a97075253f454f407187da197431d91cb080a3e7c6818f93116621f42ad8557103e21dc7f68eef1f3202c4342813f0992078c8d94067813a10641f682a300e20e9c13084652e2a) (ReplayFast.packedGroup 6 0xe47a183cf01a237f40978035008a33543d2909d01023ca408781d703c2079477e8f0b1e2a3d340cc85af1aba0be410a8fa50486153a040c0031ca601140688dfd006a04bc0248f4700723d0c1e787a5213a014c24b8f41092201647a580ed2295014e0018e5301a237f43cf80031ca603446fe812f01de043201cc0290006135c01c8f4107ae01642a180e708c60ffc04080291b4e000c72980d11bfa03bc097810d02ea1e947458799299e03d201cc02900b2150c0248f470006394c0688dfd01de04bc02283c50102512406e80e700a63cfc0248f470006394c24b83c501a237f4077812f220e4ca401c83ff0ba258c47a64081887a01247a380d11bfa58242428f4908260a646d2405387ba042a014c0590a8601247a38cd500520efc1e7840d1e8500a602c804901263d040668f43229603640248f470006394c24b80d11bfa58d495492d30052020469a805301f603fc085c1d1039a054403f40ff806a1e4ca6140fb845a000c72980d11bfa03bc0978035008a0f847a6826d1e2a0dac0e68c26819b01247a380031ca6150c0688cd525a6103469a83dd07ca582414b409380b201240018e5301263b348a5951d0199024e02c854319aa036496994ed2c6a44dc69a92a91d16024c07d83d7081903ee66a8f431e9203ec381854f083a52aa07dc0490006394c0688dfd025e3cfcb048401046d037600184d681a7000c729817b06c23cea02cc0491e8e03446fe8f490006394c077805902160a7c06980b10aaa3d2a069c04905c5016606880591bfa000c3cf8e5280b301247a380031ca603446fe80ef025e011424884971e82034c08687a500b2516406e40598006394c0688dfd01de04bc069810d0f52211c0248f47092e3d047a5849119aa0174270871f00b23b340768f292c5a07840eb83db1e2a3c2c80d82e115fe090c34640ed81da3d340f1836b1e2903b60018e5307b62ddc6d3817501fe3a2a069c0491e8e000c72984971e821244068816c80b306140018e5309ae05a40b88e8b1e7601648d7404981f6012476682bd0a86000c72980d11bfa04bc01a804509ae05a40b88e8b1e76113405d811721fe012476680031ca605a474580ed1e863d2c1e183c91e82034c79f4049809203ea08bc1d503c23c2c16c8f2881f7000c72980fb1d9a3d2c0b48e8b09ae3d24a5b850d0dde52348c940fb8006394c8608d7501b25c746d38f4b02ea3d24a5b8e8a81eb34d4a888f4881db000c07a40d181a2000c72980ed1d1603ec06c81751b4d03ee7a480d116e23d2a02ccd7904a6016405d40eda8ba034206ed1e51e7d03460688f4b0006037407683ab0ade03d6a8e84d681db0374a0a80051e963d24a5b850d1b4103767458ecd000605a472940d19d9a000c7299491019b05a474540a387b20654b8d400380063d2a02cc1d51e1501262af8f488007000c0688f2901fe3a2c0668559095241b4a378dfd027253147a0804929023d0c05180591a6a037c4dc40a39e52075c0f081e503ba07347858f151e9a3bf40518f3e80b301647978f3e819b03fc001814528c6335407680dd1a6a030c06780cd1b4e3d0c78a91450456156c08b83630a32360c29e40ed81da34d406ec00301ba3d22076c0d11e523d1c0a080ff1d16000c0a280f51e8212cc07d884505ba00b40768dfd25ba3d0c0b6823708023cfc12b81cd289105b68f2960881eb03fc745803301a23ca47a380f5139e1e5ca22413785460b7207ac0ff1d1602140688f29000605140f081e501ea073478a8f4d00a617fc7a140ffa2a23d22035c0df00d642da06ec0df136903460688da700060b6c79d82df1e1608e4130836b04b1034600180d9136a3d22029cf3f2c1232e2001cecd01ba05cc0018f490a86037429c8ecd0006150c029914b1e923354745816b1b4e045c1bb40538006150c06e8ecd057a33540a494831d16014c83680d11bfa51bca318f410056009402482451e5205b40218f3b1dfa0ba415c899b131a2c847a683c711ea1c7c59940539d9a520c745816b1b4d000e76680dd02e603fc7a080dd1d9a0af4794813d04663d1c07d823523ca277c96982dd1e7e58247a18d35026e014c001423581fe3d041198f4701f63b3406e82bd058e0b7409b423381fe08cc7a040d187b20342119c3d901ba0346068946e81ff3b3466a804904660524a418e8b046a37f401a827f1e5205ac0b6946f28c6369c79d802b004a03fc17684ad133602ec17787b3078e44fc4c68f4c84ff08cc122d48305a108d606e82dc8467037416e8f47078a3b3402480dd057a04dc0b9c9a11d1605b418c41379bfa3d1c09b960902e6073679481dd046505ce7a38dfd006a333c76641379d9a00d409f90ff1e523b3409f818b026e016a06ececd057a124425484b3096a3d1c7a0813f00920f1415b8dfd006a05cc79482e71a6a03741778f151e920734165831d2c1108ce13f8efc839b37f47a383c519aa0ffc0e69609082610742078f430862369c1229032839b04fc11984da81bb3d1c1e280491d9a04fc66a854322963d2406e8117065a369c1ff8413299e3cfcb0487970ffe073206ececd1e8e3d248a58f291bfa04fc66a80bb046a078465e80dd2a3a1e94b0492df1d150cb67948dfd006a3d1c34b80e91e9a58b40f2878f253e2154b0495f908d6160433d85d685cf05cc15b84a909663d0476684b505ce)) (q (ReplayFast.packedGroup 6 0x284c7ff82610166038c05880e508922862072d3ef0a6646bc6e040e39426288450b8b1f1429037e06f94f11441037eb418261142602cc06f80b10376289422380e30a6e28648b484e72435038e38a874721161dec7ca8dc10c320c6a06fca13271a46245108261003228449d18a190376289431c844881835c7450a94f1142602c451280c1142213ec1c3838d22322872060ca27144a191c1429129143e42ac45e8781178a05e450e40bf8a1a02a451286c10e3e0fdc05f8a2729d2458c22d89ac817f285435d8ac9117e02fc50f968b142e4e8c05280b0817f2b2445f8839011202c429895eb142d02a637a8a1d0b021c7c286939d0df5025e0ac8749095a0a3434984e3012e17241304089917a1e048cf927b14320cec0448261014a03ec51140a5917a1e0499f86070dca22fc43388c1103e150c33388cd11a21bfc19a91f90b3e445426184430bce111468e40898ce21b9404488bd0f0245f43968a1081132b248558a23219e287a03ec457144101e651d8019154501be03b807501ce03946c8403b993e22fc44f883902ea126a013c03b004e0982033d29d052a0cfc027403b8d8a185a013c0fb062a03d4142822d0c9244a403380270ea60d7422581450e2235f40c8808101be067c045402781ea03ec03382850c9244a418a95270e221b1433d871f045a0dd403c808902ae041401d822f0976154caf88dd9041a13e435080c101e2114c35f86331a260bdc24081cf0b22009c05f83f5060a351201dc649050a0224082815701ea03ec033822d00f20c541ba834722520ceca9387110d8a53c433d971d0e3e5c443a094ff007601bc36c85bf0d1645cc22f862d29ca1d7c096868900fa59540d181c703fa02941478fc30fe21fbc81a87e105620c149148cbb14a102965088a25143a2f9c50a407d8c62038c03e408981ea03ec0338285045a01e418a86492252549cb8e80eb29fe02940178089264606dc0e789ef0b3a03f41009654814b0c5407580f501f6019c142822d29e203fc05287af015214fa071c51901fa0802054c63129fe1c4409381290ef2080447d8384814b0c5407580fb01ea08b4a78828500ce03fc7f98bf906ea0ba43a094ff058a5c441a386492252549c388971d0e3e14fc09384b302521a8c08081b72caa038c05480a509f223ec1c280308203030436c833b0cf606840d181010716289a080c28f1f861fbc3f082b1060a02ea07fc7410be6192489489ef039e041c29f40eb81f653c400a853f062a03d407d8067050a08b403c86492252005413e84f302921c44a93802f00fa03fc17b81cf2646040405e80ea81ff067405b81032ca901f676f82030d260bda03cc06729e25c7403c8157020a14b42a081f90ad101e62948fdc80cf0c5438886c5050a19ec03e807500f217d42e086d70d4200540de84f30242150c2dc8eed0b323ccc0338f2081f703ec07f4107964e1e6a07fc0f5045a0c543a094f7050a0ddc3a99217210e03fc34880e7186e27bc453822881ff0c5414283770ea61c44362893d242e549c10680ff028a041c59c40ffa42e421c31191d081f70c5414283770ea6485c84381530e6645ac51840f58d8a0c7c07a871101f503d600291210c4a08b42ef831f000a1b14388829501ea1a9411240fb852a0d6207ac711026103c623f838481df03bc5f840ed8d862d2a070c34d0b790376ab28d6e814712ac05140b78daa02da06cc55d0569034e1b7802906e1034672289f0818f1c5c0894059818e3aba029cb230f8900a61b1802900a603941b58191242e051472d402981ca0dac1b1805905e200a41078249017900a61b5836901ca014c5d68ee500b20d8c3ad90c12e2200a40688fcd1f7e0d347ae40d182c6143c8a892e108b63e6a067d6d3155101660a2927500a7034410c80cf04e206341b4836b06c609948ac805304c20d2402c8ffb20c2036450a8a23144e284406986ff2cd2599428f8a1881b3354c67940d39442288c513934d14390166138826101a20d24029818d019e456410c836906d60d8c132828500523cb46ff8eff1f623efc39a8ef5209607749a680590fc50346138818d06d60d8c3a389430e2e03440f4880b011621d2068c71701b1022e35d808a80a70634067915904e20da41b5836303de0c9c1df80d1050a084c10c80d301b2014ca898261069200a47968d371bfe36c41638fb10e6a3efc01982a90272030c4c7865f144a51ac460863910ee06ca029c36306d6063413881ef019e4564068836901a60864142832704c2014c1a480291e5a3a5c6ff8c9705a63ec439a82a901e21774735932e81b3250c7f38d7d1cb5034e9468ffb0d862ea2068c271031a0da41b583630e36325c17891cf00a709841a480291e5a3c3474b8dff03ae0aa402940cf84e20da41b583631bb625dc21383250e36325a066c2492065024e0a7953881031c3c00a873c80b31f1c0d4405381e24cba024c1d703260a9c6028888807336842944003800600a415e8ecc8053000c66a80291b4e032406180c71e8634d478a8f4b0ab63d24070868f1b5100a696980031a6a033c7a18cd51e96156c843840c8007016402480392296000c794802901a6369a001c0d10092014cb0480591e8e131c01c8f43079e000c7298dfd01de00d417e81cd1ac9014e0018e5301a237f4077812f021a01247a380031ca6014c24b8f410922) (ReplayFast.packedGroup 6 0x374aff971d016249cc02580fb8ece115a06ed2730682001405c808700ea28dc0c18a3313aa149c5169715117e0344515409d810e02e404e834100c202ae1a880d2813b01d405c80870dfe006c370939d0a46147c5158a2f08e20a3c208407580ea318403a809d0c8a02e494686f5010e1bfc055966501b2423c1309289118222f4434907301ba0cac52c913d14ed02ae05c8087251a01d404e8645000a006c37f87450676252c13096b304f6423c33883e508be0d4413b80fb031a58d405540f580ae15a203ac09d0c8a02e4946800500361bd41ff80872e3a03d413096b3211e0f94b1880750a0a17f207ac0b10dfe19a44a5834b06761dac460886901ba0c8c1958a5881bb0ffc5238a3f2546068c966409d810e02e420c80dd013a02c206ecc61251a1bd420c8a910c7e15c452e80b9000a006c36c80870dfe29ec1f784710686194c147888f2b0e5af40ff826081a3192c05c80870dfe0cd487395cf05fa141a04eca4b06462972043c08703760ee40dd8aa501a206ec043971d14c60b0c1398a9718c202742058b5303822942068c29f03765b3a060c0e72c6102f691084a11aea1cc40aa8376810f06ec1a781bb010e1f0c939813b09be2a02043c581017202f45a085cd0c6e5594060808716590306329834301722c74060851f0ec503065158b31066a182a05ec457154902e605e83432e3a418405c40bd817a5c7453e939d0a3e02e605c8a88817b4134060971d1526297cb8e80bd2aca288a05ed71d03ea28e205cd71d01722a840dd801908ae28e205cd71d017202f426f8a38817b5c7452681bb1552199c52f927307fe0d0c9668ffb05a62a4c4de81c9089d02e6b8e8a4d037629f452f960b155102d618a80d281570964055892c815f367c6a482ab1b1502ae0a38bae811b00a405d4061861602d404680612cca0d7c13d828b017a253c8a8810680c30234132801b0dc23fec38f82fd00c202ac33486610cb602e413040ab815e41847fd86ff0e3e02ac52e8a370c7e0e3408080eb01a229ec6668a4a81a3297437f87610a3e14c47e687630ed229b435d8619169d02be8308ffb152200645194061811a099400d8ffb0dfe0bf405880611522296432d8b1b13ba228c53b88772d365b2451940618dc21bfc030865b0155018600180b10dfe297419a8b1b13ba228c44e8a7b10d220b4b4d8a37071a4a8c156806081571734127408d81a2006c3708ffb016a1c7c17e86530442088c3b1808d03fe50e41308b390cd20d2c057847d0a8602aa057c1f714b902ae05880af20c202ac02b8ee081a33fec0f880dd246602d41b982db2646350a05ac0d1062202d4014830b06ce36046b740b5862200a417e836706c20c2c001801b0dc202d439a80f50b26039c1a6810c81eb034484340b586c20d9c05d815102be192407a82230c460fa42f08671192e0984a1380b4821b2cec2df895c81a31d9c02c40b9aac62a6202cc10f06160d840c783670052000c66e81131f7e016458691b12032083c01292d305ae02e202cc30b06ce0d8400d8003062a00a40c7831102263ec466e80bb0b260efc17e8dff055e0ab477f810d05ae03d469b8d9504c21cd40688d5f0cd2099c6d882df1ae6279c02c410d831e164c188830b06c200a40a892d3043e04340b193232cee260c919851d0cd60e6421141138622418424480dd25b60432087c36106ce00a40a8800306160d24130896f021e0d347df410f80060c2c00d831520c23fec8ac95630bee03ac70882ad1e0a0b4c02a410d841e0b7c085c2591abe0982083cd6705b604161188180820711c4498889b10561b7c19a89dd222a10b424581e5051e0a4c9974101a6aa471207fc2a91dca006a07dc20704ba095412f40f586ce3654b2e87772ac103c60ff82270c3a0b5a075cd4f28262a82072c1151da5038e07b8d8d157d03061a18002810f021c59a40bfab260e6c1ee8564815301042b740a5804a00ac38e847a812f4004044c8ab211221aa03eccb5117a3f1c65088510359006e00d8a19142a11c406f9285144d006e0448a25034a01f45088a1301be289c00d80b10646285200dc089144a01f450880191442191428f96290d761b6437a8a15143a0e3404b83fb06fe1f5c31f857101be289c37f80191442284c1f68667142e11bc26586f3143e006c1da94d10b7e42944318fad10f21e4419796b0812f01f45088089144a147c00c8a212c521bd450e863f0ae22854b32833b1426037c51390fd142e11bc26586f3143e178c0fd89ae80fb01f404b8a2080fb0224512807d01625404511852107ee194450996292dda02fc3ae40978112289406f845680fb022451281a5011228945098097142e037c51384cd159222fc50a80e500f9025e0448a2501be01f406f8a270e3a0224512852129ca1eac56984790152025a044ca1301c6022450b80eb274602c406f8a270182288c56480a5142903069d180c081d7022450b80e301e203ac51140f181be289c50986ff20ae28448e58a1481d7055c060408981be289c50980eb0162456c0718089142903ae50980e3142a037c51386e501d659e450840eb81be289c0828a231592132c45f80e590722fb4b388a1e81c7288406f8a270032284431c80e504c25b1450f80e32155039631c80df144e49fc071c8bd0f024cfc50a40df8e2e53c451081bb144a18e400c8a1101be))) (q (q (ReplayFast.packedGroup 6 0x51c0aa82c92d8a19542668261012a5902012c29f0dc20cec2d085c7067a017c0c0808505fa0a9c1548353005602c4012806b00ca597c0aa8d21028d01ae1a9827101e24b4c1ab402586a600ac3a3828f0b8e0a7c012812f00ca07fc1388677084203c2032c5a1053e09840328ff302c60d240b98dd0804b0d4c01580b10e2e171c2b985a10cf6012c0a386fd00ca054c9618435038e09943be9705004a049c1b6806b1b2902162d0833d00be060437095b7114a1e0c1a9802b0162051c0a9807f888e1022032ce3f018e0bc40f381ed1bcd011e31c87010b8e19643a78065116622c406a88730fc2219cade8833192a56dc02381d50786050415991b280bf054402f86df02a5017e2e3805f01620d34285815280bf171c2b9813b02e21bfc32d807f069a275c82c889712ba028425281e1118222fc1e280d50282327402f828f101a46cc93b84932d7a0dec21794a280ff171c37f865b0c1218dc0c981312752006c147834d20b222fc45e84931f8e070c8c293a302e5012637f867b0c721b6c024807f18021c7c19d833d00364ea414a80eb19b62a3a03fc6390db622c445f94d70e9e59b400d833b01560982024c6390db613fc2e386390cb61bfc36d880320a2219cade88330b523254adb81d7078a050417e807f069a16dc050833b067a012406a801b2ab2327414a91ab11dd01fe2e386390dfe0d344eb4069a63a0c2c14a806929cd01de1a9802a80e31c5c39b402ba4f2537c038802b1fce250c046807700fe2e9c56b8bc3075202cc04992a90109024e0498dd90179024e6db8ee3110246bc695408d80e200ac5ad807700fd01c6015807115760d247b080171eb901c64a18fe700560fc40498ae7124a2b34494815d0cc620f4384847300e20ea480387cb07a20764427884d103e20e421d8499093e02b40648135023a46cc04689e8812702cc1a4815d1b6246bc74b408595ae2d6c1a489be80a30dd43a0873d07ca4332016c31518525c4416293db011607b46d5402b92860b24028807700fe00b44a182c900ee01fc980855b0e2e01447f3874702c600a4107887527a21b0c015808506ce0bcc5ed8d58810b034c0f5810a80ff14cc3bd85f90d925bc203bc0172601014609092a9008100fe3788112805b058c0824025805a00940948b2e800f001c03b8ff104a20142003c14b175a01fc276800702364c9ca8a8321067e091a003cbad00fe154c0a5901d1afe2eb403f855f264e00b42ac856309da154c0a5901d01f2024c05f86cf010a001c08f803f0e1a028c15d8d3d146902160428d591a0e18ca049c6cf084a3dfc04d8633299901fe5d6855f0ac61564049802905ba067c2128d3d0176235403f8a370592016479b8f7d1f2a34fc73683c902662ab203fcbad0ac6067c014814b04fa1a84106807f03e659520cfcbad05ba1564a2e92d302eb3aa473681751b81021669e8a3680bb02143ec405b80ba0aa46e284d900b501e60a787428097012c03c419d809618120cac04b1f7d064e0258e428323012c39a418380963ec20c0c04b1f7905ee0258a0c82f3012c10241738096563a0b8c04b120d05b60258aa682bf012c53f4155809629c20a9c04b14c105460258a9c828f012c527414580962a8a09dc04b121504e60258aaa8263012c54a412f809614aa043c33f084e021c314833f057e074c0a5862f24ea5912043c33f0362109c135814b2ac2021c579412d85b60b747724121a2e64aa42b741179452006452541158ace5554140411396d241f2018c3810061043e318862707fa0fecab6869304c61204256410182920402086c15d171a22ac82086a90d5649ac280410786ba000a080c71111e1028632d80a10d0103ee00c8a3881bb1c1c23780dc81cf4c4c1dd845d0d41037637691ba81a3057419c40bda97602a2055c30b015502e618582950e360d44ad2409d92463bc2043c3e501ce01fa03ac63d152101c655d8ae707e20ea466f93ec80cb18e4032406f85ba109a030c70d0b750026004939e80ab14a4025c0b9010e0184038801b2bfe00148cb83412e3a0154058807500de012c0c1809d04c219a437f8ddb0616109c0d78b0d1bba0d1c3b588bf117a03448398fc71f6e295204ec0b10dfe29dc0818a5880e3015413080b9010e1bfc292806100e2418404380b100de01d4b8e804b01f60182038c06100aa098405c80870dfe1494b4d406f80c2015413080b9010e1bfc939801b00de149462d406fa4e6006c02a82610172021c37f806f0a4a5992037c08700aa09840378a55069601f2037c0b9010e0184291927300361b84328805504c219a437f971d066a0d2c4a58d7306760aa48518ffb050a01c405e8e0a80c30274b8e83431ff619141428087017201841bb806f259a01542058c97251a1b0c35d939d00ea0bdc0a281910a3e0a1c517409d80ea02e451b809d0b9a4134519409d8172021c03a8a3700aa098437f8343069659b445f95651ff6219c001801b146628ac28882a12b89015603a8087017202741a883432c7a09c402a8d2f146a28a40dc8a370b8e216c564409d8ca203743a2835101f602741a1827103fe0b5c52e86710835027607d83510172021c04e80b10dfe1d14080911511363eb456484071495040607d80b9010e027405886ff2e3a16fcb5992ff01d6040c1a186f50eca29ea07dc0fb010d03760438075013a) (ReplayFast.packedGroup 6 0xa404e405386ca0d6c033871d0052253c04880cd0116014a033c47906b600a428d83fd2152114202fc1771cd9013e03192ae805b1c2c1a98315005a0dd2023c71706a61d1c185895900d100fe0208114807701547cf40399b7a15146dc4007800e071a011c0070046071a00bc007038e005c5548023a49e00e200bc71f0cf6001400381c7067e4ea4067838906163b9438e936702c631cc75595a10581001e003804f00462a9400b8aa9027200ec53192012752033a01dc047004700ec0278285007e124402f801b067e01bc011405f807609841a48007009e0a14248801705aa04e414792810fde298c23795d7182a035a01dc007009e00fc52896a92d9a2d5c51e85bf087a0fb417a803a807f001c027801715521244058806700be00fa033c261010e006c003804f04ea04e2032c27504c1017e0ff81390b92076a023c007009e2a9400d8047009e001c3bf8138808f001c0278195003604e400b8aa90db60984b1e8a9f008e175201dd63d153d005e00b804f000e124401d803f8a760ef201dc04f000e04e43a48027154a00ec00d828f29ae1dfc45882612c7a2a7c2148a6280771c4418a8066802f013c0038139007e1d4c552863900b2124400c8a3d0e22005c531819500761474a7283f729d6017c2ad81b529fe144a02fc6552bca029c0838b2e807f009c003804f154a006451e8655027218e40d5801714c6065401d8d25007e0fdca728711062a5c4461480a929fe0b1437883e508b20e5a01fc007009e2a9400c8a3d002e04e40d5863914c6065401d8d2507ee539400d828f0dca0c5432a8a51098a13b4277842b04f216ac54f826106ee329ca9a839f0166087496994f50aae02ba01dca51027224d454040258ae215cc0988ca702a1005e3888315000a0cfc4c9929d09da077a003c34d000e005c2a4801b0e0e1db445e8781004e4ea403580650e99005e0038315004e1c1c0a2865b004a006c147834d0b6a22fc45e8fc7002e06e40a9846f0852037460a81510c2604c4b1e81cb230a193c01f8261098a00ea00bc0250036001c1a680d102be1d243888315009e124400b826104e207fc1a8825b04b24b24178808b02ca189c8c880b7020221d428c80410a7d005e01381450cb60d342da88bf1072006c068815f051e1c4418a87071296279419d815900be0bdc36a829d053602dc33f8519002e02c40a9846f098e25a4904405f90720a3c08e815308de10a460a849b02a204c42628b68804b001c4c981a3275204c40028027028a196c1a685b5118221a463786370b12054a003c07f00ea0cfc1ef8075067e109c1858993052a1c1c03f8261069619a43b588c1206a013c248812d000e09941428029042a4aec82780ad03723d946b382f701ee15b438d8678800f013c03f808500ea124419f812d0046264c0d1842706164ea41bb818d000e4ba40018491025a109c18582950e0e09841a586690ed6230443488bf00be1c6c01282f70372227c059809502da04c40a28637012502560358a4d0127124425e8a7b120229da02fc70700be03ac2fb95591cde3ce47ce8eab1a1a2a4c390849519f1008e19f8427061a0c2c0a682950922192407181d3031a001c137862d039e039c27c82f700461b245cc854080eb0214383807f04c20d2c334876b117a3f1c4608873103e40d40fe84910036252c94091850306004c0ac81450c92051c0b980b3054a090403a81510372005c336871b0b660eb2046c01b129606440098182810b02c4042808d154205b448b8a5e811b1c1c03f8261069619a43b588bd0f0222fc433808d003615d44a58013028902369d4808d028a2a445e28a5c811b066c098891714b10216383807f04c20d2c334876b117a02144a3801b010f021c4c9408581621c1c03f8261069619a43b588bd1f8e22fc433883902da1334042815308de3fbcb38902f0076168c0a8408583fa1f348c2833b0036021c6ed407f869a01fc1a8963d00be0544b5c81b9093a051a03fc34d06a209c42a488350035017e0a2805f02d9019637186e514b1013e24880850592013c802862b04c2006c1a4828f00ca161c1a9971102a63f9c0a386d91c020542027c0650a86124404282c90cf602340b68353099a051c027807f02a258f4130408da4f2150c0428491059219ec3a3826106921dfc00d800506a61c5c18594e70bb604ac43a846908b603942c791510d8d0216042927904c1021604294f1149502160598349045a124404283531b61021644091af25520d4c709407f845a590444091af2552259203acdc111024aa475e404f828a0ea433180b102da133441d40398e1e001494e830f052a0e2400a804f0072341a035c63900e9019603b80b0804b1c6c00287490581004e19e802502a2019400983530301004e1a3867b2c7a09840258147051e263c45e8fc71fa2057c3ee815302b607f44618783117e219c41c88c1206a1bfc32d81710dc248a4133826900fe055423a80dd205e48e42bb85d300250196147802502a219ec03281392c7a0984b3688bd11863f1c3c187dd00d6012c0a3815302e601fe9d1807f016101ae0128151051e0194b1e8261027259b445f834b0dfe055443386e1053e054c237957919b2224c15492b118650196b1e8065005602c41308163028e05cc1a480b31ad6111c8b98e8c80cb00ac0588673263a1d1c33d85370096)) (q (ReplayFast.packedGroup 6 0xa4004800b00220b9417f82cd0002052400781ef0f4e0d6c00182831382019c56d801b067a051a008c05100520044000835b00060d7c58680ff1bbd00461ad800300a20d7c008810901fd0046000802d002201ba016c05100020ba40eb8b0d1bd90046004816b018a0b1c0088dd31c1e014409e800f06a600b40c585431bc63832016c7bf0f821f94a2c83070f3a380c38f8e11050a4bba008cb0d0001002e644816b164631ca004c0510052362409e82c70002003c0f7835b00060a0c1098b171a320ba46cb81d7001236dc70c8dbd001635341548e2d00b64bb426a90548017309416e84b1026d0026028800f00020ba46cb81d7042634640148b17050a362409e835b000600246a682a925da1f8c1638e2d06120f1c1e0871f1b864bbc6da4009801e084c68c803300522c5c0288d89027a3094163800105fe050c1748dbd1b2e0f140eb800b21fe370c2ff80388003003c0f7805106b6000c0148dcb04e20a0c109821504120004022801102de00d417d8009162e359c11d84f10066079401b8199192e03bc01680f7006236dc1e3902b28d61c8c14f95771b7900c62d88099006100de0f28033008a372c7fb80ef005a002c6db80371b7a0f4c5da4037829e2702005c033112a1f3c3cb800a806b309422684a680130004008816f00520a0c13882cf001e082410a8213050a01446e5835b00060d4c17d8b171ace08ec01a8ff703ae03bc0168037009e36f46db81d7006601141e284971ad21e2c004403583320bac4ab824b02cd004601482710002003c10a8213050a01446e581ef06b6000c1a98c891a5a0bec0198b171ace3624041809f0f2e1fe43d187ad1986377c01a8ef3006e3bac02181230022013c77183c5139e0ebc0eb85a1192e3ae2027cd4701ee08542b64043991212442f783db05f2406c3e4403787ce013a01ac04503ca358443f8ee700f23baa000c0291c76003c1098d23019600cc62e821500a2372c1ad800305f60b1c6b18083013e1e5c3ca87e50f7a062c00081991c8e075c01b400180a200a4007821518ba0a0c13882cf05f6359c1098d231c76032c6b18083013e372c3ca87bd0316150c1048353006a000429e4035805201446e58e3b001e084c69180cb042a317417d8d630106027c3ca87bd03161e5c3f282c700660d6c0018035006f1e2c1df85ab06060c1c15484d91b9a053c734403583ca075c737824b1c8d003e028835b000600a4021844d006a003c71d8eb1026600dc15381dd06061f8c3d087c703524ad42c08eb900a6330c0164053889a00a46c482c700a6030c6c68d2c80a70a14028835f005251ac1df85ab029e3bac03583c515c63b8a007c043001e03dc4c98118801f00d4021844d00a20d6c0018029027a014c15381dd06061f8c3e381a7001e4cbc01640539c8205bc6c7403580861134163805106b6000c1af802913260ba47f98e3d00a604f402a8d8f1bd2031401a82a9022251ac0be83bf099e16ac0a48f0280ab0a9c18187e30f421f1c02a40539d623ae46ef8c0b0a124ad2021c05300a20d6c0018029008635e46b340439fe60ba4021813d12a638f418187e30f421f1c02a8de913463a0a02ac1a7256a003c5828dec8087377c74080431d61014e1ad8dda80a30d7c0288d3300523b2c02a8da302d6014c7434055849a509a029c35f00523cdc02980511a6603f40b08f3480a30d7c014805100a63cdc033802906be0d4c1a8805480cf12a400340558a863b2c6f28f351e6e45cc6d1816b1bc63a1a029ce511d9608f40b4844d1d0d01461af80291d96032c029818b0f7a1e54028405399a204fc6fb8e1d05fe3cc2028d445013e3a1c041844d1b45013e0a785aa805b35546ef4015805a0054015804f062a034c0298374807300e46c4402d80a2005438587371fce00b2028c02b00a602d200ac01529b202d418a86c30101005692496050056015425480b5005602c438591411fce0054594831500a1005600a8367210e485c55a808080a7014c0338271067e0a14552813904c21dfc00d4069956e4a84550405380a61c7c37f80710cf601a2038c33b04ca0d6c014834d1daa01cc95088bd0f02337403886ab00ea3f143a781590c6a0bec0824075828a09ec0bd4073869a0ca481a81fd1fc605ac11f4071a54222f47e386ff067654a4198860f024a0a140a2405380e205b41a6836506b63cb40148ed5027a01c40298bcf01620514039828f05222f641088efe80e70cec1a6832910ee0994575865b066622f40ac8fc71c26041419880db0c121a14341843d0b7e065c076946f259209247174071869a1524038833f144501c61a685490046006a034c271067e02341304067a9e201c4819891d0052014c1ad806700d202c2038c35b00e101a6029874706b600a431486270ee640cc4f48105042e01a4b028055165203a44b8893280d303f4b23812b0a1a11a4594406793d2520c082405386b6014c0148383134e253a029c05300ce01a4014807328fa4a642348ac680e70d6c014838280df2c34705406b9d963bac3008ef280d301a4029835b0052027494c838280d30d6c014806902920272034cb3706ca0b140348365058a1d04014835b179e01cc03d83172e224f6c35e86f101fa425c2d69493041501a6014835b06ca114438880cd05e5014e014835b0706014c1ad802900ce26944a7406786b6) (q (ReplayFast.packedGroup 6 0xcec63980010d9a3b92005c0190015002600c815f0012003400d4009801a04e40b686ff001202c400c804f02bd002609c801902be00440b686ff2d0222f48398fc70006002413086f7028d00462728010803b4ea42bf8a76803713f400540198712000a005c02d00ee00640058b370036007459b800b10f6054a00ecb37028e006e0ae86390db645a481c8a3e8033057c521800b14aa1b7c0df83352e262cda005c16d14fa0574086800b067603ec13086550625005600a801f161a006400d8002802b3d8400a802b003a3aa200fcea900be3d840ba801906c23cdc00c802901760064754801f00ba08b4954401fa5a634fa00ec003000e0e241a6936680370d7421340198032001c00a80d901e90066003801500ae159a00ac03b002701140014011a53a000a007c33f0005003601180028017025c609400380360a3c00180270016003400786e7067a004453e80151501004600d800f067a0034008884b14c5003e006800b02c6000c013801b051e05cc0b68139069a1bfc4f2826106a23194045400d8006014a005c01b0006002c0068065000e000c38e8018801b001c006853100ae003a006c00700260034009828f000e04e438e801904c2138c0ac8178803301f400c401380fa009c0b680070a6e1c74009826100330d4401b40138272051c00e88bf10ce230481a86ff01620d34333813b02e207f40a99347066a445418083a107a20082005c003004e006c0038185001605b400980b1003214dc0a381390cce4d1c0a9401988f20034014816d051e04e41a692a1117a3f1c021826117aa138c19d81590a3614540478e448027004c003400b8006001c00580138a6200bc0094015869a007a009c71d0a6200a402b818f031a4eec03d8035164a0f6c03483b6801b1c54035400b8036000c13a804304c1000e00d8003030a002c0068013016215d4a6b88b500661e0c81d8a5080270034005801b000e4e8c03b833d0b9e22ac7d68019010e007451e400d800e002c00693a30095003600580030036001c006804d027100360c285370e2a481c130804b028e5c140ac86108017000c00d8163001600540b9815f02da004c425813900ee02c4843800d028e01cc2238e88802b006c003833d0b9e1dfc455826121123fac2ba886b2d062a02005c01b00160cf43bf8261200a0142005c1630006006c003817302be002c0588015004b057c018813880171c3c03b8063031e063402c81390e7a1d04012865b02a61b642f2847102a21c148dd40038006002c00d8077051e01041a68549156e057c45e80e102a5010609c8a810022298a005c003000e14c423c871d00ae159c05293bb00820f5c33793230e5d000e003800308f2006c02d804d027214dc38a800b240e05b413086e10026197c5ea87f10fde21cc4338bbf23ee0542026c0070162051c223804b15d6230c3c188c110ee21cc40f90350cb60d340a9854b0a8e133c0c38189098a0cd40b6870f009a09840fe83a70166181c12084392dae06e41d285a30b7e01840a8404d827605c411696c502a2013409886f1205a16fc41089970d0d016e00180b100361b9c19e85750c72173c3bf88b3116221dc3f082b30066244c5288447201213ac0f18a632e2622b426784d3031246ca019c01b0efe09848c380068007058c058801b001a000c19e801302e6057c0b680150062065200ac747002a40140a3804b04c2111c32a80b31d3e0c6c6bb400d8162006c19d8051001a05cc0a3815f0066206c839850280670fc4223865d243600cc1e68260801b00643a385cf0efe22cc4558261103e42247f5800d0cee21ac0568a43145e197436583eb00650146028936702722a0480080890b9d0146147857502e60cca027c10302a501161c48006808701d402880c100b500fe0228948806f07fc3a4804f008601bc01c8079006e4b4c4be810f131a020a004c67b0011003e01f800e8117185c00740878cf6045a013c027001d012e33d804a810b0fa40074083acaa003a040c157001d01fe0bf800e80fb0a14007407b8502003a03cc3f3001d01d65ab800e80e719ec7b340718b2a003a037d0d7001d01b6b2e800e80d742340074069838a003a033c871001d016eb66800e80ab10540074053a9e2003a028c73f001d013e374800e808f558400740458bb2003a021c671001d00f6336800e8073192400740378d3a003a01ac6a1001d00ce2238436805b0d4c0164031869a01f2016c02b2cb1003e52e800f005a2a92007c14509ea0d3400788ab1f5a2ba493f90ab00d22a6401181452c7a4972007c145267e49ec8ff860306761dbc45f882f24da051400786e506163b940848b9f27522ec41c48bc0805b1d1c0038353005a00c4144801b028a004453d4031805a001c38a8145240e011c018827501bd00c60a295c900222aba016c00706a614dc1c49187135246bc130814504ea0d2442f8af8801f001c0588145005a11c400791f31542493c008801a801f003c552402d801e2a94016871d016200c42728315032229ec9d18531006623ec0368d9280671394b8886f1062a0b14614853118ce086c57190f8806300b40c88aa10dfe0514372834d01e60a3c510402d871229ea008c15d007a0cf414786090c0e0cdc8649570800300041bb400f837e02c2005c3530029002605580b9067606743fa400181a635e4000835b06be) (ReplayFast.packedGroup 3 0xa05c409d80010006001c009815f001201dcb4180b100aa051c130854d02610026002801300490016003800509ea0014000800b0162004c0408a7d00060d349508295001e00249d48a79131229da005c0050a861d9c001838902c614f400a40058002014c0018005153e000401f8a9723fe22ac8448013150229441f890ae801300f403e8039001e011c036808500ce000c03f832700e1001600193a9001a000c2d08a9716a620c44c94001800e003400486390032000c0058017000229f40248295017209841a6891b06760072000c0030016005c002801902c6212c0ae871d0616)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32742 : (runProg 6 (evenMask 217) (s32742,get4 s32742 0) p32742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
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
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h29 h46 h47 h64 h78 h79 h86 h91 h96 h103 h106 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u93 := (R u29 Z1447 29)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have good : Claims4 f s32742 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z4776 u14 14) u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1937,Z6002,Z1937,Z1937⟩,⟨Z2718,(R Z7148 u46 46),Z2718,Z2718⟩⟩,⟨⟨Z175,Z3823,Z175,Z175⟩,⟨(R u86 Z1221 86),(R (R Z4882 u14 14) u78 78),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u121 Z2128 121),(R Z6334 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2880 u64 64),(R (R Z7306 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4038 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1410,(R Z5381 u106 106),Z1410,Z1410⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z6694 u46 46),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨(R u57 Z3001 57),Z7550,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z4566 u106 106),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u65 Z1698 65),(R Z5764 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z6940,Z2560,Z2560⟩,⟨Z3331,(R Z7819 u46 46),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3686,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1123 86),(R (R Z4795 u14 14) u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1970,Z6094,Z1970,Z1970⟩,⟨(R u117 Z2741 117),(R Z7184 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3861,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1289,(R (R Z4898 u14 14) u78 78),Z1289,Z1289⟩,⟨Z2216,Z6414,Z2216,Z2216⟩,⟨(R Z2910 u128 128),(R Z7389 u47 47),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u15 Z506 15),Z4230,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1435,(R Z5670 u106 106),Z1435,Z1435⟩,⟨Z2382,(R Z6744 u46 46),Z2382,Z2382⟩,⟨Z3068,(R (R Z7682 u46 46) u47 47),Z3068,Z3068⟩⟩,⟨⟨Z859,Z4603,Z859,Z859⟩,⟨(R Z1763 u106 106),(R Z5787 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2613,Z6990,Z2613,Z2613⟩,⟨Z3413,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3726,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1155,(R (R (R Z4850 u14 14) u78 78) u103 103),Z1155,Z1155⟩,⟨Z2033,Z6162,Z2033,Z2033⟩,⟨(R u53 Z2761 53),(R (R Z7214 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z334,Z3884,Z334,Z334⟩,⟨Z1329,(R Z5271 u106 106),Z1329,Z1329⟩,⟨Z2240,(R (R Z6492 u64 64) u128 128),Z2240,Z2240⟩,⟨(R u121 Z2933 121),Z7434,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4290,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1539 96),Z5704,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z6883 u64 64) u128 128),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R Z3103 u128 128),(R (R Z7753 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z942 u27 27),Z4645,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1822 4),Z5824,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2667,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2667,Z2667⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3763,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1180,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1180,Z1180⟩,⟨(R Z2077 u103 103),Z6238,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u53 Z2817 53),(R (R Z7277 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4011 u14 14) u78 78) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1377 91),Z5298,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2268,Z6630,Z2268,Z2268⟩,⟨(R u57 Z2950 57),(R Z7470 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4494,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1638 96),(R Z5731 u103 103),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2495,(R Z6914 u47 47),Z2495,Z2495⟩,⟨(R Z3207 u128 128),(R (R (R Z7795 u47 47) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u4 Z987 4),Z4701,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),Z5858,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2698,Z7086,Z2698,Z2698⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1103 86),(R (R Z4780 u14 14) u78 78),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z1949 u46 46),(R (R Z6026 u64 64) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2725 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3829,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1226 96),(R (R Z4886 u14 14) u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2158 u46 46),(R (R Z6348 u64 64) u128 128),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z2885 u64 64),Z7356,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z440,(R (R Z4042 u14 14) u78 78),Z440,Z440⟩,⟨(R Z1420 u32 32),Z5408,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2322,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2322,Z2322⟩,⟨(R u57 Z3013 57),(R (R Z7587 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4574 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1720,(R Z5774 u106 106),Z1720,Z1720⟩,⟨Z2582,(R (R Z6945 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3352,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1127 86),(R (R (R Z4838 u14 14) u78 78) u103 103),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1974,Z6106,Z1974,Z1974⟩,⟨(R u117 Z2745 117),Z7190,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u86 Z270 86),Z3868,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1300,(R (R Z4902 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2222,Z6426,Z2222,Z2222⟩,⟨(R u57 Z2917 57),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4239,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u29 Z1450 29),Z5682,(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6787,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R Z3075 u64 64),(R (R Z7696 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z890 u22 22),Z4613,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1782,Z5794,Z1782,Z1782⟩,⟨Z2639,Z7004,Z2639,Z2639⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3733,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1161,(R (R (R Z4854 u14 14) u78 78) u103 103),Z1161,Z1161⟩,⟨Z2044,Z6174,Z2044,Z2044⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7235 u47 47),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z3982 u14 14) u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1335,Z5277,Z1335,Z1335⟩,⟨Z2244,Z6514,Z2244,Z2244⟩,⟨(R u121 Z2937 121),Z7442,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4303,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5713 u103 103) u106 106),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6898 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z956,Z4674,Z956,Z956⟩,⟨(R u4 Z1831 4),Z5831,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2674,Z7042,Z2674,Z2674⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3780,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1192,(R (R Z4870 u14 14) u78 78),Z1192,Z1192⟩,⟨(R Z2081 u103 103),Z6270,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 Z2821 53),(R (R Z7286 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4016 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1384 91),Z5304,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2276,Z6646,Z2276,Z2276⟩,⟨(R u57 Z2954 57),(R Z7480 u47 47),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4506,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 Z1646 96),(R Z5744 u103 103),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2503 u128 128),Z6921,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7803,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z1002 68),Z4714,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1865,Z5869,Z1865,Z1865⟩,⟨Z2703,(R (R Z7094 u64 64) u128 128),Z2703,Z2703⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3672,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u86 Z1113 86),(R (R Z4787 u14 14) u78 78),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1959,Z6042,Z1959,Z1959⟩,⟨(R u53 Z2731 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3835,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 (R u29 Z1253 29) 57),(R (R Z4890 u14 14) u78 78),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2189,Z6366,Z2189,Z2189⟩,⟨Z2897,(R Z7366 u46 46),Z2897,Z2897⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4046 u14 14) u78 78),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5416,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2336,Z6716,Z2336,Z2336⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7632 u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4581 u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1735,(R Z5779 u106 106),Z1735,Z1735⟩,⟨Z2601,Z6964,Z2601,Z2601⟩,⟨Z3359,(R (R Z7836 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3712,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1132,(R (R Z4842 u14 14) u78 78),Z1132,Z1132⟩,⟨Z1984,Z6122,Z1984,Z1984⟩,⟨(R u117 Z2751 117),Z7195,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u15 Z290 15),Z3876,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1310,Z5252,Z1310,Z1310⟩,⟨Z2230,Z6450,Z2230,Z2230⟩,⟨(R u57 Z2922 57),(R (R Z7410 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4247,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u29 Z1469 29) u61 61),Z5692,(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨Z2428,(R (R Z6828 u64 64) u128 128),Z2428,Z2428⟩,⟨Z3092,(R (R Z7726 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u86 Z901 86),Z4622,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1799,Z5803,Z1799,Z1799⟩,⟨Z2658,(R (R Z7008 u64 64) u128 128),Z2658,Z2658⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3739,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1169,(R (R (R Z4858 u14 14) u78 78) u103 103),Z1169,Z1169⟩,⟨Z2056,Z6206,Z2056,Z2056⟩,⟨(R u117 Z2787 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z3987 u14 14) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1339,Z5283,Z1339,Z1339⟩,⟨Z2254,(R (R Z6532 u64 64) u128 128),Z2254,Z2254⟩,⟨(R u121 Z2942 121),(R Z7457 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4311,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5720 u103 103),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2481,Z6902,Z2481,Z2481⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z7783 u46 46),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z970,Z4679,Z970,Z970⟩,⟨(R u4 Z1837 4),Z5837,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2681,Z7059,Z2681,Z2681⟩,Z3536⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3787,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R (R Z4874 u14 14) u78 78),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u57 Z2089 57),(R (R Z6290 u64 64) u128 128),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2836 117),Z7295,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4026 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1388 91),Z5310,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2289 u106 106),(R Z6662 u47 47),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2974 121),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4530 u103 103),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5749 u103 103),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6927,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z7807 u64 64) u128 128),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u68 Z1010 68),Z4722,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),Z5962,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2707,Z7119,Z2707,Z2707⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1117 86),(R (R Z4791 u14 14) u78 78),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1965,Z6077,Z1965,Z1965⟩,⟨(R u117 Z2737 117),Z7179,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3854,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1271 121),(R (R Z4894 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2210 u47 47),Z6394,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z2906 u128 128),(R (R Z7376 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4206,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1430 91),(R Z5660 u103 103),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2346,(R (R Z6730 u64 64) u128 128),Z2346,Z2346⟩,⟨(R u121 Z3039 121),(R (R Z7666 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4588 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1750,(R Z5783 u106 106),Z1750,Z1750⟩,⟨Z2608,(R Z6979 u47 47),Z2608,Z2608⟩,⟨Z3376,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3719,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1146,(R (R Z4846 u14 14) u78 78),Z1146,Z1146⟩,⟨(R Z2002 u47 47),Z6146,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2755 53),(R Z7199 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3880,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1325,(R Z5263 u103 103),Z1325,Z1325⟩,⟨Z2236,Z6474,Z2236,Z2236⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7422 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4274 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u29 Z1473 29) u61 61),Z5699,(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R Z6873 u64 64) u128 128),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R Z3099 u128 128),(R (R Z7732 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z917,Z4634,Z917,Z917⟩,⟨Z1815,Z5810,Z1815,Z1815⟩,⟨Z2662,(R (R Z7026 u64 64) u128 128),Z2662,Z2662⟩,Z3465⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3759,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1176,(R (R (R Z4862 u14 14) u78 78) u106 106),Z1176,Z1176⟩,⟨Z2071,(R Z6222 u47 47),Z2071,Z2071⟩,⟨(R u53 Z2807 53),(R Z7262 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4005 u14 14) u78 78) u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1372 91),Z5289,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2259,Z6581,Z2259,Z2259⟩,⟨Z2946,Z7462,Z2946,Z2946⟩⟩,⟨⟨Z599,Z4482,Z599,Z599⟩,⟨(R u96 Z1633 96),(R Z5727 u103 103),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2487,Z6909,Z2487,Z2487⟩,⟨Z3201,(R Z7788 u47 47),Z3201,Z3201⟩⟩,⟨⟨(R u4 Z980 4),Z4690,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),Z5849,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2693,Z7072,Z2693,Z2693⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3801,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1216 96),(R (R Z4878 u14 14) u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2121 121),Z6302,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2857 u103 103),Z7301,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4033 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1392 91),(R Z5369 u103 103),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2293,(R Z6678 u47 47),Z2293,Z2293⟩,⟨(R u121 Z2981 121),Z7513,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4545 u103 103),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u1 Z1663 1),(R Z5756 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6934,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3259 u128 128),(R Z7813 u46 46),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z4772 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1907 117),Z5978,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2714,Z7128,Z2714,Z2714⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4777 u14 14) u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z1945 u46 46),Z6006,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2721 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3826,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R Z4883 u14 14) u78 78),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2138,(R Z6338 u47 47),Z2138,Z2138⟩,⟨(R Z2881 u64 64),(R (R Z7319 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4039 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5403,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z6697 u46 46) u64 64) u128 128),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨(R u57 Z3002 57),(R (R Z7560 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4568 u106 106),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u65 Z1700 65),(R Z5766 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2573,Z6941,Z2573,Z2573⟩,⟨Z3337,(R (R Z7822 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1124 86),(R (R Z4796 u14 14) u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1971,(R (R Z6098 u64 64) u128 128),Z1971,Z1971⟩,⟨(R u117 Z2742 117),(R Z7185 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3862,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1290,(R (R Z4899 u14 14) u78 78),Z1290,Z1290⟩,⟨Z2219,Z6418,Z2219,Z2219⟩,⟨(R Z2911 u128 128),(R (R Z7391 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z517 u27 27),Z4234,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1436,Z5675,Z1436,Z1436⟩,⟨Z2388,(R (R Z6763 u64 64) u128 128),Z2388,Z2388⟩,⟨Z3072,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z864,Z4606,Z864,Z864⟩,⟨(R Z1764 u106 106),(R Z5788 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2623,(R (R Z6991 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3415,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3727,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1156,(R (R (R Z4851 u14 14) u78 78) u103 103),Z1156,Z1156⟩,⟨Z2034,(R (R Z6166 u64 64) u128 128),Z2034,Z2034⟩,⟨(R u117 Z2780 117),Z7216,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3885,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1330,(R Z5273 u106 106),Z1330,Z1330⟩,⟨Z2241,Z6506,Z2241,Z2241⟩,⟨(R u121 Z2934 121),Z7439,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4291,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5705,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2454,Z6884,Z2454,Z2454⟩,⟨(R Z3104 u128 128),(R (R Z7758 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u91 Z948 91),Z4647,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1825 4),Z5828,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2668,(R (R Z7036 u64 64) u128 128),Z2668,Z2668⟩,Z3473⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3775,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1181,(R (R (R Z4867 u14 14) u78 78) u106 106),Z1181,Z1181⟩,⟨(R Z2078 u103 103),Z6242,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u53 Z2818 53),(R Z7279 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4012 u14 14) u78 78) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1378 91),Z5299,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2273,Z6634,Z2273,Z2273⟩,⟨(R u57 Z2951 57),(R (R Z7473 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u93 93),Z4496,(R (R (R Z648 u78 78) u79 79) u93 93),(R (R (R Z648 u78 78) u79 79) u93 93)⟩,⟨(R u96 Z1640 96),(R Z5735 u103 103),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2498,(R (R Z6916 u64 64) u128 128),Z2498,Z2498⟩,⟨(R Z3208 u128 128),(R (R Z7796 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u4 Z989 4),Z4702,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),Z5859,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2699,Z7087,Z2699,Z2699⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u86 Z1104 86),(R (R Z4781 u14 14) u78 78),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z1950 u46 46),Z6030,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2726 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3830,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1228 96),(R (R Z4887 u14 14) u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2159 u46 46),Z6350,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2891,(R (R Z7361 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4043 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5409,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2323,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2323,Z2323⟩,⟨(R u121 Z3026 121),(R (R Z7596 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4576 u106 106),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1726,(R Z5775 u106 106),Z1726,Z1726⟩,⟨Z2585,(R Z6956 u47 47),Z2585,Z2585⟩,⟨Z3353,(R (R Z7832 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1128 86),(R (R (R Z4839 u14 14) u78 78) u106 106),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1975,Z6110,Z1975,Z1975⟩,⟨(R u117 Z2747 117),Z7191,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3873,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1302,(R (R Z4903 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2223,Z6430,Z2223,Z2223⟩,⟨(R u57 Z2918 57),(R (R Z7397 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4242,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u29 Z1452 29),Z5684,(R u29 Z1452 29),(R u29 Z1452 29)⟩,⟨(R Z2398 u78 78),(R Z6789 u46 46),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3076,Z7700,Z3076,Z3076⟩⟩,⟨⟨(R u86 Z895 86),Z4614,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1787,Z5797,Z1787,Z1787⟩,⟨Z2645,(R Z7005 u46 46),Z2645,Z2645⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3735,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1162,(R (R (R Z4855 u14 14) u78 78) u103 103),Z1162,Z1162⟩,⟨Z2046,Z6178,Z2046,Z2046⟩,⟨(R u117 Z2784 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z3984 u14 14) u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1336,Z5279,Z1336,Z1336⟩,⟨Z2245,(R Z6522 u47 47),Z2245,Z2245⟩,⟨(R u121 Z2938 121),(R (R Z7443 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4306,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u29 Z1568 29),(R (R Z5714 u103 103) u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6899,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3158,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u91 Z958 91),Z4676,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1833 4),Z5832,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2675,Z7044,Z2675,Z2675⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3782,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z4871 u14 14) u78 78),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2082,Z6274,Z2082,Z2082⟩,⟨(R u53 Z2822 53),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z384,(R (R Z4020 u14 14) u78 78),Z384,Z384⟩,⟨(R u91 Z1385 91),Z5307,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2278,Z6654,Z2278,Z2278⟩,⟨(R u57 Z2955 57),(R (R Z7482 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4512,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u96 Z1649 96),(R Z5745 u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2504 u128 128),Z6923,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7804 u46 46),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z1004 68),Z4715,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,Z5871,Z1871,Z1871⟩,⟨Z2704,Z7096,Z2704,Z2704⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3674,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1114 86),(R (R (R Z4788 u14 14) u78 78) u103 103),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1961,Z6050,Z1961,Z1961⟩,⟨(R u53 Z2732 53),Z7173,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3837,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R (R Z4891 u14 14) u78 78),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2191,Z6377,Z2191,Z2191⟩,⟨Z2898,(R Z7367 u47 47),Z2898,Z2898⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4047 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5417,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2342,Z6719,Z2342,Z2342⟩,⟨(R u121 Z3036 121),(R (R Z7642 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4582 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1736,(R Z5780 u106 106),Z1736,Z1736⟩,⟨Z2602,Z6965,Z2602,Z2602⟩,⟨Z3372,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3713,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1134,(R (R Z4843 u14 14) u78 78),Z1134,Z1134⟩,⟨(R Z1998 u47 47),Z6133,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2752 117),Z7196,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u15 Z301 15),Z3877,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1313,Z5255,Z1313,Z1313⟩,⟨Z2233,Z6462,Z2233,Z2233⟩,⟨(R u57 Z2926 57),Z7412,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4250,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u29 Z1470 29) u61 61),Z5694,(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨Z2430,(R (R Z6838 u64 64) u128 128),Z2430,Z2430⟩,⟨Z3093,(R (R Z7727 u46 46) u47 47),Z3093,Z3093⟩⟩,⟨⟨(R u86 Z903 86),Z4628,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1805,Z5804,Z1805,Z1805⟩,⟨Z2659,(R Z7013 u47 47),Z2659,Z2659⟩,Z3430⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3741,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1172,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1172,Z1172⟩,⟨Z2067,Z6210,Z2067,Z2067⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z7256 u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z3988 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1340,Z5284,Z1340,Z1340⟩,⟨Z2255,(R (R Z6566 u64 64) u128 128),Z2255,Z2255⟩,⟨(R u121 Z2943 121),(R Z7458 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4470 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5721 u103 103),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2482,Z6905,Z2482,Z2482⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z7784 u47 47),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z973 4),Z4682,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),Z5844,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2683,(R (R Z7067 u64 64) u128 128),Z2683,Z2683⟩,Z3538⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3789,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1212 86),(R (R Z4875 u14 14) u78 78),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u57 Z2095 57),(R (R Z6292 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2843 117),Z7296,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4028 u14 14) u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1389 91),Z5312,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2290 u106 106),Z6666,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2976 121),(R (R Z7488 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4534 u103 103),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5750 u103 103),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6928 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3254,(R Z7809 u47 47),Z3254,Z3254⟩⟩,⟨⟨(R u68 Z1012 68),Z4727,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1888 53),Z5966,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2709,Z7123,Z2709,Z2709⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3682,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1118 86),(R (R Z4792 u14 14) u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1966,Z6078,Z1966,Z1966⟩,⟨(R u117 Z2738 117),Z7180,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z225,Z3858,Z225,Z225⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4895 u14 14) u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2212 u47 47),(R (R Z6398 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z2907 u128 128),(R (R Z7382 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4210 u103 103),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1431 96),(R Z5661 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2347,Z6733,Z2347,Z2347⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7672 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4590,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u106 106),(R Z5784 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2609,Z6980,Z2609,Z2609⟩,⟨Z3380,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3721,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1151,(R (R Z4847 u14 14) u78 78),Z1151,Z1151⟩,⟨(R Z2003 u47 47),Z6150,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2756 53),(R (R Z7201 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3881,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1326,(R Z5264 u103 103),Z1326,Z1326⟩,⟨Z2237,(R Z6478 u46 46),Z2237,Z2237⟩,⟨(R u121 Z2930 121),Z7428,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4275 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1500,Z5700,Z1500,Z1500⟩,⟨(R Z2450 u79 79),(R (R Z6877 u64 64) u128 128),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R Z3100 u128 128),(R (R Z7740 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z924,Z4641,Z924,Z924⟩,⟨(R Z1816 u103 103),Z5812,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2663,(R Z7028 u47 47),Z2663,Z2663⟩,Z3467⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3760,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1177,(R (R (R Z4863 u14 14) u78 78) u106 106),Z1177,Z1177⟩,⟨Z2072,Z6226,Z2072,Z2072⟩,⟨(R u53 Z2808 53),Z7263,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4007 u14 14) u78 78) u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1373 91),Z5290,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2264,Z6594,Z2264,Z2264⟩,⟨(R u57 Z2947 57),(R Z7464 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u29 (R u15 Z613 15) 29),Z4484,(R u29 (R u15 Z613 15) 29),(R u29 (R u15 Z613 15) 29)⟩,⟨(R u96 Z1634 96),(R Z5728 u103 103),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2489,Z6910,Z2489,Z2489⟩,⟨Z3203,(R (R Z7790 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u4 Z982 4),Z4692,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),Z5853,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2694,Z7077,Z2694,Z2694⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3803,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1217 96),(R (R Z4879 u14 14) u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2123 121),Z6322,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2859,Z7302,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4034 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1393 91),(R Z5374 u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2294 u106 106),Z6682,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z2998 u106 106),Z7522,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4546 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u1 Z1674 1),(R Z5757 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6935,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3260 u128 128),(R (R (R Z7814 u46 46) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1023,(R (R (R Z4773 u14 14) u78 78) u103 103),Z1023,Z1023⟩,⟨(R u117 Z1914 117),Z5986,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2715,(R Z7134 u47 47),Z2715,Z2715⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1062 117),(R (R Z4778 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1946 u46 46),Z6010,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2722 53),Z7156,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3827,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R Z4884 u14 14) u78 78),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2151,Z6342,Z2151,Z2151⟩,⟨(R Z2883 u64 64),(R (R Z7342 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4040 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1418 u27 27),Z5404,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R Z6698 u46 46) u64 64) u128 128),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u57 Z3010 57),(R (R Z7566 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z758,(R Z4570 u106 106),Z758,Z758⟩,⟨Z1706,(R Z5770 u106 106),Z1706,Z1706⟩,⟨Z2576,(R Z6942 u46 46),Z2576,Z2576⟩,⟨Z3341,(R (R Z7827 u46 46) u47 47),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1125 86),(R (R Z4797 u14 14) u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1972,(R (R Z6100 u64 64) u128 128),Z1972,Z1972⟩,⟨(R u117 Z2743 117),Z7186,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u86 Z257 86),Z3863,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨Z1291,(R (R Z4900 u14 14) u78 78),Z1291,Z1291⟩,⟨Z2220,Z6422,Z2220,Z2220⟩,⟨(R u57 Z2914 57),(R (R Z7392 u46 46) u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z523,Z4237,Z523,Z523⟩,⟨(R u96 Z1438 96),Z5677,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2395 u106 106),(R (R Z6778 u64 64) u128 128),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3073 u64 64),(R (R (R Z7686 u47 47) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z879,Z4607,Z879,Z879⟩,⟨Z1765,Z5791,Z1765,Z1765⟩,⟨Z2634,Z6999,Z2634,Z2634⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3729,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1158,(R (R (R Z4852 u14 14) u78 78) u103 103),Z1158,Z1158⟩,⟨Z2035,(R (R Z6168 u64 64) u128 128),Z2035,Z2035⟩,⟨(R u117 Z2781 117),Z7220,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3886,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1331,(R Z5274 u106 106),Z1331,Z1331⟩,⟨Z2242,Z6509,Z2242,Z2242⟩,⟨(R u121 Z2935 121),(R Z7440 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4294,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u86 Z1544 86),Z5707,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2472,Z6885,Z2472,Z2472⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7760 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u91 Z952 91),Z4648,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1827 4),Z5829,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2670,Z7037,Z2670,Z2670⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3776,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1182,(R (R Z4868 u14 14) u78 78),Z1182,Z1182⟩,⟨(R Z2079 u103 103),Z6260,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u53 Z2819 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4013 u14 14) u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1379 91),Z5302,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2274,(R Z6638 u46 46),Z2274,Z2274⟩,⟨(R u57 Z2952 57),(R Z7475 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),Z4498,(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨(R u96 Z1643 96),(R Z5738 u103 103),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2501 u128 128),Z6917,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3209,(R Z7800 u47 47),Z3209,Z3209⟩⟩,⟨⟨(R u4 Z990 4),Z4703,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),Z5864,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2700,(R Z7091 u46 46),Z2700,Z2700⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z1105 86),(R (R Z4782 u14 14) u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1954,Z6034,Z1954,Z1954⟩,⟨(R u53 Z2728 53),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3831,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1235,(R (R Z4888 u14 14) u78 78),Z1235,Z1235⟩,⟨(R Z2161 u46 46),Z6354,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2892,Z7364,Z2892,Z2892⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4044 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u91 Z1422 91),Z5412,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2325,(R (R Z6709 u64 64) u128 128),Z2325,Z2325⟩,⟨(R u121 Z3027 121),(R (R Z7604 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4578 u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1729,(R Z5776 u106 106),Z1729,Z1729⟩,⟨Z2597,Z6957,Z2597,Z2597⟩,⟨Z3355,(R Z7833 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,(R (R Z4840 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1976,Z6114,Z1976,Z1976⟩,⟨(R u117 Z2748 117),Z7193,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z281,Z3874,Z281,Z281⟩,⟨Z1305,(R Z5198 u106 106),Z1305,Z1305⟩,⟨Z2224,Z6442,Z2224,Z2224⟩,⟨(R u57 Z2920 57),Z7400,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z546,Z4243,Z546,Z546⟩,⟨(R u29 Z1453 29),Z5686,(R u29 Z1453 29),(R u29 Z1453 29)⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R Z6792 u64 64) u128 128),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R Z3078 u64 64),(R (R Z7704 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u86 Z897 86),Z4615,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1788,Z5801,Z1788,Z1788⟩,⟨Z2646,(R Z7006 u47 47),Z2646,Z2646⟩,Z3425⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3737,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1163,(R (R (R Z4856 u14 14) u78 78) u103 103),Z1163,Z1163⟩,⟨Z2052,Z6182,Z2052,Z2052⟩,⟨(R u117 Z2785 117),Z7238,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z3985 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1337,Z5281,Z1337,Z1337⟩,⟨Z2248,Z6526,Z2248,Z2248⟩,⟨(R u121 Z2939 121),(R (R Z7452 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4309,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z5715 u103 103) u106 106),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6900 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7768 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z961 91),Z4677,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1834 4),Z5833,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2677,(R (R Z7052 u64 64) u128 128),Z2677,Z2677⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3784,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1207 u32 32),(R (R Z4872 u14 14) u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2083,(R Z6284 u47 47),Z2083,Z2083⟩,⟨(R u117 Z2833 117),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z387,(R (R Z4024 u14 14) u78 78),Z387,Z387⟩,⟨(R u91 Z1386 91),Z5308,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2285,(R Z6658 u46 46),Z2285,Z2285⟩,⟨(R u57 Z2956 57),(R (R Z7483 u46 46) u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4516 u103 103) u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 Z1653 96),(R Z5746 u103 103),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2505 u128 128),Z6924,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7805 u47 47),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z1006 68),Z4719,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),Z5954,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2705,(R (R Z7106 u64 64) u128 128),Z2705,Z2705⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1115 86),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1963,Z6054,Z1963,Z1963⟩,⟨(R u53 Z2735 53),Z7176,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3839,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4892 u14 14) u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2193,Z6382,Z2193,Z2193⟩,⟨Z2901,Z7368,Z2901,Z2901⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4048 u14 14) u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5658 u103 103),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2344,Z6725,Z2344,Z2344⟩,⟨(R u121 Z3037 121),(R (R Z7651 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4583 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1738,(R Z5781 u106 106),Z1738,Z1738⟩,⟨Z2606,Z6969,Z2606,Z2606⟩,⟨Z3373,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3716,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1135,(R (R Z4844 u14 14) u78 78),Z1135,Z1135⟩,⟨Z2000,Z6142,Z2000,Z2000⟩,⟨Z2753,Z7197,Z2753,Z2753⟩⟩,⟨⟨Z304,Z3878,Z304,Z304⟩,⟨Z1316,(R Z5259 u103 103),Z1316,Z1316⟩,⟨Z2234,Z6466,Z2234,Z2234⟩,⟨(R u57 Z2927 57),Z7416,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4266,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u29 Z1471 29) u61 61),Z5697,(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩,⟨Z2433,(R (R Z6847 u64 64) u128 128),Z2433,Z2433⟩,⟨Z3094,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u86 Z908 86),Z4630,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1813 u103 103),Z5807,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2660,(R (R Z7015 u64 64) u128 128),Z2660,Z2660⟩,Z3460⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3756,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1174,(R (R (R Z4860 u14 14) u78 78) u106 106),Z1174,Z1174⟩,⟨Z2068,Z6214,Z2068,Z2068⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7260,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4003 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1368 91),Z5286,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2256,(R (R Z6568 u64 64) u128 128),Z2256,Z2256⟩,⟨(R u121 Z2944 121),(R (R Z7460 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4472 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1588 96),(R Z5723 u103 103),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2484,Z6906,Z2484,Z2484⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z7786 u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u4 Z976 4),Z4683,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),Z5846,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2684,Z7068,Z2684,Z2684⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3791,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1213 96),(R (R Z4876 u14 14) u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2097 57),Z6294,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2845 117),Z7298,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4030 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1390 91),(R Z5353 u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2291 u106 106),(R (R Z6670 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2977 121),Z7495,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4538 u103 103),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5752 u103 103),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6929 u47 47),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3257,Z7810,Z3257,Z3257⟩⟩,⟨⟨(R u68 Z1013 68),Z4730,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),Z5970,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2710,(R Z7124 u46 46),Z2710,Z2710⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3683,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1119 86),(R (R Z4793 u14 14) u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1967,(R Z6086 u46 46),Z1967,Z1967⟩,⟨(R u117 Z2739 117),Z7182,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z228,Z3859,Z228,Z228⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4896 u14 14) u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2213,Z6402,Z2213,Z2213⟩,⟨Z2908,(R Z7384 u46 46),Z2908,Z2908⟩⟩,⟨⟨Z493,(R Z4214 u106 106),Z493,Z493⟩,⟨(R u96 Z1432 96),(R Z5662 u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2376,Z6734,Z2376,Z2376⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7677 u64 64) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4601,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,(R Z5785 u106 106),Z1761,Z1761⟩,⟨Z2610,(R (R Z6981 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3382,(R (R Z7848 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3722,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1152,(R (R Z4848 u14 14) u78 78),Z1152,Z1152⟩,⟨Z2030,(R Z6154 u46 46),Z2030,Z2030⟩,⟨(R u53 Z2758 53),Z7204,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3882,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1327,(R Z5266 u103 103),Z1327,Z1327⟩,⟨Z2238,Z6486,Z2238,Z2238⟩,⟨(R u121 Z2931 121),(R Z7431 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4278,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u29 Z1507 29),Z5701,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R (R Z6880 u46 46) u64 64) u128 128),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R Z3101 u128 128),(R Z7745 u47 47),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z938 u27 27),Z4642,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1817 u103 103),Z5813,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2665,(R (R Z7030 u64 64) u128 128),Z2665,Z2665⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3761,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1178,(R (R (R Z4864 u14 14) u78 78) u106 106),Z1178,Z1178⟩,⟨Z2073,(R (R Z6232 u64 64) u128 128),Z2073,Z2073⟩,⟨(R u53 Z2809 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4008 u14 14) u78 78) u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1374 91),Z5291,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2266,(R (R Z6600 u64 64) u128 128),Z2266,Z2266⟩,⟨(R u57 Z2948 57),(R (R Z7467 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u29 (R u15 Z615 15) 29),Z4486,(R u29 (R u15 Z615 15) 29),(R u29 (R u15 Z615 15) 29)⟩,⟨(R u96 Z1635 96),(R Z5729 u103 103),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2491,Z6911,Z2491,Z2491⟩,⟨(R Z3205 u128 128),(R (R (R Z7793 u46 46) u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u4 Z984 4),Z4694,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),Z5855,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2695,(R Z7078 u46 46),Z2695,Z2695⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3806,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1218,(R (R Z4880 u14 14) u78 78),Z1218,Z1218⟩,⟨(R u121 Z2125 121),Z6326,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2865,(R Z7303 u46 46),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4035 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,(R Z5376 u106 106),Z1394,Z1394⟩,⟨Z2295,(R (R Z6686 u64 64) u128 128),Z2295,Z2295⟩,⟨Z2999,(R (R Z7530 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4551 u103 103),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u65 Z1689 65),(R Z5758 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6937,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3263,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u53 (R u29 Z1038 29) 53),(R (R (R Z4774 u14 14) u78 78) u106 106),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨(R u117 Z1917 117),Z5994,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2716,(R (R Z7136 u64 64) u128 128),Z2716,Z2716⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3644,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1065 117),(R (R Z4779 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1948 u46 46),Z6022,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2724 53),(R Z7159 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3828,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u86 Z1224 86),(R (R Z4885 u14 14) u78 78),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2157 u46 46),(R (R Z6346 u64 64) u128 128),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2884 u64 64),(R (R Z7352 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z436,(R (R Z4041 u14 14) u78 78),Z436,Z436⟩,⟨(R (R Z1419 u27 27) u32 32),Z5405,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R Z2321 u47 47) u61 61),(R (R (R Z6700 u46 46) u64 64) u128 128),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R u57 Z3011 57),(R (R Z7577 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4572 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1712,(R Z5771 u106 106),Z1712,Z1712⟩,⟨Z2581,(R Z6943 u47 47),Z2581,Z2581⟩,⟨Z3351,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3692,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1126 86),(R (R Z4798 u14 14) u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1973,Z6102,Z1973,Z1973⟩,⟨(R u117 Z2744 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u86 Z264 86),Z3866,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1299,(R (R Z4901 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2221,Z6425,Z2221,Z2221⟩,⟨(R u57 Z2916 57),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4238,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 Z1439 96),Z5679,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6781,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R Z3074 u64 64),Z7688,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z885 u22 22),Z4609,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1771,Z5792,Z1771,Z1771⟩,⟨Z2635,(R (R Z7000 u64 64) u128 128),Z2635,Z2635⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3732,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1160,(R (R (R Z4853 u14 14) u78 78) u103 103),Z1160,Z1160⟩,⟨Z2038,Z6170,Z2038,Z2038⟩,⟨(R u117 Z2782 117),(R (R Z7226 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3910,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1334,(R Z5275 u106 106),Z1334,Z1334⟩,⟨Z2243,Z6510,Z2243,Z2243⟩,⟨(R u121 Z2936 121),(R Z7441 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4298,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1553,(R (R Z5708 u103 103) u106 106),Z1553,Z1553⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6886,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7762 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u91 Z954 91),Z4658,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1828 4),Z5830,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2671,Z7038,Z2671,Z2671⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3778,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1189,(R (R Z4869 u14 14) u78 78),Z1189,Z1189⟩,⟨(R Z2080 u103 103),Z6266,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u53 Z2820 53),(R Z7284 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4015 u14 14) u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1381 91),Z5303,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2275,(R Z6642 u47 47),Z2275,Z2275⟩,⟨(R u57 Z2953 57),(R (R Z7478 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4502,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u96 Z1644 96),(R Z5739 u103 103),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2502,Z6920,Z2502,Z2502⟩,⟨Z3211,(R (R Z7802 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z999 68),Z4713,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),Z5868,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2701,Z7093,Z2701,Z2701⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3671,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z1110 86),(R (R Z4783 u14 14) u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1955,Z6038,Z1955,Z1955⟩,⟨(R u53 Z2729 53),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3833,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R (R Z4889 u14 14) u78 78),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R Z2162 u46 46),Z6358,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2895,Z7365,Z2895,Z2895⟩⟩,⟨⟨Z464,(R (R Z4045 u14 14) u78 78),Z464,Z464⟩,⟨(R u91 Z1424 91),Z5414,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2328,(R (R Z6710 u64 64) u128 128),Z2328,Z2328⟩,⟨(R u121 Z3028 121),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4579 u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1734,(R Z5777 u106 106),Z1734,Z1734⟩,⟨Z2600,(R (R Z6958 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3357,Z7835,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3710,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1130,(R (R Z4841 u14 14) u78 78),Z1130,Z1130⟩,⟨Z1978,Z6118,Z1978,Z1978⟩,⟨(R u117 Z2749 117),Z7194,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u15 Z289 15),Z3875,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1307,Z5204,Z1307,Z1307⟩,⟨Z2228,(R (R Z6446 u64 64) u128 128),Z2228,Z2228⟩,⟨(R u57 Z2921 57),Z7401,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4246,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u29 Z1458 29),Z5690,(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6823,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3086,(R (R Z7722 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z899,Z4619,Z899,Z899⟩,⟨Z1789,Z5802,Z1789,Z1789⟩,⟨Z2649,Z7007,Z2649,Z2649⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3738,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1165,(R (R (R Z4857 u14 14) u78 78) u103 103),Z1165,Z1165⟩,⟨Z2053,Z6186,Z2053,Z2053⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7245 u47 47),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z3986 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1338,Z5282,Z1338,Z1338⟩,⟨Z2253,(R (R Z6530 u64 64) u128 128),Z2253,Z2253⟩,⟨(R u121 Z2940 121),Z7456,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4310,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u15 Z1573 15),(R Z5719 u103 103),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6901,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7781 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z966,Z4678,Z966,Z966⟩,⟨(R u4 Z1836 4),Z5834,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2680,Z7053,Z2680,Z2680⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3786,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z4873 u14 14) u78 78),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u57 Z2086 57),Z6286,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2834 117),(R (R Z7292 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4025 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1387 91),Z5309,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2287,(R Z6660 u46 46),Z2287,Z2287⟩,⟨(R u121 Z2973 121),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4522 u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5748 u103 103),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R Z2506 u128 128),Z6926,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7806,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z1008 68),Z4720,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),Z5958,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2706,(R (R Z7117 u64 64) u128 128),Z2706,Z2706⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1116 86),(R (R Z4790 u14 14) u78 78),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1964,Z6074,Z1964,Z1964⟩,⟨(R (R u53 Z2736 53) u61 61),Z7177,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z218 65),Z3840,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1270 121),(R (R Z4893 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,(R Z6386 u46 46),Z2198,Z2198⟩,⟨Z2904,(R (R Z7369 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R Z490 u106 106),Z4190,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1429 91),(R Z5659 u103 103),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2345,(R Z6728 u47 47),Z2345,Z2345⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7659 u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4584 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1744,(R Z5782 u106 106),Z1744,Z1744⟩,⟨Z2607,(R (R Z6970 u64 64) u128 128),Z2607,Z2607⟩,⟨Z3375,(R (R Z7842 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3718,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1137,(R (R Z4845 u14 14) u78 78),Z1137,Z1137⟩,⟨(R Z2001 u47 47),Z6145,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2754 53),(R Z7198 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z310,Z3879,Z310,Z310⟩,⟨Z1317,(R Z5262 u103 103),Z1317,Z1317⟩,⟨Z2235,Z6470,Z2235,Z2235⟩,⟨(R u57 Z2928 57),Z7421,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4270 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u29 Z1472 29) u61 61),Z5698,(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨Z2439,(R (R Z6855 u64 64) u128 128),Z2439,Z2439⟩,⟨Z3098,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z914,Z4632,Z914,Z914⟩,⟨(R Z1814 u103 103),Z5808,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2661,(R (R Z7021 u64 64) u128 128),Z2661,Z2661⟩,Z3462⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3758,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1175,(R (R (R Z4861 u14 14) u78 78) u106 106),Z1175,Z1175⟩,⟨Z2070,(R Z6218 u46 46),Z2070,Z2070⟩,⟨Z2806,(R Z7261 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4004 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1370 91),Z5288,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2258,Z6577,Z2258,Z2258⟩,⟨(R u121 Z2945 121),Z7461,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z595,Z4478,Z595,Z595⟩,⟨(R u91 Z1597 91),(R Z5726 u103 103),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2485,Z6908,Z2485,Z2485⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7787 u46 46),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z978 4),Z4686,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),Z5847,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2692,Z7071,Z2692,Z2692⟩,Z3542⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3799,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1215,(R (R Z4877 u14 14) u78 78),Z1215,Z1215⟩,⟨(R u57 Z2102 57),Z6298,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2847 117),Z7299,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4032 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1391 91),Z5362,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2292 u106 106),(R Z6674 u46 46),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2979 121),(R (R Z7500 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4540 u103 103),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5755 u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6931 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3258 u128 128),(R (R Z7811 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z4768 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1905 117),Z5974,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2713,(R (R Z7127 u64 64) u128 128),Z2713,Z2713⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1121 86),(R (R Z4794 u14 14) u78 78),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1968,(R Z6090 u47 47),Z1968,Z1968⟩,⟨(R u117 Z2740 117),Z7183,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3860,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1288,(R (R Z4897 u14 14) u78 78),Z1288,Z1288⟩,⟨(R Z2215 u47 47),Z6406,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z2909 u128 128),(R (R Z7387 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u15 Z500 15),Z4226,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u96 Z1433 96),(R Z5669 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2377,Z6740,Z2377,Z2377⟩,⟨Z3052,(R (R Z7681 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z849 65),Z4602,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u106 106),(R Z5786 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2611,(R Z6989 u47 47),Z2611,Z2611⟩,⟨Z3412,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3725,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1153,(R (R (R (R Z4849 u14 14) u78 78) u103 103) u106 106),Z1153,Z1153⟩,⟨Z2032,(R Z6158 u47 47),Z2032,Z2032⟩,⟨(R u53 Z2759 53),Z7205,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3883,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1328,(R Z5267 u103 103),Z1328,Z1328⟩,⟨Z2239,(R (R Z6490 u64 64) u128 128),Z2239,Z2239⟩,⟨(R u121 Z2932 121),(R (R Z7433 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4286,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5703,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R (R Z6882 u47 47) u64 64) u128 128),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3102,(R (R Z7747 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R Z941 u27 27),Z4643,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1818,Z5816,Z1818,Z1818⟩,⟨Z2666,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2666,Z2666⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3762,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1179,(R (R (R Z4865 u14 14) u78 78) u106 106),Z1179,Z1179⟩,⟨Z2076,Z6234,Z2076,Z2076⟩,⟨(R u53 Z2810 53),(R (R Z7271 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4009 u14 14) u78 78) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1375 91),Z5295,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2267,(R (R Z6626 u64 64) u128 128),Z2267,Z2267⟩,⟨(R u57 Z2949 57),Z7468,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),Z4490,(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R u96 Z1637 96),(R Z5730 u103 103),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2493,(R Z6913 u46 46),Z2493,Z2493⟩,⟨(R Z3206 u128 128),(R Z7794 u47 47),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u4 Z986 4),Z4698,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),Z5856,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2697,(R (R Z7081 u64 64) u128 128),Z2697,Z2697⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3808,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R Z4881 u14 14) u78 78),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u121 Z2126 121),Z6330,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2878,(R Z7304 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4036 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1409,(R Z5380 u106 106),Z1409,Z1409⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z6690 u46 46) u47 47),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨(R u57 Z3000 57),(R (R Z7538 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4560 u106 106),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u65 Z1692 65),(R Z5759 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6938,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3317,(R (R Z7817 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R (R Z4775 u14 14) u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1924,Z5998,Z1924,Z1924⟩,⟨Z2717,(R (R Z7144 u64 64) u128 128),Z2717,Z2717⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32742 ok32742)
