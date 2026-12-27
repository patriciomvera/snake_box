import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s30847 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 11275624488) (lf 90119) (lf 90119)) (node (lf 33538124898341) (lf 1062972118612672548) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412361) (lf 828755800662409258) (lf 53331750412361) (lf 53331750412361)) (lf 1080995317913796814)) (node (node (lf 756683911430455428) (lf 1008922875703066708) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 133052920774802) (lf 8560145008904202862600) (lf 133052920774802) (lf 133052920774802)) (node (lf 14564368585) (lf 846766895268331556) (lf 14564368585) (lf 14564368585)) (lf 66528306077753)) (node (node (lf 87970662154376) (lf 113261241024556) (lf 87970662154376) (lf 87970662154376)) (node (lf 1126004373065187498) (lf 6936804511016068513804) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1892581) (lf 1044928579018293290) (lf 1892581) (lf 1892581)) (lf 3162371)) (node (node (lf 303139) (lf 8265006128515753967656) (lf 303139) (lf 303139)) (node (lf 98531217785703672605851654) (lf 6567779561946705330196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789388457) (lf 127556100358206) (lf 132506789388457) (lf 132506789388457)) (lf 3424597))) (node (node (node (lf 7158066364012550996100) (lf 13825064995) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059301) (lf 5239505895649074839560) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728707) (lf 882808891795603516) (lf 1728707) (lf 1728707)) (lf 132507124990184)) (node (node (lf 13624500363) (lf 109960827043856) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864341) (lf 6051198665889813790732) (lf 64325255864341) (lf 64325255864341)) (node (lf 1007643) (lf 134151425392676) (lf 1007643) (lf 1007643)) (lf 9187586568371679461560)) (node (node (lf 14228299922) (lf 109964048269376) (lf 14228299922) (lf 14228299922)) (node (lf 1564735) (lf 8781532961585907662860) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 103366038880306) (lf 7047258181) (lf 7047258181)) (lf 3490073)) (node (node (lf 1026913085091496068) (lf 1135012667535654964) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729796874249) (lf 93468420816916) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 15972810832) (lf 16040960235) (lf 16040960235)) (lf 3539297))) (node (node (node (lf 13221601413) (lf 16912449571) (lf 13221601413) (lf 13221601413)) (node (lf 352295) (lf 765699906710355976) (lf 352295) (lf 352295)) (node (lf 9003002018649834406036) (lf 1071986464424575084) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727597867093)) (node (node (lf 43432789811215) (lf 8855337954478412857360) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639541) (lf 10738565132) (lf 8120639541) (lf 8120639541)) (node (lf 1810525) (lf 104464745218086) (lf 1810525) (lf 1810525)) (lf 2056427)) (node (node (lf 10671579283) (lf 123159127523406) (lf 10671579283) (lf 10671579283)) (node (lf 1581121) (lf 6272631653468280750094) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 107764488110136) (lf 15369543845) (lf 15369543845)) (lf 3359031)) (node (node (lf 7046766631) (lf 8265069196502723313736) (lf 7046766631) (lf 7046766631)) (node (lf 15772278987) (lf 103364025614356) (lf 15772278987) (lf 15772278987)) (lf 8389500973) (lf 3375481))) (node (node (node (lf 11208417415) (lf 1144008874291871788) (lf 11208417415) (lf 11208417415)) (node (lf 925741) (lf 7010510420318724866056) (lf 925741) (lf 925741)) (node (lf 2023623) (lf 8707628904894762926116) (lf 2023623) (lf 2023623)) (lf 1117027414004498644)) (node (node (lf 1187857) (lf 138549069316126) (lf 1187857) (lf 1187857)) (node (lf 16644571321) (lf 8560036924712169029644) (lf 16644571321) (lf 16644571321)) (node (lf 1827023) (lf 97867943788586) (lf 1827023) (lf 1827023)) (lf 1139548161054703804)) (node (node (lf 105014031999119) (lf 139654083887216) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630403) (lf 104463134605326) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 107764756545596) (lf 66528037642313) (lf 66528037642313)) (lf 3342661)) (node (node (lf 128105521160357) (lf 950362884863918092) (lf 128105521160357) (lf 128105521160357)) (node (lf 100948774286038799349235726) (lf 801730904363253796) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 69826572574827) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 11543273516) (lf 1138821) (lf 1138821)) (node (lf 59927477723179) (lf 14966669354) (lf 59927477723179) (lf 59927477723179)) (node (lf 6510223433) (lf 1062942981286101034) (lf 6510223433) (lf 6510223433)) (lf 1974385)) (node (node (lf 900812294115631238) (lf 1080987068958376032) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 64325255864371) (lf 107761266884616) (lf 64325255864371) (lf 64325255864371)) (node (lf 16711885001) (lf 103365099356196) (lf 16711885001) (lf 16711885001)) (lf 113643491687329514818043960)) (node (node (lf 10403094675) (lf 136350985551916) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372394033306) (lf 8707691942095406694412) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1876131) (lf 127554758180906) (lf 1876131) (lf 1876131)) (lf 3547567)) (node (node (lf 1368227) (lf 1008900880973856812) (lf 1368227) (lf 1368227)) (node (lf 15503843527) (lf 8560027921910960783380) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803273) (lf 134153170223166) (lf 136905372803273) (lf 136905372803273)) (lf 3359063))) (node (node (node (lf 4630585349) (lf 14227767363) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884139) (lf 6567671468958578475016) (lf 130304812884139) (lf 130304812884139)) (node (lf 64327135043605) (lf 12617777212) (lf 64327135043605) (lf 64327135043605)) (lf 7852679219)) (node (node (lf 3020005381) (lf 131951059927056) (lf 3020005381) (lf 3020005381)) (node (lf 64324987297813) (lf 6936642381429482881036) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810635) (lf 6789203551122010554406) (lf 1810635) (lf 1810635)) (lf 8523849851)) (node (node (lf 10671546515) (lf 131954281152576) (lf 10671546515) (lf 10671546515)) (node (lf 4362592287) (lf 8707908114877520871436) (lf 4362592287) (lf 4362592287)) (node (lf 7315693605) (lf 1044932977064804402) (lf 7315693605) (lf 7315693605)) (lf 3440927)) (node (node (lf 319495) (lf 7822320312737077985344) (lf 319495) (lf 319495)) (node (lf 110514274869385) (lf 9002812830075578630164) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846282987) (lf 130857453863016) (lf 16846282987) (lf 16846282987)) (lf 3178857))) (node (node (node (lf 7231862348606289805445) (lf 17046986878) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 516135) (lf 87970057682952) (lf 516135) (lf 516135)) (node (lf 974937) (lf 6272640672762163413028) (lf 974937) (lf 974937)) (lf 68727329300533)) (node (node (lf 113809185431691) (lf 8855446040869469945872) (lf 113809185431691) (lf 113809185431691)) (node (lf 466985) (lf 6789140486433576091660) (lf 466985) (lf 466985)) (node (lf 761941) (lf 11140726822) (lf 761941) (lf 761941)) (lf 14020088513050675216444)) (node (node (lf 1269899) (lf 139651802185806) (lf 1269899) (lf 1269899)) (node (lf 106115691421857) (lf 91268994875406) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047274535) (lf 12348686392) (lf 7047274535) (lf 7047274535)) (lf 3277117)) (node (node (lf 7046766629) (lf 8265096221399022469198) (lf 7046766629) (lf 7046766629)) (node (lf 5436383245) (lf 9002893894868871446548) (lf 5436383245) (lf 5436383245)) (lf 139104127639725) (lf 3506553))) (node (node (node (lf 1140924423) (lf 136352529055796) (lf 1140924423) (lf 1140924423)) (node (lf 532497) (lf 7231889363602151653384) (lf 532497) (lf 532497)) (node (lf 1777753) (lf 6936777502612443775012) (lf 1777753) (lf 1777753)) (lf 8523817079)) (node (node (lf 1140957193) (lf 105564391079976) (lf 1140957193) (lf 1140957193)) (node (lf 12819341491) (lf 6936741460621285212172) (lf 12819341491) (lf 12819341491)) (node (lf 12986944728738600517712) (lf 101166478721066) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1139544861982818492)) (node (node (lf 8191210140627843072142) (lf 7822284265248361283614) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 6778593349) (lf 129751902421006) (lf 6778593349) (lf 6778593349)) (node (lf 108807456308923179341512744) (lf 12617121852) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424585)) (node (node (lf 1044936279962468516) (lf 1062972117002059788) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 113813078204559) (lf 1062939682751217700) (lf 113813078204559) (lf 113813078204559)) (lf 8523735147) (lf 10939924496)))) (node (node (node (node (lf 1138823) (lf 548916) (lf 1138823) (lf 1138823)) (node (lf 7315234853) (lf 14966784056) (lf 7315234853) (lf 7315234853)) (node (lf 6510223377) (lf 846774597218435122) (lf 6510223377) (lf 6510223377)) (lf 62129722695761)) (node (node (lf 2885787659) (lf 1135043458626453624) (lf 2885787659) (lf 2885787659)) (node (lf 29140480991253) (lf 127552476479496) (lf 29140480991253) (lf 29140480991253)) (node (lf 1007709) (lf 1044925280483409956) (lf 1007709) (lf 1007709)) (lf 136905775554745)) (node (node (lf 7748434236364146507923) (lf 13422362676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311917) (lf 7231970430594467725324) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990891) (lf 130853293113386) (lf 1990891) (lf 1990891)) (lf 3244301)) (node (node (lf 88253503491431971867082756) (lf 7600959372857044434988) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259987013) (lf 6789149498030877360148) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063176) (lf 129755526299716) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 16107044899) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 76974940848136) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704738771141) (lf 13154648132) (lf 134704738771141) (lf 134704738771141)) (lf 16577880243)) (node (node (lf 774698310208405636) (lf 711647909451644944) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1396149973103820838) (lf 738678309214519308) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 2056415) (lf 7231952430489609371686) (lf 2056415) (lf 2056415)) (lf 17114833147)) (node (node (lf 153935386148872) (lf 113263120072776) (lf 153935386148872) (lf 153935386148872)) (node (lf 1040447) (lf 130851279847436) (lf 1040447) (lf 1040447)) (node (lf 16443580645) (lf 129754318340146) (lf 16443580645) (lf 16443580645)) (lf 3195173)) (node (node (lf 1035920284480454790) (lf 8855365002464456196160) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107668906121) (lf 8707691946493453205524) (lf 128107668906121) (lf 128107668906121)) (lf 15772246187) (lf 3178861))) (node (node (node (lf 4764803079) (lf 1144021518340046878) (lf 4764803079) (lf 4764803079)) (node (lf 909327) (lf 10738532360) (lf 909327) (lf 909327)) (node (lf 1827033) (lf 9002758795676143108132) (lf 1827033) (lf 1827033)) (lf 139104664576213)) (node (node (lf 113810124955787) (lf 10603626526) (lf 113810124955787) (lf 113810124955787)) (node (lf 66524816023605) (lf 8560027917512914272268) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980386013) (lf 129753513033766) (lf 16980386013) (lf 16980386013)) (lf 139105067245805)) (node (node (lf 1288081174635470862) (lf 138552693194836) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 106115624304824) (lf 828740402130911246) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257863) (lf 130854232637496) (lf 15638257863) (lf 15638257863)) (lf 3440961)) (node (node (lf 7046766601) (lf 9298167936022699835476) (lf 7046766601) (lf 7046766601)) (node (lf 12249124504285802479628) (lf 9932767252) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 139104127590573) (lf 3375485))) (node (node (node (lf 4899282953) (lf 1080971125838446656) (lf 4899282953) (lf 4899282953)) (node (lf 4362444817) (lf 8560117987306438590472) (lf 4362444817) (lf 4362444817)) (node (lf 729173) (lf 6936804524210208047140) (lf 729173) (lf 729173)) (lf 1040503)) (node (node (lf 79724190736521) (lf 123156577386536) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685041819) (lf 8781415867995595816972) (lf 12685041819) (lf 12685041819)) (node (lf 123709890961569) (lf 8707709972986590625834) (lf 123709890961569) (lf 123709890961569)) (lf 14093884496544365527102)) (node (node (lf 123708011454623) (lf 8855337962174994251806) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853765) (lf 765699907515662356) (lf 117111478853765) (lf 117111478853765)) (node (lf 136905372803303) (lf 129754989428796) (lf 136905372803303) (lf 136905372803303)) (lf 3457357)) (node (node (lf 11611234443) (lf 122605076611086) (lf 11611234443) (lf 11611234443)) (node (lf 999912930287337614) (lf 828753601639153702) (lf 999912930287337614) (lf 999912930287337614)) (lf 132507192090831) (lf 878307490117713936)))) (node (node (node (node (lf 1335435) (lf 13087801408) (lf 1335435) (lf 1335435)) (node (lf 33538124849165) (lf 12751364158) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192721) (lf 846777895753318456) (lf 62128917192721) (lf 62128917192721)) (lf 13577312605488510992464)) (node (node (lf 13624254603) (lf 92368640737296) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286613) (lf 720654015100207116) (lf 33538930286613) (lf 33538930286613)) (node (lf 1007699) (lf 127554355527716) (lf 1007699) (lf 1007699)) (lf 136904835801273)) (node (node (lf 5704687637) (lf 16107044916) (lf 5704687637) (lf 5704687637)) (node (lf 16980123837) (lf 103363488743436) (lf 16980123837) (lf 16980123837)) (node (lf 1990819) (lf 9002839868166017318962) (lf 1990819) (lf 1990819)) (lf 3375385)) (node (node (lf 125905692598437) (lf 8265096202707324796972) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874309) (lf 6789167512429386874900) (lf 57729796874309) (lf 57729796874309)) (node (lf 9150666052579047833768) (lf 1071984262045827152) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3440993))) (node (node (node (lf 11074084997) (lf 16643981347) (lf 11074084997) (lf 11074084997)) (node (lf 1062944631225090188) (lf 6051198663690790535176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134705007206549) (lf 1062977066146562152) (lf 134705007206549) (lf 134705007206549)) (lf 68727597867123)) (node (node (lf 94567463469188) (lf 7084306408210998558736) (lf 94567463469188) (lf 94567463469188)) (node (lf 1515577) (lf 846764700271607820) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 9002839861568947552294) (lf 2056395) (lf 2056395)) (lf 17114816755)) (node (node (lf 153937533927432) (lf 136352864600136) (lf 153937533927432) (lf 153937533927432)) (node (lf 17114341567) (lf 765699907113009166) (lf 17114341567) (lf 17114341567)) (node (lf 15906676933) (lf 9002857885863061717048) (lf 15906676933) (lf 15906676933)) (lf 3326245)) (node (node (lf 2751782949) (lf 9298113881832055013440) (lf 2751782949) (lf 2751782949)) (node (lf 1044953874296258696) (lf 7231970434992514236436) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 7584194661) (lf 3441009))) (node (node (node (lf 13355786375) (lf 1008913530189774888) (lf 13355786375) (lf 13355786375)) (node (lf 7449403407) (lf 8707601867903835865096) (lf 7449403407) (lf 7449403407)) (node (lf 1728711) (lf 6936741473815424745508) (lf 1728711) (lf 1728711)) (lf 139104664461525)) (node (node (lf 927820697673220230) (lf 116558836432926) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8120705081) (lf 6272640659568023879692) (lf 8120705081) (lf 8120705081)) (node (lf 778319) (lf 6789203553321033809962) (lf 778319) (lf 778319)) (lf 139104664527037)) (node (node (lf 88521357582479) (lf 138553498501216) (lf 88521357582479) (lf 88521357582479)) (node (lf 565315) (lf 103363622961166) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 104466221613116) (lf 16040911015) (lf 16040911015)) (lf 3178821)) (node (node (lf 101716168335497) (lf 1004392886252634124) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523106831) (lf 129752305074196) (lf 44535523106831) (lf 44535523106831)) (lf 1135039063399415980) (lf 3506557))) (node (node (node (lf 92918464454789) (lf 954873085252239432) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583834129) (lf 8560136001704948105224) (lf 7583834129) (lf 7583834129)) (node (lf 8120901705) (lf 8781478931584518651940) (lf 8120901705) (lf 8120901705)) (lf 17114783987)) (node (node (lf 720655664502898824) (lf 139649252048936) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12819259547) (lf 8560090967907697573900) (lf 12819259547) (lf 12819259547)) (node (lf 123709958095008) (lf 104465013653546) (lf 123709958095008) (lf 123709958095008)) (lf 1148555360443547838)) (node (node (lf 123158188531870) (lf 864783491727261736) (lf 123158188531870) (lf 123158188531870)) (node (lf 1026930679425286276) (lf 1044923084413141012) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835915945) (lf 8560172060188781084734) (lf 136904835915945) (lf 136904835915945)) (lf 3457359)) (node (node (lf 3020251173) (lf 1826976) (lf 3020251173) (lf 3020251173)) (node (lf 5436465225) (lf 1044926383753330726) (lf 5436465225) (lf 5436465225)) (lf 140203773485263) (lf 1116999919636250640))))) (node (node (node (node (node (lf 155659) (lf 13087604776) (lf 155659) (lf 155659)) (node (lf 24741897609229) (lf 14966620196) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523123217) (lf 846770199171924010) (lf 44535523123217) (lf 44535523123217)) (lf 1144046262788374734)) (node (node (lf 900799099506311300) (lf 1117009268907638868) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33538930286643) (lf 104462731952136) (lf 33538930286643) (lf 33538930286643)) (node (lf 16711885013) (lf 8560136017098110894116) (lf 16711885013) (lf 16711885013)) (lf 13872496543863466164312)) (node (node (lf 1812111379) (lf 116559775957036) (lf 1812111379) (lf 1812111379)) (node (lf 1126004373065187482) (lf 7231952416195958210572) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1925349) (lf 11409162282) (lf 1925349) (lf 1925349)) (lf 3195139)) (node (node (lf 319523) (lf 9150449844055423057960) (lf 319523) (lf 319523)) (node (lf 13893181639) (lf 6789140490831622602772) (lf 13893181639) (lf 13893181639)) (node (lf 136904835899593) (lf 9003074061943710777406) (lf 136904835899593) (lf 136904835899593)) (lf 3473749))) (node (node (node (lf 872488965) (lf 13826023502) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 720652915320127496) (lf 95119232770189) (lf 95119232770189)) (node (lf 1990867) (lf 1044938478381236284) (lf 1990867) (lf 1990867)) (lf 16175186156)) (node (node (lf 7453250302387237781643) (lf 113259361976336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538661720085) (lf 6272559594774731063308) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608356753915930) (lf 6936741474914936373286) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1121531562716496056)) (node (node (lf 116558232961156) (lf 113262583201856) (lf 116558232961156) (lf 116558232961156)) (node (lf 532543) (lf 107761535320076) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 8707718984583891894322) (lf 7047258149) (lf 7047258149)) (lf 3522841)) (node (node (lf 1026915284114751620) (lf 1144019866924613684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485877828) (lf 6789203541226405904404) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846266603) (lf 16375513168) (lf 16846266603) (lf 16846266603)) (lf 3162467))) (node (node (node (lf 11074183301) (lf 16912769148) (lf 11074183301) (lf 11074183301)) (node (lf 516139) (lf 801728703729385480) (lf 516139) (lf 516139)) (node (lf 9002984002601856041108) (lf 15839002732) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727597867061)) (node (node (lf 5301739535) (lf 8265069165716397735952) (lf 5301739535) (lf 5301739535)) (node (lf 4362543145) (lf 6125057699778824273932) (lf 4362543145) (lf 4362543145)) (node (lf 6510321749) (lf 8560172046994641551398) (lf 6510321749) (lf 6510321749)) (lf 2072701)) (node (node (lf 10671579275) (lf 131955220676686) (lf 10671579275) (lf 10671579275)) (node (lf 4362575929) (lf 6789140487533087719438) (lf 4362575929) (lf 4362575929)) (node (lf 1892455) (lf 1044936275599687736) (lf 1892455) (lf 1892455)) (lf 3424567)) (node (node (lf 57727112241161) (lf 9298086864632337252424) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893197963) (lf 8707718968091217477652) (lf 13893197963) (lf 13893197963)) (lf 110016824881924623630630956) (lf 3408249))) (node (node (node (lf 13356032135) (lf 116561319460916) (lf 13356032135) (lf 13356032135)) (node (lf 532521) (lf 8560036922513145774088) (lf 532521) (lf 532521)) (node (lf 1630359) (lf 9002776810074652622884) (lf 1630359) (lf 1630359)) (lf 1135041812513980628)) (node (node (lf 1140973581) (lf 139648580960286) (lf 1140973581) (lf 1140973581)) (node (lf 16644513960) (lf 91268860657676) (lf 16644513960) (lf 16644513960)) (node (lf 2089183) (lf 8560118005998136262698) (lf 2089183) (lf 2089183)) (lf 1139548161054572732)) (node (node (lf 8191075032088930599054) (lf 138555109113976) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663171) (lf 1071934784022380558) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 1044938474622943292) (lf 66528037642281) (lf 66528037642281)) (lf 3293511)) (node (node (lf 128104447385737) (lf 1004406080392364044) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929465358) (lf 828752502127525924) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 69826572574799) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 13087637548) (lf 1204357) (lf 1204357)) (node (lf 59926403964941) (lf 1062972119552196658) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583965257) (lf 1098971778305130538) (lf 7583965257) (lf 7583965257)) (lf 7584211053)) (node (node (lf 900812294115631236) (lf 1144037463741677664) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 33538661834789) (lf 1071931485487497224) (lf 33538661834789) (lf 33538661834789)) (node (lf 1117015867454554312) (lf 104464611000356) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 13872496543862660726840)) (node (node (lf 12013707411) (lf 138550008840236) (lf 12013707411) (lf 12013707411)) (node (lf 1548349) (lf 9002839847275296391180) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 9003074050948594499626) (lf 1925351) (lf 1925351)) (lf 3211529)) (node (node (lf 1400995) (lf 1116987273641361452) (lf 1400995) (lf 1400995)) (node (lf 13893165191) (lf 8707601874500905631764) (lf 13893165191) (lf 13893165191)) (node (lf 136905372803241) (lf 1071964470836330564) (lf 136905372803241) (lf 136905372803241)) (lf 3424599))) (node (node (node (lf 2483134469) (lf 14228676692) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 6789032397843495747592) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400632900) (lf 12751994942) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577896691)) (node (node (lf 9887652990688889487364) (lf 136349106503696) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228325427) (lf 8707529812508821061644) (lf 4228325427) (lf 4228325427)) (node (lf 2056413) (lf 8560090982201348735014) (lf 2056413) (lf 2056413)) (lf 8389615723)) (node (node (lf 10671546503) (lf 136352327729216) (lf 10671546503) (lf 10671546503)) (node (lf 8523358271) (lf 127552744914956) (lf 8523358271) (lf 8523358271)) (node (lf 7852564517) (lf 11946033202) (lf 7852564517) (lf 7852564517)) (lf 3473695)) (node (node (lf 127004935774343) (lf 8855337980866691924032) (lf 127004935774343) (lf 127004935774343)) (node (lf 128106595147913) (lf 97866467393556) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 134155988795496) (lf 16040943819) (lf 16040943819)) (lf 3211625))) (node (node (node (lf 1105927) (lf 17047249022) (lf 1105927) (lf 1105927)) (node (lf 319503) (lf 1044923083607834632) (lf 319503) (lf 319503)) (node (lf 974919) (lf 6789149506826970382372) (lf 974919) (lf 974919)) (lf 68727329169461)) (node (node (lf 87420906365063) (lf 9298275985030361579536) (lf 87420906365063) (lf 87420906365063)) (node (lf 8120639529) (lf 6936714439023520940044) (lf 8120639529) (lf 8120639529)) (node (lf 8389369941) (lf 9003056034351061729318) (lf 8389369941) (lf 8389369941)) (lf 14020088513050138345532)) (node (node (lf 1302559) (lf 123159530176596) (lf 1302559) (lf 1302559)) (node (lf 106115691389089) (lf 6936741461720796839950) (lf 106115691389089) (lf 106115691389089)) (node (lf 7449927751) (lf 127555697705016) (lf 7449927751) (lf 7449927751)) (lf 3350935)) (node (node (lf 57727112224777) (lf 9298113889528636407886) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315529741) (lf 107762072190996) (lf 7315529741) (lf 7315529741)) (lf 139104396091621) (lf 3539321))) (node (node (node (lf 1140924421) (lf 138551552344116) (lf 1140924421) (lf 1140924421)) (node (lf 925761) (lf 765686708812726280) (lf 925761) (lf 925761)) (node (lf 6510288981) (lf 8707664933691781955620) (lf 6510288981) (lf 6510288981)) (lf 991351)) (node (node (lf 44531361882121) (lf 109962437656616) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819341483) (lf 7010528436916257636364) (lf 12819341483) (lf 12819341483)) (node (lf 12986944728738600517712) (lf 7231970447087142141994) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2089087)) (node (node (lf 8191210140077751713934) (lf 8855301933377975222302) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 6778691653) (lf 130851414065166) (lf 6778691653) (lf 6778691653)) (node (lf 108807751456828358694338600) (lf 8781695117560772362300) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3457353)) (node (node (lf 1044928033423917192) (lf 14161117196) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131405532717199) (lf 1098968479770247204) (lf 131405532717199) (lf 131405532717199)) (lf 8523735143) (lf 13087408144)))) (node (node (node (node (lf 1204359) (lf 1597492) (lf 1204359) (lf 1204359)) (node (lf 4094009357) (lf 12617146428) (lf 4094009357) (lf 4094009357)) (node (lf 7583965201) (lf 1044932980823097394) (lf 7583965201) (lf 7583965201)) (lf 7584194665)) (node (node (lf 9597722763) (lf 1144050657881211000) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412517) (lf 129751499767816) (lf 64324987412517) (lf 64324987412517)) (node (lf 761883) (lf 1071946878650286116) (lf 761883) (lf 761883)) (lf 136905641238745)) (node (node (lf 1220629) (lf 13825065012) (lf 1220629) (lf 1220629)) (node (lf 68723570810925) (lf 8560136003903971360780) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925315) (lf 134151828045866) (lf 1925315) (lf 1925315)) (lf 3293453)) (node (node (lf 88255274378863047984037892) (lf 8265042159511796252716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 8707610881700160389140) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150666052579048063144) (lf 130855037943876) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 16107462768) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884109) (lf 720654014831771656) (lf 130304812884109) (lf 130304812884109)) (node (lf 134704738771093) (lf 127554087092304) (lf 134704738771093) (lf 134704738771093)) (lf 16846315699)) (node (node (lf 79174300680324) (lf 8855148803294062952464) (lf 79174300680324) (lf 79174300680324)) (node (lf 1396180759832100914) (lf 747685508469276684) (lf 1396180759832100914) (lf 1396180759832100914)) (node (lf 1826971) (lf 828753596270444582) (lf 1826971) (lf 1826971)) (lf 16980599027)) (node (node (lf 153937533632520) (lf 116561655005256) (lf 153937533632520) (lf 153937533632520)) (node (lf 8523341855) (lf 134149814779916) (lf 8523341855) (lf 8523341855)) (node (lf 15638241477) (lf 130853829984306) (lf 15638241477) (lf 15638241477)) (lf 3227941)) (node (node (lf 1035920284480454790) (lf 9298086860234290741312) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1044953874296258756) (lf 9002839851673342902292) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 9224444023324234301610) (lf 3260781))) (node (node (node (lf 4764852231) (lf 92369915904040) (lf 4764852231) (lf 4764852231)) (node (lf 2886000655) (lf 6125057697579801018376) (lf 2886000655) (lf 2886000655)) (node (lf 1777863) (lf 91270471270436) (lf 1777863) (lf 1777863)) (lf 139104933028069)) (node (node (lf 113810124955783) (lf 105563719991326) (lf 113810124955783) (lf 113810124955783)) (node (lf 8120639541) (lf 8707601870102859120652) (lf 8120639541) (lf 8120639541)) (node (lf 16980353237) (lf 9003083055948826001446) (lf 16980353237) (lf 16980353237)) (lf 139105067245757)) (node (node (lf 10551960982613777399822) (lf 139652204838996) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115624304800) (lf 8560117990604973473806) (lf 106115624304800) (lf 106115624304800)) (node (lf 15638257831) (lf 134152767569976) (lf 15638257831) (lf 15638257831)) (lf 3506497)) (node (node (lf 101716168335525) (lf 116009215295500) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249124504285399777292) (lf 9003056024455457079316) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 1135039063399416036) (lf 3391869))) (node (node (node (lf 79791760605864921497911300) (lf 1135014321366990912) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7583834157) (lf 101164197019656) (lf 7583834157) (lf 7583834157)) (node (lf 6510288969) (lf 7010591500505180471332) (lf 6510288969) (lf 6510288969)) (lf 16712130803)) (node (node (lf 88520417992845) (lf 131952670539816) (lf 88520417992845) (lf 88520417992845)) (node (lf 16845873331) (lf 9002776796880513089548) (lf 16845873331) (lf 16845873331)) (node (lf 123709958095064) (lf 8781496949281563050026) (lf 123709958095064) (lf 123709958095064)) (lf 14093884494345342271550)) (node (node (lf 123708011454609) (lf 9298059819944828796958) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182341) (lf 801728704534691860) (lf 125908377182341) (lf 125908377182341)) (node (lf 132506789404873) (lf 130854501072956) (lf 132506789404873) (lf 132506789404873)) (lf 3359055)) (node (node (lf 15772000427) (lf 116011094507580) (lf 15772000427) (lf 15772000427)) (node (lf 1071978770998050958) (lf 846768000148668454) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 140203907735783) (lf 900827137522073616)))) (node (node (node (node (lf 1597579) (lf 13422362659) (lf 1597579) (lf 1597579)) (node (lf 59927477723173) (lf 1728592) (lf 59927477723173) (lf 59927477723173)) (node (lf 696403) (lf 1044936279357980728) (lf 696403) (lf 696403)) (lf 132507192107241)) (node (node (lf 11476787339) (lf 94567664025616) (lf 11476787339) (lf 11476787339)) (node (lf 64325524332597) (lf 6789041407241773760524) (lf 64325524332597) (lf 64325524332597)) (node (lf 679963) (lf 9003074047650059616292) (lf 679963) (lf 679963)) (lf 1121531563521933528)) (node (node (lf 10182981059645083369476) (lf 16643981364) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16980091053) (lf 8707718963693170966540) (lf 16980091053) (lf 16980091053)) (node (lf 1597603) (lf 101167015591986) (lf 1597603) (lf 1597603)) (lf 3408153)) (node (node (lf 774711505958748292) (lf 954868679756480564) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535120437257) (lf 6936741465019331723284) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150666052578913616040) (lf 15570108496) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3473761))) (node (node (node (lf 13221568645) (lf 16644333688) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877763674252) (lf 81372987424776) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134704470204565) (lf 1071984265401319528) (lf 134704470204565) (lf 134704470204565)) (lf 66528306159701)) (node (node (lf 94567664820356) (lf 1116971880478572560) (lf 94567664820356) (lf 94567664820356)) (node (lf 4362543157) (lf 87970326118412) (lf 4362543157) (lf 4362543157)) (node (lf 1663131) (lf 101166210285606) (lf 1663131) (lf 1663131)) (lf 17114816747)) (node (node (lf 1269787) (lf 138551887888456) (lf 1269787) (lf 1269787)) (node (lf 140200686117023) (lf 87970460336142) (lf 140200686117023) (lf 140200686117023)) (node (lf 15906676901) (lf 103366441533496) (lf 15906676901) (lf 15906676901)) (lf 3211569)) (node (node (lf 57727112241189) (lf 9298167925027583557696) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044953874296242312) (lf 8560136008302017871892) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 8389533805) (lf 3457393))) (node (node (node (lf 10134610055) (lf 1134999476013858856) (lf 10134610055) (lf 10134610055)) (node (lf 368681) (lf 90169080578056) (lf 368681) (lf 368681)) (node (lf 2023635) (lf 7010528450110397169700) (lf 2023635) (lf 2023635)) (lf 9298276040563618513108)) (node (node (lf 927828394321764490) (lf 123155906297886) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8120639529) (lf 6789149493632830849036) (lf 8120639529) (lf 8120639529)) (node (lf 1040479) (lf 8560090984400371990570) (lf 1040479) (lf 1040479)) (lf 139104664395965)) (node (node (lf 105014166282391) (lf 139653010145376) (lf 105014166282391) (lf 105014166282391)) (node (lf 581699) (lf 8707718964792682594318) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 882808886426894396) (lf 16577781927) (lf 16577781927)) (lf 3195205)) (node (node (lf 128105521160359) (lf 950350790235832332) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028331806735) (lf 130851816718356) (lf 61028331806735) (lf 61028331806735)) (lf 1135037413930598572) (lf 3359103))) (node (node (node (lf 110510650499205) (lf 1008916278633300040) (lf 110510650499205) (lf 110510650499205)) (node (lf 11216124835160998084624) (lf 103363220307976) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 729161) (lf 9002839860469435924516) (lf 729161) (lf 729161)) (lf 17114783975)) (node (node (lf 79724123619464) (lf 11543150636) (lf 79724123619464) (lf 79724123619464)) (node (lf 12819194011) (lf 8707664920497642422284) (lf 12819194011) (lf 12819194011)) (node (lf 123709958062240) (lf 882798990822244394) (lf 123709958062240) (lf 123709958062240)) (lf 1148555359906676926)) (node (node (lf 1008911880453079184) (lf 900812289283096616) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1026937276495052932) (lf 1098966279941685268) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608430249) (lf 107764890763326) (lf 128108608430249) (lf 128108608430249)) (lf 3539279)) (node (node (lf 4094009387) (lf 1004396186398179364) (lf 4094009387) (lf 4094009387)) (node (lf 6510223439) (lf 1062940782262845478) (lf 6510223439) (lf 6510223439)) (lf 140203773452495) (lf 10603487262))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 11543085091) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964965) (lf 1062972119015325738) (lf 59926403964965) (lf 59926403964965)) (node (lf 62128917192783) (lf 882798996190953514) (lf 62128917192783) (lf 62128917192783)) (lf 1144046262788341966)) (node (node (lf 7379454313395251101828) (lf 1135023667417153620) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31339638579237) (lf 882780299124572168) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101272265) (lf 8707709969688055742500) (lf 15101272265) (lf 15101272265)) (lf 13872496543863466164280)) (node (node (lf 3422724115) (lf 123156845821996) (lf 3422724115) (lf 3422724115)) (node (lf 1126004373065121946) (lf 828739302619283468) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1990885) (lf 8707908131370195288106) (lf 1990885) (lf 1990885)) (lf 3293443)) (node (node (lf 417827) (lf 9298023796645367906344) (lf 417827) (lf 417827)) (node (lf 15503794375) (lf 6936714443421567451156) (lf 15503794375) (lf 15503794375)) (node (lf 136904835899561) (lf 129755123646526) (lf 136904835899561) (lf 136904835899561)) (lf 3490133))) (node (node (node (lf 1409359877) (lf 14227767331) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125925) (lf 6051162634893771505672) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728659) (lf 1062952876890751036) (lf 1728659) (lf 1728659)) (lf 16175186152)) (node (node (lf 1155085) (lf 116557896908816) (lf 1155085) (lf 1155085)) (node (lf 64325524299813) (lf 6567707499954620760076) (lf 64325524299813) (lf 64325524299813)) (node (lf 1827037) (lf 9002776811174164250662) (lf 1827037) (lf 1827037)) (lf 1121530463204868280)) (node (node (lf 116558232961156) (lf 116561118134336) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362592287) (lf 1071933684510752780) (lf 4362592287) (lf 4362592287)) (node (lf 7852630117) (lf 8560172053591711318066) (lf 7852630117) (lf 7852630117)) (lf 3359007)) (node (node (lf 1368103) (lf 954873077803057204) (lf 1368103) (lf 1368103)) (node (lf 99135164195684672269221896) (lf 6936777493816350752788) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726091) (lf 8781713156148537688168) (lf 15906726091) (lf 15906726091)) (lf 3195235))) (node (node (node (lf 13221666949) (lf 16912449603) (lf 13221666949) (lf 13221666949)) (node (lf 352271) (lf 828750301493657608) (lf 352271) (lf 352271)) (node (lf 9003002017000365523092) (lf 15973220462) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 66528306045013)) (node (node (lf 5301854223) (lf 8855364976076177129488) (lf 5301854223) (lf 5301854223)) (node (lf 532537) (lf 6272631652368769122316) (lf 532537) (lf 532537)) (node (lf 794717) (lf 107763280150566) (lf 794717) (lf 794717)) (lf 68727329366077)) (node (node (lf 1302683) (lf 136353267253326) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702584) (lf 6936714440123032567822) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449944167) (lf 1062950674377605176) (lf 7449944167) (lf 7449944167)) (lf 3506487)) (node (node (lf 3825541157) (lf 8265096218100487585864) (lf 3825541157) (lf 3825541157)) (node (lf 1053955576127045770) (lf 104463537258516) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 139104396091627) (lf 3424633))) (node (node (node (lf 7305658333200028598407) (lf 123156241842228) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 335889) (lf 6936741458422261956616) (lf 335889) (lf 335889)) (node (lf 2023575) (lf 93469494558756) (lf 2023575) (lf 2023575)) (lf 1135043461982748884)) (node (node (lf 1140973577) (lf 94569274638376) (lf 1140973577) (lf 1140973577)) (node (lf 136352328261800) (lf 6567806579146423091212) (lf 136352328261800) (lf 136352328261800)) (node (lf 1826975) (lf 8707691958588081111082) (lf 1826975) (lf 1826975)) (lf 1139548160517701820)) (node (node (lf 8191210140627843104918) (lf 139654620758136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 1098956382189256718) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 1071960072789819452) (lf 66527500509225) (lf 66527500509225)) (lf 3342663)) (node (node (lf 128105521160329) (lf 950363984375562252) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364644900102929432590) (lf 846766900637040676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8523751535) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 426019) (lf 1335429) (lf 1335429)) (node (lf 4094009381) (lf 14966734898) (lf 4094009381) (lf 4094009381)) (node (lf 5436416017) (lf 11409817642) (lf 5436416017) (lf 5436416017)) (lf 7584211049)) (node (node (lf 1138699) (lf 1117024662070427760) (lf 1138699) (lf 1138699)) (node (lf 33538661834773) (lf 9127460872) (lf 33538661834773) (lf 33538661834773)) (node (lf 761939) (lf 8560172045895129923620) (lf 761939) (lf 761939)) (lf 13872496542763149099064)) (node (node (lf 12013723795) (lf 139649520484396) (lf 12013723795) (lf 12013723795)) (node (lf 35738221977645) (lf 101164465455116) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990887) (lf 129753781469226) (lf 1990887) (lf 1990887)) (lf 3293449)) (node (node (lf 1466531) (lf 1135001672419278892) (lf 1466531) (lf 1466531)) (node (lf 8486430125394151096454) (lf 9002749779680795328532) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789159081) (lf 13153992772) (lf 132506789159081) (lf 132506789159081)) (lf 3490135))) (node (node (node (lf 4630618117) (lf 15033720928) (lf 4630618117) (lf 4630618117)) (node (lf 103915460010125) (lf 8707493781512778776584) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762089264516544363790356) (lf 1044942876427747396) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16846332147)) (node (node (lf 95117487743115) (lf 138548129792016) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825623079) (lf 9002677717688710758412) (lf 3825623079) (lf 3825623079)) (node (lf 1810587) (lf 8707664934791293583398) (lf 1810587) (lf 1810587)) (lf 8523833459)) (node (node (lf 86871553228934) (lf 138551351017536) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823350956063) (lf 9003074034455920082956) (lf 69823350956063) (lf 69823350956063)) (node (lf 6778560549) (lf 127555295051826) (lf 6778560549) (lf 6778560549)) (lf 3490079)) (node (node (lf 92370185240710) (lf 9298059838636526469184) (lf 92370185240710) (lf 92370185240710)) (node (lf 128107668906181) (lf 6936804515414115024916) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943787) (lf 134156257230956) (lf 16040943787) (lf 16040943787)) (lf 3309929))) (node (node (node (lf 1006706695) (lf 900827138461597726) (lf 1006706695) (lf 1006706695)) (node (lf 909351) (lf 1062937482117349384) (lf 909351) (lf 909351)) (node (lf 12618104422856315781190) (lf 6936723459416915230756) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 139104933028083)) (node (node (lf 113809185431687) (lf 92369580261406) (lf 113809185431687) (lf 113809185431687)) (node (lf 991289) (lf 7010501415318493364236) (lf 991289) (lf 991289)) (node (lf 1024093) (lf 127554489745446) (lf 1024093) (lf 1024093)) (lf 114852565098911132447113276)) (node (node (lf 1288081172555055118) (lf 131955623329876) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 106115557171361) (lf 93468018163726) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040927463) (lf 9003074058645175894072) (lf 16040927463) (lf 16040927463)) (lf 3375425)) (node (node (lf 3825541129) (lf 8855446074954330406990) (lf 3825541129) (lf 3825541129)) (node (lf 7315431437) (lf 1071938082557263892) (lf 7315431437) (lf 7315431437)) (lf 132507057823917) (lf 3187075))) (node (node (node (lf 2751602697) (lf 139648916504628) (lf 2751602697) (lf 2751602697)) (node (lf 925713) (lf 8560054936911655288840) (lf 925713) (lf 925713)) (node (lf 5973385289) (lf 9002812838871671652388) (lf 5973385289) (lf 5973385289)) (lf 8523800691)) (node (node (lf 5435957261) (lf 113260972589096) (lf 5435957261) (lf 5435957261)) (node (lf 12819341467) (lf 7231889365801174908940) (lf 12819341467) (lf 12819341467)) (node (lf 1585320401457348696) (lf 846770193803214890) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14093884496544902529118)) (node (node (lf 106113677910161) (lf 9150449838557864919070) (lf 106113677910161) (lf 106113677910161)) (node (lf 97926681115941660810297348) (lf 738678309751390228) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205487591464) (lf 127555966140476) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3375437)) (node (node (lf 1044936279962468488) (lf 14966423564) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532684431) (lf 11007164452) (lf 131405532684431) (lf 131405532684431)) (lf 8523735119) (lf 878294295977984016)))) (node (node (node (node (lf 1597575) (lf 12885426211) (lf 1597575) (lf 1597575)) (node (lf 7315365933) (lf 14161510460) (lf 7315365933) (lf 7315365933)) (node (lf 62128917192777) (lf 1098976176351641650) (lf 62128917192777) (lf 62128917192777)) (lf 7584194641)) (node (node (lf 10403029131) (lf 1144052856904466556) (lf 10403029131) (lf 10403029131)) (node (lf 64324987412501) (lf 130851011411976) (lf 64324987412501) (lf 64324987412501)) (node (lf 778315) (lf 1098968476817162276) (lf 778315) (lf 778315)) (lf 136905641238713)) (node (node (lf 5704425491) (lf 14227767348) (lf 5704425491) (lf 5704425491)) (node (lf 1423205656064065580) (lf 8707709956493916209164) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1925283) (lf 6936804531906789441586) (lf 1925283) (lf 1925283)) (lf 3178773)) (node (node (lf 88255274414891845003001860) (lf 8265069181109560524844) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453641) (lf 91269397528596) (lf 44535120453641) (lf 44535120453641)) (node (lf 8855486620552901755048) (lf 134153572876356) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375457))) (node (node (node (lf 9463472261) (lf 16107044931) (lf 9463472261) (lf 9463472261)) (node (lf 846771849111306380) (lf 6936615357632695353352) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134705007206597) (lf 134151156957264) (lf 134705007206597) (lf 134705007206597)) (lf 9224480056519836713138)) (node (node (lf 774698310208405636) (lf 9150296708473952649232) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1396180759429398566) (lf 765699906978791436) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 1728715) (lf 8560118003799113007142) (lf 1728715) (lf 1728715)) (lf 16980599019)) (node (node (lf 153937533927444) (lf 123158724870216) (lf 153937533927444) (lf 153937533927444)) (node (lf 8523341855) (lf 6051198666989325418510) (lf 8523341855) (lf 8523341855)) (node (lf 15638241445) (lf 134152364916786) (lf 15638241445) (lf 15638241445)) (lf 3260709)) (node (node (lf 126455045701766) (lf 8265096213702441074752) (lf 126455045701766) (lf 126455045701766)) (node (lf 972888033719779464) (lf 101165002326036) (lf 972888033719779464) (lf 972888033719779464)) (lf 1941613) (lf 3285391))) (node (node (node (lf 9597689991) (lf 864783498371137576) (lf 9597689991) (lf 9597689991)) (node (lf 7449436199) (lf 6272631650169745866760) (lf 7449436199) (lf 7449436199)) (node (lf 2023641) (lf 6567806592340562624548) (lf 2023641) (lf 2023641)) (lf 139104933028053)) (node (node (lf 711647915559436422) (lf 109961766567966) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362543145) (lf 9002749775282748817420) (lf 4362543145) (lf 4362543145)) (node (lf 138553499295956) (lf 130853024677926) (lf 138553499295956) (lf 138553499295956)) (lf 139105067180221)) (node (node (lf 88521357615247) (lf 131956428636256) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115624272032) (lf 101164599672846) (lf 106115624272032) (lf 106115624272032)) (node (lf 16577847527) (lf 7231979464182001549372) (lf 16577847527) (lf 16577847527)) (lf 3522881)) (node (node (lf 92919941079177) (lf 122606285062156) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249124504285802430476) (lf 127553281785876) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 9298240007368016167084) (lf 3416479))) (node (node (node (lf 92918464454791) (lf 1144021520621748288) (lf 92918464454791) (lf 92918464454791)) (node (lf 7583670289) (lf 7231970428395444469768) (lf 7583670289) (lf 7583670289)) (node (lf 8120967257) (lf 8560118002699601379364) (lf 8120967257) (lf 8120967257)) (lf 17114800375)) (node (node (lf 88520417992841) (lf 136350717116456) (lf 88520417992841) (lf 88520417992841)) (node (lf 12684976283) (lf 93467883945996) (lf 12684976283) (lf 12684976283)) (node (lf 1013431976714764448) (lf 9002857878166480322602) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 115457101795695841518534718)) (node (node (lf 105563922088080) (lf 9298113863140357341214) (lf 105563922088080) (lf 105563922088080)) (node (lf 1026937276696404162) (lf 828750302298963988) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 132506789404841) (lf 134153036005436) (lf 132506789404841) (lf 132506789404841)) (lf 3408207)) (node (node (lf 1053936882281627786) (lf 14161281104) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1071978770998018190) (lf 882796797167697958) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 132507192058063) (lf 1008913528579162128)))) (node (node (node (node (lf 1335443) (lf 13423108168) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 15571083368) (lf 59926403915789) (lf 59926403915789)) (node (lf 679955) (lf 1098979474886524984) (lf 679955) (lf 679955)) (lf 132507124990184)) (node (node (lf 13624270987) (lf 9664102416) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 639588118269378572) (lf 31339638464533) (lf 31339638464533)) (node (lf 1007691) (lf 129753378816036) (lf 1007691) (lf 1007691)) (lf 1121531563521933496)) (node (node (lf 10000416900) (lf 16912449588) (lf 10000416900) (lf 10000416900)) (node (lf 139101174472877) (lf 104463000387596) (lf 139101174472877) (lf 139101174472877)) (node (lf 8929278100447367282850) (lf 8560136024794692288562) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424537)) (node (node (lf 1026915284316102818) (lf 1008911876090232884) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729259970569) (lf 8707628896098669903892) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 1071986461069115472) (lf 7449976939) (lf 7449976939)) (lf 3490145))) (node (node (node (lf 10000375941) (lf 16643981379) (lf 10000375941) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 738678308946083848) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834406084) (lf 1099005863165591656) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727329415221)) (node (node (lf 1171471) (lf 1134986279256490000) (lf 1171471) (lf 1171471)) (node (lf 3825639465) (lf 1044923083876270092) (lf 3825639465) (lf 3825639465)) (node (lf 2056347) (lf 7231970444888118886438) (lf 2056347) (lf 2056347)) (lf 2089211)) (node (node (lf 2080595987) (lf 139651399532616) (lf 2080595987) (lf 2080595987)) (node (lf 17114325151) (lf 1071944681774759950) (lf 17114325151) (lf 17114325151)) (node (lf 16443547845) (lf 104465953177656) (lf 16443547845) (lf 16443547845)) (lf 3244337)) (node (node (lf 3825541159) (lf 9372026958916594040896) (lf 3825541159) (lf 3825541159)) (node (lf 647243) (lf 8707709960891962720276) (lf 647243) (lf 647243)) (lf 68727060930605) (lf 3482023))) (node (node (node (lf 11208351879) (lf 1144006675268616232) (lf 11208351879) (lf 11208351879)) (node (lf 532525) (lf 6272640657369000624136) (lf 532525) (lf 532525)) (node (lf 1827015) (lf 765702101975515172) (lf 1827015) (lf 1827015)) (lf 1135043461982863588)) (node (node (lf 927828394321764486) (lf 131951999451166) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 136902151184553) (lf 6936723446222775697420) (lf 136902151184553) (lf 136902151184553)) (node (lf 778271) (lf 8707664936990316838954) (lf 778271) (lf 778271)) (lf 139104127525053)) (node (node (lf 105014166282383) (lf 136355548954736) (lf 105014166282383) (lf 105014166282383)) (node (lf 614467) (lf 8781505941087655018510) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 8560172059089269456956) (lf 15503777959) (lf 15503777959)) (lf 3260741)) (node (node (lf 128104447402121) (lf 1004393985764278284) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028197523471) (lf 134150351650836) (lf 61028197523471) (lf 61028197523471)) (lf 1135039063399366828) (lf 3383707))) (node (node (node (lf 110512261111941) (lf 1135017070347386952) (lf 110512261111941) (lf 110512261111941)) (node (lf 1466419) (lf 7231979435594699227144) (lf 1466419) (lf 1466419)) (node (lf 991321) (lf 101166076067876) (lf 991321) (lf 991321)) (lf 1144050661371822310)) (node (node (lf 87970662170764) (lf 105564659515436) (lf 87970662170764) (lf 87970662170764)) (node (lf 16845889707) (lf 9002812825677532119052) (lf 16845889707) (lf 16845889707)) (node (lf 843877) (lf 8560172049193664806954) (lf 843877) (lf 843877)) (lf 1148553160883421374)) (node (node (lf 1008911880453079184) (lf 1008898681950601256) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1630279) (lf 10738630676) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 1044939574134571070) (lf 136905372803301) (lf 136905372803301)) (lf 3375445)) (node (node (lf 3020251149) (lf 950362886474530852) (lf 3020251149) (lf 3020251149)) (node (lf 7583965263) (lf 1098969579281874982) (lf 7583965263) (lf 7583965263)) (lf 9372026984762366017742) (lf 10940039198))))) (node (node (node (node (node (lf 1106053) (lf 11544059948) (lf 1106053) (lf 1106053)) (node (lf 33538124898317) (lf 14161362986) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750412305) (lf 1044928582776586282) (lf 53331750412305) (lf 53331750412305)) (lf 1144045712696983758)) (node (node (lf 900812293645844612) (lf 1144030866671910996) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 31339638579221) (lf 8707745983091911983112) (lf 31339638579221) (lf 31339638579221)) (node (lf 16711950553) (lf 9002857874867945439268) (lf 16711950553) (lf 16711950553)) (lf 13872496543863466033208)) (node (node (lf 10134659219) (lf 131952938975276) (lf 10134659219) (lf 10134659219)) (node (lf 1126003272882405530) (lf 8560117989505461846028) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1876163) (lf 9003056036550084984874) (lf 1876163) (lf 1876163)) (lf 3326211)) (node (node (lf 1351843) (lf 9371810772940340330536) (lf 1351843) (lf 1351843)) (node (lf 13490512007) (lf 7231862348601457147924) (lf 13490512007) (lf 13490512007)) (node (lf 128108474212521) (lf 130854635290686) (lf 128108474212521) (lf 128108474212521)) (lf 3539285))) (node (node (node (lf 2483101701) (lf 14228414548) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059277) (lf 6272523563778688778248) (lf 103915460059277) (lf 103915460059277)) (node (lf 1744981) (lf 1098981673909780540) (lf 1744981) (lf 1744981)) (lf 16175169768)) (node (node (lf 3020038157) (lf 123154966773776) (lf 3020038157) (lf 3020038157)) (node (lf 64325524299797) (lf 6789068428839538032652) (lf 64325524299797) (lf 64325524299797)) (node (lf 1810643) (lf 93469628776486) (lf 1810643) (lf 1810643)) (lf 2056315)) (node (node (lf 14228299908) (lf 123158187999296) (lf 14228299908) (lf 14228299908)) (node (lf 8523358271) (lf 9395896332) (lf 8523358271) (lf 8523358271)) (node (lf 7315693637) (lf 107764085456946) (lf 7315693637) (lf 7315693637)) (lf 3408159)) (node (node (lf 335911) (lf 1144030862041055284) (lf 335911) (lf 335911)) (node (lf 99135754527527676485877768) (lf 8707664924895688933396) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726059) (lf 129757942218856) (lf 15906726059) (lf 15906726059)) (lf 3309923))) (node (node (node (lf 13221798021) (lf 16913031292) (lf 13221798021) (lf 13221798021)) (node (lf 909355) (lf 846764700003172360) (lf 909355) (lf 909355)) (node (lf 729159) (lf 16375873652) (lf 729159) (lf 729159)) (lf 66528305913909)) (node (node (lf 87420906365067) (lf 9150539902853831098384) (lf 87420906365067) (lf 87420906365067)) (node (lf 8120705081) (lf 6567779557548658819084) (lf 8120705081) (lf 8120705081)) (node (lf 8389402717) (lf 1044926379995037734) (lf 8389402717) (lf 8389402717)) (lf 14020088513050675347548)) (node (node (lf 1269907) (lf 138552290541646) (lf 1269907) (lf 1269907)) (node (lf 106115691421881) (lf 90169483231246) (lf 106115691421881) (lf 106115691421881)) (node (lf 7047274567) (lf 1071957873766563896) (lf 7047274567) (lf 7047274567)) (lf 3522871)) (node (node (lf 2751766537) (lf 9298167929425630068808) (lf 2751766537) (lf 2751766537)) (node (lf 7315529797) (lf 882786896194338836) (lf 7315529797) (lf 7315529797)) (lf 132507057873069) (lf 3449251))) (node (node (node (lf 1122313) (lf 136350381572148) (lf 1122313) (lf 1122313)) (node (lf 925737) (lf 7010528434717234380808) (lf 925737) (lf 925737)) (node (lf 9076798002143725928598) (lf 6789203550022498926628) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2023543)) (node (node (lf 5435957263) (lf 11274715176) (lf 5435957263) (lf 5435957263)) (node (lf 136352328261800) (lf 6789167508031340363788) (lf 136352328261800) (lf 136352328261800)) (node (lf 1843297) (lf 9002839863767970807850) (lf 1843297) (lf 1843297)) (lf 9335178535360133824700)) (node (node (lf 8191210140627843104910) (lf 139654889193596) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5704851525) (lf 9530114062) (lf 5704851525) (lf 5704851525)) (node (lf 108807751488355205487820840) (lf 1098981670956695612) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3375433)) (node (node (lf 828755251310133384) (lf 1004407179904008204) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100949364644899552838074382) (lf 1044925284241702948) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7584211023) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 1335348) (lf 1597573) (lf 1597573)) (node (lf 3020201997) (lf 1062972119954849848) (lf 3020201997) (lf 3020201997)) (node (lf 7584096337) (lf 828760198708920370) (lf 7584096337) (lf 7584096337)) (lf 7584211025)) (node (node (lf 1006739467) (lf 1144046259834699888) (lf 1006739467) (lf 1006739467)) (node (lf 64325524299827) (lf 8707908112678497615880) (lf 64325524299827) (lf 64325524299827)) (node (lf 761931) (lf 107763145932836) (lf 761931) (lf 761931)) (lf 136905775554793)) (node (node (lf 12013756563) (lf 12885426228) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311925) (lf 7010609501709550452748) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892547) (lf 9003083058147849257002) (lf 1892547) (lf 1892547)) (lf 3326217)) (node (node (lf 1351717) (lf 1144008871808237612) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 90169885884436) (lf 1646665) (lf 1646665)) (node (lf 136904835670185) (lf 8707908145663846449220) (lf 136904835670185) (lf 136904835670185)) (lf 3539287))) (node (node (node (lf 2483200005) (lf 15033983072) (lf 2483200005) (lf 2483200005)) (node (lf 130304812884133) (lf 9002641686692668473352) (lf 130304812884133) (lf 130304812884133)) (node (lf 102762974726248130400632852) (lf 1062957274937262148) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443662515)) (node (node (lf 95117487743109) (lf 139647641436176) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228276263) (lf 81373255860236) (lf 4228276263) (lf 4228276263)) (node (lf 1827019) (lf 97867675353126) (lf 1827019) (lf 1827019)) (lf 8523833451)) (node (node (lf 3825377289) (lf 139650862661696) (lf 3825377289) (lf 3825377289)) (node (lf 516127) (lf 129751768203276) (lf 516127) (lf 516127)) (node (lf 15906709733) (lf 9003074055346641010738) (lf 15906709733) (lf 15906709733)) (lf 3522847)) (node (node (lf 126455112851618) (lf 7822347334334842257472) (lf 126455112851618) (lf 126455112851618)) (node (lf 128106595131529) (lf 8560117993903508357140) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250155) (lf 134156391448686) (lf 16846250155) (lf 16846250155)) (lf 3342697))) (node (node (node (lf 2617319431) (lf 1116999920575774750) (lf 2617319431) (lf 2617319431)) (node (lf 516111) (lf 1098966279136378888) (lf 516111) (lf 516111)) (node (lf 1777875) (lf 8560036937906308562980) (lf 1777875) (lf 1777875)) (lf 136905641320661)) (node (node (lf 113810124972175) (lf 94568603549726) (lf 113810124972175) (lf 113810124972175)) (node (lf 4362543157) (lf 7231862344203410636812) (lf 4362543157) (lf 4362543157)) (node (lf 15101305045) (lf 9003074048749571244070) (lf 15101305045) (lf 15101305045)) (lf 14020088509751603462204)) (node (node (lf 1288081174635470874) (lf 136353669906516) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 869299194305118368) (lf 6936777490517815869454) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577798375) (lf 129754720993336) (lf 16577798375) (lf 16577798375)) (lf 3408193)) (node (node (lf 7046897705) (lf 9298167932724164952142) (lf 7046897705) (lf 7046897705)) (node (lf 12249124504285802479684) (lf 1098959680724140052) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 139104396091565) (lf 3219847))) (node (node (node (lf 4899086345) (lf 954870336271843392) (lf 4899086345) (lf 4899086345)) (node (lf 3020234769) (lf 93467615510536) (lf 3020234769) (lf 3020234769)) (node (lf 8120901717) (lf 97867541135396) (lf 8120901717) (lf 8120901717)) (lf 8523800679)) (node (node (lf 5435957257) (lf 116559507521576) (lf 5435957257) (lf 5435957257)) (node (lf 12685041835) (lf 8707628891700623392780) (lf 12685041835) (lf 12685041835)) (node (lf 1585320401457315920) (lf 8560136020396645777450) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 14093884496544902398014)) (node (node (lf 123705863954577) (lf 9298023791147809767454) (lf 123705863954577) (lf 123705863954577)) (node (lf 125908377215173) (lf 747685509006147604) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807751488355205353373736) (lf 9003074060844199149628) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3391821)) (node (node (lf 1044936279962452104) (lf 78070896263182) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1071978770998051014) (lf 765703206855852070) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 140203907735787) (lf 107212047810576)))) (node (node (node (node (lf 1204363) (lf 12886237248) (lf 1204363) (lf 1204363)) (node (lf 7315234829) (lf 14966816828) (lf 7315234829) (lf 7315234829)) (node (lf 53331750363153) (lf 11946688562) (lf 53331750363153) (lf 53331750363153)) (lf 7584161873)) (node (node (lf 11476770955) (lf 86871082516496) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286629) (lf 134149546344456) (lf 33538930286629) (lf 33538930286629)) (node (lf 680011) (lf 11006509092) (lf 680011) (lf 680011)) (lf 136905641107641)) (node (node (lf 5704425477) (lf 15033172020) (lf 5704425477) (lf 5704425477)) (node (lf 12953559213) (lf 9002857861673805905932) (lf 12953559213) (lf 12953559213)) (node (lf 1990851) (lf 8707691962986127622194) (lf 1990851) (lf 1990851)) (lf 3277077)) (node (node (lf 95119098552453) (lf 8855364991469339918380) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259986953) (lf 6567806583544469602324) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150634525732254580904) (lf 1062977062656868432) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408225))) (node (node (node (lf 10000343173) (lf 16107724912) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877763674276) (lf 78074452492296) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121510330671253) (lf 1310800) (lf 121510330671253) (lf 121510330671253)) (lf 2007157)) (node (node (lf 94567664820362) (lf 9371657637358869921808) (lf 94567664820362) (lf 94567664820362)) (node (lf 1396180759832100902) (lf 828750301762093068) (lf 1396180759832100902) (lf 1396180759832100902)) (node (lf 2056403) (lf 8707691956389057855526) (lf 2056403) (lf 2056403)) (lf 2072827)) (node (node (lf 1261056277933621256) (lf 131954818023496) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12953575583) (lf 6936642382528994508814) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 8707709980683172020280) (lf 16443613413) (lf 16443613413)) (lf 3309861)) (node (node (lf 1384489) (lf 9150539929242110165056) (lf 1384489) (lf 1384489)) (node (lf 1044945627757707400) (lf 7010609506107596963860) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 8389501035) (lf 3408241))) (node (node (node (lf 11208302727) (lf 900827139132686376) (lf 11208302727) (lf 11208302727)) (node (lf 7449436175) (lf 8560027915313891016712) (lf 7449436175) (lf 7449436175)) (node (lf 1777815) (lf 6789167521225479897124) (lf 1777815) (lf 1777815)) (lf 136905641205973)) (node (node (lf 7600770206283894702214) (lf 113260301500446) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 66524816023593) (lf 90169349013516) (lf 66524816023593) (lf 66524816023593)) (node (lf 794719) (lf 134151559610406) (lf 794719) (lf 794719)) (lf 139104664527069)) (node (node (lf 105014166282395) (lf 136354475212896) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115490054304) (lf 846754800640425998) (lf 106115490054304) (lf 106115490054304)) (node (lf 16040911047) (lf 855787288662622268) (lf 16040911047) (lf 16040911047)) (lf 3547567)) (node (node (lf 128104447402149) (lf 950349690724188172) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695823) (lf 9003074038853966594068) (lf 1695823) (lf 1695823)) (lf 1080994218402152620) (lf 3441021))) (node (node (node (lf 110510650499207) (lf 927851487487967304) (lf 110510650499207) (lf 110510650499207)) (node (lf 7583834153) (lf 846751502105542664) (lf 7583834153) (lf 7583834153)) (node (lf 794713) (lf 8707691955289546227748) (lf 794713) (lf 794713)) (lf 16712130791)) (node (node (lf 88520417976457) (lf 138549740404776) (lf 88520417976457) (lf 88520417976457)) (node (lf 12819259563) (lf 6789203536828359393292) (lf 12819259563) (lf 12819259563)) (node (lf 1013431976714764448) (lf 103365502009386) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1148555360443678942)) (node (node (lf 123156108132496) (lf 9150666011339979096094) (lf 123156108132496) (lf 123156108132496)) (node (lf 954873085387358340) (lf 846764700808478740) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136904835915977) (lf 882809985938522174) (lf 136904835915977) (lf 136904835915977)) (lf 3440975)) (node (node (lf 1417261) (lf 14966587472) (lf 1417261) (lf 1417261)) (node (lf 8781650092016033906830) (lf 91270203179046) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140203907735759) (lf 1080971122617221136)))) (node (node (node (node (lf 1597587) (lf 13423370312) (lf 1597587) (lf 1597587)) (node (lf 59927477723149) (lf 16376389748) (lf 59927477723149) (lf 59927477723149)) (node (lf 1745107) (lf 12349341752) (lf 1745107) (lf 1745107)) (lf 132507124990184)) (node (node (lf 11476885643) (lf 105562780467216) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864357) (lf 78074720927756) (lf 64325255864357) (lf 64325255864357)) (node (lf 614427) (lf 130852890460196) (lf 614427) (lf 614427)) (lf 1121531563521802424)) (node (node (lf 116558232961156) (lf 17046683700) (lf 116558232961156) (lf 116558232961156)) (node (lf 138551351550124) (lf 8707745985290935238668) (lf 138551351550124) (lf 138551351550124)) (node (lf 7852597349) (lf 9002857882564526833714) (lf 7852597349) (lf 7852597349)) (lf 3473689)) (node (node (lf 8412490009117514285188) (lf 1116998268757737524) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933703852041) (lf 9002776801278559600660) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742763) (lf 15838576720) (lf 7315742763) (lf 7315742763)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 16644595832) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763625100) (lf 747685508200841224) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8117540287063797563540) (lf 15570567272) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727597867109)) (node (node (lf 2080514063) (lf 7379562399781945344016) (lf 2080514063) (lf 2080514063)) (node (lf 466997) (lf 1062937482385784844) (lf 466997) (lf 466997)) (node (lf 9224371956932425629850) (lf 103365233573926) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2056435)) (node (node (lf 2080595979) (lf 116562057658446) (lf 2080595979) (lf 2080595979)) (node (lf 139650863194270) (lf 10738581518) (lf 139650863194270) (lf 139650863194270)) (node (lf 16443547813) (lf 8560172056890246201400) (lf 16443547813) (lf 16443547813)) (lf 3309873)) (node (node (lf 2751782921) (lf 9298276011418640646208) (lf 2751782921) (lf 2751782921)) (node (lf 876619) (lf 9002857866071852417044) (lf 876619) (lf 876619)) (lf 7584194605) (lf 3252619))) (node (node (node (lf 13355835527) (lf 94568939159596) (lf 13355835527) (lf 13355835527)) (node (lf 368657) (lf 6789149491433807593480) (lf 368657) (lf 368657)) (node (lf 2023647) (lf 8560054952304818077732) (lf 2023647) (lf 2023647)) (lf 1135043461982863572)) (node (node (lf 927828394254614662) (lf 136350046027806) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12886417576) (lf 7231871351402665394188) (lf 12886417576) (lf 12886417576)) (node (lf 1843423) (lf 9002812842170206535722) (lf 1843423) (lf 1843423)) (lf 1139548161054703836)) (node (node (lf 105014032031895) (lf 138554572243056) (lf 105014032031895) (lf 105014032031895)) (node (lf 1614019) (lf 9002866869972572291086) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 8707746011679214305340) (lf 1908841) (lf 1908841)) (lf 3293509)) (node (node (lf 101716168319113) (lf 1004396184787566604) (lf 101716168319113) (lf 101716168319113)) (node (lf 100949364644900102929465414) (lf 765702107344224292) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1957999) (lf 3408255))) (node (node (node (lf 110512261177481) (lf 1144024269602144328) (lf 110512261177481) (lf 110512261177481)) (node (lf 16308920467) (lf 855758701360300040) (lf 16308920467) (lf 16308920467)) (node (lf 15101272277) (lf 7231970443788607258660) (lf 15101272277) (lf 15101272277)) (lf 2039929)) (node (node (lf 87970662170760) (lf 109962706092076) (lf 87970662170760) (lf 87970662170760)) (node (lf 855787295240175770) (lf 97865930522636) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 106994141370981130044981282) (lf 107763548586026) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9408965512754617893054)) (node (node (lf 123158188531856) (lf 7379562412976084877352) (lf 123158188531856) (lf 123158188531856)) (node (lf 5302198343) (lf 6272631656766815633428) (lf 5302198343) (lf 5302198343)) (node (lf 132506789388489) (lf 12751339582) (lf 132506789388489) (lf 132506789388489)) (lf 3391829)) (node (node (lf 7315234859) (lf 1004406082002976804) (lf 7315234859) (lf 7315234859)) (node (lf 5436465169) (lf 11141382182) (lf 5436465169) (lf 5436465169)) (lf 1144046262788374758) (lf 13087522846))))))
set_option maxRecDepth 524288 in
private def p30847 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11d46df86471c9d3bc626b84c70d523bc278bc7250fb6053c25086ee9e2b04d471a86869e271f543e14dcf9b9e053a77fc4e31dfd3c4625584ad06053c3e26f84f89e1b15b43e14e698cd239a2785c41b06ce10aa709ce1305651d063ee87409c27384c3a04f099d2e1f023c4c7dd0f121132783c6790cf61472782c4a11d0d1d5e26f848509e51d563ab87549e071f8c3bcc7bd0ef13c0631b8ee09dff1ac437c4efd80de04e277dc32306893be62688ee09def0cbc0a74ef58c861a1a779c31906a53bc63778e9909d93bbe272833d1b893bb623c8eeb8ac21a2a73bc4db066a39da774c2a102653b9e1b383ce9dcb108c25f4ee38d523a1a770c3191d913b5626d86711da93b7e22b8ea29dbb171435a86de9db714d40ce4ea389ca3a8a76cc473082e13aa76bc45f08ca3a8e19b8dc48883134c2204e29883e38a273fcea31cfd1cbe3ab872e9dab0cc43774ed3854a31ba3a1c7c70e853b463cc8ecf8f8e1c72766c6770ce61472725ce4b029d3b2e3ea87d30d953b2635b86e29d8f1d343a987dd0f3e1c943ce814f092613b2762c28f0fba1d041594e7b864e39ec7474ec3849a0ada760c5f707dd3afe271833b02ca12f437c4ea59d4a1c9275ec6bb0d72147275dc03d023a005c05c4eb988461ae431a4eb789ae10242754eb589c61af419e86fe9d67033c1f84eb1883e1102757c41f087938be3cf879c9ba3168430d8e2e8117374409a40898112001c0454ead89a21b8a72ac57d1ca93aae26e80bf02a13aa633a84e30c9a194c35886f71d4f17bc2f9851c9d4b1f743ca4ea38f2a1f74392814e8287050c06381628e370b3c38d4e6388e2106c73147478eae1d1a750cdbf1d3f0d1474ec79d0f3e1d4a38dc41b08e2046409a87190e361f743ea87250efe053c249842e9d1b130c7464e9b891216243514e659cca1dfa74cc7951d2f1f743ed4e958b12189a749c7dd0fb63a1a748c6a91d1f136c33883270ddd3a3608c8e6a9d1705142728dc5060604a41404e898f2a36fa743c4db0ce20ccc3774e85866a053a741c4930d913a062c486249cff11dc2764e7d8dde39ee3ed87dd1cf31d341a24e778bca1bc273ac671064e39a272cc4df1cb139ce1c183b89ce3377c3644e6f8faa1f4a736c7850f3e1f6436447818f8e1e02735c41b08d610bc2b78dbe9cd3136c3548e450dde399e3e98e658faa1f7a731c42f026a39863bf87d50e35397e39287dd0f2a13b272ec6bd0cea396e27183390df1396624384f69caf153437b4ddf9bbe1f4a72ac67509c615c428e86bb0bde1bda729c64d0ca61472396c79f0e5913de26884f69ca3119434f4e4f8d0e39363ce879f0f91392e1a28e498e4a1f743a64e4789c619d437c4e458d521b222eec4df0bb9390e241869e832700cc0c94e4185b211f409c4e3f812e2eea71ec55d0ab6119a71dc5ad0bfd38e6711862f003e14720d9c1890aba06ca71bc03d017138d63e487218f3e1c82719c097016138c629785929c5f14bc2eb4db7846636da39dc73b0e6138562a98e1481771b6429b85da816f02dc00480ba9beb15642d68df5036938b606a805b08cd37ae22984551bd51d263da87489c5715342ff4e29899e1102713c09b03e936de01e80b91b6e0c7a04ac0950171389600380d49c47063431782808ebf1e4c3af4e21870a0ee270fc6d9063d38760858e1b807a047270cc35908520db26f1c08f01c602aa2cac5310b2906ce03181b28d4b01146f1469d8d3a11543524e178292051c0104e1580ba06d2709c7dd0f81384628885fe8e031c0400247038e0600126dbc6dd0daa02523d8c1871b6d1c8e09c87098e121c8a374c5c309fe1ec43e687a28dc31b8425586e886f70d7c1bd4e0f80c6119a706c54d0b29382e2a685929c13061c01f822d0335381e02e81b08e771f3c39d4e05830e011c2a081a09c070d8402f83ed0aae0e32700c5d31bff168c2d284be9bfb061c29f862f0346002c1404dfb8c5e19726fcc5a703e937de1af80470a820de26fac01103e91c4e3c987128f7f061c0238541033d1cce3df8732977716b40fa45dd899e11fc27a45d98bb2140c2ee4b898fba1c92465c5330b21037629c86de81b7036c00880dc918f18bc33048bb9176231c32588ca94cf102c2b08d9694c329845c482a71905298615282a9177529765308a5d0492299a530c241048629826f9c62f0a62196a6f8c51d0bea175a6f7c5a10c0d37b63e287c70ea137ae26f86f709720fba3b5c7bd0ed5166e26f848509e916662cd85010b31295e0e081b914ad37662708dd89bd316b430045af8b5e07d26f3c3070d7f1b0435f851c9bcb372c0b583bb828600821dbc3bb08a60eda6f1c35f087614f41bd4de18b5616a425f456f8f2e15b63ea877e89fb15bc27e856c8147050c0514ddf8faa1e5a6eec48509be375c25484f29bb7137c6ecc38307e9375e1c184df07e1375635e86fa8c0b1adc37346038c0a142c3014dd389ba11f416c81510272374639287dd0e31373e3778dcd8e5a1e7c3f243018b6212fa17fc301097a0bfa6e5c129028205aa6e4c5310b21371e2e485d10a3937160a28164826f046409b4dc388fa0b343434dc1864a053a6dfc4d708d6130c2764dbd858a0afc4cf4dbb898a135c20884e988ee13a204ac095013212fa6dcc5150a0636de02181a29b6b042c1404db38302064a6d8c03d0165) (ReplayFast.packedGroup 6 0x3f9604d8bba8f9f1ca43bb87ce9fc73f4c71a8dc29fc30ccc7e38e869fbf19a43774fdd8bda1bca7a6c6371e993f6e6f083eb07893cfe1668f3e9fb30e0c1f84fd79e5a1ad43714fd5857e04e27e9c2cd02713f463348ef09f9f0dfc1f0478b8ace1e2c3d54fcd80760dda7e5c46307e13f2603f858d020203fc1db8041012602e27e3c7e51f8b1cb40a84fc3890e13ca7e0c14502d515be2b7842a9f7f1b5425f4fbb80fe3eea7dece991ea53eee244858f1ce53ee678183de8ee31dc43c14fb7834a07aa7dac3e51e061bc27d9c42d0ada1e5c2754fb1859a04d27d7c12900413eb63348fab8d521bba7d4c14502c53e9e29e83789f4b3c34215466589a23c3a32fc6650a0a197a7d1c6411f43132c7314f9f890e13ea1c9c66b08e2106c32084cb1b861f043e187890ada0e4c215473b9b661cec13d4f9d825204427cdc55903693e6635886fa8e0b1c143c64f978bca1bca7cac3970f113e4e2408eb09f23025c05c4f839f061a0a7c7c4cf08fe13ca7c6c5bb0c313e061de83e09efb1dbc7be8f8106ca18dc2224f8b8e021c527c4c6411b853e1e023854103453e1672684ee9f07112c1d14f818ac21a327bfc79509dd3df63b4876f0ac20e8c225868a9ef71ac437b4f599eb21bda7bcc3bd07bd3dde02283789eeb179419886f29ecf398421641338f0e1c240994f558b1e0eda73bc6a91ced3cce29983748f9b1f34312470386fe03143e74115804a045403987030e153c4e1c183b29db3120c6f24ec7859213a2735c03b1c7314e41bc4df5806e00ec21f4df18c6e044c2214de5899e13ca52bc3fd0b761f561e783df0ee61db23e7c4d91ecd10f620f843c8f9b16846f847c7898e3c4a3e2c4d71d8d1ef62728de48f6b19c479947af898639aa38dc4dd0e351e9e0c68e38826f11c409b47a5854e3d523d1c4d71db1064e29681928f3f08cc05c4793831637d23c8c1bf14ad13be26b84ee86db0d641b643e189b20f82217c41b085d10ae20d842a8ddf136c377415389ba054a0a6c4dd0299054626e81508de3136c37846ed89b61bb237ac4db0de90f9e26c83e687cb13641f243df89b20f7a1f1c4d907c506560c08194832306040c847638f3e1d8a3c5c7cf0f151c0e3e787028eb71f3c3ad47318f9e1cc23b8c7bd0ee11d963e387648edf1f1c3e244a38faa128a3a5c7d50edd1c1e3a587068f1f1d2c3d747618e961d821c0c79307011c363c9870c8e2f1ed438b44ff8f9a13fa380c7cd0e0113fe3d184fe8f1b1e9c27f478b8f4a13fa251c791094511363c7844c8ecb1e2c22647638f1a11321c0c76307011c1e3b28380800b1c1c0024f7388ee13ae26b84ea821b18bc08682808de7136c3794dc38cd6370a6e0c4dd1b81395e2718e569ee305cc78744f789c613da70ac1891c29389e0c58e269c0f06247034e3f831638fa463c53f118d16be0c585ae9bab138c6ea41a3830e068a0d0c18703410dd61af83748c6b108c31a4111884a04420cec1870339067e0c3819e8337061c0cd41b5831206d227ac4df09e906c60c481b0835f06240d741ad831206b2222c41f088910fe20f843e8887107c22143c586c60f121bbc35f06ed0de61af837887e313841f844fb89be13ea1c6c361071907d60c581f487e713841f943ef89c20fba1fac4e107e90fde27083f68dff138c37f46f789c61bda37dc4e30df50a060c682809b6b06346da416989ca05a20b1c4e502c537162728dc482cb13940b2416789ca059a37cc4e30df11bf627186fc9edf1ac47234eb98cf23ae26e5c4e51b9505ae272816a9edb0e142334f6b881e3da62dd8d9e9ecf053424f83e09ecb0ef41e74f638026048a274c47709ae04e476884e88e4711dc6df87230f413d862448f5f8b121a6a7aecf090d0d3d6e0d38a5e9caf19ec72b4f598cb219447534f578b8a3c1a7aac2a1055231c20a1c4e502851dfe3c287d889db11b426b84ed0f2e1f543bf8f0a9e6b158c79a40cb818e032c01047258e4a1f027a9c4d709d91e7626b84ed0f3a1e7c3e48f509e2711d47894f518cd61a1a789cf130d913d3e1988ef0829f13740a743a788020e9a76dc1871db53d360898eb08d6b1ad4359851c8ed31f1c3b44f478b963d1a38ec71d0f8e1d441a24f4b86161b8a7a4c4d109f13d1e2e2851c9e8b13443ab47dd8d161f043edc7dd09b61f6c3774f4389be13da7a0ce4d0d1513e626f816f09f13ace27283831d653cfe335868a9e7b13942fb80cf0dee11841fa47678ee61d9a216c41b085910f621e836f0bad13ce26f84f29e77168478343a786fe0e9a3dcc7c50f8e1ee2220c48308813c5e78b869a9e7319d434f4f2986ce0e8a72fc4dd1cbe370278bc61b05d21b8216bc32d0cd20b5c26e847d1e523c5a382c0050f261c1273fc4dd1cfd2eee0c58bba9e6f14bc28e4e8589ba3a1279ac66b05961a2a392c7dd0e4a3bde26e8ef69d830e0c76047858f3e1e123b9c7dd0ee537e60c58df89e670cc47934e558d363ae472a4f31826a3b3c3a84441883e1102797c449056d1eee3de87ba9ca3115c7284f2d8cee15c434d44418caa1102795c7410f293ca63ee87c10e321a2c0e881389e4f069c15b4e4b89ba392a789c6870fa73c4c3e94f259cde1d3a791c04101f5373e26d8dce9e2b11f478a4f219e1a1a1a73ec4db1cf93c7e31b86e29e3b194428e4f1b8d0e3c6615381349c9f)) (q (ReplayFast.packedGroup 6 0x2edc762cec50e313ebe77f86b10cf21b8c84086e4979f2f244a7907112c52f2608c894e8f0f18cc140470982563eba09bc2dd0242429415c894f123604dc31b864b1df2258a09bc94f12360464238903b1272436c3c38709026e3c3c5e784d10cbe0d9c1d08bc8979f3c3c268865f179d4296891912b214a18dc321911f9df22542882c6b1223d4296895866b214a253416e912308fa0ae4898913309ea166c22b89330ac21a243e0874122263a8c46c913512a644146235135904e20ac8415105929a24cc2b0866b06660acc18c828d220a35b2899c4d1222544c616e81210cca197c5ee512fa05213d475fc45508ae3afa896c485077140a625684ab067640a45e9c33b0df12f265e48f3317a5429689182dd22563c3c25484d10cbe2544321903b126644b445284fb08a6429449f83f91b4542961f883ef019e17dc46c90a512a544b681d8933081a368a895d12322530ae4893c64721e3046487851258c823c82891c91505ba199432f891d0c82311a890c5cf0dc1447e37183471dfd40e623e90389e433c84215511d823241c288dc5110bad44661e284bea22f1cb43a243d589920d9c1ea511596ee0a2c5b651138cbe311a736ce6d085d1aee35d86fea223368c6958293192d1c463998710a21f16341db510d8b9e08fa884d10903f2083c1068ae8a2134424562821318b1442e0fc8211041a33c2884c1fd03f62b2a883c1f9041e2bca882c7710b2214343304f63800e3d8a881c043220314fc0d150ff8bca361a867d0cf026943f62e782368117022c0a750fb808a0dea87cc4911ea543de33886f31d333a6427550db899210ba2a7c5510a9e119a3b8c5310ee13b4e86d90f71da6348287bc28f0526322286dcca121b635d287ac6710fb71f6c27550f38a7608c40d150f18992398a877c1351da23d4a3bfc77f1c8943b63e98e44917b191c45e4fed8d52190c7f650eb8c8643a63548f5d0ddd439e3438e4d09d5430e23e90c2a1cb11f486a50e3801207d2838c4cb20e143861158df8a1bf280c50b828b1419437624984911b9d436e1458d34a1b307cc28e47478e8e1f9a86bca9901d228ca3e2c3250f8a0d1286ac4c70c8641ec7a950d3a1660eca3edc7db0f293a9675290aa824f0ef406290108243049c0058120a1a301b42088ec6a19f3b3c3cc8dbea19b190434350cb891216241d950718c9641c2864c5530369420e35883190672420c77050c78012020a862ce6f0d91430e76781348ee314bc37043d991fa0f640b981711136233c48184710ee242fc4848f4511fe01bc7e9871921832e2484a50bf89a23f0a852c6a91fd91dc648584cb0ee223ec848c11920e30afc7314999895213ca1ecc8fd21222414481899907b2242433589091fee23ea1ecc3d920e223ec08c82bf082204d476890aa87b3135c20d8e5d121a19c48528333095223ec08c82bf026a1c647678b890f121e640a8837d215602f41ec83f1120142f608c82bf026942ee04b81f4a1733fe43ca50b7856642d63a08718a16700ec1bd509d86c612fa848c8fd1216241448189992122242472e909ca06b190c81a50b19c9a36fa857c5a70bb542b619a8eaaa157130c27550a98bee0fba3d1cb890f2a1e8a853cdcd0de542962388ee111f618dc84750a38d5219a47f750a18d5219c47f7509f8c823f8a84ec90d1e9f19c47a7509b8a9a3af276ac6a91da94266232816aa03b01bc80e50978a9a14c428e5095865e3aaa849c5b1014207d2848cdbf0f321dbc7c4508f82320afc09a8e630e32124c5c48e84a11b1d143a1872d21171f84782508986620aca843c03f03451c1e3348686800b1c1c00250859b862422841c6e50a6e3bfc79d86faa10314dc330507f823204d283ec5370b42147283dce4d1b8541e635e8302a07f030481f83e2a0ef163c3515075829605da839c32f1a7941c644d816d119d2666238847713311d863b087388ee323ec325890a87ab10ac3b883d49e1b10ac7868682a0df3b8c3389014a0db143432e506b8a7a0dd2834c58d07711f2e39787caa0cf1f24832ce2f1ea518b6316865ca0c71dbc343506187060fba7a8c2c11ea1417e7178f729eaf172c7ab505d8ce618d21bbc04106ed416e1bf8f789f67130c235840906ce3eca82cc0cd0041415e02e81b4a0ab19d4351505381e60fc2828cea509d5413e358904d8cea1bda216c3670859412e3388faaa093161428e50478a820dea822c66b1c9d410e3bc879aa0830fec7bc503f893e053281ec5a10bad40ee24284faa07301bc7e950378b161a7281ac2d30d0d40ce790842ea06301041bc502f8efe1b1a816c4db0ce21d8c3f286eca0573b3c3e740b5812602d2814c46502c904ce08c81332049409e1e8849d0d8d409626581190c9610ba811c58f0b0a0de2810c6b70dbd407e02a8082a03b158471a501b867a404a80cc083202f004c08e50158eca1f82809c6bd0df1404637c86f70642177c0a8900f87c640363bc872aa0171aa47f050098232398a803c6b7097d401635486eca0070b4c09a500189a213ca730c03d016104c673081309fff12743764ffd89421bba7fdc37107693fe65c48e971e0b3c147424ff785a6191c08c8f149feb14747f9c3c10be20fba7f8c6a90cd21bb27f7c0bf066a05446e686ee9fdb3a1c7848dc29c6b3f4c71a8f3e9fd700dc0414fe986621bba7f3c0170239) (ReplayFast.packedGroup 6 0x60c468841d026e0b7419d81411d46115c232812b1dfe1aac7f48f4d019601e485881eb036a1234280862d1d62011475750b18086011c21f4fe9a0521072355c41d2052107419d8eff028204dc16e8f4d01961aac29883731d5d1aae09b833b1dfe0b7435580451d5e18b45e946ab86761aaa7a6c509001a146408e865d1d611c3e28186008197204c065448d836a19ec2ac86fe883b0b7448d8725122e11dc0c18137057206dc48f870f083a12347e9470f88ee457c246cecf1e9a234220ec66b01c211dc15c88d11e9a1dbc345866b08ee0ae4387848d1ea61e5474b841c9e9b05b43cc8f53098e42c448e470f901a2044012866b08ee135c213876f0eca1a1c2a38051072e147c488807309021c3c775878f0982134c2b48f53123a1e543cb86390205107624c8fe8830704dc2138725122e135c20e84750cd60ae47a684c70305441606281508307060c7a94f4d923a3d343928917083a247c86ec66b08ea0ccc838d0dd1f1742e47a941838f2a1e645c487411d9e060c8af81391f0b0cbc012814f02a2126c09f813d009a1d9408d835b1f153d3620e8725122e11d409b8f4d0e521e647a984931ded3d3626982b90ede3bac6e184550c6e44123aec6e50eba1b8a775c76f1d9e3d326c3c475082a3e1477541838306061415a498d8b7616fc4c64a19890239ca392c2dd123645740b888d1026e133c23f8a19022610fc1af915d02e60d2c8ab82dd05721c9409d849b22a62274838891f04da361c48c4725826e133c23f8a1902261c947585153831a062c17f47258c6e1c946e14a19a2ba05cc0b8834b0572454c50c5071899e41c28a9c173210709b444e5071a1061af48a98302892f125c1f04a199432234423e81350e322e2477b849b1232247c44e90711ba9286646883331432246444e8d87a0e2361a8afc47d026945762ee8136a03b11f480e4f4d88fa370c7a68134a2a711fc26791510c5e36d48a9515b8c5e456629b865ca29f3abc8a78eb0a2af0d3427a5155828a05da8a9c65d0a7a10fa8a8ceb11d5e042c8a7c0450239453625584ad06093c2635486871e121bb28a5c6b50c59452671e81b4a28f1db43b98ec28f7b372c8a2816b0f7a12ec1c583f0a28b118c09583f122870f0c010514187ea0fcc231913f897605aa89ec5a5078943ce0a8824b056d422624083b89f7307d42d685a70c453d6601e8041087d1e762f6837f077a3ee437a40cb8282032a3c6c6b50dc91d763588f571eb11ae629781ea8197032c1dd46aba0522f4c77f843f1d621ae41b9865c877705040b4816702560eea03ac07900ea0082251c03f21e504de3ce8137122e1e74844841d85ba246a081c0250e96131c26b85bb081e0efc1e7836d0eb21d7427f87170d56046c20e810309450efe24b83bd077e1e243c68051070144ee263913988ee3d4a844d0891b7e1e643b78f891e0a1e7448e4e5b8d7a396a89bc07f01fd44a62b491158f1e1ce2887c16d20893c163ce81371e0a245a878c14502cd3c163ce82dd12363c14844c79d12293c167db86370f3a422478250d5871603341f850b18632411619b83529e0b247c15c866b1b7e1e545c487411d2e3c1446886b70632051419b830304fa4114159508989860ce4409880f0d6219ac23b82b91dfe1bec22a846106321b847ab85a112323c1c3b88539081e13ac3cc876f1dd60ecc48850458662247a7dbd0b11b852f262af8fb68f3b44a43ce8bc90572411278fc5110cc13c6e03f910e8f3b2f2423e912902420ae43ce8347069619ac19090d512a21adc78f8c2916fa0a341594c1198224454148828d17c930465b98c1105462f823cecbc90f3a19ac23e912905723c6c87889530d6e0c640a2830304fa422478fc7450e8238bc3e08f530d0e130478f50f18f3a3bfc78d8ed721e205b44a6906384da229278dd12917921e74413882b0cd611f415c88d90d6e0c6483189532106130478d832f1ab1418e199908d056609f4181813b1d0a022c394829520c51e765e4847d22520ae44a88643098e1e7278dcf530f321dbc7678f1a97930b745e4894ea26b19c47784bc9a2520b745e49134828305040948164a26b130c23582b921dd44ce32587aea2630a3c1595129826e0b7489489569f3b05047ce512b866e059a367c6870fa61b3a894c1372252252a878c3390d621bec2f786f90cf20b7418c8faf21e212b478883050502005c0fa51238ad201cc88fc70d0f5943c616e8eff0cf2173c370866121b7160431350a7812e429601a80b29d870ef41f14bcf85020c0a5dbc5cf0dc904de76182b905ba048409b834d06962edc0b88bcf214e429436186430cbe436c7d08952a1b70ccc6c450a7a24e2362852d0a50c6e191c88f50a588fa42942688ee121e2134423e866b12a61adc37285370cc218bc181813b1d0a418c39450a592ce423c4a84bcf9d860ae416e8121026e0d341a58bb702e22f3c32f90a5224e2542852c643214a23647d0c1191f414296321832f1b113b0e15c82dd024204dc1a6834b176e05cc0b888d1113a245420d8ec320e242061368918a0e3177c23e866b20e2247c19990a7212941c626e85f7122642543948ecf0eca04e41be837f00ce2444834c48520d13b0e6c38dd5123d361e199866b211a3b0c6c34bcf89a23eba5dbc91b02e22f245e784d11f5e253c4b288df08e219c41998135211e))) (q (q (ReplayFast.packedGroup 6 0x19e475e8ea70df5466625f8fdb813a3f6a3eac3bd0fa9295e1de84cd14ad21ae1de919890c74844431864110d548463238643110939b63258e6ca41f1f7c73786c6a41b11fc2678eaea4170d8c28983610a1e482a6ccc35f06c2143c283848507660ed403f859287ab1fac415881f014e0f526cbcd970c163662905c5ff07dd48263808bb3050a2e32903c5ff07ed481625e86e4a2f3179c2f6888e94a713148bc479194a61e4462781c714c5480e2c581eca4030c741ab418f831e45ac10d8206a3ff0bec25f51fd83f2084467251fb8d6e1b928fcc119176521de1fd840910ed47de58481ff15cd47d61b183612151432e1af8361219547ce241843e9d4b3a940a751f1825a119a8f7cb7305262db28f6c2d922bd47ae06483c307e147a68c885d30b461bda817c4cb205e10ba8f3c4cf087d41262bc90488b5315342d4851ca3cb137c2728176a17342e47b951e38e5e1f9c7ee4e7f8922128473f51e18e5e1f9c37851df88fa19ac79f82cd0f821d0415a51dd8082476e29c837aa3b3280c1068a1693ab084c4ea51d7800e002406f51d5831a062c18350e1812e43828e9c6350a3946d627291b4a3a3015c0405173a22a159a502c03f22e527a629a803f033d277e50289df040a27a2502c203043a28124fdc9d913f6082c50049ff842e283a0bec0f502f9278e4ff89e3041a27624ffc20f042627fa8e7c1c9041e2392504c9ed03fa28228e6c53503c646ee01c819e83bb07748dd51cb8e1a1cda8e4c50b0bad471e45790dd114d47162ac81aea387154c0d751c180ba06b28dfc057036146f602b81aca377015c2a981b0a37312c42528bb6a36f437446647118e2202aa8dac17913f146ce38980aaa3630cfc18149e78ab206c24eec9dd0492279a8d7c0e101b546b61a0833ea35710ec87d51a98c124642855c46b2155469e0158190a34b0a6414e8c86a347009c6d951a180c601741f851298a8a148c894919f805636ca8cecdf706f200ec0f74ba3a33a2e8c1518c66a33b0a341458b82a33717b4378519986fe10041f051978bce10141f1519588ca3e6c37b416182c205641aa5165806a03c48b25193a3260a741438c6aa32731dc1488d16a32316842e9518f96fa2fb414e8c1ea31b2f4464b829d1a91461624184d30caa3aba8b8c5f507120fba068c0d101450f5623683d49f5f14bc29b869a9e0b11cc2774ef380ba12321efce9f0dda112422584eb20860f7a74fc7e30fca1de471783df088e13aa620ce9f1ea50ebe01d8533075e0de261dc5a70a7608942eb48899882184c61d4859844600fc05c480d906e158440f4103844a060a06ec6b11dfe19ec18c918501ba040c37286e10a0e144c3d38f108207040c269918501ba003c289801b0a0e0c641a08ef3101a02e41ec917103ea067c884480d8206134c8c280dd09a2130418c8eff0cce3dbc2e7835105723c1441f880d1112099c42c480d906e20344014103a30a0374007801f0036005477f845502060c647b78faea317134c1bd5189801a006405c5187871e16428c2c18b0632063417f51838a7214f43704563926e158c4754e2591e615844754a53839207040e88a5281bb03747125181a30232241078b18a30308341098ad69c4b0c641a881371ede0b8a677ce250165317e62f8cef03f2320a62fc1fb041a317a8bfd17f1906083c589517f8426083456840dd89a603728becc29158208645f6516ba2fa45ac5748205159545ae105916aa2fb2c54642820319e1081e8be8207043231828becaef04022b4a8bdc009002e047a8bcc475081e439a8bbc01b001e02e28bacf110dc945ce29d819ea2e30c6478283509d4b11ac752516f8a7e06728b6c7710b2545ae10e8c589e7704dc17140dd86323bfc22a86b10df63dbc7d786e501ba3cea65cc05b05c5326e6548cb9052a2e4206ec4d30cb203747574c6398c607fc64d516995aa085c64d516185262f7282bcad7042e32727a0cac11be3310c1058c0c98ab0a145f6481199f207e40ff81fd191636142518b1c901b11d42b18f411ea51c9663782111a611c5638a81ff03f231aa38accdd04223152380c7010e2a31b41508b808e2b0a7c14e8ba88e0334645d182a918cd18e60fe81f9158d16de00e801f1e0d0dc6572820f18a9060e29d819c820b156482b4103823a00841af843e819711d47a9408d89a6172c32c86de80d70f8c24784ea80d31634739405b9be20d941af85b70e4a245c23b8183026e109c16e82b9036e032c468880f1022203444e891b22c619ac7f489110f2a1e5c3cc848106e21d043b78ecf1dd6370c79f8fd3026a12b426084d3082201ac034891d0c72040c15a82b7020a0c8408d814102ce059438a805b0e0202340104df18e4a245c23b813705ba0ae48b0891b22c63fa4488879909021dbc7678dc31be204d275bc4c51d6d459e0209165812602ca2dbc2dd0b6e246a3d4c097016516de1a5834d0e4a245c23b8137084e0ae40db866b22c2458c408880d1fd224443ca87970f3212043a0876f1d9e3bac6e18135027213042698f11082218dc089891d04fa110c31c82b506ca3cfc081c74b09ae147c2a48103077e15a41e787a90b6e13fa8b1c477082e01bc2778ed11fa54586065889ca2bb0d6c2a3838122af1eb42b44fe988ee1aae2628f528c5b06240c381ea8197060c065816d11a1107602184448197) (ReplayFast.packedGroup 6 0x11f497b87991d9e1dbc3ca8b8925e2205426e8135027243947c4866b1f094c8e99187c88d071dbc34153239c5e4c2a990c5b5042e47da736c4cb1cd943be26390eea19b11bc866531f8c821e0a90cc47924314c764a8836712753f7e87c8fdea637098c47b5319834e2ffa98bc7191c81430e08990c2a62b0cfc615531381b62cfa988c93307f224fa987c05d01a94b0e1b392c320b54b6e1e792db0d8d4c3613188f29bd737ac2fb84a909560fbc23086f6a0b70fe482d52f98f2a4be46e7530b88ea4bda984c1df1c114c0e0498100a5f3124c7a952f7898e3d4a873c4c708ea439a7d1c1191f454bc698192f9122e4bc4266847525ed4be62ee92f890d70314435530794a24c160e38beca6074bc4980c329248b0b4492252f1923a4c0426284751ea61e543a087990ede0b4423a866b25e14c0697c85dd12b14bfe1fe8946a5fb11d426292f79ea61e545c48741058e4bda3c1c40b0f054be697c891525f24bf44a852f9a5f2449c48e52fd8cfe197c3218c46a5f716ec4aa52f98c8219fc88952f78cd60c948794f8187f63e02978c32505664bc497ac475058e1f12978c28f0d0d4b0e96192f0a5e70d9c978478389920d9c2b08782a5e311bc264842a9c67088c71952ef8a720dd23c1c4790f053e0e1c192209e1b11bc786478388561e0c2b6876b0f863e0a2d8c5b107894bb61968faca5d7190493e52e98ac23cfa973c66b243138a623f8e28a5cb12141c183b487a71b1c24e83d2a5c70e5c3b249a78c86269a813c74b1cde409a970c47f1eb24a8296fc0a7165d4b1e35a92c6a5bb19a491d50d387061214869923c9ffb0b6423e8669065a3ff2921d2430f8537ae2fb8deb09e54b6e1b28637241939b608c8e6ca5b307e464452d78cd64b561638686a5a714bc2c852d1822647b2765c3451c961d3c2508ecaa59f0cd47d650b797121d048794e13864a4b2c1a2866b1c260a9c14790b722bd384e3358dc31c263c52922c4cd24894b3632c85d10dcd48d65c48e9724694b2e335847d0e9a1d443a0876f1d9e0acc6e1829502694b261fe80c5248101961c58064a58f1b9437186511b8d4b1603f83b8a5871de43c152c18bee0fca95fc5090a32197295ec03f24e141b6280906ca57734e41518c7a97472e8c6388d1505222eb295cc5070a2e197295bc1b5071215641fb52918a024a4233ec50f0a2e19f49164e1583ce38540f749a78c82269a903c50f06c2144c1b19206a06711bc81952b581264aca709c28d1c254ace02a80d4a5633a5c3795047808e411a957d18306e945b672b916ca55b010c0d04ffd8d0e1f045c48e971ffa053a955c07f03d94aa60219058a54f024c06a52a58c6219f2951c1ad035e018471e52a188fe38a47d391e6a53f3a5c7ba511b8a0a446a94ec20d19394a6e1468d1aa5334a5c29c84bf0d82174a94bc5390b4a174a94ac53b03414a4e2d385d2a523142c2e9528f8d8a369a946c5030a221972945d27722b14a2602a8080a4fb1aa493e528784621762942c5030a22196a941c1e9249e07ba940c285174d49fe622860d187d35466a8860d1a9549f69078faca4f7114425f52798c5e494293bc5050a22174a74fc3bd07f617b474f86f2a4eb0fec27750598a76068a749c3331d2503260649058a4e70ffc80852718a7e0682875c66921d549be1978b60a4db14dc32d508b8e52422a935ccf7041a31928abc34b18513e9635886e48acb159426483671f490e061c09156a4d30ce46ea526786420d4a932c65f17653d7631b8f5ca4c710ac930c3651e35497e2e3851ca4bb07ec606525b8bee1ac437b8f570dc949662e080a707a1495e19c8350a00711d47a987991d9e400a92ac6a90fb543ee29c90faa4a70e0c8f5456f86ce15bc27552518a7e197235dc53723221aec2e9512785a6449a927c05703693c7e2818f1ea49b0b04727524b80b607b2924c47d02721a2c033855f03d910f6240843ca48f3b4489c5245861e0d14725874f0942490e737830f0c861b22920c5e71d8548fe003800901a948f62428e72a47319a41969239246f2e2474b9236a4770cb472584a11cf93a4e09a808b0e321284749523985b21d341a282d908fa1f0438c8687054e47b291bc32d246b3f7c919c4a1029d48c623e82d90d1548be3e986c6933748bc3218641133548be4d08647137148b61b0842108cd389691483fb1261158e2b185651c4948ae05680af004148a61fc840912813e962378fa49c6338c429791c8a44f2ccc1498afea39f31f46a591cf1619342e6a08d4f079a2c32631cc63042207e468552258cd23c82911cd53176a10a46a0522187720ed4299837a9187104c20783fd11851a36413882b004116e630485610ac50da620585b906d20f3a342c68508921a3290fc6f3243b3c0c7614fa59f4a1a32790c47909920d9c3238f20a43719e41405219899a0d9c892521789b63a5c3c484991fbd485627a845308ae0fc4909c4bb02c510b6264842c9e1319a47844fa18c963e82099c47102653f8e23e8fe29c6b11f471a4fdb89523f6a901c2dd24053dd63388f74a34b0a848d24f3f88fa3cfa7e9c47d1fa50e061ad8380a32b01848ca40d18786034242cc09710b140962438f389d8311c4812419389c63b020c0c181032518ce31885110a1a180431986fea3cf11fc8f3512f82e244ba8a1c3f507e60e2c8a152118cf6)) (q (ReplayFast.packedGroup 6 0x31b63058c44975300440048084974b08948e64b819702347c5d282a505162ea25c0cb8118da321c14a8c6898db0a341538c6c97032e045c2828f17192e9668f8ba505262efa68fc2a905460a4468f516b802200240404207a2d6081c10f820915892ee69f7802f00662ee29f7cb85006231fa9f6c3b10111472e01491cb00e5459e8b3916507694fae1628134a7d305bc81d4efd88f63bf29f3c33b01b904c6098842ca7cb04640988ec0a7c70d1c17053e1a7c20a741488d1aa7c32ed41428baaa7bf2df41488c16a7bb4f749ef8b8f051a31ba9efc2a305162eaa9eecc8917820a4469053db8a621a3c32e53d98026005c06c48c18c2e0e8446051cba39606029ebc64321cd4f5618b8356a77b05bc2cd4be7a77a2f9a9e9c33d028a404c6ea84651fca05aa9e8d2950476066a541ccc1038206fc0dc8d811506322c9e7c039275714d40d05099884a107c0924fbf8dba3efa78ec2471a113216307860d1b350236269808d1e3a1b7a0cac52d0e621d6c9d58194959732145654d39a3324262344c6410d1134662068a8c891b1234779812b02d527de4fb8c6d1a3e0a5c68c49f793ee321c1428d3893ef0a0c1458c7a93eb27d44fb84be87c71dcc74b83e2a79b0cb435486f11b9a053a9e5c2cf1f414f263208ffca5ab11f496a533782264cda9b1c6770ce614747299362a78f17dc82753c58b4e168c18253c387de0fcc1c580d4a783198c8f9865ca77f07248cf4c7598ea07046254be797c6073c5f34b8397060a5463d4c85842208341078b149597321410a8aca990b2b4c1098c84a77b07240e28c1aa7771ac475653b986820b1c6de53b78ce20ada9dac4d30d621b7a9d9cbdd1aa60a7465053b1821204729cac41f0846198a828c34110293ffe2089051212932e665c82e087c70f941f1844b1ffd3f6e0678fdb02de12a425683f108c6058a0a9c49b02a540fe3ca8e970e820b643348327056e0934379414d880e40fc3ca939502994ebe0358150a75b1af437b53ab82320db29d4c22520b14e9e0e981aca0bf417c7ba53a585ba0d5a5d6cbad17660a945c153a389a6195477053a18bbe4b0a9cfc30f065a0b3c1a246838b4e389a308c4c708ea19a47d687db24fa1f843088682a73b160c2bb8ebca07f1dcc5c4903e80d71cac0358779088e0f920a6cf73091e0532920c4c71ee5485679d82e0a28b0ff49204fdb82de485224ac4bb1fb510b6236842c877f12541df4eeb859a3baa7a6c01d1e991e761fc879c825304a48a2509f88de427a837c4db20dd423e238908e9d17454c745539b857e2e8a9ccc62f0cc53c6626384770f323b3c3cb8e6f0d8e1b2c9bf8f18a72f0cb42f19232a61f026c987539589263dca0a6c0c1029a0f8a9c9c37d07cd4e4620b8f04a71f12242c4869b0d3a3e2416f538d86fe19c4742849b0f114986215926105bd4e2e71183028f8b0aec3e250c59c960d1425090c50e9d4e262c586a2a4672e2474b92330de14e1e354830f057639ea565c21715954e163ca8f72a70714dc33153818d6e0c129bfc6c705361b2a9bec6a90d953ba67748138953b03a454e537b884a108c1404f398cea3ce434d858b05bd4de6062933a9f8b3f148cd537788ee0b143e24fc58fca03147e2536d8e323b3c5c4879926d94dd616487b4a6cf01b49b35373866a179473f86f126e31f949b7ce2f0e5a4db689c8493029d41c623b83330ce241c26e7c6711b9d43be23b90eea0bf417c3f2536b80e23b1a9b4c37d07ed4d9e1648138a6cb005400d836101aa0fc29b1c57d0d394d865c480c102a13a7674e84ee8f6711d43d952f99cfe11d4334923525f14d7e2bf935e9c6700fc719535f8ae6147284ec42121394d7626386caa6b7106427753598ac218629abc6471ea1377e6ef86caa48f16f46b84ef585a23bd2861c58d07653df623a9247082a1e648618f7ca6ab35a43628d9ea6a71d6c3d5535189c245c4772534fa1821e52821c6f70df2177c190806b02a6124c24f84eb20860f8a772c51d0d7e3b92035c72b17121de43ca806a8f7f16343df534d87120fd274fc4c51d3d4b169628794a6970fec761904309d54d2675c8ea6a68f157c30c5345801a007408e5343859a3bac84553418d62023490850f389321d927c9c6371f25384e7588445090237da40ac8151c26249c7f4879517121d04166866b065e43ca908d2110df1400e2618119200525e616982db12f120563328814a67f2fb40dc8bfea67b042c0218124a5c73f7c60f4dc99cae4b4c6e486dea48f1054277523788a60fc27efc34318511ece3e08fdf0f91022e04581350926491a3a4c7490f65419e21f8fa71d6141961bf8f050f2a1dcc82047dda0ca1d4a345c6690fba1a2c24890668fbb19a43ee4e4185b211e426e8669246e0cb46e787c10e32053c24c868b1c824b8c394533988ea4ce299dc32502a14ce63a687531fbf3a5c7178fde9c2720543328e12a66f18dc7145335820a07aa709d2fd05b2384c48b533384962ffa998c4750d554cbe48f811912a54cb63cc8fe8a657460c1bd4f9389a63e4a994c76b0f354c9e19a8152874b0dfc1fc83a49e4f0cbc79353258a7214dc75752e78c863d4240ac81525e224b20a6c77b0e5e0532962c77325913e2623084551f0b16349624815859a20547c285dd08fa4bc481d892525ce24827c2d2f1124d2056978892d059a) (ReplayFast.packedGroup 6 0x43a27d5c2cd22be3b440654a8395060d7c8c24c05a5ee11247d54a8389063012430d19317610eee472833710c205b41dd931890c305b476b818911ca406c19b886106622a0a165c2cb057a262a864c1e7219207baa41c319221d4aae0d292aaa8fb162c3134fbd97de241448684c51d3e24040678fbd064243c27dec671019e11dc7d4846307ea177c7de86f29d3f19c41988e9e97df242c6f88f4917dd518e3f1877920b52fbe4858df10296514c47e8bef1dbd50de35b94369be3242ca3e8df109a205cca3154818d6e51fe32a86e29be323f4162890b09a213cc7c7848705c237c2a3ec665121537263588dc89be337c40908bb4a8c73c3c7c79462a8f70b3c16c898aa8f301bc09854779b9a508299bc47d026a4cdc3435475981a091459f54739d9e3bf27cac66b1e7e3e547e954718cd60acaa37c4cf1dd54d3e9a78dbaa8db19c4a0e4e89a4663a229a1c47f099e4d0aa35cb890f2a36ea846d08d276d4e262439388a8d340ec47f4f438ce21bca092c03d02493b7e76f8f42a8cf05bc7cf479d8ce20cc43ce546589361d92098c2cf026141fe167907ea8c705d4a30c34107b114f624387570b123a6c267869d08c214f2a2dc7890efa4bca815c0c108060dfc8158efc99c742c48804b53996a2d4c1298ce2a8a709a444d50b38312061c0f4453d8766505429e90b29feb11843398ff4a543007c007811d25410c0618083089953312c1488ca8a87f18bc6da543d8cee15c435153c38cee19cc83ec62720fa18925f8d1bd17e148b60b68354a03300dc80c4fff898a3ffa88fc015003e04b4916511789061a8a84dc1c919693f5e19791049c3319d437e909b0df1048e01b8122826304640984df1956a23ea605c47726cd30168c2865509a6460c7eb4c03a6ea445c85644bd9e4e445c84a416982d2059c23284bd17a50eee0d791c1035a143c00383ba9803060c8b786e097df05c4467475d89a61ac43ae4b398c9e3a9a55ac119120510b608c842c93270fe41fd89928f5b04dc1a585dc8eb701341ce8073223e13f2293d3c301b502d62999030806307fc60180311802514c602852728b62f7c2da81f70eb6077c0f08a411be2301c59c943d016a2fba3adce09156900c6a2d8bdf03ee00c40cd804300722dc40978a40816b1eac5b8803f0f5900c6a2d8bdf28a6301429380b5071e06dc2da81f71be250f401f91011816421c29a8c070c261a0427e87ab0eb600c45b89461148201fca1f403180623862a29d45b17be51360fb8f869807085460147ad8eb6518205ad45b17be16d40fb8df1287a00fc0cd81f728b62f7c2da8df1287a00fc8808c0b0a4a02d452081b728a61ec429a8541180e30141ce861328c21d7c3d68bef289a13f2a30c029073a0db42138125824a005c71b5453a8b62f7c05a8a4116e22ce46fb8c04967307dca2d8bdf0b6a37c4a1e803f2202302c2928b390ebe1eb4a298bef836e074c0f08bef180e15241ce86130ad12ce601281f728b62f7c2da8df1287a00fc8808c0b0a4a38641ce8c0703c2514a05ad45b17be16d40fb80391be250f4a2f81d517de092c59c80f10169517e0fb945d8072066a55ac3cd1569516e1028c0ca8b310a4618545788c21a6aa2ac5110cc5514e0978c00a8a31b6494685daa89f029c455544d8d023002a25c89d0c8622b2a24d449156a07e45585449841e07f45ef5447a882511656081fd1819510e28885da88631ec48808663278210c4858544183ee02daa1fc1f71be202dca1ecabf03fe2ad2919c32d246550ce242899920c11d86296836d0ec20602216d43308591076023841ca8770c745db53f78e12119a1f2c37f08060f927dac5ed1f6949661de9258a15717b49fb90aa9cab19d472a543988de43a6320866921d141ee83d80caa86f134c2208655230a1b7c0228e38a86b05e440a54338efa1dcc82d54318cea404aa17c1730bb91bfe777833d0d7a119437f8166a85b05b41ab542b8d361a7c82482dea85300d40419427802202caa12c48702e213eaa11c4d3097d508605f9326a83f129c233541d86563a7aa0dc76f219916ae2d583c4a83314cc34d54178a021534331869aa82b12241dc5413828a1af419e830499f719a43794a6b99f60e7453552bb8a5e174a734c4cb0c8239a2819c64705a640ca4dbc637133f134c770499b850a34ba45ec18d03160c22434c86310d1027604e80d8917722ec45e88a49123266c4df89b70c96267a434c88310d2192c44848bd8c8222f2947d28f1b5545b66ba86811ad92eb6358916c8f4b2eb43d292ba9a2b0a946334c71851e27da634cc7105120a7c6344c7198e20a4c68a5411867203729a9c5f120c115ae9a9856aa25705c48954f798ee63a5c7bc844b0dd9503e23b8ef0a81b4a7c7a9540b881e3dcaa04c2bd1e4d4a7e94f8794a80f0cf47b754038616500a7e8c4751fa1054e26e87770ef61d943978152a80b0b845865403858e3beaa00c6a91cf51bfe8cc86fea7ff018c0d853fd8cea406a9fdc67527594fe63a082b0a7ef0f8c3ca4e7b858a39ea9facd711912081467b4e9d859e11dc74e8344a7e713449f8c5cf27df1adc18d86e49beb133c6fa92a0983b14bc34e46fd8cea1bf260ccc1d16ee309c1508c18983b30745ba829b16f5307614c82a71839164e2cc8531021a18bc2c9854f0902198268fc1f70bad2fae148829517d5)))) (q (q (q (ReplayFast.packedGroup 6 0x1c0c40f88871e36200c16d84e900ce0ed41db848110a1221e23a92750f2a1dcc96488368e070fec381487589ce19f40a588230036005406b87eb02ee52c2428c68d0abe19043424703908e4c2c3ca877317121c0a2fec819074a19f406f8875105e208c3358325058e17f439491048bfb211c3b78ecf219a4cdc41540df8cfa208c2fe80df1032504441788511095218e554820d1541037e2fe84d101be0f567b8881881bf19f40a586c301be4fcc6f88f450d6e13442fe882310320c6477090650dca528c31b85b507a917f641188630bf921f6268887982ea3c3a431cf45103e0fe4a5645fd8cfa052c1a094350749037e06f94110cfa218c40a83a481bf218c289850f0bfa19f40a588230036005406f91791679218e1d2867d10f2218c4178b5d027619fc3358dc1058e1ca43b7883704f23bb43f58d99103d218e431881890f3218c43ac67d074a4bf440c48638a26143ca0885fd106e212c41185e306be364c33e814b003600545b580d701e62cc41e48da08cfb19f4431882e90e7030c5ac47658c823c2233ec7ff0cfa115c3b284fa90df119480d476582de21e413487ea8cfb1ffc00d80150cfa0cf47778fc102de036233ec7ff028a2d7427283a50cfe19f4234847f0eca21e47518dc510e621bc43a8321263121e60b888188ecb0e9433f87ff09ca19f423f84850eca05bc007801501061ffc0a28b5d074a212c28b867f0a0e196c411835f0a26143c30385ed152a36bc6d08d93073621e23b2c3a50cfe1ffc272867d08fe1214234814516ba208c6e283210eca0c8442582c7001e007c00d801521d21a323b2c4d9110a19ac43e8895083617b41bf87650fc233ea431c7ff10c6222a43bc66b0f11218e1d28145066e21dc4318e6910ef2d8c43b816d066e0e9433f801b002a03647e084571f6d21de19b801b002a43c406c8bcf066e43c405e83a50cfe401ca418ed720360e9423a84e7104621dc44384ef0f2a17b41f150079d46115c5b18fb6979f0e9433f909d200e0cdc0a288638a2e007c43186b706322f3a88fc429155d42761d2867f1cd2401e5b184811f6f0d7c007801f023a4ae42214e6990563edc1d2488b91161ffa63dc7951d2e19a47ee4b6389a6527a445cb6310960e9441188190cd2507243cc88b10f12d8e35e909d09820cf40a283a508ea208c80d86fb08ca177c0b580bd269521fe1fd94b890af0cac734484d890a0d7c0078361002a40ec63d83b502e602021d2c3a50ffe20fc43f848709be213442b8b63223e21d25b1c857107e3974425485790fe0e9441f88230a26006c28780150dd6401c9c294bb01ae215c2fe85ed018a2d8a42bc83f200e4b14a5d800f002a21fc0418823270a143c0da9203151a1fb442b80710fe51fb642b87ec967b031459e54bb90fe20fc80394b582e63e7a962c87f200e4b149d7c17320754b1643f883f090e0d7c0078361002a4b129c2c48706be003c1b080151f3e05cc83292c5876652d41da506587fe0fe43f95007909a20625aec4df06c610842689006909b208c0628341107e21fc24384df223e0054287801b074a037c41185130c0e0cfc5ae884a874b213441792c520ca20fc411938529460e9441b5385a58a419413c87ea874b432c1d252c5a0ca21fc40c801b002a03648955065907e519c43f488f84d620da43fc82f109b20fc426887f27fa212a43fce9f104521ae1f19384909b20fc426886b10fe208c1fd84c50ffe39744388f730f2a2e249bc487f90460fec3ff886b275e223a435c82307f613143ff92c51ee521461fd93ae909b20fc41190cb10ee52ec426886b27f617b4428486b904620fc865887729764fec865887f08e649d43ca877310d52136426906521964fec43fd3af10fd21368659065109952ee86588771046177c8659065103d081e239905b0ee6081aa5cc5ed07bf13141de83dea96f038c59354b58b1e0202a59c3cd164d4ebe06285ed066a4eba7eec3271fb952c60608b3ea64f0314993512b828a44aa5aec5ed06622d72873c28106112dae0628b6a887f134c1af800f003e047421f488b8c8221f2443c8951116221c33582cd07f619048734c5d99da083462e52ad83c24ab2a57c2c51df952b61af8f8f1b1a0d9c4154e679cce4df2a55ccf703fe35c2a0dd41b0e5152a60b785dca187479c881920ca0ef139c0bc4c7b86be0d8424290c290af01bc036885698b7122416e907697070cec916470198f61c0414482931705081e3ca9274831f063c1034aeb95d6316c0fe8acc9a2b27dca548d1518d152a64fb829b18d1303e14e8c0e8e3f131c38f476b8576392a38fc4c329490e96007801f0036005434687eb103e0b142388efd00de0d9c38f876b0749529e1628138a94b0d7c007801f003600543469185108d528e1af800f003e04748f3511f8cea447aa50c4d1293f1adc84e549d88e20c3c736511fa036447a904c327226942762728145213931ee3809209050e0a4463d53cf83c64f3a867c46b02320afc867549b88ee3d3aa4cc4b70962119a1d3c473074d2bae10781f915d5525e5648ae7040a2c22902c4ad240945d635b9174a92b0b4c804549389a63abaa48c319062e176292fc5cd24bd523e021819aa91b121c34d548b86fe0d9c52b54898a7e4e62a43c1df24e152160718a228ecf2b240fc8ae687c30dfc1b383bd074a1d9c1f05319859a) (ReplayFast.packedGroup 6 0x5c5c554d791a2247c97c891aa847107ca1154d591ca2ffc99f81c11db630faa49ce09033600e407c4ce784223432671d28118c91b5636c86d50c6a3d1a633cc670422345a604c03119c600c46044ce383f22fa2462c8c517d2083c55f4cdf88ea13aa66cc039239a440434e4b9f89a63e1c67194929733134c2224b97972e2e64673829519b12e5e5cb8b9f050e337a5cbc2a105122e5a9f0c1fd03fe2aaa99bd05921354a060fc81ff193947f60fc820f15e938ae2d0861b1c5528068fe8a00a327090c6454b8b801602e2500cc5703fe31da4ffca5903fe2e2a4ecc9ff14022762430c21123264a044304a0fa7c24cdc5c74a0b84222bec1428b08940308445058285141d27fe4ff94d5042e2802a6ac285043a282aa69c21117b153462a78596a99f025c71b54cd95ae07f463254cb806e0472a64c5711ca5531e07b80b0a98b085c63b53b3a766531414f82a1171d53165da82a918f9530e29a87b0a98314fc8434b7f99d207e40ff81fd18fa353c2518b0c9637075c76d4a59973a08445bf4a2594b2084410b8a2494b329641078a2c953b03bc0728a9c959b2c6c1088acca0af415c108820f165d44667f393b1223152fe19c8c2aa97b051418254bb9132233447c90a111ed38462868e108f0f0bfc3c38304a973397417154b38cd648c2a58c2a71ea13ed60618fb480d7031403552118d7a48427c6c40f1f193aa67548f5ea91b0c9c87a4c059d2e38bc6024ca1850a0a24650548783ea424c0a484be93070b0c4c1420ba92e082c10e8c569a73116c69c545ba33205aa7afc4890cea3d7aa2ac45b1bc23b329e1d03727861a8aa0fc2dd20921a72a0ed20d1eee38a2784c33d1e1128ce5198a8d01ca2cea519c0e701de28ca4c1c2c5059a260aa0cc523039636ca8e4c50123914fb63268634a7b74e5434d51d383160bdc8e953bf80622afc604820317d14e1624184668d1f1b84372868f0d26507a9b2c48907694d5e29d822f0f614d4e8b28a7aa697453c0905017800e405a99bcc7d050e31ba7f3c0091fcd4bc624192f10cae1a6a736c4711cd94c8669e834d1ab14c6608c8924a5e70b4c08c864717654bc629985311d5d3f2e7e5816a810b002c04252e182f230a2965c675090e409429886a2a5930a1c5e052c5a68a4f7295cc05d22914ad60828cbe8d7314ec35c52a186463562943c30f11f53cde2ba818b0846108479b527b836e46f279bc5a71e6d496609b81e8a42f074c8e250978846108484b520b83d2221c4725207883e411a8edc41f08b2113c8ed92ef00760ee28ffc1e903de015c7cd51f782ba05e28fac02b038a06428e8c609250d469607a9288a2f307849d5516183b247422b4c03b23b5109629181bb0a9215a2091c41f084a048a892c5a10c01445e02680e500e5426601e9098a1131b6484450e9889e49ea58ac1fb162942760fb81ff0f622a8a84dd32123ee07f46724ad395a6083c10b81fd18c12b4e5628ad303f22bba562c1ff04222b124cdc29f133540be238902ea11314dc9ca50798a02140c2ff5077802a006c06a50659a26095466b4f0b88da3c2a81ac67b0cf2497a638c4a907dd31a66348b231b1a0f2c6c843e989c211641f484be98d331a46cf83c9165d31a61e394b2971b026c06a4b859bd60cfa3d2c7a5171a46945c2829f177d27de6388c6913ed34565d08a6f025e33a2638cc711a292e363d291a5052e0a6c5c65007871e38e27dbc4d123213ec617e91fe81d7008c07580729bbf13bc2638dde8ecf1d9c10781fd18ad3c260a290789e070dd483594189d33131c23a8e991fe121c632092f28fe33c0c438826d0fe13c0e13582690fed0db61ce836c918303bc4604195805e0652308c6a90c211a2623786888d1711d43454b3d89962cf276fc47d1f611f3e26687ce9cd3052c83b4169867605a23b0c0330ec137d623f8df49c4f083c9df44ed898a13b2712c1711dbd37c633a948c9b8303c495a4d9387824d4a65ac1e527d931d60ed91c2989f18ac9ed4a9586c62a52625c6c325e1303e90380c0979f482c0604495896a1252502c039290d16c61188a04814302842d84bb7a3ea03025b5c26904be23f21dfce070a16389a1aec35d077d2da616092ca96bb19a490b4b3d88de4492556c47d2069022e23b808a954f139c7124aa188de4d5a54ad365018125e616c897894e313445db4a63899e4b82376c04302390f963768f0307c9297e280850d0cee15e488b866292db01048ee90891c71231610882171561225614882951941222e63b821715912226444888b039e0734531488b9112297c0e88cb4911306f40df81c114e1221e44381b9037a31d2443c887038a426a443cc4b039e313a43ac5a7017521462819454909b45845c7482387f62312401caa7155a0a2455245298a52468a3e7c3ff24b11c0e444860b0c1a30e233ec291181d17f65ff824d18890e964b789690c8225b216dc337019e43c206fc3cd1ac1035e19a8fc48183037c1d2835f108e0b6c41780c10c6e1904906882a8183030441183a50cfa0b6c41780c5103e0fe41bf87cf0f024bcc950882a818317f416d882f01be211c33e814b074a19fc41185130036141c00a884d106e174c6cc85bb01ae1fac0608b6889d311bc20d84d906fe516a16dc3a508ea208c06f884724ea1e643b783fb099a19f41af800f003e0d8400d801510ea)) (q (ReplayFast.packedGroup 6 0x32ea37acc7d039a06f452d81dd18a50e46002834107220d5c8bb80f709160f6426986510ade1a3e47286458c7631f40e68a5a8c77071c0e28a728adf1dc42ba81e703123d1c3c6454b83f63172275c1f919d90e460028391091749ac0fd92d887230e4430d85c50682122c47284eb0ca20f642a3d33f03ba4c1a275c3910d862fbc2e2861b0916462447283b10ee2001428e85510aa64cfc07983f51321122e1d88771026e15d432891890a390ec61b0836307de03021c8c6e10d2a0b8ca6c813686bb4fd488581fb042a318208fc1e113d102a60c38b15033900161a0868f000a02a4848831902e61b8496284d307b20e443b8835d159637f48ba834b023e151c2c5819c872302a4313435d81521a3c71f8622823f047c10982151611047e58082171a6d02a679b839106320d440b980050d1e047c20f84d30151047e1c8831906a20bdc0b685c50d1e07d400b8011025a026c00490e102e6172c1ae800503160d0408f848b09d6186c2ba858b01f6450c28e8ba5076218ac380891689d71714347839103ea002424585cb034613aa2a3c2cd12ad13ae0f487930c49122e18c90e10d1e0d041ec85c503ea00242e5848a87231a3c2e281f50012172c18c86b7002e027c79b834b0606388c37184d3026e067c1a083d921c200140b98011035a23c41c8809b01f6021c785921487230e440e08add041e31321c8c20d04260704561435d86c20d8c1e880c081534b142e286b706320d2c17b90e103ea33cc0048fe713124ea49cd406b8b5a181a002c68f063242440b694d500d618dc2e294110b9616d423b8341098a0e441ec835d000a254c05484eb0f2a2e247eb89490ade24f49978fb2815310241fd893d0ade2522002c5b508ee0ccc33890dd0152253c002840907f624e42b789448153437426285c50b9611dc0c580a910563b347b094e508124daca7188ef07bb0b7434e40a98ce20ccc2e285cb0b6a135c0c5841b000a1024054856f103e3b3457786e3095245c47a393ed04fa0f44229837d0d3e1d8c15c874505650f4684283ee815303045538ecd1ec1001620d84c509ae13ac75287950f2e127c250813d027e2e2474b87890e960f440a886f506fa0d6c1e780a9017a014c2ef854b07ba0d9c1fa882100090d7626286372822062c3ff88e311b20d7446f8ecd1ec22354204936b119a0b7481b435d883619c43fd84c508ee135c32282cd019618ec39187950f2e1e643c4874b0ede3b3c79f8f951dbe151c46a835d085215bc1e783fb11ad0e464db806b872201aa2b7d2531f710e46262907a80d71a3ca6a94110b6a42440b6831908ee135c2b7855f00d6325446f893912ca1314204867109d61e543cb8b890e963a1424d849f0f120e441e74c958d1e42441a0818b06322a0c1ec816d29aa15bc2af806b0c4a3a3434e813702063254553908508a6515a64acd67041a3252842cfe521260fc2746c68f0c4a3f943c985c503ea38fc008800901f6440492c808680d71714a0885cb031601ac54190cb09123b347b08e53070a50545cfc569076501ae31285df0b96237c4b2883f06662e7c3e68945220a0fec0354b9f8ca253844a7456f8d1e5354a08909102da0c642b78f0b11be2594199883f121217140c594d71d1a253c328848126be2e7c870917e9e1717142e5818b06822a0c2c490cb07b218947668c5b020638fc8bf456f8d1e53542e294110b6a42440b683190316421434794d5282242440b68319031615bc20488d5127a539484789108adf13142e294110b9611dc0c5856f09d61e543cb856d271a2a0ca748f0b1056539aa74c47709ae24cc49e841b0ce21e241be91eb03e9539e23b84c509d61e5c2b685cb26d63c2c47794e3026e40dc32687cca71b13840c58939107e3c2c577894f083e134ca43508588ee135c1eb80c1098a2a9c93a83bd210a1e543cb8b890e960f44a7394e92992237c49c938d12c953a61098d62a9cf084c6b354e592722a0c499456f928a24c454184c50ade24faa6ad09106325352a71c933129e4dac2c588eea20b237c8828944a9bf438c0cf54d58d1e062c1a086230c4e264c2d68fe50ee238fc07d91cd15960f6440591b98ca21472848c68f1e6e188c7f28e3f01f9421623b88ff09de13b43cc89030ede2a0c8424f378d1e171487081f5013603f24f1c8c529a9122e0cf9180876347342e2818b0762021c79b85751e8e0e3432883d90916278c23343b1a39a4d7c1d883ab0846194423389e307b133ce0fa8009290e41644f1468f8316173c18e86e10d6e443c9f9941127de07cc25484c109a6537c2e7831d0dc218dc34789531d1a247a347c31d0b9e1b8431b91b90d1e236484888d08d1f1b8431b907b0c46189c4c9860721aa33cc1b0801f107e04b43474cf38c6e532467994e1a11e246aa6fc95b11b618dc4a5908f122d26562648f0a9327188c2a686268ca3134c35986510dc52646060935f1322340c6d08255199126464c9899508122642a6ecc4903f63132651c20d03f2328aa6dc36107e20302a6cc4d3258b0c648fd4cf5831a4b1442f4cf3a1ba253a678c3fb12892bce5798b1703fa33d2579c21303f62bca58ac5750d692b6656c8af183fa07ec58c4aef897245c435a4ad995de084c578824d15b12bbe679824d19452ba65748aef03fa2c52577cae919e2084c5774ae9842a085c0ff8ae89717) (ReplayFast.packedGroup 6 0x33c07d822d063e033c14b80fb015e1ef408e863b85d2283a161c2b904ae0b6c2a3831f019e208409882971fb6239c03a80fb045a02bc0f787bd0b160c849dc8dbd134226747e889a284af18ec16180cf052e0b6c41081310a8e0c7c0db888100ca532c07b82df0d1e21ec4be885d10b60ba44c881b9168631e412b8c56932332a45c8497da79e00e40db87bd05d249c45a981c11935019606780fb015e48ac094806490f718ec06781b711020b6c16f8547063e21ec4bcc1c5110d21ee0db882102620c2c06782971fb61bb411680fb007200843de927121aa01dc19084a91c26245c1a287531c5e13147508f730812269231dc0cf036e220416d82df0d1e151c18f882102620a5c43d86ed045a03ec01c87bd24e20ba4164890f0c762e5a43dc0cf036e220416d887a910347140d983f490f706dc16f8887036e0b7c0e2485d836e033c14b87bd228202bc8e2885b8472186c443468f85b6151c18f80cf104204c414b8229044e088417780fb299601d416f8627038a0b7c50788e68a8f033c18d854703ea424c2f883f28a8f0c6c16d88210262033c14b885b01ee1964010803f0636196434790c905c2162c2a381ea8d1f0c6c067829705be21742fa85f1238a1a3c43d80bb0c3638dc3c893b311cd21ee16f86b71402189c3c994c90afa39449b1851d1f820ba49f6485d819e0a5c42e485b8636033c16d882102620a5c07d8075237a517442d885da2820fd4174846107121b54311485b85be17d42f8885b0f261d9c47281c52415216e729869d0c362b4c0544821819e059e2fb833d228104c616d816710420514067818b030e06347ed80fb10b60c7c35b8309100e2b4c28a80bb102e0c8418f8067268a061c0c6830b101e1c0416f93e300fe110442e887b0262220242ec2cf08ee1c747ea485b8636205c4078849270e210a410c187031203dc41081eb03ce21562c582e090430b7c9a2880f030e06345074167819e059c07e420b84163394a4b820318ed059e16d80cf1fb61fec23183f10976059c410882d030e06244bc913705be25f4443885d10aa216c9c3885292fb061c0c68589038a4afc1b8885292f30c844bc497b881243da4bcc30b101e205c40e84091d39208618d91888ff7033c7d447cd819e0084094921321a90b6e0b682da8f2725e46de454b8a9608341078b168a97321c1098ad489d725f4204897a840331742a5820109d5152e2a58c808f1b1e3439e821113351e36142828922d10dc61b88d1b18de0a7c69a473d958e085c63540a9838a2392002c0a9000a0c742e7823b015e1b8490290fd0d6e4fbc18384d3118e51f493846f58dea0a0c96446f59a420a645d540a9863202a231ccc4705522df21b8cca118fa0a4c6a942f98c720dc2165c5cb230a3b340228f611c71043e6218ac1079a30c2054c10f015200fc0afd05922021b82054c73d000a043c37a80a904962d040798bde815302a4002815f05f21bd4165473d800a02a40af82f90dea0904165c2cb29b91bd600280a9021e057c17c835d0b96317c10681f90dea0e3c8188ceb0732317237ac0a9021e057c17c81f9041a001462f86090c4a1cf437a478992da0eda39ec1c90a4603841258b4b01e2299401383908deb47146514659800e004405c4391809e152489142f991ca0be40e481c703722a4439e8ccc85f332640e881c114b61cf4629415f81521e4c09b865100b6043c75d93dd17160a02087c0a9000a0e44884810f0f12194437a82f91b6a1e3402d8cf51fce3b4c32c8433087e057c368914b0ff6187c0838559078b01d40f5415f87220014884810f01521e2432882f91b6a1e3402d90df1da610cc21f86591fce33d4269841f0dca17143e68f47078a446425f8007001601e40f58e3d025a05b40af83528ff71b448a5861f0aae1554a4c478d81520e44002910905f21e2437a82e285f3482c3c982cba38a1892087c78d000a0e4488480a90f12194417c810f0f26473c16588e48f2707a40f7873d80ae151a087c34b19724f74140810f27010be61c88005221202a439e878919ea1944269878d0b8a172c1ab835319720b8c9ee8fc905020be400b800b003e1adc83387cd078a43a23c4c34107b20d5c09b87888f1b00141c8910901520d0422083d9274a1e26472875b97da072461f473d800a0e4488480a906821b8430f873d0caa0f649d291c513c51cf6a6c834107b23cec1ab4391872214fc0d18039020202a41c8853f034600e460080071bfa001417f834b0a8e07b2399c3070976536c70b43919f0e1b8495483908e471adc183456f80521d6a1c8cc010dc202a45cc81370722151c00390588a8f3e6c31243918dc2300405481ed00f2416214bc36329b507762568306815307740548771000a2c6c8438ae90c362b6208fcaf119ee084c57a40a983ba047c0c3877106820f6426986511016067405485751e8e1b9208fd1cd06ae047c08041dd800a0e44884829711ca151c14b81dd000a0d2c2b746f599ea2a0a2b7d1c304a50a5e0ee80050722076c0f281010696094e1298cc10486329a129c241049233e20eec005072244241a080e106ae0f6440584d30ca20714472856f01ea077437a829718ca2d1c1298c52852f0d04304827b0e7a1ccc391824519ee0a5c57a4723953e2d6414bc29723e91bd6674863b96aa094c65d41c58dea18ec0ee81c50372))) (q (q (ReplayFast.packedGroup 6 0x1c76162871d27d5268e2e690da892f1b0c9f98bee8807136423e903908060dfc38c8773092e21da4d0c5ed07fe48747f847fb866a1fea0e2c6b709a207124cdc27d0cb126460a58175189516ce1e085b2931f0c844c0c31706a11ea63d482368fc74c0c07f462d8c5a1f8c0b8882b9d46115c27d47e38c5a1f8c4158005114a4fcc12f890290572534831862d0fc61f9e2688f708fc723644a887e3130222944c78953215a1ca43978ecf0fce4b3c4a7882b0c5a14f409b8c0311dd263e05f862d24d237ac2ef893f212a0ef41ff900e930318b40b994b51302253c4a98669259e1f843b78aad12291f8e4a6906311b218b40b989510fc640ec49947e3929a18b40b9898112a616ec20585e51cee1f8c3dd93591f3e253a415c62d090e2294413882b126601bc2068efd0572095c0448a8c931726148644989870a181a4c3ca9f01ce2c9a2bfc5cd0afe189a4c2c007284d260619c8355026e52e2345c6751f5e47a2316c68b0632252c23b862d066e520c4528dbb0f323b3c9b3888111dd18b6345941112a618b44a5468b92a213544a5847713020fa4345498192a2252c46c907112a6245472e90e5129d220609b835090f7103c82f486f9d2e3b52436c317221d219e25484b90dc521969b390b526e9217e34e86730cc521763e88e97259d216e2a686a28ff751dc7cb47a38f4650823eece4d25ad1f3629a853f0d411ef68c0876da1c2122a347c299054e1c1a345cf4f12a5196619182b289d70c9c23b834509d639ea324c3231a7918f694f935a8833106482f462da0e223622b7c31727a513ae24887dc896b21bc77743e98d7a071212bc58b278507160a284e5067a406c69c8dd483670cb4354939f0c7a1924167874d0e9e1d4473e8e4b171248cc7378ecf089219bc09e813f02a24df477481350b3a0134012870482af102c61b413181423ec2054c6a90ce20ccc74387df0fc239bc3a186c70d964dfc898409d8bc61aa426685bb077a3de43b687d125b501d602f8459097e0fa404e40658c1203847ed80cf052e04c412b816d015201940db868f038a055c0d9807501f612d430d90e103de13ac0fb85cf2456012c86a838b05c212a425c84bb282a25b433f91f3060e388c32c93190c5a2f7453082a514722e1c2b78b348c5b18b45df46598cb218b46ba4659861e256449d931d08123632316c62d048a2d141548b368c5b33ac62c8a6510ba33b2275c0cf052e01d40f580fb071219640da44b5819e03ec1c4829707e6450c25484b9078202bc25a851d0bb61b8c31793dc896b141429b8281170106ce0c587cd036603dc12cd109046a33d20d9c00d0c5a03ec2c592bf0b9e02e20abc0cf052e02a403281c504ae05b40988fdb02ae0ae40d9886504b203dc316855f0c36162c8a0887b10ce0c84345886c84b3062c884823510bd06ce0678297015201940e281570572095c1c4816d026201d407d82e10b1607ac0d981a5019e0e2414b8fdb09ca06d48708007025643541c586590f7a12a425a84b9097617341909455060e119c13e8469122e1aac9fc8794838b061c251807501f5055e03280cf071202a414b8157031201d40f7861b03670fd41c581b482af07a40f3855f0b16019c03a8e3510cd019606780a904ae05b4098829702ae0b7c34781b30c3647144c080650ff6239a0d9c0cf0d1e05b416f82971fb645046ec83f502b606cc03281c513021fec27582c516a232cc12c8d468ff70b7c3d282bf1c462e8a0e2c0cf052e0fd40d9806508c2114c1f984b51bb20b7c272852f29a21a7c711939b03891a3e08e94cb007a03ea0e2c2df038a239a032c18700ca4a521c4c5f5269901960c1803900c9055e0988257015205b406782971fb6139434787fb11fa173c2e6888122820fcc6ec83f50c4a055c0ad84b50972114c230838b0712534479e869f0362388c8ea830710b6019411294cb27352206067861b110223a44c0c887111200e494a485b93462674a4d89a08ff704c405481f703063ee4245468f84ae05b416f40a984ae04c431387fb0152033c07d868f104300fc9d5468f82da033c347885b11ca098c47e40a982da03dc9e78acb047e0b7c05447fb8c4e095c0b68131019e0a5c3fd80f7299601d49e781e5159608fc0c6882111fa0b3c5d147fb82621fec0c3818b06ba08dc40347fb819e03ec3138581052e1fec0eb8065210d21ee067887a8ff7033c07d86270b16095c0b6813110b61fec43dc5f707ea0e2c17090c890b707dc1ae90931c7e0fca3fdc6270b02162c067829701f616340db855f04ae05b47ed80e110b602bc91587fb06f2012c43d897d859a36f242dc8fd10b6241448682cf06561a2c484485b9312263c4c5832b28f61a2a410c0f700ea2b2c11f885e8ff7095c0b6885a8f9b06340c38b808d1f033c14b823f046e03dc0c5888100c90b0e23b8eb684af033c16182568a8f394c37042578262033c14b87cd0ff6118c1f884b909764752098c0cf04ae0a5c41081310f9a0b0e07f803501f9095e06782db104204c414b80e10a8e0c7c0fb825705861a3c473807501f608cc116922b0096216c0f7858d016a21ee6a08d4914e631f442ec39b2395216ea3e82e08d1f095c16d8547063e033c4108131052e3f6c42d807501f60194347823303b6189a42dc85b130a261ca4d898090b723dc9c388f885870afc161468f863e) (ReplayFast.packedGroup 6 0x2c6403481950eae12a49f483db1ad23e3c2bf80fb1686326e1e48d6096871214823837b047e475c6f590611c5639ca0cac069032a2d0c53d470b84560f1c6b8419580d235a47c78fc916320ddc6b0839b12660f1c6b8804b024a2f0408c8910809f06543859116809735a41cd80e103ee08ac1188cf71912071c8e5804b009e091c65f8f9b1ae50f6e03483db19361d5c81d84cf01ee35a48348b1899370f6c0348b439f922c644dfc0f718510f6e0348c9b090a1d5c81d9001099e35a47ea89bf01e602bc5ac8ddd24420e1464a822b1bd235c46b9861507b6250a4dfcd6916320f2c6b88b43137e07cc11a4b438ba64aec5a14c9b94f63f2458c8f8f1ad20ddc6b0839b126e185c30786151ada35cc6b8852f0a9a4b4c2d090bf0ba501a60349039114d01a60348c9b016e2c6481c889b023e460410b8039275235c264dc0691fea1d5c2678d6920d22c648b28f87193541a684c83c91ae215a46b04ff580d23f247fa50399f2a35a27fad429163101a653d8069016e2c64074889b023e460410b8d710a76169c2ed8f451f9101a60348b191ad23e1c74ece9d19ed3e1e0f8822b016635c4020908c90e709a413689288b0f22841b388a480d329ec07485871f9212143ab84cf1ad20f2c1e48d711ac2171c8238c89038e2264834858d00d211841c2862510e6406c303458794f603a405288a92086099c7c3889920721d5c26884cf1fea04dc11f81ef0b0e3eda81cc0e9115240e46b44f879ae649a47c340df814a35c406f823ea15b226403788ea81bf37dc06f5099879635a27e4cf8f1f9235a2848c8a900de24da846c3c71ac13c960d98e451e4a4e7a7e4c3cb07923f22833c6712475418e05980971929417e0618922a0b713447d2504384da09ac44f50398826102c45049c187fa102c4e04e79a6c239e281ac24719ed3e5607680e701de3e52819c8f5287223da439d03310e540ae44c88ed205623aa819c0db16b2406605f80c5114521ce46b889701b621ca807c8d506ce236274ec241048a091c74e4ff5a08e35841e689bf1ae13f76495864112493f562ec85bf1ae13f266b892ef1ac13ea6266937c9f2b2d649a98b189f0f179445745bf8b7e241c2e0895e8b7f16ec2df8bee94b34bec4ac49bf987614ec67b9191048e35ca4b7c9bf102a25ba4ffc9ff03f229627bcc3fd1ef10876612821d17c93dc621c8dfe9cdb1aa4736486f841e5312365c6a910de1b2a7b0c505288521be43787d09e7b04745074f3b866a478c9934f378b822cba798cd3b22ae3562794c6711eea1d1ca044dcf852a0a84159497f8666373a45fc173240122e61228b5880e325fc45c8071117d25fe037806d12fd3c2e2f285ed1361393635f8e4c9733001c0cb8b989dd3041c8a7409d87fa027276eceeb0fc13b562f683ff0186487a769c27d1d7b19ac32c4eb789ca516a753c55f24613a963068c9e969706645a54e9d9ae63a3695a8b589d0b456c50746058636173c3024e7d8182033c14b4e779c7208fa0d4c1a9056d10be2378641085d39c60b784b49caf0cf4728c9a3242133b6676872a9c9b43641824e3d88fe51ba6f6c3451bda4b526fad0191be9298e23f84cf1eb202cc7f38a6287bf0fec1ef4e3586664232713c3b122852a4635b8a9093070d044c14ac5842e2b121b6c52106d92bbe35e8aee9c27089ca674db7804e50626b3c67327d921d611488749a7301749d34d378a46389a492c62d1249125625784949a4317cc2f785f70182147268dd04f0bde17cc9e380c11ca533e623e8f9499eb19dc7fa45938d2a164a679d0991b6d21de23e8876886314fc21847638a6e514224cc11920650e0686b80e52909014674784990cd20c9c37982d909b611f41318fdd0bd609349db87450e821c843b187c11fa6014491892d5072e147c1c04ced8ef23172672cf87218532ce2f694631fb91bfe0a286fe8b6717c40f985b290d7101c2f6886a99533d6485882389947051435e833d117a2d8c9a04ca18bee4eb481a862298bb0ef462e4c9b96b232561228cf6990f0b8469e4649867a1922165c6550595318633a8c610c9e3a9c9fd4c818d7e0c0428e4c79a30a19541af82cb89063cb42698edd08820b2c35b808c98ef0a1c60b49c59392416c4e24c6ba30a0d7c220865509a6120c33a8f6f209e1ac49da92f10d361b8c2d08e5705d24fb49a2851c967319d49fd8f5f1672318624186570afa1a6a62ec3f91f9d31662fb93fa98af4f646e54c4d8bee413201ec03d0885309e73e834508923cc25efc5ed28c6466a5dfc41f264a380221ec4410caa134c20f84e5028a1adca1b86e30dbe0c6c6ff82cb0879058e22b8162934b269427a43e188da0fe41f04ba988123ca255cc6770ce6497a10ec21d15712e962c484891e252e6603c90c889d70b142754b9788ce38f49ff45958d3e16543514b918312061c0f3442f8efe10ba5c3c31b22412e062c6862696a717dc6ec4b4b8a0216049414b47884e1b0c3259264968714e41db4b4196ee30842148c26966b05fc25a4af195e23ad258dcf7b0b923c1a58ac33d1ba92c0680d8af1867a11947e04aef867a2b760a2830895b300d45d480b2952348148ea4a73846e208411d4a65846e4af411d4a5b8ef24e4c7c24a39818a100482149e39ce24bda288c50d0a2126de75e904c934b12b40b146018186465a288c5110c01)) (q (ReplayFast.packedGroup 6 0x4a24244803b0765285e01c81a080b301641d949e18906193c34d499d8b4e2672008c011218d26fe2c58102936b27f410789e0933b1adca4349978d6e508a4c4caa9162210a458b48c19eae3dea45cc53718391efe2e88b1a80bb03cc02e815d254d1e260fb81f48e7f025c399c0f721491c2e01c92708e130434233419d833a066c28190e28cc31224a0a8e73131116a60e38e2c8b27164c6ae83a114e9164e1cc839b14f1153e2a485230ace44548cf41cb8a46072c8b98db68a57107c9c245298d661dc42d444b7840e2512212c92112562494961892287b74c3449443cba23a2532016d04300590eb641093cf01f50e7e3278e42872b40ac4664387870e09a41318898870f23a4132889e86f714342aa941683cf138c0f390c9232a383a1bcca5f0d3909ee4dd899d223a26d20e3c4e527ed0656384816a832304645bb40eb8a9a14d42cb40df968a2d3c1488b368097012c53b80e7146902d622d84b70ded01a67c79046809f0e3c1bc404b81de03945ab402d915209a449440238046013c025802d0a7600e40348d6d1ad23e5430b83cb016a03ac6b083a901be067c03f889b1152047c1fd8625210a228a06fc195005902d61e58b191ad2037c0114069805a008c02791cd075e08c40758d60805b008c0278c891ad20f2c58c918100560f246b083af1cd635b41c786171a6e072489487370e7235cc389878f1bc610947464027804e1c446db4023809e012c011802d163235a40c88069076e0d7c82384811ce60ee41c28195016a01cc2d3811e832b0e54027406994f6008c0168b19009e065407d81c700d21a0c08f40699ad2013c0e38dd11ae6183c011802d1632064403489070f7e35820e3c023005a2c64027853b030e08940348cf71ac20d7c82382471ae6186c2a691910ca2371a0cacd69032203a4027804b0792103c6b088a9008e163494a41919bee326a05ac53b030e46e42ed407387f62402016c37b004729ec0278a15142e32240e3839f01c209ec1c78d6900e62c648c0802d0046358439b835f0a7234dc8cf91a71ada14ac1d68d750d4a2f049ee829d031a18bc69d8695021a19842a784350a3a0a040a38dfe80e729ec1cf827b071e32240398d6d076e010405a81f71f22122a05ac1c7004e06546db4073809e012c3b6838f1912071c0138a15142e02d403983871ac20d7c0ca91a3032214ac6ba86a517824f7414e818d0c5e34ec2c986950af6371c94541958e6e1c340ca438781c20e1a13dc39f01c229ec64481c71ad20f2c58c918101f609ec6b683a11a6e008c39b427ba3022c640708c89038e009c02583db11d6008c47f840f154e1cdc39f8937019e064413d910d0b16235449d930112710f6e204804a8797013c8708e9c873f29ec64481c700960e7c58c918101d222641e5838f1ad2008c2078737115234dc2c68d6c8797012c45084091ad10e7e6448a7b009e012c05b81f7073e35a47ca83fb081e228c4548383016a1e221cfca7b1ad23e541ed88a0809f013c58c90991ae1013e02789bf009e45945ac803520c5013e027837b90b200fc67b837b073e02ca027ca7b1ae2322401381c7042214a439b870d0796013c1c78195a22e06521e5cd71016e08dc04b80b3008235841e38d68873f024c45c40738a5e35a405a85d7207a16946b990610c1e01ca1c3c1c7239601340ca40b5838e186c2c68d7311ca08ac81a407387f6265a027cd711ad20f6c1e391171ac22d6405a8c291ada189c07988c08047008c389870d009e02aa000c00100e503ae0348b18805b2c64074802d191246040e3818123961cdc00091b280d30f246b4404f800203aa025c0690096013c1cf83cb070e01fc478870b0b6232240e481b91ada32fc2b991be8e1735a46b88627078e0ebc6b04387873e01a41e5804f009620b44178a7b0e161ccc2c68f1b0c4a477429c804112da16841c283870a3a1afc70b86510bb608ac915827f060d1cce47885b1038e3222385ca7b073e0f2c0258b810c4623c40df91c5197d0f2e1cf804f009620b44178069126a1c2c07880351ad248a41c483cb1c7235841cc8d6d0a5e186c35f83f51c4e01645c5822b24be09fc39943cb9ad235c431383c70795284e29c90308e1729ec027804b126a35a41edc3a1073635b41e5c0b51ac10e7e6b4804b12aa013c03486150c2e183c6b88d6d1ae614bc81e822b19ee0dee122819596b203cc614404f809601a458c804f032a01fc03b88f106f625546b483c91ac20ebc6b686250382279c65f437b84ce23c20cac04f1632012c034819501f60dec4828de9023d0dee6b483cb1ae20dec1cac2251d390dee53d8c89038e23c42c693350c4906560258955163235a41e583c90c2e183c6b88d611ada35cc29c91911c5650441358926809f2c640278d6901bf0f2c1e48d711cd63582027c04b126a29ec0278905230237dc6b0839b1ad1013e025804f163201a406f85cf12b229ec49a882d105e284c6b480fb24520e541cf80cf1942236c837895a809f012c49a8955081635a2025c069032a40ec5a180f316b23254034819520762d0c07b8a7b1f1e012c0928bc1004a03cc5ac838f012e216405c8c890082071c0278d6080970654034903b16860f6c07b8a7b1ad23e3c2bf80af06f6358478d83b70e16012c5394b439ad23e3c58c906900d20f6c5a180fb1d3a37a604d8fb89687) (q (ReplayFast.packedGroup 6 0x54c0fb831f08f209c485f892a88f342fc45541538cfe01346f581f702a644bc19c941101b6097c44b88ad289640642e0832f16b61d8c5af4153809a09746f581f7063e227c49184d11e8a1e141de866b01860fa44908fcf11a611e41bf832f02a51786496905112c510be80c931286d309cc13888a884eb19046db416191b2238446e88d52916235a099cc0d04822ffa026c133009a1f4c4b3891f223a3e3c316413382c2013409994b504ea177472c862d115a447444e427582c201340998b1b296a225c1b48319069a0d24456889d223a18b45318317099e52d444e84871136339419982bf0f02083c639413382c23e7c136842f04ea013418c80e106d2424448c81330c5a37d453183170bb2241c6728a24885f09d4026834d06d205847c780e1090e18b453f842f00de10341b38133101e204c12b85e0885f0384243881f103a24440998257085d17860448a8484eb013418c83690bc209d44af45e1809a0c6449d840d123a3e3c4d3862d263a048408c8bc684eb0c5c13a8bee86d301340b08b370bc2396418b949106d1178602693af06162f2c3ab84cf0c5a1784736889c8bc3058459b804d069a17843ab9433186a2f2c60a84131ed130d645c8fb6982b01343ab84cf0c5a0c6459b8acc8bc32f2c3548b37009a4ebc1858c15114617844544c159f1e2f2c0268319166e4ebc1a08317016e176436483d89797013418c8b37275e257c456831904ea0c5c4854b37809a058481d834d0a791f3e8a387ce96370134a128160959b257c88e891894ff41ac799869c934f3ccc9778626809b058485f804d12ce24bc7c789532796247a412c26311f10136026892d1f1e2494337d11d121d0da62df8c42809b0c2c0b08369104a01347c7940111c224744a8908f0efe18dc9c7893a809b19bc026482582c2519c1b447d782261104997436986d21f4e85f81608f0b10341ff89308eff11ec3bf475194fe3f346bb46c9814e3cda1b4c369123e259c88e8f8f12a50da61858369125a243c736837b9f1e2492026c95f009a23821b4c30b06d209ac6b9895e86d30c2c1b4831f06160dec16283271cf60d14354875128e624ea1bdc161090e1d5c29e8589099e0b7c4d186270c4a434c2e3837b0c0d10be03690ac86d350044564161861610bc0b088ab0d920da23bfc4c902320d9c7b3907e8d9313443ab8f8f1272246c4a7812102320d9c5e5906b25de40821b4c963099a246c4b28369275e50bc49c894f06ce11b4325877f08550da64b184cd1236259441e8839125630d479285dd02de237a0b0c36906320da4217830b02c250bc457889d289622b426686691c8a1f4c556416182c20da4217830b0c5a197c3eb87850d92259a3c2d3af0c5a19a43c28dda82c30da40b885dd22563a8c90a81608faf0c2c457889d1cda22b21b4c30b0fae0da426887571f1e209448f912712a520963348825121e3fdc49248258cd20b6491d88d111aa3c8446c436986161f5c4128f8f06d119be135866e8d93269c36447d7885e0c2c56693e902de177433587d7123e254c60a8f2112791f5e9f4816f0bba3d2459b87d71fba2c6a3ebc16f0bba1f5a59bc91d125a24ec4b3895105a24892566c89d115e19a47fb8f8f1149215e13588a88f0b0d04492864108de133472287d10fb23a5c3c2842b259e403a412cb3712591f5e7ed93e90cd2215c4998cb3127d1e065758acd264a42ba217cf8f085d1b365be9459188d10be6f184cd085e2094185862d12ca1aa448d864b1d821e043eb86cd0b8233da6f1c825085e0c644b1442f904a0c64412862d085e197c4b386410d9304849978bdc885f20943168669061613242178ddb0d521904364442f899219a4412830b1bb61904217911302e204644684ddb9fee247258dc92d124a13243bf8b1a9ba3459456048298b7e20a25a7c27512512096134892b04d20c2c4128b4f125d209613480e1125a243c18d82d311fa02dc41248298bb24b7a412c0a728090da66e8892511b224544a9882510520da26e8c4cb0c82525448f8857121d36de16c866b1bd935ce494940112c1358622a8e5a99ef0c5c4844cbf8abe187261acc35129d328619f83088ecf4cdc3b34c9b9cce3a4242ec31b17dd013648e8967059e0132364c85d0d91325648f812125e530d64b1891b1cda259260ac2c1123d2fae5f58c1505522f8255bca4501d22ada5d9c8910cbe04845d94c27a5e624725a3c91b12c604645a34845921209d445545e18bc2178c7bc87d0908339240a846cf88fa1b3a382c66b056d19be41a8831123219b646e8369865a0da22f0c5bb1f510da679284930ed504f6135895c809b0cb442288412476392c1a284490cda19bc249849f094204f409f874d0e9e1d446138b89272e48cc3a58ecf02a2251c2ef85e1027202f402680251bb61c141b4893a983b0df42258ea707712e061be848507692d3e3348b4f121d2dde26d8671202a3a425acc6a90cd2490c77a4b57986a03bc5274b4f8c862ab426690ec968b133473a4b43a602247a59bc2d912ce4b744704a2181ce03b45104b1b90e2248258bc0c515530ca46e94a7987ea0fcc22984a909e929de4b285ed1289297e0fb903c8b27164c52f450b8a02142a53ac53b0462176a464c8231191142e28585da86db00a41b64a5f9ac629dc1ce8d5a8c6b1ad431a8dc69383103c4e04a358112) (ReplayFast.packedGroup 6 0x1f2471786aa807b303c16e803d06e625944b1949b12ad0dce607803d00b60ae41b9895b12b211f462545b7a6462ab21b9c2b900b6303c01e866b08ea0cdc16d90e512ce0cc43d993212962305216dc317208900f619b8137062e1af4784941303e207cc1f482db007a05b45e984550cf2486c2db8db503320dcc5f1844285b71af4319403d826e0c5c78486bd282607c419b915309ca107c7778ed721e23a2c16d845708c6043428b92770b52065c1b9803d047d303e16e8c0f282230d4607813709a61adca1d9411057219ac62b895b12aa11f47708f5d1ee9315e09b84d30d6e50ec15c866b18ae23747808a5298af04dc26986b72876504415c907112c23df449e8c5589023bac9964c0f80b60b746078c350572309c46d88e111c611dc625c33121d530d64b288df20e2255a613cc2720e243944b34c2792b63fb44ac4c0f8672303c16e8c2711be309c46d805b057223744708c338cd6190c5294c2785ba309c4ab82dd00b60c5c23b82b912c643bc97b832f0f2a3cc45c48741051a054412582b0984f1af419c805b062e0ae4613847d12b219ac19792e70f822e243a082b304fa0c0c09d8ef6984f0c5c23a832f26de3cc404587c92961305676f8ec51e2918ce0b4856e85b71af474582db0c65303e18b9153176e3942602c99f026d2f8e788914d1c4607c400580b30f5214dc5e0437397c60dcc0208bc097c702cc3d4853917812f8683b8c0e979730cc0e08bf6978308d411f81f30ba52d6e5f0828717c520a623b8828810b004c04247af8f5e2ed414d8bc08b67497c2d98b5a90ff1aa443f4bc7880e030c855486b818621aa3d4c7a9047d2ece62a8c16975f128c95e86e08df719dc7b6456f86762f4c37d85f718ae486c2b74b83807e02ca5b2d0370b164a0c29f81a319b2001c5afc1b524052d6e0cc851c8f0f07c43c3456f95de15bc78443c58bea17c42a34169867650c40b6814127ce1af45db8b8320522f4c0b48ebf05c6485433c80c71de6453c7a69251189e0f125a7c63709a63d2a5a3c33121fd2cde6fb8e76959f47148e1861e90c7218c2a5820d08522b3a340cb2b161a1a045994b1ba2da34ea52dc16d06a5153e1698fa2837706ec2a743798af20de2512c45b14b51c1610b8a2482530a5c09446c1859a1c122d9c6c10b652b16026835693c319cc4f0439f8ce60e7a538c04d14e12a163598d6694c701349dd41b3861e06ca1c8c5ad23a50146135805084af0b7412b41c383860e42180c6c10601296e22793da944b427456246ff89ca1bfa21ecb630879268606189a093230d044c8407588ba01d24f1c30b09d522f68fe94cc8fa31f4460287d890bb11ac7a7485782f230aa422c2c51df520a626389e29027120c34d47e7869230223e9d30b0f421d54a0147cf9cd2312a3c2c26911591e06026830b1256255c9bb88de8e3701340bc46d5828a1af419e848d067a07dc2dfd3d304a516ae0a594348acb00c4621442583fa34321e5cb0d042e353a139c56511c909c66b084fa8417109c32f8121242a4bca0a9c647292902664c68d4e809b054c04c87e702a602640b9804d1f3e50bc32f862d275e048490a820b25e60afc5a3420b9236247448886410cd64c7c27489191bd6244a04cc271217e013404c827109a21d5c6e482e1041624ac48782cd125224847c7856102424c645d7420b84e202643c0820b1f1e09cc4ae91271299082e1398918813301346f5827109a213cc22a8eff0d7a113c26f8f7b026217cc2ef90bf1f1e2edc3ab878106360bb4174921521d216ac004801901321b5436f863722021094162820a84e3054c026830b04e216fc38d83cb1f1e0afc7d0892487973e3c13583ca8e37243c367c26b123116fe496836984d6257a13ac26b11b909c673886bd1bd63e3c13884870cea41347e18f390bbe130431b827506d20afc8048925127e0ef40628fd704c6404439588ef14b64c421b4c8e1223a236213ac6bd121e234448a8913077a03147eb847120221c9c13183f90ada239c931891084e3048417082711b7a2d1c4a742718cbe0b8409086cf0cd609c413a8325248a309c4a8427591c22364266849884e3234448e8915064a09d20a9c04d02a609c41b4831708f33974484436982a61e04138804d06d211e4455889f113a50c41748857112e227c19284870fd21fac72a863718c21c6c4524479805a09c402686bd1bd611e480c82691256248c33a85be88f301341b484788b7f0ef49394369a7fa0fa46de891b12c6133c7d0894e84e3054c13883690d860c745f74369809a09c4897867f02a60c5c19c88fb17de190c16083690bb216fc6d68d4f0cbe0d342ee4369919e37ac80c80db24dd09c60a9804d0f020da4456889f113a0b1c33f9301064609c444b47818d8621721b4c36900591b3e33f82e1121e0b3498c8bb286d30c7c026867f061637ac1b480db08f202fc367890f125a248c32183ff1f1e197c5b246cf858e0ca473c8947248a244a23cc26911a50da602686bd20360cf40a28b150cf222f469089a3070d09c619e8c8682a70134138836902a607dc72e884512b90da6026827102a607dc05b830b1cb6504433385bf06d222b444e944b099a0b043674369809a07dca08882884e3054c1388369113d09c60a98b4f06d2054e0a9804d1bd609c472e941124d222ac4a289630bbe0ffc06187ce84e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c01e835106420d5c0b9861112ce238497c89588c23005c01e835106420d5c0b98643184e2374471861111b5105620a93588d9b19dc42d4679817e030c46b40e589a64b1a00bc01701ca39749d186f510ca18b436684d127e63b8431b81710cf21c2c13688dc8e17423c84046f5802e219436684d102e23b8431b80e5002e4e8c4528e5d112e22bc847889c81cb1fec37a8865002e1b34268817127e2039445a826d12ed039600b886502e213449f8831d007a0b3469d870b1dc218dc072470b916e22cc7ba87e10ede11f47678edf0d1e22c2072c2cd1fc603a40728b0d16aa261495346f590f6005ca0886b70e1629c445589650ce21bd44ae487b8ff6005c43d870b09a23b8431b8dc321821f02385c14b0e1521ee00b886520ea134477086371b861f047fc88ae90cf12444bf47fba822005a37acfef09421fea331c3311da914f63258119205d0f1e15f834f9fc2092c71a420b9cfe3c6203ac3c724f9005e01e86cd0416005c456891d11c201d415f90950e523b3c77e893b0a7a09b44af4075807a1b3403a820b809a05c419b834e80eb005c4b1891d007a1b34026925712ce238410593430c59005e3668867007a01d424383790cc6005c2c58b4b233a217c8f38df5202e06d40f640178d9a3e3c01e80750d9a013492b8867158a05c41a886630c5a121c5f0801706f22264190812114fe21ec325898f29121bd4798929b1769226694185851781005e1bc9429113226145c88199032e088c70b86bf01660c1c00b9489050219cc34f487ba1062b3242fc85f0d45198e366886700ea00f41bc858f18b64a0c34e8673033221ec33148678d9a3e3c433498fa44635d44c5c29917b92266a14898a90f7133c3ab48678d9a21940b8803d009a495c433862c8293052413fc6bf1c2e09fc01048678242197c55692f310cd09fe181827f1c99219e32f8aad10ce227485188d090cf32544b24865807a2b1436647d78662106489a46cd8e8e1c2a03ac0750d9a23da3a3c03d066e2602366c0750d9a1f5c0b88899119a1c243a347d780ea00f4478870911f219c44c7940e8f6b0b348394747a14223e2384c3170e1101d618b80748e1705dc36640758e121c2c366817100ea1ed43a38c0311c11ed647181a705920cbc84a87291d9e1d0c79793668e171c2443687b50e8e1c2a3dac47710c91c2e4578967098e4342384c03d24ad1bee01e83568d9b00f49ea443fa74223b220cc47708fa255a09ac41f0906134c32a91850882194421f813485b70c74361862d294a107c24184d30caa46142208651026b1b8c370914f268a01146e384b11c72041c37d4075915a1d1c457403d85b601d40029411007a04d45a386cd11e2131420c413580ea0b6c15c8b47026a1b360b98e58826b4e8c3169483000a50441fb81351b7d12f609086cc883323c447c887b11e50fde48b88db19b2256a09ac4710f2a1e6474b8ecf026a04643eb8f7512310b8e8de930684cb2dbc0e08b7880eb0b6c35b803d062e01d42e7943b170e0b8c0058e231e220cdc18b803d05b601d42e78b8705c6003c53281f3152209944c9854684cb0c5c01e82db00ea173c5c382e3247e4fcca08826511ea312c47842e3a4e21ea2132c2db0d6e01d4a1d83170b9e2e1c26982651e220d2c01e8a6503e20b8c9f99411057212f41fb8381238e225a1fbc66b175e36c46088be285c74294385910c84cb388c463800b0f5101d616d86b7282200f413282e30f6a0514712841907ee01d220cc7b505b62d1c18b83370d6e051418184e504ca00f420c86970d221c2220cce2528223b841fbc4c1113223e4479841911e10b8e13282db0d6e504401e83170f6a051419b912b1f82372c171830308c64e8c08682810c5a219c70883f7113223e44788bc711d91ed616d8265007a0b8c9d1862d0f6a0d2c72c88f108d623347ff88988f6b099401e82db274618b4a08831706a605dc2688ee10c6e233447c908f11cd1c269bd870884cb09946b3476588de1d9216dcddb0f6a05c416d4ddb8f6a376c0b98f9f168d376e01e8b471cba52ec3da8b471cba0ae47c7862d1bb611c47d088649bb722744688c03123d372654b8a89085228ea6dec33511a136de48e891b2872247a6b9d03311f11e1e7839012829305243c34c7392c216ec4b34787802e1e1a5e9c1af035a143452dc01305011ed63da8bd3007a21b64ad89590e8e23c23dacc73007a0ae452d949b11ee1ed43a28721181621b44564d6784ce22a252dcc7317a6259c01e88f9062e11dc19b92f70f323b3c6058a5b115d33de33486a919ed35864b3907111c133de320922f219931ce67b8bd3007a0ae447888db12b231cc4ad4cf797a600f418b82b90563315c15888e30e8e2382158c2b120e2259a158cc73123e069c19790ef1e624dbc146874505611d1e9ba83310e8e412a66ccf2912a9321e4b1896721ba2382639c6a91d0e19c43f087431e4d315e47c907111992196456886512cd16de33485b6989746dc47c44bd92ca22ac46f86710979303e207895c980b070451f4be391a212f444e4bd39cba2d1e171803d807a3e3c09b4aad92ca237c4b190a1115519e6136896086e73dd446e403d826e107c16e83170572303c0a28337007a134ca0886b728760c0c6028637021a3adc319837312ca2d1c4ae43738cd60dca319c95b168e25521b9c4750d0e) (ReplayFast.packedGroup 6 0x242c1f2c47722690b2e47e83d907c6242435e82cb120231342078906859701cc485880b100e100420288ff120e12242c48f5f20aa318415c8903250e3a82039c40f120e0b2c9e380728597202c403840f120e0b2c4818dbf0f2a3a5c3a0833b12190f8e47e83e3121a40fc99843e387c6242c35b83e5119e0cf40a2848d0b7d0f9697e88fc87c723f4361831f1fa224341f182c5080e3cac98543d989ce23f41ec890d08ee13bc3ca87a10e821d541f289090b560b6446783450616101e784827d28e10f9623b84ef0f421d543cc8ecf07b2243447e82c527d60d1447d8ab5061e31ac48543e3a5fa233a1ecc8fd08ee13bc3ca87411d2e0cee7a182c5049a4eda0a6c4c724a9030e44d8b6b0186243444d814d120a101c47f84170ce211cc198833b1206130c3ed84a10f46233c1a083d907c50cee19d890701862434198867111360534482840711fe105c23983e51212202c40384910fb61aa423c44918676241c0a6890507ca24244058807098e11e6165890a8677030c486889b029a241420388ff08e618f2061c89b06760f944848c590185101e43683e5121211e40a689051136101c3cc8ecf1816316c472447987ca242433a890d0662199c0a689051136202c4048805100e11e447f8473082e4e44778863d0f2a1e5c48589071d2e1d2c37986ef0bd217ac248849d0d5a0b2c48184ed06ce0f3c29286e888f30f944848675121a0cc433b86730cce202c40384070f2a3a5c82586f31eea242c2ef89071e8e162430e4407829a24146dd889a87cb0f940a6886528c221b21f2c3e5121a101c25a88ce880f0f94486889b065e09a4a5f88fc87cb053448283e521ba233a1f2c89b066209a447e83e3866e30aa0a6d45307c624247c783d928d20534486866910b62fbc02688fd06ce2cf415c835687c7514c4358f9e867709b4483414da8a623f423c80c31bd6241ca298bef1f1e216c1ec931f28d1030e480814d121a030ca29889b120a101c23b84ef0f2a2e2484a88cf096a23f419d83d910ca50c448440c3829a2434480889b01860f8c06d83e5167e21ae7c783d887cb0d040ba8b3e87c7226c8978b6a829b240444d80c30bda0f8c482814d119e21ac33883e528d205c45b543e3880e11dc1f18f7e90d712443548bef10d624120a6c5ed029a241406b86a917dd21b65b5889a90cb241423a889b11f636ec3cc876f1d9e3b7c87291631ea2044c4858f9311fd216e7c789029053092c36047fba5da3ff43f086371d9e4b4471447d79dba3a422dbc5b70c211ebea5581fb042a34323a3c95f061e2462385c4d325991c260c590d88deb32146d486171b411b1e11390ba8c23365c30786151b4916de30686171b390cd619a80e301ce2c1219acb5101da2a6a10fc9df13f5086e497833511a5086610f821b04322afa10fcab1043e2fa22d7c005016d12fe0fd8aa308522bb21fbcbed03f230321efc20d042a2fa21e3c0971f710dce14f8c46863b1904325891a862f1aa41ef42db83a2291215ec09b212616bc25f42b19b7207d209ac217158102a6a488c42807b1aa44144017826a0dcc48b8135007a0dcc00b80a9000a256201ec747026a0dcc01e831724ae256c35483c711b504d609a8709123e04d4838874711a104d609a80170152001401e831724ae0b6c15882bd0b1640dc1bc831d216618dc0548017000a00f44b3884711c2497c847839f0c590af618b82db007a005c0549257000a321a158c03d015204d41589037130218dc190831d0b6a0af426386a90fa21b1a18ed47d01510af60548135007a0c5c2c590b324ae212c42d862d0906095a158c31705b600f492b82b111c616dc46f42b185620dcc3eb42b1862e00f400b80a924ae00141b98c2712c904d63848135002e02a41b9800510d904d63a3870918ae0ac409a82bd0e150ac600b80a9000a00f43848c57063a0ac21b9c017007a0cce0b98ac4863b0dcc110822f19d22b3c1208cba826b0af448f40a9826a02a43088917063a0b6c46d941112b60ccc9d1862d08e2046415f8e92866704d40548611122e255c169941112b619a44aa831d05b6236c00b803d06660fdc7ba88f10fc21dbc3a18eed1e7e1b0449a855f2555184600b803d117d04d609a861101520c7416d87af27461bd23d7c0a90c5a130c23b831d05b618443d7940d11b91ebe31684c308ee3e2a385d07111a104d60548611063a0b6ca08813509ce1bee6de870a8c2302a4a088135123d0b6e8878016826b02a418e861105b604d4090803d063a04643d746118c2202a400b86fb20e2520c46f46fb81520c7400b803d285a184437d90dd11b91bee308866901520c74926862d05a61bec31b8a528df7134c76446118152504405489650c22400c31684d318a918464b08965127a19ac1608d8686e725e48de864481530c5c00b803d285a02a2105c40f11e502a610580170df605cc3088e5d12b2256c26688db14b202a448b420b8c22397410588e112ce4dcc4af420b8c223974105847725ee1e5474b8373065e238a1b9d07106e51f6626387fb0d521b1c3ec8e2f2275082e6b084c704161aa483888dd081e11dc87a420b898e247c4718c73041644e242dd11d123d1fee4b0826711f1184600b803d06a20c841ab81730c221c2448d870b91a2245c97c891e8c23005c01e835702e618443848c348deb41c446f46118e12)) (q (ReplayFast.packedGroup 6 0x7408e804d27b909660c5818d02760c1a11bc895109907a61878b4482f7062c0c38258818308dc1ae80728033030418c80c102f6061c0c4801910a607a41a6933e83d305ec00c8853030e06244bc401982f6016c00b8b9103d200640c3807303160fda00cc00d0032531a0f4c187002e01cc0c588bc82f7005c03985190316061c284818d052e0ab40bd82f9055e07a414982dd0cba441a0bdc2970182146400680190a120d3c16e865d0f3e05ea1a7c2ad052e005c006801906aa531c5c842ad8182061c00e800d031a0d1c79e41e9830e06240f4801700e6146428a818b001a14240c68ad305f21d9c2ea8285055a0a242c5865d18a10abe0c581870312063457582f9055e31240fe8ac2852f005c039825b100105ee00b80730316061c00e800d031a1c546318295023a27fa060c01700e6062c0c3848a816319c433140838a021c3a03acce903fe353a00fc183033600fc11d401ba0e2258200ac477064a0b149b68138801f005404184d30036003c0418075105e504442590dd0a35006ea4f87fe801f101400a80830a363e3c00780050b56003c73e87fe801f03040588083003e003c00d80b3002a3e3c283829700e6068c5b1831902f64efa14bc0b10636020a060c0b10106005406084e106c60bd44cb40b18036144c05881f5002a020c26993f08163003c00d8083016602c42e7823a8163003c00d80b3023e01ca041c0b101061fac13488188163211c1a780b1052e02f41d885df06c203041b190a91cfa146c42587ff1fe20cb47e3434f81062062058c4050107005c289850722ee176c1a74075a946005200fc01509a60304270835f001e0d8c21086d91f7e4ec42224015802a145c04185070162196c2878407107e007c2c8880d1b55007e00a808300ea36641ec401587aa030403a83b10bbe37ac1dd8083001e007c00d8015107e207c425868d0b7f3fc4732887087ab030403a83b1052e0d7c28392e521a6459430d8c6880eb0f5440c80b1108e01d41d8449186563eb203ac88f018217dc05880830bbe16fc41784910a2e141c32d835f080e212c6ca8e99065601d22dfc0830b7e09ac44645bf905e020c44185bf04d21fe22dfc08301820ec414b80cf176e177c4278e891125146e041883e892302c426184c71109101e058808310d10f56417801700e60eec1ea84070b7a20da203c0170a26141c05883d50baa145c04185070162196c4348dac87ab0eec28b85070a360f54690926887ab18b442e884a877702c4423434f86be31a2058c0b107760f54041884b107e1ffc86e882e81630f545e784d107760d7c332834f152a02c463485cf07cb097403943bb87ca005c00d851306321adc1dd43e587ca528441743e587aa003c00f801b002a212c3468083107e206481f8dbe87ab504440c8bb7111d0eee0fa833729790d3e1ea8a94816303cc14b40838162005c00d80830a26141c2eb9177080d037600b905700e502c6202808381062edc1d882971cfa177c05e80b1296a42fc40c87ff1096211c19686a901b902c6865881f176e212c0418e7d105e11cc38f83e48107020c41787eb0776432c40f840d2959020e0588819069e020c23cc47724110d3e42583bb18b20302041c083084e5292041c4e70776432c04188a5069e04643f74083801e005400f801b0d1a003c00a83bb2196020c1af847900de0d9c54444798776432c40f441787322a02202c83704d620621ddc7f101630eec54a8513002e006c0fa800f01620cdc2028513002e006c0fa8e5d001e143c28381a3082e0b745b24417801e143c00a80810362297400a850f0362003c04083b1219638ac3c887ec880f07d4202c01700e6003c28381a315a50f967c587fe84772ba411d807287b31fc41ddc01700e6097c13087f6869f22943fa8fb30fe50cee1158f90847b0ca4468418f847a063c03942d3864a4312165c4750fba4c2a139d3df17d9069616986430f8d05a623584c31ea61e5474b8741064e0cea06ed1e102a1030e1878d3a81171aa4162834e80e7022c47e832300e5022e045890d066201ca045c0c30116233c039832101ba44bc485890511f605a4a1882bf120e30cc484414d82e609c2045c32f00e701cc0458e5d029a241416580c3121a06947de83d8834b053448283e51219053604582cb1f3d022e1658273120e2424045890517de51a498f885a81172424039866b08ea09cc48382cd0116233c207814d27ce242c9eb88fa829b09cc483840f0596030c486814d1f79022e166866b08ea4dbc9b6808b1fa61f243a281a4859709cc4838073018605cc0b68905119e11dc9b7936d0f921d1416589090cd63b7c7e981a59e6a3cfc6e186c100ce23942af8dcf034a492a165c0c300e605cc202890484e701cc0618273120a0eec48482cb080b05b446790711cba2432165c3bb121201cc20282dd05951016139890506aa397419b890d07b341c446743bb80e609cc48280c3000a242c1dd8fd112190eee1dd807307b20f8e19c835487b301cc1dd8273120a030c002890b21ca01cc02d82ca877701cc13989050cd6030c002890b02da4c2c4678795059a42da165c073018609cc48283bb119e41c4a5f890c84e7030c002890b009a50bc0b994b5120651a4484835706a6190415c87ad04e501ce039890517de3e3c481911d11f501ce165890d11fa0f641f1890900e6) (ReplayFast.packedGroup 6 0x2bcc1af898903fa2e6c2148cea86bf084c25f4355802e16bc01842059312085c5de8d5f085235ba089c19d003d03961ef8c2504222f9206ec01700e603741b080dd002e01cc3f380dd01ca044c00b807314022b4c1aa8ce306be03dc1028d1481cb005c03980dd01c90f1e2d6831281bb00c406e8017078d03965698ebb13fd003e00780e48e13003c384427f801e09fa0a4c00f029116ce00785b28ecf003c3c343c5801e0f1231ac00f0c6914a600785288b53003c2d4475d801e23020e3c00f038d065600781948e7b003c4db4725801e320238fc00f1cad1c560078b388e1f003c6304705801e2ae237ec00f0f7d095e00782568a8f003c2a346ef801e4d22374c00f1d991b36007941e8d7f003c7544391801e0e4235dc00f24211ad6007925e8d1b003c7a3467d801e33d2331c00f1c31196e007907c8c8b003c3ae40c9801e032231ec00f1ca90236007808c8c77003c9ce4633801e3b922f4c00f26a1175e007925a8bab003c91545cf801e41222dec00f1c2d164600786b48a3b003c7294517801e3c1a252c00f0d7d11160078de68667003c6e34313801e1472010c00f0041069633486a90626069212dd42f002e01cc1998137088a096c47c4445a85e0ccc09b862d02e6005c03984451cb2096c47388f7062639b2222d42f066604dc15c862d02e6013422284a5000a499c6b944a5a85e0ccc09b8445057223d43168173002e01cc4798665094a23da287c939287224ea252c4cb0b7a33da222c01704b601ca21ac4cb25d510868708a6c880f07ec52a438d802e42ea10ec017043907d600b918100e5063e0c7823f03e9082e189830d1259028e287820b0906028a105c517088a00c418f822f1d09028e00785170a6e143c006864f01461684366851c81471114018831f045e18ec0514141883e10d494c40a38dfa00c428785170c9e14dc20f8445063e08bc11482330b6a4a442e985a508424f0425280a3141e01342c8817f0281028e0268a0f05e218dc2c88407189e082c05181418282388a051c0f50145082e6e58e228147003402680490c8a028c231816b019e017c1c68f55231a082c47840a3801e119c0e381590145101e35184651b8a05ac20380f51c2a18cc3ec88f68b2305e48c744218062111418f822f141e0bc428b850f083e10d494c84e50841146e28d867d16b5146e5b98b75050a2db228bc44500620c7c11793b28a1f1114018831f045e4ecc50785078a6e4e62222c44502410bb627186bb05da2efa222c00f0a2e120c2228031063e08bc114800d0d3a278445c86a308be3b346da85a10a1e141a28bc031063e08bc93b928b1b6a0dc2287c2ed0a1e144e69e824319d1143e28482851a66091c6704445a4ee1112284cc65048e327a222c00f1b6a14bc018831f045e08a400692910d7e111418484ad028a0dc48ac93830d261086018804d02f21082222cdb500620c7c11782ed0889141e8448f71270511161b8915927061a4c21c8bbf1422280c1428a0c86e7307c1b98bec884300c418f822f13f2307c5f68bbf050a0bc460b4407836e06bc443429f853e2c2c1498af6853f0a1414f8afc880b280c10789ec87cb0ac40fe83d99666447c59142b19a262e842148cfe8557281c0fe89ea843b5124039414182820ba47ce4219801e50f492f40a98432087204ccfe7002e0ac2018c0a90556005c04c80730062216409a43d583fe0f54143870487ab085c5724135802e04d403943b1a1360ec414383d487770eec1ec8d17052a35321ecc3bb05420a1c69743b195f607f466e40a981520aae1d880992922005c1a682ab1a9e0f645ec91030f6236b428282891b6a34c21ecc01700e60a841438dad1a6253041778425165d0aae00b834d06920ec404c807307ca0aac42c82bf16fd0aae15583d887cb005c10b807285572c740ff82ab15ea0bbc57f43d9842e2c321ead3e117390eee5eb8ba705122ec21d8c01700e6098448c434f8e7a083c57d4099a9220d3c48c8099002e0c644c6835f802e01cc64e81f91a1a0bbc17587250556361204cc34f292224641af8017063202621afc34f002e0c6448c898d29220d34621434fa9220d7c1a7801700e6415c75d8a0f05de338c14e89fe86bf524400b8073069a159400b80732922415c75d834d05de0d7a1a7d491002e01cc5008c7d05de0d3a1b1c43909a90d861a68c0886bf1c945f6829129a50c1e39e8307171d0d3e4308e13041e282a183c28711150ab61a688c484b31e34633886f16160a4c56442039186080c1ff88c31191080e4e68411104506360268eac823b080c63e401d801e0034a1540198b9e01ca006c019102e0034407801d023a063498087fc831b0be40a582ac823b0634006801d098e0964185880f023a0aec3fe883b0f8a4e1c1698473109218dc7af881c831b06340c58aef003a203c9c38848855b062c0c682ad10910be6263847516b10b3e23b82cf18810ab657787fc803b00744214259803a203c00691530642062c0c68843061e0ab44248aef0d7a1ff412c876a855b0c3c8a983210316061c156401d803a1ff40c5818d028a1c8c157c31b07c90076006801d055e4bf441d401d801a203c08e8827003a11ac3e242afa68a1102156c7d1098e4df42da80c0852f2fb460b8293188d04761358832803b062c0c3830b061a43f4039400d905a203c0c3818d001a))) (q (q (ReplayFast.packedGroup 6 0x42f2420cc65193e095462947d3941a280c1498a1e8f8b0a146a4456f99fa46ac6834237846e31bc2b78d348f6b362464582a917891d4e06386398c722fb200dc2e90a6e4e648c88dd524fe006a3a7cc9717a20a44695456f85522eaa071cabb01c62cea1bcc273018d0dbe67082931a250ce63a6874f171239bc741814e85a70c2c9bb82d3018e0aec026830b20ce256a192ccd718a60a4c65742d384ba031c02682d3064a255c980831b12b10c9612e831b06164bd416980c705760c944b184c7068a1f143a9884108e638bc05e89391ee6303c5a98cf085a71af412e80c705760c94006804d0616392c249831b0672256476582d30c6e192c4a5848314b221b4723433986164dda063c0c7009a245a063c339018e243a19cc36f11a20de472e8339123632e43da437986de2344838891e86df0c6448e847710f6397435e8cb906de15bc018436f866e48b2094c05b06f22132063c6cf0fa6246c4398883123a131c9fe891f0d52031c488847308125232063c8730fa6246c0a5886f0906107c272800d0b1221fc4898a191e26364c1c1803b06de1ba44328269038e04a4063889c90ff1f4c48d8883123a21cc9fe887f123d220e439814b0fa6246c006843d10dd21ce16288d1061608f41a2936f0ea51f4e15787d3123921be468891508d621bc00b831b121e24749fe9209123d21be48a887310de11ac487891d1cba21ee7a7891e90e70c2c1a0831f280e13ac48f486f8632243a436c2e90c7914a60c58f990a521dc42d685170df121ae3fa941290d3248c1358942900b0b1415f890e86030c044024611842627aa2dbc5b70c261842432c6e90a5521860f1862690bb249ca4d892e90b7216c42e89592802256a42ec4770d0e4bdc3cc8ecf294d216e493892f125a248c49084770d5210046ef468789d6259a33bd25d18511266290839d03850cce57f8aaf052a2cca17cc50b1bdd0b4699285da84df51f416f41f789062efa0d2c6730cee164419986e6816f0b4448c81f7016e006c31689610242046415f84c30ce21264838895d11ba520c5da88a905ba09ba00dc96103ee02dc00b89190036237427282f912ba06944af8337028a1adc18c94230fe60c1217cc1f727460b4200dc1f7003602da168c1f7016e257ca4d896083ef24a44b0832b10e613a448c896103ee257417c895f05a211d433487b32672393c3438345129a1adc5a741f792c221cc2748919270e257c275830b03ee05a44a641f78d6e134ca3f411383ee044a10cc1f71ec101ce10c8072803f07dc00f42bd83ee0af2385c70b00e5214e5cc8072801f003c03947098e1201ca13fc27f00e505260a480728b6716cc03947a98f5201ca00bc01700e5213e59b80728a1707dc285484d83ee2d920cec1f7033918d631a8072909707dc4ce484983ee46ea423c1f71cc120fe0fb8ce48c0b18140394837995201ca38fc71f00e51c163828072906b2e1c03946fd8dfa01ca418c1f71bf120be0fb94de905b29cc039482794ca01ca2bfc57f00e5208e4d18072812b07dc04a415f83ee057a092c1f70249207e0fb8b8a903307dc8c4480f83ee42121e8c1f707a120360fb9492901707dc8e4480983ee530a403c1f7298120160fb9486877f07dc1df46b58d6a01ca3ffc1f7291d1ff60fb8eda8d0707dc341443183ee10c23fdc1f722dd1fe60fb8e1e8ec707dc3b140bb83ee02ea3fbc1f7210d1fd60fb93d28fe707dc84947f183ee44023f7ca7100e51fb60fb90588fd707dc95447e783ee446a2eac5d500e51f760fb8e308fb707dc8e647d983ee27a23e8c1f71fc91f2e0fb8bba830707dc0c147c983ee3ee23e3c1f722051efe88680728f6307dc75d47ad83ee38da3d1c1f71c7d1e760fb8dfc86670ccc03945c98b9201ca364c1f71b7108be1178072846308c40394197832e01ca0d1c1f7034508ce1198072845b08b4039431b863601ca111c22300e5089e1138072845708ac0394229845201ca112c22500e50886110807283e707cc039419f83ee067a0cdc1f70335171e2e380728bb307dc2ec45db83ee176a05cc1f7017108fe11f8072847308e403945d18ba201ca0ccc19900e517362e68072846b08d4039431f83ee0c7a056c0ad00e502be057807283e307c4039466d809a19548c29183283913a6274895511521b24418883512c21e8c4af86a912321d1ca4e894d099e19b47ed93bd12861e7449b47a3809a13443ab893712321dfca40894c8d9302dc49444e9915213a405b89550d9205bc4ae892912c2237491c89188d9302dc4aa895d102a13442cd86c912d626f44d58fdb0cd226c4785833128c61bca364c96111ba24dc3348fdb1966250a274c0b712aa257c454895d12c219a4364903b102a1e8c32087ad1fb61ec44d584e913611ec616c9219126d1eb64b8896b05b248623d1c5dd12991b260b786c9129a24a43fd88dc8d9324a49e488dc816f25543d1825b12be22a400b80730bb202dc36447a392c2134448c8e251dc2237431b908b211e1dbc4a68dc327462572137c01700e609bc479479fa5ae1f2c99d478d87fe3b542258fb48f0f1ba435041f9940e07ec0fc89fc8ed7085459445af802e01cc18c80a5097f0d848c0412f825e084c0fd8a26825f084c0fd8ae7025e2a8a214c1fb042a34121efc62d040b08141098215163e2cb42148aaa86c3005c18c8c0086bf) (ReplayFast.packedGroup 6 0x322c0ad8d80812332941268d0e80430ba4010406190aa0b7a013cac705122b52010c233045e009c010806101220342030c061004208cc117801b0b8e173401380a3021208a42844109801a031c30d85590dde181c56b9111021207648df41098792323c87d8a191eed028e0138021045e08cc048c6a515ae323c1e48c9680c3009c114822f18a609046324027845e028c2af809100c207ac00b810905ce19fc013801b0c1208cc06383250376489a030c0910212009c05180210036182411980c7002e060403082e1036e148c33f81b50a86072c2b387ab0e62467c0b540618b9a171c006801700c601847b181ab0d6a0b8482e84b110c9060600b82df021102460488109004200dc8b08181004e08a4063824106dd0606013822f064a031a048c091004e08cc91380c682d728bc1498a288157076495140918146072407080270a4608a4063802b233e1cdc38980ab01220dba084c22f004e03461b880c6804f05ac084802100361a9405185230032182411482330302009c2a1906d0ab219fc2b387ab0e62467c57682471641009e0c0816b00421a9405182290466031c0d780d119fe2c8c6c681d9012203b40138a88830304240c087370ebe05ac00d80210d4a028c00c8233018e07dc33f906d0cbe109c0d7876106da0e640d641f78212060439c878f02d6006c01086a50146148c3048233018e159c27e8543073a0e640d781ad81a20764546416b82d60084352823301a2031a0b5c16b002e0b820b5c021014608cc11486a5021206b4291816a835b148c3d587310302467c56f824115d905ae33f801b0c1200342b385430d6a193c090415b998206ec58e41098392028e051816b0212031c0ad82931b55056e051816b1a590426051816b004208cc06386a5021206b4142815a835b34fc58383c91a85056e6948af907923492084d089014605ac010801b003208a40068017035a07dc084806300c206ac35a862b08ce1a5c219865e8213005c11480a303ee4224084845508ca4522084c0a30036006408481b520da15649fd4109802e08a4051816b03ee422400d801904aa042419f81b520da157434b846702b630fa12ac01b0b9a08a400684a50ab23c746d4410984522b7400b8229014607dc010801b211200641848109036a41b42ae869723e107de27284e3096212cc65041ada11209540fb81ac84ab115422f92a283ef0184031801b0b9a00640fb93830cba287429541f78a1a06ba0b5c01b001a154c35a8423045e031c00b816b06e21f4c0ed92a30d320b9a0b5c017004208cc06386a501a21a540ed82e681a309543e28d2a8147008400d82290466031c05180d10c3605ac35281f704ab09541428aff0792349a12acd4107922c320fbc0170d2a0b820b5c363018d034605180210466031c0688cab15c20a4c66586a50792330a068c0a30042006c2e68229018e03441e4824119b60a4c2b740d184662caa051c0a31992006c30d82291b42095468140a3999a08a41208d0080e7148c6d987390f1e159c27e854907322b7a010c16b00424ff4051402f914a10441ff89c88043008400d801900e64e0c286816b0cfe028c7ce85c70c1208a41178233018e005c1488695062e07dc070802f18ca091c64f860701a2019218bcb8f17422abc5ea8091005606ec69b8b950e6e493c3898a3b01d202aa148ca0f018d07a6497892d2936249a039c01b02d60034010864f0d6a15c400b822f003218dc051848300e60b7c9fe81e90c4907de063804d02fe09ca0f4c5df0aae17d4063804d0e9e07dc063804d052225640f4895a85232a9c20883fb1f0a228a0fbc92f125a249c18b892282d708bc00b80c7021b0b8450740a3818e005c0268179045e09ca010c22f046e031a00dc10d003608a400b8aef016e00b41178021018e08dc29b80e10282028c114823303ee1a548c8816b005e2f543068bda82d73a9464c402f805e0a446708aff1a5a02443888d368283031c36c8236821b0ba40268017102605fc00d84e50146210436c8537021a141c1788dfb02d64ff434a80f5019e050405b83b7190a180c4364841804208a411780c70f6a090c420485b8e2236ca420cc6510822e82409c01b004208bc06388130c7121061548d129027043417882e902c9006e01080a3045e031c026801702f209cc5be8bed0552311c36c85371bf61a5400d46b985d2094a348cbeb23de2dea2fec24318190bb646682d311d107de36c928a8043028c006801702420b8416f848300421b642e885c9230a1ba402290230d3500860518121002e0b8424181f7202e003401084ad021216f49a5803705d907de93b8db48043005c05182df0242107c80b804d004217f40bc84e503ee08a411780c7252206d435c919110820d8e1b190650526338412a8cae8bfb08bc06382ed052d0d8e69982931b5d0bb600b80a305be0b8480b822f0d2a07ac94881b48043048400b841f045e031c026802102fe27e414b81f78a6e10e470040218146005c16f81e500ce0b8409085b5009a0c2c03f802102f203d427293fd10b607dc254836307e211844094021845e031c14b80a3002e0b7c7f39017001a00dc010810703b2048417084830a6e1a4421c85fd05da13940fb486d93823682176c01701460b84348848305da0cfa2fec229001a0c2425294990aae17f2051c0c70636028a426cf731da2)) (q (ReplayFast.packedGroup 6 0x3aa042cdd9010a389a18bce330146072e119889e81ab05d47cf40d38b1a078c490889f153a346202fc87d014637ac026818b0136035406985750b1607842d9805f08fe197c7b181751832243a02fc42301aa017c91f804d09be16a4318833f1e2205d427a40d3a47e4eaa051c3170146034c04d81cb01aa017c7f98789247e0ce402687a900d231a218bc0a30136034c0e580d500be3fcc3c4930f06824acc11283170687149c192c4a910f10c5e1a08deb1c5607ac1c341cb839610d47c78f331bd6034c19c843106820cfc19241cb9f1e072a0f7c5bd0bd1072e051809b03961f44418861c8397072c11286268397072c21a833901a6028c0c5834309f6013411f87bf068237ac0f78fc30e0a12ac256869b0a0e46c20f7c7bf01ea10c405e834104c60fac0f782b9067e0c5c0eb81510e520ec4767847b02720f1c6bc83a11aed0ec61d88932878f03d40f782b908624c7418783c687d723d416c84248687013419c80a30f7e072c21a8deb01a610c405e84df089e11a4243834309e218941f58fb106490d0e080806703ae374c0a88939129e1ca41b38ecf18420d0c09c41cb886a0ce405181cb1bee026c02688311595072e21a8df7067237ac0698431009a062c42787bf03e608fc01d85cd25de0404267941d1f86072c25d84b9068201348ad91b0839717342f4813b08be072c4b18965107220f446f84cd0365072e0e5924512ce390449d445f923e234448d8e41122110d605180cd0672026c06983410316364c3c4843501ea40ea21acdeb009a48f497285330ae610d4023823f1c5650ca21ac33f04fd0ce605180d31b820ce4242838325ca01048b38f8301e6177219cc0a301a643846f58431013602f40268cef01e63e7c33285dd06ee0d0419c81d7099a17821e3cdb712290ce61a081d7102a05444b18939129e1c9c23d83670ada30bc61086c50855075e0eb88e2814709741e380d31bd610c4051833907ab10d44b343399bd6034c21883d507060df41e384db067219a47c782750bbe33ec3ef87e10fca15b4396844711c2236443888d4867337ac069843101460f1c4b183d5070624e446f837d08f6117a0d9c6a9061e06cc19c939e88bf402c12893cd09362dda223c47d28ca053a051c2750bbe3f0c25483d507063e3c4d3867f07160f1c06983411bd6137c30484470b1651f419f92b7044a43840514447904a118c229846108b22e5c98d86a90de21f94396826311de2334475836702a2092c662443591c62d0c4b24433832e08fa0ebc1d711bd0f561f884a91f86034c6f5804d1e1e0d040ba8431235a0f52218c3290656238a212cd7311dd0f561a08d5916c20d0c1258d3d19820b940ec81db01f6438431343c7a00209d4229880f092d034e06982bda00219942278453057a0fc425c87f30fdd0af626884df02aa0af424b40d39fb637ac0268609078e3e7c7e18f8f095245c4212843101a605741ea82690cfe22bc45288a106560d9c6ac8d7b0622411c7998377036a028a218c425078e3f0c2548f8f1fb637ac1f983f10bbe0df413488af114a1aa420d8471205910961e38fc309523e3c7ed8deb12ce22b44a8832b084a375c49d9479123910967cf8fdb115a3e3c0ae83d512764c74037840d0ea10f567e184a91f1e41842c4838321a648f43e8882314690f1e1e38fdb079709a445543c7878e37ac7ed8269115e0b64195849128721f8471e88a4878f3f6c3c243b18a1e24f21b7c04d28822b2a1b1c5a70a5e176a192cd7f1af60f2458e4317961e35541e48d56837328fc0dc8a3c860322b445588af086a229213ac3f507e6114c4cc4007800e0afc063423384662a74546424d849a001c40387f10f8e09d493c928d0ec60ae400480c70f120ec213ac007063225f2126c24d000e201c063853f0f3a0f52126c2ef000e201c3e380c7042e08be57f8287155d001e13a831f000e201c3fd822f049a074c36986db062e0bbc18b82eb060236141248cd086030c94180821713b609244f24325842e277218bc291042e1092148caf503fe2cba13ac24d069a201c00382559582085c621424d900e001c1e54233953a2882003c24d0fe200e400382330ff5093636c85d884671b643b187f90a162d7a117c4ad045e1b6410c8430845f08bc17a880721360d347a0422f900e0514026817905ea3d02114c54d078d07de0ef945e83af1bac0e5866905b223841959439281e23642ee88da83970b64470834111c605e40e588d908fe133c3eb41cb865650e20ddc04d02fd06be17a8300824b1b7c2698124804f0a7c0134181802e031c872892a82d72e243ca872b0ef249d42238f808043060401082d304e9008600b8181125200840b5801b187e184c621403d809a0c2c493892f007a24b20d6c04d06160b4c46d88e3007a23820c0c0210036189a010c16b0302013400b82ef05d200820d5cbb3183d06060c0858b0af21a4c2c2816b003600340d581210c9e10e42e784a50e1220dc9d881ad016e27e46218de118d906b62718de1209906ae34a816b018e146c11081d7035631dc60f41ab96de09045b841818b0a0c6c9ca416b802e1c6a068c24f04862d32010c5fd10ad006e010801b0b9a00642da800d002e1aec0688109018e0c2c0adc687098e0c8c1674109818e01344ac938712b50346185804d125e24b449384c70d9501ce0dd80728147) (q (ReplayFast.packedGroup 6 0xbe610684068177128c00d80c70f620be405d82ef10ea1c0205dc2f900361ec425180c7276600c400d835504320be43d884a3018e02ec94685370b4616847408a13278212b41a983090692146a1a9c01b06aa08641a3c81f05010be61a3887505f10d1e1a6801b0f62128c3a942f9868e00c41aa801b0432207c3d880bb251a14dc2d185a11d02388c5098309095a4f02138d441002d080e3d2805a8397080c4fa419f8a76010c0cf40db802e02a60269181014f005c0a69440813f029c456406d809a13448fd4011813e01341ab809f002209c412d40118022027c2ee804d06a60c84054827100d902a60548ef880db005c33f81ca8023027c415801701c25104054809f0bba0134036801105f101b604f903b01c2177409b808905720e34036867901c2036c51b438d81c20e52054c09f0bba028433f8017009a199494284db01820e3405444db843249b204fc017009a05cca20809f09b602848c044db82e6005ca20809f09b601348c080170682013427c8925208e04dc1b087ff040a13f62d3853b0bb513e641f801689b7013409f823b0a76028417c84cf0eae507217cc13f002e0d044929047026e1ffc1af40a1802e1fec41f8136813f136c026835102e205cc00b84f904ae02842d38831013e495c17e84fd0bb60be4297862489fb1344874900089f305cc00b9441009a047a26dc173002e510402681710476095c31189930b5a495c303449b8b4e0cb224cc01709231264245425f906200249d4405b87c6005c12f805a88f72e942c484891ce600ec541932a886b17dc3ae405b80b60f8e11e890e82530fec7b2405b913a10d40b683e3000a005c063847b0226016c92b81290922246a24cc7af0946047a23dc017018e1ef423d44918df6247a23dc017018e030411f80970f9110d6063835700b6005c089917d01ca438433b43e3a96a096c0b98cb907c5109624587f7023d0d8e37183630dc10fae87c8e8e87a318dc302431d812e1e220b5c329018a05ac0a8423d87a20fac11e831d122212442128435122510961f588d1068211ec48d881504d624642128deb02f112461f588d108f6246c1358919084a03144898deb25fa245a18ec3eb11a20d0423d891b04d62464212847d0b5637ac7c78f451226245448e80c5063a1e7a23dc3eb047a09ac48c842511a200341a08c590cea244c062843512221afc38a8f5f1d36247448a86370996054423887270ada498221ac3eb06de2342212c6cf123e0fac468811520e2245a1f5c26b12320034063842507d6247c19e94131e1221ac6ea88350a5218bc2f9865a87d70fac48b84c5086a246c23a845fa07e3d4a21ac3eb122e00341358919084a031c541891527fa05a448f4425884a0fac48b891d22761e549fe8e971d22247a212c91d07d6245c48d84250c6e0b2a212c91d12360b1c1f5891704d6246400680c7197244ec81f8d3b1aa6247c18886c5067a353c2e686ba87d70f441a094a928ce3d2448a865f100a485448e831d1aa50f46134889c878f1314a0542d785ae24c21d8c47317510dde0068786843710c410d435ba7a204fa014c02909310d0e23890bc8453062c114414d829a096a05dc0bb00350cb63c48016846b1ac47238d1b0c7a413433a8f1683af133c46c41b38ba218d209fc11f0469022e06d808a822b09a4029408b87fe2d9a029c08b00a642fc45686a91f1e2294a4e889c81170d04029848728ce13cc04580a30dd6013419f914c81171baca338431217e045409f808b0287251c49d80c506dd04fe37584871f1e09742c48e950c4a171c3038557173e198208ad467217e3e3c46c88e10d52527446840538dd6013402981151f1e04fc0eb84f902de3f6c25684fb08ae4fa40a181650642063c0d98fdf263a1aa437583b117be0b5e1b3893e831f4bbc823837706ea140c0c741b382de30c209fcf8f1e92237c46c86691fee234208ac8ab0cd23e3c4528ff71139014e0d98669065a48d43e092310abe0b6438c915f0686019c7c782d709b618942ef8cfb0fc21f94396844702a2053c1be835b00a60e5c09f912d1036045449941b3865a20e441e8f8f129e13241e389391e8a258c0d9891a878f3e3c4a7877f12350e1e91b84f286df33b40a8418d890e01340c686e11e5a0d8e359868c86870cb491a9316847f2b2c11f41dd8956077219cc55f1e190c9611d87eb22110af680683e681a729ec54b86c51525021612b80851f1e028c09082bd121e4c641c18bd101a6227a15ec257057a0c947cf8fc30952129c24384df03160f441f8815908ce19f4382857d0c4d0c9612b80851f1e028c1924085802e05c404243258242197c448890f26322f7218bc92b1db2249212bc0a3002205d47cf85dd10fa095c44f4301895248da12bc25701364acc32f889116ad095e51990a701c7038c07380ed153102163f983d108a613ea008c011009a005c3f983d108a60e2c8008b8d07e616b4a2086270bb6017e29d9180802337ac026818b00be005c3f994411f1e0f44229838b070640045c683f30b5a1f2c0088085046614d4417888104ae0c840e5c8ad0b820c0202fc87d1bd6013402f80850396026c91f87a91c560d0a0e5c1cb064a0fc20e5c45302ea13ea069c40d124102161b1836e80bf028c719805f0fe61f6c1e8838b171a072a02fc05f1c66028c0c580d3062e00e406a80851bba) (ReplayFast.packedGroup 6 0x2c643e882eb153e093c58e4029842e084c0fe8d711a1a031c0038dad0052010c17780a68053085c1098d71289a36440038dad018e07f468681a3033614d41778da71a620a246a781f703a62a4c0148cd0830b415c1488b2f0c16167410a8b19018e001ca268b33164614941ac822f036e08a40d1853505de2cac57f8545030a0a243148b0d0f1613fc0ef86470eb20db45184229818e010c114422f818e1ffc114c2ef0665087602988ae8417082c1f14219a7362462107c307041e08445848285069d08361068afd050e2c2a106c2a1052a2bda0fac3bb03a608340fa8ccf0492360a106cbc304922e4a0fac295195a092469141e783c21ff20d7c031063d06461ce85210ad60db2097c12f115d06369d980c682e71adc17582ef035d05c649483fd124505866ea86f90b42145a0a6c62701d6188a0a1d39b00b5016601c80890102121402c41378b6a32fa053cd31052a2f62050cce117420a54689407380e6005c06d84f9026e1ffc82380a1000a013405383de824f025c05c4073809a495a00ec073003a397401640df809a416a02fc05f042626d200ecf8f029a4ff406f848709e612ac82685fb003a12a486a8f9f00e642fc3458675009a06d40a1869505be3eec78181612912049c0ee4161847e030439f81ea8287037c24384f3095641342fd801d094e3e7c03990bf0d1619d402692cb273207740a1823f012e1ccc07981e71bba16520a1d0bf090e01cc3459047024f216463440dfa8620c842438073217e1a2c00e86370cea01347cf84f30956130482681710bbe050c06f88dd02c2238206fc0830a22177c3458675024e25344a180df08e24de41be87270ada10ac1b29365076603dc114823a824f05844a392ff024d05862dd8d9f07fa21a20a1c161028605cc434817706fe295c06f417784d624da0b9c1f502a21cac3bc82d706de451449b417191a624a4491816d877a03141fe901081bf23744a19379018a0ef415e40ab8ef20f9a00ed0251be20034026801d03c215e42c2873d015603562d685a1018102ae0068df1003a1614331902503c2298c0398487009a173c75c82f70155007606a8df100e619d424386bd209a383472e85030a0a007206ac67500e637c42c18577001a18ec331873d0722163c2438a630d160134060816d047502ae34580c080e739740b893fd00e6035402d804d1f1e05d40908191114901ce9fe93fb0bde121c006823500b605c46f586090cea19fc02684e31f3e13cc7c784a7024205cc0ee8177036e51f42c593891f5e176c8708225031a037c07d80ab0ad201fc5dc81f51ab632f463f80731ab907d680780c505ad063607a933482ef4ff402d82df057e41545d183ad23ae4eaa0b9c4871e724fec2f785f3001a08d43d3850704de4b2a0b8c0d5090e05c40bb8235115a52d40b9892c82ef42fc42141738682121c006805b046a0aec2798f8f1e7213044a88637201105c672e8171061e016a0b8c67f0cde0c5a06ad3fd01c2397406a416da57a20846f8412f82da0c2c18c812f115a005c354847725ee1e5c73785c126b905b644f89e3025f0134453409fa40e027a05dc26707b5027e22c844f076a116422793cf076500a607482610051017e0bb89b4800b001405d8017117a08740b683490176001402f812f002e086404f91590a16003429d81a30fd651342528171083a18b40fe82b082e3002c25690e6825f005c18c813f064a14ec0d18171007204bc011409f800a005c04f83190921027e10e80050176005c2ec8499069a22f40c18007206d017e10e80bb02da0d34586805f002e027c0b681a300160c6410c9357018e02ec140822e82db05b400b417186960d54184800b1c460bfa0b6c00506a5027e29d805f800a02ec013c8bd002d001610e80bb002e169c04f816d000a176c29d805f018e0d341778027053e2b2202fc05f002d001618c8005066e0d4405d801702e204dc25f4171933e05b62d380170a6e176c3688875000a0cdc10e816d02e205cc1aa800b22aa4e2a0b9c87503e9027e2d38017013e176c29d821d01760e542d38017013e176c29b853b01760d7a04fc005002e0c6419b84e50b5e220420f84d3109500162d3818b043a005c0028173071a0834a27809f0bb21f9c405851d0d9a16ba04fc005071a08740b98017041a513c24385a703160d8404f818d0a3a16bc16e943c813f08740b9804d0176005c2ed85370a724834316854b00b6192c04f4361890e169c0c580170a7626fc2ed8f450dd219b41b081370d450836002820d09a2005c26f80bb13d6212a1c6c0db002230ea106c005009a169c05d80170bb614ec29b8539241a18b410688631311083600285a7002e176c29b8539241a45ec4184177841a275a002c21d02ee169c1c680171a3e00142ed438d8a76087405d8017071a0e561a69180871b14dc29d801706bf460406382ef06e10d5e101810b13ee016a10ec21d0b4e005c1ab85db0a6e14ec1af80c705de0a5a1afc21d002e0d5c2d385db0a7602ec8be4357802e08742d383571a3e14dc29c835f09a612f4316435f843a0d5c00b85a71a3e14dc7704357843a169c19683190012172c1aa81f5817607d21aac1a3002d0c2600b914d06121fb210ec355017608721aac0bb002e1fb401c8101288d0d4e05d811e861304fc00b841d008e010c1af862c8177005c25180bb0ed9))))) (q (q (q (ReplayFast.packedGroup 6 0x9e01380e9002e048e002818481d306ec074410b8aaa4a92074c02700362b04528810b01d204bc25a829e8217001ca228016811b2c040828b14804f09c4003804d02fe009c046822d09461592046c0c7231e09cc174807582120b82013cfe71b61006e063801b004e042c03a808d024638740d5408d818e01d400d8a0f011a006c0038ce905d2090c69e408d818e01d400d8a0f000e023463282e923250236063829d000e2e8403a801b141e0ba41218bc480eb042c00d8007045a128c03a810b045a4f3c0038125011a07fc6844125818e042c11684a3100e05f41508289004e2f64698831f05e60492046c0c7021608b4251880702fa0a8414487f70a0614040138007001a07fc3098ba119c20c7c179933d276a023405b410b804e006c09a800715ea2c340858039279e090457181d524e21a743c9410b826a006c58680c715ae0a741428aaf15fe00de08594ca804f001c01b8027006e005c01c8172806f005ca208037002e128c003819d81ee15920bec0071a2607fc6d64037800a041c00b401b80364c2401b8017069a0672083c00719c64a046734037818e006c0838037261205f407b8272833b001c1fb417d85d2006c08380f701e2042459f82e703b24cca083c007020e0ba408482e703b2094a083c01b03764c2401b83788037006c003801703ee22f201bc037020e0b82091c0f70375041e0038017069a07dc1fb4037800e00dc00b82dd28be06b201bc1af024600dc0be801b1c36405c09080db020e120c33a869b08ce0eac0ce401b85be001c0ef801a835f28140d782dd03cd006e45e801a83cf048406d8109067a0a5a0d7ca05000e0b7c00b81ad8f6222f20bec4e301b504d609a80a5000e22f409a80a5000e006e00d8238826b029401c8173003604d47028c68826b029401c8173000e075409a8ca704962d3460680f5002e06ea0b9c7ed030904d612081fd03aa001c122825316922ffc00b804d02ba05f2093c1df142d046605081fd066500a66e480e907b1001e003831b0051043630f85b7016d00a6003801705d60424063822105de0434003801705d60424170800705d6005c08480290cbe10ec00d822712fa342a04cc02b10b5001e09380990ff2049c003811920ad049e04c802882330264014811901320bac0848f1f0d8d046620f81190db6049c7ac845102e5046618f8099800a046404c8007055a02640038119035a0034063831905de0bac17a821f041e04840d7841f073e10e42418657287a1c9208cc1ad0232001c06e81e7000e0bbc04b813483cf001c04b834d0f5a0bbc1bc41ad8132093482b809906324a343634135818e211c507409981320bbc0638135055a096209ac09905de031c09a80970f5906760f28086826b1c041a68690813300a400b819d03ce04d43e88098826b187c0184099805206741a68017013220340d64099813200a40ce834d05de0bac0638859026a07d204cc099005106b600b8e3304a90676014801706320bbc06381af04060834404861f002e3f9c3e54119805204640d6801705de031c0ce869d101208320cec0290232005c16e819c835b005c70482bd07b9046601482ef002e031c11b8e1320ad00a617581090232088411781190442097c014811905de031c42c833282330bbc06382e106e1043e2d68766821350c406dc10f007a036c084800d0879043e01e800d01b610f4496804d10b9036e026830b021e04640d680db12a506b6185804d08e206b44ad83270e3906b618580c722660abc3434119818e013449290cf124d043e06393190616031c0268119265e036e275894a807b031c0268179007a04841658b7c807b096c0268179018e036c18f810f17da08145be82a9035a00f2087c01b1c0a3824087425b809a05e4063829704b611045be831f0042088462382a1052a307c60b81d30d710a5e0268179018e0a5c22083370c710a5e02681790906031c1a58c31230a0c7c00d802118860a5c1e68e1d1581096e02681790dda010c0858c1704b61fc4010425b818e311c1448c1f03a62ffc1249314840b01340638205287e0b7c15f4205809a05e406382df06e5036e24180c70caa134c8c291511c0a0a5a054c1152796254a039c967022a24b2036c01700da20fc054406d80e6005c026812101b610940398017034600243fb944d0c5a0134002820500da01cc00b81a3001221441964205802e126c1024073802e0d4441f812100e601341a8853f0a76005c12d944106110d460028503002e01341a8831d06b90d4600b804d15950d3e6a982a71769080e25182bd0c4d06360c68202869710ec21b9151052d029e05380c686931b746ff4337863e0082192c325151a35dc1ce8d7c864b0c9453e83a11af10c961cd8416862f077c42443099c52411c1ef8016860f084c51642ed8c2a184c6b142d793a6084c4f9415b956e0b5a012c02503850426084830b018e01340ad81e885af197c45d91f9114908be364822e85974c64169811911b10b0685c849310cd087e06389d905de087a0d3c1a711d10afe0bc81aa857b00fc29a81a281230244123824119a50ac620788da853f225c169889e85230aec160892a84df013416988df11b60b2c4704181809a249c0c0892c841b0eec10b820d1005093e0d382ec845f3f9c3c44229815e10ca0cdc05b1231061682b802905222cbc0c282151662) (ReplayFast.packedGroup 6 0x298c06f82850eba10d431b843f11dd030e0618245000a23e408a88e881870014474801d11ea23dc16c8235018509164798235800a09ac47441b1800a24b20d6c00512510346068824507420be4003413194b606c2089c29f05421a6a010d3cf024e217a00fc34f0536262a00bc00d002e08d433a801d09c6016c62c93fb286217cc2f7801f20aa1a7c2c5861b0232425c3878121141e044c15084d50261007ea1893fb002e19d400680210d3618f42c5861b05ee030400f82a08043001400e802127fa0ba2099c00505bd0086002805b001a005c11a870f0d2a50c49fd8c59003a082c01082df024206b41398199242e28940d684e309aa04c4099402185ee522428380c0802f0084006801704ba0bc200bcc59002e00842448483003a016c9fd85df04b20c3c00b80210912120c33a801d00b6404c162832103ce0d1434b874d03b21dcc32589c484b3271c4e8842d139d005e62c93fd0d7a0084241805b001a391c1908017098a0b3c187830d05e225d40b589ca802f0014723832100421224241801d00b6003400b8d1b04b20bc40908179061a0aa200bc27b061e005c4e1816b12e509ee15d8ea08043122424184690cea007402d93fd0d7a3134179800504f600844d4911d1359008617a802084f7001413d42f5800a1af488e89af147225a2010c005137626e44d984c300410bce0028675275a17bc2f9901327fa00740068d1b106a0a540bc868d03560bdc54242f18032346c018420b800a082a102c4d30c0906ee3088204816b138c05a86f71bfe145a087cb15067a043c0d141ad800a0cf40bc4123877a180200bc4ed054e3eca002c017024606ec42c8005035906ee00b814182e60bc40dd814085e3085494e42ef8fb20612176c5b10ac9001e003859285af001c16b42eb800e0bb2114c00704510ba600392e085bb001c9714143800e050a02fc00700bd0b4e003932a8433001c10c40d5800e0352165c00708f5034e00380d2831f001c0c7404b800e012a0eec00703b90afe003836282bf001c0af41a5800e0692089c0070225007e003801e82f7001c0bd42bd800e1c2a007c007001d09fe003827e8293001c0a442af800e1ea2156c00707890aae0038b1a8553001c5a0411f800e047a150c00710590a7e0038826853b001c3914297800e194214ac0070a8d0a460038fa48513001c1ad423b800e08ea143c0071e110a1600386448503001c9e2423f800e08fa138c00726a909be003915284b7001c8ea4259800e4aba129c0071759093e00385d6849b001c8ec4245800e317a121c007229908e60038770827f001c09f4237800e2982117c007088908b60038b12844f001c6414221800e1b8a10fc0071621087600386e6842f001c3724211800e3592107c0071ad5030600380c0841b001c68e4205800e2852101c00706090806003830283ff001c6b141fd800e2fca0fcc007148d07de00382fe83eb001c6b441f3800e35b20f3c0071a7507660038d7483ab084c10b81088377084408441af800e30a20d6c0070f5e005a0d5c0070ced068e003941283031d2418a417d80a623e20b9c0070f7905860368161073607ec537416183f633fa036c1fb1a050046008806d02c200744554161843a227a008c0110c1203a2008c011113d008e00380228283001c6444135867a0652097c00703e604647844125930a3e6a08ec7d90445046629887a68213001c6b84107868205fc25a88a7112e041c97e88aa820f1af413588a9189a10bc44b40e99152041c07488ac820f001c02988af003a0b143f483411e8a191495782e10b0e3502074c0071152014c457801d11560b141a08991112e1924172810701d230a2083c053115e1fa4188871e8187001c1a0819b05c2030a074c007068205d407488af067a4a82074c4e70dd6014c13584e881b7001c3e380db230103967c7812081bb001c21181f90316169c18940db800e1f1c3b640d1800e0802063c0070915029e00382e106ad0286003924680eb001c6114065800e00fc0d18503063a19da026c0070f5d00f6a2090568063001c3704027800e0392010c4011099006e56d8cb1079a32da004c41308222552003c009002e001c010801b021225f4289401b8042002400d8017000e009c4be8ce9048a2d540ae8c1e804f002400d8017004d0086004801b002e00841708027867a036a010c009002e01d200dc009002e009c00d804d006200f433a81790d7a1bdc0108b7d0242405c7cd8bff049e0a5c11681008043002400b804d006205e408482e9182e031c14a8287188e307c01082de8063002418d8009002e1e04063803111a62384321826e8063002400b82d306360602004c0a1030a00c4026800900ca05e405080070fd65122032c009014200c418f800d018e048421e829105c2001c84d8b0d19d21fac08e40098062029c17482f101420c7c35b8027000e003406882ab141222f440883491f7e05cc29d80090016058468f913d00ca086a068c0a10309029e0508031063e061436c80dc814303443d880e9100e0284083817d03fe029a083c0e90fee14141a340a18f6203a440387f70a0a207c00380c705020282074c10701a300c402680d1236a33ca068c031063e1b642518027000e031c0a082e90f6a03a407980d081d300c418f84a30db21d4a06ec0070232031a018c0270062001406e82030309)) (q (ReplayFast.packedGroup 6 0x18240458945107a20e40b38965065636fc3ca87970f323a5c3a587691d1e3a443388263093a1ab435789630de6177c2f58dd902d20d9c2768409079e18dc2da852520421e2c2549369076101ee03d83cb038901ee00a88df01162514067816712ca255c26b807b02d211cc05f837d05861e543cc8e97038a3a3c33890f2817f11cc0e2832b0116251406783f50bbe13144bd407b838a022c4a280cf02ce2594195841f12ae20ec1c18dd924a6120403d84770bbe071c33392b102f900564ab80150272253c0c780d312c6131c05f88ab026e05a42398f530f2a2e2406b4137838a022c4a2838309023e1413940bf92ae02fca358136831f255c83889648273255c6df87951712005406bc251026d00564ab808b128a20ec06b8965002a2d4c0c980bd0952093c4b1813717121e5489d4015800a07144ab80d712ca0ca40a5816908e604e4069896302f24bdc3ca8b8902a20a6c00a80bd1156019c07f413992ae035c4b2894f1b7e1e545c48137129e05a404589450bee02f4960840906ce0f0c0c78d8a826f4cec0e240d7838a0ca4919879526e21bcc378844921f1022e0e2808b12ae05ac124408b84920f5c0458a7712ca02ae06b84a10155022e09b808b0bbe07141248329018a3b0c3bd872f02a104de7c7894f0116177c0e28249065203140a583d7077a0ffc1fc88ab02d2121423881510e521cac767877902720f9c1be83b52442475c791408b842e09240628f8f077a253c264808b02d20dfc1fc8c5d06ce11b43ba87770e961da41e781370745022e0e28249018a1d5c25586f70cce4cec394874301163e2406189831e4d022e12480c502960f5c04588aa8493237c124827912ae0fec0e28323067a35fa13cc1c50492255ca3689648493071446f8217049201c412cc11512c909260e2903b02de0f2a10bc95d04d60712055c0c501ae4c9c79d849d0e56112c055407b890201ec7fd41c5800a24aa0ccd06102d105de35b8216825f001440a40d3801a0a12038c16901a605dc19e812f00e206646518f990daa20d42ef85f7092e18dc4a092c31295066603881c501a605dc09782c702d225543358eed0f821d040bfc28704fa043a038c12f01a605dc038816912b239c4456828704fa52bc38c8741021d04be143827d01a605dc0b4812f021e3cac782412f881205a2087c2c71d79034e002807101a6227c0d89407021e0964580410f800a501c495828704fa05a40d685610cd60b3497491df0f821d0412482b281a701c4069816881d3001449140d3800a03840698b3501d237ac1f48b0109a202f4201894681d300149fe892a81a7001419e80d312563dbc0d840d3a03a06b2038c27902d20a1c13e817f00e205dc16380d301d219ac97487c10e821962069c27902fe09a4038d01b000a0074495800508b6119419e8fc109c6115495c801d01a6030c03882e50f2602247ad40d3867a09bc08786d5033219ec13d8005113e0cf4137810f0daa066433d801d034604bc2c092d3119608fc9069429124a034c32080ef1b4509ee002801d05c24a0a0bfd01b000a0cf4232817f1b8909e69fe8b010106096619e826f096a1b5408780f30b9a208c0a6823e81070cf41378dd51602043c067808284a708ec09f853b0ba502ee00280ba82ef4ff40b4817704a609644ab847325ee1e843aa884484b3001418783e284a739c41e5417782ee094c41d896312ae298c06f8537021d094e00e940712b105de0b493fd12c60cf409e8f990bbe17dc25b40bb8176030a0b4c16904ba09e20b4c27b02ee09e449b893d04b205a46f5801d127624c449c8253058e19ac7c79379283624ca150c30f059d0a6e1948eaa84b309e424b825882ef09e40bb8279022a05a213dc26b04f300144904169800a096449d816912720f8c00b9387127909ce13180c284b305a449a8939103a005c49e946d1262097400c82ad0c4505a649a92fd000a05a419186bd11aa051419e848d0cd60b1c143827d0cfe098c15980c30e8a1d0439087c105c249220b4c67f126a05a449c42058cd21ecc96a825d07a105a649e866908ea0cac7a787b304ba24ec96a81690c6e0814499425384a624c449a88d505b244ec3ca874104e6096449e4273926a31ec89d42539262094c46a893305b209cc49e81150eca178c49b427385b21904237866b25ae1f043a0899b050d094e46a847f099e13d40b78269114108d6002817e8273019c03f813905aa030a0bec7950d56255a061c00502fa08d447c832b018623c412988f5130611d47e887b304d623dc383824507b5094e0be823511f219c419580c311e2094ca0788f684a708d447c80c311e2094c4798f750fca38bc1e3425382fa08d447c80c311e2200463c88ef098a36fca3687950f2e23b474b874b0ada0b2c74788eb093a10244ca83670c6e0f3c2da8030848b18dc12e8834846b0914002817d018623c411a88f722761e543a0825311ea0b643e788cd04b33b4c1434253a7fa05f406188f1046a23dc89d8795171223349bc8c5911d908d60be8801050a23bc06188f1098a11dc7a987991d9e0d0c11e417d800a23a2061c00501861344474817d11f2007447a823504a61d5c2b182d905ce352a0bec00511d20454002817d11d209e4479417d800a030c268875711d61bac47484e702fa13a420590bf11ea16642dc8d9a846b030c7a288eb1002) (ReplayFast.packedGroup 6 0x16407b85df1f3e199400a804307e212a40e24043802a17747ed838302d2050c09788e311b204f40d38994807b038400f800b004200f48b590a5047d00f6021816901c2007c005802100fa00f41574043803e002c010838f01c250a411f401f809605a402e8f8f003e028c6f5805508a6121c4078015124a125c03d855f031e06c426686410cd2010a02ac01f00aa13cc25680850042189c00f805d001608fc3d185f10716118c2fa818b0baa016c072811100c204649d940558016008411f805509e613ec254905280ab021400f404b9f1e002c0108383090a4b949108041047d010e1b38f0c803f002c01080c08017002c00f8021010a08ea005c01f00e6133c2688021001651f411d80a30085002e03984a921aa3f6c02a804b003e129c0c3802109be189c311814d01f614d41f684870cfa119c9d5800b0259015603984a900aa0fc41c5808680ab0154043c039009600844308086809701cc267904709520e0c2428fd925ca0ecc01c81e3234a13ea00fc073099e411c254801f1fb24594972401f80e612a42688deb02d2007c8b283f30bbe012c7ed80f71f3e005409788e311c216fc0eb404b803e00844308ad8803f007c42c80731fb612b42558deb02bd007e42c803f288202cc049807309520fc4230846308a6004402584cf09a2129c010917b0c4e007c2c58112803f14d426f94d103c2016c32f801e838b3f6c2ee859b025e05a447188e10b7e23620d3ce651fe1001600281a682e300140b8418d800a417a0c4c00507c505e600281e880c300140304175800a22420b2c0050435057600285aa82b700144be4155800a47da0a3c0051fb9050e002896e805b0014016413d800a0e92092c0052631042e0028e6881d700140bc40d1800a05d2066c00505c103260028926817f001444f40a7800a234a04dc00505c90226002833e80e701cc03dc0210c4d01ce7e1875700e60e1c1e1807b002202240f18b830465022629a859701d615441fa407b80e60e1c25d84b90eae14d47e18deb1fb60e242cb81e301f621640af40738eae14d47e18187004201742f880eb092a3c3c03980cd01e608ec3e8822903dd01ce02e8f0f0bea17c429a84df000a12540c3817502aa18ca02ec0210c45012601f80b88087001400a805b1bd601cc2a789248043001402480210c36010c13a815d1709012600680e500ba01ec010861b09520fbc1c5917109a212b425394331f1e4bbc13a852f0502090c2ed90e1047a026c024827e80f7008430d84a907de0e2c2688043286609d47c780f501123fac0f181e500f60632044c0210c3609d402180f52866022203dc58b03ca078c6f9814280bb008430d8043286609d429784f308a63fcc02e805501ea022465a8feb0aea078c0c687a70285017600280210c3613cc22983ef097612e47f9844f1f863e3c297826f0406080487081c7047a37cc053805d1fb6021202ec0050042186ca198f8f25de09d443c80c901ca0122021c4fb1e1e114c63840218042189402e84a9008604f48d08f9a8087017426884ad0956129c01080bf008618942fa85a10a7608f453a80051f1e37ac0af822f1fb64cf4008805b046620140ae8f9f242a056a02ec005008637ac19f805d1e1e010c0108fdb02ba0044119944104610176010862509e6114c2278f0f0086137c09e805d21c20bec17e919901f601ea02ecdeb027e01741f884b90976057c7ed8124817f06240c3813c808718942fa85a1004248f47c792ef00860344279845304de1ad4189880f0a7602fa068c4d1095a12ac02186250bea096c12186b509fa05ca021c021247a18942d085050846010c068824321c2095c11e81eb01f5034625684ab084637ac26f80d11c06051c0b284f108ce19cc0858200828f115c0ac84fa81a312b42548fca808718942d08f0f09e6114c22b804301a244fc1f840d18a32141424a81550bd1010e00284f308a63f0c78784230a321414010923d1f1e4bbc0b483250c4a17d46f584df10f210c449284a5038a12ec0a383f1019203cc10b813f03ee231c021921507ca041442980d0842f108c28285a1047a07ae082813c838b466410190e101f5057e002833f040504f63c881eb0185016607880f714f10086010813d006a1734a2080f709f602e422991ea8043008402c807b810a04fa02cc07b0b9a3e3c86985690042001401c801100b2407c0ef8805066901ee03d81c5007218942d0815f0bb5071603d86250b4204fc02f822080f714ec0b94021804214ec0b985cc80433f6c2da8deb042e00e40af8021022a01ec1ea40218c4a177c010415f82be0062010cf8f1bd607142438020847b0894110c1c70bb5085e0028f8f21a615a403385b51bd605f407a8275071205ec09f85df0b420c4c0518423038e176c0e28705090e1a8c15c805b00e64f9449241c789be0064268884a838b249400a8005031e24b433486410996064e354920f2009063e002892e82fb022c0b4413d827a03c407b84fb06023c3a09ecf8f21a650a209cc2711b4504de340821305550196013806504a9035e002881681a7134c32a822081a3222406140bf81a202a61db8168811730fc61b8399186101ee08a801d1f1e121c8008967015208f200ac1c50116251400a82171bd6096200ac1c5027a071400a88df0116251403d80cf079501ee4ab807b129e130c0e2801511be))) (q (q (ReplayFast.packedGroup 6 0xa42e48035024e00f40ad865506ed012e26f84af096212cc27091e5039500f601380191f1e00246a44035804e00a411282311bee00ec03f8288805337dc014807f1c0900a682383af1f1e189c0048235186d009e01e813d0052017ca208029007a00d4297802702f6012c2e280b90b1a15d40b48313057e016c14b862f01b641ac0698023013e078410980c705060a6455240d38fb6079450740c7960a2c0c1cd8a2a817300f401381030281012e013811f013e30ec01e4027807a012c5098169004e03dc87081610045027e0b9803c809700f401a804b0aee15ec2b987dc809700f401a852f013e02e402584a30499027e04f80dc809704bc02540b9807a00d42978591012b061c0a0404b8052025201ac03d004e00d407b804b14264774020853912da476c22e83851032120401480d30129012e013803501ee008c0fd83b702d200f402580b9018e0e6c8708d00818f438467e40b981ee008c0fd8420809703dc01181fb076e05a4025839907424384534404b81ee43845354035806a137c01e802909e6113c07c4035807a009c07584e50229009e01a8565006a03c442c8026806b03c402580350676031c29d85b100fe1f6c090919d02f9012e078804b017104be01f814081731f8c07880b9007e0fda078c255005203c4a2282d71095045601481bb01f3212c08f40f193aa008a025c0971061010e6cd839d1b1900f60148176805f1044064400980120042014c02909a60504823812f007a03e4017816900860e64025404383aa1dac116402f825e05042699047005200f4078802f0952134407c825501ea3f640718627008503e6014812f0282134c823803d01e200bc42c819c81e3008c1db816901e2216407c8428807b00a42698141208e04bc3ed803d02d20134078c02300960e6c10a83068097075408a403d82821f6c017802909a6411c09784d1095200f478d8f550086005407190611fb23acc3e8804b022100f60a0802905dd00be0149441030900a62698141025e134425486d701e20044a20840d02d20044823811f187600f431290610fb616340cf8029005d00f608f87d1007903c60a086d702ba047c61d812d002a052c07887db03be04da0a5c1830281040e081811e825f04bc109802280db01b40fa412f80462c9c0a0885900d9045658f8215043d01c626382a0809703cc11d4021804201c4470804b096a259a025c04b036204bc08a8958825f1bac0a94071829604bc0388d6112b101c6097896700e206c2097c02102be256400e812f0029057e02581b125fa005c00a404b92be09ac0d84021836200844ac80eb046a054c135804a82a711dc0d8832312ce1a1c33881530fc21e641f54153858a3b3c3a193eb05660a340c44021836200844b3807184d2014c1b4402183620c8c00e801508fa19ac1b4800b00e2251c47080211f1e13649bc80c500ce2544394872f06de106c3b7844d02d2121460e4071803a005403887571f1e13044a881530311053e0a084fd030904b60af814d029e51f4096829e82bf05340a78141100e06120aec4a302e5053e018814d8032050e0a0813d8946097c08f412d8062193432989930e1104860ef85b0823330dc30b8c3e822f15442a683f4822730dc30a8c428223010c09782b0820f2a3c1cd8d8e81f30e841cc8a87041229a2078c0fb0d06047a072c1f903a201d2071c40f07fa2502026c14110b20132069c4ab0b46164416840c189fa089205fc1f9148629045258a4f149a167c3098060816b08fc29b8084816703f40718010814703e41c0801081270bb41fb4007876e001c0b44087899619041668e63022e19ac2378fd7065e1c9c394856d0ede3b3c3a1842b0d123f4c15b836b0385017e09f840500be212a042c23f252604fa041d23d02d100b61c18168802300b40088086805b020c05f88a7115e00b423c88ac805b021404180bf0fd200b402a8c79114a22bc453946d11460b2c0b4824509d900b6304802c810b0214043c05504d602fa042c083017e229c00a8475115e0cac10284c108bd020e08380be80fb12140b4407b8eae05a2039c40b0331018614785250d8a06042e14055808622a2025c071067a09bc02181a30d761fd42bf4025804a1b02021c04312aa015405b804b1ede257423a81ad098a038403088dd00e20a1c1c7827d05b23d4c3ca87990e821dbc767866b1e7e3eac96b8fd300bb017415a40618086255402a80b700963dbc4ae92fd0359012e0d6804312aa131405b80550d6220cc19e88dd02d64bf44a1801501a6413c4a685fb0bf236fc23582950f2e012c2da874b04c6030c7dd816908123b9a02ec51f0049010e05b805509a21d5c0b48a630c6e010c3be89951f1e2532021c0b700aa134402188dd065e00744ae866b059a037c53185370d6220cc5c48741029e0acc09d827d016a0a7452f8f8f044a0334090821880b30cbc6e187c117121d04414815080ab015446e8083016d01560d6895f099a01644ae82d902ba1374335805d129a106c02a909f07262cf43e0806702d20d945c0887680bb257c26681ad00b225747c7815c80b302dc00e895503361d1c19482ce80ab02dc00e895d0cd60b346e190cd0c6e298c4af404b893e123c72f4043a77a01c201ec98701da52dc5b34021928e2c5c470401f899a064a005cdeb0042002c00f803d00220304051823f01e2) (ReplayFast.packedGroup 6 0x4c60b380548177182405d411d8c1205c2029c05300a904660a98054822718248924105829a015202dc05b00a9040e3048bbe8203182483c40ff8c124aea07ec609252103ee304929681f3182493b40f18c124a2a077c609187503b63048e3a81cf17dc02a40e58c1217fa06dc5cd00a902fe94781f2816f09ac06440b38a9a4492051c0d301e10276312805480af189402b40798bce03a2034c00f0bf602da027c5e5031d011e0c7809d01d1006603480188077028c30b860f041d0066702807b003206240238541030e411c02780dd00fe02cc07d86270c4a045401882310b8e00b401d80790c0e055435d40b380420154011830f01923dac20780c12322340c1238da080af1bd402a402f805e0ffc02b40a383fe183410840a181f20582045c02102820282040c5550aae119c27291af0cf227c203dc101001101d6268807a80c30ff41de83cf0faa1d2c1be87b7268e045201cc07d0205002e00580548067057427a84a9019e0fc423189a48063036c08a4011884e0642004c033186e00c400480c300aa03ec01c808100fe0042004c033001200c408c80ab018500ce61b803308160152019c009186e103401880610186208c2c580b30115002603a800900aa30dc03080310186208c07d80a317da02040598c310a5a0e6c0198a510e76079416e40b3809e02bc03c40a3986e078c0cb8a510736013c618409787f203a203ac00900aa30dc0188075018601842e680810072004403c808b00fd00e661b808100aa01d403085cd0062030c312822b015e303404b824100fe2ffc0828038812f013c045408181de039c0768a511ba22cfa02bc00b01d1002608c8c370012183c622400980ae30dc33280e30c12005400482390a9a382c8c3841300fe033c07f40578226008408c80570c12464495d85a50101024e29c810c8103020461b80e307de055c0164057835e14bc2988056810330dc27d840b00f901e6008807f00f2013a03ac11900cb189c02a406180ca06ac87086830165012607d8054806306dc018804900c2019c98281bf17ee03bc410801080c306dc02480310102018441080748103012499f93cf006101d6511801101da2922030d3050371015e62186c5188d012601880570062154c0db8e070062028c02481b7023a51d202bc553036e46fa024c1b705c500e651980fe80631d6c04081b7006200e42d8853b0092024c1df8317014501260db8d3900ad00e601881b7007247143814039807249ec0184039807200c407e81b701ca01248e080a2809306dc01f822324e202fc0e88c39187a304c0308c06807306dc0498255012e0122018c0810072062c502813100ea064c0e0803117f501862cf8060832730e4018c6c50062008201cc18b007206dc94a40fd810206dc5e9818b140a00e4098929501f904c65fe81c1187903f60db80fd17a606dc702813118722af41e68c2c826307045598bf5079a2fea07ec1b7007e068428080fd0262062e0c581d1180904c628285010261062e5fc81bf149503f60db8e1d237e099403a82a703362f2c30a8617187101d60fe81c100e902060db8081039e0b6c0e08bf08103306c0e681bd149646f45fc40578462028c02b8039010203f20c2c5b70307188402a4103805a040a0b5c0f900a903c6078816a8303081c1288c5c801b0434006811482fb01f427a417b8c82106c3358dc31fc62cf43e0806707260d9443b837d020505be02a80f902dd05de01683f482df00b4086416b81b604320b4c7950f321d043b786c1179252ca0b0c0d3005a04520afc1010969038601683f080ab06b413480548103038404040d981c20362080c0e10469034607080d08023040400840fd81fa004207fc0ff002101fe03f801080ef01dc00840f381e6004203cc079002105760b78010819f033c00840ad815a0042057c0af002103de07b801081eb03d4008414f899a409a088c027029d00260888008826b051409a415384de1aea04fc331013d024e049944482531314094414b804e176a0a0c027041504f629a92ac826f009c15e412f804e1722093c0270ba104861c78374822b0ee40b4410d876605a2081c3b502d103ee2c6816881f316240b4407f80fe05a2078c57702d101de03b816881bb12040b440db870a05a2069c48902d1031e3358c148173137422340b7804e1bf4148404380862a32055c58f02d1027e2f68f4280bf1a9c3548021004e1fba02dc027092d012e2f680aa807b4c7c3c180210c6e298a00cc027008e15048c5904700961954810801922f2061c0d28df7001a00f2025c0cd0031003e013800e80530bac0844019803215046fb9047030e009c702857b001d00666fb8541208e061c013800f008e462c2408029001a38140f6855b0ab2056c7bd804b0032354405b404b9ef6043201ec0270902061c7109151036500ee119803581f60042014c0270caa0694350400d80760b4c0068029075e00d4061803d009603dc018865501362f9a025c029001a08fa01ec00d005200ec01382ae806b0034014803b004e0abc269800d007601fc7d39020801b39ac1d4803b004e17448c5856900520ebc00686a50caa00d40ad81e71a9231f46a58bb50546185c0cd40358caa0332006c03509023ac40068027003217442e480cd026601fc0258ee910c900d6240915106e20622014c3af004e15048238df70902)) (q (ReplayFast.packedGroup 6 0x1fc04380190151010e0108189061e4904064403580060762015c003005601246d1402b803201f40a1822b0112000c01580af00da00b4049402b8122493c0da80630229006600887c30572157c3428015015602ea008c075028608ac0528e6f0e9616d401080030022053c00c804906ca00a4054809501aa31d4048402980fe04ca00cc4cd07a500460098051029d000e00c801103c202d405286370572157c00180150d0a1f0c32f81891f1e0084011830f01920144018814e8033005c00880030042005403b865f0312061401485df061e0144266805b00fe02a406e8365022a018401680e88023026c001c695000614dc03680568007000c11f8021031201440848c9d05460a2c5ec8e1d1a61000e34a8a05000600840458189003201446c8810917b22a4c6d3830f02a619fc0db81d319a204942a480108007281434a86a5000602a401f804d020d000e02180a88003050c115803f00d6148c0e48001164e023c04c400180d607242918059028608ac01f855f01b200d406d8d3700561cdc3868003000202dc5454003807e157c021806b00b2050c115803501b634dc39a87170a46072404c8003005600fc2af8539200e04840228427016e00ec5e682a30235036e0a1822b007e157c05b8b2481b300fc06c8b6680d701ac01f8c9681b303d461b40b780d607aa000c0010131021e29c808700da0662006c07d005a0032002c0b70009015602a800481a30984002407980f20012027c04f0009011e0238004819b05b4002406180c2001201ec03d000900ee01d80048117022c00240cb82460012014c0290009031e0a68004816b02d4002407380e60012042c085000903160a080048183038c00240bb81760012059c11d000902be0898004815b105400240a382060012050cf970009027e7c68004813b04040024097a63e001204ac0ff0009022607e8004810f03ec002408181f2001203bc0f1000901d68e8800480e34514002406f9eea0012036d1a9000901ae077800480cb3bb4002405fa03a001202ec0ed0009016e533800480b31834002405384ee0012028c5bb0009013630a80048093102c002403f8c2e0012018c40f000900be30c8004804f1584002402584ce001200dc26b0009005e13680048027104c002400b81ca0016005801b005e0012005c01b000a004c037807b001603a40c683e106f5004e0028c3701a2006c03d800b01d2004c0c7805f00fa005c00a8fc3143606342f6878d16ce36841908159010201ac12140178036001403d80750042002c07480131342063a009c017000a2c0414381a3067a2c5436a901303e2039c06c80132435005e00b801b000a029c9a780c8802f005c00dc2690009005e002800b235e19e40178b66800b00240128031004e001406b80ad015e03cc2738017026a03aa00bc031000a03dc01284e7031e005c05380b321ba055420480a10029005e0188027000a063c3388025098a035c05680af01e6139c0a2819508ee05e41908f53025a3a7c3ca8799002a1d043b78ecf059a41ec79f8fd316ba4dd40d4851f072e4572002c005002e0094273812d006205e2002c0050062009400d8035017a012400a84c508ea19ac7a987950f322e243a0876f1d9e00fc05382cd050e3eac0298f3e8093001401a8031004a02f4161879517121dcc62e80e9019e029c01fc32f02a1006e0028031004a00d40c78015098a032c86e8795014e3a5c067809f01d10016013800501b60414018802509ce03ac0bc833d0231001600d800501ea019c018802509ce03ac16181310f3205e4767812d1fa6005200dc00500ce00c401280e905864ca410383a70bbe157c0c1400580ce009403f8005007e030c2628ec6800b01fc03b8027047e006407a803102ee05844f380c3000a0b24066801a807f00c40aa8024804f028c0268095004e00c40b980c10a76052c2d0811f01e600fc40f85b100da02747138097009100c6012805105861e543b98181004a139c02882c30f2a1d0402c80eb00620054191805b02fe252202dc02509ce0b0c3cc8ecf0ede1e543a0840901d6135c0678cf90d82092c4f74059804a00c400a8051207e0b0a029cdc31fa609f402e4051804a00c400a8475098a0c8c7a9825d04c6030c03f8169009200640544031804a04b4010832300e2066a012c08700a20574029810f0016009400e8949018a3f0c2568f8f065202241b7816b00ca027401882810c0d009600a808700a2016c010815d00a6043c1668f8f0652002c063893f00b23f5c062863f0e522aa41b7876f1d9e1d0c79f802523d9031e063866b2431031e26e80c6821f016c010800b11ae238c26c801d1f1e0054163866b11b24864063c07d02f5028e088811e8063034c051856900610146075808700a24ff4096895b00424e1c0cd4051810e005420c8051050e09f408787450e821c843a687c123da2114a58819a80a3021c00a841912b6066c19582d916d2014442287e1018e1dbc347415383a2030a043c153014e055c064801500b6008400580e91f1e0314197892506de021a0abc15701910586069816e82af002c00e8165031e03a402f8fc482ab0fec074415382ba0322059c18f014e0b0406440558c1202ca017c02f00a9017e02f80548143028402a414d8c12461a096c12d00a902d630480b4810b182404241418c12094a00bc01700a9) (q (ReplayFast.packedGroup 5 0x260648fe90f2a1dcc2308463000e00140c780cb01d20cf475a83ed1f81001e0058007001200140c7801d002a0004166802100a2353c006c089016601e40578d468017029c0038009004201440008005031e007400a84e3001611fc26782cd1dd61ca477b813b0146353a005c007001200842668005031e007400a892502ea025c002818f003a0054335800b00ce3f8a005c03901060d9419c400981ae00140c780df024e04bc28b86b109a2007400a80a7019a03a40348925224e0622003c0c9006203ac61b40058012001c07480050096029c058815c800f002c00386eb009e3682005c5df000e00143758013002a19a4008806f0fc21f94396801702ba029c0b280b902a200641be83f10782002c2a6800d004e092c2ac8cc680271bac04e90bf004201b40288d9e802319a433f802100a2007c7c78146800f00143758013009202cc0ae802d000e42fc00680150cd200441e0801907ea045c0054019814e1bac05e816502a2373405040118092004c03980e10a9a03cc02e8e2b0475001e7c780210d520144492853d031100160088007014e00140108ee30fbe15b42ee89251d820622002c6eb0022001c0b286c309a23964002866901421f840be876f02b60192008c007014e41c40644007800e0026064803108ee13bc3ca8e9700dd001e0a28017000e02cc61b4007819e058c01940058042396400a4003800a000c0858008800700540188003099a014466f879b0f76005c00380110036029a008c5df162a006c0274007804a030c0178e99015a157c00d818f00fe029c04681ec80071b0c000c189000e0004010800300a204246d682a5054e327409e8bd8800f00040108003017e008401f81388003000429d806d0055000600080190bbe015a000c0190022050c0108003004608ac04285390312192c0a1822b000e000413480351249001e00382a515a232441e48c8c800f08dc0038227006e0a4c10640238042062401d830f004500ee09f8189008200840088643002a192c00c8081000624940648483006200ec2218eaf1b6a077201dc53900da00ec1528c92808300840088643002a192c001801d00862494023920d0082401c0434043804200443218015090e192c2da830f1bca00742668c9b12a500d6906807a8057015c00cc0890b6a157c04a852f0a2a169c2d085a5003200540638199003602cc03c802f0f723cfa00cc73d0036013c68880bb0482076c66a40118022009406180190a5e07840424019802e009406180110006006400080c5027e16840e980908033000c6d5401180221e5c01580190186014c7f480c8803300d401580110f2e010c02480130182) (ReplayFast.packedGroup 4 0x1b000a063c001801d002a001c000803d124a107c26786ff000200140c78003003a0054003805f02b900060018007000a063c03e8001004213dc00b815c8003000c03e80070002005c0194001800600140c7801d002a0b3405986c3000201440068d448007032401880090016003c010801100064902008c00b01d2032403c82068007014407480c90f2e1d2c09483650f361eec00180d3021a157c03c809e801f0324003800f0022005401884c519be1e643b78ecf000a063c3588dc31dbe18dc10e84d3024a0622008c005280e063a007c00b01d200240648005031e035c093812f0a2e003c00a904f00f2015400b820701a6045401486a2801f002c07480c90062131466f87950e821dcc0078321105201c2007c0d7000a063c09781270a2e3bfa005c0c900621314005801519be1e643b78005031e000c01086b1002217ec06b800f124a2a840c4400f826e003a005c005031e19d400885fb0bbe002c00380c90062035c23b84ef0f361eec0098f6f0042000404f855f017603448ff81971f82000422b812b0f9a0522009c005067a063a008c00b000e0014578818e801700140c7800702be033a004c37d01923fa43ca8773001203a403c904080130024064845908c6114c0188007000a063c271838b019e4524664824b16cd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30847 : (runProg 6 (evenMask 217) (s30847,get4 s30847 0) p30847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1855 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h24 h27 h38 h64 h76 h78 h87 h88 h90 h93 h102 h104 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s30847 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4126 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1100,Z6336,Z1100,Z1100⟩,⟨Z2054,(R Z7322 u16 16),Z2054,Z2054⟩,(R Z2836 u87 87)⟩,⟨⟨(R Z188 u76 76),Z4674,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1304 u90 90) u91 91),Z6858,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u107 Z2270 107),(R Z7455 u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3067⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5095 u14 14) u78 78),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u93 Z1514 93),Z6992,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u113 Z2506 113),(R Z7618 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3317⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5377,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1807,Z7191,Z1807,Z1807⟩,⟨Z2667,(R (R Z7811 u64 64) u128 128),Z2667,Z2667⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4161 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1126,Z6713,Z1126,Z1126⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7363 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R u65 Z239 65),(R (R Z4759 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1323,Z6902,Z1323,Z1323⟩,⟨(R u45 Z2311 45),(R (R Z7488 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3102⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R Z5148 u14 14) u78 78),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1572,Z7019,Z1572,Z1572⟩,⟨(R u49 Z2525 49),(R (R Z7704 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3437⟩,⟨⟨(R Z933 u90 90),(R Z5615 u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1856,(R (R Z7226 u64 64) u128 128),Z1856,Z1856⟩,⟨(R u113 Z2708 113),(R (R (R Z7841 u64 64) u104 104) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4181 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u23 Z1149 23) 24),(R Z6766 u16 16),(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨Z2204,(R Z7392 u16 16),Z2204,Z2204⟩,Z2958⟩,⟨⟨Z309,Z4872,Z309,Z309⟩,⟨(R u27 Z1417 27),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨Z2329,(R (R Z7545 u64 64) u128 128),Z2329,Z2329⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u109 Z657 109),(R (R Z5173 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1625,Z7069,Z1625,Z1625⟩,⟨(R u113 Z2558 113),(R (R Z7753 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3572⟩,⟨⟨(R u24 Z996 24),Z5797,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u109 Z1930 109),(R (R Z7264 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u38 Z2754 38),Z3858⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4366,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R u23 Z1205 23) 24),Z6798,(R u24 (R u23 Z1205 23) 24),(R u24 (R u23 Z1205 23) 24)⟩,⟨(R u107 Z2238 107),Z7419,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z2996 u90 90)⟩,⟨⟨Z353,(R (R Z5071 u14 14) u78 78),Z353,Z353⟩,⟨(R (R (R Z1462 u76 76) u90 90) u91 91),Z6954,(R (R (R Z1462 u76 76) u90 90) u91 91),(R (R (R Z1462 u76 76) u90 90) u91 91)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7587 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z767,(R (R Z5189 u14 14) u78 78),Z767,Z767⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7151 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2645,(R (R Z7781 u64 64) u128 128),Z2645,Z2645⟩,Z3641⟩,⟨⟨Z1030,Z6066,Z1030,Z1030⟩,⟨Z2018,(R Z7296 u16 16),Z2018,Z2018⟩,Z2789,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4131 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1104,(R (R Z6448 u64 64) u128 128),Z1104,Z1104⟩,⟨(R u38 Z2060 38),(R Z7328 u16 16),(R u38 Z2060 38),(R u38 Z2060 38)⟩,Z2840⟩,⟨⟨(R Z192 u76 76),Z4696,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1311,(R (R Z6868 u64 64) u128 128),Z1311,Z1311⟩,⟨(R u107 Z2276 107),(R (R Z7460 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3076⟩,⟨⟨(R u65 Z437 65),(R (R Z5099 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1518 93),Z6997,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u113 Z2510 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5438 u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1827 107),Z7197,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2671,(R (R Z7817 u64 64) u128 128),Z2671,Z2671⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4167 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1130,Z6720,Z1130,Z1130⟩,⟨Z2175,(R (R (R Z7369 u16 16) u64 64) u128 128),Z2175,Z2175⟩,(R u49 Z2902 49)⟩,⟨⟨(R u38 Z266 38),(R (R Z4764 u14 14) u78 78),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1327,Z6908,Z1327,Z1327⟩,⟨(R u109 Z2315 109),Z7512,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u107 Z551 107),(R (R Z5153 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u23 Z1580 23),Z7027,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2529 49),(R Z7718 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3463⟩,⟨⟨(R u27 (R u23 Z953 23) 27),Z5755,(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨Z1867,Z7246,Z1867,Z1867⟩,⟨(R u113 Z2718 113),(R (R Z7847 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3793⟩⟩,⟨⟨⟨Z87,(R (R Z4186 u14 14) u78 78),Z87,Z87⟩,⟨(R u24 (R u23 Z1153 23) 24),(R (R Z6773 u16 16) u104 104),(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨(R u43 Z2213 43),Z7398,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2964⟩,⟨⟨Z330,Z4894,Z330,Z330⟩,⟨(R u27 (R u12 Z1421 12) 27),Z6936,(R u27 (R u12 Z1421 12) 27),(R u27 (R u12 Z1421 12) 27)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (R (R Z7556 u64 64) u104 104) u128 128),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5177 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1654,(R (R Z7094 u64 64) u128 128),Z1654,Z1654⟩,⟨(R u49 Z2579 49),(R (R (R Z7758 u64 64) u104 104) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3602⟩,⟨⟨(R u24 Z1002 24),Z5838,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u38 Z1956 38),Z7276,(R u38 Z1956 38),(R u38 Z1956 38)⟩,Z2769,Z3863⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4460 u90 90),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u24 (R u23 Z1209 23) 24),Z6811,(R u24 (R u23 Z1209 23) 24),(R u24 (R u23 Z1209 23) 24)⟩,⟨Z2242,Z7435,Z2242,Z2242⟩,(R u43 Z3005 43)⟩,⟨⟨(R u24 Z365 24),(R (R Z5078 u14 14) u78 78),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1493 93),Z6962,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2456 u64 64),(R (R Z7596 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3210 u128 128)⟩,⟨⟨Z775,Z5271,Z775,Z775⟩,⟨(R u38 Z1743 38),(R (R Z7169 u64 64) u128 128),(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨Z2651,(R (R (R Z7786 u64 64) u104 104) u128 128),Z2651,Z2651⟩,Z3654⟩,⟨⟨(R Z1037 u88 88),Z6088,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2035,(R Z7303 u16 16),Z2035,Z2035⟩,(R u23 Z2802 23),(R (R Z3978 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4139 u14 14) u78 78) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1108 24),(R (R Z6568 u64 64) u128 128),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u38 Z2064 38),(R Z7344 u16 16),(R u38 Z2064 38),(R u38 Z2064 38)⟩,Z2852⟩,⟨⟨(R u1 Z200 1),Z4724,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1315,(R (R Z6877 u64 64) u128 128),Z1315,Z1315⟩,⟨(R u45 Z2300 45),(R Z7474 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3082⟩,⟨⟨Z455,(R (R (R Z5118 u14 14) u78 78) u90 90),Z455,Z455⟩,⟨Z1534,Z7002,Z1534,Z1534⟩,⟨(R u113 Z2515 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3375⟩,⟨⟨Z904,Z5474,Z904,Z904⟩,⟨Z1840,Z7205,Z1840,Z1840⟩,⟨Z2675,(R (R Z7829 u64 64) u128 128),Z2675,Z2675⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4173 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,(R (R Z6730 u64 64) u128 128),Z1140,Z1140⟩,⟨Z2195,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2195,Z2195⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z294 u78 78),(R Z4771 u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u27 (R Z1381 u11 11) 27),(R Z6917 u16 16),(R u27 (R Z1381 u11 11) 27),(R u27 (R Z1381 u11 11) 27)⟩,⟨(R u109 Z2320 109),Z7524,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R (R u12 (R Z586 u11 11) 12) u16 16),(R (R Z5158 u14 14) u78 78),(R (R u12 (R Z586 u11 11) 12) u16 16),(R (R u12 (R Z586 u11 11) 12) u16 16)⟩,⟨(R u27 (R u23 Z1590 23) 27),(R (R Z7035 u64 64) u128 128),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u113 Z2550 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3489⟩,⟨⟨(R Z985 u87 87),Z5770,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1883,Z7253,Z1883,Z1883⟩,(R u113 Z2726 113),Z3810⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4252,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 (R u23 Z1158 23) 24),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,⟨(R u107 Z2227 107),Z7409,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2978⟩,⟨⟨Z341,(R (R (R Z5060 u14 14) u78 78) u90 90),Z341,Z341⟩,⟨Z1426,Z6941,Z1426,Z1426⟩,⟨(R u109 Z2358 109),(R (R Z7563 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3189⟩,⟨⟨(R (R Z749 u11 11) u16 16),(R (R Z5181 u14 14) u78 78),(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨(R (R Z1673 u88 88) u128 128),(R Z7131 u104 104),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2604 113),(R (R Z7767 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3616⟩,⟨⟨(R u24 Z1008 24),Z5855,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u38 Z1967 38),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u38 Z1967 38),(R u38 Z1967 38)⟩,Z2778,Z3873⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4576,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u24 Z1215 24),Z6843,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z7444,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨Z380,(R (R Z5083 u14 14) u78 78),Z380,Z380⟩,⟨(R u93 Z1498 93),Z6968,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2474,Z7601,Z2474,Z2474⟩,(R Z3235 u64 64)⟩,⟨⟨Z813,Z5281,Z813,Z813⟩,⟨Z1772,(R Z7175 u16 16),Z1772,Z1772⟩,⟨Z2659,(R (R Z7793 u64 64) u128 128),Z2659,Z2659⟩,Z3675⟩,⟨⟨(R u93 Z1076 93),(R Z6148 u104 104),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2044 u104 104),(R Z7310 u16 16),(R Z2044 u104 104),(R Z2044 u104 104)⟩,Z2816,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4152 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1112,(R (R Z6625 u64 64) u128 128),Z1112,Z1112⟩,⟨Z2069,(R Z7353 u16 16),Z2069,Z2069⟩,(R Z2861 u64 64)⟩,⟨⟨(R u65 Z227 65),(R (R Z4752 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1319,(R Z6885 u16 16),Z1319,Z1319⟩,⟨(R u45 Z2307 45),(R (R Z7482 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3098⟩,⟨⟨(R u12 Z475 12),(R (R (R Z5123 u14 14) u78 78) u90 90),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1549 93),(R (R Z7008 u64 64) u128 128),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u113 Z2519 113),Z7695,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3432⟩,⟨⟨Z922,Z5494,Z922,Z922⟩,⟨Z1849,Z7217,Z1849,Z1849⟩,⟨Z2679,(R Z7834 u104 104),Z2679,Z2679⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4177 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1144 u88 88),Z6749,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2200,(R Z7388 u16 16),Z2200,Z2200⟩,Z2947⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4789,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1413,(R Z6923 u16 16),Z1413,Z1413⟩,⟨(R u109 Z2325 109),Z7529,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R u12 (R Z590 u11 11) 12) u16 16),(R (R Z5162 u14 14) u78 78),(R (R u12 (R Z590 u11 11) 12) u16 16),(R (R u12 (R Z590 u11 11) 12) u16 16)⟩,⟨(R u93 Z1602 93),(R Z7055 u16 16),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2554 113),Z7739,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3496⟩,⟨⟨(R u24 Z990 24),Z5777,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1888 u104 104),Z7258,(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R u38 Z2746 38),Z3828⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4296,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1167 23),Z6789,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2232 107),Z7414,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2989⟩,⟨⟨(R Z349 u87 87),(R (R Z5067 u14 14) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u12 Z1432 12),Z6946,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7578,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3202⟩,⟨⟨Z755,(R (R Z5185 u14 14) u78 78),Z755,Z755⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7144 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z7775 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3632⟩,⟨⟨Z1023,Z6044,Z1023,Z1023⟩,⟨Z2003,(R (R Z7289 u64 64) u128 128),Z2003,Z2003⟩,(R Z2784 u102 102),Z3878⟩⟩,⟨⟨⟨Z179,Z4600,Z179,Z179⟩,⟨(R u24 Z1221 24),Z6851,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u43 Z2250 43),Z7450,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z400 u88 88),(R (R Z5087 u14 14) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u93 Z1504 93),Z6987,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R Z7611 u64 64) u128 128),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R Z5342 u90 90),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R Z1780 u102 102),(R Z7183 u16 16),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2663,Z7798,Z2663,Z2663⟩,Z3684⟩,⟨⟨(R u24 Z1096 24),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u38 Z2050 38),(R Z7315 u16 16),(R u38 Z2050 38),(R u38 Z2050 38)⟩,Z2827,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4128 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1101,(R (R Z6348 u64 64) u128 128),Z1101,Z1101⟩,⟨Z2056,(R Z7323 u16 16),Z2056,Z2056⟩,(R Z2837 u87 87)⟩,⟨⟨(R Z189 u76 76),Z4684,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1308,(R (R Z6862 u64 64) u128 128),Z1308,Z1308⟩,⟨(R u107 Z2271 107),Z7456,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u1 Z411 1),(R (R Z5096 u14 14) u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u93 Z1515 93),Z6994,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z7622 u64 64) u104 104) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3319⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5379,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1815 107),Z7192,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2668,Z7813,Z2668,Z2668⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4164 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,(R Z6715 u16 16),Z1127,Z1127⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7365 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,⟨⟨Z244,(R (R Z4761 u14 14) u78 78),Z244,Z244⟩,⟨Z1324,Z6904,Z1324,Z1324⟩,⟨(R u45 Z2312 45),Z7492,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3103 u128 128)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5150 u14 14) u78 78),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u27 (R u23 Z1577 23) 27),(R (R Z7021 u64 64) u128 128),(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u49 Z2526 49),Z7708,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3439⟩,⟨⟨(R Z934 u90 90),(R Z5616 u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1858,Z7238,Z1858,Z1858⟩,⟨(R u113 Z2712 113),(R (R (R Z7842 u64 64) u104 104) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4182 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u23 Z1150 23) 24),(R Z6768 u16 16),(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨Z2205,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2205,Z2205⟩,Z2959⟩,⟨⟨(R u23 Z310 23),Z4884,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u27 Z1418 27),Z6932,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 Z2330 45),Z7547,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3158⟩,⟨⟨(R u109 Z659 109),(R (R Z5174 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u24 Z1636 24),Z7072,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨Z2575,(R Z7754 u104 104),Z2575,Z2575⟩,Z3575⟩,⟨⟨Z999,Z5800,Z999,Z999⟩,⟨(R u109 Z1931 109),Z7268,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2756,Z3859⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4448 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R u23 Z1206 23) 24),Z6801,(R u24 (R u23 Z1206 23) 24),(R u24 (R u23 Z1206 23) 24)⟩,⟨(R u107 Z2239 107),Z7421,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z2997 u90 90)⟩,⟨⟨(R u24 Z356 24),(R (R Z5072 u14 14) u78 78),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R (R (R Z1463 u76 76) u90 90) u91 91),(R (R Z6958 u64 64) u128 128),(R (R (R Z1463 u76 76) u90 90) u91 91),(R (R (R Z1463 u76 76) u90 90) u91 91)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7592,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3207 u128 128)⟩,⟨⟨Z772,(R (R Z5190 u14 14) u78 78),Z772,Z772⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7160 u104 104),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2646,(R Z7782 u104 104),Z2646,Z2646⟩,Z3649⟩,⟨⟨Z1031,Z6068,Z1031,Z1031⟩,⟨Z2020,(R Z7297 u16 16),Z2020,Z2020⟩,Z2795,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4132 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,Z6520,Z1105,Z1105⟩,⟨(R u38 Z2061 38),(R Z7330 u16 16),(R u38 Z2061 38),(R u38 Z2061 38)⟩,(R u24 Z2844 24)⟩,⟨⟨(R Z193 u76 76),Z4708,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1312,(R Z6871 u104 104),Z1312,Z1312⟩,⟨(R Z2294 u76 76),(R (R Z7467 u64 64) u128 128),(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z5100 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1519,Z6999,Z1519,Z1519⟩,⟨(R u113 Z2511 113),Z7628,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3352⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5440 u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1828 107),Z7198,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2672,(R Z7820 u104 104),Z2672,Z2672⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4168 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1131,Z6721,Z1131,Z1131⟩,⟨Z2176,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2176,Z2176⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z268 u14 14),(R (R Z4765 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u27 Z1361 27),Z6913,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 Z2316 109),Z7517,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u107 Z556 107),(R (R Z5154 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u23 Z1581 23),(R (R Z7030 u64 64) u128 128),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u49 Z2531 49),(R (R (R Z7722 u64 64) u104 104) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3464⟩,⟨⟨Z972,Z5757,Z972,Z972⟩,⟨Z1873,(R (R Z7247 u64 64) u128 128),Z1873,Z1873⟩,⟨(R u113 Z2719 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3794⟩⟩,⟨⟨⟨Z88,(R (R Z4188 u14 14) u78 78),Z88,Z88⟩,⟨(R u24 (R u23 Z1154 23) 24),(R Z6774 u16 16),(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨(R u43 Z2222 43),Z7401,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2965⟩,⟨⟨Z331,Z4901,Z331,Z331⟩,⟨(R u27 Z1422 27),Z6937,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u45 Z2335 45),Z7559,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z724,(R (R Z5178 u14 14) u78 78),Z724,Z724⟩,⟨Z1657,Z7098,Z1657,Z1657⟩,⟨(R u49 Z2587 49),(R (R Z7762 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3613⟩,⟨⟨Z1005,Z5841,Z1005,Z1005⟩,⟨(R u38 Z1959 38),(R (R Z7277 u64 64) u128 128),(R u38 Z1959 38),(R u38 Z1959 38)⟩,Z2771,Z3864⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4464 u90 90),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u24 (R u23 Z1210 23) 24),(R Z6812 u104 104),(R u24 (R u23 Z1210 23) 24),(R u24 (R u23 Z1210 23) 24)⟩,⟨(R u43 Z2243 43),Z7440,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u43 (R u27 Z3009 27) 43)⟩,⟨⟨Z366,(R (R Z5079 u14 14) u78 78),Z366,Z366⟩,⟨(R u93 Z1494 93),Z6963,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2457 u16 16),Z7598,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3211⟩,⟨⟨Z776,Z5273,Z776,Z776⟩,⟨(R u38 Z1748 38),(R (R Z7171 u64 64) u128 128),(R u38 Z1748 38),(R u38 Z1748 38)⟩,⟨Z2652,Z7788,Z2652,Z2652⟩,Z3656⟩,⟨⟨(R Z1038 u88 88),(R (R Z6098 u64 64) u128 128),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2038,(R Z7305 u16 16),Z2038,Z2038⟩,(R u23 Z2805 23),(R (R Z3980 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4140 u14 14) u78 78) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1109 24),(R (R Z6597 u64 64) u128 128),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u38 Z2065 38),(R Z7348 u16 16),(R u38 Z2065 38),(R u38 Z2065 38)⟩,(R u24 Z2853 24)⟩,⟨⟨(R u65 Z221 65),Z4728,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1316,(R (R Z6880 u64 64) u128 128),Z1316,Z1316⟩,⟨(R u45 Z2301 45),(R Z7476 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3092⟩,⟨⟨Z459,(R (R (R Z5120 u14 14) u78 78) u90 90),Z459,Z459⟩,⟨Z1537,Z7004,Z1537,Z1537⟩,⟨(R u113 Z2516 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3378⟩,⟨⟨Z906,Z5476,Z906,Z906⟩,⟨Z1841,Z7211,Z1841,Z1841⟩,⟨Z2676,(R (R Z7831 u64 64) u128 128),Z2676,Z2676⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4174 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1141,(R Z6732 u16 16),Z1141,Z1141⟩,⟨Z2197,(R (R Z7383 u16 16) u104 104),Z2197,Z2197⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4780,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u27 (R Z1383 u11 11) 27),(R Z6918 u16 16),(R u27 (R Z1383 u11 11) 27),(R u27 (R Z1383 u11 11) 27)⟩,⟨(R u109 Z2321 109),(R Z7525 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R Z5159 u14 14) u78 78),(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,⟨(R u27 Z1591 27),(R (R Z7036 u64 64) u128 128),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2551 113),(R (R Z7731 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3491⟩,⟨⟨(R Z986 u91 91),Z5772,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1884 u104 104),Z7255,(R Z1884 u104 104),(R Z1884 u104 104)⟩,Z2731,Z3814⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4262 u90 90),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u23 Z1160 23),Z6779,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u107 Z2228 107),(R (R Z7410 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2983⟩,⟨⟨Z344,(R (R Z5063 u14 14) u78 78),Z344,Z344⟩,⟨(R u12 Z1429 12),Z6942,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2361 109),Z7564,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3191⟩,⟨⟨(R Z750 u11 11),(R (R Z5182 u14 14) u78 78),(R Z750 u11 11),(R Z750 u11 11)⟩,⟨(R (R Z1675 u88 88) u128 128),Z7132,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2605 113),(R (R Z7768 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3618⟩,⟨⟨Z1017,(R Z6038 u16 16),Z1017,Z1017⟩,⟨(R u38 Z1968 38),Z7285,(R u38 Z1968 38),(R u38 Z1968 38)⟩,(R Z2781 u102 102),Z3874⟩⟩,⟨⟨⟨Z164,Z4584,Z164,Z164⟩,⟨(R u24 Z1216 24),(R (R Z6847 u64 64) u128 128),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u43 Z2247 43),Z7445,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3028 107)⟩,⟨⟨Z381,(R (R Z5084 u14 14) u78 78),Z381,Z381⟩,⟨(R u93 Z1499 93),Z6969,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2482 u104 104) u128 128),Z7602,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,(R Z3236 u64 64)⟩,⟨⟨Z823,Z5283,Z823,Z823⟩,⟨Z1777,(R Z7177 u16 16),Z1777,Z1777⟩,⟨Z2660,(R (R Z7795 u64 64) u128 128),Z2660,Z2660⟩,Z3680⟩,⟨⟨(R u93 Z1077 93),(R Z6258 u16 16),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2046 u104 104),(R Z7311 u16 16),(R Z2046 u104 104),(R Z2046 u104 104)⟩,Z2818,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4153 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1113,(R (R (R Z6670 u64 64) u104 104) u128 128),Z1113,Z1113⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7357 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2867⟩,⟨⟨(R u65 Z232 65),(R (R Z4753 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1320,Z6891,Z1320,Z1320⟩,⟨(R u45 Z2308 45),Z7484,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z484 u14 14),(R (R (R Z5124 u14 14) u78 78) u90 90),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u93 Z1554 93),Z7012,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u113 Z2520 113),(R (R Z7696 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3433⟩,⟨⟨(R Z930 u90 90),(R Z5611 u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1850,Z7218,Z1850,Z1850⟩,⟨Z2680,(R (R (R Z7836 u64 64) u104 104) u128 128),Z2680,Z2680⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4178 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1145 u88 88),(R (R Z6763 u64 64) u128 128),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2201,(R Z7389 u16 16),Z2201,Z2201⟩,Z2949⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z4835 u90 90),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u27 Z1414 27),(R (R Z6926 u16 16) u104 104),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2326 109),(R (R Z7530 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z618,(R (R Z5163 u14 14) u78 78),Z618,Z618⟩,⟨Z1608,(R (R Z7062 u16 16) u104 104),Z1608,Z1608⟩,⟨(R u113 Z2555 113),(R (R Z7740 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3546⟩,⟨⟨Z993,Z5781,Z993,Z993⟩,⟨(R Z1889 u104 104),Z7260,(R Z1889 u104 104),(R Z1889 u104 104)⟩,(R u38 Z2748 38),Z3829⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4306,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u23 Z1202 23) 24),(R (R Z6792 u64 64) u128 128),(R u24 (R u23 Z1202 23) 24),(R u24 (R u23 Z1202 23) 24)⟩,⟨(R u107 Z2233 107),Z7415,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2993⟩,⟨⟨(R Z350 u87 87),(R (R Z5068 u14 14) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u12 Z1433 12),Z6949,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7583,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3203⟩,⟨⟨Z756,(R (R Z5186 u14 14) u78 78),Z756,Z756⟩,⟨(R u49 (R u1 Z1694 1) 49),Z7148,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2616 113),(R Z7776 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3633⟩,⟨⟨Z1024,Z6046,Z1024,Z1024⟩,⟨Z2006,(R (R Z7291 u64 64) u128 128),Z2006,Z2006⟩,(R Z2785 u102 102),Z3880⟩⟩,⟨⟨⟨Z180,Z4602,Z180,Z180⟩,⟨(R u24 Z1227 24),(R (R Z6855 u64 64) u128 128),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z7451,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R Z5089 u14 14) u78 78) u90 90),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1506 93),Z6988,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R (R Z2486 u104 104) u128 128),(R Z7612 u104 104),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z827 u78 78),(R Z5343 u90 90),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1782 u102 102),(R Z7186 u16 16),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2664,(R (R Z7802 u64 64) u128 128),Z2664,Z2664⟩,Z3688⟩,⟨⟨(R u24 Z1097 24),Z6300,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u38 Z2051 38),(R Z7316 u16 16),(R u38 Z2051 38),(R u38 Z2051 38)⟩,Z2830,(R (R Z4121 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4129 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1102,Z6436,Z1102,Z1102⟩,⟨Z2057,(R Z7325 u16 16),Z2057,Z2057⟩,(R Z2838 u87 87)⟩,⟨⟨Z190,Z4688,Z190,Z190⟩,⟨Z1309,(R Z6863 u104 104),Z1309,Z1309⟩,⟨(R u107 Z2273 107),Z7457,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u1 Z414 1),(R (R Z5097 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1516 93),(R Z6995 u104 104),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u113 Z2508 113),Z7623,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5380,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1818 107),Z7193,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2669,(R (R Z7814 u64 64) u128 128),Z2669,Z2669⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4165 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,Z6716,Z1128,Z1128⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7366 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,⟨⟨Z247,(R (R Z4762 u14 14) u78 78),Z247,Z247⟩,⟨Z1325,Z6906,Z1325,Z1325⟩,⟨(R u109 Z2313 109),Z7499,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3104 u128 128)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5151 u14 14) u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u27 Z1578 27),(R Z7024 u104 104),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u49 Z2527 49),Z7713,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3460⟩,⟨⟨Z936,(R Z5619 u90 90),Z936,Z936⟩,⟨Z1859,Z7239,Z1859,Z1859⟩,⟨(R u113 Z2713 113),Z7843,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4183 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u23 Z1151 23) 24),(R Z6769 u16 16),(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨Z2206,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2206,Z2206⟩,Z2960⟩,⟨⟨(R u23 Z320 23),Z4885,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u27 (R u12 Z1419 12) 27),Z6933,(R u27 (R u12 Z1419 12) 27),(R u27 (R u12 Z1419 12) 27)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R Z7551 u64 64) u128 128),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,Z3176⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5175 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1648 u16 16) u64 64),Z7073,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2576 49),(R Z7755 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3578⟩,⟨⟨(R u24 Z1000 24),Z5802,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1939 u102 102),(R (R Z7271 u64 64) u128 128),(R Z1939 u102 102),(R Z1939 u102 102)⟩,Z2762,Z3860⟩⟩,⟨⟨⟨Z139,(R Z4450 u90 90),Z139,Z139⟩,⟨(R u24 (R u23 Z1207 23) 24),Z6809,(R u24 (R u23 Z1207 23) 24),(R u24 (R u23 Z1207 23) 24)⟩,⟨(R u107 Z2240 107),(R (R Z7422 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z2998 u90 90)⟩,⟨⟨(R u24 Z359 24),(R (R Z5073 u14 14) u78 78),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R (R Z1464 u76 76) u91 91),Z6960,(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7593,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3208 u128 128)⟩,⟨⟨Z773,(R (R Z5191 u14 14) u78 78),Z773,Z773⟩,⟨Z1731,(R Z7161 u104 104),Z1731,Z1731⟩,⟨Z2648,(R Z7784 u104 104),Z2648,Z2648⟩,Z3651⟩,⟨⟨Z1035,Z6070,Z1035,Z1035⟩,⟨Z2021,(R Z7298 u16 16),Z2021,Z2021⟩,(R u23 Z2796 23),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4137 u14 14) u78 78) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1106 24),(R (R Z6532 u64 64) u128 128),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u38 Z2062 38),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u38 Z2062 38),(R u38 Z2062 38)⟩,(R u24 Z2847 24)⟩,⟨⟨Z194,Z4712,Z194,Z194⟩,⟨Z1313,(R (R (R Z6873 u64 64) u104 104) u128 128),Z1313,Z1313⟩,⟨(R u45 Z2298 45),Z7469,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R Z5101 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1530,(R (R Z7000 u64 64) u128 128),Z1530,Z1530⟩,⟨(R u113 Z2512 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3357⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5441 u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,Z7200,Z1833,Z1833⟩,⟨Z2673,(R (R (R Z7822 u64 64) u104 104) u128 128),Z2673,Z2673⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4170 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1138,Z6727,Z1138,Z1138⟩,⟨Z2177,(R Z7378 u16 16),Z2177,Z2177⟩,(R u113 Z2924 113)⟩,⟨⟨Z276,(R (R Z4766 u14 14) u78 78),Z276,Z276⟩,⟨(R u27 Z1362 27),Z6915,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2317 109),Z7518,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z5155 u14 14) u78 78),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1582,Z7032,Z1582,Z1582⟩,⟨(R u49 Z2532 49),(R (R Z7726 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3465⟩,⟨⟨(R (R Z983 u87 87) u91 91),Z5759,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1877,Z7248,Z1877,Z1877⟩,⟨(R u113 Z2720 113),(R (R Z7851 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4220,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R u23 Z1155 23) 24),(R Z6775 u16 16),(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨(R u43 (R Z2225 u11 11) 43),Z7402,(R u43 (R Z2225 u11 11) 43),(R u43 (R Z2225 u11 11) 43)⟩,Z2973⟩,⟨⟨Z333,(R (R Z5057 u14 14) u78 78),Z333,Z333⟩,⟨(R u27 (R u12 Z1423 12) 27),Z6938,(R u27 (R u12 Z1423 12) 27),(R u27 (R u12 Z1423 12) 27)⟩,⟨(R u45 (R u38 Z2337 38) 45),(R (R Z7560 u64 64) u128 128),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,Z3183⟩,⟨⟨(R (R Z746 u11 11) u16 16),(R (R Z5179 u14 14) u78 78),(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨Z1663,(R (R Z7106 u64 64) u128 128),Z1663,Z1663⟩,⟨(R u113 Z2602 113),Z7764,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3614⟩,⟨⟨(R u24 Z1006 24),Z5843,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u38 Z1962 38),(R Z7280 u104 104),(R u38 Z1962 38),(R u38 Z1962 38)⟩,Z2773,Z3866⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4466 u90 90),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u24 (R u23 Z1211 23) 24),Z6813,(R u24 (R u23 Z1211 23) 24),(R u24 (R u23 Z1211 23) 24)⟩,⟨(R u43 Z2244 43),Z7442,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u24 Z369 24),(R (R Z5081 u14 14) u78 78),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1495 93),Z6964,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7599 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3232 u64 64)⟩,⟨⟨Z811,Z5274,Z811,Z811⟩,⟨Z1755,(R Z7173 u16 16),Z1755,Z1755⟩,⟨Z2653,(R (R Z7790 u64 64) u128 128),Z2653,Z2653⟩,Z3671⟩,⟨⟨(R Z1040 u88 88),(R (R Z6100 u64 64) u128 128),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2041,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2041,Z2041⟩,(R u23 Z2807 23),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4149 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1110 24),(R (R Z6598 u64 64) u128 128),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2066,(R Z7351 u16 16),Z2066,Z2066⟩,(R u24 Z2856 24)⟩,⟨⟨(R u65 Z225 65),Z4732,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1317,(R (R Z6882 u64 64) u128 128),Z1317,Z1317⟩,⟨(R u45 Z2303 45),(R Z7477 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3093⟩,⟨⟨(R u12 Z463 12),(R (R (R Z5121 u14 14) u78 78) u90 90),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R (R Z1544 u14 14) u29 29),Z7005,(R (R Z1544 u14 14) u29 29),(R (R Z1544 u14 14) u29 29)⟩,⟨(R u113 Z2517 113),Z7688,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3412⟩,⟨⟨Z907,Z5489,Z907,Z907⟩,⟨Z1844,(R (R Z7214 u64 64) u128 128),Z1844,Z1844⟩,⟨Z2677,(R (R Z7832 u64 64) u128 128),Z2677,Z2677⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4175 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1142 u88 88),Z6739,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2198,(R (R Z7386 u16 16) u104 104),Z2198,Z2198⟩,Z2942⟩,⟨⟨(R Z296 u102 102),Z4781,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u27 (R Z1384 u11 11) 27),(R Z6919 u16 16),(R u27 (R Z1384 u11 11) 27),(R u27 (R Z1384 u11 11) 27)⟩,⟨(R u109 Z2322 109),Z7526,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R (R u12 (R Z588 u11 11) 12) u16 16),(R (R Z5160 u14 14) u78 78),(R (R u12 (R Z588 u11 11) 12) u16 16),(R (R u12 (R Z588 u11 11) 12) u16 16)⟩,⟨(R u23 Z1592 23),Z7038,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2552 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3493⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z5774,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R Z1885 u104 104),(R (R Z7256 u64 64) u128 128),(R Z1885 u104 104),(R Z1885 u104 104)⟩,Z2734,Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4274,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1161 23),Z6780,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z2229 107),Z7412,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2984⟩,⟨⟨(R Z347 u87 87),(R (R Z5064 u14 14) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u12 Z1430 12),Z6944,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z7565 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3193⟩,⟨⟨Z752,(R (R Z5183 u14 14) u78 78),Z752,Z752⟩,⟨(R (R Z1676 u88 88) u128 128),(R (R Z7136 u64 64) u128 128),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u113 Z2612 113),Z7769,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3619⟩,⟨⟨Z1018,(R Z6040 u16 16),Z1018,Z1018⟩,⟨(R u38 Z1969 38),(R (R Z7286 u64 64) u128 128),(R u38 Z1969 38),(R u38 Z1969 38)⟩,Z2782,Z3875⟩⟩,⟨⟨⟨Z173,Z4588,Z173,Z173⟩,⟨(R u24 Z1217 24),Z6849,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u43 Z2248 43),Z7448,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3031 107)⟩,⟨⟨Z384,(R (R Z5085 u14 14) u78 78),Z384,Z384⟩,⟨(R u93 Z1500 93),(R (R Z6970 u64 64) u128 128),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R Z2483 u104 104),Z7603,(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3237⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z5301,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R Z1778 u102 102),(R Z7178 u16 16),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2661,(R (R Z7796 u64 64) u128 128),Z2661,Z2661⟩,Z3682⟩,⟨⟨(R Z1091 u87 87),(R (R Z6270 u16 16) u104 104),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z2047 u104 104),(R Z7313 u16 16),(R Z2047 u104 104),(R Z2047 u104 104)⟩,Z2819,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4154 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R (R Z6688 u64 64) u128 128),Z1114,Z1114⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7360 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R (R Z2887 u104 104) u128 128)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4755 u14 14) u78 78) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1321,(R Z6895 u104 104),Z1321,Z1321⟩,⟨(R u45 Z2309 45),(R (R Z7485 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3100 u128 128)⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z5125 u14 14) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1560,(R (R Z7015 u64 64) u128 128),Z1560,Z1560⟩,⟨(R u113 Z2521 113),Z7700,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3434⟩,⟨⟨(R Z931 u90 90),(R Z5612 u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1853,Z7223,Z1853,Z1853⟩,⟨(R u49 Z2682 49),(R Z7837 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4179 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1146,(R Z6764 u16 16),Z1146,Z1146⟩,⟨Z2202,(R Z7390 u16 16),Z2202,Z2202⟩,Z2953⟩,⟨⟨Z300,(R Z4836 u90 90),Z300,Z300⟩,⟨(R u27 Z1415 27),(R Z6927 u16 16),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2327 109),Z7532,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u45 Z631 45),(R (R Z5164 u14 14) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u93 Z1614 93),(R Z7065 u16 16),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2556 113),(R (R Z7747 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3547⟩,⟨⟨(R u24 Z994 24),Z5785,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u45 (R u38 Z1892 38) 45),Z7261,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,Z2749,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4310,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u23 Z1203 23) 24),Z6793,(R u24 (R u23 Z1203 23) 24),(R u24 (R u23 Z1203 23) 24)⟩,⟨(R u107 Z2235 107),(R Z7417 u104 104),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z2994 u90 90)⟩,⟨⟨(R Z351 u87 87),(R (R Z5069 u14 14) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1457,Z6950,Z1457,Z1457⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7584,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3204⟩,⟨⟨Z758,(R (R Z5187 u14 14) u78 78),Z758,Z758⟩,⟨(R u49 (R u1 Z1697 1) 49),Z7149,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2617 113),Z7777,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3637⟩,⟨⟨Z1025,Z6048,Z1025,Z1025⟩,⟨Z2015,(R (R Z7292 u64 64) u128 128),Z2015,Z2015⟩,(R Z2786 u102 102),Z3881⟩⟩,⟨⟨⟨Z183,Z4616,Z183,Z183⟩,⟨Z1254,Z6856,Z1254,Z1254⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R Z7452 u64 64) u128 128),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R Z3047 u91 91)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5092 u14 14) u78 78),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u93 Z1507 93),Z6990,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u49 Z2490 49),Z7613,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z828 u76 76),(R Z5347 u90 90),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1784,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1784,Z1784⟩,⟨Z2665,(R Z7803 u104 104),Z2665,Z2665⟩,Z3707⟩,⟨⟨(R u24 Z1098 24),Z6314,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u38 Z2052 38),(R Z7318 u16 16),(R u38 Z2052 38),(R u38 Z2052 38)⟩,Z2834,(R (R Z4122 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4130 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1103,(R (R Z6446 u64 64) u128 128),Z1103,Z1103⟩,⟨Z2058,(R Z7327 u16 16),Z2058,Z2058⟩,(R Z2839 u87 87)⟩,⟨⟨(R Z191 u76 76),Z4692,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1310,Z6865,Z1310,Z1310⟩,⟨(R u107 Z2274 107),Z7459,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z5098 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1517 93),Z6996,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u113 Z2509 113),Z7625,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3327⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5381,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1819 107),Z7195,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2670,(R (R Z7816 u64 64) u128 128),Z2670,Z2670⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4166 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,Z6718,Z1129,Z1129⟩,⟨Z2155,(R Z7368 u16 16),Z2155,Z2155⟩,(R (R (R Z2892 u88 88) u104 104) u128 128)⟩,⟨⟨(R u38 Z263 38),(R (R Z4763 u14 14) u78 78),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1326,Z6907,Z1326,Z1326⟩,⟨(R u109 Z2314 109),(R (R Z7500 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3105⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z5152 u14 14) u78 78),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u27 Z1579 27),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u49 Z2528 49),(R (R Z7717 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3462⟩,⟨⟨(R u27 (R u23 Z941 23) 27),(R Z5642 u90 90),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z1862,Z7244,Z1862,Z1862⟩,⟨(R u113 Z2714 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4184 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R u23 Z1152 23) 24),(R Z6770 u16 16),(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨(R u43 Z2212 43),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2962⟩,⟨⟨Z328,Z4891,Z328,Z328⟩,⟨(R u27 Z1420 27),Z6935,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u45 Z2332 45),(R Z7552 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5176 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1652,(R (R Z7081 u64 64) u128 128),Z1652,Z1652⟩,⟨(R u49 Z2578 49),(R Z7756 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3579⟩,⟨⟨(R u24 Z1001 24),Z5809,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u38 Z1955 38),(R Z7272 u104 104),(R u38 Z1955 38),(R u38 Z1955 38)⟩,Z2764,Z3861⟩⟩,⟨⟨⟨Z141,(R Z4458 u90 90),Z141,Z141⟩,⟨(R u24 (R u23 Z1208 23) 24),Z6810,(R u24 (R u23 Z1208 23) 24),(R u24 (R u23 Z1208 23) 24)⟩,⟨(R u107 Z2241 107),Z7434,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2999⟩,⟨⟨(R u24 Z363 24),(R (R (R Z5075 u14 14) u78 78) u90 90),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R (R Z1465 u76 76) u90 90),Z6961,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨Z2435,Z7595,Z2435,Z2435⟩,Z3209⟩,⟨⟨Z774,(R (R Z5192 u14 14) u78 78),Z774,Z774⟩,⟨(R u38 Z1742 38),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨Z2650,(R Z7785 u104 104),Z2650,Z2650⟩,Z3652⟩,⟨⟨(R Z1036 u88 88),Z6072,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2022,(R Z7302 u16 16),Z2022,Z2022⟩,(R u23 Z2797 23),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4138 u14 14) u78 78) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1107 24),Z6556,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u38 Z2063 38),(R Z7343 u16 16),(R u38 Z2063 38),(R u38 Z2063 38)⟩,(R u24 Z2850 24)⟩,⟨⟨(R u1 Z195 1),Z4720,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1314,Z6874,Z1314,Z1314⟩,⟨(R u45 Z2299 45),(R (R Z7473 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3080⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5117 u14 14) u78 78) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1532,Z7001,Z1532,Z1532⟩,⟨(R u113 Z2513 113),Z7630,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3359⟩,⟨⟨Z883,(R Z5442 u90 90),Z883,Z883⟩,⟨Z1837,(R (R Z7201 u64 64) u128 128),Z1837,Z1837⟩,⟨Z2674,Z7823,Z2674,Z2674⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4172 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1139,Z6729,Z1139,Z1139⟩,⟨Z2178,(R Z7379 u16 16),Z2178,Z2178⟩,(R u113 Z2928 113)⟩,⟨⟨Z285,(R (R Z4767 u14 14) u78 78),Z285,Z285⟩,⟨(R u27 Z1371 27),(R (R Z6916 u64 64) u128 128),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2319 109),(R (R Z7521 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u12 Z579 12),(R (R Z5156 u14 14) u78 78),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u27 (R u23 Z1589 23) 27),(R (R Z7033 u64 64) u128 128),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u113 Z2549 113),Z7728,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3467⟩,⟨⟨(R (R Z984 u87 87) u91 91),Z5768,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1879,Z7252,Z1879,Z1879⟩,⟨(R u113 Z2725 113),(R (R Z7852 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4244,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u23 Z1156 23) 24),(R Z6777 u16 16),(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,⟨(R u107 Z2226 107),Z7406,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2975⟩,⟨⟨Z335,(R (R Z5058 u14 14) u78 78),Z335,Z335⟩,⟨(R u12 Z1425 12),Z6939,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2356 109),Z7562,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R (R Z747 u11 11) u16 16),(R (R Z5180 u14 14) u78 78),(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨(R Z1672 u88 88),Z7119,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2603 113),(R (R Z7765 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3615⟩,⟨⟨(R u24 Z1007 24),Z5845,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u38 Z1964 38),(R Z7281 u104 104),(R u38 Z1964 38),(R u38 Z1964 38)⟩,Z2775,Z3868⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4568,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u24 Z1213 24),(R (R Z6817 u64 64) u128 128),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u43 Z2245 43),(R (R Z7443 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u24 Z372 24),(R (R Z5082 u14 14) u78 78),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1497 93),Z6967,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7600,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3234 u64 64)⟩,⟨⟨Z812,Z5275,Z812,Z812⟩,⟨Z1771,(R Z7174 u16 16),Z1771,Z1771⟩,⟨Z2654,Z7792,Z2654,Z2654⟩,Z3672⟩,⟨⟨(R Z1041 u88 88),(R Z6145 u104 104),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z2043 u104 104),(R Z7307 u16 16),(R Z2043 u104 104),(R Z2043 u104 104)⟩,Z2815,(R Z4000 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4150 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1111 24),(R (R Z6600 u64 64) u128 128),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2067,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2067,Z2067⟩,(R u24 Z2859 24)⟩,⟨⟨(R u65 Z226 65),(R (R Z4751 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1318,(R (R Z6883 u64 64) u128 128),Z1318,Z1318⟩,⟨(R u45 Z2306 45),(R (R (R Z7478 u64 64) u104 104) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3094⟩,⟨⟨(R u12 Z474 12),(R (R (R Z5122 u14 14) u78 78) u90 90),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u93 Z1547 93),Z7007,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u113 Z2518 113),Z7693,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3417⟩,⟨⟨Z921,Z5490,Z921,Z921⟩,⟨Z1847,Z7216,Z1847,Z1847⟩,⟨Z2678,(R Z7833 u104 104),Z2678,Z2678⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4176 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1143 u88 88),(R (R Z6747 u64 64) u128 128),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2199,(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),Z2199,Z2199⟩,Z2946⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4783,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u27 (R Z1385 u11 11) 27),(R Z6922 u16 16),(R u27 (R Z1385 u11 11) 27),(R u27 (R Z1385 u11 11) 27)⟩,⟨(R u109 Z2323 109),Z7527,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u12 (R Z589 u11 11) 12),(R (R Z5161 u14 14) u78 78),(R u12 (R Z589 u11 11) 12),(R u12 (R Z589 u11 11) 12)⟩,⟨(R u93 Z1601 93),Z7044,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2553 113),Z7737,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3495⟩,⟨⟨Z989,Z5776,Z989,Z989⟩,⟨(R Z1886 u104 104),Z7257,(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R u38 Z2742 38),Z3827⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4280,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1164 23),Z6788,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u107 Z2230 107),Z7413,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2986⟩,⟨⟨Z348,(R (R Z5066 u14 14) u78 78),Z348,Z348⟩,⟨Z1431,(R (R Z6945 u64 64) u128 128),Z1431,Z1431⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7566 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3201⟩,⟨⟨Z753,(R (R Z5184 u14 14) u78 78),Z753,Z753⟩,⟨(R (R Z1677 u88 88) u128 128),(R Z7139 u104 104),(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u113 Z2613 113),(R Z7770 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3620⟩,⟨⟨Z1019,Z6042,Z1019,Z1019⟩,⟨Z1996,Z7288,Z1996,Z1996⟩,(R Z2783 u102 102),Z3876⟩⟩,⟨⟨⟨Z174,Z4596,Z174,Z174⟩,⟨(R u24 Z1219 24),(R Z6850 u104 104),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z7449,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R u107 Z3033 107)⟩,⟨⟨Z390,(R (R Z5086 u14 14) u78 78),Z390,Z390⟩,⟨(R u93 Z1503 93),Z6982,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R Z2484 u128 128),(R (R Z7604 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z5307,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R Z1779 u102 102),(R Z7179 u16 16),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2662,(R Z7797 u104 104),Z2662,Z2662⟩,Z3683⟩,⟨⟨Z1095,(R (R Z6272 u16 16) u104 104),Z1095,Z1095⟩,⟨Z2048,(R (R Z7314 u16 16) u104 104),Z2048,Z2048⟩,Z2821,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4156 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,(R (R Z6712 u64 64) u128 128),Z1115,Z1115⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨(R u65 Z237 65),(R (R Z4758 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1322,(R (R Z6900 u64 64) u128 128),Z1322,Z1322⟩,⟨(R u45 Z2310 45),(R (R Z7487 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3101 u128 128)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z5126 u14 14) u78 78) u90 90),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1571 u78 78) u90 90),Z7018,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u49 Z2524 49),Z7703,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3436⟩,⟨⟨Z932,(R Z5614 u90 90),Z932,Z932⟩,⟨Z1855,Z7225,Z1855,Z1855⟩,⟨(R u49 Z2688 49),(R (R (R Z7839 u64 64) u104 104) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4180 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1147 u88 88),(R Z6765 u16 16),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2203,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2203,Z2203⟩,Z2957⟩,⟨⟨(R u23 Z308 23),Z4859,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u27 (R u12 Z1416 12) 27),(R Z6928 u16 16),(R u27 (R u12 Z1416 12) 27),(R u27 (R u12 Z1416 12) 27)⟩,⟨(R u109 Z2328 109),(R (R Z7538 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u45 Z633 45),(R (R Z5172 u14 14) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1623 u87 87) u91 91),(R (R (R Z7067 u16 16) u64 64) u128 128),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u113 Z2557 113),Z7749,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3550⟩,⟨⟨(R u24 Z995 24),Z5786,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u45 (R u38 Z1898 38) 45),Z7263,(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,(R u38 Z2750 38),Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4318 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u23 Z1204 23) 24),Z6796,(R u24 (R u23 Z1204 23) 24),(R u24 (R u23 Z1204 23) 24)⟩,⟨(R u107 Z2236 107),Z7418,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z2995 u90 90)⟩,⟨⟨(R Z352 u87 87),(R (R Z5070 u14 14) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R (R Z1460 u76 76) u90 90) u91 91),Z6952,(R (R (R Z1460 u76 76) u90 90) u91 91),(R (R (R Z1460 u76 76) u90 90) u91 91)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7586,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z762,(R (R Z5188 u14 14) u78 78),Z762,Z762⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7150,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2628,Z7778,Z2628,Z2628⟩,Z3639⟩,⟨⟨Z1029,Z6052,Z1029,Z1029⟩,⟨Z2017,(R Z7294 u16 16),Z2017,Z2017⟩,Z2787,Z3882⟩⟩,⟨⟨⟨Z186,Z4620,Z186,Z186⟩,⟨(R u93 Z1299 93),(R Z6857 u104 104),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2269 107),Z7454,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3052⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5093 u14 14) u78 78),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u93 Z1513 93),(R (R Z6991 u64 64) u128 128),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u49 Z2505 49),(R (R Z7617 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3263⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z5373,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R u43 Z1789 43),Z7189,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2666,(R (R (R Z7807 u64 64) u104 104) u128 128),Z2666,Z2666⟩,Z3708⟩,⟨⟨(R u24 Z1099 24),Z6316,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u38 Z2053 38),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u38 Z2053 38),(R u38 Z2053 38)⟩,(R Z2835 u87 87),(R (R Z4124 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30847 ok30847)
