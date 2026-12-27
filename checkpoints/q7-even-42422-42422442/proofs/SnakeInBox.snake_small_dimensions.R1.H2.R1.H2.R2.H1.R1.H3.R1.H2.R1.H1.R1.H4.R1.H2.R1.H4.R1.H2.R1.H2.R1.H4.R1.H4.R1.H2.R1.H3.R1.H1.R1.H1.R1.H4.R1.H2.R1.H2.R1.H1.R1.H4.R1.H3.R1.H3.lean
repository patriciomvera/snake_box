import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s26545 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 954870335869190202) (lf 90119) (lf 90119)) (node (lf 15503646887) (lf 9298113863140357341214) (lf 15503646887) (lf 15503646887)) (node (lf 1044953874296258756) (lf 104464745218086) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16577880243)) (node (node (lf 84122371432581) (lf 7527046280379342618640) (lf 84122371432581) (lf 84122371432581)) (node (lf 792728653582860428) (lf 864793395250806838) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 794697) (lf 9002803834970951778346) (lf 794697) (lf 794697)) (lf 2023663)) (node (node (lf 1187857) (lf 7822230218754297856024) (lf 1187857) (lf 1187857)) (node (lf 134702322573461) (lf 9298167931624653324364) (lf 134702322573461) (lf 134702322573461)) (lf 1810587) (lf 3457359)) (node (node (lf 6715326495144419672198) (lf 954863182198259740) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228341815) (lf 96766418878476) (lf 4228341815) (lf 4228341815)) (lf 15638257863) (lf 927848735823216664))) (node (node (node (lf 7158066364012550996100) (lf 123158188548192) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637880997) (lf 8264979109117012951084) (lf 15637880997) (lf 15637880997)) (node (lf 13893197963) (lf 134152364916786) (lf 13893197963) (lf 13893197963)) (lf 139104664461493)) (node (node (lf 11476770955) (lf 9297978747454954586128) (lf 11476770955) (lf 11476770955)) (node (lf 7449436199) (lf 9298077847537477845046) (lf 7449436199) (lf 7449436199)) (node (lf 134704470204565) (lf 8781695110963702595632) (lf 134704470204565) (lf 134704470204565)) (lf 3547567)) (node (node (lf 96766755192968) (lf 9297996766251510611992) (lf 96766755192968) (lf 96766755192968)) (node (lf 101717107957911) (lf 11811840048) (lf 101717107957911) (lf 101717107957911)) (lf 8389369933) (lf 3490145)) (node (node (lf 1269787) (lf 954873077803057180) (lf 1269787) (lf 1269787)) (node (lf 12953575601) (lf 8707628891700623392780) (lf 12953575601) (lf 12953575601)) (lf 16040960235) (lf 116553869975580))) (node (node (node (lf 13221601413) (lf 5829855753602429288464) (lf 13221601413) (lf 13221601413)) (node (lf 837764100167843978) (lf 6863008549512073887796) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306960629901) (lf 6494019616045590200356) (lf 130306960629901) (lf 130306960629901)) (lf 206716105818216)) (node (node (lf 112709673787531) (lf 8265096187314162008080) (lf 112709673787531) (lf 112709673787531)) (node (lf 1466419) (lf 7600977394952135344186) (lf 1466419) (lf 1466419)) (node (lf 2023635) (lf 9003083069142965534782) (lf 2023635) (lf 2023635)) (lf 3522841)) (node (node (lf 29139004497941) (lf 819741997224149020) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288719513) (lf 1098994319367241776) (lf 106115288719513) (lf 106115288719513)) (lf 106994141370981130044981282) (lf 3506553)) (node (node (lf 10551960965571011592206) (lf 8264916051025648255006) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125908377215173) (lf 134149948997646) (lf 125908377215173) (lf 125908377215173)) (lf 139104127639725) (lf 1135014320024813612))) (node (node (node (lf 11208351879) (lf 954842291477118992) (lf 11208351879) (lf 11208351879)) (node (lf 3288703013) (lf 918839889180065844) (lf 3288703013) (lf 3288703013)) (node (lf 130855776862350) (lf 8781695104366632828964) (lf 130855776862350) (lf 130855776862350)) (lf 2056379)) (node (node (lf 2080497675) (lf 864778000074522648) (lf 2080497675) (lf 2080497675)) (node (lf 8929043885775664726162) (lf 1008918479602712652) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 15101272277) (lf 3277107)) (node (node (lf 954862087049461892) (lf 954857684640038940) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126004372998078618) (lf 7231889363602151653384) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1876069) (lf 878301992559493136)) (node (node (lf 1351717) (lf 9297978755151535980574) (lf 1351717) (lf 1351717)) (node (lf 13490512007) (lf 828759098391920660) (lf 13490512007) (lf 13490512007)) (lf 131407344877774) (lf 1135006070465789987)))) (node (node (node (node (lf 1204357) (lf 1135009369000796218) (lf 1204357) (lf 1204357)) (node (lf 12416508069) (lf 864790096044785708) (lf 12416508069) (lf 12416508069)) (node (lf 1044953874296258696) (lf 12349423658) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 8389566579)) (node (node (lf 13490004101) (lf 6715425569931664982032) (lf 13490004101) (lf 13490004101)) (node (lf 1062946280693858444) (lf 7822257256844736544822) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 696403) (lf 8560172049193664806954) (lf 696403) (lf 696403)) (lf 2072801)) (node (node (lf 1140973577) (lf 864791194214252568) (lf 1140973577) (lf 1140973577)) (node (lf 134702322458773) (lf 1071972718918615048) (lf 134702322458773) (lf 134702322458773)) (lf 2056395) (lf 3490133)) (node (node (lf 1261056275853262868) (lf 900822184887795740) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115691405495) (lf 129751768203276) (lf 106115691405495) (lf 106115691405495)) (lf 16577781927) (lf 94568939094044))) (node (node (node (lf 2483101701) (lf 927851487487967304) (lf 2483101701) (lf 2483101701)) (node (lf 15637815433) (lf 927847087897952300) (lf 15637815433) (lf 15637815433)) (node (lf 59928551710789) (lf 15973417070) (lf 59928551710789) (lf 59928551710789)) (lf 1135041812513980596)) (node (node (lf 13624270987) (lf 7600896307069098344464) (lf 13624270987) (lf 13624270987)) (node (lf 4228177935) (lf 9298167919530025418806) (lf 4228177935) (lf 4228177935)) (node (lf 9002984002601856041108) (lf 9003083061446384140336) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293449)) (node (node (lf 10134659219) (lf 954868684320047128) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841255) (lf 1728696) (lf 105015642841255) (lf 105015642841255)) (lf 15101305037) (lf 3260771)) (node (node (lf 2080595979) (lf 1135019264605519900) (lf 2080595979) (lf 2080595979)) (node (lf 581699) (lf 8560081960708442816524) (lf 581699) (lf 581699)) (lf 16846282987) (lf 123156241842204))) (node (node (node (lf 7231862348606289805445) (lf 6862873421732043227152) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1053944578863022218) (lf 7600878312461798129716) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1062970472097464460) (lf 8781415881189735350308) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 206715971502168)) (node (node (lf 112711552868493) (lf 774702701744455704) (lf 112711552868493) (lf 112711552868493)) (node (lf 92487031319405306755432466) (lf 8265069188806141919290) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2023575) (lf 9003083092232709718120) (lf 2023575) (lf 2023575)) (lf 3522845)) (node (node (lf 46732801187861) (lf 918821190502694940) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622745) (lf 6272532570977943535624) (lf 12416622745) (lf 12416622745)) (lf 1876163) (lf 3375485)) (node (node (lf 86441664369572064459407374) (lf 864790095105261598) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125907840311429) (lf 90169885884436) (lf 125907840311429) (lf 125907840311429)) (lf 130307497500845) (lf 105565196288035))) (node (node (node (lf 7305658333200028598407) (lf 6641539514444890226704) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3020201997) (lf 1135012671294242868) (lf 3020201997) (lf 3020201997)) (node (lf 5302231057) (lf 9002776811174164250662) (lf 5302231057) (lf 5302231057)) (lf 8389615733)) (node (node (lf 113809185431691) (lf 6715389545532692463640) (lf 113809185431691) (lf 113809185431691)) (node (lf 3557187621) (lf 1135020368680943694) (lf 3557187621) (lf 3557187621)) (lf 15101272217) (lf 3424567)) (node (node (lf 1677910023) (lf 837768490630152220) (lf 1677910023) (lf 1677910023)) (node (lf 3959857197) (lf 7231916385199915925512) (lf 3959857197) (lf 3959857197)) (lf 6778560549) (lf 107215269789712)) (node (node (lf 12148121765) (lf 7822257243650597011486) (lf 12148121765) (lf 12148121765)) (node (lf 1646665) (lf 1098979474081218580) (lf 1646665) (lf 1646665)) (lf 909417) (lf 107215270101046)))) (node (node (node (node (lf 1204359) (lf 112163072270412) (lf 1204359) (lf 1204359)) (node (lf 11879637129) (lf 8264952087519248678956) (lf 11879637129) (lf 11879637129)) (node (lf 5167996939) (lf 130853293113386) (lf 5167996939) (lf 5167996939)) (lf 8389566517)) (node (node (lf 13490135177) (lf 7527082309176361648144) (lf 13490135177) (lf 13490135177)) (node (lf 7449485355) (lf 918839889314283574) (lf 7449485355) (lf 7449485355)) (node (lf 1990867) (lf 855785096081817648) (lf 1990867) (lf 1990867)) (lf 16913268928)) (node (node (lf 79724190736521) (lf 7822239225953552613400) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098977826827436180) (lf 14161133582) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1810525) (lf 3424599)) (node (node (lf 101715094462613) (lf 1008908577555300380) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575607) (lf 7231862344203410636812) (lf 12953575607) (lf 12953575607)) (lf 860263) (lf 102258473984028))) (node (node (node (lf 2483200005) (lf 1008919579315667022) (lf 2483200005) (lf 2483200005)) (node (lf 1044931881714614408) (lf 7527172396562072010796) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 59928551661581) (lf 129755123646526) (lf 59928551661581) (lf 59928551661581)) (lf 2023543)) (node (node (lf 15944059559947) (lf 900825488254631952) (lf 15944059559947) (lf 15944059559947)) (node (lf 401453) (lf 954868686601748538) (lf 401453) (lf 401453)) (node (lf 680007) (lf 9003056040948131495986) (lf 680007) (lf 680007)) (lf 3244301)) (node (node (lf 12013723795) (lf 7600977376260437671960) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 14161576004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16980353229) (lf 3441009)) (node (node (lf 12550660251) (lf 1135023662652096540) (lf 12550660251) (lf 12550660251)) (node (lf 1613893) (lf 8707908114877520871436) (lf 1613893) (lf 1613893)) (lf 15772246187) (lf 837759151492251678))) (node (node (node (lf 4764803079) (lf 9297843639466133225488) (lf 4764803079) (lf 4764803079)) (node (lf 26941055131661) (lf 864793395116589108) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644899552838074382) (lf 8707655926492527198244) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8389615675)) (node (node (lf 7527046280383705464964) (lf 105563317043224) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102816485367955) (lf 9298167921729048674362) (lf 102816485367955) (lf 102816485367955)) (lf 5973385289) (lf 3473695)) (node (node (lf 117110136283283) (lf 1134993975837704220) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228341811) (lf 12349145096) (lf 4228341811) (lf 4228341811)) (lf 1892547) (lf 3383707)) (node (node (lf 104464276177038) (lf 7822230222052832739358) (lf 104464276177038) (lf 104464276177038)) (node (lf 8412634141899923931268) (lf 12349243412) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1067481769849749676) (lf 927848737702264884))) (node (node (node (lf 40133852274697) (lf 7379409277394614468624) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390292621) (lf 7822338320538517733428) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510206993) (lf 9003056034351061729318) (lf 6510206993) (lf 6510206993)) (lf 16980599021)) (node (node (lf 113810124955787) (lf 8264916047727113371672) (lf 113810124955787) (lf 113810124955787)) (node (lf 3557072917) (lf 7600977402648716738632) (lf 3557072917) (lf 3557072917)) (lf 680011) (lf 3350935)) (node (node (lf 10671562903) (lf 927840484519739420) (lf 10671562903) (lf 10671562903)) (node (lf 8389091373) (lf 855785093397463048) (lf 8389091373) (lf 8389091373)) (lf 15638241445) (lf 1008913528579162128)) (node (node (lf 15369412773) (lf 918839887703670814) (lf 15369412773) (lf 15369412773)) (node (lf 57729259986953) (lf 97867541135396) (lf 57729259986953) (lf 57729259986953)) (lf 892977) (lf 105565599850554)))) (node (node (node (node (lf 1335435) (lf 116561118134307) (lf 1335435) (lf 1335435)) (node (lf 12416589989) (lf 8264961094718503436332) (lf 12416589989) (lf 12416589989)) (node (lf 13893214411) (lf 127555160834096) (lf 13893214411) (lf 13893214411)) (lf 139104664576213)) (node (node (lf 2885787659) (lf 6863008529720864587792) (lf 2885787659) (lf 2885787659)) (node (lf 4228259855) (lf 1135012671428460598) (lf 4228259855) (lf 4228259855)) (node (lf 102762974726248130400632900) (lf 9002866888664269963312) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3285391)) (node (node (lf 792713258540826760) (lf 7379535382582227583000) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11437512784544503480342) (lf 14161313828) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 6510321693) (lf 3318163)) (node (node (lf 972878684850667668) (lf 113262583201820) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819325087) (lf 6494019602851450667020) (lf 12819325087) (lf 12819325087)) (lf 15638241481) (lf 12885450780))) (node (node (node (lf 11074084997) (lf 1135023667417153620) (lf 11074084997) (lf 11074084997)) (node (lf 7181131819) (lf 9298077842039919706156) (lf 7181131819) (lf 7181131819)) (node (lf 130305886871693) (lf 129757942218856) (lf 130305886871693) (lf 130305886871693)) (lf 2023655)) (node (node (lf 80999653353768227677749252) (lf 1008911879311720464) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879686289) (lf 7600959380553625829434) (lf 11879686289) (lf 11879686289)) (node (lf 1777863) (lf 1044942878038360132) (lf 1777863) (lf 1777863)) (lf 3375385)) (node (node (lf 15944596496403) (lf 9298113859841822457880) (lf 15944596496403) (lf 15944596496403)) (node (lf 106115288719541) (lf 950356289404665892) (lf 106115288719541) (lf 106115288719541)) (lf 778271) (lf 3375481)) (node (node (lf 1946378261) (lf 864785697058684958) (lf 1946378261) (lf 1946378261)) (node (lf 97926681115941660810297348) (lf 104463134605326) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8389500973) (lf 1008913529518686238))) (node (node (node (lf 10134560903) (lf 819734300642738192) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964965) (lf 7822257255745224917044) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532684431) (lf 855785095276511268) (lf 131405532684431) (lf 131405532684431)) (lf 16980599019)) (node (node (lf 1171471) (lf 6346391613663047041048) (lf 1171471) (lf 1171471)) (node (lf 133602945163411) (lf 1008916280579457096) (lf 133602945163411) (lf 133602945163411)) (lf 794713) (lf 3309861)) (node (node (lf 117110136283269) (lf 105564659351580) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911211163) (lf 8560027915313891016712) (lf 105015911211163) (lf 105015911211163)) (lf 1925283) (lf 774708755769425936)) (node (node (lf 1351843) (lf 864791194616905758) (lf 1351843) (lf 1351843)) (node (lf 5302198343) (lf 6567779561946705330196) (lf 5302198343) (lf 5302198343)) (lf 1957999) (lf 1008905279020367907))) (node (node (node (lf 110510650499207) (lf 6715389541134645952528) (lf 110510650499207) (lf 110510650499207)) (node (lf 130303739125901) (lf 9298086853637220974644) (lf 130303739125901) (lf 130303739125901)) (node (lf 5167980561) (lf 7231916403891613597738) (lf 5167980561) (lf 5167980561)) (lf 1139548161054703836)) (node (node (lf 927820697673220230) (lf 864790094702608408) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101716973740181) (lf 9298167929425630068808) (lf 101716973740181) (lf 101716973740181)) (lf 104576584825608356753915930) (lf 3342661)) (node (node (lf 12282159251) (lf 837769590141796380) (lf 12282159251) (lf 12282159251)) (node (lf 8389042205) (lf 8781713103371979554824) (lf 8389042205) (lf 8389042205)) (lf 16443547845) (lf 105563317100568)) (node (node (lf 1368103) (lf 1135012669817847838) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 134151425392676) (lf 128106595147973) (lf 128106595147973)) (lf 7852679219) (lf 918841538850160698))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008913531397734458) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515783) (lf 9298167906335885885470) (lf 15503515783) (lf 15503515783)) (node (lf 972888033719779464) (lf 130853024677926) (lf 972888033719779464) (lf 972888033719779464)) (lf 16846315699)) (node (node (lf 9731907717) (lf 7600833256674315042832) (lf 9731907717) (lf 9731907717)) (node (lf 1062946280693907620) (lf 7379535399074901999670) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510157841) (lf 8707664936990316838954) (lf 6510157841) (lf 6510157841)) (lf 2023615)) (node (node (lf 9346855575561) (lf 8264952076524132401176) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973625493) (lf 9298167932724164952142) (lf 101716973625493) (lf 101716973625493)) (lf 1728715) (lf 3375445)) (node (node (lf 1253401) (lf 1008906378532012060) (lf 1253401) (lf 1253401)) (node (lf 34638576148511) (lf 12349177868) (lf 34638576148511) (lf 34638576148511)) (lf 15638257831) (lf 954870333587488792))) (node (node (node (lf 1089541) (lf 123158390112352) (lf 1089541) (lf 1089541)) (node (lf 15637717129) (lf 9297996777246626889772) (lf 15637717129) (lf 15637717129)) (node (lf 15772246155) (lf 12752191550) (lf 15772246155) (lf 15772246155)) (lf 139104664330421)) (node (node (lf 13624254603) (lf 864793392700669968) (lf 13624254603) (lf 13624254603)) (node (lf 4228210703) (lf 7822347328837284118582) (lf 4228210703) (lf 4228210703)) (node (lf 9003002018649834406084) (lf 9003056039848619868208) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3178761)) (node (node (lf 96766755176584) (lf 900825488791502872) (lf 96766755176584) (lf 96766755176584)) (node (lf 135802102669491) (lf 14161412144) (lf 135802102669491) (lf 135802102669491)) (lf 6241755165) (lf 3514795)) (node (node (lf 2080612379) (lf 1008916274136809500) (lf 2080612379) (lf 2080612379)) (node (lf 12953526449) (lf 8781415867995595816972) (lf 12953526449) (lf 12953526449)) (lf 16846266603) (lf 116559171977244))) (node (node (node (lf 11074183301) (lf 6346364587667236257808) (lf 11074183301) (lf 11074183301)) (node (lf 1053944578930204834) (lf 864791196093300788) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1062970472097464516) (lf 828755800930730020) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 206716105818200)) (node (node (lf 112711552835723) (lf 9298113855443775946768) (lf 112711552835723) (lf 112711552835723)) (node (lf 32439284441139) (lf 7822338323837052616762) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728663) (lf 8707908145663846449220) (lf 1728663) (lf 1728663)) (lf 3375389)) (node (node (lf 46731190542357) (lf 837756396002066460) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639129) (lf 855781791305809970) (lf 12416639129) (lf 12416639129)) (lf 1892581) (lf 3539321)) (node (node (lf 10551960982613777399830) (lf 9297933719155262193694) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111478853765) (lf 8707655914397899292686) (lf 117111478853765) (lf 117111478853765)) (lf 130307900154029) (lf 819754099167117364))) (node (node (node (lf 13355835527) (lf 1008885487810871312) (lf 13355835527) (lf 13355835527)) (node (lf 3288702989) (lf 927847088434823220) (lf 3288702989) (lf 3288702989)) (node (lf 1071970524325265550) (lf 9003056033251550101540) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16846315707)) (node (node (lf 2080497671) (lf 7822131139562495524888) (lf 2080497671) (lf 2080497671)) (node (lf 8929061900174174208146) (lf 1135019269169315916) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 14564368585) (lf 3309875)) (node (node (lf 954862087250813060) (lf 1008900880973791260) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1126004372998013082) (lf 8560054936911655288840) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 7047258149) (lf 837759150552727568)) (node (node (lf 10773348923200854310916) (lf 864793393640194078) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893165191) (lf 8560081965106489327636) (lf 13893165191) (lf 13893165191)) (lf 7449976937) (lf 1135006073083625524)))) (node (node (node (node (lf 1335429) (lf 1135014320964337722) (lf 1335429) (lf 1335429)) (node (lf 11208532105) (lf 7379508371979579588652) (lf 11208532105) (lf 11208532105)) (node (lf 1044953874296242312) (lf 104465013653546) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 7852679253)) (node (node (lf 10268844169) (lf 6862999522521609830416) (lf 10268844169) (lf 10268844169)) (node (lf 3288686631) (lf 8264979114614571089974) (lf 3288686631) (lf 3288686631)) (node (lf 679955) (lf 8707908131370195288106) (lf 679955) (lf 679955)) (lf 2072769)) (node (node (lf 26939175837705) (lf 7379517368183718068248) (lf 26939175837705) (lf 26939175837705)) (node (lf 828761849185206420) (lf 14161117196) (lf 828761849185206420) (lf 828761849185206420)) (lf 1663131) (lf 3539285)) (node (node (lf 1261056275853262856) (lf 918836583665713180) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 106115691405471) (lf 6272631652368769122316) (lf 106115691405471) (lf 106115691405471)) (lf 15503777959) (lf 107213926793244))) (node (node (node (lf 1409392645) (lf 1008916280780783688) (lf 1409392645) (lf 1409392645)) (node (lf 15637880969) (lf 954868685662224428) (lf 15637880969) (lf 15637880969)) (node (lf 42336231399437) (lf 16376070260) (lf 42336231399437) (lf 42336231399437)) (lf 1135041812513849524)) (node (node (lf 11476885643) (lf 7822257235954015617040) (lf 11476885643) (lf 11476885643)) (node (lf 7449403407) (lf 900825491073204282) (lf 7449403407) (lf 7449403407)) (node (lf 9003002017000365523092) (lf 855785096216035378) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3391755)) (node (node (lf 10403094675) (lf 1008911879848591384) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841239) (lf 12751364158) (lf 105015642841239) (lf 105015642841239)) (lf 16980386013) (lf 3309923)) (node (node (lf 3959676955) (lf 954876376337989660) (lf 3959676955) (lf 3959676955)) (node (lf 1614019) (lf 8707655913298387664908) (lf 1614019) (lf 1614019)) (lf 16040943819) (lf 123151745310748))) (node (node (node (lf 1105927) (lf 864774701002719248) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 7822239241346715402292) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 828759099465662500) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056315)) (node (node (lf 112711552835717) (lf 810731499300290584) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816619602099) (lf 9298086856935755857978) (lf 102816619602099) (lf 102816619602099)) (node (lf 1108004269683425430) (lf 9003083094431732973676) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3359007)) (node (node (lf 83418980840616371454885892) (lf 927828389891653660) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953526425) (lf 6493893499862860808200) (lf 12953526425) (lf 12953526425)) (lf 1876131) (lf 3391869)) (node (node (lf 87421510402190) (lf 7379508364282998194206) (lf 87421510402190) (lf 87421510402190)) (node (lf 125908377182341) (lf 93468420816916) (lf 125908377182341) (lf 125908377182341)) (lf 139104127393965) (lf 105565197197364))) (node (node (node (lf 1122313) (lf 6715326490739862650896) (lf 1122313) (lf 1122313)) (node (lf 7315234853) (lf 7822320306140008218676) (lf 7315234853) (lf 7315234853)) (node (lf 6510207049) (lf 8707655927592038826022) (lf 6510207049) (lf 6510207049)) (lf 8389566573)) (node (node (lf 87420906365063) (lf 6862963498122637312024) (lf 87420906365063) (lf 87420906365063)) (node (lf 3557187605) (lf 1008922877649223764) (lf 3557187605) (lf 3557187605)) (lf 14564270233) (lf 3506487)) (node (node (lf 3691192343) (lf 105565196288028) (lf 3691192343) (lf 3691192343)) (node (lf 3959857181) (lf 8560081958509419560968) (lf 3959857181) (lf 3959857181)) (lf 15906709733) (lf 900827137522073616)) (node (node (lf 11611185285) (lf 8264979101420431556638) (lf 11611185285) (lf 11611185285)) (node (lf 4899528773) (lf 9003056024455457079316) (lf 4899528773) (lf 4899528773)) (lf 7449944113) (lf 927848737836482614)))) (node (node (node (node (lf 1335431) (lf 112163273834572) (lf 1335431) (lf 1335431)) (node (lf 15637815463) (lf 9297969755648862617644) (lf 15637815463) (lf 15637815463)) (node (lf 7181295691) (lf 12349472816) (lf 7181295691) (lf 7181295691)) (lf 7852433461)) (node (node (lf 7379382255801213173892) (lf 7822230214356251344912) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228259879) (lf 927847088569040950) (lf 4228259879) (lf 4228259879)) (node (lf 1728659) (lf 1044936280431722544) (lf 1728659) (lf 1728659)) (lf 3162371)) (node (node (lf 97316511015053) (lf 8264961083723387158552) (lf 97316511015053) (lf 97316511015053)) (node (lf 1098979476296204436) (lf 14161182740) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 6510321749) (lf 3490135)) (node (node (lf 101715094446217) (lf 1135009369000722460) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575583) (lf 8560027917512914272268) (lf 12953575583) (lf 12953575583)) (lf 860261) (lf 107214866432028))) (node (node (node (lf 4630814725) (lf 1135020368882270286) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279761125512) (lf 9298059827641410191404) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 100344827939107644646129676) (lf 130854635290686) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 974903)) (node (node (lf 24740957921293) (lf 918839886764146704) (lf 24740957921293) (lf 24740957921293)) (node (lf 401425) (lf 1008911882130292794) (lf 401425) (lf 401425)) (node (lf 974871) (lf 9003074055346641010738) (lf 974871) (lf 974871)) (lf 3522833)) (node (node (lf 12013756563) (lf 7822338305145354944536) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 15570985064) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1135030266232471756) (lf 3482023)) (node (node (lf 12550627475) (lf 1135030259721961500) (lf 12550627475) (lf 12550627475)) (node (lf 46734412161093) (lf 8781713105571002810380) (lf 46734412161093) (lf 46734412161093)) (lf 9224444023324234301610) (lf 878304192522305566))) (node (node (node (lf 4764852231) (lf 711647907975233552) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416811) (lf 7379535397975390371892) (lf 59926672416811) (lf 59926672416811)) (node (lf 131405532717255) (lf 8781442902787499622436) (lf 131405532717255) (lf 131405532717255)) (lf 8255266875)) (node (node (lf 918828891648401546) (lf 954846689523630104) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 133603213615283) (lf 918844288031883336) (lf 133603213615283) (lf 133603213615283)) (lf 729173) (lf 3490079)) (node (node (lf 99516071190661) (lf 810742494416699420) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228341803) (lf 104462731952136) (lf 4228341803) (lf 4228341803)) (lf 1892515) (lf 734170311808974864)) (node (node (lf 855771350710796430) (lf 8264952079822667284510) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8412670170696942895236) (lf 104463537258516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1135037413930401964) (lf 954862082686615587))) (node (node (node (lf 9740205138888510980100) (lf 7822131135164449013776) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304007577771) (lf 8265060178308352278580) (lf 130304007577771) (lf 130304007577771)) (node (lf 647185) (lf 9003083055948826001446) (lf 647185) (lf 647185)) (lf 139105067245805)) (node (node (lf 113810124955783) (lf 9297933715856727310360) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852171301) (lf 8265060189303468556360) (lf 7852171301) (lf 7852171301)) (lf 679963) (lf 3547567)) (node (node (lf 10268893319) (lf 954862082686615580) (lf 10268893319) (lf 10268893319)) (node (lf 8389091357) (lf 8707745983091911983112) (lf 8389091357) (lf 8389091357)) (lf 16443613413) (lf 1135014318145765392)) (node (node (lf 99517413499013) (lf 927847086958428190) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047028805) (lf 12349374500) (lf 7047028805) (lf 7047028805)) (lf 860209) (lf 107215270133818)))) (node (node (node (node (lf 1597579) (lf 116561118781524) (lf 1597579) (lf 1597579)) (node (lf 11879620745) (lf 9297978762848117375020) (lf 11879620745) (lf 11879620745)) (node (lf 15772262603) (lf 129754184122416) (lf 15772262603) (lf 15772262603)) (lf 139104664576181)) (node (node (lf 80396297311661228071944203) (lf 864791193677381648) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 7449600049) (lf 7822320307239519846454) (lf 7449600049) (lf 7449600049)) (node (lf 102762089264516544363790356) (lf 8560172052492199690288) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3293443)) (node (node (lf 79724123619464) (lf 7527109335172172431384) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730988573316399126) (lf 14161330214) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 6241820749) (lf 3375457)) (node (node (lf 7969822186296669536392) (lf 116561118134300) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819292319) (lf 828755799320117260) (lf 12819292319) (lf 12819292319)) (lf 128108541542600) (lf 13087801372))) (node (node (node (lf 13221568645) (lf 1135030262339436640) (lf 13221568645) (lf 13221568645)) (node (lf 7181000715) (lf 9298086849239174463532) (lf 7181000715) (lf 7181000715)) (node (lf 130306960629957) (lf 130857453863016) (lf 130306960629957) (lf 130306960629957)) (lf 2023607)) (node (node (lf 81000834017446539126980612) (lf 1135012668878323728) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751766673) (lf 7822320309438543102010) (lf 106114751766673) (lf 106114751766673)) (node (lf 2023641) (lf 1062977067757174888) (lf 2023641) (lf 2023641)) (lf 3408153)) (node (node (lf 46730922074131) (lf 9298167903037351002136) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416639157) (lf 950367285326413872) (lf 12416639157) (lf 12416639157)) (lf 1843297) (lf 3408249)) (node (node (lf 1946329101) (lf 7379472335485979164702) (lf 1946329101) (lf 1946329101)) (node (lf 117111747322053) (lf 127552879132686) (lf 117111747322053) (lf 117111747322053)) (lf 7315497005) (lf 1134996726899245086))) (node (node (node (lf 11208302727) (lf 837748699420655632) (lf 11208302727) (lf 11208302727)) (node (lf 3020251149) (lf 8264979113515059462196) (lf 3020251149) (lf 3020251149)) (node (lf 130855776895174) (lf 1098979475154960420) (lf 130855776895174) (lf 130855776895174)) (lf 16980598971)) (node (node (lf 2080514063) (lf 6641539518842936737816) (lf 2080514063) (lf 2080514063)) (node (lf 133603213598867) (lf 1135017070146060360) (lf 133603213598867) (lf 133603213598867)) (lf 6510288921) (lf 3326245)) (node (node (lf 810731505810817156) (lf 900814488306286620) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 138001528610987) (lf 8707601867903835865096) (lf 138001528610987) (lf 138001528610987)) (lf 1990851) (lf 878296495001272336)) (node (node (lf 1368227) (lf 7379517371482252951582) (lf 1368227) (lf 1368227)) (node (lf 98531217785703672605851654) (lf 828752501322055700) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 909391) (lf 1008905283517022260))) (node (node (node (lf 10268778631) (lf 6862963493724590800912) (lf 10268778631) (lf 10268778631)) (node (lf 130304007577765) (lf 8265096207105371308084) (lf 130304007577765) (lf 130304007577765)) (node (lf 794701) (lf 8560081977201117233194) (lf 794701) (lf 794701)) (lf 2056439)) (node (node (lf 927828394321764490) (lf 7379508360984463310872) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 134702591025331) (lf 8265069198701746569292) (lf 134702591025331) (lf 134702591025331)) (lf 1810643) (lf 3162439)) (node (node (lf 10671546503) (lf 105565330522140) (lf 10671546503) (lf 10671546503)) (node (lf 8388976669) (lf 78074720927756) (lf 8388976669) (lf 8388976669)) (lf 16443547813) (lf 105564056256536)) (node (node (lf 3691307015) (lf 9298059819944828796958) (lf 3691307015) (lf 3691307015)) (node (lf 128107668906181) (lf 93469628776486) (lf 128107668906181) (lf 128107668906181)) (lf 16577896691) (lf 927843788759089210))))) (node (node (node (node (node (lf 1106053) (lf 1135009369000722467) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 6715425585324827770924) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044945627757707400) (lf 96768432144426) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9224480056519836713138)) (node (node (lf 110510650499205) (lf 7822194185559232315408) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062946280693907596) (lf 7527109351664846848054) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 598033) (lf 8707718980185845383210) (lf 598033) (lf 598033)) (lf 1958079)) (node (node (lf 26939175854093) (lf 9297969744653746339864) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025317) (lf 9298167936022699835476) (lf 134702591025317) (lf 134702591025317)) (lf 2056403) (lf 3391829)) (node (node (lf 1261021641035644936) (lf 1135007169977434140) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4228341791) (lf 104463000387596) (lf 4228341791) (lf 4228341791)) (lf 16040911047) (lf 1008913529116033048))) (node (node (node (lf 872488965) (lf 138551351337084) (lf 872488965) (lf 872488965)) (node (lf 12416589961) (lf 900825490133680172) (lf 12416589961) (lf 12416589961)) (node (lf 8634004080183119200394) (lf 13154844740) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 134705544077493)) (node (node (lf 10403045515) (lf 7379535378184181071888) (lf 10403045515) (lf 10403045515)) (node (lf 7449600043) (lf 8265096208204882935862) (lf 7449600043) (lf 7449600043)) (node (lf 8117540287063797563540) (lf 8781713125362212110384) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3211529)) (node (node (lf 3422724115) (lf 918839887301017624) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091751) (lf 11811938352) (lf 105015777091751) (lf 105015777091751)) (lf 8389369885) (lf 3539297)) (node (node (lf 3959660571) (lf 1135017065582231580) (lf 3959660571) (lf 3959660571)) (node (lf 106115624272048) (lf 7010555458514021908492) (lf 106115624272048) (lf 106115624272048)) (lf 15906726091) (lf 116561319460892))) (node (node (node (lf 13221666949) (lf 6641512492847125954576) (lf 13221666949) (lf 13221666949)) (node (lf 1053936882281627786) (lf 7379517383576880857140) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 990904631520952460) (lf 8560054952304818077732) (lf 990904631520952460) (lf 990904631520952460)) (lf 1693418338862825560)) (node (node (lf 95117487743109) (lf 9298167898639304491024) (lf 95117487743109) (lf 95117487743109)) (node (lf 63225878470707) (lf 9298077849736501100602) (lf 63225878470707) (lf 63225878470707)) (node (lf 2023623) (lf 8781713136357328388164) (lf 2023623) (lf 2023623)) (lf 3391773)) (node (node (lf 46732801155093) (lf 105563719712796) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526453) (lf 76974940848136) (lf 12953526453) (lf 12953526453)) (lf 1925349) (lf 3187075)) (node (node (lf 10551960982613777399822) (lf 6715425577628246376478) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377247941) (lf 855785093800116238) (lf 125908377247941) (lf 125908377247941)) (lf 139104127590605) (lf 878301994975412276))) (node (node (node (lf 11208417415) (lf 1134986279256293392) (lf 11208417415) (lf 11208417415)) (node (lf 7315267629) (lf 954868686199095348) (lf 7315267629) (lf 7315267629)) (node (lf 6510207053) (lf 8781713118765142343716) (lf 6510207053) (lf 6510207053)) (lf 16846250171)) (node (node (lf 5301854223) (lf 9297870665461944008728) (lf 5301854223) (lf 5301854223)) (node (lf 8929061901273685835922) (lf 954876383585796174) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 14564368537) (lf 3326259)) (node (node (lf 1237015) (lf 1135001672419213340) (lf 1237015) (lf 1237015)) (node (lf 1126002723126591642) (lf 8707628889501600137224) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7315693605) (lf 878304191582781456)) (node (node (lf 10773348927598900822020) (lf 7379535385880762466334) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503777927) (lf 9002803822876323872788) (lf 15503777927) (lf 15503777927)) (lf 909421) (lf 1135014320561684532)))) (node (node (node (node (lf 1597573) (lf 109964049014856) (lf 1597573) (lf 1597573)) (node (lf 15637733541) (lf 7527082324569524437036) (lf 15637733541) (lf 15637733541)) (node (lf 1663051) (lf 127554758180906) (lf 1663051) (lf 1663051)) (lf 8389566565)) (node (node (lf 110511187435657) (lf 864790094165737488) (lf 110511187435657) (lf 110511187435657)) (node (lf 4228259883) (lf 9297996782744185028662) (lf 4228259883) (lf 4228259883)) (node (lf 1745107) (lf 9003074050948594499626) (lf 1745107) (lf 1745107)) (lf 1843393)) (node (node (lf 1140957193) (lf 7527091320773662916632) (lf 1140957193) (lf 1140957193)) (node (lf 1098979476296319140) (lf 950356287794053132) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 2056347) (lf 3359063)) (node (node (lf 1261056275853246472) (lf 927843783054671900) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953575611) (lf 6493992581253686394892) (lf 12953575611) (lf 12953575611)) (lf 9076870068535266164902) (lf 98966985670684))) (node (node (node (lf 2483134469) (lf 1008918479804039244) (lf 2483134469) (lf 2483134469)) (node (lf 828759099600830600) (lf 1008911881190768684) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5167947789) (lf 107764890763326) (lf 5167947789) (lf 5167947789)) (lf 1103514964915290292)) (node (node (lf 13624500363) (lf 8264979093723850162192) (lf 13624500363) (lf 13624500363)) (node (lf 7449600015) (lf 918839889582719034) (lf 7449600015) (lf 7449600015)) (node (lf 974937) (lf 1098979476094484530) (lf 974937) (lf 974937)) (lf 3522827)) (node (node (lf 12013707411) (lf 1135012669415194648) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 14161526846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14832804045) (lf 3342691)) (node (node (lf 10671579283) (lf 1135020364117164060) (lf 10671579283) (lf 10671579283)) (node (lf 1630403) (lf 8781442889593360089100) (lf 1630403) (lf 1630403)) (lf 16040943787) (lf 123158389325852))) (node (node (node (lf 1006706695) (lf 7822104113566684741648) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131685) (lf 8264961099116549947444) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097415308) (lf 7231916400593078714404) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8389615731)) (node (node (lf 774698310208405636) (lf 819738698689249304) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 100617462112403) (lf 8265096210403906191418) (lf 100617462112403) (lf 100617462112403)) (lf 1777753) (lf 3408159)) (node (node (lf 99516071190675) (lf 954849988058529820) (lf 99516071190675) (lf 99516071190675)) (node (lf 864792845495992472) (lf 7010402333927667777544) (lf 864792845495992472) (lf 864792845495992472)) (lf 1925351) (lf 3416479)) (node (node (lf 104464276209814) (lf 7527082316872943042590) (lf 104464276209814) (lf 104464276209814)) (node (lf 8412670172896167502018) (lf 96766955749396) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1135037413930598604) (lf 105565196410932))) (node (node (node (lf 13745036271623) (lf 6862900443329807499280) (lf 13745036271623) (lf 13745036271623)) (node (lf 59926403915789) (lf 8265042163909842763828) (lf 59926403915789) (lf 59926403915789)) (node (lf 647241) (lf 9002803832771928522790) (lf 647241) (lf 647241)) (lf 14020088513050675347548)) (node (node (lf 113809185431687) (lf 864785696656031768) (lf 113809185431687) (lf 113809185431687)) (node (lf 7852171315) (lf 1135023667215827028) (lf 7852171315) (lf 7852171315)) (lf 1008925627771322520) (lf 3178813)) (node (node (lf 3691241495) (lf 900818886352863260) (lf 3691241495) (lf 3691241495)) (node (lf 8389091381) (lf 8707655911099364409352) (lf 8389091381) (lf 8389091381)) (lf 16443580645) (lf 927848735286345744)) (node (node (lf 15369347237) (lf 9297996769550045495326) (lf 15369347237) (lf 15369347237)) (node (lf 7047028807) (lf 93469494558756) (lf 7047028807) (lf 7047028807)) (lf 893033) (lf 954870335600754742)))) (node (node (node (node (lf 1597575) (lf 113262583898190) (lf 1597575) (lf 1597575)) (node (lf 12416508041) (lf 864791195556429868) (lf 12416508041) (lf 12416508041)) (node (lf 5302214667) (lf 104465416306736) (lf 5302214667) (lf 5302214667)) (lf 68727329169461)) (node (node (lf 1138699) (lf 8264952072126085890064) (lf 1138699) (lf 1138699)) (node (lf 3288653839) (lf 954868686333313078) (lf 3288653839) (lf 3288653839)) (node (lf 1744981) (lf 1062950678941237296) (lf 1744981) (lf 1744981)) (lf 3195139)) (node (node (lf 97316511015049) (lf 9297978751853001097240) (lf 97316511015049) (lf 97316511015049)) (node (lf 11437512784544503578646) (lf 950349691261059092) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6510321741) (lf 3359067)) (node (node (lf 828746454143238280) (lf 109964048269340) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015911309471) (lf 8707601870102859120652) (lf 105015911309471) (lf 105015911309471)) (lf 860233) (lf 12885188636))) (node (node (node (lf 9463472261) (lf 1008922875703066708) (lf 9463472261) (lf 9463472261)) (node (lf 1044936280432230536) (lf 7822338316140471222316) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 130305886871749) (lf 134153170223166) (lf 130305886871749) (lf 130305886871749)) (lf 2023667)) (node (node (lf 42333143965709) (lf 927847086018904080) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288702993) (lf 1135012671696896058) (lf 3288702993) (lf 3288702993)) (node (lf 103367511432038938879508502) (lf 1071961177267748926) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3391763)) (node (node (lf 7748434236364146507923) (lf 9298077831044803428376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 15839420524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 794719) (lf 3178869)) (node (node (lf 12550627467) (lf 6641602572536254922782) (lf 12550627467) (lf 12550627467)) (node (lf 97926090784102505085681668) (lf 96766553096206) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1941613) (lf 105564056305694))) (node (node (node (lf 4765048839) (lf 774698303697944592) (lf 4765048839) (lf 4765048839)) (node (lf 3020251173) (lf 7527109350565335220276) (lf 3020251173) (lf 3020251173)) (node (lf 113813078204559) (lf 828760198977306660) (lf 113813078204559) (lf 113813078204559)) (lf 2072827)) (node (node (lf 918828891447050372) (lf 1008889885857382424) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 102816619585683) (lf 927851487286640712) (lf 102816619585683) (lf 102816619585683)) (lf 5973385241) (lf 3522847)) (node (node (lf 117108257235077) (lf 819749693805658140) (lf 117108257235077) (lf 117108257235077)) (node (lf 8254906427) (lf 6272631650169745866760) (lf 8254906427) (lf 8254906427)) (lf 1990891) (lf 878285499884830736)) (node (node (lf 303139) (lf 9297969747952281223198) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 129752305074196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9298226494919463764140) (lf 954862082686738484))) (node (node (node (lf 84122371432583) (lf 9297870661063897497616) (lf 84122371432583) (lf 84122371432583)) (node (lf 95119232770189) (lf 9298077846437966217268) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510190665) (lf 828759099868315690) (lf 6510190665) (lf 6510190665)) (lf 16980549869)) (node (node (lf 711647915559436422) (lf 6715425574329711493144) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7852171285) (lf 7822347338732888768584) (lf 7852171285) (lf 7852171285)) (lf 1007691) (lf 3178821)) (node (node (lf 12282175639) (lf 1008905279020367900) (lf 12282175639) (lf 12282175639)) (node (lf 3557138461) (lf 8707908112678497615880) (lf 3557138461) (lf 3557138461)) (lf 15906676933) (lf 878296495538143256)) (node (node (lf 125906229502117) (lf 954868684722700318) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899512329) (lf 104464611000356) (lf 4899512329) (lf 4899512329)) (lf 1657385143260479536) (lf 900822184887795747)))) (node (node (node (node (lf 1335443) (lf 116561118134339) (lf 1335443) (lf 1335443)) (node (lf 15637815461) (lf 7379535393577343860780) (lf 15637815461) (lf 15637815461)) (node (lf 13758980235) (lf 130853695766576) (lf 13758980235) (lf 13758980235)) (lf 134706483601589)) (node (node (lf 9597722763) (lf 7379517363785671557136) (lf 9597722763) (lf 9597722763)) (node (lf 4228210727) (lf 9298059833138968330294) (lf 4228210727) (lf 4228210727)) (node (lf 102762974726248130400632852) (lf 8707746005082144538672) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3326211)) (node (node (lf 792713258540826760) (lf 7822257240352062128152) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105015777091763) (lf 11409186858) (lf 105015777091763) (lf 105015777091763)) (lf 8389369941) (lf 3408225)) (node (node (lf 972878684850667656) (lf 123158187999260) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 864796144299327646) (lf 7010528436916257636364) (lf 864796144299327646) (lf 864796144299327646)) (lf 1925227) (lf 112163272884252))) (node (node (node (lf 10000375941) (lf 1135030264486920288) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431499) (lf 9298113870836938735660) (lf 102815948431499) (lf 102815948431499)) (node (lf 121509793800333) (lf 130857722298476) (lf 121509793800333) (lf 121509793800333)) (lf 16577781943)) (node (node (lf 81000834017453136398098436) (lf 7527172381168909221904) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12953460881) (lf 8265042167208377647162) (lf 12953460881) (lf 12953460881)) (node (lf 1777815) (lf 1099005864776204392) (lf 1777815) (lf 1777815)) (lf 3424537)) (node (node (lf 46731190509587) (lf 774706000279355420) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107974297) (lf 1044951123838697520) (lf 101717107974297) (lf 101717107974297)) (lf 1585320401457348696) (lf 3424633)) (node (node (lf 10478164980977407000588) (lf 7527046288075924013086) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907840344261) (lf 129751902421006) (lf 125907840344261) (lf 125907840344261)) (lf 110016824868412175078228012) (lf 1135014319085289502))) (node (node (node (lf 13355786375) (lf 105562780172304) (lf 13355786375) (lf 13355786375)) (node (lf 7315234859) (lf 9297996781644673400884) (lf 7315234859) (lf 7315234859)) (node (lf 113813011087502) (lf 8560172045895129923620) (lf 113813011087502) (lf 113813011087502)) (lf 2056435)) (node (node (lf 43432789811215) (lf 6715326495137909162008) (lf 43432789811215) (lf 43432789811215)) (node (lf 6863008549520194945170) (lf 927853686309896268) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 729161) (lf 3162419)) (node (node (lf 954846693886673028) (lf 918828887084204060) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 855786745484361882) (lf 6494019600652427411464) (lf 855786745484361882) (lf 855786745484361882)) (lf 1990819) (lf 878300893047848976)) (node (node (lf 1400995) (lf 7822239229252087496734) (lf 1400995) (lf 1400995)) (node (lf 13893181639) (lf 8560027921910960783380) (lf 13893181639) (lf 13893181639)) (lf 16040943823) (lf 1008905279020490804))) (node (node (node (lf 110511187370119) (lf 864785696119160848) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304007577741) (lf 9298113875234985246772) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510190609) (lf 8707655929791062081578) (lf 6510190609) (lf 6510190609)) (lf 2056431)) (node (node (lf 927828394321764486) (lf 7527082313574408159256) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 99517816152213) (lf 8265096220299510841420) (lf 99517816152213) (lf 99517816152213)) (lf 1810635) (lf 3342663)) (node (node (lf 12282224791) (lf 900819985864507420) (lf 12282224791) (lf 12282224791)) (node (lf 1423169371576303644) (lf 90169349013516) (lf 1423169371576303644) (lf 1423169371576303644)) (lf 15369543845) (lf 105563317362712)) (node (node (lf 6912663591) (lf 7822338308443889827870) (lf 6912663591) (lf 6912663591)) (node (lf 119310502109321) (lf 96768163708966) (lf 119310502109321) (lf 119310502109321)) (lf 16846332147) (lf 927848738104918074))))) (node (node (node (node (node (lf 1138821) (lf 1135009371618508858) (lf 1138821) (lf 1138821)) (node (lf 11879637157) (lf 6862999537914772619308) (lf 11879637157) (lf 11879637157)) (node (lf 8560262138234951729288) (lf 97867943788586) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 2007157)) (node (node (lf 10268778629) (lf 9297933711458680799248) (lf 10268778629) (lf 10268778629)) (node (lf 1062944631225090188) (lf 7600896327959819272246) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 794641) (lf 9002866885365735079978) (lf 794641) (lf 794641)) (lf 137455464202430)) (node (node (lf 26939175854089) (lf 6863008534118911098904) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702591025301) (lf 14161084424) (lf 134702591025301) (lf 134702591025301)) (lf 1728667) (lf 3424597)) (node (node (lf 10330573011789929414664) (lf 105565598990364) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4228309023) (lf 107761535320076) (lf 4228309023) (lf 4228309023)) (lf 16040911015) (lf 1135014318682636312))) (node (node (node (lf 1409359877) (lf 138551552901244) (lf 1409359877) (lf 1409359877)) (node (lf 15637881009) (lf 918839888643194924) (lf 15637881009) (lf 15637881009)) (node (lf 1679437) (lf 15839199340) (lf 1679437) (lf 1679437)) (lf 1135041812513980628)) (node (node (lf 11476787339) (lf 7527109330774125920272) (lf 11476787339) (lf 11476787339)) (node (lf 7449436175) (lf 9298113876334496874550) (lf 7449436175) (lf 7449436175)) (node (lf 9003002018649834406036) (lf 9003074054247129382960) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3227913)) (node (node (lf 82814444134824463330082835) (lf 927847086555775000) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802505339063) (lf 1507411) (lf 135802505339063) (lf 135802505339063)) (lf 15101305045) (lf 3162467)) (node (node (lf 2080595987) (lf 954875276826345500) (lf 2080595987) (lf 2080595987)) (node (lf 565315) (lf 7231916387398939181068) (lf 565315) (lf 565315)) (lf 15906726059) (lf 123151745048604))) (node (node (node (lf 13221798021) (lf 6715299469142098378768) (lf 13221798021) (lf 13221798021)) (node (lf 8633913990596238000266) (lf 7527091336166825705524) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1062962225558880396) (lf 8707628904894762926116) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 206716105719896)) (node (node (lf 112709673787525) (lf 711652306021744664) (lf 112709673787525) (lf 112709673787525)) (node (lf 92487031319406406334308386) (lf 7822347331036307374138) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1630359) (lf 9003074085033454960744) (lf 1630359) (lf 1630359)) (lf 3440925)) (node (node (lf 46731190509573) (lf 900806791724777500) (lf 46731190509573) (lf 46731190509573)) (node (lf 106115288703129) (lf 78074452492296) (lf 106115288703129) (lf 106115288703129)) (lf 1990885) (lf 3219847)) (node (node (lf 10551960982613777367054) (lf 6862999530218191224862) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111747289221) (lf 1098979473678565390) (lf 117111747289221) (lf 117111747289221)) (lf 139104127590573) (lf 837768497676632116))) (node (node (node (lf 13356032135) (lf 6346391609265000529936) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416781) (lf 1008911881727639604) (lf 59926672416781) (lf 59926672416781)) (node (lf 647245) (lf 9003074047650059616292) (lf 647245) (lf 647245)) (lf 2072701)) (node (node (lf 87420906365067) (lf 6641602569237720039448) (lf 87420906365067) (lf 87420906365067)) (node (lf 1482805) (lf 1008919579114340430) (lf 1482805) (lf 1482805)) (lf 15101272265) (lf 3359031)) (node (node (lf 2080579607) (lf 819754091852234780) (lf 2080579607) (lf 2080579607)) (node (lf 9224227823600260169882) (lf 7010555456314998652936) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7852564549) (lf 105564056190992)) (node (node (lf 88255274414894044026257412) (lf 7527109338470707314718) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486430125394151096454) (lf 9002812830075578630164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449976881) (lf 105565331415094)))) (node (node (node (node (lf 1138823) (lf 109964250579016) (lf 1138823) (lf 1138823)) (node (lf 12416589991) (lf 7822230229749414133804) (lf 12416589991) (lf 12416589991)) (node (lf 5302231115) (lf 129753781469226) (lf 5302231115) (lf 5302231115)) (lf 8389566549)) (node (node (lf 13490069641) (lf 7379508356586416799760) (lf 13490069641) (lf 13490069641)) (node (lf 3288686607) (lf 900825490804768822) (lf 3288686607) (lf 3288686607)) (node (lf 1728707) (lf 9003083058147849257002) (lf 1728707) (lf 1728707)) (lf 16980385985)) (node (node (lf 10035244958226898321416) (lf 7600878297068635340824) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1098979476296319124) (lf 1062965519932293132) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1126020867216195738) (lf 3408215)) (node (node (lf 84122774184073) (lf 954865381221548060) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691372703) (lf 828752500785184780) (lf 106115691372703) (lf 106115691372703)) (lf 1908841) (lf 107214463729692))) (node (node (node (lf 4630618117) (lf 954876383787122766) (lf 4630618117) (lf 4630618117)) (node (lf 1044936280432230564) (lf 1135012670757371948) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7315496973) (lf 127556100358206) (lf 7315496973) (lf 7315496973)) (lf 1135041811574325428)) (node (node (lf 1155085) (lf 9297996761853464100880) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 927847088837476410) (lf 1450033) (lf 1450033)) (node (lf 729111) (lf 8707718984583891894322) (lf 729111) (lf 729111)) (lf 3195149)) (node (node (lf 10403111059) (lf 9298059816646293913624) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 12751462462) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16980353237) (lf 3244397)) (node (node (lf 10671579275) (lf 1008922871206674460) (lf 10671579275) (lf 10671579275)) (node (lf 1663171) (lf 1044936278015803404) (lf 1663171) (lf 1663171)) (lf 16846250155) (lf 138551552344092))) (node (node (node (lf 2617319431) (lf 8264825971336519286800) (lf 2617319431) (lf 2617319431)) (node (lf 3288703019) (lf 9297978767246163886132) (lf 3288703019) (lf 3288703019)) (node (lf 1695823) (lf 8560081973902582349860) (lf 1695823) (lf 1695823)) (lf 8389615723)) (node (node (lf 918813498284261508) (lf 837753097467166744) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133602945179827) (lf 9298113878533520130106) (lf 133602945179827) (lf 133602945179827)) (lf 6510288981) (lf 3440927)) (node (node (lf 117108257235091) (lf 1008893184392282140) (lf 117108257235091) (lf 117108257235091)) (node (lf 1531963) (lf 96766150443016) (lf 1531963) (lf 1531963)) (lf 1990887) (lf 3506557)) (node (node (lf 104464276209806) (lf 7600869293167915466782) (lf 104464276209806) (lf 104464276209806)) (node (lf 7822338331541218279556) (lf 97866467393556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1135037413930598572) (lf 107215270084660))) (node (node (node (lf 13745036271621) (lf 864777999537651728) (lf 13745036271621) (lf 13745036271621)) (node (lf 7315234829) (lf 9298059832039456702516) (lf 7315234829) (lf 7315234829)) (node (lf 794703) (lf 855785095410728998) (lf 794703) (lf 794703)) (lf 16980599029)) (node (node (lf 113810124972175) (lf 7822194189957278826520) (lf 113810124972175) (lf 113810124972175)) (node (lf 64324987412501) (lf 1135030264285593696) (lf 64324987412501) (lf 64324987412501)) (lf 761883) (lf 3244349)) (node (node (lf 10268893331) (lf 918833285130780700) (lf 10268893331) (lf 10268893331)) (node (lf 3959791645) (lf 8781442887394336833544) (lf 3959791645) (lf 3959791645)) (lf 15638241477) (lf 954870333050617872)) (node (node (lf 12148056197) (lf 900825489194156062) (lf 12148056197) (lf 12148056197)) (node (lf 4899528713) (lf 96768029491236) (lf 4899528713) (lf 4899528713)) (lf 7315726385) (lf 1135014320695902262)))) (node (node (node (node (lf 1204363) (lf 113262785462350) (lf 1204363) (lf 1204363)) (node (lf 15637880999) (lf 7822239236948668891180) (lf 15637880999) (lf 15637880999)) (node (lf 7181262859) (lf 107763951239216) (lf 7181262859) (lf 7181262859)) (lf 112434676543674628493180980)) (node (node (lf 1006739467) (lf 9297969740255699828752) (lf 1006739467) (lf 1006739467)) (node (lf 7449485351) (lf 1008911881861857334) (lf 7449485351) (lf 7449485351)) (node (lf 64327135043605) (lf 1098979475960266800) (lf 64327135043605) (lf 64327135043605)) (lf 3227907)) (node (node (lf 97316510998665) (lf 864793393237540888) (lf 97316510998665) (lf 97316510998665)) (node (lf 11437512780695877238806) (lf 950356288330924052) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 8389402717) (lf 3391835)) (node (node (lf 972861642219094152) (lf 112163071557660) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819325111) (lf 8781388846397831544844) (lf 12819325111) (lf 12819325111)) (lf 15638257865) (lf 12886237212))) (node (node (node (lf 10000343173) (lf 1008922877850550356) (lf 10000343173) (lf 10000343173)) (node (lf 1044936280432214152) (lf 8265060173910305767468) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 112713566560397) (lf 129755526299716) (lf 112713566560397) (lf 112713566560397)) (lf 16577880247)) (node (node (lf 42334217805837) (lf 954868683783176208) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953460909) (lf 7527172404258653405242) (lf 12953460909) (lf 12953460909)) (node (lf 1777875) (lf 1098982775032021054) (lf 1777875) (lf 1777875)) (lf 3178773)) (node (node (lf 1220629) (lf 8265096191712208519192) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 15973638254) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 778319) (lf 3252619)) (node (node (lf 837756402512576650) (lf 6715389548831227346974) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 97926681079912863791333380) (lf 12349194254) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8389501005) (lf 107215269904414))) (node (node (node (lf 9597689991) (lf 810727101253779472) (lf 9597689991) (lf 9597689991)) (node (lf 24741897609229) (lf 7600896326860307644468) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717199) (lf 9002812838871671652388) (lf 131405532717199) (lf 131405532717199)) (lf 16980599027)) (node (node (lf 918828891648401540) (lf 1134990677302804504) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 133603213631667) (lf 954873085050912840) (lf 133603213631667) (lf 133603213631667)) (lf 6510288969) (lf 3227941)) (node (node (lf 117110136316053) (lf 837764092583575580) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959840811) (lf 7231862342004387381256) (lf 3959840811) (lf 3959840811)) (lf 1925315) (lf 107212047613968)) (node (node (lf 417827) (lf 6863008537417445982238) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 134150351650836) (lf 1630279) (lf 1630279)) (lf 1135037413527748780) (lf 954870335466537012))) (node (node (node (lf 9731907719) (lf 6641602564839673528336) (lf 9731907719) (lf 9731907719)) (node (lf 130303739125925) (lf 7822347327737772490804) (lf 130303739125925) (lf 130303739125925)) (node (lf 630857) (lf 7010555475006696325162) (lf 630857) (lf 630857)) (lf 16980484317)) (node (node (lf 7600770206283894702214) (lf 6862999526919656341528) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101716973740197) (lf 8265069196502723313736) (lf 101716973740197) (lf 101716973740197)) (lf 1007643) (lf 3227973)) (node (node (lf 10671546515) (lf 1135006070465789980) (lf 10671546515) (lf 10671546515)) (node (lf 8389042221) (lf 8781695088973470040072) (lf 8389042221) (lf 8389042221)) (lf 15906676901) (lf 878300893584719896)) (node (node (lf 8412526040113556504708) (lf 1008911880251244574) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028745) (lf 129753378816036) (lf 7047028745) (lf 7047028745)) (lf 1990771) (lf 900822184887869498)))) (node (node (node (node (lf 1597587) (lf 116561320345684) (lf 1597587) (lf 1597587)) (node (lf 12416491657) (lf 7822257251347178405932) (lf 12416491657) (lf 12416491657)) (node (lf 15772278987) (lf 104465550524466) (lf 15772278987) (lf 15772278987)) (lf 139104664461525)) (node (node (lf 10403029131) (lf 7822239221555506102288) (lf 10403029131) (lf 10403029131)) (node (lf 2886000655) (lf 7822338321638029361206) (lf 2886000655) (lf 2886000655)) (node (lf 134704738771093) (lf 8707908134668730171440) (lf 134704738771093) (lf 134704738771093)) (lf 3350935)) (node (node (lf 96766755192972) (lf 8264979098121896673304) (lf 96766755192972) (lf 96766755192972)) (node (lf 101717107957927) (lf 14161362986) (lf 101717107957927) (lf 101717107957927)) (lf 6241820701) (lf 3440993)) (node (node (lf 972878684850651272) (lf 138551351017500) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953575609) (lf 8560054939110678544396) (lf 12953575609) (lf 12953575609)) (lf 7315742763) (lf 113262784528412))) (node (node (node (lf 11074117765) (lf 684626310076760080) (lf 11074117765) (lf 11074117765)) (node (lf 129205167038635) (lf 9298167914032467279916) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886822541) (lf 134156257230956) (lf 130305886822541) (lf 130305886822541)) (lf 1693418338862825560)) (node (node (lf 95117487743115) (lf 9298077826646756917264) (lf 95117487743115) (lf 95117487743115)) (node (lf 105564995944592) (lf 9298059835337991585850) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728711) (lf 1099008063799459948) (lf 1728711) (lf 1728711)) (lf 3490073)) (node (node (lf 15944596496389) (lf 810734797835190300) (lf 15944596496389) (lf 15944596496389)) (node (lf 12953526455) (lf 1062965522348212272) (lf 12953526455) (lf 12953526455)) (lf 15101296856) (lf 3449251)) (node (node (lf 1302559) (lf 7822194193255813709854) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 130851414065166) (lf 112713432342661) (lf 112713432342661)) (lf 139104127639757) (lf 1135001675037114412))) (node (node (node (lf 10134610055) (lf 900799095143366672) (lf 10134610055) (lf 10134610055)) (node (lf 59926403964941) (lf 900825490670551092) (lf 59926403964941) (lf 59926403964941)) (node (lf 130855776895118) (lf 8707908128071660404772) (lf 130855776895118) (lf 130855776895118)) (lf 2056427)) (node (node (lf 5301739535) (lf 6862900447727854010392) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273753084066) (lf 954875284074168396) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 729113) (lf 3227955)) (node (node (lf 954862087250813074) (lf 927836086473162780) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1126004372998078634) (lf 7010528434717234380808) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 8929278100447367282850) (lf 819744752043212816)) (node (node (lf 1466531) (lf 8264961087021922041886) (lf 1466531) (lf 1466531)) (node (lf 15503794375) (lf 9002749779680795328532) (lf 15503794375) (lf 15503794375)) (lf 16040911055) (lf 1008913530995081268))) (node (node (node (lf 13490004103) (lf 7379472327789397770256) (lf 13490004103) (lf 13490004103)) (node (lf 130303739076749) (lf 9298167918430513791028) (lf 130303739076749) (lf 130303739076749)) (node (lf 630801) (lf 8781442906086034505770) (lf 630801) (lf 630801)) (lf 2056383)) (node (node (lf 927828394254614662) (lf 7600869289869380583448) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702322573477) (lf 9298113888429124780108) (lf 134702322573477) (lf 134702322573477)) (lf 2056413) (lf 3391821)) (node (node (lf 12282159239) (lf 918834384642424860) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 93467883945996) (lf 1564735) (lf 1564735)) (lf 16040927463) (lf 107215269855256)) (node (node (lf 12282290311) (lf 8265096195010743402526) (lf 12282290311) (lf 12282290311)) (node (lf 128106595131529) (lf 12349390886) (lf 128106595131529) (lf 128106595131529)) (lf 16443662515) (lf 954865386523361338))))))
set_option maxRecDepth 524288 in
private def p26545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38f631986469c7703bc5144dd389ca374a71cc0c70041126e244849a9c6f050428f8e358c2635e2719c51f1c63050c6bc4e2f8966191a703c5231c0d38b60ec830c9c5719d42234e2980860572713c47b090211bc5138a2519e228a234dc0030e321a6a251c3970945389628c81a31b8314e46e04dd38c46374a711c35d1c4306d468cc1dd1a31387e0b38188894f123429784a69c3b05040c44e1b836a10742874e19891204dc24e46318c6218cc26581751429335629c8cd49c2f131c0cb47098e461c22359c6f30d65366632d8d988dc300d4066418d83ba1b820c2c18d095e061270ac48909a60524309851f093936ae2468daa9ad312346b444a3859638521e0c3c1094534c6246852f0c4634c26b6c3991ad9377e26a8dde9ba712342978dd29c2b0cf46b7474b891a374a197c32f0e9537fe26f8dfe9c27137c29284890286183c24e8e119bd6190a6f9c489028637ca0a8c15902a20082707c17d1c1b06c40e94e0b898e13141984e098a5e19e2703c0b50379381620c850e9c070c4c18f83109c03190c17a81889ae7136466b86131ae537fe0c48d5f0c850cbe3a6873a865b0cb4264832e9bfb147c0a181671af137ee0ba8df989ca06626fbc4ff0a020d826fac4891be7183c24e4d938a02364a6f8c3971b1d37be31d86869bdb023467f4deb99f61cea03ac08100ea00826f4c17d0a02379e1cd81cc8dcf1d443734de58e76190a6f1c17b013a008269cc6431a721b9a386c7510e1a12d2399c6350c72157a253c4e5094d1c0639987009bc3050c3078d789bb7068c29c8dda9bbf050c0c44ddd834614e426c8ddb8a3214f438d87510d9633561c38cd49bb30d1c0ca4dd78c22190a66dc63319b5375626c85190a7933761cc8cdc9ba7055c2534dd189ba373e2ca86469b9b03bc6784dcb8922143a6e4ccd30041371e1c78d951ad606b40104dc58992370e1c58cdc9b0f14646c34d55891a35526e0cd8702ce1c940e186d58de61b526dfc5290a7d1ba639f86e89b7b146426d8d87031236ee38f86bd8e7e1af26cbcd970d9536e632f865d0abd36de248865d0c0936d633083990d0d36ce077845c9b5f12346d74db187ae132a6d7c52d094d36b624684a69b570eec2514bfd983a30141508bfc9b5315ac2e74da7891a128a390c7230e41369609682dc9b471b1435d4da1833e06226cfc53901b6071a6cec539070a070a6cdc2cb06b9366616583609b2f1d4438d4d95871e364e0be81cc9b2306bc07381ca9af313542448d789b1f0b2c1984d8d820606f26c5c1b119ba0d840bb817d05c135f60a48d7c9b130e540be8cdc9b0f136c29e4d8587ba10226c1c74d0e95360638e8cd69aff02d42db8b889afb147c6bdc489099e127467e8cd69af312740c487058e0a1d3435d4d778e0a1d343664d7582ea0662369c7230da51b163a686c49ae7190c6b8c7210e461d026b7c1750c760cc26b6c17119b9108e0da84230a1d35ae0d781cc83c700cc0f14d698a5a0eec2524d67884233aa6b2c0a11a31358e2c58589099535862aa855902660b8a6afc7410d7f1c8c35f4d3d8b0634f206bc0ab0a1d034e069800701ad35762d382429aaf077c6ab4d5b8af218a26acc0f500be132a6abc12d0602346a6aac527094d354e05382449aa3143c669843701a9353e0ef82fb0bfe0b826a6c0d51a9710e4220850e9a930f7c20445bd807a056a2cfc59f0b79351e1f080209a8b138c2654d43808a12840b04d03808a340a6a0c5a10b9d34fe0da81b3004134f603082049a7704b40ad46af8e8e1aba69cc7510e711a4e34980029a6f06cc1b046958d2a000a69ac5770b9d34ce2d7850e87ab0eac21f83d49a63138c25346dd887610d428746c18e8a1b72350c6a10d8134be28484489a5b018c2654d2b87560f52396c06709951a7e2a0869f0e5934a61d6806308b216141f34d278b4616942874d2582fe0cd2691c017047a0b8a370c5a704891a6634c86e09a430eac023857d07a1347e1d580470afa0f4a68ec5a70ba1113625e8334888f113427e84468def1cdc37b4d1b8bfe0b8a397c72f0daf1cdc36b40318aca00c40f34d198b5a09122ebc52709c214fa2e9c5d30a8a175a5eec7510d952d9e2bf8ce281fb142c22240fb81f6003c07e4b5f8bfe0bfc3164b5d85f60c741a64b4d85e60bd45ee4b4b815a143a5a4c5ff0ada189a147cb4b16922d7c1478b4c96930a641468b4896972d9c5a582a316b9345e05385a704913456273853e9a2716544e54d11891a13842654d0f814209c406643fb87f60fe42654d0d8b5a1782685c5af0489324e64985f30be232ea649cc930bda3252684c3651a0f1994331855e9a0b33940e9840b835e0082202c40b09721012681c3ab094215e41ea45a98b5616a42874d0189d6066a67fc4eb033933f638e8cfb8e9a1c1267cc1bd0e0f1c1c39f86c699ef1b143a6871c99eb07640ed823299e70d240ab819a99e30f74677c41908b933b61ee846099d70f7422e4ce98cb619e2673c5ad0491180e2a785550c060d7e2f08686833f1b2c3a886b8832b067c25e819486bb0d7c286835c99cb05dc0d681d283db07b42cc822e99c715b42cd4ce18b7e17142af4cdf8b82171c2af4cdd8362073266dc2c30629336626f864299af14d426785130a7933560b681c299a7027c051850e99a304b41704ccf83aa078a666c03d019d) (q (ReplayFast.packedGroup 6 0x21f40698a25079e02d41d98b869ddf194427c4a0994120de44ac4eed86f22822775c63111da3ba62748dbe9dbf1ad43a04edd99a60332763c56d19c6395e2a786288dab1b543a14cf799ee14f22fec5fd0c5128b604e80cc942b19843434631945a395c76f89590a32136429e871f0dfe3b1c30384a10c621cf45124631942a23b4272848d012218c467f4a1591da0d0c50a86429d8f28b47638edc9dcf30ac1798bf29dcb195433c4ee387ba116a763ce57145a36ac7634ee182ea067276fca2d1d8e28b472b88ed09ca35a476ec47b144d3b6e20784f89db313240cc4ed78a16112276ac57907a53b4e07680209cf739ec24e4ed187a615d42244ecf80c20812757ceaf0cf13b361cb86869d971a8c07086929d93022c0ca4e57945a395c763c48114493b1616b86049d8712e4263819a942b18cc50a4ec18afa34aa6b9c6331ae52d261858b4906253ae60b8819c9caf23b42758a2d1456144c2678959012214f438d871d17ba33ec70a8a09069206740ba81711cae2852318c4c70c623ae275fc383035639c275cc4070b1e18fa476ceb911da21f4242847f144a383c5134ebd8d8a06f2087c06b021d3aee0b58dde9d7328b4476848710f93ade708849c9d6b01041e84eb389321c26384866c99e733cc24e46158a3a051430a849c9d6305f431d839b06613abe284844a9d5b080431e858c9d57015c0494ea98022056a753c6590a1d3a963038e189d470624750c4b30c853a7e2cc8d2a9d3b00f40664e9b9c2a184c7084e9999c23a5e20d84429d2b18dc16786049d270224748c3c3080519960d882cb1b6e0d841ae86651aa53a3e2448409080a0f5c1d886ad19f61262746ce7d1abe38f2745c01702b53a262a786269ceb05e473a4e87814e3462742ce7d1abe3362723c6071c8d115e2d4845708493a0e20e84449cfb05ac0c54e2780760f3a5eac4bd03a526e62b985ce91db389c4dc8a2711da14ac68a8477144923b65178e270bae28ac4dc8a2711da174c23b84670b6e289451484e7011e0f746c284030b3225646958143008a2f52391c17f0e45359e0748d669373389c4768dbf0bae28ac29484b9096e383c512846d14521064677845b01b203bc4dc868902ce28bc33e850f03423a0c73e87029d0737cc4ac4e2b9b560eec7154e8182ce068c0e04e3b8a26183c66b8cfd0931389e4768a2d09b6389c71d80d91372059c4ac8e7f8a3214f40d1871b1cfb2f740e04e7b99f61c7429e4e7983f208c273bc177004139d616681349ce715e41e84e5f815e38be06c811a9bd737ac24c462f8832116a315c62f0a8e18aa6f2c4d50c1e14746eac49d1af233ec2598de49b8f03640e04dbd82ee04d26bdc587040935762d485e09a4b33ec24d43f187e21c32691c6bd0dfe137c7178dde99e71c140c3475183fe34923a6c0a101a91d1e70584028e8b1a4c35b473f808e15f40fb473d8b2a192239bc2cb06591a5602283d08277009c09d80730d2a1a92395c03700761292394c17f00ba132a393c607026e12a2391c17900411c662728e5e8e2f05f46e346038a6a36f2300c6010c051c562898d7a83c715a40f147138a6a3752388c1dd1ab91bce00c8d228063075401842c789ca33ca0e2c5390389075e0eb82c68593075c16443b7874e0eda1dcc3a707710ed61d383b483cf07540f3449d8912127224cc4890931072629c81c8838314e40e041c78a72071a228c53708a107960ea81e481371bcc04d46b58e461ad234bc7370d2d1a9e39b86a68d2b1d1c34a44b58e7e12d237fc73f0e791bee3a686fa824f1d34093469d8e9a1a72378c74d0dfd13e63a884f88d571bc435546f98de21be2354c7190d511c3e3a2870e87b71d141ed46938e8a1a4a2a0c7290a811c3e39385408dfb1cac2a044f98e2a13e237dc71709f112d638884b48d6b1c4c25a46ad8e1e12d21edc6fb07b51aae37e83da824f1ad4093409b8d5a026a34ec6ab0135000e34e80028d2f1a5c0014e7182da070e29c81c286430bec2ff813106420b826d5c4e30a5a36aa737c171039933663198cd8878314bc1e04e4389d6390a6d2c1df1b4934f60ed8d3c9aa707746a94d6583ba359268bc1dd1a2d2d7e2bd8b5e9a37077c68d4e6d8b0e3432685c1dd1a15339e0ee8ce683ef07640fb43cd87560f321e9c3ab07a518162488604826b124c09a420583b60812120c1dd048112ae24684aa894b123425244a9891a12a2212c3af08490f3e1d583ce9cd7027c66643d187560f421f3c3ad07cd09260ee824884870774121424783ba091a122c1dd04890b8e0ef82e285cb077c17242e183be0b8216ec1df05b90b7e0ef82de99a3077c6684e0f89ce36fa6dbc3951c1d18d631a8db69cd305bc0cb4e6787be132a71dc46f1c76389a732c4190891398e0b583188783123430f83c09c6b051471a4e6187ba132a72fc199033a053c03a4e5d80d60ec42014b41872a05f4198474f892e2d02384c7090e9d361e29a8d868c8b37ac3224e5b81ce03ac0104df389be14946f94e598e721b2e3a886cb19a914f629a853c9caf26e472ac1a319a9394e26384089ca318cc3214e4f8832393629484429c970cf40ab8dfa9c9314e40b381c29c8f04dc6d646598cb2195c2af4e458a02143433c41859b760612364c6f30d91390e0b8808d032d1b7e39b86de9c8335c43234e3f873637ba6d9c3dd1b65) (ReplayFast.packedGroup 6 0x1b041a785f705910ee615e83450696240c19f8a4d0d320ee4091469983ca0cfc1a28a4d0fbe1f6c34c837f070e0e044e98a5b0e06370c6f1829c8d330af41cf8c1487732c84592816b0c66137c035822b011e39f460c8a6d0d720fb438641e58106008c15e834501361254091803f018a010450882b1169e2fbc60b83f50ad20ee436d81e48c9f15342cd4541807a010425244f189be3cea209cf5b1cb60a72205c11901060a767ad81d1039e05ec2054293810601dc01041b9807e3d0204dc2930d1a0d1404d88fd14f60cfc526868b14fe1474307816b1c6225d204dc1b90d160a4c1a288fd01360cfc78141b9813623f41498345067e183c5f88de50286259a04dc8fd09b61a2c149834514fa145c29e88fd068a0cfc1498a4b02d618cc3458a7d0faa136c29a871b0e3e1bfc35e8dcf19b238f4304860d0b22062c0c48027013613c4386805103720f6c351848700e506e602880270faa1f4c20984150d3e0a74001409b868a0a4c47e84db0fa61f543458a7d067e292c319816b0e361c7438f86ff19b218243068e3d0b221af40c581890dce1c9428b85350c9e1c3c37e85410d6e1a6404d866903710a7609c89728137009c47e8345067e0a4c525816b0d1629f43ea87d309e6122c0a5802703760dcc1648315062e013c154829d01361a6a327c34505261a2c53e85170a6a193c0dc897306f6283c15b85f3164106e637d81b912e53dbe26d853c9e07293c0b58f2312ed23f61a2868b05261a341a5833f1206240447a89051e6a18cc3078f030c8523ee240847b090e11bc47d88fd108a373447f4f6d8a12110a7b5c38b03620d827b4c1b1039d3d9e25e84c7080d3c067808e709ecb33646b8cd711b0d3d7e0b38f229cf30f8c6eac0ed08b935ce047840297e33c0c66c49cf939a11944e74bcf82d61af4374818b063201ac73c46cb8af2101a149c6cb06961a3479a8f5f0526184c28981451ba90a4e3658f5f06960a4c19f8d7311992f265e782eb17912f3e5e782f117e13d7e345834b0d1a3cd43658293067e3d7c30885170a7a1c7c37f86430c6626027afc2931361380629e871f0dfe1af47004f5b835a05dc0e64e7b8a2639ea7a7c6db076d36f60d68dbc9af30e0c0b68cdb03561bac36981c88e0705dc6e146cb85261a341a588d505261a347a78345135e05143098f5f17ad0a4e7b282930d1a0d2c1a2833f1e6a068c6bc8f45126e385436587029e8b068c7ad4d7992262a947a28167028235e27b2cf65052614641a5868d1e6a068c19f853d0e361c745ee8cfb1c2a33544884f6585263d5e0b38f1e97cb0e1c7ab42938d1a3d3c1a58345067e3cd41cf83a305262f94345837912712f9679a86131c2a052467d873b0d16192431585f317c90a4e0a082930c26147c70a8eb719f618cc38e8d870d160de4554429382820dac149860302ca05ac4ee8dc315110a4e0a08aa50c6605ac5e98bcd031237fc35c82ed0dce0a4c18b4f6382d6180a7b0c035019d3d7e345862a9ebb181c6ff4e9b89a63a6a7adc141070e36827a8ccdb1ea23afa7acc16b02ce27126bcc51f1af139de0bd8e769eaf050c26a81a31b413d5627384089c23183c708464589a6191424e4f5383463922708ce110931336e0b68cda9ea31b4c3754bc985d22f227a7c34b068a057a66dc38319b536860b68da11ce13d3632f86869e971b5c3584d178502345c1444c419882098412a8269173131067a58b8d04b631027a5c24f04c62e2a7a4c0431e8f15ec0fb4f45954a184c5264f3589b23cd27a1c1671b42392279ac4d309be24da5fccbf905da3cd27a0c57704fe07da79fc16702d60e4c4e24c2182d606225fccbf918413cf6309851b1d6d3cee2ca8e3c9e73184c44b4f3789be1bfc35e8647096606225fcc2e917f13cd61798bf09e6709e40c64f31856e0a22797c23f0abd3cb60b58dfe9e57184c30889389e5312f40e64b7b8c1e293a5a3cb7b168e042c5da4f2781220d0c0ba8cfe9e173c2c2004f2587120b2c6fb4cfd82da367a0b1ccfd1c29057e0b1800902bd3c8e0a186029e43183c3214d8d8b060812679c00701251b260b381a309aa050c28f8cf3093a1c0c3858bdd0d9236340e04f1f8282180a78ec03f01993c6e05380209e3301fc0104665871e199278bc1431bc93c5666b871d19f637ca789c6cb0e35388616586611dd618ec1ae8e210d0d34d62d38d349e23068c66a8bdd0e36361a787c6070dfe3362786c0a1048928c623e848314613c2e01d8d2a9e130ebc2874f078af6189a782c0e503813c0e6b88cd69e03365c66b4eff80e216547464d9f870e367a77ec5b1015a09126c7c4bd09760e246c74efb83563be61c281c49b3306c46cc4e2985963664187830d025638a277bc03f03ed16662cb85990abd3bd635580029de316842af4eed8b320ef42004eeb859628be330836094571c7c35e871b0dce05ac0c4818b026e01ac1878235058228a60fc8316944f06ac1c28e488df30e1c4aa46db8df21b6a512c5df0bba157a4acc57507a123b60d181c290fb0f9c26546318c62175c3188689145e25647768a2b1dd621f431888ed02a63bc45148ef5144a0f3c5138a2f076616dc2e98c369deb13a40488ef387ba3a7e2018e9f08113bc62338a2694131d24336487d945e2824775887c970f191424c487d944e28ac4768959069206540458091010e))) (q (q (ReplayFast.packedGroup 6 0x31124b7cc4f04aa31ea481c903175209845c9490384d2098c62748fd862604b417248fb91f6096c1348c4691f72e8412a8b94912b044c22e48698036003406a482b8026005439947dd905611b441847db96fe09545be47d98b5a090a3eac08700f600823e9ce410a791f0e00b81608e8b334c2a080cc8deb03bc2f046db807a05821afc5871d9d070e200822b0805000e0e1834b068a0d7c46d868d11f6000a25ac4d90a790d7e25a868d0006026c1a2833f06be215c4b3848312da02d423d896e8d6f0e4c20944b58d1a000c6c3871f0d7a0d7c1a2833f096a222426d8e7d0dfe38f404d86b709c60fdc44746b78d1a000c1af8345067e12d4444816b0c0604dc7b28d870e3e181c0e18869013636bc0f288910a0211d44478d870e3e1af426d8e7d00d61bfc71e858f073e394c0e640f181e603c401044f3813a033a25ac68d090e000a1f7c0a1019d0fb60ed81d904610d7e15e868d0006136c04d8345067e0d7c0b284b302d63d6479f81cd03a21f143e189670a02143407584131b0e1a64041871f0dfe190c32386070b1e08c427983a9808612aa1afc35f067e0d140e183a907261a3400184db013618cc3e287c312ce104c6c386030e3e04dc37f83ef0106138c1e184a50952140430381cd0c92163c7b343a98c6627121afc68d0006136c0e1809b068a0fb41af893f1b0e1c7c37f86bd0c8e39f40358d1309c607942c7852d0752273423a89cb1b0a273a1d4c4e31a250d7e1f682bd0d1a000c04d834b068a0cfc1c98f5b096a12f426384c902f61a2c1af83a90db61adc04185f70462081434c85430bfa36b40228da68bef010c02384a4875312f426384c906be05ec1c982bd0d1a000c1a284ff0a021a1c0e780ef0752102c20981df06c217da205c5510aae17821d4c33f0d320af41d4435f8726026c1af84ff0a021a1c0e7857f01de17842a285590aae166c749841286bf0e4c3458f5b0d1a000c04d834b068a1b6c35b835f0ada0f2c6d3435f813600341c9868b057a0d1437a8045007a369c20586290bfa03bc2a7855506bd1bd63458dad094a18a41e1854f0b351b6e2a5800b0aba056c3148dac896b0e4c1f682bd0d1a000c26d809b06960d140e685010db6163c11584b50d6e1e346b88646896b12d437a803d02451bf62a285e08deb0e4c0e6850d0a0212ac25284bb09c62d9c34346db867e0e4c0e6850d03a203ac34c85011b860af4346800301360d2c1a285f707521ade7ad841302b60eac3c784ab0d57181c7b24699840a18e42c386868bef136c0ec87c70f1a0e046c38bcf0e3d13ce15e8083096b010409143ed857a1a3400184db0386026c1a2833f0f8a1f0c4e289670726361c30184130e3e04dc00280830dfe190c32386070b1e12d40e685010a1a36b425584bb008e0fb225ac005097a13242548dad008e13fc1f6c2311af61a1a1d4c083046200fc091414b804e39240e384f3034606a40d3804d096a052c1d4874483871a340018345067e070c1f683ef890229121f6c33f068a06fc1a581c311ea3d64346800301360fb423d8a4687db138c6b481370c06259a0e1c3a3073e1a3400184d901360d140e183ef0d160fb405a85f70a7a1c7c37f85f31c7917de28b851514e90fb631983ed090205b426c8a6f0a2e14f438f86bd031601ac4b681a3038203640838121111d0fbe1c38c1483cb1bfc35e81e4816b138c6d58d690c0e04dc05a41c387460e7c346800306960d141c3816d0c66136460a83ed1d7e070c47b81a109de14f438d86e7062a0b0451743ed89b21b3c37f85f30c8d0f6e0da8244876b077c0ee835d0f8d085675e86cc8313137c0c441e589be079466c41fd8dfe37420f2ce47031102d63198f2c811315cc314406d9b4e01b46d6406f9b5a369c096806d808a056a02ac4ff0a020d8a028c6590bf9000e1cf834500a222541a58903067e29340b5863309be07945958b2f000629b40388e7d16a61ae4115870d07da30ba001c1e5068a014444a834b12060cfc526863309be1f7c3ed809b0006015414e8bb903a20f0c0448f6716a6089c0838c1480ab0d1404d834b12060cfc52684df0c6601440f280031eb61f7c3ed805516a6089410a808900fe305460080210516029c605405583ca0d14028889500da3004107805480db0d141a5890300a22254036806f01360cfc52684df0c6607940018f5b09c60fa45978b2b02d61f7424a81fd016a109c6b483bb026e056c6168189000a001c1da86b901f21bd4386844f07b502d64ba889514e602d45c280d3056e01561598c148007138c1f48b2f165622540b587dd0fb212544e980db1b3e2ee436780fb0d7a1ba425a844f0312062c18c831500aa04dc092806f03fa35a41ed86ab0d6e000c0a58095016203d45c28005019d0ee62108020852b138c6b441e5868a0cfc526838114b619841c389d30362014444a834b1206137c3ef87db01363d6c6e181cf097a131c0bd8363014e3bfc0108e9314d901461cf81e5067e0d1452687df0fb6104c4e9838707720d141a58903067e29340b5863309be01440c486b917ba1b9c0e38295063101461a2834b12060cfc52684df0c660af41dc809b12ea2cbc595810102d61f7c3ed81a3027204fc73886cf0d7a1ba425a818b06320c541eb805107de01ac14b828b14da01cc09081231866302c27184090d46027467385ad0b32) (ReplayFast.packedGroup 6 0xf32826c17501220d0c680504b86863b22824c6210c36157a5c3c4d3170d411e3308fd106c641162d884249aab13846aa504389ce0f742014d47875a351a820c66d09ea10ca76fc2cb06760c3a72ec48909be397432183d71dbd3c2e1ee84e71e163eda81fc5750ad6100272ec4df0c861cec3a08cfb0d7e126472e818aa07b137c37f86bd0c8e062c2c7806b1f6d1abe2ca8a5e8d4b1abc352503b876200ec6f5858f1f6d40e66738286a06f0e145585035870a2942819c56b0b3540c617c8364a05f187c6d6502d8c3e171c33c502b811e1022814c54b0aba18a2813c3851565395e2a18e56a04b0bc462d500d8a92156c3144d3d808212aa65dc543201932e62a585530b352ebe1168d3d046d10c665d8baf086232e2811c0db1af1408629c81ab0ca210a2760c0471d81407e1598c909fd7010c7f54cbf83d20c4a47ec8fd061932f609682e28bdf32fc64b85ef197940760568248a0370f846a2501983b207741404ce3846e16642c1c237045a160c67150178742308a80ac38d0749404e09682f905c137d62698df4a02315d42d285cca01f169c2e6500d8a9a1732805c5a704913f7625e84bb06663ea47ee500987c201fc20350078a8a155431450059fea0222801c27f0ba540062a285550c4d3ff67fe82829fff08bc7e682369ffb15145904fe58af201046954eef9fea3f92504c6511dde28227fdc27d0ba53fe62ff8fd49fef15cc2ba84aa9feb151c2aa85cc9fe70acc6094ff187220e92777c5391ddd3fbe1f084089fdb18447eb4feb8aee07da7f4c63302da37fa769c0e91da53f9e11e83629fcb15cc3134fe38c661bfc3748cd9062a181c160830e9fc30f8c23142c9824a0b227efc3dd1a893f760ff80209fb7142c22e444d897611327ecc54304093f5e26c853d0e3e1bfc35e8ea29f4703bc0e744299b0633ec29084d30c1e12642148fa29fab15ec3144fd38ae630ec7a685cc9fa319845a58362885310a43364fcf8ae63dea7e6c05b04093f2e0ec830a9f93184c24e4fc78b1e10227e2c00304693f0e26f818b0c8e01ac2c782349f8307c41894fbf9c3e3ef66dd8f6e9f771cac0cb4f978c1e0eca71acf97096638d27dcc005000e03d27dbc4e71b0938d628d8e349e33166427383dd0802102401d8f18995f308c1a98c08865f18fc197866c990b3214308860f14c93216534861315d9320e6418c8506ae32ba641c35306a2320a7dac3ad091e132a7d9c48d0a5e19546694fb1817e03140104e6989ca053c7344deb89a637aa7d7c2d11f5b05bc09a4ed989763b627d5c17300d13ea60ef81db0665385e25c8e169f4f15bc6954fa589d602440cb4fa38912146c37d4d698f461e94010464982ae3e7a320c1751ad112b632084ad0c910ece28d84d30b2a0ecc6f5cdeb0c913bbe0d58eee9a7318cc69c8cda9f4305d4045834303393dfe2698f7e9f3f0d247644f9d86260c2c2ff82e48f7b1eec3de80209f3705cc03e81969f3314841d98e109f2f137c0a28f3c9f2b07440e784bd0a0214fa7c9c4b90a7d3d6629f84b9097a117428581ca9c3b05ac70e4e8589be3a126e7c4d71b9d3a3626f8e8c88af13f422b473d89ae1cf2775c3451eb12bce2378af282ef05dc0e54e9389c63a4a71dc4cf1c7539f61cb8eea9c7b137c71e448b89be39f2093c48b024d12862bc84a0948b02845224de7814e09026c7c3391b1d36660be8de68c2b0e546cc41e389aa18520eac1d503c53e460b88dc29e77138479d4f4986123d221e0c4e307813786169863488c314946f043b988c2117c1f183b89e830b2c0f881ef1e8135162468d449f1f143c22bc0a908ad37c631d8df0858f05d404882c69dff3bfc1894f8d8362196c298850e9f170eac1d684e31ae53e267c487d70c1e1f927c4c6130c2220e27c3c34707493e1627085271b4d39361d583af1c993e0e1d583ad09ce35ca7c0c3ab0ab6152427284a51b4e055c3144f7f8c1e1c227bec09107560eb4275840683c3078413588fa86b30d642874f7b96420a0a7bcc48f075a3dd631d8f749eef0eac1d6808d09d6100a7bac17509953dce0be83349ee30e446b74f5983d20adc11b4c7d856231f27a0c32d03fe080469f8d0706c13cfe0f4830c884303a4210845c8e131474384849c9e77149c25244a189420f4a799c4d309393cb61e984429e070c4c2b98eff861617fc31343d5808215d41ea4ecf83be07741b24ebd81423cca753c00b01a939d610883349cb7028412045f98bf20b2236cc0730d521b62723c54d0ba139060a68e749c630bdc1b04de3868a0e9205ccf4b0171367e02b80fe9ae304040674d69867a0672660c5c30abd321e04e80f6854b029c673429b834614640de428d851a326464082a519510a361468cc10522321a146c28d0536323a689c06700c2117263dc5a704e6354a627cd2107a200ec11b4c478bfe0b82279c035022213ca195c13106560b82578c47b15e12bce233846d15e52bc6237848115e130ee2d085cc97e30f142214bcf8a623a9a5d4c3ff0ade00ec1e94707893a1c1c7034ba1825602940104b53924636ac4924b2f80c21a62595c17d071e0742592c4e5010205540cb4b2184860924050828894e700ec2b783ff07a129b62d3857704ee1742526cc3d183a17bc61d4a4584ea00fc06a49d38a5e14c469549cf87d2166a4e6c009019d25be4b7824f04c2)) (q (ReplayFast.packedGroup 6 0x7040e381a1070e426a857c0530f361e5c74c848113293a66298808f1b560eec30c84050b2e3a642cc50ad9b5a12ac2718d20a157014c34490a9932e11ec4ce4e29857238a47a087510cea3ec414450a7870a2aaa852c513028a184c7eb40fd844e03f2850c48108f62b4a67accb919e9427e2ba8d2aa13b04dc84cd0271e853b3631d8ecca10f3ec408c44a1808a1282837c6331ba1388e31d8e228dab3afc31986d49abf357c6e84fbd9e86387c2778fbc8dab1b546e8503b894a39cc6d650318a6203242e58e64a0433a5467086789f8f008469f8cd30a1e02a408d4faf829a3eba356c3490d593de627581550bed3c4e0ba863b072e382450a865b091a14bc2728f79099634fc2c283e708a6143a77ac2d502c138260ef81db066d34e62728fa0990b0d24119490982ca0d246f6477989a6184c69c470d8d12014a384c33b06bd14460d181411e85108630c8ec488230ae409043eb944a1a1a1edc1df03ba0d721ebc6231c11051e1658e7d072e0f6c1ae40fd81b20482029c0fd00a624b40a38adb0d223ba423b8ae2828f014c0a38a9921322bb407e892d011a13ac3488ee91a2a14443bc84111909051e02980fd125a1a447748ae31e4e11dc56d405380a60f5c0a343d9826e06520a3c0fd11a2051c48483d9213d051e07e80530d22383c4918595028e134c307851d091214e40b686330c7e2e1c39c83eb0e190f6607e80530d22383c49181bf07b211b449343d9884236fa0a3c053028e0f5e774869087671364197cf1320b5060673c8d3e828f03f484c892880a703f429c86912132014c4928adf09d2122430784d3028e2b4c2ca8181152205b4319863f0e722f7438683d707b22b7429f84fd070e11744cb80d9034607220a3c60f0a3a13a43bc8fa11521014e84c869100a60cbc0a3860f1dea0ecc3844ef58c1e13a42908d15011a13fc280877912f616dc77a8e171f8e1df277ac7e7026e3dfc3288a8121420dec81886308efb385c83784028ef30234269848909d214e40b686331d1e190c2c790a48e130cbc348805309d2265409e834906f618c4356c1e920f1051e84c909d2132266c0a38053011a1a44274909908230d2483b90871bd90cbe3488053030313a47d0414786f22992029c691213203f43be877911a224a430783b31246345427d84fd09fe140484f81471212014c48b818108ce249a0c0c4e7037e0f74675845b01da1a143408e61030204c41b041478d22426407e89290c1e0ecc4918d150a0216dc244877b0efe14840a38927081e282473e8916828f18ec68a84fb09ce0f746b38e610e46021481d8402827b0de452f40538c6605b430783b30b6e134c2448525034614e4328902107062824384832f0d9a1ab40e48411081e04f40a3859100a63bd2852cb870e720ec438683d70805428e7348020a1430de4521509f86f223e272ec5750ae6369a3cac6111ca103f63ca905515de39747078adb0b2a36fc2708529133e427c57681430a3e068c26f81671bbe38cc69186bb0d4232143638cfb0e8606f424d8e3d015e0ec454c80fd1cf9427e4cf8dbf09c22ad45768143212f068c26f83851e8540f601e815c9cbb1e5482a8aef15c6267c72e8aed0346059c6ef84770d722b6c5ee8d15038213f406c8ceb08ce2ba272ec79520aa175c577479582ce1e540d18691207a36fc27084b91c1e0de42308ad714ca165484b8ae519de03640e08e5d20d61b3c54a86ff1c79425e2368ad6a07b1e540b384610f2a068c348816706f2425c84c8adf14ca427c68a85011cfa2a543198cd50d9e119c81e8ae4a13f2b7c84ec47715ad425e2eb8e5d86e62ac2711c3971cfa0b2c7118a149c6b15d42e747958d22059c0df87950a5236fc70784b7097238d44ca859508da266420c8f9319de19f406c850f0342070436686cf19f61bfc0f18e3d12d625ec210d06b084138d66df84e113351e564cb86912132266c71a896b0f2a261c84b8e5d1a2a18cc280909b9cfa25ea84cc5d70d211e660f482b905111e5634885d71336183c28e84890ca206ac26f8167020214e46f289970b6e3e5c21487990f2a282436686bb082207040c5804d0275425e7cb89949f330a541838daa9cbb137c0b385390a42266c3078f991cba265284ac9231ebe2b5a849c119016e0ae4318509199aa2422847ccd5151d42361c18dc0a11715342e75089890211bc55c4af5890211bc57a5085a10a1d02843c4c71d3d42163909064a1070f1c2225081877611126e0c5171b8141fe19c8ff0a0fb0aec1d24fbf8a2e3efa790c4d31e4141ee26e8f989f5f06cc7d74ed19da2111283cc08b0572067411b822d02e6363283bc08720eb054c0ca50738c0e41c62c784ac83cf158c0f35031829a054c74f84c71a8e067411e9030a0df0ec46f54d75867a35d2836c56903cd10866df84bd097612e425b852908323e4c21086850cfa143c0db82cd06760cc272ec4e71cb941ae25e9069867637c2833c541019d17de1e1872b0a8217dc024506589b2416a6fac51d1be9418e0648446a0c30eec2718d4700f2100a82fc0c902453e4e2948f930c5d4176277853ca0b7145c29e5059828a3792750c5e1142912be2578ea09ab712946ad8daca0af395c80385e0a0ab14ec3485053869232fa733c63d1ccd1b2e2758091069207a47618eff06262d2436550518c760e5c50a504f8aea) (ReplayFast.packedGroup 6 0x3ba426c877d0346146482f853d0c621c6c38e8bdd0d8a03f409b829b06ea02bc521811b02da371a07ec4eb011a3e947648e1702ca102407e81c097cb051c7938b52921302dc5a981471eee13ac0468ee900a61b54484882117ca3e7c0a3490997e2068c0a38b53011a136428c853d0e361c745ee86c51f3e04dc14d80af0236036448481c097e3051c5a9808d09d61b5402980b71eee1e5c7cf8be582a60d246f684c3098e05cc2048eed0042165c20e80c1179e029408d4b5397ca20ac56b8147016e3ba456c8b5317e136762378ad496a720ac56b8147016e3ba4029899516a62b6466b871d19f6144c26c849d0c0e14c432a84a30cf22aac2e587308efb13ac29c896b12f6266c4ce861302da18cc26985131d6e3a3c09b858f0ef935e61a490769abf008420e80c11da12fc652f8163132920ae0a380b71dd2014c272882b011a3ddc1dd84031d320f74410846f102920ae4158be5828e02dc7748ad9151e13646ed89948c83130c0b98dc8816f19040298be508ee02da5f2c68915c120ae69c8146816f014c34480b682c7058c66b47d38c66373a3e4c5190fa502de05b864115c22b64533899d0f922a5c319882b15d6134c0a48f3c9057014c0a380b715c21f2454b808d14ce2084411852f1cd20f047bc882b00422f947d98ab31c5e35e2415c46715ce03b467581732036107c4154be58a5e123441088230caa3f1a3e4cf27028d190626c814708f619045488ddb132d190679390a08a47298c1b58aae816f02dc3e48522816f148c26e86410346146429e871b17ba335429180b708ea2a425a9c1371f3d02de3208523028e128c28c84dd0a7a1c74362871b17ba068c23a8aad016e036477c46418a4611d44cb4523a152051c0298dd30a460234275864115c20d2483b8ef308ce2b9a320c1a309b2146429e871b17ba335426c853d0e362f740298147011a13ac3208dd3069241dc6f68ef302ca3c14549473186de18c236ac16f029a065a291d0a90346051c0298dd315b22b5c66b871b17ba148c56c8053028e42a40d18dd315ae335c38d8bdd0e3a1b1485381c501b202de0458f9f026e02da291c4a3211d051e029868900a6051c36a88f90a46426c49584d90a3214f438e8cfb1c2a24a4240877b0efe3a6449146d580a61a2484d81470daa24a428f84d30346014c495853d0e362f74398891721221dec3bf8e288e63426c0a386d51252134c28f892b0a7a1c7c37f80530caa148c2988b531246165439884b30c7e181c1b786790b9618c25a9c1470a46426c36a892909a6147c495853d0e362f740d18385038a036467880e5124d1cc6269851f125614f438d8bdd0346367236ac1470a46014c2eb84270c462d4c240892a828f014c34481468bb3050c24e414782ce426c2ec814721261aec7918a668d77059c71b41478bb2426c0a3902717ca2baa0a3c14700a6426c2918e2b0c62388c24085f586de2aca2ecc14721361aec2ec848114ce2a5c3198d5e8bb31aec029909b0a46051c32a84df02ce14c40d1863b0daa3b3421085d90902208c4108a67028216547a18f370d9e1cc40e0829901ca17d457385b508322fc451246d58d76426c26f81a30daa299c0a090988dab1aec84d81671c4a3c7c81a46bb80a6426c2918147034638ac35d8e2309022a5c3198e591ba11aee0a386bb204e2acc36a8a96a04f12040a34e5f870a2a0235dc0530a46426c0a38481204e1aea715c5cb01921e6235dc1a31c921b3c37f833b0c46137c35d8f430d0a04dc6148daf0bb612e43178ae6828f059c291909b028e38ac81b808f20be425471190931cbe361c71b8a66a12b023c84a8e5f1b0e2f965f28a96a12b2bac7888a94a1272bac78f8a649cbf050c28f816703461c6c38e8bdd0d8a070472f81bca06f426c0a390ab02ce40dc7919026a06f40dc8554e2ba12a2b620a3d09b02ce148c0298147052a36ac09b86231c56180c0648a670e1b0dd4318414782ce14c40d18ad91b0e389478f871b14be2f7431190a719d2172c2df8147211d148e38685229abf137c0a08d5f1c3d38a631d839720d2388c19d8e288a47148c4958ecb88f624923e6ccd301a9148e29184810f9311dc57046bb98460cec2ca8e3d152d148e26f816721361aec3e48ae115b22bac04781430a451f260b3909b1e4611ec56f46bb89be059c02987c915c22b6404786bb14ce050429146bb811e137c0b38d31026e148e70f852303461ae435d8bdd0d8a07040de80d90f991f2684e8053020242bc85887c88f9b02bc84947c982ce3c7c3e687c90346361c38d8bdd03821c7c35e84df0c06062c09f8139009a3b2c03950b18346059c6c3871b17ba070438e86c52166014a857c1671e3e297c71281670c4642bc76f8387151d427626f81a3213a42c45758143213142c60b381a31b0e389438d871d17ba1b140e080d9214e023c85880b7853602bc08c82b90c620dbc05b8aaca163050c81b509da162014c26f81a3213a42c40b381a300a6361c712871b0e3a2f7436281c1214e40d4859c08f01b234c409b829b015e046a858c1671e3e0dac559509d95b2299c84e8d30a15f04dc30150ab82ce068c7248e250d9e2bac35e8ddea137014c344899d21562344857899b214a335c38d8481213538a60bc8e28a1372f744b58167132a289c4c3909b08de266282fc08f0572417a84dccf101b2)))) (q (q (ReplayFast.packedGroup 6 0x3fb629281411fd9176628f85d88bef05642fb50b9806a024c00780cea16f14a422250b58a3e050c0de508b8a5e143a840c137015e1df2830c35d06c606cc62350258cce1a4202dc1e900b516ae2d58424a02f40442858501052a42042cf812b20be03048308150a023142c28083bf018e1112757c5310b963aba6d2c2fd1b493fde0ef81db06593f9e0d8866107320d8a7b8c56b0b993d0629683bb08852d3e1a48883812233fa0c2c1850a791d6e16583890e6e0c343acc2070749040e08181868e2f0e3c0be81d1169e1c7467d8481090e11bc43f875b0eb2220c1ee80f30e2e1a2c74988871be612c25a7cb4f090e210a5a7c4871b0e215245bcb4f116d3ce60ef81dd06cd31560cb822503312f6e24882e296a705c40e548b7916e27525a7c6110c262802461cb8102062d3a1f5cdb907d522de30789d0915718ec265489f8a86422a449c893096119060b786409127183c79c488581de2caa439c1af03952186069853119a521365ed82f520491dbe1798c54845f0bb462d405b856e3bac117805b0d311c060108d3f1fcd1bee29885cb19d112c645b86fb116e1c043b78f9110e612c444f84d91bb621823b7c8ab0ede12c444f884d02d6180c430476f916e1a2c46188ab10c221340a08d870e3e1bfc35e88930ede2212449c37b10c11dbe26f84b1113e05ac0c5806b1c7a163c45b8eeb112512c63b788930962230c1bc88608f9313643e4476f8e0222dc1c482cb06721dbc5a98f4106192d4e45b868b0e020b2c45b833907120d748008e7d036a0e9415b8244918306ac5a948ab91821a3445b4701915622dc430868b06e6230a37dc68d11811b461a08f7089631a2c45b44518d9a1b4437d870109621142687cf8f0d0d315e80890a9039901f60b9807d19fd2ffe06180cb00412f9e1ed86610c760d8c3a88d3e85530aa4609824f04ca098c5f342a985522fcc135825504d22f9e6138c091d7a2e0a154cbe71706096c1378c09184e31ec5db82a9202d2f9e01f8207057a2ffc5168d0f176e0a7c60442a98552081c5ff4bdf9fee12ac6d6843f09c63ad22e8cbd105ea30aa1abc24b0ba100c6135803086a30d441ab8c0a97b3033404f81ca97172e2c17882f305d22f9a5c5cb8b05d60bd462b4b8b97b20bb45ef48fb91f609bc12e8b8aa16713ac6a3802100fa100a741c17301d6072a2cfc08d09d614b41dd82951ef2100c0a78d4701823a0a12cc2590b3d33461808cd0a017004400b80f89eef402c1444dd9825606da356cf77011a13ac04d8fa119fe06540b78dd9018a1ab40b045138a26145428c89a69eef023415d8f77216307640ed834b04593dde7bb808d1cd237647d8817321570d2c6f64dd9811a0aec091497189b239fa3f2c08d1bb112ee0b883930d1607344b884bb21621f943f190aaa1630dcc4b884bb02e20e4c0e6878d0f1e42ae00190a892e31a340b88393039a141c8558975090225b42758e6108de25c2855c39302e20734346850b0d160dcc8558a7ea15f120453750ab8902121c2378a6f112e36cc53c50a9833a066402b80371741429e249848d02c13eee27281551f7542763428c1ca137031c0915099809a00940818072a12b029c1244b9582a235525c6cb951719424e0d886611b6a3a1c1b150918d322cbc0bd81d28e9713943a545f789c617da656c3891e81091e2d7824698b732b41748c5aa11f116c22f83e301e92eae04b80ba972b0984135826917552e365ca826504de2e325cacc5104c62e526b1cd6310f941de2d78242a0bf04ac0ad503781223eda81ac0030699409e16a831f004207ac1184f5981de3d6427e850108ba131c0e5501d868237b2808c17103a13f860808eb7090a2b625edcbe905e62f6a7e5c5a71aa53f2675f8d9720c93b36766830e9f8f067410883a49f83146429e4fbf8026006407a4fad81360d3222bc50b08ad39660d98e589d8b18dc7624435886a40427cdc4eb1f3505de0d681769f3f16c480e4e0189b638027a0c1d91e811c1e28f87068e8b12343a24ea389be3a8a6c5c3db1b1538d671a84449edf106c2d945718ae207de02181f68d730ebc1d5844a89df1ae435e8bdd0e3e13ba724c4191fc136762408d9c8e430d147e046d38e421b4c277cf6f09de39227b3c4db1f7d372e26c8dca9e7b024479e4f5d8aee07a42e84dc78692371a79ec4eb1ece066a79bc4d91c3d3c260f4830a9e0f0cec11b4ef981fa225a774c48f1e113b36783830a9d6f120424388b09cb30b547d64e3783be3f2a717c07d1a0138a620c845e9bab172c33c4dcf9cf200826e5c5131f9137260b381889b8f02446804d5f878e129267bc2951aae36aa5f8c2951b5604dc7ae4be58c1e18fa5a9c3851b8103f60d580fc9057106477141c98832177c2af8d071b9503f606d8ef8816f051c0458147016e3ba4029882b14ce0724575861301fa16544ce8e1519f61cec25641c981fa051c05b8ee91056014c53384e5133a068c7d08a9702da18cc6e8873917ba2d4c1c38e2f03912d4e064870c80a7051c0458053028e02dc6e980fd0a6220ac1a48f9f20ee0534774882110460fa46af8ee902e6067425c846d15ce10646ea490988da2b9a415c48101f91df628c8cf7053503f60a380b71dd220ac5a9808d12122f9407e8a67152e2bac30984d31ca21cec67d8e150ef903f65f28909016e2d4c0a3808d1056) (q (ReplayFast.packedGroup 6 0x316c06e87130e3e1bfc26c87d1071a3a542ad801f08160b842388e511f1237dc7c044718f8a0de43f7446998b60374389871f0dfe13643e886bb1d2a1db4234875d02c611c43b984b10f2a20a43b0475d88e21d72234c7130e3e1bfc251847109b20eac3b987610c6611a4240863f147a1daa234c6070c1e28cc25840dd9d2a1a3441e86bb0f72316c3e881bf0eda156c00d8549002a1ddc07b877101ba1e0c3ef834708d220b441786270eea2f1a3c1c2e70c2240345e04777907a3a841bc87de8d771a343dc8c5b1d2a1f443b687dd0d7611bc3bacbe510791aee35d800d003e05742ad85490c4e026c76f831303d21ddc3c3837b0ee91dde6fe87ec8d773cd47c487770d7620e41bc87d68d7739bc35d87de8eef1e143c181630eed3c960f48b488fdb1fb441b4f05857a40523eec68d1d2a1f441d583ad0fba138c73d82e71e0a000c80a822908053c1627183ab075a10023eec76d08de1f72750c38d0f7d1a5e09c8696964f155c2a48b2698b73a8462d87ac9dd303745e04ea18d1a1e6a74ac68b0d121ee43b680b7104611c43b447cf894620a43e78e15103d102e20587d08f731ee43e848039e760c1c7c247b98f72200c26485570aa20e64750480399ba1ee23e8cc5b0fa2200c34687f28613369c18484a49cf70eac006801f02b6403425447ed8fda3d943d24e6f828639ea3c0c52f0f011c9e66c87271841394e6da84c919b91ee63b68e5308de1ee2729c68d0f6d2c9e7268b271bc538ae2fc8c1a9bf31a344094d01811a34026f1c3ab075e42da6ddc16703463c126c6c3910672358e15b83a48fa31f4462dc46f0ed92d1604884028fa32d1434687d0968b1eb45a2837310792f963078836968b1a2c3e84b278192173a419c4e30a5e0eac006801f1066129251fc3931cdd28f62c78f7c91f713ac7ba48339b4e20c6311815a905f14b47c04829891e0eb42728f748ffb183c40f47d18eda1f443fe48179c561cc23fec46f10451fae79d8f491f091f463cd868906e6209a3cfc351183d07860f088fa8edf1dbc62d476d8eda205a3c0c65b03623ba23b6c76d1065102e20590508edb1e7c38f86bd0dfe1a3441884d90ffa0eac51e882f147e181c30887d114661e0459384e31b1e20a43f584830c6638f43b6858f00060af45154b27875628cc3c087fd0952369c09b8f25031205ac3f5479f8f3e1a343898830947f1a3441884d90ffa155c2a886430c661fac2f09050947b1e7c346883109b2199c3fe855b092a28fc51e814902861f443c083471d9a3f0438f86ff05963c8431987ea947f1a3441884d9026e42ea51ec68d106228ee26c90ba9473149c7c047fd8ffa20ce34588328ffb1ff41b9879e9467139474a4a23a1aa435a50dc17d1f69284e67f84eb1ca51046047841093873fd47bd44d189a216545f24105820a2d1225ac16b031236ec25a496582ae37e2479c60105c1221e34580528f8308b46c682368f7f0af46f147178a623812355c1cb0a1636ca32bc409080a0efc6a3446b8c36195a029c0530d550fc6285844280a711ac479896507e2270c7128053070a288a029c46b07e214ec02943f18c621efc1f88a1b08d623cc38b89648f7f0fc450d888508de28ea1f8c46b11e61f0451f83f10f7e270a3e0c3f11386221c34680b68f7f014c51183831ac50fc6355846b11e60fc4509816b21c50fc644383f10f7e18c2355ca31147d0fc631887c112ca11ac479868d147e361c38d815908d623cc6c3871f0dfe1af41f88a3309c60f0c35584a887e311ac47984db0a6a0b9c1f88003164d0fc60b586331c7a0fc424547c192ca11ac479816b147a28c47918a3e8f7f1f043df86b6910f11ac4798a31147e221c2418a33210228f405a8a38a10311ac4798a31147e05ac7918964947311f451c446b88d6221c5188487147d3a560ab84a888d711ac50d8e951a7228f274aca31147e25940b18a130c6211ac50d84d7857a41fa235c96508d6270c0b68a31147e42ac51984d70c6239fc06c834b1d92420474a50ab88d6270c31884eb011a43a450d816d146228fc855813712ca13644b8877d21d703640578e94a1d30d0477050ab811a18c41a5819488d718c40b8846b215628ca235c1710c620e4c0e880ef147628c42358a3ea1cb3f1c39b405391e6270c51f90e921ca284c51f805312ca38947108387143538861c68e20a1d318c444389c30d1a28fc47984df02ce2594873c0db1cfd4396479816721c73c7c4b24d639c4a2592518c68d0c6126ee1cc8f688eb70ce43ad48818b2a26ea396c72d1ac521fe518888108ea21fa668c5ff19a1438606d88789b47368c6ef50df87220cd286ec4db1c39436e00d801f036e3ba26a8c0411aa143462728da68bf309742fc8bed21a2099460250d9801e03322fcc5b521a9049609285f8a19f433c5bf825d1711435e5f6825d17ed43561358255181d256601d8958a1a7096c1348beca1a3086460450cf84de096c60750cd90ae184443250cb849e2dfa133c24b0ba5097e12580d284a30944133825f1809094660782511835094e5c08b8904a62dfa864cd790041431e0ab8d5483cb05ac0f243a9808e0ea2862cd990a1a38fa861ce77099543061a090bf8c760cd274ac2bd01160462730c4931cc1195e32b8e94a17b050c24d4169809a05a40c350bb8c1e39ea687ccdd073219842648d0f039d) (ReplayFast.packedGroup 6 0x1a9c58d82a11612013c0394b438a86391a598c4cb1472044c28184fb088a045420182bd160e2cc41fa842d15a528e60898b0a942714c422449718a5a38123c7c52b1a291e3629884448ef30e4c7d146b58c4a36b232ec0051d5118a67a580ba8853080419a44078292050449442df800e3a2a0dfc72d066d06460df819106e606440df866105be0de452842df832206fc29286610a1a142432584ff05be1a3452d853509b2101c51f89c703463f0438e8cfb1b0618a452c860f093210a433683b114aa16d422146298cc2143451f89c7034613647e0871d06f6281c362865d0caa142427f8dd7026e1df4057848114a6375c09b86ad1116381c52a8dab077618a42b9844a8863335452044078cc20b7c0c8868d14b606fc28688f71b0e1c7438f8cfb1be6296420389c707263ca4330850d09fe07946cc8a40880f198416f81bf03221a3452d88f71b0e1c7467d8df314b21c7c35e865d0caa13fc33e84071ab604dc79b440782ce25c406c8d870e362f7433085090972118c6dd8a5685bf06441bc81bf8cc210c44b4819105be06fc4678407132212044c48377090e255c356885a8cbf136430890851ca110c621882df037e232c3c7878d0cba197c00186b512da16640488a128d6b101c24089748cf728e483244078d1a0b7e16f896a837f06fc203896b0d1a25d2218c36d0321101e0df81910cc2101c1b68990880f1a3416fc1910cc20db44c34145828a266a0dfc1910cc206fc4c3836d12d506fe0c8866105be25a40df88c1127d06fe737819105be19844b48967058606fc49f42c3835642320dfc2df12ce18cc0b58183037e197432a850d09fe0e4c16181cd0c0e12f46ad81371bfd0b7e0c88611037e145c32e86550cc213fc1b690651fae1c7c09b86ff1ab6138c39e89888587143427f81cd1eb612f403641bf8caa18ac0c881bf12e6183c0018c2a837f0644330836d214a263a0c8c1bf0caa0b0c4cf833f1d8a19540df819111ae0b0c31d867f133e1974330850909fe1a344d990a5136212044d282df08f626a216fc295077636ac65e86290ada15cc1988e0b097a05e46ad815b0a821cac2258407135226942ca84308587195476281bf0cc2197416f8993130a0b0c33f8381183d180e7a88950832319fc0df86550a1a267c51f89510cc2264c762865d0a0a13fc33d868d136613641b480530c0614e44c982df130a05b41c182c30ef218cc66d8b43136232ac37584e51bae06446d886b48c070d046b141bf837e180c0b8850d1abd180e32a8edf1d8a3b443014ef1868635ba768c6550cc21a347684edf9d8a19543308edf1df115be2b7856d1b4d3b7e0df8ec50cba195433084ff1dbe19fc778863b02ea0d041988cbd1bae13647e0871d19f60dac70a8ace9de31954330836b151a0e1c32a866103460dac54684d91ce22f7438d8fc09dbf195476286038cc23ba20dfcef1037e3b7c76286550cc2050430181671df30dac4f64ef1837e3b1476f81410caa1984778868d15a2425c5014ef1837e3b1476f81410caa198455a909713f106fe76286550cc206fc774c36b156906fe7628edf1dd2195433083930d1a06fc5684ee98caa1984286836b1b0e1c7c35e90dd1b322a3276fcec50caa19841b589209da30dac56841bf8caa19842868d9915520b0c1c081be9d8b195433f850d1d8a27543308a5d0cba197c6cc81cf149e0b7c84a83810f3d3b1632a8ec514d21954537868d090229fa762c65514d21a3432a8a6912ee198452e8a7f0e261c6c5ee8ef90caa198452e87130e362f7475f8a4f1d2a289c4824e9582ea4072737c50d1b3138d603a81969c2319543484dd789ca356a6cbce350ba5357e33f81cc97b7124c5ed419b867a066a69ac3130cea3c0a58ac5a10ae619d42e7402b805a00ac58a4c5b891a12fc25b909f209e00ec2044c21891a124c0ae4c11898612dc0ce4c0386de014a5fdc03b213d123e2bf848e941f183c507448f8922123c2b58ef097cb16842f04bc7806e28ca5e0c503091a13ec76883ce949b12dc28742bf84960afa0fac1f5061928f600a801b01e928e66cb80fc8edf12fc22a850e86b7004400b80f4845f08bc3b7435986b60d62086c025021a01ca519c12d02b928be2a285430a1210642f08dee905f06c4517482d85661da23f6c39921251e0e28e878283ab00cc0ea47df899e39ba3eec4df18411f5e0ba90c08acb135485e42598aca09623e8c2771a69049617781248cc716846d445d989aa1762018c2f100611086331842088af140c22b40ad815a41120a5c539029507262ee81c88f8b14c481047b982d63f8a3c3cfa120f11e1627e90468f07134c708477789be375a3bac4db1f791dc60da8fd0884318dc210476d82e22c94209476b806a28b22b4c6631d8907562b48f4f03a91d762968d5e8bd70774003801b014e0a722f3ca4d0eba179c2f58c388ebb306c2f18c188e331c64601829117f51c6614b828b18211aee4fc860f13e911c62eb85291c1e3cb2205c38b01de3da216ec161004205cc38c41bf9eb60b7460f40dd9d2a037482a8e9501ba209c3dc8c5b01ba06fc41183ab0efe11c479d8f85026e181c2058fe90fd111c63bf881f0c1e37f20dfc0dd10461db43dc8e9501ba06fc2ad801b0a92005451c8627016e03dc413881f0ed2183c774446985963cfc12240dd8fa20e3423487bf0d76))) (q (q (ReplayFast.packedGroup 6 0x3646788aa282970cbc2f589b109b6416c0a5894d07161efc0c4c4870961052e38f86bd0e362f743d0816b09b60b9c319818909160e1c0a545eb92220e2c0d886611fce026484888e31ca617ac68c4a3582d618cc7e14a0f8552014a488c32f1b0e1c6c5ee8e55071a361c38f86ff0cc238f42c7809b00b60aa44df48ef9caa2802197c91d12522444197838b0362234c49c866101324244471837b11dd238e04d82b703d2016c5a48bc704590cbe46989390a76238c0d18f35065d27f61e689fd12e626c432f898093fb27f41e68a0f154e3fb45254a0f9b0e1c7c35e90dd14fa29946c3871f0d7a437452c86ff071a19847d68f651c7a122c2c7806b1e2227440d89091046a0adc1bd8a0e93fb0f3448089390cbe24421e6c5130d16266c4948a95156214c440d881f13fa0e647f38f650c0e33a437d85c50b7e1ccc3f683cd098638324fecd870e362f7472a89f4934f196c1c581b106c60d8438181cf074a311c63d867892672b3c4c7891d1fda2962289cafd14e22b7c3458aff134e0dec51a85131b1a2a7a289c51313fa2b7c4998ac3199f0e1c0164afd95be1a2c57f8379134d24ce499868b15bd144e56f851315861a2c499caff06e6269a289c5131ada24ca289c9a70362333c57e8adf0d162bfc7f68a711cfa2a7c6678afd09b6144c38f86ff0d7a38f4245858f00d60d1477582a91469333e3468ade8f7302343dc4b93999e09ac1378b92999f2ec41348c5e99570a241408e5d201d31e6056835898eb396c5c6456f871e104a05ec52709c23b1c2b780bc98b713848028e5d0179312e2748171032d30de2948e04941f1844507440783be07645c54145880e05144684c3594a229a41b9896a8a27144c29e4c339cf2106460a418589b60612618c50106c930be24685410f9930b61a58ec898430d140dc4c1f84aa31e260ac005001e0352607c65b06c9301e603825504c23012603cbef049e2fb222dc3ad075e116c06e4bf585a234da288c4df0a212f665ec8c7504c2310a5ecc255049e312a5e9c4ed0e592f060d181671b4642d200cc0191d4d002600b800901a92e16246908a85b3157431b802105b2181259bcff7110a2cbe06e84128ac315846ec424d8bf22cb41268c1a965b17e4607424d849a2fda584c0350ed62f624dcc133036d1f0e00481331a99158600387c2887700dc0ad42f58af63bda175c4c309820cc20f3c003046d075661c83f3186d01562a18e88805b0e340ea8bf5005a30c402a868b03ce30d43358053056e07a40f583a500060d2c17a82ed17a634ec60f41e7871a079c1c681d517ea2cb4345866105ce3fe4803835d1bee0d8460f8c23048606cc175834b03d6056c5e941d5871a10ec15b83a500060bcc0ea8c3488770e340168c3100aa1a2c029866b186a07540f3c0031845075661182e905e20cfc60f8bd3025a353a016c68b071a198401681d517ea09dc13d835d06c60e9417b8ff9186a07ac001834b05ea417c5e941d5871a1a2c58483a500060bcc61a82e705d202242ff8c1e805b01541c68b2d0d16198402985d3084e2cdc5fa81d50b4e3af412185cf1b5226e45c2843b0ac230bc61a802d0c2230b40f383f31e9d07561c68b3717ea1a2c02a85d3084e302c59785a10cc6173c6178575185a0fcc0ea4b2f871a19848288c3305420a9c6008b2f17712cde1c6868b0aee1f442e78c0b0b4230cc15082911802081c60a40558d160e3459b8c3117821f445e0838d166e30c41258b2d1816015412d8b8480ab0e34330803f03721efc02a8edc97830e345fa8bc104aa302a5e0c38d17ea2cdc6188ebd04d22e1259bc38d166e09ac5fa4b37871a17e4125826f170a028412285451dee1efc78e47d787221f5a0ccc19902de3e72598cd8f02ea43924e6c01713992c4e5f982f117a11e7e2988dd486a31e7c1a88353180d2c261d18c22960f05cc7174a398b96111a51bc2f51ca120be0a4849c8fab33ec2ec47b989d63612353c2bd074918a62858501018e03bc222803b0235158e20c8442891f0d2c3ea819488971af43dc81370fb9094e0af8a330619090e1228efd048606d4287425184a2094a217c42f07020e1c4f1442f9cbe27621e6c2430ee20912136c5c50895095e297902e821b184c38a40bd9f0a1a546aa4099873220ba027c0a701f100ae10d804e8047132c51c8b310996044c08a8023005601145e084091842089c0ce402b891a0454015804f9a3e0874204402b89f6044c281844918f62c7c2138101009e084c015809916662c6412b86290177158c667404f822a2c1c01584fb0226140c2248c7b163e0264213810104da04345e083e91636013c08080bd017504360158c7b163e0264213800b091e2c6c02780bd16660fdc05dc0bb0d4a0432011cb310996044c08a8cab0016008c2178b3518f6316c58f8213091e09b658d82a1166d008e2658b31091a3b0401180bd9632095c1368b1f18f62cd2011c113022a32ac022802302020f3435880bd03762c4a1e6ca37022604546558023091a040436b86a7160e2c241e685450572354a584c48d1d8210241098b1b16122c62655c48d1d3e2f0251bc101022a044c51b4b09809e01cc66783e90ac20f3251bcb1f091a3b041d884fb0a7e2c241438a37146a257428984cf0a7a1c740dd8d2496130264246909f209e316c005802307d2084c24780bb0d62) (ReplayFast.packedGroup 6 0x121456b84e70362207c40d852908e62b9441583dd039104967ac8cdd15ca12f46df84670a2502c602181cf082e0d3c54a8633125205ac26f8aed103a20644fa81a3070e39547a186cd0d9e04fc09c86ff0d7a1ba46e88cd91c7a122c18c831515ae1834304858f0b2201ac0fd81251f6e1b8c3728ae50d521a6c34f80e500e61054058823b0d39174641583dd1dda28920e7c04320aa073a0e4ceed0391107e25e8dbe839f105c0218aeb083e12c42ce8043039e12c220fc0b70ffd105e02182399562010c11c42eb80861a420e7ce0f090a2b5a0c5c41f0b65010e02181cf0a261a3423d89ae812b18dc19840438d16010c0e78513012a11f42584095812a0bac7c88ea10f42105c17580950316010a20bc09505d6010c75085d080871a2c02143ef81221f020cec3ef050505ce0b9819c80870bac04a80431f221a3438789fe80870254175868d0946010a04ac1cf0a260254346847b15990256345841701290206040834720e917be0f48786812b1a2c0e78513012a11fc258459d88fe144a04ac0950f461a3456640958d1a17bc04a859c8bdf0dbc1b9805306d60aec83f8a7c85d71a3417587a3135d0bae34581cf0bde14cc175838b03623da40e684c30cc23e3c72944698a12142c1b042eb839e1b544ff82eb154a026c582893706f2194c53d42eb839e14cc2f78b05106e20d41bc8a7b06720e2416582eb1b3618ec8288e211be21dc42d6872308d232b47e9830b0e6b00f479845ef8f4617bc39a46178576185a3d1c1cf0dab11ec28945ef839e144c23d8acd06e626ba0e7c68d0d16109c0a585ef159a26bc0e786d514f60de45824043808629ea36acf9113fe1b54387cccf15491b561a383891661073e213814b0bde2b3438781cf1b12109c0a586d51f5a14c44d341cf8bde109c0a58acd0e1e36241c581b1039e371434586610132394c3f6835f11c51c3e213814b135e1c3c53d83790e6b1a2c582470f8bde109c0a58acd13fe00b41c383cd15491b5658289af06f229ea329c3870312395230bc38f06720e922f7c68d0d16109c0a589af0b3b0dcc582418988961b3a0a5c5130296009c4cd85ef0312121c25887a30f4a0db44b98481134211bc275808d0fca26ac36a81531da633c20c4c99b11a616740c48981129a0b0c2f7c68b136116764cd87a30f4a121c25886b7090211bc4d089ab20221de20c4c99b0d1626c40c484b106e20db44b08973057641fa0c4c189129a1a2c33d89b083131e8c3d281890d6e3664442901115e9009e013814b0e62052c0138513031208e4818846f15c9164e27f85090889009e0a580270d16105e1628393056e026c1d24027804e12c40a587130e362f74345837301fa2802013c14b0d16009c162c36f04db0dcc0294027804e052c1368391068241f2136c68b012b1c4c38d8bdd06e60252085c10b182502565538ebf1401009e289814b004e14ec348836b14ca205c0c44027804e052c289868b0bde361c38d8bdd144e09b404a83730c760e440be833921be3824345853b1072296204ac68b012909b61b98a0084730dcc576409586e60dac53e40278296200454a826d05ce24a46c3816b0e361c7c37386ff0d7a206440e83811eca18cc71e848b0fba0c5418c85930b22009c09c82c503f602541b98616812b069428c834f0a6a1cd438786930b3a08e43298095082e092458e84f8900320043458373154d20062f78d870e362f7438f83810d1620041c988ef0136112a477cfad184520061b988ee8bdf1a2c1b9893884db0dac532414b829609b44c7899b03121a2c1c687bf136225cc24089a106ee1ab44b0426d84da052c2f785128e1b05c46b590c88bdf17bc4f48487090211bc2588abb1b9a2b1a2f7cab11bba2a240c48e95142d09b60a585ef04da1c323ffcd8913e91c366b689f484db17bc0a585130ffe14ec251869114ca1c345328531072e1bec1a18d6f05aa0b5c5af862d145e15e413686db16251ffe6ee8a948bdf17bc0a547a194020de44e845ef8bde0d041c48b310bde1a2c0c485d19d2a27f4021c62b06820e2477385d11ade010c77a45ef83163e443458a01071a277432f89d10bde0dec4df45ef868e358a0c5cddd0d162a9c1c6818b03120d1c1d282bb0f41062e55383791495052e0a587ff131e266c6c4868b1362234c26d894d20b6059c38f86ff0d7a0f344d883890f4a18ac4b9861106ee12b40c589610b1e01ac04d82b7046e17bc0f587d117cd1ffe3ff8ab1029636243ff88011201247619d87369003136c4fa81671cfe02dc06d84b08fff052c29d85130d1624743ff88011266287c0be863b21be29660c4863b02fa1adc4428d992022141c5e94a1f923a240428989e91b0e1c6c5ee816709b639fc06c8dbb158e33c450bc481157524ce19c8932923b052c6c4814b079a2404289868b12391a5e09f8696923b361c38d8bdd123a274474080d91b7629dc67889fd890229aa48ecd87123a050438f86bd1e6d24761bc8a00922306846ca49019252052c345891d12720de448083cd9b1a38820a5c513079a27f40a590548bd7030471c432f846a38c4118414b865e052c567898f1512361c38f86bd0dfe38f4245858f00d63bac1bd8a1e82970cbc0a584db154e416c38d8bdd13020e3433085eb13ba06c404c909111c61e861bd8a168bd717ac2408a9a8bd7136c0b38e7f1b76)) (q (ReplayFast.packedGroup 6 0x1894390815902a2312c682809d05011a761a282b70d161a741b98aff11411a761a7839303d20d1415b868b0c7605f47fb833106e610a416787731a4a15147bd869d08f622fa692c55f1a1f36e46f785ad0b420a0a679c37311412bfe6c384db0c663d943aac60714551d4e1c9868b0f7e0b14579887b06f622ba30bcd0f0726185c692834503d21efc3aa87531092211c26c871303623f9c330809919e618cc38f823f047a016c16986ff0b32163c31f8607062600dc57f4d2587261a2c3df8d1d86e6214230bcd0f0d16182430b885106e62122687c3931a1e1efc57988489a1f0e4c34587bf1a1d2bce7298af31fcd34461c987be9a1f21441b8884294571c7c37f8e3d0b1e28aa619c4951e552b0e6198ac293eb010c4fa4a71887e29c216ec2dd02b50f262a183c898b7149c62d470d9eb61c323e1c0170f8506666ba8198882b124c20a47ff97b61ffa16cc55b05b107ce0f98313007a0a024c0c48d08d62602679c38b03d20adc3e08baf02f63832671c4870e55336e1bd89148c53106473c8e05035e06b43148020995b32b42408aaa998304dc69880b0995b11bc23d8aaf1b9a2ab2611c47b184531f620c8e651cf217aa63dc9510286239262bc17118ad2c260b88b091d3a065259bc38f067a020459b4c79878e111a611c9251846248a1b3c1df03ba0d9c3f84c4b83ba3c6c6824c23890e212c2378dcd124d2f9e6b5802097a716e463e4937867a18ec1cd89370ea21c32247c175072235ac2474bc7826e055c7bf80428f47056427187a296a333544834b4781de07ec26381d09683289c5624b3193c213c44fd4b2f853239fa58ec48113c92c162d08dee8e57120445241ab8c663a6a049c1ab130d0166270872b0126016402e8d1095ff3aac07b4afd856a02cc5c04afb8bd6111a57bc0b711c12bd60d189e28c9f1514327410b96a2042c5c149fd891a27f2579ce871ed125ce6b3897295e3395c2f048c38c66398a36cc0b1118502ee01483f70db202ea576c47b11652b7e0b384db1cfd2b3e32c860519bd29ae5788a6a9593169c5648710959b003c6794ac98cb6090a2fdc5fb1fa92b1e20284ec9587001486c4abb84960912553c0a104ea3c72552c24b01990fc628083f0954713fc6974a9f8a023b5a54dd0c31ab1292e20c8d12815b02b463c8a4a952b287c4cf40f79cee074a02fc0f700be34b2039c02500e52a26307804280bf017c07b4a7d87d20f4253dc5ad04e309c478640b9805202e405d4a7780c2013a45ec48708f6120445e4a718aea3ad22d7c5af212929ae5798af708ee2bea06fc0df01b6039445a40df90de037c4f94a598b4e3e7c525c0d7049128be6b0850e943f183c4614a1b9f3e34ca50bc5470aaa173a500c0b713c527fe05b89f88d1f1a3c15f49fd9cba1e1a4f4c38f0749274612589d093bb081c0f041818832060470245bb8b7216ec57149d1971a310472e8d1c815302a45c249bf86820aec4d842ef85de0c52469c48d11a526c61c483a48e07370c38184bd064201b24d7c4e11b7d26ae20c8f4088b7341c22d46e5800a07ac37249a781f205da4d0c6a10e8613c24cdc12900d918de31b82d71681263e2728f81215110a631e842893030f042718e67120125ce3918fde92c339146cc494d8c0e188c3ef80b084a707a4129474b8c0e183c3a580b092730d0c6fd4937829a0b346de4933964a428a3a2c0d30a5a1d12494cdaf1a411fb64dd8cdd09921fb246ec65f11b9220e4418a5284a7094c65f4153829a054a485cec30805240632c881888b73cbc1b141078a16041a1dcc45b07711dae31d90de86cf19841b340bb805202ea088c1110ed523be17f8ff88acb147c2b248c38086266a1f6c3ed204d1c9e26f872680b70d1402d469f8d3e338a3c2c39717cd0aa612582a8820f140c3c24105968e230c083810491c7351c20448d399a6419a0cdc1750335070e1dd81c290fb06c4687475d82b21d7241cc14f1cb120de293848d083230dc73c81b30bd6420c69f48358abe187c1e290d0903b05c46c88e349033337c1eb48178572421a400d00b19c91ffe6b085a88f4b00f425447a3878612a23d0c04708091e1e69385ce8e5f12f40e5415382e236447ac80dd02a51c3e1a4808b1d711c1629b8eda82a701d4010815318951aa6354830c83eb18840fa46e581061f02371c1490286211236ac1e91e7e1aa6752830a8d3f076c0ec822c879314c467083c90885052e0ba833d0c763ea41cd81d101de03740a545ef89d20d242f7469d8b92330234dc61b1bc1194e0be839b0c76144c17c83368c1b14a4732460982fa41a22e8c0ef165d167606e8a1b1b6613b22c8c51f1bbe1c142b245138c760e6c7b9441f8c760e6c20bce110d0d0d9e1cc81b106cd1056008816f10f90bae2a782ea8653289407d42598e5e096218cd089157a42242368ac885d715542f0423b99e2242a11cc0ef1c5107ee0778cee839f12dc61b41c9873607420a5cfa10972412c1a1808b02ea36446bc814d08263f740108329027303ac03440b1827202c4021814b13ea35b411c414b808602c417580b70962073c54a8e5508fe1b3c28986ff0dd205b41c38633016e12c4274881f1036121418a8ad7058211cc57285d1206e41cc31a40b1816204e6344804315d611ec0a54125883e3372058c0430d22010c20b80b1024a12c42ce81250962) (ReplayFast.packedGroup 6 0xe921d4c585149d079e0248191030a1a2c0738e3f0c2a185c15b863903ce36542558501035e417c6ab8e6b19ce0ea414044ab856e1a2c6ca81ad1a3614040d68d61215a270c17141e78092039c0c2868b0c2a185c15b86390a5a12ac6ab812d197a056c6d585470a9e0ea401b859b03cd12ae02480e7030a1a2c30a80490a5a064471f86390ffe0e4c0be863b1c12039c32985e103a606b40d78d1b0955194e2a785df10020b8a31cc0031d6112ae29684ab07560f1c01080030ea1185e30b805306e6281a30bc37b06de29722d5c5ab112d1856021815f02861f7c78a889314ba0dbc0298003056e0acc5f045ab86e6222a2cec8af0adf0dac44b4185890e061219bc38b15e5074e2468970839b20044794185830a012434580e710a2211432f8846830b36240c2868b039a0de449041cd86d60612073c1d3039a039c19b814107870dac78f8f6302ca33745404337839a0cdc1cc83c301de383426381fb1d950f0e0e6856e81cf0734024819102fa0e6c31d8e3f1c120f0c0d88db701ce03bc06e859d20aa2e142d58e991b3916760e681d3078636dc077856f1b0e1c7467d81411b9602c22b7c46f124d0f0e0e981cd06d632b219bc1d3039a0cbe1b5891683a701240e688f91b0e1c7c37f86bd03a6290c2458e3d1d7601ac2c78a650d5e11bc2718d8514c5074e0e6804902fa0e6c2378a6301de074c2858db30902297a0e6c1cd0ade0cdc34582cf065e337219bc0490ade0e4c0e68f5b0d16064429d8d870e3e1bfc35e83370362394c66e840b1e7212f40b284c301ba1adc2ce86390c2a1c9c1e18a6a8c2b291c2328a488b3b3c8c0214337809215bc1c981cd0d160cdc3bc80ef0a02142c0e88db3097a361c38f86ff0b3a293c2788a6e8b3b361c38e8cfb0e3e37cc02181e50b090cde024868b08de0cda2c2c373148115be02483930d1614ec31d8d991bd243146c488850ade16141b58379159611945624585866e119452a837314e90cde53c837314ad07360e683370816161219bc68b066e073423d859c839b185419b804907263d6c3458b47039a06c47298cdd097a130c30b86398a5a16a4578806c839b0e4c5a380dd0c2a0cdc0248f5b0d16185c31c8dab052a0eec271902902b600dc2019017098e073231cc6390902246231cc3370d1612041b6892e8c2f010c0af862b1f5a05246198be88c2b0e4c29d863b1b3237a486288850ade16122cec91b06da24d22c2c47b08de24c22b7c88501ba05f4704856f165603ac28585071eb617ac8088d290996420c276433780920614205846f11fd0616024868b03090cbe0b28f1e862f146429d80431e6a30cc41742cf9b0e1c7c35e84db1c3a0dac7f68a8c830b23dc083c373120903e65408373153101263a9861700921fb41678615129a1bec08380b1028606147b180f8830b012416787530fda253437d81070162094c0c241078d360e640d8865b1d9e1e0408342539b0e1c7c35e8eba830b0b3c3a980490fda06c432d8399129a1bec7f3823f047a0264168861521221a6c30b81851521041e5c28819020e18e42ef8db4830b1fa4767847505720a4c5478599065d03e6129889a80931d4c30b804901f2245c5408d8702d618cc7b2871b0e3e3d8c79186070dce1bfc35e8137016238f4245858f00d60614160831703f207a411884f105722aac45180b508fa2ab20c2c1e9062103e602487530c2e06943f68d870e3e1af4167865501f206143ee8ebb1eca04dc05886071a621e7c45e41858caa226c0c280b10c461e7c129c47d152106166c3871f0d7a1c7436287df0286181c703879f0ebd03e616786550fda361c38f86bd0dfe1c6c37381a500921d4c30b80f90162188c297879f030a05ac3ee86331c7a122c09b858f00d642b418882c1057228a411841858ea60b3c30b8049034a1fb407c80b10c4619543cf847b152103e632a8d870e3e1af438e8cfb0d8a1f7c2b290b51d76181c3cf842d152101260248617059e0e6c31d86550d0e245c07c87f10fe611ac0be8753030a0cec0f48429197e094c66f803d000e40e207cc6070c461f7c5584049873605f431d8e09059e195434381a508d61d4c30b853b0fda361c4a6871d0f3e1b1467d8185016201240a18565076237a46cc81d11ad619e428385c7066e337c512857f0b0a03e42658057158d0cde4098e070ed1061616787530caa1e7c1cd863b0d0e05f4704846b0c2e0f5c2e38185130228946ce418590664282024c7ed1b0e1c7467d86c5059e25341cd817d0c76382432a8687034a11ac3a985190a7602c40a190b50aca02bc1d8859d0092337c72281cc80930e6c0be863b1c12161c2c285130ca60cdc17b82cd030a01ac024813917cd16761d7859c913b121c42547ed8c2e120461147c5a0ee1f6471f47538fda1d4a3afcebb15211d4e16786170c621d4c3af836f1b0e1c7c35e848115022aac3b0cebb19821f723afc2cf0ea6253432a86170c6205f419d863b0a263ea4100836f0fe61f1423d8aac8ea7185c3a9472186f61c823a9c63106de245a390c36f15690b3e30b9054812b0b3c04a469d87260adc5794617890e1d4c30b8d870e3a33ec1c98d11056e0d1434e872115fe1d7c3b088991fce198404c823f00b60b4c2cc848111391c861c981e9068a0adc345863b02fa18247fb83310ea210a43b288af059a0b3c6f98d250162))))) (q (q (q (ReplayFast.packedGroup 6 0xedc44c86330e5618fc2c78f3c876f010c0178107030a0d544578a3b026e35d42758ce286ab010c66b871b17ba068c26b82af19aa2a32157ca3b039b04dc6164185809221b4345808100921ecc3d883470a3214ec4f6860f030a275c319848113ca02343f284eb00fa37b409b814d0042131c3228d670b1e0aba0c2ce951639041e3458107008600bc66b871d19f60b9c0c281cd1be621220e6c355068a010c173818519ae1c7c37f871d19f60dec0e68df3120e28ec31981e9026e13445a48919011e3baa1aac04305ce0d540c2ccd70e3e20144048921024f061409343558672010c66b871d19f60dec0e682bb19ae1c7467d837b039a28ec09b81e91dfe34d47fe41cd9be623aa083c043005e012446f814314761a2c4f6402f8d16010c0e6802f020e0dac2d5835519ae1c6c5ee8ebf06d60dcc52743559d2a0dcc8574107839a0d52017c1cd00860d54345836b005e041a1aac3730d160b1602481d786d627520e6c68b058a010c66b871b17ba3afc0e681d719e607341a3839106e60dbc6b1805283af010c66b871b17ba3afc0eb837306de014c356848115390b1634581cd00920b141b98874858b01241b98c030d5a07ce24089fa83af41fc15d82c4839b010c0f981cd0d1600bc68e41cd8d1607cc0218cd70e362f7475f802f03ae0732017ccd70e3e1c7467d86c50e362f740d284890a3214d43ef8e251d0242d42b2835506de00bc2b384f908562eac35886f7030a0eda0ebc1f30086335c38d833917ba3afc0eb907d058907ce02481f306e61a2c43a41f38d16010c02481f306e631ec4728f6313c107ce0d280430092146419c837318f623943ef8d87058a181c38e82bb03d21b14189830d037a04b40ae80af000e3ddc0f941d786fe0e4471281cd86e62452093ccd70e3e1af438e8cfb0d8a1c6c5ee81a3099e050c3ef81671d0242d42b287dd024d06162ca8d22824f182c0c38169012e426401786a30d821a4c0eb81268297272c0d589da80eb0c0417d8b06809301246b68075008a052c24388a2829701d40228cac821f05c45a74075890e01d4087804506d6223203ac075008a01240b88185029602c423d846f102a167c56e414b821e01d40a5804902e20614022846f14c606ac549414b9e4e012203ac0451d6e011402481711b22022c03a80b1164a39a46ce90a109021064407880d1b9d01d60878495008a01246ce90a1090203bc20c845f03f6203c40684b900e9043e0e6804909b206940228519021e374c058814b026e1c4c38a871d0e62181c3628cfb037a126c05783b11d5e0cba0a5c049029605c46e3432f890e2bb20e6c049029613ac387414b808a3adc02483490116052c0878171065e0ae40f481cc865f011439843198d0a2d1a0e8c1df1c5906760ce828880eb05c46c88d29039606b403a881d0db6046a0c2c0ef0d55043e82a8045891e01140248f91065e043c0c2804303a2121c3b141d182e228fc280868b072607441a5898e855f102418c418583560f0a087c48f00921a2c7c88171021e1f1c1a389650309043e247804902e20e4c0e88a3f0a021a2c0228f91021e290452e90650c661c7c37f834b131e220c2688042821f0cbc247804902e20e4c0e880d9147e06b434580451f220d1c4b280430976315c275810f090e22ba087c347074a0abc395906514761c9409b81bb0d66043c0ca44bb8ab6202c1728a3b026e3b321e1c48711310cbe247804902e20e4c0e8868b1f2203bc06e84bb07860cbc0d580430eda11bc3fd432f9f221f1c19743c3868e0f0a197c17103a203bc7c8832f08de295a25dc04902e20e4c0e880ef091e01147c8846f150d123e02481710726074425d8347091d12ee02484bb072601141d282b7072605c40e88a3f035e06b43458f911612379c1a882e5142e433c13644bb809205c41c981d10d160f0c247c36b09750f0e0b88965030a0cbe0b881d101021742167c71917f9079e002801105b907363e08baf046e160c1168203039640cc722418583be152c0ec855d0c4e0c32073c54f00aa23f2022c48700921b446ca850d1c7e0d041c781710852039c7fb8d9303a21a2c4c78f270fae01842858d6b1eb63e440c282e31a36156c16c848f0db6011422288bc830b01243688d950a1a38fc1a0838f02e210a4073868b1fee3e4449b877306e61d92073c171071e07446ca8f91166e358437a4049839a039c0a0818500920f0a073c18501ce2272024c0490322073407381851b120cbc0a08d8706d61c7c45186ff0d7a3fb4751847d06ea2ad43038aad0f3e18c20e6c049030a039c243888c830b06142c2804901ce06440f381b107261a2c26d8d870e3e1af470e82cf0b3a18548528043013207340e9847d154118562c28fed030916767f688a08b0b01241c981851b0e0b3c81a871f0d7a1bfc0f381b10d1606442c28615149d16160c2804901ce06440f38d87059e161438e8cfb1be6010c2ce871f0d7a0e4c81a86ff03621856848869d146916760d88393013207340e9847f148d161602481851b0e0b3c38f86ff0d16039c4448cd9112613c444780b508f62242167cd8903cf0124345818501ce361c38e86c503ce0504167836b0b0a16747f68ac51222381a2ced0a50086361c38f86bd02820dac37f8fed1d46181c6d58485157d16167f6859c83cf012434581e7206a185c15b84ab8726) (q (ReplayFast.packedGroup 6 0x12046e389fa820f012409f802503e627840b282c511ca0d141b78aff056e014a012c13f02ca07cc01287130e362f7475f8106804b00940b4825303e6059409f87130e362f7475f8aa108fe2282129c02f0417055c61641f382ca04fc0f982c5027e05941b78d8d00a507ce017813f02ca05a427281f31f420dac243889683e7082c0b4c47b0e261c6c5ee813f004a2d0449a4165827e009423d8ac4827f0dcc024813f004a11ec4f3413f86e6009409f847b02d104fe1b982a304a60d1c017815703e6419438d8bdd06f604fc156847d02c90ab61bd847d10f505960f48f9d02de371c395413f868e00bc0ab87e512ca0594476837f1f0e0aec09f41f384a6009426c90650e362f741db81f28547094c105ce4b005d025e0ab84e5033605d41a3848d10520e443eb809504160b1c1898625012d094e1b9802504a611ec389871b17ba3954542425388f6094a14dc5450a9a343a14cc3dd1d2625ca129c02520ca1c6c5ee891b09b6059c73f80d90ff20ce41c88ff70c7600bc6dd80db158212044538ab719d625cc27e85f683e7121c453416986f2295209fc4811439025e1a38e37072218ec7ba87d703361ca42c583eb07cd0096243802480e7136c0b390e6804b00bc0128097027e22bc403859f00e504fe0b48097004a00bc09f81f306f2222a0f9c157052a338a09fc13f03e60de426c8fc10e362f740d1843083e734e40174169812e0094024886d009200bc3d8859f1639025e017802509b2025c7e083730e362f7475f81691142392c2b7416989b23f0438d8bdd1d7e00bc2728373027e3e84083413f89b23f0438d8bdd076d025e017802500920dcc43a87bb0b3e07ca012c02f062e1c4c38f86ff091e00944908097151a02d42788abe812f059c78f8a5d0e2638941bf871f0d7a13640178339055e01ce2408abe804b123c18b87130e3e1bfc01783ef1fda009444580730752025c278825280e70644389871b17ba3a0406c8e2506fe37bc039848104a501ce6d58cf120ad00961f7848f062e1c4c38f86ff005e00940398899016a13c44524073812e120403940978e261c6c5ee8e8101b2059c38f86bd0e3a1b1426c802f052a04dc14d8187015e01ac15e811c80e73fb45418003057a2bfa012c48f07de0c5c389871b17ba00943958e8101b233c46dd88a8804b0ce4712837f02ce1c4c38f86bd09b200bc24082af0e261c6c5ee8e8102ce389438f86bd0e3a1b1426c802f0a5a109c24680970536061c0b4837b004a01cc3528baa812f025c1bd8a1d01920aec7408dbb055a0a8c14c8ab9175a2e64732867d14b1025e7408097015e04fc3fb87f501b2109c6dd80e315721a5c20c8e651c521ac42d08d9704962eaa1f7c48f062e21241f7837911ed0fbe0d187130e362f745a8802f07220ce424083ef1231123e02483170e261c7c37f802f11be21b44f6848f13ae02d427889e4891f01247f689c7005e0e4419c83ef00922c7218bc4d9062e3f0438d8bdd144e123a157c4e3052a0eec6d58137055d123e1b9831710a2123c1b58904891f13647e0871b17ba3afc48a8391005e0ce41f78481125d0c5e017804906e6239416288750e261c7c37f831713c202d45984317805e0e4419c831707df138c14a83bb1b560c047058d72862f01240f942af830e0c04035874684a7294c1bc8abe839b0d1c0f482b7160e0fba0c2c63309a1052e800862716be3f3a017c487005d040e38f86bd0e3a1b1438d8bdd0346050c0b38e81020642d2093c2b7202900be345802f030a010c4498d7d008606140178893099e225c832871f0dfe049c7288888824f010c0c2802f1126225c3158127147604dc8268481111d049e0af86e317ad00be02181630d1600bc021814b19ae1c6c5ee81a3030a094c0e6868b005e010c0a58cd70e362f740d18185024e094e38a8cd516f5049e01780430296335c38d8bdd034606140a18cd511e900be345812706823c1401741278086052c66b871d19f6049c7af8316824f010c0a58cd70e3e1c7467d8185005e0d3c267851904a61c5424d83a70c1e24143f0812684a70614017862b0712010c0a58cd70e3e1bfc2678143120a183c1bd88e70576000c2578c97165e32da0a5c68b0086052c0c2848f00920de4157414b830a123c34580490086094c157848102961ab425d425382c6012446d82531389123e345848f1d2a00bc4df8185009213e41bc81f289f301244ea84bb86f626d2247c68b030a010c02488b70fbe236c1bc88e48787335448a4185808612ec66b871b17ba00bc72a838d005e123c02183c30d1619840c28347114228ec1bd813710f23c9402d44bb808600bc24781850d16360467d804910ea12044388df5026e1b2c1bd88668787128c0c2c3c30976068c66b81850e3a33ec1c3868b108e37cc450442b85960e2419c842b0e6d12ee024884102861f7c6c386070e3e1d6c35e87dd10d50ede0d183b6891f3a84017423b9cfe0364072847b0902243c11d890c88571d6435443c38a320ce416584cf0a7a1c7467d86d51c410ede61687bf026e0dfc3be90eb03890d565198312855f27540d589e0830b38947808846820f0dac527402f808600bc08381850d160d541bc82af11150616345818506ab058c52e418586f23c5447b41078d16010c0178107030a335c38f86ff068e133c1aa88af0c1e28ec71d81370762) (ReplayFast.packedGroup 6 0x7b60f682af006e0adc04183ef074a0e4c14d8a03155223148118ad08537009414d42af806e25dc0a58a7e853726144bb89511ea2264a0f9ca1b049107b615b8083136107367ff859b20663ff20ccc46902ca0d7203fc07f1fdd05ce6838d3f00420d8416d845a806f1a3401b415b80f605ca01bc037056e020c255403782b60adc83f803707de00940ad81e9056e020c0cc83c3039a04dc162837313d6247c0d184df1b4107361898f9d0c0e00441b987c11516247c0358e84833300dc1f7802502b606641b98157151618cc1f54199839a0dcc0cc8485157906661b988ac810f123441484e500423dd404381551d85056e01b83ef0765052e15b815b0049025e189812d0619025638f86ff12f2233c26c863303d9016e319871f1e1e28aa01bc05b012e06640a587ad055a0e44041817d012a07a421485131fee18ec3a882b7053634947bd85c90ae615ac7018f07006e34142798d168297121c0a541998296016c0418097072205f42148ff7056e06c431b8609090e1eb44ba845b0566184464b856d0112324a0a5c05b0722020c04b817d08523ac42898ff70c761d4415b875710c6052c42d82c703d20254166829b1a4a3dec2b9856b1c063c1c01b80211a0a027468b414b8722020c31d87511fee052c41f851302fa36dc30490511fce29dc22c8857219a4194852871f00861bfc6a2873d10bd052e3ab8f910e1a0c5a04bc2b701063fcc02d82b70106025c41f89b1076d025e431805b07220adc04181751ade066442d82c7012e0254021814b147604dc82941998722020c0ba84291ade1d5c7fb863b0ea20adc6f881c305ae0b5442b8021010e07ac11b829b1a4a07cc2b587351099016e0cc82b701060e4c02d832105660fbc1578c908643121c02d41ed8eaa336202dc19910c621641c982b701060d1441f848110be016c42d832107024194225871e80b72164431875707260adc04181b10cc2424432f81ed10ae0e2c2cb805a868b3e447c3831683330adc04183ef03320ea47f983b68333020c1a28941128618cc1b6893f03d20fac2728198868b101c1a28983055a18cc1f58157039a12144d1440790c621647e4885a87d7010c28e83ea868b419438d8bdd19fa0d120ccc15703310fae0f482b70106010c073860f1ffe163c1f58f2487df0adc0ad438b87160f6c683845b05a63daa1f5c1370c890f0e1f589eb07d60e1c54543b790b6214c43288c110c50ea641f88cf11ae235433d88c6868b03f44bc41c3871a1984105415b81064052067c2ad07860edc1b6860281071a2c067868d068a0ecc067833f00060ea404d868d02b60d141a581c30726020a0adc79306da1eba041c0831eb603140ad86b72052101a0e1c2ad0786070c1db43c3878625e2041c2bb20321adc7ad800503d6020c68b881687d70e041c289de879712044b643a98d1a0ea21e1c65f13250ea634580cf07520d141d943a9868a033c19f800307860ea41dbc36d13090ea606783a90786000c04d83b7019e0ab4319816b09060db44d28e0117e214544d441c3855a3d440e143c3868e26421dbc86506da216a1d4c34507520ece01282a287530d2c46b88cb06da233a1a3c48710b50c86432831790b60b1e1b68856858b2a2c1b98aa8855f260c1c08990855b26cc4c8836d12e90a8e1518ad106d629fa151c37906e6296a13fcad107022aa2129c50b0a02111413f844284770c0c856419f9c3e067c740420b8036003c003801704a50686290866c819f1a3404d81a103620e2c067852f0cb60a8a067c1a101360264330823b0a5a3f9c11e838b07b6123415b834519ba37147b48d8b055e12f426383210ab63fd454d81eb019e1e9414441a18d160684105894f0136082c0e1c48108f611bc4a389491296138c1ee81c2834319841c6820b0696000c19f809b055a0b1426f8167130626cc31983870f2a1ce45ee86e7062a0b041b081a119a90b16105834b11a90ab615682c5130a3d9c240813712fa0a5423d897e858b13641c386d30eea1d0451b42ad919a197c46b420b8d16082a151c36104770d2c1a287030135082e346823b0546082c15642af8cc2362c2058600855b000c19f809b02820de45018aa9036205ac31987dd0d421d0c6e88af917e22c042338b030ef211fc462423b84160d2c11d800285471a2c1cf820b0696000c19f809b0546149c11d837909be3d1455442a384160d2c001833f0546181c346823b0282059c1bc8dff0c662aa2151c6610696000c1a2833f0136075c26684e109c608ec0a083791c3e2be44d08aa884770de449d420b8d160d2c001833f04161a2c1a58003067e068c7ab87130e362f7411d8611078508ee26c8f571f821c7c37f84af1ca208ea105c0490416136c02485190a7a1c7c37f820b02823c7c7b184b30eee2782105c8dd11c9075e0378d3700d9033e06783cb0082075a067c0cf033a15d40eb41f391de17fc34f4107820e00bc0d181f3012e082c1d9837b090e21e20f9c2b7020e0094093c3472029041e1a281f3020e009409382a3005a0ab41c38cda855b0e1c47442a395be068c6e082a9070e4382093c1270049094e1ed870083e73a8401241d785020a2411f85cc82df0bf449484a882d318746f0416588863af42224107879a00960b2813f009200940eb8049027e00940f9810706960594017815706de014c0f48f9d02de))) (q (q (ReplayFast.packedGroup 6 0x151c34a8dd30a5e11241e281c10c62070c4b5873114a1095e559838513ed07260318175105212342728f7502761a2c34483e3010e072449c814f0771072609d848d09ca3dd41f18f130caa071c297882908b211543b78ba1014a423c25382572076186433a90310abe09042d94087883e0e6c6948d0480c7071c24684e51eea05d41f380630392021a14ccd1b094d021e14c8343010d0a6624684e51eea071c1f3800f0c76105441486550a5e06dc5c28299084a20d424684e51eea071c1f3800f0caa18ec20a81b70a5e357434387290c32181418e8ee0853318ec272848d038e05d439684151ba6155417183430665021e31d81751f5214bc2468839072e0cd43b881ff010d0a3e297902c842b2084024879683c70c9c191835c83af077479741d586c60c7460741c7838e123427281751ccd071e0ba8dd30a9e0d0c31e82010666071c03d813b12723c4c65e41c78686139477041c386ea0da44c341c18a5e19d42e583d121a1069e060841d1425052e2f685e9194904ee29781751f75038e071826b04d22e22071cb7d04de2fda070ce2b049e2cb206ccc9b17c6125c65140d381a609841358c1a81a72fbc1328bf6806f00dc345833f0052283a04dc5f903a9020e12d8c76808b2e041308b7c806f026c0228037005e00a404184d712a5020e04d8037005e00a40a580828137011401b80d301360e3c35340d3872201140808037008600bc28b802901a6052c66b8a3b0e361c743078e3b17ba360c1d383710f22233c4a182af02ce16e44c4866d057a023c27b864b038237bc06c87d901c6038409d828e829700dc04d8667006e00a4710862b0086183c61540d3808a02561c883410d4d016e415898c808b00dc0178029008a0e3c0be814b1b12255c1b68953067235ac8628d19195d011601b8043099e00bc28b80290296215449e8cd70e361c745ee8cfb008a23240f18953085603f44ab4045806e00bc014814b008628ec09b904d0902256a01ec0a71dfa342c2874037805200dc022838f007a016c3df818880b700a401b803d0cca0ce40be838f0cce1efc3b587c500b6174c06989dd04a1016e01e8339006e3ac41c787bf005219940228cf706e2216c2428988807b00dc0228029007a254c02d808386da255a01ec03702fa0e3c3338029067e016c31d81910ed63ac43a887c513d205f41c78029040e3d6c6c98d6b05c6346c50b82d903c200f469e405b9b1200de333802900b600dc0d380370672020c02d866700520af41e68025072218ec7fb81c7038602541b8898b08ce1e4c14c898c812b0dc404a41c7899a138c82d871b17ba0dc446782ad1285070e296863b0ea23fdc0e181a903e20c241d583bb02de0cb4198820102f236e42f58c7d1bde343412841c393fa39742868b050b9d05be17f816e835331d412640378106016c01481c3006e1e243c58953127a232483286111ece1c7c09b86ff0e7a18ec4ad8299052a257c232895c806f0cfc04181c300b606a41c8863b1fee0dc401b8968835306a404141c381060af419f8667136200920d4c389067e1a9a041c05b0cce00a40a58083034f0f340128957127a23044644083829600a40418189890e2152041c33f02960e4402d86670052009404183a5040e11340d340838052016c0a581890cce009419f8391034e138c04184851415069e0c481911bde199c0e181a908fa069a0e1c6671cf621fc0c887451bde1234296877103ae346458a8c790f0906a66d58e57200e2c544d585e0834f0de4506418990863fb443b414b8cce052c1e6802506e20d1a0a5c37b06ee121c42b40cfa1a61f6a041cee7093e2c4a02dc391068205d42728fc70fad00a63458028806f1e4c14d4029806e020c014839320f9015e0d182151ea500a60678037057641fc067868d0052016c1f78057058a052c501837313d5015e1f7805b019e1a34014868d00ae244c49d86330311015e01b82bb01061ab402b4189806e0fac3248373123d052e0d1808301cf0e1c0c48cd480b71a340a58029819e3634151805b11aa253c0678083130600a407389908053260c46a834f071a070c3308bf502ce1eac3d387a90f5a0b9c01b808304960e1c22586cf06fa39c40e386ed034e06a407181e905261a4c62c802916e1016e15180cf006e0aec02d895111ae0acc83f89848567020c1c384d908961b3c38f905d1ce1016e0678037057641fc02d42afa0ca1c7c37f860f0e790ab651380958902262202dc2a3019e00dc15d808307de419438d8bdd00b623344a08a2712f1016e38d8bdd09b2016c04a8ebf118d0a8e06780370576020c356901520fe015e0f4864900ad033e34680370576020c7f880ce85370db428b861120ca233c7eb871f20b204dc37f80430e7a262414c8295131a11944c540cf87de033c14d8037004a25dc49f896712d20b0c46586ad0795033e1f780cf05370a8c15640cf804a033a13fc51f1c2a052467c41ed89a6184c0a48706806f1a2c01b41cd9f7e28f419440e78706062475f405781ce073201bc68d03da363401b829b07de009446282b70106015c1c9827f203d015e01b829b004a2314501883d107607b40f482b70106036c23f82b316022ed41ad8baf1a2e015c5ff429b806e020c15b829a833f050426f819e83db1a3401b82b7010607b47f988c483db07b401b82b70106009414dcff310c9) (ReplayFast.packedGroup 6 0x6a60068d08812b00346704081801a337a012c00d0abd00860068020803f00a41548052802b00341a5808b182230b415e90b10052014c14383a50d160a6404a801501020534324868d0d6e1a1433f829b024617ac06082a300fa37640128d4b03523dbc7a48da503e218d42af8203003e0dec581846d15f10a8e0068029057a0d2c0458c11050e1a2c14c83a5012a42c400a80810c921a3433f829b0d0a1adc616814d0bd6030403e8dd91a9606a47b78f491b4a07c431a855f0406007c15182ad132211bc4c642ad80520dc402942a3934a11b44d6429b8ba614cc3e681888533396c6f38118850f0d2c7824285850a317c12a8c8a850b09ac12e8c448507003457d41a9805206a4029427d898e12f4201426d86ee267a128cd1901cd09366ce824592122b62117ceb71fc222e2116cb3b0e9e2c5a0fbcbdb145d079e6248269174502260ca8ed902ea39d2043c08903ce1f2c043877b0f2e01247ab87b4810f02240f384d90f9607640ef879702c61c4c40d871f0dfe2fe43038e51010e1f9a0f3c089104202243cb87cb0d120de441241cd83ba076480c8c4100a50726141824d00a50226014805303921a2c0ee81df01120d741bb8369100d022634581c90052014c2ae81dd03b2077c1d0824d073e022411741c98d1607241da802900a615640ee854b03be1f8c2e785b919050726014805303ba07641d0839f17b1070637d8052827f150c37e4103815e10ca06ec3991b15034627f8f6c819b00340ee8f1a803f0f8c0768faa80371a2c017896b009202dc4e4401580520d2c15e8c2d0116006c00a801f0f8100be344868b14cd007e7ec81f68037003400781e6802b08d42b8822c801b0034345800d002a1e6c3db80490d12208a00ac0b7001a1da434484871045003600f800d002a006c40784771025006e7c5802e802b152400f85570b9a003401783ab0036005479d8ccd0ed2209c4098d7f0f35007e01789af002b1a44006c015001a00a402985570a921754434801f107a0dec3d6401f805e0eac3f581c0802b00a401780dd0756155c2a48102801b1364006801f0036005401b80cd0f5e1fbc0248ddb0f79033601480cd027e034423d879c81a300bc2ab854901a104fe01780dd0756155c2a48869020714b42e7856281a314b40e440cd80520dec029402f805e040c066868d104d03360668a890ffa0336017855b0a92040c31380dd0aae0eb40668b27039a39346f1862f0d1a173c75e8685027e09f47f38c9919020d4c3f940cd819a37e401740cd8a92040c21385570b9a00bc2ad862701ba0eac06880cd0b6e3e0c8218f0b105a08a465340d18d1a00ba066c81f1f2e203a017c1030d2200a4029802f0b72033401485570a92040c2e7801b048a034415e818881a3155c014801b019a040c2a485cf048a014c2ad862701ba0ebc1d6889501a232341278ca681a303341d783ad01ba22542ab80290036040c2a485cf048a00bc0298551002a3e2483f82b117a6081463587bf05421a1465240cd8052155c2a481030b9e003400d80d1019a0eac22340d18052155c2a481030b9e006c00680d100a60914867402f805e040c3d7402f8052014c081802f06f620f2081c1030d161e6a0e6c0dd0ab60eb42a4862f039a33ba081c68b0caa207c12888130a621a2441180490f6e436c66b871b0e3a040c5ee8cfb0f9e39543f442518d1211ec4114103904601243db84d30efe051c081876883c330ac24b8c248393173c35c41c18aae006c12280e6831309441428052827f20b409dc0290562014a093c2790e99041e33a862a81cf0a1c0f080538382014c09d863101ce041c1bc868d1421041e073813b0092041c4da81c1027618c401b8049136e197c0294107827618c401b80e7020e28140e0837900a5041e6ee813a81cf070451881070276039c029863106e60cdc51040e7831228c40838a19024e23c409d86311382068c173800301cd041e093813b00921c4c38f86ff027e072408388d91ec638f409b8631005e0124440829508f626f20e4c7130e3e1bfc318802f009214bc6ee88d91c7a07942718880827f04ec0248631031226dc3458107820e18c2093ca31031204ec31881271432012401789b71ba6041e0838052824f049c0e4813a824f18c4443813b0c6228c4333813f1f22049c15e826d020e121c433426d84da18c209fc6670c6204fc5104127824e18c2136cf911382333c3184189946204ec3188037031228840e4c6310d1609b20c4ce210c6104ee318813b127a1a340e48962827704ec37c8037031104ee318813b03131a344b1413b85322324318818905360e344ab8c2d0382014c328836d0276254c2f68bc682770a644648631031200dc4aa829b185a04dc1c689570c66145c328836d12a619245e3813b0cd6191214dc299119218c40c482bd06960e9214cc631006e25540c48299039224f214cc16b0c661b4c277877509161d043758e3d19b2230c035858f05de07e415e8fc483930624237847b0902257c4ae8dcd12b50626518818912c5070634586308277010c318408780c618ec0ba81df03b23ea419e902917f21f2a031c63b02ea018c1a18fa880c73c9c27288290d121954345813b1ba614bc2468f7502ea018c1f18f13010e072434284530a1e3bc40e081330531070624686550a5e143c6e9814f1bb23ecc68d8cbd21a2)) (q (ReplayFast.packedGroup 6 0x217229cc4e70c1e18cc28e816d0a7221746fe802d035622341a485aa8b8314ac45d85291f2e22ca2d5c4d301223a3c2c78645170e04dc1d8890a8b3b217438988b88b3711cc44640bd89c2149c68a8dbf0d12298453485b70d5e316c05e8c38807300e43d042478cb6091a12ec25d04d609545b245998122321228ac5150b1716b42d081c88b0b228c1b988ba86db0db41bc8986805b00b4425868d0b16213a016c5850b3221440168371109100b6420884b005a0e1c423868d006e213a2ccc68b1095162e024883e8b0b00a442545838d9e33522a1c219165100ae59482210a86123425f84b7166617cc0158b228ae3007c15f4557897e12dc81545518aa22c3c1328b0c8aa3098c1378b3e8a8712fc25b840304461002299c533007e2a9c1c78b1f1622093c5918207053e2c6a299c5510a8614ca2a8c551154e17e459a45339d7a2c7a120c24104b614ca041c557010515be5d1824f1759159e2ab8ba48ac7098c2f4826918a509861308b908abf19cc5c24133826604ac18741e783ce096c12a8b968abb00a434582668ab72d6412a8b6283c307845e5824f1799155e131824f17390d5e2aa8d27082a0d5c3388d4a8aab19dc22082668aa32cd41358b188a9b17b42f483b28747302412d8b82803f0e8c00f44af898612fc24984ae8a9312e425e806884bb2d5412e8b5a8a87095458c453d84be2a94220809f19a614de33884148a6b14d45cf826f191514d612e825b176114ce621826917350ece5d9826918c909065cd8255171d035e1d783b301ae0902021c04314c9145e070851704c609841278bed03722dfa28bcc0504b609545c081b917dd01662938058855b151415640dd8cc203720eac65b03a9115615c84548a2b2c840e4426d86ea09b2184c5470611005600a80b680a3021c0284033806641b2254c1db0951075e0ee81d689ff2aec014428198820a020e8c1d1010d13e671b808686d3077c2ff802485bb021c16e432786d20c9a1e6c49307990c26005830885132e3414444f789fe30c2277c6250579135e58f824f04ba2cfa268c15d062113361bd837514d112ee2c78b86895f01a401043a985fa0ea2255c3f307ee2d8412a8b56808b12ac1318044895701141348bee895302740308020894f0aa41b2449f967a143a0ebc57f03ad10ce1cc84328387070c528836f12d5125e54b804912f5123e45c804910b9122e6348297191d0a866408ca9054231b2228c47715b1009e0138aea85c30cbc170822e865f11ec23f88b885c30b840fd882b065d0b86570882b03f50a0e29b845083f707ec5738473117107ee243846f116907be23d846f15b907ae0a7802080370a0c0f5868503de07ec7f381c3003507ee1c9839f03f602620f7c68503b207bc151413985ae04e401041eb83d6076424741fb9b6e383467284c705c207ec17544538bea2672141c6850916114c23e80eb03b20a8c7ad80470505114e0ec848f008e00e4229827b2135123e34282a289171a147ca869088b31c8422c447d8aee0a3a1cacc0f06c60e5462342ad8a9a106c156445b80922bba22cc98706e2267a128c1d900420bbc0238444839f073c6df424b84960942147c24b1a8100f6125803c80a70a3c02944558dca014a006c00d00a505ce0b9805288a7418c029425384a6014a226cd1700a50cd619a8052833b0674029420b8416014a014c02900a5110e3cc80528867092c57944318496227a215c24b0dc10c9e19380528853092c5644425849630ba20ecf0900a50c7618e8052882b092c3c341f583ea014a0c6c24b0319104e2f780528823092c3e640098496002200cc24b0031102e1258ac2880f092c60a43ef84962d0a1f6c24b10c10bd612582f487d7092c78e42438496090a088c24b02210f9e818805287c728e402943cd84961f0a1e5c24b1b510f262088052878b092c7e543c38496198a1dcc24b1aa10ede125873e876b3abc02942478496091a1d9c24b20ed0b161628052875f092c77e43ad84963d1a1d5c24b1c450ea61258fea874f092c38842b7856e014a1d0cf3f00a50e7e12587d88727092c7434391849634621c7c24b14590e361258d6487171bcc02943898496342a040c08100a50e0e2e1805287031704029427b84f6014a0f5c1eb00a509d613a805284f309e402940cb8196014a13bc27700a509ce1398052847f08fc02940c38186014a0f4c1e900a50906125824081ab092c06a42898512014a1bbc5c900a50da62e3805285030a0402943538496173a15cc2b900a502fe05f8052818b0314029423d847a014a1a5c79f00a50d1e2e58052868b2744655805281930324029434190e6008219fcb1f049e095459c43398a5619e219bcb8104ca2e220ebc5ad0049003600681d682e700340b94335801a2ffa078c00d01e10cc60068628865b003463e4329801a25ca193c00d159d0c8e0068a9a830300340c040f7801a03da190c00d12650c760068900862f003441b4309801a0f22177c00d0bd50b7600682dc8527003414942e3801a3b4a16dc00d20910b5e0068e7685ab003432042c7801a1e12162c00d07d90b0e00690b2857b00345ca42bb801a3a6215bc00d1f610ace0068f18855f003439142ad801a2f3a154c00d1a7d0146006805085470034209429d801a0a7214dc00d0b310a660068a24850f003432c4151801a0542101c00d0e65) (ReplayFast.packedGroup 6 0x7fc17280d081f703d427c8f9d055e42fa07ac2fb01a30d444518487156502267ad80d101120bec1a88ab30092000a068cf5b03b612a414e40898a263e72032c65506961a2403d8031002600a40448f5b00ca0eaa044c6550d1200c4009834701ce030c06480290a6202245e48bdb017b26e470281fa811322342438a6680fb077c1d2407b868e039c064868900521a1417040659a362f22018c07b00620d241a381c900f6070401882fb06ba1a243428c0f0362039c311806509da20ac014835d0d0a0324113807c80cb0d1c32d8f6f00f6070401882fb181e06c4073868906ba072406582270d0603d460785070cb6129c03282da80fb03ec06f829080630d1c00984270cce2f446138bf318120964018406587ca132c032858c80f7196c009834701ce032c043807b0022129c098807d01ce072406480291f4a3154274822e80fb196c03d81b306c6021c1a380e70196004425381c10a62124c7028013019200a45ae8b130b3501ee1a380e7019200a40e0807b011201f43038013017a2f2458985ff0c5a15e462383f103a902f64b588f9111a02c436489c881130d1c00981c9017a0e5c1a18088817b01f40e0834701ce021c19a8013188e303c7cd81c101960d1c76a83f080fb07041a380e7002603240148295017a311c5e4807c817b0d1c07381c10c32187c04380c90052175c828829903f501f64468a5f017a120c533407b8cb606c41ca4013868e039c065812900f6004c04381610b7a429c03e81c103620ab460781c719a101f6009834700f6039c34480c90052123c243802907562acc1b5899c80271a2403d8129026e0d1c07380cb0186032401482110c0e188c310861b00260cd40fd80f305323922009c0131042012438a8d6880f708441a380e70252080419a8689019607241ba807b02c2350c272802901860d1c2288227201203441f881d3049901ee1a380e7019604a41ba8201066a1a2429883070c42186c03e84a102b601ec25c829f16ce08cc2c38e9700490a7e014862f0499084632a834a84030d1c34480f5802600a407380c9018603d4410848103f6121c67888b082531a24095812d181e04a4249801d00220d1c07380c30192072401485310caa0ab438b850f086e0fac64382110402089c202824c840300a414f80290caa0ccc10085e1185230241538bb686670e7434c4211825204b40148211044a0a7e199842f073a2ee4605829f18010fae00889a6875725ac0248a6686eb20c40ae418f8252057416a818f19e906f633085ae830f0e6407b41418492080c6da40b3816e27c2039c07302820afc0598aa701c10506039825f0a6619842208cd3028101ce0398187057e17220c3c1870fa20afc0224187857e09ba039c66100e614cc1f6814187d602ce15f848b180d01ce3448073016608bc0a084a30692024403e82bf0f821724536826e82830dd444682bf15f902ce29882bf066e02ca084c063096102ce15f85c9085209ba039c0730d120424039814109c21b640c380b306f62f044964141830e01cc0598dbf0281061e1bd88ba828316ec12f826717110426084843306f627e2084c68900e716ac348843300e606f44fb40738b5601cc243892a80e71a4403984df021204dc0a1814115d60eac533410980e616ac34881a30166042426883751c0e2bac5338ae10c4636ac7f0410982ce1b0c3638bdd0d7a3a04084818680e701cc2d543ab9a6208ba0dec51911c21c4c38e871f0d8a1af424189ef037a0eac3b089d8837b27240a081bc8b9f007c34845418226045c2a4436d86da30d2150c4e50a820b52145c28b0541172e36e909e8acf0a64736436d86da3ba44cf45598a9615642e685c68a7b005c1d780d7071206cc28744ff8b4e0d4a1c7c6190c3e0092075c09d071e03ac01043a58622021a09dc03f0aee14f200fc01f0276159c1d28ebd1836028427f85ad0bca30721d2c01f005203842b38c0718420e941278c08874b00a400f856701c230841d285cb041a0b3e34282ce8b9730642f4909c8acf007c01485670b931724131825b180917268658b808acf00a400f833704de01143e880290cee10a219bcb0b04c62c8a137c26f1836098c5c4426f84de0cda2aecec11c1e347a116cb1f049e08b2041c0830acd122e75e80d288a30554272815a874f09246738f4c85232eec5df85e31779016e0a480b0806f11ec2284003930e1a2c34689931322000c01482b10d1a264434589930b7212044c4801f192a15741d38bd908fa11bc02d4003806e25e432f800283d72344024892a8127024c0d28af48127024c4a2415582aa07aa145c48b05220a2c63944cd93ee11ec4f843338c760cca0f6c1a303d909b6266826d12d5166e2cd8a6285eb0bd40c440ab81562d2a0e3c61f0c32071c01244d1a16a24aa0dec0b306ea06f40d189c88017077c005801d09a1171e0ec81dd0391170e28e8dea8b83265c23389988b3b2ba42368ada8a7311cc2428ad482f705ec45d837910b9073e29384b10a721704458417b9136013c437816d10ba05ec4768bdd0e361a242ce417b809e0e1c437404f809e12c4247885d0d1222ec2c28d6d1e2e00b2027c48f0b863f9c1cc81b10cc2149c246887d19ba073c7b4817b009d170e34485848b5700b434888b910ba123c4378f57111a167438f86bd1b92050c2588137090234c445845858b0a)))) (q (q (q (ReplayFast.packedGroup 6 0x83e00f8aac8403007c48b41df803e1fc20edc01f1339074e00f897a83a3007c4cb41c7803e21720dfc01f11a106ee00f888c8363007c533418f803e290a0c3c01f11f1060600f894482df007c4fb4167803e27620b0c01f13c5057600f89c882b3007c470412b825640f20a8c25d07ee0a120a6c48d0056347a0a0c01f042904f6046801c8273101400e4129803e2aba03ec655105601f41a541019c1e007207ecde91a2a001207ac3dd01e618ec19440f389c60214748409d87ba33c427385290bbe1774340867d01ba02740528e65186e40fc248829881bb0c8c1618491077a009205bce0f000901c620c80699dc6007201bc01f016d001600f801d000a00dc2368998806f007c01b801d1eb203f2002c01f006e001402b81011eb2167202bc37300ad00de00f8691000b007c344822f0d12025c00f868900ae0d3c01b801f04720f9c00d839f0009015e00f80f306ce01c4027812900ae1a2406e405781ea007c0348057006f00dc0674069803a11b4034407181e6007409c8d6d00e101a600f8069133101c66c48071003e24b434481ea80e301c400f899f0d12007c241899c80e3007c2ca8071009204f43448e8d152d04f600f859500e23a3454c4139803e04a655a898700921a2455940f381e60402092c4850039040600f801d01fb121402740f381e6199c2e780dd87320f6c7f38f59024a10cc72982a3018a34341758cbb08860372079c01f01e600745598f5908da2aba079c01f0a76409202cc189050215dc2e64057803e0e640d886610e2e10644dd84c10926124420b80f106120a6200ec01f00b222c400e805712461a2456d815d002a27ba02bc01f003a265409c8adb00ae03cc4f780fd15ae1234293837310fa2aaa07ec01f132a050c09c8de515b503ce00f899500ae2b4c09c8adb00b222c400e880d08ce04a40798ad70a4e13841b98aab06f2297c0b481011ea61b3c0f28a8f059639f41cb905108d206d407e4101803e05a400e8527091a0164458880d06fe0e1c3b88a8f0596414423480fd853239e427740f3803e26540b3813908c22b6a02bc01f132a04e456d852500b222c400e852901e627bc0808ad7028603f41bc83b114be04f42228165015e032402b837106fe0e1c5558d9b151d04f60d18525081a106409480e51b76176c14186cd0cd21f52080c01f132a007409c8adb09c20dcc55581010eba04f2080c01f01e627bc4ca813915b600741bc8a5f00b222c4270848d0a5220343308e1b062e04a46dd86cf03ca2a3c31d82cb055e0e5c0df40fd803e03cc4f781670b222652079c01f003a04e456d8995024a053202cc01f003a01643448ada80b3007c07e89ef132a057449180591e2e2b5a02cc01f003a265407e89ef02ba0de452f8101101a05845558609036201cc04c8fe70cc20e64848823f047a01640ac8151030e03cc29c405989c205bc2938d550d6a0bec1b48141040615fc02c823282c3007c1b9899482bb007c4ca8d6d029b0dcc55541398d12007207ec01f01fa2b5c2eb801c81fb007c06d899501fa248c26a8e8102861b3c35e8e1e81fb0074344801f003a134c4ca851f092a040456d83790c1e297c23f8ad306e62aac2518073151e3954366834903d233ec6fa849908e604dc1d881291e06393a00ec01f027226540a68a8f0b9e03f400e806309462b5c0b18a5e803b007c00e89ef02722654491814715be036c45840fd803e265409c801d13de1c4c38d8aab17ba03f405b88b0829b007c09c8995003a37744f74139803e2b62098c01f204904a600f8ad481f7196c25340f5803e116c4cf401d803e0072068ca730245033e00f899700922b82065c01f04d9030e00f8256817b007c8504097803e0932044c01f03b20774002407d8bba177c16d407b885a06ec24d40658bbe0202014c01f0739004e12d8c7e8017007c002c07b0b8a00a400980890cea19c40028065087e031c060807d012e36ac202808d00f2002c0104097802600a403d85c50cea19c4032807d0d12022404b80bd05de102c126407d892601f41ab40bd904202dc24089ee812f093418c82388063124c0d68356803b2b640248994800b00c403d8675011200a400980052066089c0e8801d048101a60248ae6803b084c2e280c70182045c089801d095e0d5a002c5810aa6153c03d8031042619c433a80890b7e00a42988227053608a404b831300ca10fc1778005022615040348da7031d007633a80c7003a19c403e82ef081610fc2df8dab017a40f469a831100f2351c14d821706761a6c09c839d0c0101f6095807c817b0b0c0a6807d879a0c4200ec01d197201f40e88f9906920572044c013057e301a03dca23002500a634580288063301c00940298052145c009402980ca00a400980310116288c01480310caa01ec06380c1032a304416e812b1a9501ee0098029041e089c018808b0d1219540438531019e03040638113087210fc16a84af080a352c126840b0302225419883210ac2385a018c01300620d34604825517e500c634480130062083c112822700521954043853100ca03040638113095e288c21f8405049a06040e14065819e004a018c0290026033c06382c7038500a615f8013868e039c009803100f61a2432a834b00ca186c01480c9019603442498089018614c407a80bd0615034606580c3019200a407d81db066a) (ReplayFast.packedGroup 6 0x35c11085970182352c15d827d19fe00c404a40d78056035a109c011180d081e4b783f3183e31320b2c01104de0044095c24b0b920cdc21440458022011207dc0a10319035e01f841081370ebc22e845f0bba12fc121402385fe0eb2008c5710046004400e847708da02f41728f59003d00e6255855b07ea317412a8c888047004401181a701ae026c11d839100720c6400e81170226031c714826b012e15e416140398046069c04d823b0022092c01c84471d2e09c204dc0d70046004400e800b0136004401c82c081af008c0d38011053a087400540238b8a092c1238675004500e668f8623076d008e01c80110d12025c38b8419096e130c26084bf0046117201cc24b0a0e00e410d8429001500e601c80d7031a002a06bc0390a16004412580d7043206e4103813304a2102c2a08dbf012d035e28580110f1a0edc023821902660afa01cc50704960294669811a802315c4047830f01ae002c10e8405002210fc10c83a280230c3c06b800b0ae2023c10e8405076e022412581a70022284c7328aa3153e106c33c82db05fe0f7c1b28f55067d004618780d7001615c4047821d080a0edc01c82070112092c0898d1519e20adc19f801105a203ea06bc30f0ae2023c044824b075e05941df80d7096e130c26084bf0aae04ac01182130b4e069c25740d7861e092c1d78571011214f421480d7065a3e3468a803704ba11bc0b74341852211bc0ed433f873e11bc094836f05210c6e2378467058d0c3e18781e50d1e0c3e1258d15061d0c662a68b92861f092c18781ef19d6142c284850307ba023c08d83b906121cbc201430f83de03bc184424b8a6214ac05e824b0a6214ac27e81ef1b660c22125c6770a5e14c41258ec10a5600b412f830f003a09bc10d821d08090c3e2418479058d092e125867701a5092e33b852b0a6213f42b881ef017a3b8c6758d670226092a05ec01d017a11dc1634269948a034a120c5cf04d200b4120800506cd09067078269005a09041878f5908ce0dfa187c26906ce00b2134c12508fe383c120426384c609a462641ed849a0b1c0f6816e82e70f6c0b9405d8512034c06484f30b8e017414480d301920c2601b842e84d70c241fb83f316ae09ac5b94309861209ac2f28c6086132dd41fa8cc285c70dd41bd8180858710dc23842c1808e15f44e98ee4857f076408d81bb05c6025a15bc0210a92195a123c505048d04ae25f849105361022075c041087e15d41ea801901aa027c051826707de0a1c5c2409582560252018c03101d604820f7c1ef058e119c12b42ad9d7a002a04ac675012a0c3c16989b8853f07ac0ac429d8c9e2aea123c50d0a6d08ee29882470cf1072e182823a82ef0a242b9810882330a642314105823204140164079806e27d202ec177017e00d415b82d700f201740e58fdb012d099609380d50aaa099c124c33f0ce2334a0fec265184d07e60bb8340839f11fc10741c7852211b4216846f003a383c0ed41bb8bae15720d7c50503e505ee0f4830882130a24807828081e33edc00e40758492039a039c1e503f603c4220404f87ba0072016c1fd053a071c0168379037500b6016810900ea39f42809069097a14fa016c1090d1204241618073005a013c319829f038e068c14e81cf1c2612c427081ae80e701cc03ac1090d12107a039c17b03760d2416181c7009e0a7c0398e550d9a33ec03a83a1083a181c09b81570962147c7994075821201d4344829c80eb04240bd81bb038e01cc0f482c3009e0a7c1c3863302da395436786e905820c6c0fc82ad05a61bfc7d786610632073c3a5863f09a61374258801d091a431c2cc829b08463de403a8020855b163c2ca8599003907f63448109882e071c156804f053e1c4c38d871f17ba0e9c08482bf070a23b42598f2703fa0072084c3a7038e0ab425181bb0b9e058c08443a7855a071c02787130e362f7414f81a319aa0b0a1a1ce0f10f90cbe6d5801c854f139c00e41e5865e0b1c24382a68307060c0a341699b3641440b48567123906be0f28582803718ec1cd8343003636640d783a70016173a228c0630b9d11060fd8cf1045d02ce0e4811701cd007e00f80b2848b007c1224073803e01ca219c01f0a450eae00f83aa885f007c2664093803e024a013c01f004d07ae00f81ea885b007c2e0417b803e05ea20fc01f0b09073e00f81ce809f007c0274417803e16aa1f8c01f092d0fb600f896a8387007c0e143eb803e2aca1f2c01f13e10f3600f8a948037007c00d432f803e0cba0f7c01f03dd0e9600f8a50873f007c229439d803e11620fdc01f03f50b8600f82e0845f007c1174395803e2a5a07cc01f01f10dfe00f8ae8828f007c0a34375803e27e21b6c01f15ed0da600f881086cf007c4ff4351803e280206fc01f01bd0d3600f86ba8697007c20b4343803e107a199c01f06d9051600f81448663007c2174323803e2d72190c01f0f2d0c6600f87668627007c3da4311803e2082185c01f0ef50c2600f834c85df007c3f342e5803e2b7216ec01f14c10b5600f8a90858f007c57042c3803e226a15fc01f11450ab600f88b8854f007c459429f803e21ba14ec01f11750a4600f8998850b007c5724283803e298a136c01f124d097600f89f284b3007c5494257803e2b9a126c01f15d5090600f8ae28473007c4924233803e24aa10ac01f1501)) (q (ReplayFast.packedGroup 6 0x15e1ca846f04b200a400483e70057121c0164029848200ac02b802b07e200a412082ef06e60854028cf59073202647f38cdd1ca60a8c30084c7027e075c0428f54805300a4120802b07e20bbc1bc818f06f603e40288661073202647f38bf504160b4c11f82b280a3090402b802a805300b42398258802f00a44158007002e0272015c1670056007401b8045890a00b2015c5cf1c1e059c16a847f006e00b2014c3dd09ce33c441586811f720d6c2ee85df01b900962c78595028e1ee400e400b808e002c760857d00563484271814d03b200240bd8025084200a40f181d5036a0aa4157901a80530764004800d047a0abc733402580160024015817b1d82011c2be89d3043234840a681d900220094856861900520a1c040804500a218ec80d405180220764023814d1d8234842be89d30056002c0e58219001205ec3448029050e0094856838f0c32020402284e300a213141ee805d19a601b4010814700be05bc1f2846504b9017e0d68dbd0b520c8c343405d8312041405585b1019a07dc6de80fe80a3138c455404582fe0222014cec1008e15f44e98025215a002c10c82211a42138c0a681d900220f7c7568e67055e05fc0bc8029020a018422b80a50abd00a6023857d13a605343378cd2804b3b04023857d13a6002c0e5802b1a42138c0a681d90012340c16f865d008a399c14382d9010219e2005cec11a42138c023857d13a605340ec800900160fe403786190c46165c1068081004a014402e82750052132c02f81d9008e3484005806f0b2e00247608619010215f4012862300a2017413a89d3029a16a40c5868903dd017e28586810b6500a60a6857d00a2334c13a81d9004a011c157802920c20cac0d4850b0d0a16ca014c14d19a6011c0ec82af05ae13247608d2109c601e42d4818b0052017c0dd8308805300a41988cb5178a0aac6374079808e076416b812f036d0176760806f1a42002c2be85970c46011c4e9805100ba00447608d2109c6034403c406f8016011c2be89d31a420764004806f0b2e0a1c33c83810406011c690857d1d82274c01584e3029a01141fd406f801207a2005c1d90afa3b0402389d31a42138c02e814d002201bc33a866f1a920e3c00584e319a6238c03f8d850012179c2d481ad11a603fc1e4400b80160622044c2af02f2334c0304079805a234c085406f83b215f402389d300ba004403780790cf20a1c2c4823480f307640048381040501be00880471d8234842be89d3005642b4772800909c607646a4832705fa01ba03ac11d0059017600482b90d120792015c011008e3b04690857d13a600ac02e84e3215a07647cd8e69032e065410c80610cde0a82030c189019a041202ec675215900ae760814f008e348427181d9002200ac007815b0442238a015c1d91d82055468180470afa274c00880090056195433c827b020a0294054402b9d8207647d98154802300ec004801107a2389c32a80528023024401d8009002200ac02e80611a560f3c2a3857902be01d4044802d00f2213423f82dc8113057c0598d6707162e2c16e8467050501d60478f6101ce0794722852b067233a40d74061811214bc03a83fd00c101b646989cd0cde01b2030c52f00c101d6015801100760f4473990b9159a151467480748113023c2eb80bc80bb00ac008803b001202241e88e731c4e152c0298e45091a14bc32d809501660ae4221807701420af402e4095a1722b340f980e6811300ac008803b0012022429789d30c4201e404a4089807600ac0448d2b0c423b9204ac35506190226015865507ad01e60478225033900ae5fd802b12b1018629f81e48057023c2eb81e480233484008802a808b266c856402b8f1e0792008c08f1a41002e2d685e680130044005826f005602840228009085500ae005801109ae0114004824b0caa334c215400b802204ac75e8045001200441258061001610fc21c813b044600ac58f801d049e141c2828b3b07e6127a022c04500f2002404482ad04bd022603c801101a5011602280798112004403c85c8811301e4008826f00f200441e2810480f300240168079027600ac0924079801200b415a8079002238aa03cc009154d0186004825e807f011c15485ca8033101400e801907e60fdc5b44019880a006400e403584c609845d3401996d60fd464d40098022002400c80e080632d4c0f540198012059400c801104d1006600481650022030400c80d3006208ec18281fd182500c6004801101c100660b28011018e00240608031003208ea018c0090022092c0e482f519d2070a00cc3ad01a500260b280090182063400481650b8a03040188019001606e410f8293092619d4099835680130594018803501aa049c01f8577011e0044111821f189e022c04f80a3080e00240888019049619c433a8cd3170a130c81e81f9045a01e201fc01104960922018c165003203ec018401981120062018c095003a00fc005859502ca031c12580110b8a29c433886750062035c1d48121006e06041b78351094e0d7403082ce81af00dc5ef89f503c2088406c824f181900fe06b81650022035401f8c0681af05940088007018209940b280c107de004404f80a3012a007412581b90aee3d741438d27163e093c2ca864f093d02560b280eb02ca03ec33884050ad60594008824b0426076401f81b90056) (ReplayFast.packedGroup 6 0x5400f800502de120400e402580a60092013c02b002a001400f816f000e0a7c6c3871d19f6181c31185d913e9009614c9050801f005c015846b00120054002801f02de001c14f83130036097473e9051129a01947224007800a005c251801f02c2009c00a801f000a00944fa816f19ae1c7467d8017099e0cf428c8009000e003c0148061060235d2014c005003e0054217400f83d21aa2003c01708d6002400f8005067a0c4c00a816f0036097425c84eb003a001c72082cd0a1607d408c835b08ea00dc018400789d6007425b8655002a007c002816f002e128c00d825d001e001c0db84750e2e00c2007c4b7003e001400b801b04ba195400a84a3001e06dc38b80290061003e275801f000a00240128313002a003c014803100c20cd476a83e2805313ac014403780120f9a012ce4b002d007e00b8043002a114400a8025003e068c002824d006e00b402881b106f2090400481ed04fe10642988347015e1122028c015006e00b401280170622010c00f84a307d60dbc028824108fe0b1c03e822e80a300540128043002e128c1b983ea804b0094015c0150b9d0096004801f090e00b41f380170086018c0588713004a058c38d8bdd00560e1447684b30f9100ae00b847b00560b72021c147005a121c00a8147005a036c119819f0362173c00a8311003e0024242847f003a01f4163401f802a173c00d801f04da005412b8005002e018c1428cd70e361c745ee8cfb008604a477d80df002a006c12b8017003e09b4031828519ae1c7467d804308660cf40ba80510e2a01b40f74051826e340404b40438036005c031828509463854141401f8036005412b800515be060c06f40158d1209041b98689000a01e400a804302c2090400280171cfa14042eb805f003e345402e89f4808700dc03c40158482006c02d801500f2090400b807f06f2010c1208191010e0c5c07a802900a1010e0c382411e2e010a00ac06f002a01e2037c00500de057203cc24100f200b41bc847f090a040416e407f86f20e9203cc02d00f211fc2428101041d01e601680170596005c242801d072e37dc68a405fa0d636fa02dc3790505012668a801c808b06941b990b5048202bc1da402786e60902002c0171b32009c00285011a29009e024801702fa006c12b81410b9e18ec002839b1fbe0f741a5824d0bba009c1d5805b1c2a184c3858cfb0d421cec02288fb09d60244248829b1b0901167518232804f18ec1cd834b0bbe1774004846b05b602044b0401b804e006c22781fa803711bc0138045002e01e400d831a808b009c03c83eb034a0114120844f002e05bc06180e5028e071412280630d9a023427580b119f6147c269836b08ce06c4163819b00be386203cc04504820024013844f002e414409f82eb1b1205bc0a384a300c618b40e0831a808b009c0984031819e0f92014c4770039009e23380271c1e11b400e4027805e009c00b8029005a03f41f28015047237cc6bb8dba8053183c00b802907ca0de4364837305ba08e4015c4a3041d00a600b837300a218241074027889e02c41b4801700a20dcc1079051072e04fc0b44017804e00ac01880b1002e1a241208f1706da00c40588029004e00ac00b81ab002a057402b8412802f00c4058802b004e00a40168017005e3c5c0ac8e5508fe1b3c11c86ff1c1e061400e4017806200a40158027008a00740588633002e395436786ff0d123c841204017805a005c23f83e4802f0c4c00b802d08e60972039cf97005d01be1bc824080a30de416e40318bae009a015c027005600be3448240805700ac016802f004e00a40028f17016202d41b981cf0a4e12341a18004805f0014015802d004e11fc0178e0f047100be6b680b706e6083a015c027005200142eb8d150a0214ac12080b103563c5c0158d6d1c860dcc74181df02a60e92015cd150a560904185837300a20802013c029004e05040248005005600bc02f8031021e167c1d581ab0499017e303806d1b560932018c049046600140a08cd90e7633ec2ec824d052a36ac668809907d60dcc15d8240805f00ac0138005009200a4017823302d602d4126806d1c6500be0138141000a00ac27581fb07ba2d1417085dd09d605c41df83bd00e6080c730402b83ca00ac013802903de1d0435f800501de33b434280ef19d6142c0188d6707ba01240a080f701e63aec126402b804e001401481e503de03bc6758ced0a1600c471e858f011e36143428bd4804f00a40158ddd0056009c163847f005a051c014802b02da0e1c01382c708ce095c23f802d1caa1b3c37f86e90b9e18cc012906f003a017c017831505da12b202fc4eb0012022c6e9834908aa3bca02ecf970039009e014802b070e18cc72a86cd0d9e2f7467d86ff0e361c4c02e8233004e374400e4027884e024402f80270a3e134c0d581b1069201b41ec849c80db181c307824100c30024108405f89d60c44246852d052a0eec6d581570c0e06440d88f51095a0fac2c78e1b2012055202ec6bd0dfe14442788ebb036200741268f99089500ae014816f0a3210bc015871302b21c7c25a8f650dfe050c30387d3065e27d2015c02902de10bc015863309b20c4c045805701920ae408e87130e3e1bfc3e986470c8600742c7859f09d6361403f834d01fe0d1c0d3405780120b8a014c0290d120e5402b847b05a9))) (q (q (ReplayFast.packedGroup 6 0x163c1d8809f804e04e2008c0110aea014a003c0070185026e0038a7c8133001c0594097800e02aa008c0070021025600381768127001c0844059800e0162046c0070ab1021e003842480bb001c02e4085800e0b1a041c007015901f6003834480f7001c7b84079800e32ea038c0071fc901be0038ff480db001c8024065800e3bba031c0072005017e0038ffa80b7001c2794057800e30ea029c0070b99014600380c88087001c07f403f80ce35ea01bc0070082010c53e85791aa900b601b85ce800f001c242802d0202173a01bc2a7006d00f61a78092801b0d3c28a4003801a000a01dcbf5000500e62348002806b0d3c199402b869e0a92014c2c50005008e50a8002803f0aa400140159cfa000a009c1b3000500261b08002800f007c00980090a52001c20c84450c1a15d47c9806f011d003e0af80fc8013002405b80070046173a004c00700120054014802b00ea003c01a8002801f073408883770706080c3308a150076003c01c825304ee0d8a01cc281007208c411b8e6d14960c7c6bd403b8cc2082c0e6811106ee0e0c1018a1500160a0401c8231046e39b42c38a4b00fa35ec38481730ad20f1c08340398afe273a01ac023069e11341a780348057001c0148015004600ac140800b04a6164c1b1803583d20cca015c007004600a42e780a30a52002400380a70bae00ec6cf4029802a001c004805f00c2015c08880290106366c1c380e48053169c06d806500c600d200ac00700461a1400a402380a2044200ac67f000e173c2948111003e10643178445097e00540058280803f002423680e8802b0d6452c4009800e035c004808e802710640364009800e004c013805f002a111c5518a9f005600a400483af089214a408a80f3072602f2004c009048216e4073836306ca087401185350bd21a140778cca802b03ac02f80150b42168c2d38071021a079c10e8543027200ac01f8017003a0a9c079401580ca018c09c4013800e0ac40098015003e01c40868bad1942096c2b180db18fd007e0038013002a016c5f280790b4202f414080851575005600381890bce0e4c08740138026111c54f81890aa2007c0828393022e00f2009c2b10ad6014c03d8071021a004c2b74007813200e400a8101000e045402980d8802b02640048241012e120400a805f01a203ac00285290a7e10647c9808d0cfa0aa45264015813200e4003809f0902005406a85d7175100e604a8005017a106422e8481097236fc06a40158902001406a8e2900a6393a003c099010e033400380950122018400a803903e2120400280d51c5201bc7274039807229ec75e826a802b10f421f801502a20e2404d8004802b002412081bb09020342003c0990562002412085b9019a001c21f8595193d001e04c8087002a0ac40038018802b3af41c885e6800f0264066805f00c203ac1588207010e026404b807703e20084154849305a2001c1b280151ed9033604c80270012033409c41178a520452018c2a70061045606a848100e203ca088c111088d00d601a83f31205044e11e80028223002c144410f804e01d2086c5db01d1030e14481c90082030a085c661000503fe23f80c881fb18440a28be8801706ec2e7802d001503ee27b800281f3175c2e740f784821b6407785c281eb327c3358ca280db01b42e74005800a071a079c005068103be00283cc8173001405c40ed800a287a075c005064103a6002829081cb00140e940e1800a06fa06fc0050301018e2ba8062805b00b424380050d12076a016c05100120264016808f0512087c1118c92805b002404c802d0012023a022cb4d17d60bc4631403b883239941bb84450076011205fc2a7017d03765bc85ed16ed00e601c813881b715dc03d827681b303841c6826e81af009c01640d5800a076a068c37b03b5033e2ba8036819b10f402485ce819700141be40c9800a0742063c00507d903168288002818702846b840c1825a064c17c843a817f013c01840bd883202a205ac51d1d6502ce01d804280db002404c806c8007001400140b1809e00da055c01d1f4e00c2054c04f08b900b6091802c814b046c01640a3823e00b204fc1210059009e013802c813b04f40164099819200b204bc0c700590256089802c8123045c016408f857200b203bc07700590236076802c811702fc0164089818a00b2043c0c100590216074802c81030454016407f80120c9a03ec1dd0acd01ee00484fe80f3002423e406f80120a3a036c0511425019600483ca80c700241a940618012032a02fc00907390176004826680b70024218405380120f0a028c009068d01161f483d280870fa41e7401d8812007201bc401003900c6201801c80570eec00e4029877e0072013c08f003900962cb801c803f0ffc00e401b89c6007200bc3e1003900560048414801f37dc0cc400785a213da002c02b003e0014003815d001e0dac0b0400f801e002400f80050626006c12e80170cb61084012400f803e00144fa801f000a001c0ae8149002a04340b74007802a001400f816f0a32001c14f8d8709b61c743628cfb00560024013800f02c2024c01489f50aca42d41d8804500f600c2014c02700560184002800f0126009c00b802b08d6002400a801f02de001c14f8d870e3a1b14189801b04ba00c401483c11a621e8c18e81370c7a381c194802c8053) (ReplayFast.packedGroup 5 0x3c400240178006005c12080510b6e0034001849501da30fa00bc0170db10046021808e801b004402b8575001a000c12080ed002f3e142e7401180a211dc008800500d2013c21a802c802301e403d856b0b4216944e780690009003600680110ad6088411380928023010c006805d0006023c008800100b20a042d082090515004602e808f001a01bc0018ca30022031c01a80170aee082402b8c71052e332200bc28118c6011408982e919620304809823103fe00a2008c05100ba023c0068241000607a419d80930b9e03942ba8f850c661b6483d809e801b173c0288477001a0a9c02e827900be01e4001801117ca015c02780ce80230a2c14683251f9a0814033801c801b003439d9070801b017c031805d04f202bc6c186f10b6a0904001804300a2005c23b83b1004e04e403d858b042e0a2a001c607001a163c2b68241095a1cec3788d830022088404a80af0086000c2da805d00da019403c8279060e0bec4e78009003603ec25283b100a2005e290904080070044006822101a602542b680890006273c04d80551cae200c2e74003800603e43154003802200341108095011200940e480a104560234303858f048212b439d8d83060e0bec2e7856d0c0e0a9c001861d012e002426380170042007c09a40038012000a008c227001b010c006862b00a211dc013801b003a119c02780e8801b003407c8064801b173c18280430482003419d8011011e179c2c5808d0112022c17d83070c0e004c01b8595100612b402a873b1b0600242f0810b003201dc0108685007500662f382311af61a1401c8d128027009c1538231007e0072008c05d01a60144048847708f604e406a85d700e10036021800d060a0254047805d1726011c867400d8086018404780950af617f400585fb043e401c02c8e570c56014401a848d0b9e149c00685e10106008a006c477017d002632880510b6e0682000c5f30146002402e82730b4e00040088c168003002402e827901b6169c13985f30bd2163c00c857500a6010c03a800d175a314c5b780b9000202ea006c0db00ba09cc0ee8231046e161c1af86810cea0c7c03f4009808617cc2f68081010a2db40518c9d008e002c1448041014231440a5858f03ba02ec1188237009601346bd8021178600340de8685063e004c00440858be6028c2f68081193a0294240809908ee175c04240a58086009a040c043011e011e2f685e9008e020453d8c3c8103010c2f685e90146011c2c780a501020e4c06e83af076633140dd83f700d203ca052c047014a086c0714047814617cc2f6814b193a0e4c1c682890afa011c08280430136009a051c04307e6)) (q (ReplayFast.packedGroup 4 0x3a001c02f00a2175c36c84d30a36122400686670b6e19440768f97001202d415387490762004407485dd009e000c0588031005608a402d807b03110046028800b0e0a01246f4803c801b01440058689218a031406f800d01d2103c008852708ee0122008c051048214842db86d901de1224504400d8bae014434482410a4216dc00590c501be031436c80ef091201cc504840d00d1002e00280070bae014400386890482148407286d901de3e5c23f8633001601ac04e8e8501c1002e05f80f1076212ea003c05108f60352001c53f09fa02a2000c001044e173c000858f001a090400180510b6e148400380c70c2212b439d86f119f6360c33684f500161b64269849d05e20884633400b9f0a138429383b10016040c03e40078bae0b9c006824100a216dc29080070002163c00186d901da03dc26984ad0e7633ec6c1849d001219b4065864d0dde1b5c36f80330592319c17b8cb2800f00040068221044e034a000c00d0482000c00b83b10b9e0004003806106e203dc6aa84e10a4e042c18180871725001e00880030482003400080170016173c00385e701ea17c462f8cc705e6031c19d8013003311dc0284001802e003400c800b002200040e440198b9e005c1d8800d0482000c030833b01ca165431987830db2355418180d3044a) (ReplayFast.packedGroup 1 0x7000a002c00186890002090400c82a7009e175c29f84fb0a023dd400a80c70c56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26545 : (runProg 6 (evenMask 217) (s26545,get4 s26545 0) p26545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h32 h40 h56 h60 h64 h78 h80 h84 h87 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u94 := (R u30 Z1519 30)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26545 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4532,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z971 84),Z5301,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1884 u104 104),(R (R Z7312 u16 16) u80 80),(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R u113 Z2934 113)⟩,⟨⟨Z178,Z4805,Z178,Z178⟩,⟨(R Z1142 u94 94),(R Z5653 u32 32),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u56 (R u40 Z2066 40) 56),Z7576,(R u56 (R u40 Z2066 40) 56),(R u56 (R u40 Z2066 40) 56)⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨Z353,Z4985,Z353,Z353⟩,⟨Z1343,Z5830,Z1343,Z1343⟩,(R u109 Z2317 109),Z3684⟩,⟨⟨Z559,(R Z5132 u78 78),Z559,Z559⟩,⟨(R u23 Z1583 23),(R (R Z6920 u16 16) u80 80),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u113 Z2604 113),Z4096⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4570 u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1030 84),Z5459,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u109 Z1931 109),(R (R Z7351 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2990⟩,⟨⟨(R u65 Z226 65),Z4847,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1161 23),Z5685,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2201,Z7679,Z2201,Z2201⟩,Z3339⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z5010,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1389,(R (R Z6245 u16 16) u80 80),Z1389,Z1389⟩,(R u45 Z2337 45),Z3762⟩,⟨⟨Z618,(R Z5159 u78 78),Z618,Z618⟩,⟨(R u128 Z1660 128),Z6967,(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u113 Z2708 113),(R Z4165 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4734,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1089 u87 87),Z5587,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1989,Z7411,Z1989,Z1989⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨Z277,Z4889,Z277,Z277⟩,⟨Z1254,Z5725,Z1254,Z1254⟩,⟨(R u107 Z2233 107),Z7815,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3439⟩,⟨⟨Z471,(R Z5061 u78 78),Z471,Z471⟩,⟨Z1445,Z6486,Z1445,Z1445⟩,(R u49 Z2505 49),Z3863⟩,⟨⟨(R Z746 u16 16),Z5217,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1771,(R (R Z7066 u16 16) u80 80),Z1771,Z1771⟩,Z2769,Z4364⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4762 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 Z1106 30),(R Z5609 u32 32),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R (R Z2047 u104 104) u111 111),Z7480,(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R u23 Z314 23),(R Z4927 u32 32),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1304,(R Z5763 u32 32),Z1304,Z1304⟩,(R u107 Z2269 107),Z3559⟩,⟨⟨(R Z510 u78 78),(R Z5096 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1515 u94 94),Z6811,(R Z1515 u94 94),(R Z1515 u94 94)⟩,Z2522,Z4004⟩,⟨⟨Z883,Z5256,Z883,Z883⟩,⟨(R u107 Z1819 107),(R Z7228 u28 28),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R (R Z2836 u87 87) u120 120),Z4461⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4547,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1017 84),(R Z5433 u32 32),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1888 u104 104),(R (R (R Z7322 u16 16) u28 28) u80 80),(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R u60 Z2947 60)⟩,⟨⟨(R u84 Z183 84),Z4826,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1147 u94 94),Z5657,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7613,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R u40 Z360 40),(R Z4992 u32 32),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1353,Z6018,Z1353,Z1353⟩,(R u109 Z2325 109),Z3713⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5139 u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1599,(R (R Z6928 u16 16) u80 80),Z1599,Z1599⟩,(R u113 Z2616 113),(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4596,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1034 84),(R Z5466 u32 32),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1949,(R (R (R Z7359 u16 16) u28 28) u80 80),Z1949,Z1949⟩,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z233 65),Z4852,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1165 23),Z5700,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2205,Z7685,Z2205,Z2205⟩,Z3357⟩,⟨⟨(R u65 Z434 65),(R Z5015 u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1397,(R (R (R Z6254 u16 16) u28 28) u80 80),Z1397,Z1397⟩,(R u109 Z2357 109),Z3771⟩,⟨⟨(R u45 Z633 45),(R Z5170 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6977,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2718 113),(R Z4170 u78 78)⟩⟩,⟨⟨⟨Z87,Z4740,Z87,Z87⟩,⟨(R Z1094 u87 87),Z5591,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1993 u104 104),Z7420,(R Z1993 u104 104),(R Z1993 u104 104)⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨Z289,(R Z4906 u78 78),Z289,Z289⟩,⟨Z1279,Z5733,Z1279,Z1279⟩,⟨(R u107 Z2240 107),Z7846,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3458⟩,⟨⟨Z478,(R Z5065 u78 78),Z478,Z478⟩,⟨(R u84 Z1453 84),Z6735,(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u113 Z2509 113),Z3873⟩,⟨⟨Z750,(R Z5237 u32 32),Z750,Z750⟩,⟨Z1776,(R (R Z7173 u16 16) u80 80),Z1776,Z1776⟩,Z2779,(R Z4429 u32 32)⟩⟩,⟨⟨⟨Z139,Z4771,Z139,Z139⟩,⟨(R u30 Z1112 30),(R Z5615 u32 32),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u40 Z2053 40),Z7499,(R u40 Z2053 40),(R u40 Z2053 40)⟩,(R u30 Z3165 30)⟩,⟨⟨Z330,Z4954,Z330,Z330⟩,⟨(R u30 Z1312 30),(R Z5772 u32 32),(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u107 Z2275 107),Z3575⟩,⟨⟨(R u43 Z521 43),(R Z5116 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u30 Z1524 30),Z6822,(R u30 Z1524 30),(R u30 Z1524 30)⟩,(R u49 Z2532 49),(R Z4012 u32 32)⟩,⟨⟨(R u84 Z920 84),Z5262,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1837,(R Z7255 u28 28),Z1837,Z1837⟩,(R u56 (R u40 Z2846 40) 56),(R Z4476 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4558 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1021 84),Z5438,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u45 Z1899 45),(R (R Z7329 u16 16) u80 80),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u84 Z187 84),Z4830,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u23 Z1152 23),(R Z5664 u32 32),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7644 u28 28),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨Z380,Z4996,Z380,Z380⟩,⟨(R Z1358 u94 94),(R (R Z6106 u16 16) u80 80),(R Z1358 u94 94),(R Z1358 u94 94)⟩,Z2329,Z3719⟩,⟨⟨Z594,(R Z5143 u78 78),Z594,Z594⟩,⟨(R u127 Z1605 127),Z6939,(R u127 Z1605 127),(R u127 Z1605 127)⟩,(R u60 (R u56 Z2633 56) 60),(R Z4145 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4656,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1038 84),Z5473,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1962,(R (R Z7373 u16 16) u80 80),Z1962,Z1962⟩,Z2999⟩,⟨⟨Z249,(R Z4859 u32 32),Z249,Z249⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z5711 u32 32),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨(R u43 Z2216 43),Z7725,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3375⟩,⟨⟨(R u65 Z446 65),Z5029,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,(R (R Z6266 u16 16) u80 80),Z1409,Z1409⟩,(R u109 Z2363 109),Z3828⟩,⟨⟨(R u109 Z660 109),(R Z5181 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1731,Z7027,Z1731,Z1731⟩,(R u113 Z2726 113),Z4210⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4749,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1098,(R Z5598 u32 32),Z1098,Z1098⟩,⟨Z2022,Z7430,Z2022,Z2022⟩,(R u45 Z3115 45)⟩,⟨⟨Z296,(R (R Z4911 u32 32) u78 78),Z296,Z296⟩,⟨Z1286,Z5745,Z1286,Z1286⟩,(R u43 Z2244 43),Z3464⟩,⟨⟨Z495,(R Z5071 u78 78),Z495,Z495⟩,⟨(R u30 Z1467 30),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u113 Z2513 113),Z3881⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z5241,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1780,(R (R (R Z7178 u16 16) u28 28) u80 80),Z1780,Z1780⟩,(R Z2783 u120 120),Z4444⟩⟩,⟨⟨⟨Z159,Z4775,Z159,Z159⟩,⟨Z1124,Z5626,Z1124,Z1124⟩,⟨(R u40 Z2058 40),Z7559,(R u40 Z2058 40),(R u40 Z2058 40)⟩,(R u128 Z3186 128)⟩,⟨⟨Z341,Z4961,Z341,Z341⟩,⟨(R u30 Z1324 30),Z5789,(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u45 Z2306 45),Z3613⟩,⟨⟨(R u107 Z545 107),(R Z5120 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u30 Z1528 30),(R Z6840 u28 28),(R u30 Z1528 30),(R u30 Z1528 30)⟩,(R u113 Z2552 113),Z4032⟩,⟨⟨(R u84 Z924 84),(R Z5269 u32 32),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1847,(R (R Z7296 u16 16) u80 80),Z1847,Z1847⟩,(R u56 (R u40 Z2856 40) 56),(R Z4514 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4565 u32 32),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1026 84),Z5449,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u109 Z1918 109),(R (R Z7338 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2978⟩,⟨⟨(R u1 Z200 1),Z4838,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1156 23),(R Z5670 u32 32),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2176,Z7665,Z2176,Z2176⟩,Z3324⟩,⟨⟨(R Z400 u80 80),Z5003,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1385 u28 28),(R (R Z6234 u16 16) u80 80),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u45 Z2333 45),Z3756⟩,⟨⟨(R Z614 u80 80),(R (R Z5150 u32 32) u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u127 Z1614 127),Z6959,(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u84 Z2670 84),(R (R Z4151 u32 32) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4688,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1057 23),Z5486,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1979,(R (R Z7388 u16 16) u80 80),Z1979,Z1979⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨Z268,(R Z4863 u32 32),Z268,Z268⟩,⟨(R u84 Z1239 84),Z5718,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u107 Z2228 107),(R Z7749 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3432⟩,⟨⟨Z460,Z5045,Z460,Z460⟩,⟨Z1440,Z6302,Z1440,Z1440⟩,(R u45 (R u43 Z2395 43) 45),Z3858⟩,⟨⟨(R u30 Z677 30),(R Z5212 u32 32),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1755,(R (R Z7060 u16 16) u80 80),Z1755,Z1755⟩,(R u56 Z2749 56),Z4236⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4756 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1102,Z5602,Z1102,Z1102⟩,⟨Z2041,(R Z7445 u28 28),Z2041,Z2041⟩,(R u109 Z3139 109)⟩,⟨⟨Z300,Z4922,Z300,Z300⟩,⟨Z1296,(R Z5756 u32 32),Z1296,Z1296⟩,(R u60 (R u43 Z2248 43) 60),Z3495⟩,⟨⟨Z505,(R (R Z5092 u32 32) u78 78),Z505,Z505⟩,⟨Z1506,Z6788,Z1506,Z1506⟩,(R u113 Z2517 113),Z3990⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5248 u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1789 43),Z7191,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2787,Z4449⟩⟩,⟨⟨⟨Z174,Z4801,Z174,Z174⟩,⟨Z1131,Z5636,Z1131,Z1131⟩,⟨(R u40 Z2062 40),Z7571,(R u40 Z2062 40),(R u40 Z2062 40)⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z349 u87 87),(R Z4981 u32 32),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1336,Z5809,Z1336,Z1336⟩,(R u45 Z2312 45),Z3641⟩,⟨⟨(R u107 Z554 107),(R Z5127 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 Z1538 30),Z6878,(R u30 Z1538 30),(R u30 Z1538 30)⟩,(R u113 Z2556 113),(R Z4081 u32 32)⟩,⟨⟨Z936,(R Z5275 u32 32),Z936,Z936⟩,⟨Z1866,(R (R Z7305 u16 16) u80 80),Z1866,Z1866⟩,(R u49 Z2902 49),Z4524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4536,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z972 84),Z5305,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1885 u104 104),(R (R Z7317 u16 16) u80 80),(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u84 Z179 84),Z4806,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1143 u94 94),Z5654,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u40 Z2067 40),Z7584,(R u40 Z2067 40),(R u40 Z2067 40)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z354,Z4986,Z354,Z354⟩,⟨Z1347,Z5845,Z1347,Z1347⟩,(R u109 Z2322 109),Z3707⟩,⟨⟨Z565,(R Z5133 u78 78),Z565,Z565⟩,⟨Z1584,(R (R (R Z6922 u16 16) u28 28) u80 80),Z1584,Z1584⟩,(R u113 Z2605 113),Z4100⟩⟩,⟨⟨⟨Z35,(R Z4572 u32 32),Z35,Z35⟩,⟨(R u84 Z1031 84),Z5462,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z1936 109),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2991⟩,⟨⟨(R u65 Z227 65),(R Z4849 u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1162 23),Z5687,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2202,Z7680,Z2202,Z2202⟩,Z3351⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z5012 u32 32),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1390,(R (R Z6246 u16 16) u80 80),Z1390,Z1390⟩,(R u45 Z2338 45),Z3763⟩,⟨⟨(R u45 Z622 45),(R Z5160 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u128 Z1669 128),Z6968,(R u128 Z1669 128),(R u128 Z1669 128)⟩,(R u113 Z2712 113),(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4736,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1090 u87 87),(R Z5588 u32 32),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z1990 u104 104),(R Z7413 u28 28),(R Z1990 u104 104),(R Z1990 u104 104)⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨Z283,Z4892,Z283,Z283⟩,⟨Z1255,Z5726,Z1255,Z1255⟩,⟨(R u107 Z2234 107),Z7823,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3451⟩,⟨⟨Z472,(R Z5062 u78 78),Z472,Z472⟩,⟨(R u84 Z1447 84),Z6501,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u113 Z2506 113),Z3864⟩,⟨⟨(R Z747 u16 16),Z5220,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1772,Z7114,Z1772,Z1772⟩,Z2770,Z4422⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4763 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 Z1109 30),(R Z5610 u32 32),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R Z2048 u111 111),Z7481,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u23 Z317 23),Z4931,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1305,(R Z5766 u32 32),Z1305,Z1305⟩,(R u107 Z2270 107),Z3560⟩,⟨⟨(R Z511 u78 78),(R Z5097 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1516 u94 94),Z6813,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u49 Z2526 49),Z4006⟩,⟨⟨(R Z906 u20 20),(R Z5258 u32 32),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u107 Z1828 107),Z7233,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u56 Z2841 56),Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4548,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1018 84),Z5434,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1889 u104 104),(R (R Z7324 u16 16) u80 80),(R Z1889 u104 104),(R Z1889 u104 104)⟩,(R u60 Z2949 60)⟩,⟨⟨(R u84 Z184 84),Z4827,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u23 Z1149 23),Z5658,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7623,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z365,Z4993,Z365,Z365⟩,⟨(R Z1354 u94 94),(R (R Z6038 u16 16) u80 80),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u109 Z2326 109),Z3715⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5140 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1601,Z6933,Z1601,Z1601⟩,(R u113 Z2617 113),(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4604,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1035 84),(R Z5467 u32 32),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1950,(R (R (R Z7360 u16 16) u28 28) u80 80),Z1950,Z1950⟩,(R Z2995 u124 124)⟩,⟨⟨(R u65 Z237 65),Z4853,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1167 23),(R Z5708 u32 32),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2206,(R Z7689 u28 28),Z2206,Z2206⟩,Z3363⟩,⟨⟨(R u65 Z437 65),(R Z5016 u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1398,(R (R Z6261 u16 16) u80 80),Z1398,Z1398⟩,(R u109 Z2358 109),Z3773⟩,⟨⟨(R u45 Z634 45),(R Z5172 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6978,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2719 113),(R Z4171 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z4741 u32 32),Z88,Z88⟩,⟨Z1095,Z5592,Z1095,Z1095⟩,⟨Z1994,(R Z7424 u28 28),Z1994,Z1994⟩,Z3105⟩,⟨⟨Z292,(R Z4908 u78 78),Z292,Z292⟩,⟨Z1281,Z5736,Z1281,Z1281⟩,⟨(R (R u107 Z2241 107) u111 111),Z7849,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3460⟩,⟨⟨Z484,(R Z5066 u78 78),Z484,Z484⟩,⟨(R u84 Z1456 84),Z6736,(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u113 Z2510 113),Z3874⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5238,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1777,(R (R Z7175 u16 16) u80 80),Z1777,Z1777⟩,Z2780,(R Z4430 u32 32)⟩⟩,⟨⟨⟨Z141,Z4772,Z141,Z141⟩,⟨(R u30 Z1113 30),Z5619,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u40 Z2054 40),Z7508,(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R u30 Z3176 30)⟩,⟨⟨Z331,Z4955,Z331,Z331⟩,⟨(R u30 Z1313 30),(R Z5774 u32 32),(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u107 Z2277 107),Z3578⟩,⟨⟨(R u43 Z522 43),(R (R Z5117 u32 32) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u30 Z1525 30),Z6824,(R u30 Z1525 30),(R u30 Z1525 30)⟩,(R u113 Z2549 113),Z4016⟩,⟨⟨(R u84 Z921 84),Z5263,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u40 Z1838 40),Z7285,(R u40 Z1838 40),(R u40 Z1838 40)⟩,(R u56 Z2847 56),Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4560 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1022 84),Z5441,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u45 Z1904 45),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u60 Z2962 60)⟩,⟨⟨Z189,Z4832,Z189,Z189⟩,⟨(R u23 Z1153 23),(R Z5665 u32 32),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7647 u28 28),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3317⟩,⟨⟨Z382,Z4997,Z382,Z382⟩,⟨(R Z1359 u94 94),(R (R Z6170 u16 16) u80 80),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u45 Z2330 45),Z3722⟩,⟨⟨Z605,(R Z5146 u78 78),Z605,Z605⟩,⟨(R u127 Z1608 127),Z6941,(R u127 Z1608 127),(R u127 Z1608 127)⟩,(R u60 (R u56 Z2639 56) 60),(R Z4148 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4668,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1039 84),Z5479,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1968,(R (R Z7374 u16 16) u80 80),Z1968,Z1968⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z261,(R Z4860 u32 32),Z261,Z261⟩,⟨(R u56 (R u23 Z1211 23) 56),(R Z5712 u32 32),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨(R u43 Z2224 43),Z7728,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3399⟩,⟨⟨(R u65 Z449 65),Z5030,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1410,(R (R Z6274 u16 16) u80 80),Z1410,Z1410⟩,(R Z2381 u78 78),Z3830⟩,⟨⟨(R u109 Z663 109),(R Z5185 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1742,Z7031,Z1742,Z1742⟩,Z2731,Z4212⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4751 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1099,Z5599,Z1099,Z1099⟩,⟨Z2034,Z7431,Z2034,Z2034⟩,(R u45 Z3125 45)⟩,⟨⟨(R Z297 u78 78),(R Z4915 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1287,(R Z5753 u32 32),Z1287,Z1287⟩,(R u60 (R u43 Z2245 43) 60),Z3465⟩,⟨⟨Z499,(R Z5089 u78 78),Z499,Z499⟩,⟨(R u30 Z1468 30),(R (R Z6771 u16 16) u80 80),(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R u113 Z2514 113),Z3974⟩,⟨⟨(R Z776 u111 111),Z5242,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1781,(R (R Z7180 u16 16) u80 80),Z1781,Z1781⟩,(R Z2784 u120 120),Z4445⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4778,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1125,Z5627,Z1125,Z1125⟩,⟨(R u56 (R u40 Z2059 40) 56),Z7564,(R u56 (R u40 Z2059 40) 56),(R u56 (R u40 Z2059 40) 56)⟩,Z3189⟩,⟨⟨Z344,Z4964,Z344,Z344⟩,⟨(R u30 Z1325 30),Z5791,(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u45 Z2308 45),Z3620⟩,⟨⟨(R u107 Z547 107),(R Z5121 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 Z1529 30),Z6865,(R u30 Z1529 30),(R u30 Z1529 30)⟩,(R u113 Z2553 113),Z4044⟩,⟨⟨Z926,(R Z5270 u32 32),Z926,Z926⟩,⟨(R u40 Z1849 40),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u40 Z1849 40),(R u40 Z1849 40)⟩,(R u56 (R u40 Z2859 40) 56),(R Z4516 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4566 u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1027 84),Z5452,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u109 Z1924 109),(R (R Z7339 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2979⟩,⟨⟨Z218,(R Z4839 u32 32),Z218,Z218⟩,⟨(R u23 Z1157 23),Z5674,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2177,Z7668,Z2177,Z2177⟩,Z3325⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5004,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1386,(R (R Z6238 u16 16) u80 80),Z1386,Z1386⟩,(R u45 Z2334 45),Z3758⟩,⟨⟨Z615,(R (R Z5151 u32 32) u78 78),Z615,Z615⟩,⟨(R u127 Z1617 127),(R Z6961 u28 28),(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R (R Z2675 u120 120) u124 124),(R (R Z4152 u32 32) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4702,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1058 23),Z5492,(R u23 Z1058 23),(R u23 Z1058 23)⟩,⟨Z1986,(R (R Z7389 u16 16) u80 80),Z1986,Z1986⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨Z270,(R Z4866 u32 32),Z270,Z270⟩,⟨Z1241,Z5719,Z1241,Z1241⟩,⟨(R u107 Z2229 107),(R Z7759 u28 28),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3433⟩,⟨⟨Z463,Z5049,Z463,Z463⟩,⟨(R u84 Z1441 84),Z6466,(R u84 Z1441 84),(R u84 Z1441 84)⟩,Z2435,Z3859⟩,⟨⟨(R u30 Z688 30),Z5213,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1768,(R (R Z7063 u16 16) u80 80),Z1768,Z1768⟩,(R u56 Z2750 56),Z4246⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4757 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u30 Z1103 30),Z5603,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R (R Z2043 u104 104) u111 111),(R Z7451 u28 28),(R (R Z2043 u104 104) u111 111),(R (R Z2043 u104 104) u111 111)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u23 Z308 23),Z4924,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1299,(R Z5759 u32 32),Z1299,Z1299⟩,(R u43 Z2249 43),Z3496⟩,⟨⟨(R Z506 u78 78),(R Z5093 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1507,Z6789,Z1507,Z1507⟩,(R u113 Z2518 113),Z3992⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5249,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1807,(R Z7192 u28 28),Z1807,Z1807⟩,(R u56 (R u23 Z2797 23) 56),Z4450⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4802,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1134,Z5638,Z1134,Z1134⟩,⟨(R u56 (R u40 Z2063 40) 56),Z7573,(R u56 (R u40 Z2063 40) 56),(R u56 (R u40 Z2063 40) 56)⟩,(R u128 (R u127 Z3238 127) 128)⟩,⟨⟨(R Z350 u87 87),Z4982,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1337,Z5818,Z1337,Z1337⟩,(R u109 Z2314 109),Z3642⟩,⟨⟨(R u107 Z556 107),(R (R Z5128 u32 32) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1539 30),(R (R Z6885 u16 16) u80 80),(R u30 Z1539 30),(R u30 Z1539 30)⟩,(R u113 Z2557 113),(R Z4082 u32 32)⟩,⟨⟨(R u23 Z953 23),Z5283,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1877,(R (R Z7307 u16 16) u80 80),Z1877,Z1877⟩,(R u113 Z2921 113),Z4526⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4545,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z988 u87 87),Z5431,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1886 u104 104),(R (R Z7320 u16 16) u80 80),(R Z1886 u104 104),(R Z1886 u104 104)⟩,Z2942⟩,⟨⟨Z180,Z4807,Z180,Z180⟩,⟨(R Z1145 u94 94),Z5655,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u56 (R u40 Z2068 40) 56),Z7608,(R u56 (R u40 Z2068 40) 56),(R u56 (R u40 Z2068 40) 56)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z356,Z4989,Z356,Z356⟩,⟨Z1348,Z5855,Z1348,Z1348⟩,(R u109 Z2323 109),Z3708⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5136 u78 78),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u23 Z1586 23),(R (R Z6924 u16 16) u80 80),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u113 Z2613 113),Z4104⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4582 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1032 84),(R Z5464 u32 32),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1939,(R (R (R Z7355 u16 16) u28 28) u80 80),Z1939,Z1939⟩,Z2992⟩,⟨⟨(R u65 Z231 65),Z4850,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1163 23),Z5693,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2203,Z7682,Z2203,Z2203⟩,Z3352⟩,⟨⟨(R u1 Z414 1),(R Z5013 u32 32),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1391,(R (R Z6247 u16 16) u80 80),Z1391,Z1391⟩,(R u45 Z2339 45),Z3764⟩,⟨⟨(R u45 Z628 45),(R Z5163 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1672 u80 80) u94 94),Z6974,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,(R u113 Z2713 113),(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4738,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1091 u87 87),Z5589,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1991 u104 104),Z7418,(R Z1991 u104 104),(R Z1991 u104 104)⟩,(R u60 (R Z3076 u28 28) 60)⟩,⟨⟨Z285,Z4896,Z285,Z285⟩,⟨Z1267,Z5730,Z1267,Z1267⟩,⟨(R u107 Z2238 107),Z7827,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3452⟩,⟨⟨Z475,(R (R Z5063 u32 32) u78 78),Z475,Z475⟩,⟨(R u84 Z1450 84),(R (R Z6715 u16 16) u80 80),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u113 Z2507 113),Z3866⟩,⟨⟨(R Z748 u16 16),Z5235,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1774,(R Z7129 u28 28),Z1774,Z1774⟩,Z2777,Z4424⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4766 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u30 Z1110 30),(R Z5611 u32 32),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u40 Z2051 40),Z7483,(R u40 Z2051 40),(R u40 Z2051 40)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u23 Z320 23),Z4935,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1306,(R Z5768 u32 32),Z1306,Z1306⟩,(R u107 Z2272 107),Z3561⟩,⟨⟨Z512,(R Z5100 u78 78),Z512,Z512⟩,⟨(R Z1517 u94 94),Z6814,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u49 Z2529 49),Z4008⟩,⟨⟨(R Z907 u20 20),Z5259,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u107 Z1830 107),Z7236,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u56 (R u40 Z2843 40) 56),Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4554 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1019 84),Z5435,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1890,(R (R Z7327 u16 16) u80 80),Z1890,Z1890⟩,(R u60 Z2957 60)⟩,⟨⟨Z185,(R Z4828 u32 32),Z185,Z185⟩,⟨(R u23 Z1150 23),Z5661,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7628,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R u40 Z366 40),Z4994,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1355 u94 94),Z6054,(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u109 Z2327 109),Z3716⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5141 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u127 Z1602 127),Z6934,(R u127 Z1602 127),(R u127 Z1602 127)⟩,Z2626,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4632,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1036 84),(R Z5468 u32 32),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u40 Z1956 40),(R (R Z7370 u16 16) u80 80),(R u40 Z1956 40),(R u40 Z1956 40)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z239 65),Z4854,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1168 23),(R Z5709 u32 32),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u43 Z2213 43),(R Z7695 u28 28),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3370⟩,⟨⟨(R u65 Z440 65),(R Z5019 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,(R (R Z6262 u16 16) u80 80),Z1407,Z1407⟩,(R u109 Z2360 109),Z3774⟩,⟨⟨(R u109 Z657 109),(R Z5176 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6979,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2720 113),(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4745,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1096,Z5593,Z1096,Z1096⟩,⟨(R Z1995 u104 104),Z7427,(R Z1995 u104 104),(R Z1995 u104 104)⟩,(R u45 Z3111 45)⟩,⟨⟨(R Z294 u78 78),(R Z4909 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1283,Z5738,Z1283,Z1283⟩,Z2242,Z3462⟩,⟨⟨Z488,(R Z5067 u78 78),Z488,Z488⟩,⟨(R Z1462 u124 124),Z6740,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2511 113),Z3875⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5239,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1778,(R (R Z7176 u16 16) u80 80),Z1778,Z1778⟩,(R Z2781 u120 120),(R Z4431 u32 32)⟩⟩,⟨⟨⟨Z146,Z4773,Z146,Z146⟩,⟨Z1114,Z5620,Z1114,Z1114⟩,⟨(R u56 (R u40 Z2055 40) 56),Z7510,(R u56 (R u40 Z2055 40) 56),(R u56 (R u40 Z2055 40) 56)⟩,(R Z3179 u64 64)⟩,⟨⟨Z333,(R Z4956 u32 32),Z333,Z333⟩,⟨(R u30 Z1314 30),(R Z5777 u32 32),(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R Z2294 u124 124),Z3598⟩,⟨⟨(R u43 Z531 43),(R Z5118 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 Z1526 30),Z6825,(R u30 Z1526 30),(R u30 Z1526 30)⟩,(R u113 Z2550 113),Z4024⟩,⟨⟨(R u84 Z922 84),Z5266,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u40 Z1843 40),(R (R Z7294 u16 16) u80 80),(R u40 Z1843 40),(R u40 Z1843 40)⟩,(R u56 (R u40 Z2852 40) 56),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4562 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1023 84),(R Z5444 u32 32),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u45 Z1905 45),(R (R Z7335 u16 16) u80 80),(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2965⟩,⟨⟨Z194,Z4833,Z194,Z194⟩,⟨(R u23 Z1154 23),(R Z5666 u32 32),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2155,(R Z7648 u28 28),Z2155,Z2155⟩,Z3319⟩,⟨⟨Z385,Z5000,Z385,Z385⟩,⟨(R Z1383 u28 28),Z6174,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u45 Z2331 45),Z3733⟩,⟨⟨(R Z612 u80 80),(R (R Z5148 u32 32) u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1610,Z6942,Z1610,Z1610⟩,(R u60 (R u56 Z2645 56) 60),(R (R Z4149 u32 32) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4674,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1040 84),Z5482,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1975,(R (R Z7375 u16 16) u80 80),Z1975,Z1975⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨Z262,(R Z4861 u32 32),Z262,Z262⟩,⟨(R u56 Z1217 56),(R Z5715 u32 32),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u43 Z2225 43),(R Z7745 u28 28),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3403⟩,⟨⟨Z455,Z5034,Z455,Z455⟩,⟨Z1411,(R (R Z6278 u16 16) u80 80),Z1411,Z1411⟩,(R u45 (R u43 Z2383 43) 45),Z3842⟩,⟨⟨(R u109 Z664 109),Z5209,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1753,(R (R Z7056 u16 16) u80 80),Z1753,Z1753⟩,Z2734,(R Z4214 u32 32)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4753 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u30 Z1100 30),Z5600,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2035,(R Z7434 u28 28),Z2035,Z2035⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨(R Z298 u78 78),(R Z4916 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1292,(R Z5754 u32 32),Z1292,Z1292⟩,(R u43 Z2246 43),Z3467⟩,⟨⟨Z500,(R Z5090 u78 78),Z500,Z500⟩,⟨(R u30 Z1470 30),Z6780,(R u30 Z1470 30),(R u30 Z1470 30)⟩,(R u113 Z2515 113),Z3976⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5245,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1782,(R (R Z7184 u16 16) u80 80),Z1782,Z1782⟩,Z2785,Z4447⟩⟩,⟨⟨⟨Z172,Z4782,Z172,Z172⟩,⟨Z1127,Z5630,Z1127,Z1127⟩,⟨(R u40 Z2060 40),(R Z7568 u28 28),(R u40 Z2060 40),(R u40 Z2060 40)⟩,(R u128 Z3195 128)⟩,⟨⟨(R Z347 u87 87),Z4979,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u30 Z1326 30),Z5796,(R u30 Z1326 30),(R u30 Z1326 30)⟩,(R u45 Z2309 45),Z3632⟩,⟨⟨(R u107 Z548 107),(R Z5122 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u30 Z1536 30),Z6874,(R u30 Z1536 30),(R u30 Z1536 30)⟩,(R u113 Z2554 113),Z4064⟩,⟨⟨Z927,(R Z5271 u32 32),Z927,Z927⟩,⟨(R u40 Z1850 40),(R (R Z7299 u16 16) u80 80),(R u40 Z1850 40),(R u40 Z1850 40)⟩,(R (R u56 Z2862 56) u64 64),Z4517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4567 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1028 84),Z5455,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u109 Z1925 109),(R (R Z7340 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2982⟩,⟨⟨(R u65 Z221 65),Z4840,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1159 23),Z5678,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2178,Z7669,Z2178,Z2178⟩,Z3327⟩,⟨⟨(R Z402 u104 104),Z5006,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1387,(R (R Z6241 u16 16) u80 80),Z1387,Z1387⟩,(R u45 Z2335 45),Z3759⟩,⟨⟨(R Z616 u80 80),(R (R Z5152 u32 32) u78 78),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1619 u87 87),Z6963,(R Z1619 u87 87),(R Z1619 u87 87)⟩,Z2681,(R Z4160 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4704,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,Z5497,Z1076,Z1076⟩,⟨Z1987,(R (R Z7392 u16 16) u80 80),Z1987,Z1987⟩,(R u107 Z3045 107)⟩,⟨⟨Z273,Z4868,Z273,Z273⟩,⟨(R u84 Z1244 84),Z5720,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u107 Z2230 107),(R Z7761 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3434⟩,⟨⟨Z466,(R Z5058 u78 78),Z466,Z466⟩,⟨Z1442,Z6474,Z1442,Z1442⟩,(R (R Z2458 u16 16) u64 64),Z3860⟩,⟨⟨(R Z693 u16 16),Z5214,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1769,(R (R Z7064 u16 16) u80 80),Z1769,Z1769⟩,Z2759,Z4248⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4758 u32 32) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u30 Z1104 30),Z5606,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R (R Z2044 u104 104) u111 111),Z7469,(R (R Z2044 u104 104) u111 111),(R (R Z2044 u104 104) u111 111)⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨Z309,Z4925,Z309,Z309⟩,⟨Z1301,(R Z5761 u32 32),Z1301,Z1301⟩,(R u60 (R u43 Z2250 43) 60),Z3553⟩,⟨⟨(R Z507 u78 78),(R Z5094 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1513 u94 94),Z6806,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u113 Z2519 113),Z4000⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5252,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1815 107),Z7197,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u127 Z2827 127),Z4451⟩⟩,⟨⟨⟨Z176,(R Z4803 u32 32),Z176,Z176⟩,⟨Z1137,Z5641,Z1137,Z1137⟩,⟨(R u40 Z2064 40),Z7574,(R u40 Z2064 40),(R u40 Z2064 40)⟩,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨(R Z351 u87 87),Z4983,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1341,Z5823,Z1341,Z1341⟩,(R u109 Z2315 109),Z3651⟩,⟨⟨(R u107 Z557 107),(R Z5129 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R u30 Z1540 30) u32 32),(R (R Z6917 u16 16) u80 80),(R (R u30 Z1540 30) u32 32),(R (R u30 Z1540 30) u32 32)⟩,(R u113 Z2558 113),(R Z4083 u32 32)⟩,⟨⟨(R u23 Z954 23),Z5286,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1878,(R (R Z7308 u16 16) u80 80),Z1878,Z1878⟩,(R u113 Z2924 113),Z4528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4546,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1016 84),Z5432,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1887,(R (R Z7321 u16 16) u80 80),Z1887,Z1887⟩,Z2946⟩,⟨⟨(R u84 Z181 84),Z4811,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1146 u94 94),Z5656,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u56 (R u40 Z2069 40) 56),Z7610,(R u56 (R u40 Z2069 40) 56),(R u56 (R u40 Z2069 40) 56)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z359,Z4991,Z359,Z359⟩,⟨Z1349,(R (R Z5966 u16 16) u80 80),Z1349,Z1349⟩,(R u109 Z2324 109),Z3710⟩,⟨⟨(R Z587 u16 16),(R (R Z5138 u32 32) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u23 Z1589 23),(R (R Z6925 u16 16) u80 80),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u113 Z2614 113),Z4116⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4584 u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1033 84),(R Z5465 u32 32),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1943,(R (R (R Z7358 u16 16) u28 28) u80 80),Z1943,Z1943⟩,(R Z2993 u124 124)⟩,⟨⟨(R u65 Z232 65),Z4851,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1164 23),Z5696,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2204,Z7683,Z2204,Z2204⟩,Z3353⟩,⟨⟨Z429,(R Z5014 u32 32),Z429,Z429⟩,⟨Z1393,(R (R (R Z6253 u16 16) u28 28) u80 80),Z1393,Z1393⟩,(R u109 Z2356 109),Z3765⟩,⟨⟨(R u45 Z631 45),(R Z5166 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6975,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2714 113),(R Z4169 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4739,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1093,Z5590,Z1093,Z1093⟩,⟨(R Z1992 u104 104),Z7419,(R Z1992 u104 104),(R Z1992 u104 104)⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨Z286,(R Z4904 u78 78),Z286,Z286⟩,⟨Z1276,Z5732,Z1276,Z1276⟩,⟨(R u107 Z2239 107),Z7844,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3454⟩,⟨⟨Z477,(R Z5064 u78 78),Z477,Z477⟩,⟨Z1451,(R (R Z6732 u16 16) u80 80),Z1451,Z1451⟩,(R u113 Z2508 113),Z3868⟩,⟨⟨(R Z749 u16 16),Z5236,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1775,(R Z7135 u28 28),Z1775,Z1775⟩,Z2778,Z4426⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4769,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1111,(R Z5612 u32 32),Z1111,Z1111⟩,⟨(R u56 (R u40 Z2052 40) 56),Z7484,(R u56 (R u40 Z2052 40) 56),(R u56 (R u40 Z2052 40) 56)⟩,Z3158⟩,⟨⟨Z328,Z4953,Z328,Z328⟩,⟨Z1307,(R Z5769 u32 32),Z1307,Z1307⟩,(R u107 Z2273 107),Z3572⟩,⟨⟨(R u43 Z519 43),(R Z5115 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1518,Z6821,Z1518,Z1518⟩,(R u49 Z2530 49),(R Z4010 u32 32)⟩,⟨⟨Z908,Z5260,Z908,Z908⟩,⟨Z1833,Z7246,Z1833,Z1833⟩,(R u56 Z2844 56),(R Z4474 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4556 u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1020 84),Z5437,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u45 Z1892 45),(R (R Z7328 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u60 Z2958 60)⟩,⟨⟨(R u84 Z186 84),Z4829,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u23 Z1151 23),(R Z5663 u32 32),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7630,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u128 Z3306 128)⟩,⟨⟨(R Z374 u16 16),Z4995,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1356 u94 94),Z6086,(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R (R u109 Z2328 109) u111 111),Z3718⟩,⟨⟨Z593,(R Z5142 u78 78),Z593,Z593⟩,⟨Z1604,(R Z6936 u28 28),Z1604,Z1604⟩,Z2628,(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4652,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1037 84),(R Z5471 u32 32),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u40 Z1959 40),(R (R Z7372 u16 16) u80 80),(R u40 Z1959 40),(R u40 Z1959 40)⟩,(R Z2998 u124 124)⟩,⟨⟨Z247,Z4857,Z247,Z247⟩,⟨Z1201,(R Z5710 u32 32),Z1201,Z1201⟩,⟨(R u43 Z2214 43),Z7708,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3373⟩,⟨⟨(R u65 Z443 65),Z5027,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1408,(R (R Z6263 u16 16) u80 80),Z1408,Z1408⟩,(R u109 Z2361 109),Z3813⟩,⟨⟨(R u109 Z659 109),(R Z5178 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6996 u28 28),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2725 113),(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4746,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u30 Z1097 30),Z5596,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1996,Z7429,Z1996,Z1996⟩,(R u45 Z3113 45)⟩,⟨⟨(R Z295 u78 78),(R Z4910 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1284,Z5741,Z1284,Z1284⟩,(R u43 Z2243 43),Z3463⟩,⟨⟨Z489,(R Z5068 u78 78),Z489,Z489⟩,⟨Z1466,(R (R Z6767 u16 16) u80 80),Z1466,Z1466⟩,(R u113 Z2512 113),Z3878⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5240,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1779,(R (R Z7177 u16 16) u80 80),Z1779,Z1779⟩,(R Z2782 u120 120),(R Z4432 u32 32)⟩⟩,⟨⟨⟨Z152,(R Z4774 u32 32),Z152,Z152⟩,⟨(R u30 Z1115 30),Z5623,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u56 (R u40 Z2057 40) 56),(R Z7523 u28 28),(R u56 (R u40 Z2057 40) 56),(R u56 (R u40 Z2057 40) 56)⟩,(R u128 Z3185 128)⟩,⟨⟨Z335,Z4960,Z335,Z335⟩,⟨Z1317,(R Z5781 u32 32),Z1317,Z1317⟩,(R u45 Z2301 45),Z3601⟩,⟨⟨(R u107 Z542 107),(R Z5119 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u30 Z1527 30),Z6826,(R u30 Z1527 30),(R u30 Z1527 30)⟩,(R u113 Z2551 113),Z4028⟩,⟨⟨(R u84 Z923 84),(R Z5268 u32 32),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u40 Z1844 40),(R (R Z7295 u16 16) u80 80),(R u40 Z1844 40),(R u40 Z1844 40)⟩,(R u56 Z2853 56),Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4564 u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1024 84),Z5448,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u45 Z1910 45),(R (R Z7336 u16 16) u80 80),(R u45 Z1910 45),(R u45 Z1910 45)⟩,Z2971⟩,⟨⟨(R u1 Z195 1),Z4836,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1155 23),(R Z5667 u32 32),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2175,(R Z7650 u28 28),Z2175,Z2175⟩,Z3321⟩,⟨⟨Z391,(R Z5002 u32 32),Z391,Z391⟩,⟨(R Z1384 u28 28),Z6186,(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u45 Z2332 45),Z3735⟩,⟨⟨(R Z613 u80 80),(R (R Z5149 u32 32) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u127 Z1611 127),Z6943,(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R u84 Z2664 84),(R (R Z4150 u32 32) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4676,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1041 84),Z5483,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1976,(R (R Z7379 u16 16) u80 80),Z1976,Z1976⟩,(R u107 Z3041 107)⟩,⟨⟨Z267,(R Z4862 u32 32),Z267,Z267⟩,⟨(R u84 Z1238 84),Z5717,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u107 Z2226 107),(R Z7746 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3412⟩,⟨⟨Z459,Z5042,Z459,Z459⟩,⟨Z1412,(R (R Z6282 u16 16) u80 80),Z1412,Z1412⟩,(R u45 (R u43 Z2393 43) 45),Z3854⟩,⟨⟨(R Z665 u78 78),Z5210,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1754,(R (R (R Z7058 u16 16) u28 28) u80 80),Z1754,Z1754⟩,(R u56 Z2748 56),(R Z4216 u32 32)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4755 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1101,Z5601,Z1101,Z1101⟩,⟨Z2038,Z7442,Z2038,Z2038⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z299 u78 78),(R Z4919 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1293,(R Z5755 u32 32),Z1293,Z1293⟩,(R u43 Z2247 43),Z3491⟩,⟨⟨Z501,(R Z5091 u78 78),Z501,Z501⟩,⟨(R u30 Z1471 30),Z6786,(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R u113 Z2516 113),(R Z3980 u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5247,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1784,(R (R Z7186 u16 16) u80 80),Z1784,Z1784⟩,(R Z2786 u120 120),Z4448⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4800,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1128,Z5632,Z1128,Z1128⟩,⟨(R u56 (R u40 Z2061 40) 56),Z7570,(R u56 (R u40 Z2061 40) 56),(R u56 (R u40 Z2061 40) 56)⟩,(R u128 Z3198 128)⟩,⟨⟨Z348,Z4980,Z348,Z348⟩,⟨Z1335,Z5797,Z1335,Z1335⟩,(R u45 Z2311 45),Z3635⟩,⟨⟨(R u107 Z551 107),(R Z5125 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 Z1537 30),Z6875,(R u30 Z1537 30),(R u30 Z1537 30)⟩,(R u113 Z2555 113),Z4072⟩,⟨⟨Z934,(R Z5272 u32 32),Z934,Z934⟩,⟨(R u40 Z1856 40),(R (R Z7303 u16 16) u80 80),(R u40 Z1856 40),(R u40 Z1856 40)⟩,Z2893,Z4519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4568 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1029 84),Z5458,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u109 Z1930 109),(R (R Z7345 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2989⟩,⟨⟨(R u65 Z225 65),Z4843,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1160 23),Z5681,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2197,Z7678,Z2197,Z2197⟩,Z3328⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z5007,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1388,(R (R Z6242 u16 16) u80 80),Z1388,Z1388⟩,(R u45 Z2336 45),Z3760⟩,⟨⟨(R Z617 u80 80),(R (R Z5155 u32 32) u78 78),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u128 Z1658 128),Z6966,(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R u49 Z2688 49),(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4733 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,Z5501,Z1077,Z1077⟩,⟨Z1988,(R (R Z7393 u16 16) u80 80),Z1988,Z1988⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z276,Z4881,Z276,Z276⟩,⟨(R (R Z1251 u87 87) u120 120),Z5723,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u107 Z2232 107),(R Z7764 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3437⟩,⟨⟨Z470,(R Z5060 u78 78),Z470,Z470⟩,⟨(R u84 Z1444 84),Z6478,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R (R (R Z2483 u80 80) u104 104) u111 111),Z3861⟩,⟨⟨Z724,Z5216,Z724,Z724⟩,⟨Z1770,(R (R Z7065 u16 16) u80 80),Z1770,Z1770⟩,Z2768,Z4362⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4759 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1105,(R Z5608 u32 32),Z1105,Z1105⟩,⟨(R (R Z2046 u104 104) u111 111),Z7479,(R (R Z2046 u104 104) u111 111),(R (R Z2046 u104 104) u111 111)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R u23 Z310 23),Z4926,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1302,(R Z5762 u32 32),Z1302,Z1302⟩,(R u60 (R u43 Z2252 43) 60),Z3557⟩,⟨⟨(R Z508 u78 78),(R Z5095 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1514 u94 94),Z6810,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u113 Z2521 113),Z4002⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5253,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1818 107),Z7200,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u127 Z2830 127),Z4452⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4804,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1140,Z5645,Z1140,Z1140⟩,⟨(R u56 (R u40 Z2065 40) 56),Z7575,(R u56 (R u40 Z2065 40) 56),(R u56 (R u40 Z2065 40) 56)⟩,(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨(R Z352 u87 87),Z4984,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1342,Z5826,Z1342,Z1342⟩,(R u109 Z2316 109),Z3672⟩,⟨⟨(R u107 Z558 107),(R Z5130 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1572,(R (R Z6919 u16 16) u80 80),Z1572,Z1572⟩,(R u113 Z2602 113),(R Z4084 u32 32)⟩,⟨⟨(R u84 Z970 84),Z5298,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1879,(R (R (R Z7310 u16 16) u28 28) u80 80),Z1879,Z1879⟩,(R u113 Z2928 113),Z4530⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26545 ok26545)
