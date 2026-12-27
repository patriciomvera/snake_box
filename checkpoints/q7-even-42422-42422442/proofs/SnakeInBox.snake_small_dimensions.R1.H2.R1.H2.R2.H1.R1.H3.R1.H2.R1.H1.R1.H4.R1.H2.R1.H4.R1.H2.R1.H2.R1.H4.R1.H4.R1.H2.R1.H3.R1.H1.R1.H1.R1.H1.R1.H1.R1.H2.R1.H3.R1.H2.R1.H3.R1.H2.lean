import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s31255 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131952334995484) (lf 57349) (lf 57349)) (node (lf 15906250917) (lf 1116992774421282856) (lf 15906250917) (lf 15906250917)) (node (lf 1008921229322191048) (lf 10738581518) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16846348531)) (node (node (lf 11476770955) (lf 123158390030432) (lf 11476770955) (lf 11476770955)) (node (lf 1107989974220161190) (lf 139654889193596) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 794719) (lf 104466222415934) (lf 794719) (lf 794719)) (lf 2072701)) (node (node (lf 12282159239) (lf 1134999473395925020) (lf 12282159239) (lf 12282159239)) (node (lf 15369576645) (lf 9150593972437638709312) (lf 15369576645) (lf 15369576645)) (node (lf 16577847527) (lf 114360618450986) (lf 16577847527) (lf 16577847527)) (lf 3309861)) (node (node (lf 8412526037914533249156) (lf 8264898036627138740254) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121510062301381) (lf 6493884492663606050824) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726093) (lf 1044949475376562256) (lf 15906726093) (lf 15906726093)) (lf 3490145))) (node (node (node (lf 7158066364012550996100) (lf 1008895937332641822) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583703081) (lf 105565196386356) (lf 7583703081) (lf 7583703081)) (node (lf 729111) (lf 127552879132686) (lf 729111) (lf 729111)) (lf 16712114405)) (node (node (lf 5301854223) (lf 1080973874818842696) (lf 5301854223) (lf 5301854223)) (node (lf 12953559221) (lf 8855355988668131672116) (lf 12953559221) (lf 12953559221)) (node (lf 1013431976714698912) (lf 8560036937906308562980) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 2089087)) (node (node (lf 10671579275) (lf 927840484519739420) (lf 10671579275) (lf 10671579275)) (node (lf 44535120437257) (lf 9372081006510169096264) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404841) (lf 12617908272) (lf 132506789404841) (lf 132506789404841)) (lf 3227955)) (node (node (lf 22542605918217) (lf 8855247890182446678046) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028331806735) (lf 8560036922513145774088) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503521126143666995278) (lf 130855037943876) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3342701))) (node (node (node (lf 11074117765) (lf 1080956277062393896) (lf 11074117765) (lf 11074117765)) (node (lf 1089971177395601554) (lf 109964048269376) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120967257) (lf 96766955749396) (lf 8120967257) (lf 8120967257)) (lf 16712130791)) (node (node (lf 5436219405) (lf 1135030264486920288) (lf 5436219405) (lf 5436219405)) (node (lf 1144019871287656606) (lf 1117002670965456968) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990891) (lf 1044938478649671716) (lf 1990891) (lf 1990891)) (lf 3252619)) (node (node (lf 105014166282395) (lf 1008911876090232860) (lf 105014166282395) (lf 105014166282395)) (node (lf 128106595131529) (lf 9396019212) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855486620552901755048) (lf 855787295239290930) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3506497)) (node (node (lf 57727649128457) (lf 9150449838557864919070) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092016033906830) (lf 720654015100207116) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129856946257) (lf 3473785))) (node (node (node (lf 7305658333200028598407) (lf 16643981379) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702322573477) (lf 138552156323916) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056395) (lf 129752305074196) (lf 2056395) (lf 2056395)) (lf 136905708437736)) (node (node (lf 12147925139) (lf 918821190502694940) (lf 12147925139) (lf 12147925139)) (node (lf 869299194305052832) (lf 8855337980866691924032) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15638241445) (lf 846774597621006374) (lf 15638241445) (lf 15638241445)) (lf 3293461)) (node (node (lf 319523) (lf 1117005965339246620) (lf 319523) (lf 319523)) (node (lf 15772246155) (lf 14966718512) (lf 15772246155) (lf 15772246155)) (node (lf 16846250155) (lf 13153894456) (lf 16846250155) (lf 16846250155)) (lf 3490125)) (node (node (lf 1044931881915941000) (lf 9372062969021915398174) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7583965261) (lf 936825693676175372) (lf 7583965261) (lf 7583965261)) (lf 132507192074417) (lf 3473791)))) (node (node (node (node (lf 1138821) (lf 139648916504604) (lf 1138821) (lf 1138821)) (node (lf 12684927117) (lf 8265006128515753967656) (lf 12684927117) (lf 12684927117)) (node (lf 1080987069898653896) (lf 91268994875406) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 2007157)) (node (node (lf 13624270987) (lf 139651064447102) (lf 13624270987) (lf 13624270987)) (node (lf 9076653868811560468630) (lf 1008906384169500724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 936856485370658884) (lf 1843423) (lf 1843423)) (lf 139105067245805)) (node (node (lf 10805747849) (lf 12885426204) (lf 10805747849) (lf 10805747849)) (node (lf 1630279) (lf 9372026958916594040896) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 8560090987698906873904) (lf 15503777959) (lf 15503777959)) (lf 3227943)) (node (node (lf 10847144904496058220550) (lf 105563719991326) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 121510062301325) (lf 6493893499862860808200) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104396091597) (lf 1062977068025610344) (lf 139104396091597) (lf 139104396091597)) (lf 3228003))) (node (node (node (lf 4630585349) (lf 1116999920575774750) (lf 4630585349) (lf 4630585349)) (node (lf 16174686377) (lf 131953475846196) (lf 16174686377) (lf 16174686377)) (node (lf 778263) (lf 103364831641620) (lf 778263) (lf 778263)) (lf 139104664461493)) (node (node (lf 927828394254614662) (lf 1144024269602144328) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 138551351550132) (lf 9371873829932193398836) (lf 138551351550132) (lf 138551351550132)) (node (lf 876647) (lf 792723698129174564) (lf 876647) (lf 876647)) (lf 14093884494345342271550)) (node (node (lf 1279072873654468628) (lf 1144013269854748700) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 99135754491495030974873608) (lf 8855446073854818779212) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 136905372803301) (lf 8707800048277673082928) (lf 136905372803301) (lf 136905372803301)) (lf 3227961)) (node (node (lf 57727649128487) (lf 900819991636017182) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644900102929432590) (lf 8560081958509419560968) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192058063) (lf 127557308317776) (lf 132507192058063) (lf 132507192058063)) (lf 3342703))) (node (node (node (lf 13221798021) (lf 1491107) (lf 13221798021) (lf 13221798021)) (node (lf 64325255864371) (lf 131954281152576) (lf 64325255864371) (lf 64325255864371)) (node (lf 761883) (lf 103364025581588) (lf 761883) (lf 761883)) (lf 17114783975)) (node (node (lf 1225023082331226120) (lf 1135039060579942512) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1581121) (lf 1135019268498227276) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 104464611000356) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326217)) (node (node (lf 105014032031887) (lf 1144019866924613660) (lf 105014032031887) (lf 105014032031887)) (node (lf 1044945627757707400) (lf 14966439950) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976939) (lf 104465550524466) (lf 7449976939) (lf 7449976939)) (lf 3195205)) (node (node (lf 128104447402149) (lf 8855337962174994251806) (lf 128104447402149) (lf 128104447402149)) (node (lf 62127843434573) (lf 78074720927756) (lf 62127843434573) (lf 62127843434573)) (lf 62129856716849) (lf 3219847))) (node (node (node (lf 11342520455) (lf 17047249022) (lf 11342520455) (lf 11342520455)) (node (lf 134702859460757) (lf 136353267253326) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510321741) (lf 11007164452) (lf 6510321741) (lf 6510321741)) (lf 16712106216)) (node (node (lf 1482901) (lf 1116979577059786780) (lf 1482901) (lf 1482901)) (node (lf 106115489988768) (lf 7600977398250670227520) (lf 106115489988768) (lf 106115489988768)) (node (lf 16443547845) (lf 882808892198256678) (lf 16443547845) (lf 16443547845)) (lf 3473693)) (node (node (lf 1368227) (lf 1117015860944044060) (lf 1368227) (lf 1368227)) (node (lf 59928820162629) (lf 127558314950712) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930667) (lf 1071984262045827128) (lf 68727060930667) (lf 68727060930667)) (lf 3440975)) (node (node (lf 128654337392778) (lf 105564391079976) (lf 128654337392778) (lf 128654337392778)) (node (lf 7584096337) (lf 104463000387596) (lf 7584096337) (lf 7584096337)) (lf 132507057660081) (lf 107212987154460)))) (node (node (node (node (lf 1138823) (lf 810737553727979550) (lf 1138823) (lf 1138823)) (node (lf 1062952877965000868) (lf 7527172394363048755240) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 16376365252) (lf 96766553096206) (lf 16376365252) (lf 16376365252)) (lf 139104933028083)) (node (node (lf 1155085) (lf 1116998271643877440) (lf 1155085) (lf 1155085)) (node (lf 66524816023593) (lf 7600923348458071916596) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843297) (lf 13959954512) (lf 1843297) (lf 1843297)) (lf 139104664527037)) (node (node (lf 10738647176) (lf 15033171996) (lf 10738647176) (lf 10738647176)) (node (lf 15503794375) (lf 7600977402648716738632) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642281) (lf 103365904629808) (lf 66528037642281) (lf 66528037642281)) (lf 3195179)) (node (node (lf 819747502366670982) (lf 131951999451166) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8707854109071898132676) (lf 103364831543304) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484325) (lf 1071986466303623276) (lf 16980484325) (lf 16980484325)) (lf 3211625))) (node (node (node (lf 2483200005) (lf 11275624488) (lf 2483200005) (lf 2483200005)) (node (lf 1466419) (lf 12886392896) (lf 1466419) (lf 1466419)) (node (lf 1827015) (lf 846766899831537684) (lf 1827015) (lf 1827015)) (lf 2023543)) (node (node (lf 1006739465) (lf 1117004870861127756) (lf 1006739465) (lf 1006739465)) (node (lf 69823350956063) (lf 900825490804768832) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925349) (lf 846774597486788644) (lf 1925349) (lf 1925349)) (lf 140204578824383)) (node (node (lf 1302559) (lf 113261912113180) (lf 1302559) (lf 1302559)) (node (lf 114912455614661) (lf 9372062995410194464846) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835899561) (lf 8781695110963702595632) (lf 136904835899561) (lf 136904835899561)) (lf 3440955)) (node (node (lf 31339370061861) (lf 1116992773750194206) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912858267791) (lf 936852085713534984) (lf 114912858267791) (lf 114912858267791)) (node (lf 9372026984762366017742) (lf 134154378182736) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3482023))) (node (node (node (lf 9597689991) (lf 13423370312) (lf 9597689991) (lf 9597689991)) (node (lf 31339638464533) (lf 123158724870216) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608356753915930) (lf 1098981673104474132) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2039929)) (node (node (lf 12013707411) (lf 1144050657881211000) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028280) (lf 1117015865104990304) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047258149) (lf 129753378816036) (lf 7047258149) (lf 7047258149)) (lf 3293453)) (node (node (lf 8191210140627843072142) (lf 1144024264971190300) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5302231115) (lf 122606552809508) (lf 5302231115) (lf 5302231115)) (node (lf 7449960491) (lf 134152364916786) (lf 7449960491) (lf 7449960491)) (lf 3342661)) (node (node (lf 97318121808009) (lf 8855355976573503766558) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436465225) (lf 936836692819181580) (lf 5436465225) (lf 5436465225)) (lf 62129454063665) (lf 3441021))) (node (node (node (lf 13490266249) (lf 1080962877555081268) (lf 13490266249) (lf 13490266249)) (node (lf 1098981675319574676) (lf 136354475212896) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6241755165) (lf 11409817642) (lf 6241755165) (lf 6241755165)) (lf 1024123)) (node (node (lf 1237139) (lf 100066832744476) (lf 1237139) (lf 1237139)) (node (lf 1630403) (lf 9298077853035035983936) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 114360350015526) (lf 1892455) (lf 1892455)) (lf 3408159)) (node (node (lf 10773348927599102173218) (lf 1135039055815114780) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 100344237589254090412032012) (lf 14966833214) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429734148749317144652) (lf 16375513144) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3359067)) (node (node (lf 15906250923) (lf 131952670539816) (lf 15906250923) (lf 15906250923)) (node (lf 123709085573321) (lf 8707908114877520871436) (lf 123709085573321) (lf 123709085573321)) (lf 8892402629997261095088) (lf 12215148572)))) (node (node (node (node (lf 1204363) (lf 878307491057238046) (lf 1204363) (lf 1204363)) (node (lf 1062952877964951692) (lf 9298167911833444024360) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 134155184144532) (lf 12617629710) (lf 134155184144532) (lf 134155184144532)) (lf 16443662517)) (node (node (lf 13758472331) (lf 918844280247222307) (lf 13758472331) (lf 13758472331)) (node (lf 4228276267) (lf 9298023803242437673012) (lf 4228276267) (lf 4228276267)) (node (lf 1585320401457348688) (lf 16375873652) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1139548161054572732)) (node (node (lf 237595) (lf 17046683676) (lf 237595) (lf 237595)) (node (lf 15503777927) (lf 9371873840927309676616) (lf 15503777927) (lf 15503777927)) (node (lf 108807751488355205487820840) (lf 11811618864) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3178801)) (node (node (lf 1035927981061849222) (lf 819754098831556638) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854107422429315212) (lf 8560027915313891016712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 134153170223166) (lf 1957999) (lf 1957999)) (lf 3178861))) (node (node (node (lf 10000343173) (lf 864783498371137576) (lf 10000343173) (lf 10000343173)) (node (lf 819754100241744018) (lf 16107618416) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1630359) (lf 846773496901402644) (lf 1630359) (lf 1630359)) (lf 8523800691)) (node (node (lf 5435940873) (lf 1008919579315667022) (lf 5435940873) (lf 5435940873)) (node (lf 140200686117023) (lf 1116998272918945856) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925351) (lf 1044925280483213348) (lf 1925351) (lf 1925351)) (lf 1148555359906676926)) (node (node (lf 10551960982613777367054) (lf 139650191573020) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 114912455614601) (lf 9372081032898448162936) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789159081) (lf 130853695766576) (lf 132506789159081) (lf 132506789159081)) (lf 3375425)) (node (node (lf 57728185999397) (lf 7527136360068471586846) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092566125297862) (lf 127552476479496) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144046262788341966) (lf 134155988795496) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3375481))) (node (node (node (lf 11208351879) (lf 15033983072) (lf 11208351879) (lf 11208351879)) (node (lf 11363716797751741415444) (lf 113263388508236) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1810587) (lf 114359142055956) (lf 1810587) (lf 1810587)) (lf 13872496543863466033208)) (node (node (lf 801725406134829203) (lf 810734797835190300) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 106115691421873) (lf 1144052856032051324) (lf 106115691421873) (lf 106115691421873)) (node (lf 6778560549) (lf 792724797640802342) (lf 6778560549) (lf 6778560549)) (lf 3457297)) (node (node (lf 123708011454623) (lf 1117004865827602460) (lf 123708011454623) (lf 123708011454623)) (node (lf 15772262603) (lf 14966636582) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 130854501072952) (lf 15906726059) (lf 15906726059)) (lf 3490121)) (node (node (lf 792726454291169416) (lf 9298086841542593069086) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 53331750395977) (lf 93467883945996) (lf 53331750395977) (lf 53331750395977)) (lf 132507192107241) (lf 3359103))) (node (node (node (lf 2885787659) (lf 107215270101056) (lf 2885787659) (lf 2885787659)) (node (lf 105015642841239) (lf 138554572243056) (lf 105015642841239) (lf 105015642841239)) (node (lf 16980386013) (lf 103366039699506) (lf 16980386013) (lf 16980386013)) (lf 16980599019)) (node (node (lf 10671546515) (lf 927833887449874460) (lf 10671546515) (lf 10671546515)) (node (lf 11953940559313576148996) (lf 9150512907644345892928) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927463) (lf 97867943788586) (lf 16040927463) (lf 16040927463)) (lf 3178789)) (node (node (lf 15369314469) (lf 1144052852273938460) (lf 15369314469) (lf 15369314469)) (node (lf 114912724082885) (lf 15973736558) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057873101) (lf 1098982775300456510) (lf 132507057873101) (lf 132507057873101)) (lf 3375457)) (node (node (lf 12684976269) (lf 7084360464600666636328) (lf 12684976269) (lf 12684976269)) (node (lf 132505178579145) (lf 134149814779916) (lf 132505178579145) (lf 132505178579145)) (lf 7852679219) (lf 112161125400604))))) (node (node (node (node (node (lf 90117) (lf 131954482479132) (lf 90117) (lf 90117)) (node (lf 12685025421) (lf 1144014372185554984) (lf 12685025421) (lf 12685025421)) (node (lf 1080978823360118984) (lf 846766899428884494) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16577880243)) (node (node (lf 13624254603) (lf 136352529563768) (lf 13624254603) (lf 13624254603)) (node (lf 1107989974220161174) (lf 864791196093382708) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778319) (lf 134153036365940) (lf 778319) (lf 778319)) (lf 1711436586065756252)) (node (node (lf 10805764245) (lf 1144006672784883740) (lf 10805764245) (lf 10805764245)) (node (lf 15369609413) (lf 9371954901322555981888) (lf 15369609413) (lf 15369609413)) (node (lf 16040911047) (lf 127554758180906) (lf 16040911047) (lf 16040911047)) (lf 3326245)) (node (node (lf 1324080283297005574) (lf 9297915704756752678942) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 130306155323589) (lf 846753704886501384) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091621) (lf 1062963873886077008) (lf 139104396091621) (lf 139104396091621)) (lf 3514795))) (node (node (node (lf 872488965) (lf 1008913529518686238) (lf 872488965) (lf 872488965)) (node (lf 7583834161) (lf 112162266251316) (lf 7583834161) (lf 7583834161)) (node (lf 680007) (lf 129751902421006) (lf 680007) (lf 680007)) (lf 136905641205941)) (node (node (lf 113810124955787) (lf 1117002671837872200) (lf 113810124955787) (lf 113810124955787)) (node (lf 139101174472885) (lf 9371864822732938641460) (lf 139101174472885) (lf 139101174472885)) (node (lf 123709958095008) (lf 91270471270436) (lf 123709958095008) (lf 123709958095008)) (lf 14093884496544902529118)) (node (node (lf 86871821664394) (lf 1008905279020367900) (lf 86871821664394) (lf 86871821664394)) (node (lf 57729259970569) (lf 8265069198701746569292) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915977) (lf 104465416306736) (lf 136904835915977) (lf 136904835915977)) (lf 3309875)) (node (node (lf 57727112241189) (lf 9297969747952281223198) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929465414) (lf 91268592222216) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735787) (lf 8707908152260916215888) (lf 140203907735787) (lf 140203907735787)) (lf 3162479))) (node (node (node (lf 13221601413) (lf 1144021519011135528) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 112163071557696) (lf 1482805) (lf 1482805)) (node (lf 8120901705) (lf 801722101290909716) (lf 8120901705) (lf 8120901705)) (lf 16712130743)) (node (node (lf 5436219401) (lf 1144037463741677664) (lf 5436219401) (lf 5436219401)) (node (lf 139650863194270) (lf 1135017069474971720) (lf 139650863194270) (lf 139650863194270)) (node (lf 1925315) (lf 1071960076413943844) (lf 1925315) (lf 1925315)) (lf 3318163)) (node (node (lf 88521357582479) (lf 1080969471201902620) (lf 88521357582479) (lf 88521357582479)) (node (lf 128107132035209) (lf 122606285078542) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150634525732254580904) (lf 1044938479589195826) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3522881)) (node (node (lf 57728185999369) (lf 9298023791147809767454) (lf 57728185999369) (lf 57728185999369)) (node (lf 1712209) (lf 6493893502061884063756) (lf 1712209) (lf 1712209)) (lf 62129856946225) (lf 3506553))) (node (node (node (lf 1122313) (lf 16644595832) (lf 1122313) (lf 1122313)) (node (lf 134702322573461) (lf 139651667968076) (lf 134702322573461) (lf 134702322573461)) (node (lf 1663131) (lf 134150351650836) (lf 1663131) (lf 1663131)) (lf 16712122612)) (node (node (lf 1220755) (lf 927828389891653660) (lf 1220755) (lf 1220755)) (node (lf 106115624304816) (lf 9150485886046581620800) (lf 106115624304816) (lf 106115624304816)) (node (lf 16443613413) (lf 103365233541158) (lf 16443613413) (lf 16443613413)) (lf 3375389)) (node (node (lf 352291) (lf 1135020364117164060) (lf 352291) (lf 352291)) (node (lf 8634004080183119200394) (lf 103366039068722) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 1098992666072973368) (lf 15772246187) (lf 15772246187)) (lf 3539277)) (node (node (lf 1400875) (lf 9372080983420424912926) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 9395699724) (lf 62128917192777) (lf 62128917192777)) (lf 132507191877809) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 139651063988252) (lf 1204357) (lf 1204357)) (node (lf 15906349221) (lf 8855301938875533361192) (lf 15906349221) (lf 15906349221)) (node (lf 16443482309) (lf 93468018163726) (lf 16443482309) (lf 16443482309)) (lf 68727597867123)) (node (node (lf 11476885643) (lf 900825489529700416) (lf 11476885643) (lf 11476885643)) (node (lf 35737953542185) (lf 1116992775226589236) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827023) (lf 13154648132) (lf 1827023) (lf 1827023)) (lf 139105067245757)) (node (node (lf 87970997764232) (lf 13422362652) (lf 87970997764232) (lf 87970997764232)) (node (lf 5302198343) (lf 9298276011418640646208) (lf 5302198343) (lf 5302198343)) (node (lf 9076870068535266164902) (lf 8707664940288851722288) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260711)) (node (node (lf 100616656707719) (lf 109961766567966) (lf 100616656707719) (lf 100616656707719)) (node (lf 130306155323533) (lf 846754804398145544) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980517101) (lf 1071984267280367720) (lf 16980517101) (lf 16980517101)) (lf 3309923))) (node (node (node (lf 1409392645) (lf 1134996726899245086) (lf 1409392645) (lf 1409392645)) (node (lf 16174817457) (lf 136351522422836) (lf 16174817457) (lf 16174817457)) (node (lf 974919) (lf 10738630676) (lf 974919) (lf 974919)) (lf 16980549813)) (node (node (lf 113259295359110) (lf 927853686511222860) (lf 113259295359110) (lf 113259295359110)) (node (lf 1564735) (lf 9150666023434607001652) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 8560081973902582349860) (lf 942183) (lf 942183)) (lf 115457101795695841518534718)) (node (node (lf 1279072873654468620) (lf 105565330604060) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 99135754527523827993837576) (lf 9372062994310682837068) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132506789388489) (lf 8781587024572645507120) (lf 132506789388489) (lf 132506789388489)) (lf 3277113)) (node (node (lf 31338833174537) (lf 918834390145531934) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644899552838074382) (lf 96766150443016) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203907735759) (lf 8781713142954398154832) (lf 140203907735759) (lf 140203907735759)) (lf 3375473))) (node (node (node (lf 1105927) (lf 1597622) (lf 1105927) (lf 1105927)) (node (lf 29140480991253) (lf 136352327729216) (lf 29140480991253) (lf 29140480991253)) (node (lf 1007691) (lf 1098959680723943444) (lf 1007691) (lf 1007691)) (lf 17114783927)) (node (node (lf 1225023082331209736) (lf 1144046259834699888) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 35738356228145) (lf 1144026467752984652) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876069) (lf 107763145932836) (lf 1876069) (lf 1876069)) (lf 3178765)) (node (node (lf 105014031999119) (lf 918844280247222300) (lf 105014031999119) (lf 105014031999119)) (node (lf 1044949476249747592) (lf 122608298491966) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8255283307) (lf 8707908135768241799218) (lf 8255283307) (lf 8255283307)) (lf 3227973)) (node (node (lf 97318121824393) (lf 9150485867354883948574) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436465229) (lf 81373255860236) (lf 5436465229) (lf 5436465229)) (lf 62129722695761) (lf 3375485))) (node (node (node (lf 13490004103) (lf 107214598996020) (lf 13490004103) (lf 13490004103)) (node (lf 134702322458773) (lf 138552290541646) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389402717) (lf 103365234393126) (lf 8389402717) (lf 8389402717)) (lf 2056315)) (node (node (lf 12147925125) (lf 1134993975837704220) (lf 12147925125) (lf 12147925125)) (node (lf 565315) (lf 8265060184905422045248) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 1044938478783889446) (lf 16443547813) (lf 16443547813)) (lf 3490077)) (node (node (lf 1400995) (lf 1135030259721961500) (lf 1400995) (lf 1400995)) (node (lf 44535388872717) (lf 1826872) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 15570108472) (lf 68727060930637) (lf 68727060930637)) (lf 3457359)) (node (node (lf 11879669925) (lf 112161460944936) (lf 11879669925) (lf 11879669925)) (node (lf 114912858317001) (lf 107761535320076) (lf 114912858317001) (lf 114912858317001)) (lf 132506789224625) (lf 1335324)))) (node (node (node (node (lf 1204359) (lf 878300893987373086) (lf 1204359) (lf 1204359)) (node (lf 1062946280492531852) (lf 8855355982071061905448) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14765555860) (lf 9529917454) (lf 14765555860) (lf 14765555860)) (lf 16712114419)) (node (node (lf 1946263557) (lf 1116999922857476160) (lf 1946263557) (lf 1946263557)) (node (lf 1405158271937314856) (lf 8265006135112823734324) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 12986944728738600517712) (lf 15570567272) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 139104664395965)) (node (node (lf 10738630792) (lf 16107044892) (lf 10738630792) (lf 10738630792)) (node (lf 13490512007) (lf 8265060189303468556360) (lf 13490512007) (lf 13490512007)) (node (lf 62129453998121) (lf 1044931877552980016) (lf 62129453998121) (lf 62129453998121)) (lf 3244331)) (node (node (lf 1035927981128999074) (lf 136350046027806) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8117504253868195217548) (lf 10738532360) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 15839232108) (lf 15906676941) (lf 15906676941)) (lf 3228009))) (node (node (node (lf 4630683653) (lf 13087604776) (lf 4630683653) (lf 4630683653)) (node (lf 11289920812058490978322) (lf 13691699276) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 2023647) (lf 9002749779680795328532) (lf 2023647) (lf 2023647)) (lf 8121147507)) (node (node (lf 3288457229) (lf 1135019267223158860) (lf 3288457229) (lf 3288457229)) (node (lf 8523341855) (lf 918839889314283584) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 9002812838871671652388) (lf 1990885) (lf 1990885)) (lf 140204310388927)) (node (node (lf 10551960965571011592206) (lf 123157516910620) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128106595147973) (lf 9372081009808703979598) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 127555160834096) (lf 128108474212521) (lf 128108474212521)) (lf 3506491)) (node (node (lf 26940786647049) (lf 1135007172259708958) (lf 26940786647049) (lf 26940786647049)) (node (lf 131405666967695) (lf 12617580552) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144046262788374758) (lf 8781713156148537688168) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3506545))) (node (node (node (lf 11208302727) (lf 13691805772) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864357) (lf 136352864600136) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827037) (lf 12617678868) (lf 1827037) (lf 1827037)) (lf 66528306077753)) (node (node (lf 10403111059) (lf 1144052856904466556) (lf 10403111059) (lf 10403111059)) (node (lf 175926223028272) (lf 1135030263614505056) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852630117) (lf 130852890460196) (lf 7852630117) (lf 7852630117)) (lf 3375377)) (node (node (lf 8191210140077751713934) (lf 927853678659469340) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5167996939) (lf 103365099544612) (lf 5167996939) (lf 5167996939)) (node (lf 16040960235) (lf 104466221613112) (lf 16040960235) (lf 16040960235)) (lf 3375433)) (node (node (lf 128104984289445) (lf 9298077834343338311710) (lf 128104984289445) (lf 128104984289445)) (node (lf 62128917192783) (lf 10738565132) (lf 62128917192783) (lf 62128917192783)) (lf 13577312605488510795824) (lf 3473789))) (node (node (node (lf 900812293645844612) (lf 1080971125033140276) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1098977826827436180) (lf 138553498501216) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8389369885) (lf 801737501433020464) (lf 8389369885) (lf 8389369885)) (lf 1040507)) (node (node (lf 1302679) (lf 864783491727163420) (lf 1302679) (lf 1302679)) (node (lf 1663171) (lf 9371864829330008408128) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 127554489745446) (lf 7449944167) (lf 7449944167)) (lf 3473695)) (node (node (lf 10773348921001831055364) (lf 1144046255204073500) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100344827885064449117683724) (lf 1071979320820219984) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429788191944845590604) (lf 1044939579771912254) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3391835)) (node (node (lf 12684976293) (lf 136350717116456) (lf 12684976293) (lf 12684976293)) (node (lf 132505178595529) (lf 127552744914956) (lf 132505178595529) (lf 132505178595529)) (lf 1085498367919390896) (lf 13087719452)))) (node (node (node (node (lf 1335435) (lf 900809546275553310) (lf 1335435) (lf 1335435)) (node (lf 1450033) (lf 9371954888128416448552) (lf 1450033) (lf 1450033)) (node (lf 729171) (lf 8781505941087655018510) (lf 729171) (lf 729171)) (lf 139104933028069)) (node (node (lf 13758472325) (lf 918844288233209928) (lf 13758472325) (lf 13758472325)) (node (lf 1414197357364789274) (lf 9371810779537410097204) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 1585320401457315920) (lf 6494001601647080685604) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1139548160517701820)) (node (node (lf 253979) (lf 100067638149148) (lf 253979) (lf 253979)) (node (lf 8486430125394151096454) (lf 8855446071655795523656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807456308923179341512744) (lf 936852088397889584) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211569)) (node (node (lf 1384489) (lf 7084360459103108497438) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898083468) (lf 90169080578056) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856929871) (lf 114362363281476) (lf 62129856929871) (lf 62129856929871)) (lf 3195245))) (node (node (node (lf 11074084997) (lf 878307491728326696) (lf 11074084997) (lf 11074084997)) (node (lf 1089971177462849698) (lf 16644489336) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 2023575) (lf 8560081965106489327636) (lf 2023575) (lf 2023575)) (lf 8523800679)) (node (node (lf 5436219407) (lf 1135020366734786638) (lf 5436219407) (lf 5436219407)) (node (lf 140200551833759) (lf 1135012671428460608) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990887) (lf 1098968476816965668) (lf 1990887) (lf 1990887)) (lf 1148553160883421374)) (node (node (lf 86441664369572064459407374) (lf 900825483422728220) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128106595147913) (lf 87970326142988) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835670185) (lf 134152230699056) (lf 136904835670185) (lf 136904835670185)) (lf 3408193)) (node (node (lf 57727112224777) (lf 7600923336363444011038) (lf 57727112224777) (lf 57727112224777)) (node (lf 8191291231262545068174) (lf 129751499767816) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144045712696983758) (lf 130857722298476) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3408249))) (node (node (node (lf 13355835527) (lf 16107724912) (lf 13355835527) (lf 13355835527)) (node (lf 103915996995733) (lf 123158993305676) (lf 103915996995733) (lf 103915996995733)) (node (lf 1827019) (lf 8707908119275567382548) (lf 1827019) (lf 1827019)) (lf 13872496543862660726840)) (node (node (lf 1220629) (lf 100066161573916) (lf 1220629) (lf 1220629)) (node (lf 106115691421857) (lf 7527172407557188288576) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906709733) (lf 846773498109362214) (lf 15906709733) (lf 15906709733)) (lf 3522833)) (node (node (lf 15101075617) (lf 1144026463994478620) (lf 15101075617) (lf 15101075617)) (node (lf 13758980235) (lf 14966669354) (lf 13758980235) (lf 13758980235)) (node (lf 16846282987) (lf 134153036005432) (lf 16846282987) (lf 16846282987)) (lf 3375437)) (node (node (lf 1044931881915957412) (lf 9298239963929923944478) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5436448841) (lf 846773496364531724) (lf 5436448841) (lf 5436448841)) (lf 132507192107217) (lf 3383707))) (node (node (node (lf 2885804043) (lf 109964250497096) (lf 2885804043) (lf 2885804043)) (node (lf 135802505322675) (lf 139654083887216) (lf 135802505322675) (lf 135802505322675)) (node (lf 1810637) (lf 11946688562) (lf 1810637) (lf 1810637)) (lf 17114816755)) (node (node (lf 12282159251) (lf 1008898681950502940) (lf 12282159251) (lf 12282159251)) (node (lf 11953940561512599404548) (lf 9298086860234290741312) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577798375) (lf 11408965674) (lf 16577798375) (lf 16577798375)) (lf 3195173)) (node (node (lf 12148056197) (lf 92369580261406) (lf 12148056197) (lf 12148056197)) (node (lf 130306155323595) (lf 16376389748) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175177963) (lf 12752224318) (lf 16175177963) (lf 16175177963)) (lf 3408225)) (node (node (lf 15906201741) (lf 9150395800859894513704) (lf 15906201741) (lf 15906201741)) (node (lf 132506252353741) (lf 792721504877281294) (lf 132506252353741) (lf 132506252353741)) (lf 16577896691) (lf 112163272884252))))) (node (node (node (node (node (lf 90119) (lf 136352529055772) (lf 90119) (lf 90119)) (node (lf 15906349233) (lf 7379562412976084877352) (lf 15906349233) (lf 15906349233)) (node (lf 1080987069898670284) (lf 90169483231246) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16846315699)) (node (node (lf 10403045515) (lf 138551552819324) (lf 10403045515) (lf 10403045515)) (node (lf 1107986125593821334) (lf 918834391621926964) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1040479) (lf 1540256) (lf 1040479) (lf 1040479)) (lf 1711436586065690716)) (node (node (lf 10134659209) (lf 12080021532) (lf 10134659209) (lf 10134659209)) (node (lf 13758931077) (lf 9150666030031676768320) (lf 13758931077) (lf 13758931077)) (node (lf 16040911015) (lf 134151828045866) (lf 16040911015) (lf 16040911015)) (lf 3162407)) (node (node (lf 1324114368224616482) (lf 98966650126366) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 114912724033677) (lf 76974940848136) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823949) (lf 1071971073140834384) (lf 132507057823949) (lf 132507057823949)) (lf 3539297))) (node (node (node (lf 1409359877) (lf 1080953531370700830) (lf 1409359877) (lf 1409359877)) (node (lf 1369155863667154984) (lf 113261777895476) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 974931) (lf 130851414065166) (lf 974931) (lf 974931)) (lf 16712114357)) (node (node (lf 113810124955783) (lf 1135017068199903304) (lf 113810124955783) (lf 113810124955783)) (node (lf 16980123837) (lf 8855364995867386429492) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 846770199440212004) (lf 843877) (lf 843877)) (lf 14093884496544902398014)) (node (node (lf 1279038238836817932) (lf 1080962874132037660) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 99135754527527676485877828) (lf 8855365009061525962828) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835915945) (lf 107763951239216) (lf 136904835915945) (lf 136904835915945)) (lf 3424565)) (node (node (lf 31339370061863) (lf 9371756724247253647390) (lf 31339370061863) (lf 31339370061863)) (node (lf 100948774286038799349235726) (lf 792708304966385672) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192090831) (lf 8781695128555888640080) (lf 132507192090831) (lf 132507192090831)) (lf 3244399))) (node (node (node (lf 11074183301) (lf 12080930868) (lf 11074183301) (lf 11074183301)) (node (lf 31339638579237) (lf 113262583201856) (lf 31339638579237) (lf 31339638579237)) (node (lf 761931) (lf 9002812830075578630164) (lf 761931) (lf 761931)) (lf 17114783987)) (node (node (lf 1225023080049508360) (lf 1117024662070427760) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1144019871287656606) (lf 1144024268729729096) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925283) (lf 1098981674178215972) (lf 1925283) (lf 1925283)) (lf 3350935)) (node (node (lf 105014166282391) (lf 1116998268757737500) (lf 105014166282391) (lf 105014166282391)) (node (lf 1044949476249747652) (lf 1004407180038225934) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9150666052579047833768) (lf 1071960077353467954) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3547567)) (node (node (lf 97318121824421) (lf 9371810767442782191646) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535523156041) (lf 846754804666581004) (lf 44535523156041) (lf 44535523156041)) (lf 62129856913489) (lf 3539321))) (node (node (node (lf 4899282953) (lf 16912769148) (lf 4899282953) (lf 4899282953)) (node (lf 103915996881045) (lf 123159127523406) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056347) (lf 801730904363253796) (lf 2056347) (lf 2056347)) (lf 136905708437736)) (node (node (lf 12147925125) (lf 1008893184392282140) (lf 12147925125) (lf 12147925125)) (node (lf 106115624304800) (lf 9298059838636526469184) (lf 106115624304800) (lf 106115624304800)) (node (lf 15906676933) (lf 1044926379994841126) (lf 15906676933) (lf 15906676933)) (lf 3391773)) (node (node (lf 417827) (lf 1144027563506122780) (lf 417827) (lf 417827)) (node (lf 1679437) (lf 14966734898) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 13959299128) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359055)) (node (node (lf 1342130965958639626) (lf 98967321215016) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 6510223433) (lf 936852085981970444) (lf 6510223433) (lf 6510223433)) (lf 132507057856721) (lf 3539327)))) (node (node (node (node (lf 1335429) (lf 10940039198) (lf 1335429) (lf 1335429)) (node (lf 15906152589) (lf 9150449844055423057960) (lf 15906152589) (lf 15906152589)) (node (lf 16443482261) (lf 846773496498749454) (lf 16443482261) (lf 16443482261)) (lf 68727597867061)) (node (node (lf 13624500363) (lf 918839888039215168) (lf 13624500363) (lf 13624500363)) (node (lf 66524816023605) (lf 1144014372990861364) (lf 66524816023605) (lf 66524816023605)) (node (lf 2089183) (lf 1062963872007028816) (lf 2089183) (lf 2089183)) (lf 139105067180221)) (node (node (lf 10738647188) (lf 13690830876) (lf 10738647188) (lf 10738647188)) (node (lf 4899528711) (lf 9372062987713613070400) (lf 4899528711) (lf 4899528711)) (node (lf 1908841) (lf 8781451916583824146480) (lf 1908841) (lf 1908841)) (lf 3326247)) (node (node (lf 127005875314855) (lf 112160789856286) (lf 127005875314855) (lf 127005875314855)) (node (lf 121509793800333) (lf 78074452492296) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177933) (lf 1099005865044639848) (lf 16175177933) (lf 16175177933)) (lf 3342691))) (node (node (node (lf 2483134469) (lf 1135014319085289502) (lf 2483134469) (lf 2483134469)) (node (lf 132504104607913) (lf 138550545711156) (lf 132504104607913) (lf 132504104607913)) (node (lf 581655) (lf 6567779561946705330196) (lf 581655) (lf 581655)) (lf 16443547829)) (node (node (lf 113260302033034) (lf 1008918479804039244) (lf 113260302033034) (lf 113260302033034)) (node (lf 4362592287) (lf 9372026952319524274228) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 96768029491236) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 140204578889967)) (node (node (lf 10478164980977407000588) (lf 109963377180700) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135754527527676485877768) (lf 8855446074954330406990) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789388457) (lf 114361021104176) (lf 132506789388457) (lf 132506789388457)) (lf 3359035)) (node (node (lf 57728185999399) (lf 1008906382693105694) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405666967755) (lf 1044909887320424456) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773485263) (lf 129756331606096) (lf 140203773485263) (lf 140203773485263)) (lf 3441009))) (node (node (node (lf 2617319431) (lf 12886237248) (lf 2617319431) (lf 2617319431)) (node (lf 64324987412517) (lf 138551351017536) (lf 64324987412517) (lf 64324987412517)) (node (lf 614427) (lf 9932570644) (lf 614427) (lf 614427)) (lf 16577781943)) (node (node (lf 3422724115) (lf 1135043458626453624) (lf 3422724115) (lf 3422724115)) (node (lf 1441187619047669808) (lf 1135020368009855054) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315726437) (lf 114360215797796) (lf 7315726437) (lf 7315726437)) (lf 3195149)) (node (node (lf 8191075032088930599054) (lf 1080973869248479260) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1044949476249731208) (lf 1826976) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315742795) (lf 8781695112063214223410) (lf 7315742795) (lf 7315742795)) (lf 3260741)) (node (node (lf 128104984289447) (lf 9298059819944828796958) (lf 128104984289447) (lf 128104984289447)) (node (lf 53331750412361) (lf 792721504743063564) (lf 53331750412361) (lf 53331750412361)) (lf 62129722695729) (lf 3391869))) (node (node (node (lf 110512261111943) (lf 918841538447507508) (lf 110512261111943) (lf 110512261111943)) (node (lf 846776247694688404) (lf 139651802185806) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510321693) (lf 11141382182) (lf 6510321693) (lf 6510321693)) (lf 8523849851)) (node (node (lf 1237015) (lf 1144001175226662940) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 8855355995265201438784) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 12617826342) (lf 15369543845) (lf 15369543845)) (lf 3522845)) (node (node (lf 1466531) (lf 1144037459110920220) (lf 1466531) (lf 1466531)) (node (lf 59928820162573) (lf 1540179) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824881924623630630988) (lf 1071986461069115448) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3490127)) (node (node (lf 12685025451) (lf 113260972589096) (lf 12685025451) (lf 12685025451)) (node (lf 123709085573325) (lf 8707800028486463782924) (lf 123709085573325) (lf 123709085573325)) (lf 1085498367919587536) (lf 1597468)))) (node (node (node (node (lf 1335431) (lf 100066498166814) (lf 1335431) (lf 1335431)) (node (lf 1062952877965000844) (lf 8855446054063609479208) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 16376365204) (lf 936852086116188174) (lf 16376365204) (lf 16376365204)) (lf 136905641320629)) (node (node (lf 5167620109) (lf 1135012670153392192) (lf 5167620109) (lf 5167620109)) (node (lf 1405189058732695604) (lf 8855301945472603127860) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 12986944728738600517712) (lf 15839002732) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1139548161054703836)) (node (node (lf 1269787) (lf 16643981340) (lf 1269787) (lf 1269787)) (node (lf 15503843527) (lf 8855355999663247949896) (lf 15503843527) (lf 15503843527)) (node (lf 66527500509225) (lf 1062946276330897456) (lf 66527500509225) (lf 66527500509225)) (lf 3309867)) (node (node (lf 1035920284480454790) (lf 138549069316126) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707800064226900869260) (lf 6125057697579801018376) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484301) (lf 15973449838) (lf 16980484301) (lf 16980484301)) (lf 3309929))) (node (node (node (lf 4630814725) (lf 100066833752104) (lf 4630814725) (lf 4630814725)) (node (lf 100617462112403) (lf 13825917006) (lf 100617462112403) (lf 100617462112403)) (node (lf 1826967) (lf 90169885884436) (lf 1826967) (lf 1826967)) (lf 8523817079)) (node (node (lf 5435940877) (lf 1135019269370642508) (lf 5435940877) (lf 5435940877)) (node (lf 106115691372703) (lf 927847088569040960) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876163) (lf 97867541135396) (lf 1876163) (lf 1876163)) (lf 1148555360443678942)) (node (node (lf 10551960982613777399830) (lf 136351656640540) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 110514274869385) (lf 9298276029010826690656) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803273) (lf 8781713125362212110384) (lf 136905372803273) (lf 136905372803273)) (lf 3522875)) (node (node (lf 57727649128485) (lf 1144014371514466334) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405532717199) (lf 104462731952136) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080995317913796814) (lf 129757942218856) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3277173))) (node (node (node (lf 13355786375) (lf 13826023502) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864341) (lf 138551887888456) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810635) (lf 104463537258516) (lf 1810635) (lf 1810635)) (lf 13872496543863466164312)) (node (node (lf 12013723795) (lf 756691601501437980) (lf 12013723795) (lf 12013723795)) (node (lf 1441187619047669808) (lf 1144037462869262432) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693637) (lf 134151425392676) (lf 7315693637) (lf 7315693637)) (lf 3408145)) (node (node (lf 12953329823) (lf 1008918473160097820) (lf 12953329823) (lf 12953329823)) (node (lf 5302214667) (lf 1044957720103157796) (lf 5302214667) (lf 5302214667)) (node (lf 16846266603) (lf 114361826410552) (lf 16846266603) (lf 16846266603)) (lf 3408201)) (node (node (lf 128104447385737) (lf 9371864810638310735902) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510223439) (lf 90169349013516) (lf 6510223439) (lf 6510223439)) (lf 13577312605488242360368) (lf 3506557))) (node (node (node (lf 1138699) (lf 1144021519816441908) (lf 1138699) (lf 1138699)) (node (lf 1098981675319459988) (lf 139653010145376) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1843421) (lf 103365905481776) (lf 1843421) (lf 1843421)) (lf 17114833147)) (node (node (lf 1237127) (lf 900812289282998300) (lf 1237127) (lf 1237127)) (node (lf 1613893) (lf 8265069192104676802624) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 129753513033766) (lf 7047274535) (lf 7047274535)) (lf 3490079)) (node (node (lf 10773348927598900822020) (lf 1135043453861691420) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 100344827939109294114947084) (lf 13959323728) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429788193594314358860) (lf 1062953978281427006) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3490139)) (node (node (lf 11476967565) (lf 138549740404776) (lf 11476967565) (lf 11476967565)) (node (lf 132506252353743) (lf 129751768203276) (lf 132506252353743) (lf 132506252353743)) (lf 1085498367650955440) (lf 105564055535644)))) (node (node (node (node (lf 1597579) (lf 900827138461597726) (lf 1597579) (lf 1597579)) (node (lf 4362477609) (lf 9298239969427482083368) (lf 4362477609) (lf 4362477609)) (node (lf 729159) (lf 104463134605326) (lf 729159) (lf 729159)) (lf 16980582645)) (node (node (lf 112159649513604) (lf 927851487487967304) (lf 112159649513604) (lf 112159649513604)) (node (lf 1414197357364723738) (lf 8855337974269622157364) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 123709890896033) (lf 747687701855387684) (lf 123709890896033) (lf 123709890896033)) (lf 9335178535360133824700)) (node (node (lf 221195) (lf 864790088797028380) (lf 221195) (lf 221195)) (node (lf 1646665) (lf 9150666034429723279432) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 1044938479454978096) (lf 136905372803303) (lf 136905372803303)) (lf 3244337)) (node (node (lf 26940786663461) (lf 7379508364282998194206) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 6494001586253917896712) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 127556503011396) (lf 69826572574799) (lf 69826572574799)) (lf 3244397))) (node (node (node (lf 13221568645) (lf 918841537642201128) (lf 13221568645) (lf 13221568645)) (node (lf 8929043885775664726162) (lf 16912924796) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135254830006422) (lf 8707655917696434176020) (lf 135254830006422) (lf 135254830006422)) (lf 16712130803)) (node (node (lf 3288440841) (lf 1080987068958376032) (lf 3288440841) (lf 3288440841)) (node (lf 105565935550622) (lf 1144019870683217984) (lf 105565935550622) (lf 105565935550622)) (node (lf 1892547) (lf 11006312484) (lf 1892547) (lf 1892547)) (lf 9408965512754617893054)) (node (node (lf 88521357615255) (lf 918839882200645660) (lf 88521357615255) (lf 88521357615255)) (node (lf 128107132035269) (lf 936825693877698572) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579048063176) (lf 1098976173398360114) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440961)) (node (node (lf 31339370061833) (lf 8265006123018195828766) (lf 31339370061833) (lf 31339370061833)) (node (lf 8781650092566125297806) (lf 130851011411976) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 134156257230956) (lf 1974385) (lf 1974385)) (lf 3424633))) (node (node (node (lf 11208417415) (lf 16643981347) (lf 11208417415) (lf 11208417415)) (node (lf 134702859460787) (lf 131955086458956) (lf 134702859460787) (lf 134702859460787)) (node (lf 2056415) (lf 8781695095570539806740) (lf 2056415) (lf 2056415)) (lf 13872496542763149099064)) (node (node (lf 10182836931262867980292) (lf 864777994168942620) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115691323553) (lf 7600959383852160712768) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443580645) (lf 8560081975002093977638) (lf 16443580645) (lf 16443580645)) (lf 3227925)) (node (node (lf 123158188531870) (lf 1008919572671741980) (lf 123158188531870) (lf 123158188531870)) (node (lf 15772278987) (lf 122607358115888) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 1540152) (lf 16040943819) (lf 16040943819)) (lf 3391821)) (node (node (lf 1044928033423917192) (lf 9372026940224896368670) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62128917192781) (lf 7674638245168773726220) (lf 62128917192781) (lf 62128917192781)) (lf 132507192107185) (lf 3408255))) (node (node (node (lf 9597722763) (lf 112163273752652) (lf 9597722763) (lf 9597722763)) (node (lf 135801968418983) (lf 138555109113976) (lf 135801968418983) (lf 135801968418983)) (node (lf 2072797) (lf 12617777208) (lf 2072797) (lf 2072797)) (lf 17114816747)) (node (node (lf 10671546503) (lf 1080956277062172700) (lf 10671546503) (lf 10671546503)) (node (lf 13758963909) (lf 9371873836529263165504) (lf 13758963909) (lf 13758963909)) (node (lf 15638257863) (lf 1044938479052324906) (lf 15638257863) (lf 15638257863)) (lf 3227941)) (node (node (lf 15369412773) (lf 819747501761691678) (lf 15369412773) (lf 15369412773)) (node (lf 114912724082829) (lf 5239505895649074839560) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127639757) (lf 1044942878306795588) (lf 139104127639757) (lf 139104127639757)) (lf 3440993)) (node (node (lf 12685025445) (lf 864791195288076328) (lf 12685025445) (lf 12685025445)) (node (lf 132506252353737) (lf 103364831592462) (lf 132506252353737) (lf 132506252353737)) (lf 16846332147) (lf 113260637044764))))) (node (node (node (node (node (lf 1106053) (lf 138551552344092) (lf 1106053) (lf 1106053)) (node (lf 15906250893) (lf 7527136365566029725736) (lf 15906250893) (lf 15906250893)) (node (lf 1080987069898670280) (lf 846767998940528654) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1126035163149394098)) (node (node (lf 11476787339) (lf 139650191876222) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974220062870) (lf 927841590876684340) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778271) (lf 12751994942) (lf 778271) (lf 778271)) (lf 14020088513050675347548)) (node (node (lf 10805764233) (lf 1490972) (lf 10805764233) (lf 10805764233)) (node (lf 8412634141899923931268) (lf 9298239982621621616704) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 846774598292095024) (lf 16577781927) (lf 16577781927)) (lf 3211559)) (node (node (lf 10847144904496058220550) (lf 12215107614) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306960662733) (lf 720654014831771656) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175177957) (lf 13960183888) (lf 16175177957) (lf 16175177957)) (lf 3162467))) (node (node (node (lf 2483101701) (lf 1080971123556745246) (lf 2483101701) (lf 2483101701)) (node (lf 12953460905) (lf 123157382692916) (lf 12953460905) (lf 12953460905)) (node (lf 679959) (lf 134149948997646) (lf 679959) (lf 679959)) (lf 16980549861)) (node (node (lf 86871016292486) (lf 1135017070347386952) (lf 86871016292486) (lf 86871016292486)) (node (lf 16980091061) (lf 9298086853637220974644) (lf 16980091061) (lf 16980091061)) (node (lf 876645) (lf 93469494558756) (lf 876645) (lf 876645)) (lf 14093884496544365527102)) (node (node (lf 10478164980977407000588) (lf 1135006070465789980) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135164195684672269221896) (lf 9298086866831360507980) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108608430249) (lf 8560226095687728234544) (lf 128108608430249) (lf 128108608430249)) (lf 3178809)) (node (node (lf 26940786663433) (lf 864791194616987678) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929465358) (lf 846773496096096264) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735783) (lf 9003056057440805912656) (lf 140203907735783) (lf 140203907735783)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 13087703092) (lf 13221666949) (lf 13221666949)) (node (lf 31339638579221) (lf 123158187999296) (lf 31339638579221) (lf 31339638579221)) (node (lf 1007709) (lf 97866467393556) (lf 1007709) (lf 1007709)) (lf 16577880247)) (node (node (lf 1225023082331226124) (lf 1135039058432458864) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 139650796011678) (lf 1008918478931624012) (lf 139650796011678) (lf 139650796011678)) (node (lf 1990851) (lf 12617809956) (lf 1990851) (lf 1990851)) (lf 3514795)) (node (node (lf 105014166282383) (lf 1135012667535654940) (lf 105014166282383) (lf 105014166282383)) (node (lf 936859236700815496) (lf 1004417075643023374) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9150666052578913616040) (lf 12617924658) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178821)) (node (node (lf 92919941079177) (lf 7600959365160463040542) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750412365) (lf 7674485122781442850828) (lf 53331750412365) (lf 53331750412365)) (lf 62129856913457) (lf 3187075))) (node (node (node (lf 9740205152082650513412) (lf 16913031292) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702859460773) (lf 131955220676686) (lf 134702859460773) (lf 134702859460773)) (node (lf 1126021967398912154) (lf 103365100175396) (lf 1126021967398912154) (lf 1126021967398912154)) (lf 16712122600)) (node (node (lf 1220741) (lf 1080950779503951900) (lf 1220741) (lf 1220741)) (node (lf 106115624206496) (lf 9371846814931498893376) (lf 106115624206496) (lf 106115624206496)) (node (lf 15906676901) (lf 11140530214) (lf 15906676901) (lf 15906676901)) (lf 3440925)) (node (node (lf 1351843) (lf 1080987063388209180) (lf 1351843) (lf 1351843)) (node (lf 59928551710733) (lf 12617146424) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 1062977062656868408) (lf 1941613) (lf 1941613)) (lf 3408207)) (node (node (lf 15771984011) (lf 12215189544) (lf 15771984011) (lf 15771984011)) (node (lf 7583965257) (lf 12617613324) (lf 7583965257) (lf 7583965257)) (lf 132507057856689) (lf 89620801110044)))) (node (node (node (node (lf 1597573) (lf 13087522846) (lf 1597573) (lf 1597573)) (node (lf 846773498378748044) (lf 9371810772940340330536) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 16443285653) (lf 7674638246268285353998) (lf 16443285653) (lf 16443285653)) (lf 13724918087124272316468)) (node (node (lf 7453250302387237781643) (lf 927847087293972544) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524279119913) (lf 7527136372163099492404) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826975) (lf 1071971071261786192) (lf 1826975) (lf 1826975)) (lf 139104664527069)) (node (node (lf 10067542152) (lf 13825064988) (lf 10067542152) (lf 10067542152)) (node (lf 13893181639) (lf 9372081002112122585152) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642313) (lf 97868346441776) (lf 66528037642313) (lf 66528037642313)) (lf 3162411)) (node (node (lf 127005875298439) (lf 123155906297886) (lf 127005875298439) (lf 127005875298439)) (node (lf 130305886822541) (lf 792721504474628104) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 15570796648) (lf 139104127590605) (lf 139104127590605)) (lf 3178857))) (node (node (node (lf 4630618117) (lf 1144021518340046878) (lf 4630618117) (lf 4630618117)) (node (lf 131954281685160) (lf 139650057355316) (lf 131954281685160) (lf 131954281685160)) (node (lf 974871) (lf 738671706507608084) (lf 974871) (lf 974871)) (lf 9298276040563618513076)) (node (node (lf 113260302033030) (lf 1080976073842098252) (lf 113260302033030) (lf 113260302033030)) (node (lf 8523358271) (lf 9372080995515052818484) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 801730897383931940) (lf 1892581) (lf 1892581)) (lf 140204578889919)) (node (node (lf 1279072873654419468) (lf 112162400469020) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 99135754527527676485861384) (lf 9298239990318203011150) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835899593) (lf 8707908134668730171440) (lf 136904835899593) (lf 136904835899593)) (lf 3391803)) (node (node (lf 57727112241161) (lf 1080963976731164702) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967751) (lf 9127264264) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773452495) (lf 130855843250256) (lf 140203773452495) (lf 140203773452495)) (lf 3457393))) (node (node (node (lf 2617368583) (lf 13087801408) (lf 2617368583) (lf 2617368583)) (node (lf 64324987412501) (lf 139650862661696) (lf 64324987412501) (lf 64324987412501)) (node (lf 1007643) (lf 855787293226024980) (lf 1007643) (lf 1007643)) (lf 9372063017957968363702)) (node (node (lf 10403094675) (lf 1144050655733727352) (lf 10403094675) (lf 10403094675)) (node (lf 1441187619047669808) (lf 1144027567264612430) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258181) (lf 127554355527716) (lf 7047258181) (lf 7047258181)) (lf 3244301)) (node (node (lf 8191210140627843104918) (lf 1117002666804314140) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663051) (lf 1004399484933111844) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 8781713126461723738162) (lf 7315742763) (lf 7315742763)) (lf 3293509)) (node (node (lf 128104447402121) (lf 9371846796239801221150) (lf 128104447402121) (lf 128104447402121)) (node (lf 62127843434569) (lf 103364831576076) (lf 62127843434569) (lf 62127843434569)) (lf 62129722499121) (lf 3416479))) (node (node (node (lf 11342520453) (lf 1008905283517022260) (lf 11342520453) (lf 11342520453)) (node (lf 1098981675319574692) (lf 131956428636256) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8389369933) (lf 103365502828586) (lf 8389369933) (lf 8389369933)) (lf 8389615731)) (node (node (lf 2080563219) (lf 11274616860) (lf 2080563219) (lf 2080563219)) (node (lf 1614019) (lf 9150503900445091135552) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 107763280150566) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359007)) (node (node (lf 10773132748219717271556) (lf 1117024657037197340) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 59928551661581) (lf 1827004) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314408036) (lf 15838576696) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3539279)) (node (node (lf 11879669901) (lf 123156577386536) (lf 11879669901) (lf 11879669901)) (node (lf 132505178595533) (lf 114358605185036) (lf 132505178595533) (lf 132505178595533)) (lf 1085498367919587504) (lf 107214463729692)))) (node (node (node (node (lf 1597575) (lf 107214598815774) (lf 1597575) (lf 1597575)) (node (lf 1062952877562298508) (lf 9150593959243499175976) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 16376168596) (lf 1044938477173276686) (lf 16376168596) (lf 16376168596)) (lf 16980549875)) (node (node (lf 9887797112474035109892) (lf 1135014321366990912) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1405189058732695592) (lf 9150449850652492824628) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1585320401457348696) (lf 15973220462) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1139548161054703804)) (node (node (lf 2080612379) (lf 16912449564) (lf 2080612379) (lf 2080612379)) (node (lf 13893165191) (lf 8855365006862502707272) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205487820872) (lf 1071953475719856176) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3326251)) (node (node (lf 8486322021408760414342) (lf 139648580960286) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8707854109071898132620) (lf 738665109437841416) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368016167116) (lf 16376103028) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342697))) (node (node (node (lf 9463472261) (lf 107214598897704) (lf 9463472261) (lf 9463472261)) (node (lf 133602945179827) (lf 15033876576) (lf 133602945179827) (lf 133602945179827)) (node (lf 2023623) (lf 93468420816916) (lf 2023623) (lf 2023623)) (lf 8121147495)) (node (node (lf 3288457225) (lf 1144026468625399884) (lf 3288457225) (lf 3288457225)) (node (lf 140200686117047) (lf 1008911881861857344) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876131) (lf 103365099323428) (lf 1876131) (lf 1876131)) (lf 1148555360443547838)) (node (node (lf 10551960982613777399822) (lf 138550679928860) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107132035271) (lf 9372081028500401651824) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803241) (lf 129754184122416) (lf 136905372803241) (lf 136905372803241)) (lf 3350935)) (node (node (lf 31338833158153) (lf 7379562407478526738462) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532684431) (lf 114358336749576) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144046262788374734) (lf 130857453863016) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3252619))) (node (node (node (lf 10134610055) (lf 15033720928) (lf 10134610055) (lf 10134610055)) (node (lf 64324987297813) (lf 139651399532616) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056413) (lf 107762072190996) (lf 2056413) (lf 2056413)) (lf 13872496543863466164280)) (node (node (lf 12013756563) (lf 10603446300) (lf 12013756563) (lf 12013756563)) (node (lf 175926222979120) (lf 1135043457754038392) (lf 175926222979120) (lf 175926222979120)) (node (lf 7315693605) (lf 846770199574429734) (lf 7315693605) (lf 7315693605)) (lf 3440913)) (node (node (lf 15100813471) (lf 1080976068271767580) (lf 15100813471) (lf 15100813471)) (node (lf 13893214411) (lf 14966620196) (lf 13893214411) (lf 13893214411)) (node (lf 15906726091) (lf 127555966140472) (lf 15906726091) (lf 15906726091)) (lf 3424585)) (node (node (lf 128104984289417) (lf 8855364983772758523934) (lf 128104984289417) (lf 128104984289417)) (node (lf 7583965263) (lf 91268860657676) (lf 7583965263) (lf 7583965263)) (lf 13577312604388730732592) (lf 3539325))) (node (node (node (lf 1006739467) (lf 105565331415104) (lf 1006739467) (lf 1006739467)) (node (lf 105015642841255) (lf 136355548954736) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305037) (lf 11812470832) (lf 15101305037) (lf 15101305037)) (lf 16980599027)) (node (node (lf 1499287) (lf 918826688060915740) (lf 1499287) (lf 1499287)) (node (lf 97926681079912863791333380) (lf 8855365002464456196160) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 96768432144426) (lf 7449927719) (lf 7449927719)) (lf 3522847)) (node (node (lf 12148088997) (lf 1144050653250650140) (lf 12148088997) (lf 12148088997)) (node (lf 100344827939109294114897932) (lf 15571083368) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091627) (lf 1071961177536184382) (lf 139104396091627) (lf 139104396091627)) (lf 3318163)) (node (node (lf 15906201765) (lf 139649252048936) (lf 15906201765) (lf 15906201765)) (node (lf 123709085556937) (lf 130851279847436) (lf 123709085556937) (lf 123709085556937)) (lf 1085497268139327664) (lf 109964249595932)))) (node (node (node (node (lf 1597587) (lf 918841536971112478) (lf 1597587) (lf 1597587)) (node (lf 62126769446953) (lf 12215287860) (lf 62126769446953) (lf 62126769446953)) (node (lf 974937) (lf 114358739402766) (lf 974937) (lf 974937)) (lf 139104933028021)) (node (node (lf 1171471) (lf 1008916280780783688) (lf 1171471) (lf 1171471)) (node (lf 1414197356559417370) (lf 9298059832039456702516) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 123709958095056) (lf 846768000416923684) (lf 123709958095056) (lf 123709958095056)) (lf 1139544861982818492)) (node (node (lf 10671579283) (lf 900818886352863260) (lf 10671579283) (lf 10671579283)) (node (lf 57729796874309) (lf 9372062992111659581512) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 1071960077219250224) (lf 132506789404873) (lf 132506789404873)) (lf 3162419)) (node (node (lf 31338833174565) (lf 7527082316872943042590) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535523139599) (lf 747672308692598792) (lf 44535523139599) (lf 44535523139599)) (node (lf 110621361578709332567834702) (lf 129755526299716) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3309933))) (node (node (node (lf 10000375941) (lf 1008913530189774888) (lf 10000375941) (lf 10000375941)) (node (lf 1089970077883973778) (lf 17047142526) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 6510288969) (lf 8781442893991406600212) (lf 6510288969) (lf 6510288969)) (lf 17114800375)) (node (node (lf 5435924489) (lf 1117015865977405536) (lf 5435924489) (lf 5435924489)) (node (lf 139650863194294) (lf 1008916279908368456) (lf 139650863194294) (lf 139650863194294)) (node (lf 1892515) (lf 855787294299766820) (lf 1892515) (lf 1892515)) (lf 3187075)) (node (node (lf 88521357615247) (lf 927847081589604380) (lf 88521357615247) (lf 88521357615247)) (node (lf 114912455598217) (lf 9395920908) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579048063144) (lf 11945836594) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3473729)) (node (node (lf 57728186064937) (lf 8855301933377975222302) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092566125265038) (lf 134149546344456) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129856946281) (lf 3449251))) (node (node (node (lf 13356032135) (lf 16644333688) (lf 13356032135) (lf 13356032135)) (node (lf 99517816152213) (lf 136353133035596) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826971) (lf 8781713109969049321492) (lf 1826971) (lf 1826971)) (lf 136905775554793)) (node (node (lf 1243022085866012676) (lf 900806791724777500) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 106115557105825) (lf 8265042170506912530496) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638241477) (lf 96768163708966) (lf 15638241477) (lf 15638241477)) (lf 3277077)) (node (node (lf 303139) (lf 1080977167783411740) (lf 303139) (lf 303139)) (node (lf 13893197963) (lf 1044957720908464176) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 12751192120) (lf 16040943787) (lf 16040943787)) (lf 3457357)) (node (node (lf 1044931881915957384) (lf 9298275992726942973982) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6510223437) (lf 96766418878476) (lf 6510223437) (lf 6510223437)) (lf 132507192074449) (lf 3441023))) (node (node (node (lf 10403029131) (lf 123157517459552) (lf 10403029131) (lf 10403029131)) (node (lf 855784546461073558) (lf 139654620758136) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980353229) (lf 1310776) (lf 16980353229) (lf 16980353229)) (lf 1144052860663513322)) (node (node (lf 12282224791) (lf 1116985074618007580) (lf 12282224791) (lf 12282224791)) (node (lf 125907840344261) (lf 8855446067257749012544) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257831) (lf 12617859114) (lf 15638257831) (lf 15638257831)) (lf 3260709)) (node (node (lf 15369281669) (lf 7084306415907579953182) (lf 15369281669) (lf 15369281669)) (node (lf 112713566560397) (lf 720652915320127496) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484331) (lf 13154877508) (lf 16980484331) (lf 16980484331)) (lf 3473761)) (node (node (lf 11879620749) (lf 1008906383364194344) (lf 11879620749) (lf 11879620749)) (node (lf 8855446076609906966728) (lf 855771899660582926) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16443662515) (lf 123158389325852))))))
set_option maxRecDepth 524288 in
private def p31255 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f3c3dd427f84fe10ec1404f4b8dd61e0c3ea4f498ce218343414f239e4619526efcddf02693d1e3258f35891a3cd27a2c50f0ba93d0e31a82af1db13d061d980ac9e7f121431a82af0ce6088c3528ea19d420b4a777c45908a63bba79ec6351d913aee240844108d63aea397c7cf0e5d3cee322864909913ce624483fd093d1d0e3a287429e6f1f843b5c7b10ed5371e6e3844d02553cd633a86b69e6702545e94f318c1a1962797c44108da125a796c6a51dc2125a795c0e908293ca6221850f0cb5124e21f83e309253c9e6e280209e4b19dc34c4f2388560cb2790c6430cc53c7e23b83fb093d3c7629484c91e3715dc33c86949d87045c33682b31d3304a474c8ec29d27123c15a8e9300a20542749c48f056a3bc4749811f00413c6621f83e509293bfe23e84148ddf1ce43a087db0f061bbc3c08eff02691bde3a286f69e2f31f4641825318cd3c56320863d09913a8e75181349e271ce43a087db0f061bbc3c081350892125a750cea10fb10b3e39c82ce9e23123415c814f08ca1ada779cef30ddd3c3e1d985b49dcb19f433d84c88deb1bd477282d29e1b11ec20a4f0b85fa1042784c09102553c1e3c187809e0b034411c4f03823204a2780c4790d313ae62948eb89ca313e426d8e509dff108424b4efd9a8e331c1228d5c9df7185431184c89def18fc24686110c3619d477b4ef98ce21a0a77bc6b51deb168c2d384c89ddb12147764ef38fb61de2761c4851d853bc624782b51ddf03fc0a74eed892e1de43ed8ec38dde1f647614ed7890a3b5a762c4731d893b6e2448eda9dd71e0c37581289dd30b44773c7811dcb1e0c3a04ee38a6a199a770c7791dbf1f6c3ec4edd88fe162434d4ec585623b1276dc47509453b6635287d90fb61ce41684ed788d63a7476487cd083e1f3c3bd84969dab12247544ed3861e0d2a768cdf70d053b3e3e787cc9d9b121c156811b02693b2e3e787549d9312143368e9d0d4a3b1e3e687cf0fb93b16242866d1d3a1f343e786f10fba3b0e09a842f0d493b060aa8ebf81e6043275ec4f90d693aee34184971bef37dc3e64eb98c7e123428e84c90cfa168c35a4eb781ee043275ac0a101913ace3108dfd09913ac6308861b09913abe3c186f49d5b37e40944eab8f9e1b92754c47909453a9e32c8ea58f021e0c3e14ea385a21bbc750c7db0e713a7e07b864b05053a7633686829d371bbc74cc7db0dc5385e2448e169d2f18fc31286629d2b0c2c1934e938242053a0b9c03502e53a4623d82fd08253a3e284850708793a362af85b29d17192c35b4e898982131406b823e9d0f136c29f4e8589ba14fa733c4f71ccd3a0e04584669d0310ec0874e7382da39ca73fc4e90c5d39f62a982169cf715447384e7989fe07347104e7780ae10f273ac4f90b6539ce06882631c3939c603d81e49cdf1b7c3d386fe9cdb11d420a4e6b8c8639a629d86649ccf057c0cf81848eef0e6c37c474f8eee1d3a732c7050df1398e2a785729cc313ec2644e578b7e395a72fc3130041397603c809685f30bac17c4e5b82da12e42608199002609023d0c6fb0f42089272cc16d002200640cc84bb0481395e2a4856e9cab16f42cb4e5389ba1502728c5d90a811e4e3db87928d9b1f243664e4f8e261b040c34e4d898216ca725c14b014d39262b084669c8f1edc3ce471f8f8e1c7a390c461072d1a7e39087b70e251a5e34b84570d3d391602d843c9c87017c21e4e4189f2150271fc4f90a7d1ed63d387b49c7b15bc11287a10f351afe2a781630d7d388602c81948f431f2438d46bf80f20dbc2b887990d7e3882362c6c50f411c163e387049c77059c02484ed03011c263cc85708d831b04384478d895a1b143c64e3985e2016c1db8503063538de2cb85550aae119a71ac2251c671c143e387189c631324010818f099200843268e2f82020a1a388c5ff0c5d1c3e38387c90e211b2e1cd86ca8dc30bbc02484ed060d1b0e06f86c30dc10e6e3e3870e872b0e6c22a83949c5b0d6c1cb4e2b8ae638a604b8e278f3e1b463bb86d09c4b1b3c711c7b70e95388638781e49c3f1e7437ec7b70df938762ff823e9c371d1c17d47898d821e242564e198e1e1f1c3cc4e1788ea12820c3c163009e061a70ac7db0ddd384e26f853c815f139434a40ad815a00440574b119c262c4458a83cb162d2c461f083d71621384e1f383db07a22c92708c04d09ea061a707c1df03b2138429e4547811a119a2a2c547095e1512706c4890879382e24484a29c1312241f68357077537b62458dec9c0f0ccc21e4e058abe16d2701c6b30b6d38066ea81531bff04840104dfd8aba156c2334dfb88da049c24a8df98dca37de3e7877a9beb0d441b8476d86be0f02363c6c70ed937ce0ad88dc9be303a40874429885e10a43524def89160c3c1ab83eb077537b618783be9bd70c3c24483f1077537a624483f708ee127a6f3c35707213796302823e973b2e745d281ad175116e62af81e88b6f16e425c85b69bc7192c1614de1890e046c33981371bbf1a9437a87830fc5377632684c89bb7046414d4dd98a9e15ba6ebc4f30aa216826eac0f9023e054a6e9c4dd0a79374614682d08afb15f42c784c89b9f02540634dcd8afe16442644dcb886e372603883489b1317142e08d889b8f11a41ef83709b8b01fc04184669b87034411e4dc182be05ca6dfc03f0139) (ReplayFast.packedGroup 6 0xdc282dc4f90b69416605087b6a0af010c18350558876053a829c757064d414607f864b05760a0a827c461073141360c6864d0a15412e0488398a093192c15d86bca08f0dd4822c75f0dd1410e29d8531060d40e631a9038a0831dac379503f9f62119a81ec66d0d4540ee2178658a07316743515037886e199a81ac03d006e0e52819c44d06e140c61ac84c8a05f0d641c8502d88961a8a815c44f0d4940a6264835d0b4a0ee2813c549099a146c812c5710f361e42811c66d204318d4351500381f6400a80fc5670ba54076339901b8c6a1a927dac6091f69406618783baa02f18d4796501586160e926fdc1011bf5404e70a8132a0233b8424b500f8ef61252363c6c70f65403607c8020a01718d4804c66d0d49401e7bb8682a00b15ac2e95003846a0362800c4e9060d3ffe22683a49ffb03e406c4ffb8a0a06627fccdfd0b693fde37e8dc09feb19d435c4ff38c961ada7f8c4df060d3fbe2398ef89c5f062c7174fed8caa10ac1924f919c2a1de41194f2f8cea1ad278cc351074503ae208841501d60c1a789c047060d3b0e29d834c9d67190c3324e93861e0d12738c039007a104a72bc1011c37015421e4e1186061042700c475093d37ee07d80209be7184c7594de185d6386a36bc3d10dad1f6e07f8e928f9f11cc76147c989023c4a377c4810ddd1f1e2478e008f7f12046fd47bd82363e423dbc2b31bc11ec62408f1882e713640b947a988e63a723d3c4811e5d1e8e2668e568f0705847384745835e384224dc1571be504de2438136830705840c142338902126a0b2c165046506160b0818483cb058c0f242f785d60bda17dc2eb05f505c60af817082eb057c0ba43a589060e9224cc48109311a9624286a48277121c09d4133890e04ca09cc48702711a9e24286a68d47121435146ab890a1aaa1d5c48307550ea624183a88747120c1d143a789060e9a0b7c15f02dd1cd63a2873488a31e0c22846eb8f061baa3acc7830eb11b763db86dc8e531edc39447498f921d2237dc7c90df51e6e3e4879a8ebf1ec43af46d98f621b623cbc7bf0f791c963df87248ee71f3c3b9475d8f9e1d723b8c7db0ee11cb63ed872c8e6f1cdc3d4478b8e6e1e5a3a8c7370ea11cae3d3872a8dbf1e9c36f44ad8f8e12b23c3c7c70f4512b63c384ac8eeb1e2c25644518eea11423b8c77108a11dce3b984509fd718d47adc67302363d6a7f4c4f5031305840c444938902124a09ac4870269125624084949fcf006411f4f0b88f63c2a7f2c0f3029d1aa624286a8860311f41804ebd891a3af2782c16d1e093aa62468ea89cf7058c73d4e2182d2388270ec16d1c391db6245876c9bcb05b46f245b982d616e20c0c1670301065e0b48196833305a40cc44a18912128224fc489093d06560b48194832705a40c9419182d206421b1c2f306c50c1e17783068777122c1dd431b85e20c6a0f4c16b03d10ef624583bc8773122c1dc43bf89160efa1e0c48b07811af624686bc8d6b123435a46b9891a1ae211fc16d047d09060b68240847b05b411e423982da08e211dc16d0475370e0b68dc29fc703dc0884151891e05420a6c48f0299053e247814e8d6f123435b46bb891a1aea7f0c6751ec93f7e15b8f469cf305a473c4dd5891e37527eec0f102153c7633186691ed218f478e4fdb8cfa19ec2d38eb91df619a20a9c48f02a53f66188843c9faf0d5c1cb4fd58a6a1982180c62706013af63248ebc9fa7189c30b8ef49fa319d47454fcf89160c3c21e4fcd84aa095c65b4fcb867610f27e4c2210ba9391e2b8874b9c8e1d2a7e3c4731e053f163ea87618f061d8278fc4891e3d3b2e1858df5064e3b2c3ae4fc389c215027e0c0f7021d3efe17a86090821125e24084969f7b19c475d4fbb85ea036c2094fb98f7619527dbc0e91d6d3ea631f8fa89f6b036c20a4fb38e720b4a7d8c6790cee13223abc7bf0ead3ebe2648eb10c7a19822bbc5830aed3eb61458d5c8dcb3d8c3e780db0dca3c0a7d5c6431f5318743314fa78f0a3c0c376c7450dd915de2bb84c89f4b11e479c47818522120479787810f061d0410e82d69f47036c7814f43890a19cc7a14fa18cb61ee43ecc7db090a1f643524f9f85220b427cecea50cb53e6e30f86629f3311b43398f9782320acc776ceed1f2b108420f8dde9f27190c3334dff823e37fa36bc0650dad3e46220867305663bb2745c48f05763a2a7c7c09502553e36755873a8daf3dcc06487570f7e1b5a7c5c5131a653d562388f549f1308846994f878cce13f421e4f858c7e198a7c1c24f02513e063048efe9ec318ac7b04f7f81b604a27bec1c317351b5675586d49edf11c47b746db8e8a1b6a3b2c7db0ec93dee23c84a38912055c25147ab8f5617527bcc6d701911eae76f87aa9eef113c22381289eeb02541e580c69ee71454221806506160f441964f718e860b5a773c4811e5e3b9c6e847af8f621eba7b7c095025d3db621d86629ed711fc2c486949ed3190428e86609ecf11fc34a4301860210427b2c48d0c7e1ada7b1c61d1dfd3d8623e8f2a973b33740e18b9c9ebf11fc34d4ea38f021e0c3a082d68f9b121c751428185021f327aececf0e753d6e1598ddf890a377a76cc4851db13d663068eba9eaf10e421b82829eab02540934f5386ae119a7a8c46307313d3e07180209e9b185c2644f2d890211ac3368f2c8503)) (q (ReplayFast.packedGroup 6 0x72c8dbc0530a0a06528dac489091e05725a6c2a10912123c0ae8b4ca36701ec0f251b1809a06228d7c38b225146b6245848d0b6d46ae2a881e4a353171c8d3c4f30a354696027919ca347123424782c2a34327dc159897aa33f013c0c44b498916123c0568b48a33b13dc0c4519b8b7a45fa8ccc5810991465e0278fe89fc3021c2dc4cc58cce198c28e8efa96d318947f04b5f8f161c325aec5bd0b6d2d462828e208eef1ddc0f24b4f969e2da45ae81b516a12d561288cc4969f2d545af81b9169d2d560d881bf16a946560138dc0a327017c02c83baa323135c8c6918f9c3e15c289cc4f309a244e48c64f0f8aa614142ed8f0ea31b00b46e0518b867e1b828c4c47d08cd461e25284a90ae1461603c81e49f2302841ea8f91026d460e0ad810c963b110421f8b1ca30317fc11e5155806e45528bfc5530b2d30ae6158c6904a231fa62ccc59199a09446b2517d88fa1874208517b8b520c541dc503f88fe40fa7f0c0e91e1a3f8420b517989b6138c3305177887e0f3424a5175819e02140105147887e451a8b9c43f046545c6221850f21193f8632180f719fb19940878ce1807a137c1a08306988b200c28787f6906b3cd432282a5188a33f400f88351fbe09046a34b9999c232e465081ab17313386670819f036e2e82670cbad0342339236bc0a10dad32c63d7877e988b0a9479a86490cea1ae47f08cb119c231142f082e2a2df0c7429e4cb1996233860b58167001a006c15282270422083c2ca809c99630a9441a816d02ce20c4658916f02d205b40d18ce0a2df05b46a1516d89ca13a434b4cfd99fa19d4057516b877616d28b4c27522cf03441204cfd854a3cd433a86b91e76154c66bc47d0d3505c60d18170994b176474348af827e0214053489f917e143c44f4835854a19d423e869b106a07c417148359fbe3cd43228649054a19d423e869b22ca459c7f0858b1d0e22bc8b48cd70d3633f465281a3106a20dc6e65169854a0a646bd516782d2065c00b8dcca2cb089c17148af84020b8a450c8b9115e22841ee889a915f0f8c1ec88ae917322f444f83cf1171458e14c8cfe99fb35cc14c8cfca01f1b6c3c24d3d82aa053a065c095019532ce1f6849e995f056c76a4c45a1c214fa057c47d0c4e02bc2084c439d56403a616c24518d104be0978c43196609546164c4384a60944622412f9a7a310c12b8cae824b0494224812e8b0711f42c186270d2945861d3915f888a12528aec6b90d761924772515b88d212528acc0a5014600828abc04322ab01f404e4dc78ef61d74755846d1b8d454e040809ca2a310048a7c5f7076617ba8a6c0450092104a8a5c4b10b6945262c485f6a28f11ac24a43a388960e8a8a2c4e30c5d450e31784e908250d7e7d8909a81fb375407e81530f8e118c18b83ba81fb10e407e83bb06be00828a0c03f0086104a89fcf3b0d7544f603e80aaa27712cc11d51398a3644de3c58702a1e719cc879513588c20e42899cc791852092c6335131823e03e40a7512fa16e0bda7fec11f1ff944b623f912b8b2a1a6a894c3b30809449e01b809ca24b0d441d351238422448610c808103d1447e2c5869aa01b03f480650559c16116422b82b920aa0ae435b511d8ad6446e3388684a1af018c1a3413ba1ae04ea88cc60d1f79445e33e86bca22b1bf436751138b160862888c447092d443e7708494a21b0cdc21e510b89fa13ec21e50e189ba4382884c16302e5441e6cb8d47049a331a879d0f30929441632c8ea50929440e31a8ad497f7089c10c4bc1823211cc0954b8797822e1c05e8bfaa2030fa424c47bf88821efa845c46d211543a623690e90f4d43fe0388fe2a1fb1b142b850fb8ae243e670c81e4a1ef0e6c0f24de78b12379a87ac6431dc543ce3ec8778a1e31bac39950ef88fe16241c850ed87be02543df50eb8a6a0d127edc63f0d6e3f6c35d50e98ef63aac84550138142404a873cecf0d0543963048f84a1c7021c01050e189b61a5a86fc3b3080d43762568746a1b71dec7558fc6a1b33aac09450d7a0820ea286ac3ef0779434e1798466a1a3019406450cf8b560ee2866c4f91dc9432e35b86bb1f0a199c33e867b09f2137426450c982360acc3398eeca18f18d432c50c58a4e14cc26450c389c643062a984c88eeb1dd43a782f6a17f14ec33350bd814204ca85dc2b71dca1ada85cc1b31a3142de3a887028b5f16bc2d684c8a16b1054208869501ce42ce2728306a14f1ad435b85990556429c1d450b1804242be09080a3029942b608b8134a1570c6c21e50a981424052853c76f0dee04da852c0510155428e3718e150eca419e83381329eeb3dd42e18374a14312ec317473585361cd43eb509fa11637e424b509d9e0e125a84dc5fd0c5d426636d87d6a12f0c3c1dc50958afa424e7d88694a12301a407a810aa00f3aac76790069fdb11ec78684130c120bd47f6508f88960dd2846c7970eae3fb2845c1170251422603480f5021d421e2d586b4a10b0d443b8508388760432840c463072d41fe0508136a0fb0c2c78c507b8a6e199a83cc5370cd1379e1f78de68e1312b43844f2380ca145479150778c7e199a83ac67520e718fc35a50718872043a837c531099141b61ab83c0a0d710ec088506981e60442833c42d074941962ce906387520e9c216844d0265418628685d6a0bf0aec0a7505d85ea) (ReplayFast.packedGroup 6 0x1f32964c32504464b2234fc1650d3e079273fc4131cfe105297fc2c9055232127a5cf4b02553efe17a8fbea5fb31dc5c981b318d1428e0508351214604aa97dc21d11dd40ee39e842120750c9628784430f2e0c942158f28a08f02548238f8ea5f30ab416852f7855a374297ac28f25a12a6e54d828f141d2816288850f14094bce53785ab14c94bc65ef8bab01623042977c64d1fb14bb61118a6ea5d739c408752e9891a03dc325843d066a043a973c67525cb0af435b52e381ee4b86038810ea5bf11bc77c52dd8582352462a824b19914b6e146811b055a4b6c21087cca5b70ab408d828d1ba21f3481d873ca5b318d482c52d787ea38027d0c63502360acc3398fa120361f743ef872f0f2e1954124829aa5ab0a347a152d387e2127a963c6e1258e0c1a968c5110cad3d761568ef91eba0b42967c56306c54b3611182d6890f0f2c6fa442381420d44237848702360ab4338813708461bc42138772a0771e5c81d52cb855a4472854c3db06a242a2964c73d05ad397e1788e5ea58f139410852b98da603227dfc0db23f519767d892b8864b1e5c3ab865d1f7e0c92962c22314f14b0e1fa849e8847121c21152c19dea1ad2927c64b0d69108e1a880a10796493c09984230ee61bc26f5c09f1bd54afe304921ca57b136c29e52bb85622b5295cc69b0d32185c6e64b03855a0acc58152b7808249d2850c4af21411cd639a8ef8a4cb059c932419983320c5428283c0a56b12d425e853ea50b12bc94252b3897a131c32792469b4b131c26182f31b494ac625a84bd0a794abe885853ca42f12f417884c305e6485a956d1d102214aae03e92a980a2029a953c28704fe191c11f52a58bb61ad27d0c6350ce60acc7d052a3896212e429f52a1808a060294fc3430a894a760bb8274a2d345a4137529b80fa029a94cc0d1047d06460c8819300ba3a3a94bce6d200247ea94ac33f1ce20c1a949c08d03d14a464f68b7886ef059c0b5820e86e70dcc2228376a51f3b7c80d528d85662b52945c50f1b513fc619e8ff0a513139c0c0528789ba428429f52858972165a941c0a10749451693d91449adb0adc7f940fb84fe0a1c07d823e9acf34546b385c71ad94a060ed925903c109e613d8279087949fe32586baa4fb17fc92d527b896613042cb5279878e456a93bc567042949d62758180a4e70acc53a5271862e0f02937c6750d3549b61088679224119661478658a4d737dc77c526984560b8a933c2b705c549960b58210a4c715ec26452618142429a92fc1cb24bb014c039525b89d618ba92cc0530331495e0b3826ca4ab39c408542818502195a929c7af0e7d4476237911d24a33d741694ed387e23b4a927c351014204cc82083a4a11f1a14223908ea49b193418a8e0ca497046c156922c8f67175c3b087b2a49305dc0ec524785e210f2922c48d08fa19d46e24fdd81c63f72921cd611ade0dbc5f1524181e2036291fc0f500c148f60b68169050948ee1898060a46f0ab491b512580a200dc03947f38fe61fc401046c7a24a1b1c2ea46578cae107c32e482d84ea09b42ff82409057205440b80208c8b20ac4168020847b192c322823ca4730abc49c5237855e26d28e2c169238948d6237911c9f1f11c47c749ed93da27c28b2c2a122c905c6268817096ab09545aa4ec5822e3b12910c48d24410a8e151921e994b13e46524cb388ee32ca69ec0f31a79417e07f905e82e7057c0b9505582b24152919c479093d48c633982af203548be7068e01076238e428183fd0b69460e07b9182a41f16741d186a69d5f0a6c399872f1d5e1f74907522d8dea04da915c15b1db548a632486451dca3bd435c52279c2a121c3388ecd0236109c3b8522581ee01c46f8522380aa0cd418d522185e218fc21e521f8c3e1a5a90ec4750821486e23b8e0aa4330bbc26384b508261044074862e9b4b19fc2334da39b46349c2e18da4989718d48794c33825e312c1228c32a42f16cc1e0521588ca1a6a909c59d10d1227e44f88bca4230bbc1788348a41f046c906c2b324171a94904c42f0269481e11682e89b930bbc17885391b91481624682f12407192c8ff507f856641fa455c3ef21dd22761e190eb21de0f6645583c707b22272455c8ab079a226a877c2ef05e643ba867c2f305e2433a875c2ef05e243aa900c2f10c8647fe07b843c9ab303fc1434d4581e610f2661cd451ab2091466151fd82ee09ba2aad17f0b2e155435a46879d563b3c7bb8686a00b0f8480251fb88ea104a837c52520dd47e627c855b099147de31f90ca9de712647798136a3eb219443384c88e8b05843a251d98592123424782c323b22dc28f9c489086a123c0ae810c96970b245a551f189fe064a36ec6dd0e2547b60e791eca3df0d0c0394b4381422d0a35fc4d50d7d47b627f819780a6065a8f5c54f03c947a62ce8a6aa3cf14140c951e58aa243da8f1c59d121d470e8ec91c2a3c3122c24789910142299a8efc989014229128eec5490ae1476e1588a30a3b3123424791d7855a0abc4cb51d5a19224628e9c03900e547460298194a39f014c0c851cd80a6472e27f819493db122c24689f70b3a27b25a6cb4d16dd2d2e8da8b4aa39311ac86451c78452444a8e2c195002e13228e1c48d091e47064c482b3149d46fe156867308d63bb28dec2c305053e5e23986711f2d46ee026919ca373))) (q (q (ReplayFast.packedGroup 6 0x4cfc77c53f58dc61f2c7e38fef267f036c99f53f3856a0b928a1c47b22863c32865c2b70c96432a9e6c5ab20e94f2e0da918c995332a465c81a9193930be617824f19754e1674790aa9e0319d4780536581e60554088521f854e487a982c7651c2a4c12749c3eb1d254cbe23483df093142162418469210940b623e86750d29318e6318d7104a23352769c0711da53dd632586bc874f0ea41d3842b20591aae9b2877887570f549c4877927964f3209cc139026e10b4217844d089e0eac79b86aa8ebb1de49c246d986a20f2c0508471012a045c099932f0de21bcc3ae86d91ee9378626a836f1bc14fc601184cd06de4fbe19182f695bf4e8456f83e715fd4fb607b8fe31d6e190c7c98f211ce6075c8e68284a7d7045c37a53e98c7e41ea9f3c2231d464402170c11105c2014c0e58194a7cb11b424b53e39bca1ada9f0c11b055a04da9efc87727bb03dc321923c8a5f14bc2918ee49f2b046c3398f9504654f6e15982ad15f94e1609c813708424e129c4c7651c2a4e22868c21d21a1458637991610ed610741d453cd893208cc22293cca7b311ac24c5063814238543b293b505561aec2cc9062a0834ed43bc9040a527005400d80a69c2318847084e5b82da05a413f88488ac7158c9494e5984ee396472d81e89fdb110c7f64f2388863c8a85ac47d216937860178de08d0f11cc343508d8886423285dc64b21753b2e1e28eca962f0fa41f28b16a7af17d41c185ee874b10fc1d253d588561aaa1d2c3e501420e929e9c3590ac949ae235926b26014f4630e8f0aa41b046c76f8e150ce648329e7c2b10b3a44429e1c0a114d14a0e2828e8ca08302841ea93c304661124222841d026e41049415319810e4c629e6c421265d4f2e2248498a65f028499783a6a63f4c7c3c253c9839a08ba1d2c30b07494f1e2948664a78b0f549da517387ca45ca9e1c3d509324ed43bc50e7a1ce1cea3ecc7d90e71444670a8edf0d4e1aa422792088f930ac439c87410f923b7c783911108514a2610a9289041d4f0605080ad18314efe2918666a77b0bcc1778398981f19b43424bc7978e02f460753bb8c123a72907c6a90856483a9dcc315077549c61ab9270a76f005c00e82f1014e0eea9dac7651c2a02847ffc139026e10b47ff53b3857a4dc2391c4410e452a6e3048a9aa76303b408753af81622ed29d6cf49151d4eae0bb89f6a75311ac7a453a786b6023a9d2c10903bd4b4614892d0a7470fa411953a187ca0fa4570539f86b24e7628185b4a7370e641ca8357080d46f607b91bca73311ac74e53978b120fe41c846598c6a196292bc16d24ad4e561ab83bca727165434e53919bee1a129c7c0a115693cc61468f30a71b0d5c1f78396a1ab018c087506786ae43527a9c48b1ea5112e3b28e15089e112c833538b860a104a832c0a120c94e260509062a03f166480f478d8c161e328afc35707d6425a1d2c6f31c2a1dac3bc915f07494e1e1ea8469092a1de470a876527014e162248494a707192c15b86baa7030d44982c0a120cd45863798e150ed61de48b05177879a4c148bb533388da4ccc24a509f88da427a9b6d36d0fb93c9e07a8f26a6ff0c5421e537da21614fa9bdc0db213d4de624a8ea525e94dde2ce893ea6eb19d476e5373854e4a729b8c6750b0648a29b7c609218d48a691486b6a6db1cbc14e536b851a289a9b4d09108260c1401053459db24d14168536785a61ce49b2cedf24614d8e031832ca6c33af495e8dd30d294d7e0c58060a6bb0f8c11947238f721c8c3e1535b8e6e1c329acc0f705814d5e15882d0a6ab104c8008414a6a742743a05351972631a40d08c6ca51f1ee4223928ea69f0ac451f534988824d229a6c63108794d2e7bf8414a6931ce43a087239dbe3c1c391534782da05a414453458e763aac7bb5343996217529a0c62b1cd94cfe3048e6ca67b069c8dd533b859631d291dc18b24754ce61558f469ed719d47b5533788ae1ada393c72705254cd606d8fc69537195c32a863515354cce3bd8eab211504b6048812ca66313942718410a65f1dbc37b8132a65b0d741dc532b8c12105a82ec35120b94ca62878515141539de71d839880b7016c73b4f8d85a63e340954723a222406a03dc72300f628f2993c06f01ca044a992c21f13e94c8e03d8a72a6430284535522782363aba81dd03b05a101ee76d807b0e4628da361c0cd0d8501ee97f824300f51a7e12e91bc883318b4181841880f71104980877b1d9e1de43968e1508d6046c03d40ef9932324c3298c7e80f70ab43388ef9244e3b3414e813705361a14305854d01de01ec34f531f8e860b4a98ece1708ea03a48fd841509d24a5408947239f6e4bfa361c6c30e4541fe08d907ea6373fbc04887d50dd62f02925c0a10446492a981c223055a0b4a97cc2ad24a13d767ae86091cda036c9818eab0e764be27aec4731eb94c6602c80a6a62f450404e46f58dea04d2961d2c30b560fd422a845707724c5621b86b4a11f15ac239809507c204ac83ec6e90dda1d7c3eb908ea08b0f1483e437186a241141b8531388824c02981c11726054c4606d8eb6a61f1f443cb92f4a61b036c87452518ce24944341530b84460284916530987da1282983c30324394c16829877ca60711cc094530188d6125a882c7370e053dc6220910486c7119c6fe83628f8b3dc43e2503ba076) (ReplayFast.packedGroup 6 0x16741eb920ea9cb045c3e654e3856204e2a2fc3c90ad619b4607859d28be1f2aa47c6091e550e9e1579366827316741d380a102713a8675086a69ccb39948ca4f55822e523c7aa54e1857649faa6fc477283953760b4816703b540a621b863d20514e167219384a9b73804736921d09be011c7f8833d07f61502a6cc11721163a6c09a54d79bf23e3aa6ac3430811534e0e791cc9bcf11fc6f352ad81ee430e73982848cbf17fc32f475d81ee4ab21d2c0a1074a4f143ae451d8c82147433345f58c8218f42fa4dcb8876372c038840f021d17d62fb90c30be9534625d864d299f08fc14153e180fa36fa78ec47d0c3a3c723b7c76f0dee4f829f7c02927dd533615b927f0b4e42eaa65c2b7050d14be31f852f0ccd532667281b519b104ce099877908421252866c63f2876433435b528f8c7e4a3c33354c79d563e3aa62ce3902a5530e6f98660a1a7007400f812321a5530623890a2a97f0ff470054bd870a3fc25afc4df20ad061e27a851b16be061aa5dc7870b411c7e066871ea90713d40279482a9730c741c29056a96f13d4a4154b5807a42ca14cc29918f152ce0e98668a16303cc993947d02220434201806901c242c27ffc0e91cd9377e21384251bbd0e9e37b87e50de61dac050859d074d10a63ee86f10ce610a476647678ece1bc47ff54b18c8642faa57c4d905f242de85b8172a95b0164055511f854a447aa55d00d0879394e3218f931ca6198aa54c64b050d3ece158920d1f65529e18583d1075152961ea93fa9eef045c37a82d3085e1ce439d8edf1d563ddc3524fc59f8a1a12a51c6251e195286008809c890f11c404a8486a37f045c8df509388f2127c30e917d1ec6039c33186690c823fc426f83832125527e70a90aca93b1b8c7558edf0ef61a9420f8496a937045c158812b0dc6385476f90ad085e4022a4cc6410c7a3732a4bc06f021d52563128f2aa9271e9c1488ea2a01f403c24c5491a1aa0322851c117012a0f2c851548fa7021b8aa46c0f10219522e1c29156a9130ecc2db537d89c24df2950c4eb2541521e21e833b022152160b6816904fd4fbe26793eea85b13dc2a8942c89531c141cd818709521e0aa41c18916be1462a40c4db0b2d51fe23d82fd072151f603881109f9314447e4547b880a3c2c2034015802a006c05554798a9e01e404b94778d9607925e6c0f302992e3e5e680b1171d51d615689869c4b389404b5203891a480a70dc0f51c35015619c805506354e7621e8dfd273951ce07b80f305793c9e0788f26a8e30f9c2878d26a45f10bc3e64d9181fe192c74582bb08ca19f493f922f02a5362e9a482d29b1314fc6c2c6430879360e6c28d891b0216fc6c14d859b0a362c2e58d90a8df3574663819f19d951b6090814c9f9b365c3298d8e9ab70b6416e8c84989331247e68d5aa7c70adc32593e31d3d04ee18583d1014204eaa35c66728d313747c2546787ae4e22a32c1571c2d518e0a380aca363009c8d88e651b81518626b918c9def11e477b545f8eca3b7c78c842b0d4551763218282a8b703dc14154598c1a35c2984c4772611515e06d8eaca7774eec79054558c7a370aa29c1cd239551460aa80f322ea34f26fbcdf722b545d68ba81509d5f19cc08d82b31d5d513e07b864309123c840ad91831c2e199c7f18e73221a13748858285039e1502934c2a524d151363388ddaa897357c16c8d18a02f110480b5353a6a60b4a84ec41f213909ce7f780db046218241394ef79dee48caa24c3ed2729511e02f81949def19d431f92a51dee1a52947ceb90cf641ca815c17703c6084a39ac6710e694046220901124611f2639c87c90dde3b7c20f902a9d4b110431a850f1d4a4a3c32a4f959f2a48343bc5111856244447d945858b0a13228bbc43f061645daa22ce7126a9510e23a8e71252d510604c809b004150fe1e3915b210a1de23bac2eb0ee94cee640933b18f950f6112871d0d824692727ce4f0f0550ee31f86ba8acb13fc710436186c21594232808ea87330a4641825518f946ce2a791b2a86f0da419082f698df17ac88685448533320414c8c6ea86b1cdc2d04e878bce3a1aa13c341284d50ce21f8ae2a86300440048072a85f170c8ee4c578b8247722fcc031006a315a06fc0cd01bd05962fc81648e1b1c3438b942d831200140f2542b81fe3dd4a14c46502a5509e26f85429cbf397c010806b068d509615c8834a847014489e5421823e0532a0fc4bb047d50760ad8e0aa7031d9470a811727010dc62388e6d243a036c17a83710249311e6238251049634fa623cc4d048a311a06ec0cd01b9506e6638c530496351aa0ccbb3064635fa32fc2631b8518be26e865f0c5d505e0098019015550562e385cd1b75504e0678122a8230dbc8c8540f854a1a5aa06c2110d3a19e40f4540b9d5650263bd8498a66711049994ef3822e3bca807d00f018d1c7e382871f236212ac0b24ea58882143c2498ea50ca93c460aa80f30c7e3c428bac111021a014401c9174a80f00eca02c4e10301500e69986531a7549560739254a80317fc11d4f4d88de02546218bc08b0711f42c18f4d0d294a8613592a08e93133c3a282f70e921c1a9ffc08703d14ff61ea93d882b3056476d4b1787aa2c5a9fdc6ab27f11f6633682b1022e1bd4169842f0fb14fe62208232a7ef1d9476f83a6a67f11cc7558ecf1f8e)) (q (ReplayFast.packedGroup 6 0x20a43f648b7a4621f7476782ef08de4afc74e4829905221b63228cba9053003c00e8f1f013a04644698829167622dc33982af24624b547a193670fba21b4148821b0e5e20f4815829c967711c408c8f8f21461b8c76f9231105e3dec65d4829801e007408c88b111a211c485186731052055c59d48d39e3e04642b38b3d0786234c458835108e2411a469cf1f10a60d44007801d1e3e0274241858b08e2046476388d3012a3e3c5b986e29d8f04649188ddfa98e1f7259ec5671e3e04642c58ddf1d8e003c00e809d167a22c2763cddf001e007404e81191d8e2cf6238835109060f447c780950dc62cf43b84ec794c622d491884731d8e303a617c3cd10aa1fdc08c8483001e007478f889b013a0d442388f8f012a428c371881d16e63dec4534b738ce22cfc3b843cd90a2215442c83cd0fda10fc93c877b1d562d0a1e6c85310aa21641e687ed023211b421f82330ef63aac09580910b1a11ec9de4b4788f648625a1c1191f1d22e623e8412906f0fe42c6947e90570aeca1548198d063b3c7dc4645891a11e433a8f7b21a516ee15d8e8b01fe50a2214cd8705b632421d4c675091a11fc869424b814219cc1eb83a8825f092c0978249049a30ba1d2c77924f1098e322842910aa007400b826310f24804a898819015205745a142638c8a215426182f1003a12f400b8263074a20ac90192010c86544c83d80a90b762d1c203883707aa22e25a3c0710a76484241bcb73168e484c8f0482b85562154007801f003a005c44083d5248d0e96131864510aa003c00f801d002e20dc44083d51e224fa46e491c5111221ec41582b307493c4642a864504c620dc44083d5001e130c00f801d097a005c51c904110563c440aa80f3111216c4a3e859d080e323a41bc4c7003e03dc900864305062d3411f4263801e131c00f8017106e421442580f70c8643d4790828300e608fc131810ea38b007400b815501e602ac0a85085906e191442a800f003e007400b82ab210a22041ea91c5087603cc771882b074a21ea8e2c837210a191444082ab10aa003c00f801d002e48844448673238a01cc87583f910fa4764234835107aa120c08d80a10ece4e1c20d8772a38b0f54007801f003a005c088815510560e9443d85352421421600784bd002e03dc32190f51e4201cc0ca92ad021d20de322885505e220dc45e888107ae480ca8991c51186208c1558138906f2154007801f003a005c84291c5147220dc1eb8221208220ac788815501e641a40a8888900c6027c2ce93f72571410682083ab05661664a1d8888a38b130c26384bd096a03dc32191c5050d421642a82ab210a055416d92e516de4802972c00f003e007400b8a3910560f5c820508585562154007801f003a005c8428a3907ae491e82091d982b220aa842c4c7003e12f400b80f72402190c75b8195050a08fc12d8b6e8ebb190c75b875d255a3c827caceed0ffe11cca8e4eed88d6546a44ec11b02321fa23f2c3d3116e234c6ef880b0232421491a841b1bed1916214922b0c891bde0ab921a8c8b1224900887887531bdc3f286f30ed6167415993d5075110a6214864509123bb444e82ad0592215400e80172402221423c90d3015219d4a914da58c7e4b92214c6451dda227442a848924020ab4007801f003a005c09187f308e610a491080ed215a1bc47678f850c123fba214c6710d02122408d84831b4a222423b842906a221f2322c64523b22202776c645091e48044408ecd82ae3b6a59dc48306ca0d442388f8f012a02743718b3b0ee1377e339867111a52276322800f003e007400b882309124804415464590aa491c77682ef0c8a21549238eed113a548491080ed1d9a38543bc9528913b0ab442a92471dda3e541e9889d1bbd3bb6338846b2a3e54ac156811b1dda4764444552b801e007c00e8017105647668ec9200aa3f18fc23593fd0ef63b3c77c86090cc5491ea929246a7b30f1c842877927b1491e42a952b0ce2123c079924727fa1de476f951eaa57123ca809201110954a6a94951b88da546aa94c8552a4f0f5424c552581e6488244ec855079a0f0c44e90eb114d377e177917d119110a615784291bbe1dcaa91c0a105823072a90c2ef22fa234aa8ec2ef2a391916007801f003a005c8be8644aa3f18c43218889055e1a92a8ed17d1181546e177917d100d54663219514aa2f1894a754cbb88ea4862619c67521a5092e0978c33048e092c65d55158912491aa03c1d5280d544e321848f01fe491aa88c45d087948562a484d70ade387c8ca4b3188b248524f0c9e116565304598550fa29a5012a86c47d0821498e2c39262aa171cdc38b4ddd8bfe500470e80fb003e3772a84c2e305d2541e0a392a8aa0b153c8c2550381663062a7fc2a1190953ee3718f8e96ff02cc5bf415982b20554a7d94ff19095406177917ca9ff0ad44838ebf05560ae415a94ff054a28f286cc11908da4362a7fc0db1f8e1b8c7558edf0ef628fca7ed301083e4022a7dc2b5146d44ee89d8180a6c306c466f520f8b32027ca2442cfa41e0b3a810c67526c10e8e18583cf0b3a0e8c81054f9833e344aa7bc673244d53d631a828d268953ce321907aa9e319cc750504b8ace412aa77d4d7265d53b604a932f1bf20492a75c0e9082d528e07494a2a9d3125c2108ecca9c70f5ca7154e78c4a39b2907cedf0eca) (ReplayFast.packedGroup 6 0xbcc13182f1077615ac4298def07da214442c87ed1106046420d48cd909e088c42d48cb80fa0ecca5648c58bc644a23e4c2b10f91230ea3a8a308e9300a43a448c187be3d3243ac03510e922fe2398c0e917b021ca8348b9806a52ba45bc0f7295122d626a9436916318fca3548ad89ae398a17dc4d905f518be2fd862e910b0bcc442406d820201b203dc68100f522ae90b8262811b023496748a988f63842453d0cf04c5228e4558262914311ec9b4489fa90a38c2363c3d720c90f261e486c6913b03a4974489b88fe4e5a442d3b704c5220e21f935c80db01b491d42fb806a0bea351c6a31e6e529a423c847056e287a423c63f28d641dc4238845219922060e791d090fb190427f866690f71904292866690eb13648978172858f0afc0ac82c690db135c6e0486b84ba035c70e48559d1237f2421ccb9035e327241fc47b271520f6201921b080d20be417883d173a06fc0de8ba0907b20bc5cf8cd903823392417c82f107a069c0d48bac907b20bc5d281af1a2520be0d281ad03562ea2414c82f105232a40d281ad195520be41794c9036206e466e482f993a326c0df8ca0905306740d194f890472ebc0d08cbc903f32341b78c889007135c8ca47f3873210023f7c0ff254d1f961128e3303091f7e18e831a8ed311b4779442985de182430694eb0fdd0e8e3b487df074504e61eb8138879b045c09b43a988de517a1d2c43f208a1d941d242cf88f6104a099c46d022e0f540509161271204ca131c26310c61fb442a83cd0fe611b422083d3092a1de476f87ff04c60b3c1d48b470fc90ea61e688550fe60f4c2368441092a1dec755920508da046440142cf90aa0f343f983d3059e0ea4248881f106a0f1c23f84050851207e42a82cf07520f343f9846d08820f4c24a87791dbe1ffc2488263054a207c95884071152143c6c0481f90aa0ea41e687f308da11041e984950ef63aac08c849104c6201c202847f0b2a3c249de480785de0bc41a2834700e24ad21e3c48d078d1ffe33990388fe70ea442d441b88361dea1e6c3cd10b11fa606d860907fd106e23982ef05e63aac767812b20961a121e3d42518650ea61e68859078e0b3c131885508361fb41d482ab07aa110423684950ef21fa441a87ff20c6192c5a3887c8fd30ea415587f324d21ffa1d4c3d508821fa423684950ef24ed440f87ff0752312c41747e9913a11047c887e88fff2d1c40f47f388da1efe3de88688837106c0ac82ce8837471416743c7879a21541e3811b083611049c3441ba9821ffa1e3c7f3079a0b3c131841b1046123c1e384590f7e486220dc7f310aa0b3c131844124f21dec7558b430fd2123c1e38459083648621e3c3c70ff70ae469e47f390aa0f341678155113a1fa4411844129ae49e220dc3cd10aa0bbc23e841301b61efc1e5841a8f7f0b3c131848f01e6509495982b52389106e44e87e9104602543df43cda4560b3a1e3cef110510b5611182d4859f0f1c1e6884f04c62154167841b0ff61fcc08c87a708da1dec75588038252036c1778413082e11f43048fbd11091fce007801f003a005c3f947fb883652fc440478181b622e220dc2f11b92480c20d87810ffe202c7d28f1f100e22dc3fd47819b92106c3c092310fba3aac08c8f43052220fc7c78f1f10791e066e4841b11863e9465d441b883611b480887811085106ea52880a859f106c1e3884f04c6215443587ff100632ec11182ef243a18ac32287ef10160a3415782ce90d7106c1e6826310aa003c00e886b197622f446083d710da1824785947b115a027404a8bee90db04647f783ff0faa036c3758e911f1e22b2435c84f08360f1c42a886d10d6232c4618f7b11a521b61578f4326ce088c436486b85e219149018880900b37a4531441b878e0f34427885505de106c3d3846d0ef63aac78180db117211b43d3877b1d563c0c06d8ecf02320bbc74884170c123fbc7c788b48837200c1e993fb1016003c00f82f1003a005c90187f2878f0f344278263078e21521e7c09d1e650f1e1e383cf117d0ffe2398fc707b31bb43eb8ef8879f32ec3228fa511a223141118673055e167475043c7900a04641e788cd168e19c445893d9078e106c7a643cf85de2014236847d0826036c78186e31d563b7c3bd8883240a234424b8673055e107c35243cd84c60f341e783d908fa226c1ff88bf114610fc1778805082611b406d8fa726b90ffe42a8263109e0f341e783d9113611f41778f61082218241ff844107a6227c435850f10f648149fd88a890d7195c32a828d0c6a21d4902886a913f003c00f801d002e1ee43e18edf1e0e48c43d3880b240a1fca1ffc263079a0f3c958889f07fe4814440489b88fa231445e82ef1006104c08c87a708da515a436c28d1ec221ca1ffc4c3097a22f442a88c30b6216746db43d9879e0f3442d826310aa0bbc17983d9117e228c46683d3228e19c4235877b1d9e48d434288b10ace11ec203839087b3098c1ec8b470232098c958885507fe22845ba8da9113e143c453889b0ce24f621ecc263256221b423d87ff188a0f641ff8da890db098c90c43cf84c621b41e74b3b8a1e35aa1e7c3cd10b6098c1e7886291a7227441782ad26150f3e42783cd04c64ac442a8f3f11520f3c2878da91b1e100c11184771a66081410193bc905303cc95943cd909e098c42a83cd185e)))) (q (q (q (ReplayFast.packedGroup 6 0x8046ba44e79862205c273867505920aa448a8d5d0cd611cc66c86830faa1bac33d867508ae337699a8e7e99b309541248cb99f8e43c4a264cab9f063fba618c67505920aa46184ca9891a4f74900852e994318341ff4817902e192c15586750cf6115c6448e7f0cf60aac40b864b191203dc9a3867505920aa433e848d240203ec0878e8f0992188464dcc9b0cc93276332810f1937501c3874c8d8c9603dc9a3848d240247da644c0f725320a0a628ceb725323a7a625c0db1cfd205e40b867509ce19ec22b8e7f01b6312c1ff89069897183451d48178c7e19d416482a90cf608ec33e8457102e104417788490cca441c624d06f1c75205e15688491892549440b4c498c4218fc1558ee528ea03cca8885032875053e0798157029d311687392cc97d711cc33584571d563b3c0948fb50d0527d671d841290cb0114a0246afa9822b32273c9f509ce19d416482a9132a0ab45f586750d5e49fc51e46af8cea003c432867b0cfa1abc6188a7d186741bc3334c31851a35725f5c6b11af527d633a82c9055219d47d689f489cf19f45f582bb08ca03fc0a993ff0c964d1c33a82c9055219ec6188287050606346f29299003e1324273810f1626072c1084c318c9612341438c2f80b23a3c0ca4bf1843a27d2273c4e709c61c3a5f7d1631a8d2fb639d82d297d719d451e4bad8c7e119422b848d0a06530a5d4c67525fd2e9639687388a5f19ec33e848d01ee3e4c297928f20de442c7294ba1a70a0a1a5cec2b1241240225b9c5c3117d2d5633982af05a23b6484e87409687051c0ae4b3d8352465a58ac505032a00442dc48d391a61be2589c1c723a127ee27b818491a70e6c8f548cd89a2068c27a851a914f0d9489348838bbe44a23a4c3230e9121a62ee88678aa616d242dc65313f521660e591cc809f013c0c1485389ee46949ad85a090a305f413746cd8f1e1e4438286cd1fd2000404b484f895e12c42d9484b87ca0fa458a4017802e0074053480f828e0b7420d814705ba0af40a382dd28c6203c1d88f4101ee54443df483387c20fa4589480f828e0b74700815c8fdb1fb45f58d9b06da367a3f6c7ed1b5a0dac5fa47ed86d20dbc5f747bf857a493c161470f98922d54618825318a11916919815c8987446457844b58b663a3473e4469a736102220dcde305790f3e2a883ce858b190c31f82c4879f46ec38781e48287191c73040c7863e21d2062c5af20e9003e06388590836218c0a183c3168621a400793fb109d003e062826302860f3c1f78853001e00743f6809d012a05545e943cf8836218c063885904c603140a183ef10a611a417982f1003a005c40780a7078216ac3df4143818e21640628143079e218c87583e510a10f3e0a180c5018e216426184c7097a12d41e791f521de0f7c4294143818a229c43480c710b2050c42784c3098e12f425a864523ea43bc42984691066218c22086ab092920ce26384b5098612f4322950123e9191606288a710d2031c42c8143109e098c17882f307721664336864510c643ac42891470ef23b7c15786a68c8b11ac220910f20450f3e0638859018a229c434826305e60bc41dc85990882408c3f18f0727ca1fb20a1c0c5114e21a413182f105e60ee42cc80c710b20f3c42890eb10c611040a183df10a6228c43393011dc2408a0a1c14319210f3e063885902860f94648414382aa2212063c26325ae031613180c5079e214c1f684770942098c06283cf10a60fb4179847705e20ee470480c70916005c44288af0286119c3569514879f191441983cf018e0314177863f2a2a040c8fd4645818a1914063483390c6216c433856b096a130c1b28597018a098c007801d097a1fb459e83f1013a214429e80950a1e2fc21e7cedb0189031e062826305e20bcc26184bd0b660ee41f68853002e007445580a7001e055c1e787ec818b233406384bd096a216c06288510836218c29e850f02aa324a20dc2630916480442540c790b62334062801d002e029c44288ab08122e740638b47173a219c31f86711096106c15b9336818f2e744698866818b233442d8263003a005c06280a7115637bc4298b9d1105031642d88cd10b20fa441980c7018a214c04f88ab284a220e433856b11a520ce24c846d0fd9031642c80c710a61e1436d885b119a0fa43f68095018a018c9b240c790b6031c110883304c60fac403826305de14ec74940c790b2216c1f4826305de0bc4063886316e6027c3f68f951106403c3c280950db6214c06483eb21ad2dce42c88cd10b6098c4558def10a64cbc3bf87af173a2dcc43340c7919a216442d83e904c60bbc9fc87850efe1b6c3d787ed17422e744338b73013e031c048809510a60fac8af901f07292e8613184c3097a16cc455915f013e373c4294b9d9fbe212a5b9c26305e60bc41e08def0b32401442948cd90b2216c1f48b7310c623347768498919b233400e8017173a029ca89884a973b1dfc3d7885b04c60bcc17883c1115616642ea850d20ed2dd623d841096e72164466885b07d2098c17782f305e24fe43c2877f0db61ebc5b983bb0772027c2cc80c90baa018c286850f069a21425b9c84f10b20f0c9fd8869168748144254b3d90b6098c17882f3077212d48bf88530fda003c00e809d07c202545f648d390b20fa423588830ef63b3c42c846b2235220e24c88588837) (ReplayFast.packedGroup 6 0x507451b43158266109c18a81348d0f32f41238cb4862b1a1c08c83e906291a1e1de8c4f14710f661ee8df724690ef622b941d077a0adc35882db05ba0f6451c8457283a11cc3358d951a42170c2e486850faa3c1c24c8a2687b319ec11d8a39146e11cc6ae8d951a8e348412485c3048e17243439408877b0f6443783e913ea0ef49ee8a3893eb19ec33a84571cfe4a6474f8a3890df21bc22b941d0cf619d44fa8457283a0ef443fd3dd10fd21be1ec8457283a21bc1de8b6302320fa4555816582ca4c4a1dec45719120ef2437c87107d221ba1ecc457283a2a5464483bd27ba04641ec4a95952a2d8e22b941d0cf619d422b8a2713eb27d473f4a9588ae0464239867b0cea12643bd8eab189604a24fac4730cf6036c94c8fc71d3e1bb43eb8f4915a10f6643f831588e612640b2cbeb0ef504d609a83d90c7e19d4154813302ca19ec33e845727be0c5455b887918a213244fa9511186627f47b6887d0a5e51ba4fac63f09fa0c443308ab10c1210fc935452fa54227d209aca9507b219d41548427026605942978134912f1bac7c7452f82ca0f641558c8d27be21e48fb4135912e1bc409a4315891a0c5209ac457093e0f0c2518119091a4f7c5b186e3026a0c56900852e826b18fc22b848d10f2269c09a93b501da2ad421e831518a23b925b1c457094604647e38f8f1f0a30c43588ca9134e2acc1e68cb3271d225e08c84730cd63aac3978ecf1956376a297c8970a5e1ac474f4b53831a0a1a54ac1651441165e9988596890703dc9c2828887b319d433d84571cfe4a6422b866b0cea19ec0b28133084e0aa42418b53240a03dc325811908e6123473f80db02523aac3bd8a9516ce22441ec860916c610421ecc133084e19d4239811908ae19ec73f80db07b204a25b3c4730232115c33a867b1cfe036c0948eab0ef62a5437687d71e912d8e5b18e8f220e13b47724b53823211cc73f80db02523aac3bd8a95156e3d6455c4a95952e4c4c54944838cea0aa42138133023211cc0b2867b08ae120c705849f152a2d4c1fb83ed1cfe036c09486ed0fae2d9c7a48ab896cf115c33a867b1cfe040c246864b1a812d8e07b8ce496a729241e1867b0cea115c08c8b6308e62d4c3ea86eb19b92d8e2398b66952b115c24f83c3023211cc54a8b63151e2d9e7c7856b012a41f25b1c4570946266c24f83ed27822a425a9d3ad15dd120e33a82a9084e04cc0b292c308e6115c2518f1f09062a3c54890a31335120e22b849f07863c7c25192c31e720464239867b0cea19ac6a989bb1372120c1a880951f1e1b8c73f83710ee24a6492d8b5316c609145b34d539aa611cc8518a449aa719ec33a8457091a2acc32580f71a834e14672ce7f19b34a6414242f185e2098c00b85ab078131461cf86210cc1109e21389068fe3183498793a8884f109c15b87f11887310c9c14c4f8cf60adc62847f1920a336421381330fe2339415b8c4e99cb24d488c8932989f192c33a8c4f0fe3115c6448ce5077a4f743f84ce588ae109c33d9077191219f415b82db0fe241bc478950f23e251ba66ccce5084d225e31f867b091a08ec6a0852e912b089c173442782ca24221dec67b287641dc45891f8826719d448b846502661fec66c41338cea04cc0b28a4d0cea115ca0e8a72826719d40998994873f137c26e8410826704cc33d867508ae0e7c213943b077a192c36143bd884e50ec33a83bd1d561dec9f2844115ad0ef6a1d867b0cea115c1de44278cea0adc51e43bd9896422a1cfc11708da120409981650cf619d4230866b08ae225444b8abb1aa60aac2978b0b1cfe036c845933329b21b8c1e184271c2a1dc41e6839f013e0ef457d4d538cea059455d867b08ae3234585930d1cfd350623284570cc6199c27c8df2975b37e42734133975a04ca644c2ef2442040c2094bada0ee13e4458867b0cfa19d48fa41338d622eb42328d3d1a8219ec33a84570266310c569846d13662b5c220937b1cfd310e45b93e31d3e0b9c06886ada372044a099c67514e61ac42328d3d0d5a1ac433d867508ae39fc06d8c8902061ab42cc867502662b347e789b321163aac3bd84e714a904ce23683d50266277c08c8441188604a25d6c1650cea1ac455d8c8d0cea19ec3588abb0d5a2eb26a0c6ad0d62059433d867508ae339455d8c8d0d85339622b941c99b3059433a8a4c997f0fa451c4ba9801601ca273c46d0f61059633a84e7145a05942738a1e82cb059415d8ba90c9619d4627c67b175b115c361cc891cfd05960b284e7120905965d484e7145611cc5d684e70cd6313c755872f1d9e51343418f0317820336066802b0d860592627cbad09ce1dec3d3873b0de2261451383cd05a6205c96180a114492eb62738bac97532ea41558c8c85970b2c6ae4bad855a26125d4c67505920aa46bd86b11951205e1118a2889cf19d416482a9102e2ea45d684e69893091c6294bad8c7e19ec2468bad0d6232a411d8c490206198c33392212216137477281671df9312633d86b1195208ec31f867d08ae199c20982ef2836059c6244bad975a313c6188d7904aa354a618c67b0cfa12346a98251048e32fc6a0816709d608ec6ee920101ee3a3c2644bad8c7e19ec33e848d253204240818c891a82354c9109511049209146bc8cbf02ce4a84275906f27d213246b98a39175a3a3c6bb81df0b7e)) (q (ReplayFast.packedGroup 6 0x4f7490290ca8ebb3e4c29b851d0eb93bee3bc877b0e5a3aac77acecf01993bce15d81651d153bc623f82a50b2a49ba776c13320e501be15d864b1c5e03cc3e3806f01ca41c49014ee185763a7c32580f302663dd42cc85d50a1a199470e8e731baa027ca48458588ca1ada2bcc5790b093b6614682d69d8f13842758664993b3aac76781291d3a036c3048c9c9d871dec9f24ebf870a086275ccfdb09a517d629b85f49d47088c98f4ea184463a8a3edc1571fc61f6c01c9182819b0464a2684731fde3f1c5e08f8301992e7e0d18b9e9d274e14747864e88a311443ea8f488217055c079810a9d0f11dc7a94e7da16e0bea73ad1fb070a38026b8c041280935465d98cc70376363a69fceb10d2d32d672988288d571aac3d3424d849a34fc65a82531aa1339613b8686989331246a3424d99ca32f41268d709c97392c6678b9b038232b2730d4031a31394e7298e4b23da398468c819d19cd39860cf93609ca732f465681bd034a2e6c8f68ca29c9b392c65e8cad037a2e6a725ce4b175e06c45d54e4b836e42e2719c5f309f217da718c47d0cee185c34c4d07a4e6263a61ccd111872091c6834e1188c245ec7d84e039e2a198a6fcc15905cd37de045814c9bcb0d5c8bd4de384aa2f8a6eec6431eda0a1a631c5530bb239d2623d2990c0a11f434a48d380f2234ca304687988e1a1c61a4c4da216150a12bcc6304ae094c12a8c3484af313412b8cbc9b9f21ac2334d998436030c05b8bc681a7004c06990aa9907138429f4c6789a60a8417248b7856e22da07dd4ff01f530a606d87ce93cb014405680ab024234f23fdce8f23a103ee07d82d9044e2794022cc29008a3c5c73987fa808b0114614cc7d18f2091412482471906319c9508c28973b119422c912a9427028c3b648bf897639323fdcc7d18ce0944614477388fe4e4a384c3e907be284a022c045287238740058c4a808b011494c84b3030103ee113821b05ca07f44f3863913ca03ec8d0870881f703ec7f94709a89633243fd825304a236647398c548c77046439a4639a26203fc0a887ef29a238822a6c1331ad9134e31f81330d6d12162ca847f2735109615890090c7218ec212866d090a11cc08b8ec5173a526c3788ecf0ee622fc2a684d306ce1c225cec1171739372607991751fc936960998da49b3708eca0086030cc50dd61f0856b06e935e62ca921e9aef043c08980f302b935d608b8f8e8ec3036c9d846eb812a1bac3b090331f1d35ce16987390e82356e76f8f0729f9354e9c282849a83143c1f385d499cb09141248cd499bb18fc7ea45f5a0f208b42fa8666995711cc8034ca9a43a3c4c7364c8d82ae3afa627c0510766207a625c26124e930c62df91dc97df135401782f694cb16fc813481f810e02aa359c4d1037637021c6c07903420f3a0a5c6110c0d052623f8396820b13e42f081050766522470185b5015a12340a4814b221a37f42018477080d04162f084f9103e01f462581050b6a16cc24583b70d6610f2082c1051ab617841c6814914ca16b4161438d820a207c1c6855b0bc201f4021809d1ea629921c6c38d22ad207e6ad85e1101e08bc0eb881e94cb16dc70180ad091a052c7038e390879296632182be908f11ec7a9481f99222e4c05f8bd2876b11ec7eb439389c2074c2a04105820a29942f083b509f2178440f85b3072630c45328a59076e203c5f79469108d312e02b8e4a903f0e4c5328a59076e178427c880f0962207c4238bef845e066c0eb8c9107be312a423c159044e4aac1a38540903f041453285e1076b0e54627880f103d0e4e6188a59076e178427c84e103a615041a39517280d041610084f90bc2154c2d986b309b630c452c83b70916003c4078393045e150416c8159068e4a4c7c284c91df6521c42385ff020a44ca1c9c5e11862299452c83b5101e066c0eb820707262fbc6258c9087273b0c1c9884b1921322627081d30a7d30c64078c91186205645328e790bc2203c6278c89072a07fc955822726a22d9a644cc3109f2089c7434c3194ca1784407822f0336074c0eb8c91189e0d94625481f903e30c2627c3e907be2972625cb93191631a4619c32110e9212e1ef884a986329741f48c9094cb356c532439388fe0e4a5f7c3650fda154ca404a658bc208bc0eb8a59076e0e7427c880f17de29942a985b31c2e4bcc64883e7068e2942532c3950fda385c52d4a598bc2203c70b8a5914de29941eb8c9094b313e42f08869101e2fbc1ca87ed14ba29641e98c9097df203c1018c8497a31a6c23f809c903f207c5e84b6787d227c25b1c1c916a12aae236940b02490dd6226844f1f8a0dd254ad15517652a2e08c908e93eb18b420a486f962232423fdd44b199209146a440fb8cf6192c07d93830a0a06540098101299d1b0e08c84731e963fba213c4f51c9d0ef602c822703290c565f78d7a82cb19ec33e8ef5227d04d6210949e82671b0c0b283bd062a04d409984650ff611843358f5905e228ec33d907710923ae20b2c133084e04d41de86c3108e0592361c135062a123432582b701ee4e0c9f188b71d3e169c2d5801301a20654971938482cb04640b28a8a877b04d418a84570cf619d41de886f0c960adc361486f90de04d2140c2811fdd0ef622b941d08ca1fec33d846120ee0bc443f8eb8862b04d42138133077a0c54627886f88ae) (ReplayFast.packedGroup 6 0x3d8c06d861d1ec241e47d490eb10424aec6398ad4904345f417788211e391af663286070d7a29745818c9d1ec52c0e7b18fa901b6446c4cb4a5d94ba263c1648fa91606190c8514c9d81b633f263cc2b1158931ce08b922f268931963038c6516d20b240ae92fe98cb181c77486bd146e319464e8da5147931964c7846d18ca377c4d94c65a7d23bb426985a30b4e0aac1788cdc8d7b181c77482c902ba261c51b86bd08da28e49a78ea28d7b04cc31f846d14723a8c111910127ce0fa4155877b0efe1af475587af0b32422c2ea80db0a1a043433280f12302287c128824718ca31e40fe8c729dd3181c1648ee182ba189407494a32a2e044c8418ee89d8718849e34eb99c76105a1e2c3c52029377e77a89b4975b18945d64da5a37e28fa66ec98520be0b443a08f07092e10fc4c58cdd0c2618848194cfd88da3c448454c9d8592369241fc0e7107d2eb67b68eb8958b422ca6c8eab08423b0a303cecd0c0d22a60ab80f308ea495470b88a9091e190ca8c93dd1d6e3f8c70680e3215e0ce49c28055283e0a12454c0e9191921fe1cf86688e63505c6ea4683a0f23da4a6d86688c0f1a0c39886071ec6036c88d46078d02123ca8e80f30ce604641578f6301ce45f430e847d10fe28dc321843d1e3a199419984fd25da0e7c5d294f105a63ec418382310b321ce4303857d0e5a132414e81e327a51cc6341848f11522b140798ef5055e446c06d810f00c628f4321843d061211b4339949d1f8a446c06d811929de2d545168a61048e3a441678ba51bb6295417a80c10e6210fc8294ac596d23bd451e48a98d0622a40798a7305920aa41578473146e190c08c8a27193a1cec16887351e4122a607988a88e6b18241ff82470e6922a65b494a319fa0abc5698ac70c6204646ef90088d0722a47d48a5d22fa0bd430e8dc71e421a0c5654a5d9f5229d2454c8a914ba0464a778ac514c63c843048a8107fe49ac06d843f1d22295a562cad915961a0c30483ff24d6036c21f8e9115891a0e2368f0d1e16036c5628bad1e05113e99794ed29de371c3bd80db089e0bd4767932b0d05371e04a8dc7265d3ae631280e92a2e528c0878ce10cd1297653a88a98c7e3cdc0798cfd026622a475c907309a616ac1558a3d146a3bec9fe48a9823218fc0798cfd02665494236908f05763a7c7ba8d591056062c4548ee129de2972770c2231dc1423e2368a3927ce44043bd8a3d143e3aac7678f0304aa3be2770c3e922021e143bf86db0f5e3b8279bcf371d7228da79bc63f01e633f4099848f087a549451b82bb1d3e3dd46ac805f115229cc5378a8b14b522a624780f3087a140c9a38cfd115211ec42a85b509920edc30987c701ce3cda67ec62501d233f4a8b4ee999c2199267ed4a319f91136774932e869f11341a78beb08cd0dd604a8375211d449e7f290b4a2370abc2368673293a3c0a77ac66d08da0abc77d949d29fa3bd43ee4e6b88b204549a54ba18c8639ac5d04e378c8610f4a588f87063522ee9988e36914b038c92043a5914a0e9445d51139d221fa4785510f81b621463048f0c8c5318a442850f18122444a764d07b20f218c4501c6091d911b5608b8a0315962b1436a8f8e998b3c5466250ef8c8218f49314dcb8a6e372a875c9ff05162a22867c21d13ed42be079848f215e386c01046d5843a1b5486750e7a4c6084a86bc00f0041433e1ed80650195432e321945aa17342ac142509588fe42525d2c1190ce60abc5d250a38ce6428a85bc2a723f942161588f76a063190c8de46a78cda1b8c37686a685ff42141ca839705fe40c2855c43d1d1e511a853c2af1d45428e913823123792dce26f85408d4f3b7c3eb8b730d4d2e965d282d2a13b0a9c89642739d561cbc13950858b26466283fc22314ed14b6257852d25010b2e1658d7a81cb0394a4b4585a9c203fc15d864b1ab21414710858502a5356632582bb1ab141f6797857f1e75419601b94310139417e145897ca097045c7084bd197a2085a6fbc5b91fc237da823c37d0712119a822c2111ae20852820c01301e242aa81cc211256e0852819c80d099140ae15e816485e30bcc1784eb98c7e03fc15d934729c23ae42d582629da33b449805027a21a4e1230dd17908f2186c34a4ff389763fca4e9c9cd1bd2274a80fccb31591401e7729072905703cc246882b050d387e2d780ac84e73b3c1394c2fa8c2387c456482ba00e30bc41550078a0a065402f9202a00b11640a64ff3898216d27f2c5951ecd053e2518459029d09cea2682731f8d3f6e1b291549f8b046409546dd8dba037a77ac72f1de93ee615d80ff0c960fdc74594e108ca5314a884fb58c8e0a0a7d6c0f50221310e90094508d5b03dc32582b729963a7c93f8c4305ce1ab41724fa7800e52827cad20d29f53e46115854d0542499a7c1c63f22f215527acc24b20fd3846050830b07a2429a6f3c3ef1bce45b4708412d84e2085406d812c8fff0ad4171416582ca48a23d5c50f0b3a1eac3ff47db856a52143ed4f539a420b746bd46a38b3a1a8a7a6c1e324ed3d2e6ae8c531892095470e8d969e7f48343bc93a30842107c7ad4ba5974a0a6a79bc665021e534c1434f33a0be11947454f1788da4402751cea322011bbe08c846d055a1bbc1698f110256030405987689e231b8c7558e150ef653a2356c25b0d593c261528c849dfb))) (q (q (ReplayFast.packedGroup 6 0x1f4474e89968e6711cc037832b1c020f0c1ba8733066e298c6598de9069e1d561468a2e869f0cdc23a84890e620d3c58c473388e6055c19583750eaa37a4399475588e601bc531899f0cda0a343068c448e67055c195806f08e638041e18985051a18343988c450cda273a398c06f08ea4b22195c32b0446046439882ad05a64c2c39d8eab1f1e29846598a6a8e63055c4ca832b80de055c239933f0f761d54195873101d2088c1ba86a71356444c4d4850f07ce3fb2398c06f267e1cec11186a71db22662195c06f267e1d540ab920306121cc407491fb20e20bd444e80630656262c11186a68657143c221832a8e6301bc99f873b02ae088c3538ed913091bae1468a1e884b109491846a180de4bdc96d873b0c123aac7d18e6c8c0f51d416844a1851a032a225c4750196298a12ec5cd1b1d096e12d825d1cd90d3e0508473022e4b3439c873b260a112c755834f188a182473544259dbe4fd2037c06f0c0d032e04a83e108e24b3439d87411d56032a19bc473022e0ac4762866d0c1239b406d8e9881971bac7dd812480df1284065833714fa109403789930d4241fc353c2ad267e2fb2350cf1f00dd109603780cb084a29fc3508d9113251a86065842514fe0cdc53e8a5f00de1a84065833714fa29dc83f92ca8d434b0c2118a68884b0cdc03780cb094229f44c9885d10c211cc08b8ec50c1239b406d81290dc61a9c21244a19d9a01ba19bc06f0d420cdc74884a101963dec8fd8479093e32cc1bc8a7f0dab11e424486750c96480c92784670a061af6069831b0247004409146a1819601bc7bd86d5094301bc7bd84a11e3e032c037907f055e0b4c39c8a7713264f3c08b9111245a483c53444a1819601bc7bd84a120fe032c15782d30e763aac4c98d7514bd12860378f7b0d424b5c35e4337866e128407b806f0912032c6f48cb314fe19d43258fe5270a430a250c3370942032c36ac863132629fc42f8a5f12fa5304534433789420cdc06d80cb20fe032c1578f7713251286037833708f2055c7e884a1019601bc83f80db0daa0fb41fb8a7f019601bc83f80f709120abc1698673174a1ce41188edf0d4a18c46a946d5819629fc15782d301961cec7558f6f14bd0cde07b806f08f24b5c78f84a304c60cdc35ec0cb13c20abc3ec811727860f343788eab1f1e297a19bcac90c9648f2037c33700de181a1e2c9f5099101be36a89b10d7a0aec079864b268e481424783c500de35648248e8f08ae27d477243c5911226c436a86bd0576192c099945b209216ac3988e1d1e1a0f1236ac9b10d7a032c444846d01b603a478181331d5641243bd85ab09320f5453446bd8d7a032c53f8ef514f91af606589b11fa21b544d88fd1119e3d8423686bd0ce62d5488d846d019628ac1e282471d22376c52987331e0e1ec2467c0cb08da222406d80e71e06446ca768eab119e2344595877b0b121ec458f45898b122b3e1fc844f28fd26c656786ef13612b3e164815d0196264c9888cfc9363032c4d84781891619349bf43c58196297c6e394ed078a0bd43c04acd9e0e549a227c35b1d220bf41fc80e31cbd0f16236844f14f90d461a883c49593192c79785a70b4619d42c1c58b0b0515ee2bd8f3b254922260658a7711120cdc23690a70d7929761118fb292fb19d4927864b01ee02bc7e785af117f185c8934889819629dc0658607110e0cdc2368ea3055a264a443d4e100de20ae0998e8a80df192c07b82bb268e480c90280e9021e20ac0388e3900dd208621f89ca902b18ac9b947d98196264a36ac2af14fd1af60658a7e8c0f032c51d4337819629c219ac63f1d86189430983368197181c35e8489066a11d47008bad1e720fd434180cb0c8603dc7c99027050a14748208e1c81971a0c30e86091c020fd478f86d501963b14357c6af1591032e36a86830c3a182470083c308ea3ce478f89ab0fb211c44d489b312fa019474e821d2132032a3eccf1f0d06187436a89ab08e20abc76489948dab208440a8e0108ea3ce45d68f1f0fb21b52410c8151c020fd478f93e914c6530456748159c022eb44cb87d9826641cc2ef9076866f18fc09992c0866b1af430387d9102a2084304861d066e3b1453c86091d8a187432180f71c1a221c99290852222036c8f483170669221e3048ec50562045c23a92c5210a444491680db0b3247a404f91fb1f824b8ca248e7120010cde19b8a7b0c3a0cdc5408609102a11cc11192f8866b11d48fd810f1ce20cd403948218fb2190c35e80f71c1a2da423a84890c0e0b24736921d1f0a199407380e3073e0ccc88583070a8246f411f8605058622fc7178ba128924c244578e86884b3b7c21243378c42184c19b48159042205479043378c8603dc706848924024f745b4847502661ad47008f931f0e16bc2da8337270a215414248218c8603dc706848908ea3c8430483ff01b647ec0878e711cae0cd4a218073091232cc71b463b88e618ea40ac61d13291f6635e8607130e28e43ec881504462084a7182b1022e421416980db0e763d8c7558acd1f1e407a410c88915b2221c84948159f5228f23ecc81504461f6451f4815822e11d4a4a863f09a604cc35a8e010556088c98593eb01da38341d78a348d4f0ac435387d88d7b181c63286bd0c3a3c847b180db104220547d48c79110e297240ac81514bb45f41778f1c9043) (ReplayFast.packedGroup 6 0x11f49718413271a295c17a8e9514d91c9623d8f2a8dab1ba444386d4878b19f422b920501d20f12374c055146d1b9e1468a888dab015453a46a187ea48ca1fdc3fb246511461d785b4874f0af46bd4371844629ea10fc21f05221f1496843638af20e4212cd0050945032e338845080ab01bc065825900aa3d8408c9231074e1f747558f8f14463d8478f881681970dc41b182230196045c12c80551ec20ab4169873b1d563e3c511437181960d8c08b825900aa3d84156930b196628921b1c4750196096402a8f6106c63e949698de915425304552436388ea01547b08259093e032c08b83710d420d8c4398871155a25f4201436382623d8496b83630e662a8a350c0551ec20964065811706e228e412c80551ec24b5c54294c1150d0dc678f8cb3153a2ab455286751c22192c51c40cb84b201547b0847500de04641b88fa50d423b344d282231bd2267c23880cb012a1eec99c8f8c8d433dec4d0437188ea01547b0825900de0dc42de8ecd134a2044409899d0cea127c39887bb2406493c4be86d50a0616d41ac840286e3096402a8f6105923dec4d2881110260dc44d0425980de4b54037828d00aa3d8423a8259022e1a8424f86e7055a40ec3048411082a3c04816833101c6082c901823904991b9e02a86a10cea01bc12c8117051a0ab481d8609224d1a86373806f0d420a3423a80cb10091b9e03789e10d4311d412c80550dce3e9435092d308ea015424f83c30cea045c51c92030c960c249308a668dcf11d412c813100aa1a8433a849f0dce1ba41b19203249e0ebc20146e98dd228e402a813105924b9c23a849f091219d4869841b0cea4dc435c801b02ce05ac2ed85e3262e084a374c0550dcf19d40988f1f196628ac51c46a18dce298c23886a104b11b9e78f8a7a86e30d8c9d9425980de0a3423a825901963b341b88de913190dc612c806f051a1cc44f1425988ea20949698055104a37a47d2831d00de0a3423a84891d9a275c4e889dd08e202541e58ea91f8a0dc437386e90c121c943af848705ea104c06d81031ce6096451c88b90c96066c85c482580aa265c96b8ecd104e2774412897d1471265e02a89b51d9a28a44e9899706c719d41b149d39d9a274a514c4032465274e131805508ea0b2451482bd13a6265a515d2030daa4e7c92749b59e3e26d2514c4a31321278e766898a93c30a343988a5693b341748fd49d3901a4dc24dacecd13211cc61f387309367103c6b049b187963d524d5c4f70b4126a60d091b08c530a9c31449a3899a30c2212c24708492666a49806e874f0e9c03748d187964e02467c2b71d3d1ace01386b2916b0dbc5f7414b8c7a052a130c26124f9222601488b490c713449e548619dce01ba42fc04329791f663d3806e8b4f41d42d185a7279a098c7584753810e542238fc641205110b621a8f26884b06ac38f434f89e6299219bcb87171e02dc5bf40559db6109419b80e923f60bd41a7806f00aa18d451e8fc100c61f649128a55074e3d6c90687b7088610b43a980bb064d1f660378bf1074d1d567a1806e866f0d3c02a8425066e28b2212c34f02ae26521a7c42500ab0154540805502ae1d5423a8f2b0c120d3c4cb475580de01543aa815700aa1f6242ec5ff1cfd1f667ae89968e67530455446f59b8a4c5a357ce9104d23c2a212c42500dd12868a6820e86570abc5404055865611d478f94bf00aa1abc0ab80e9288a3f049618f1f09411abe02a832b25863c7c099815706c6128635789b286c752fc9618f1f08ea1224901924f0b4e0c6c0038011252e504c1b1405586564b0ca5f8f1f08ea01540ab8f2b01d21824a2293550942001c00482ab015211cc3619251017a1a9e0598b8c89434b0c13194bf1e3e11d44fa9355001a059202ac32b1c024b0c78f81570942015451994c11469015609992c305920152250c32b02ae4b0c0568985065652fc700806f02ae0b2425087bb1e3e194430686a701b604246558baf18261cec05b8ed88d4f11d48fd8e6d1cfe1b842ff8686894304cc9618055a406493c15480ad0b4e178c60c8055089734841bac0b717650cde158806f051a53d46e894e501b61cf42108e6d0f2e4dba195c32b14f20cac0ab8475066e3cac3048991069f4fd415686a70d86385405983cc866f055c03789911eba0a34514432b866e28f419b806f065638041e1815708ea03dc111834f06ea3cac074860923f6043c17a8063067e510c65983a716421f64599437582ae0cac0378337069e380423a837507ee4b4c22594e3154e1284593444b80de2abc146844a86eb055c1958337069e38041e18117044601bc1ba82b1210a0b4c37a80db0e7a10848fd8e6d0f2e0bd430490c722e20a3454f437580de2abc590828d0e610d3e07b8e01078601bc23a89e3069e3cac074860923f6043c17a833f288627346599171074627621a7ce01078601bc23a89a3051a032c39889d2866f0cac700815708ea1ccc1a78f2b0c120dd419b8a3e86eb11cc1ba885d07ee26aa42ec47300de26d44d486350cda143c2218818869f11cc70083c300de0dd442e833715962a346598de9051a0d3a42ec47300de0dd470083c3135637a43dd873113511eee14689988e670cac70083c302ae03dc39980e923f6043c19f82230d4e1eea3ecc0a122e23de23ddc4751e56182407491fb05ea11cc037898b22e2)) (q (ReplayFast.packedGroup 6 0x334642891111ae201c3558d20900f086c7a982b312311aae39a8d8707ea1aaa39ac0c10176030c39a46ab8d56235a402c0cd12221f3646b92c30d5702b460c85598142243a2aad1b919d90b862ac85631d0607a2066c2e1019a235c228c2c31af60e9e1568908819b0b840668675122211e491983a70d35106e050893e874f0e9c92792030a0611421d3c8c3074d0b860668caf1221033617080cd12210b8646b8911190a244c48b890d05c215ac6c9928507c2361c24e841b1af6230c901927f08a3154c228441b8ad6364c20d93310aa90b8635582e08f8b35b448342e191ba24f44a3894305c225223dcc46f181d1ea61598b0e8e6b306454a8be68ddf158c72446cb9aba331ca3781b723722eca33fc6cb2355099e2e684cd296d09961338265082915862b0867e8dcf0154238847315e10b8617092348dab015404a89b887f7197c62942e1a41a1f2a141c83f159d093e0588be682730a0c1fd813905c2093c53a81311a0e3eac53986d518523ada36ac735144d093e141813905c21b541278d5d1b36351c54482490c3a365a127c24f15a91b56170813907f62b54152824f95a64a341278a8885070fec09c82e1144e29c41418a750c6a0a94159920d0f6e53dc6ae86e3048e0494373822701661b52373c04501663d4a141ca7505062cd4159824e850729d41418a890dce0a945689103251a2b546ae828f13fe4834a7b87b7044e1b8c12386d501660492373cad1251a2b5454486e715a50a0e08b8a730c1a0a0c3d4847b0faa225c52d40898112462236acf5318e9128642e841487f704e4374424f8f9e4834a7b87cb049e1ea209cc2e10f9a32bc09c427389424a2209cc13104e604e41fd86430566428a1fdc13904e6045c02a83fb152e18d490690590dc62a447c78cb3151d0fee08b805507f61bbc36a8f9515dd1b5631a86d5100a1ee236ac0f720b21b5492685bd022e015418083f11f9e201c3238f95111a13243db835d1bd51ee608b80551f2a2b6a377c05514960fec96c8cb30c6a01549ed920d29ee1ee43778de915b90fee02a83fb0f8a1a8436a94c120b218d457747c5822e01547ca8aec8dab045c02a8f9515d10fee098805507f62c1415994f70c6a08c482c87b715ee027c7048437237904e609c86d50ebf5404849413980aa2a0c139811700aa476c3e28a3902722044402875f1f2a2aca3afc0550b2a2ac455a83f70ebd204602a8ab8900b110c2878fa08f8b3c7c35087c48fc3460462447db80aa29023e6c2e124561f323ecc50f1fd91f3613987cd07450a0e23986e70c1a0aac3d482830faa036c77547cda41a4fd23e2c05515661b1ea608ab48497092c2ce90bd0d8e10bc3b587e120791eee524859d14891d7e1ab947e8c7302447a643a380aa2932196c05515650b8631c875f065a263c0aa80f3146e0ad489894d10fde0a94170432d8c721d7c374430b8a1e110c1f386350d460e8c18587ab0eae02dc196475f995e01547bd89888eab015452446ef88863ca428782490ca90a0e07b8e7f082a191c2ff82828dab015443b46398daa1bbc3748639131d1cd632180f70e6a51746af82311972095431d4735823211cc16d86630e6a357231cc155056a225431c4733856a52142478c428ddf1bbc39d873313091cee02a8a208ddf1bbc39989950e76264c8c180db19411cee0ad875d289d1cce07b87db2a3232ea377c0551312015452688a904e61bbc02a8a4a8ddf055c37382ab1dde128a36ac6d5146d1ba602a8a468dab48ac36a46e78c1a0caa36ac05514610cae2398f3c84e7015452740cd82b63212037c64d16a501560378f6104e61f643bd8eab08da0cac02a82c91e06036c30380cc8d570b0c1568d7a819b09cc3ec87790ef63b3c755872d065628f4a3a80cc80df09cc3ec877b00de3aac236832b00aa0b247d1860782ba3ada037c2730dde09cc3ec87850e8601bc19587bb0c0d0c9607b8df084e709cc192832b00aa0b240ae8fb70dd10c96037832b00aa0b240ae86ab064a1b5453a811700aa01bc0078857144e0ab46e8828d25b61f3439d873d0c1210842178eab0f2e2b2432d8f8f14de143c52d8f0b14a11aae02a832b131d0c9602a832b0592057403786e70d561ccc56a8a8908fa0ab408b805500de374481d87390e761cf43048e151d56105409b8f8f01b62b1c0928f6b1e1602d451c8325157d1cce02a832b13591b56991898e8d5726b403d8ad286570cac36a86ab00dd1b5619582738daa3d84139473181c208d47fe427380de1d5414886d500aa27bc5398177055e402c13987dc8dab01bc02a936b0ea90dc6859821886571b541958371023253bc4438a330e623d8451e47318fb21dec755846d1e06036c03788511f790dc63ec877b1d5611b409981191e0653bc06d8e8b00de1f643c28743001e1dec7678849143e28cc146886127524b341558a3d14723fd47e98f0c86571b5451f87310ebe3d841b887d90ef63aac037846d08824d4c399832a8ebf1d7c51f87310fb21dec755846d054e1f1410d90cf02ee43c47e247c5947e1cc43af82a70fb21dec755846d13323f149d589f70122471a3afc7d90ef63aac037846d08822a04399cf0311823ef406d885114c51cc63ec87850e861df43ab877b1d9e3aac037846d088228bc76c8371219e04649d48f031f8a53bc54080db012202f40608a630b16) (q (ReplayFast.packedGroup 6 0x1e2c8ad803d20021e8c28c877d1b2e1d5c305832705da12b23bac33d0dc1145e06e8be7176629545d987751b1e145c0e18d5c8a2f145c18e8d930eea363c26685a9019a12444628d9514d61e3c3c384f30b7e15244298405073a1682429c97d0b51145e2d480dd17ce364c06684910a2e10223bac775176616a406e8be71b2603340e985eb1cf2274c676833d1afe0dbc47b87a5835635723bac0dd17ce2ecc2d48d93019a1dd428b89d28eeb16a406e8be71b260c743ba8a2b1afd1e564cb8d868dbf177c44c45a99a421cd42d48bb31a4203745f38d93019a124410c918b1afe28d44fb84088b5303743ca43bb80b2207a06ec0dd1b26033424881ef03fe33fc663832322aa00dc430809d20ca020c2cf8d870b520eec6c781a30aaa1e921ddcd87019a338419d8d7f07760da41ea89528b530f7c47b459f9422278a191c1ff198e07bc67f84911766167c6c38a7710061be41cd832323663062191c1ff198e200c381878b0df20e6c38284d703de33fc8ab88c51afe3654191942d081233b418e8e7914d6363a06ec0dd006e34846c980cd0922027404082110b521c2439a40dd9a422ecc06e80410527027403e829281bb2ecc6c98d21198e06cc40187030f161c043a780cd09220844040809d007e010c6298d7f1112361c06e8d950dbe363c2e69419119a02dc67688cb18311b7e4418293816e306206ecbb30366200c37f872b0dbe1be4382933d19da06cc0138d5d04a20a4c06e82cb1cb2351a3d2c4d11b0e30646ca85c5074215446eb87a50f2622a427988530a3633b418e81cb28611e4626884f5119a1e3c3c887050df606240008dc0953b442437c8705073650b473d8ced1832073c8924a97998e34842488a911b1e06d40fd8cff152a36542ed8409063a0cfc45c8d7e952b2a446c784d1036a2a5418e833f235235fc3c886fb22112a565488d8f0b8e06d420094b5073a35fc6eb910522112a462f294d494b713440d987030f1602dc52d49d1998e13445d98d21036610242ed8d9513a235fca0c91a90f221bec0b94a85998e348442f8d7f09221794204831d036622e2508c9b51152363a4f1c1ef19fe135c2a789b51b1e278c18e833f1afe294c0b98d950e061e2c53549e3936a363c01b81ef19fe10242f18d9509e608a489280731832014c7278cec936b17aca6a4709833607d467f870910bb363c424c1bf1ab91c262a78343151a1024200912500a616f42ef839d183233b46ca91b32a1626aa2d4cd931a4212440c38d870b9e07d467f854f0b520c744248d8f0bee133453e8709038e33b2424cd871b2633840ea8d7f06d227aa2d4c491030e361c42585f7136a07541f28a10830f34846c9918b1afe13540fa8cff0b520c741a18a851b1e30642e691b3030e1c4c67687930a3613c458945a983ea33fc6908d93081210041ce89e3183221748d98d8f0bde1c4c2d486c11626212242ec5bd03aa2a342ef805310ba3652546c03723dd2a1e1b48874950b364c6c784cd1a4217340fa8cff0a9e29f467688cb1b2a17bc8d484f3080a1e3c1ce94ba94fb13d428d878b0e1929e68a8840894ef331c44b8bb294d716fc8d343238b7a17ac2f18d8f1b2a0c8c8d3459f998e2ecc44b84d71766200c38186c507be0fa40f7859f0ae129a61ef809694ab02c460c477597661dd46638bb3063a03342488a551b0e0cf46c78d51016230644628d950b7e44e252ac0bf17650be667f80790166306452a8d9523561c4c71182f894cf34845f380c11b0d28d618e899d09aa22d43a780c114a202cc3cf8d8700f2306451a8cfe94cb22d43a7879f09aa03342488a51134601dc6ca88c51831297e43181b50e061e2c0598a5ba35230646ca8a558bb644a23bbc8a90aa21ddc0b94a53918a46e460c8ced034612a437c817294a300bc71282f6946b0d0c6278d8f13463652516ce211831221e4eb80cd0922221c6c786b30df20e6c0588c19118a07c46ca91ab19fd221e2f480cd092207c467f80b1080a30641d98e79110d28ae6638bb306de21d46a881a119da289e0588e79183128966638173144706c46ae49ff97ce34840668491018210246c349f79a42033424884012a06278e01d8051229e075403949e1838e46da44cc4f903aa3f0a3cacbe70eeb02f4690459f8a9e33fa28bc5bd1766033424880bf1b0e17ac2f18d950a2e15b61ce84008a2f15246c784f31766033428b8d7f0dc2331c6a8880329761be228bc54909e61334011836f06464fc444c87470e9e1dd43c3879f0f2a167c2b6851b0a2e18d423581c30c163dc24ebc07903e233fa4e9c491081202fc6c349b59b0e364c2fb8369136927462729056936b2d7c6bf49ad86da0dac6c994b51afd26862f38d8e933f0e844af499d86da0dbc6c38999867e35fa4cbc36d121925f611488ee915306e46ae4897836e357244ac0f3021d221e6ca838d19d921de0d18d8e90e708bc16e946f01f521c66bf88891b0d21866c98cff0a9e066c0eb81d10396363c10b8ced22aa13d47278c1890bb33b42a4885290af0c742004849967a33b2413c3b31c09204e05d80b71b0e2ecc0388408819b03344098910904b4ddc4a44817a47224aa409c157190920464848807855e24623e6d4191b1d1aae111890888a3478c48c425981e60962066c0cd0d56235c48887cd08a120167d989648e6b1cd46c346ab900a) (ReplayFast.packedGroup 6 0xc0028cff009633b4033c04d034213dc7328188809739e460c8e7b0e261bf444b8802800b07bc001c387198e34840258d8f036a00146c38003019a0d94063404b998e348406680670006012c0028d87059633fc3858d21099e33b40ce85d909f20d945b7838f1afe05cc43a86f9063a12a495e8c191c72318c955863f1a890b2e0028d8700060b2c69044cf89f22202165c1fb0e15012e0028d871a42000c165804a870f00146c380031a420b2e106870a809700146c380031a4203341b28cc70096363c0da80c781822f9c1c780c71afd012e66380051b0e348402581f781763062025c0051b0e34846ca800300ce03341b2804b19da06740608be7071e07ec6bf8cff10ea0c7454e404b8096019a002c003000a019c066838b17ce0e0c6bf802f070e34841b281f71b2a176c36f8d8f099e0b2c67f8079012e2944367831d0d8227846768b3d18320ecc20384a31e810b2e03381f71b2a000c066838b17ce25f469041f780060014066838b17ce0e0c6bf802f06ca0b2c0fb8cfe859701e433f8096800b000c06683831afe34843ca80051b2a000c066838b17ce0e0c6bf802f00ce34841b280b3012e306403c8c4f19fd001600180cd0716331c5f383831afe00bc0338d2106ca00146c781b50b8e218c38086fb0da21c6c0598097183201e41654005800603341c58cc717ce0e0c6bf802f00ce34841b28a250df21c0438286d10166025c60c8005009633b40ce919c8097073c2b240039a42012c6c380030e1703045f340039b26221c6c784cd1a4217340018067019a0d9447b8d931b2a152402588870bee361c6908d8f0b9a019c00180cd06ca1c2c4d187990f0e22f467681a913560f441a748bd80a2365401d83651179012e6c988871b1e133469085cd0006019c0668365119a2f9c0258d9513c233b40d484f50eee33fc4becc4f2a05012e6c980cd00ce000c44388cd17ce25f46908d8f0b9a0d942a484f313461e64382839b0f0e265c67681a9167a50b44d58189183233fc1ce804b103d265e01d8053038e01ca4bec0671a4228d44cc48cd9b26363c1b288cd099a34842e6836511ef278467681a909ea1ddc0fa8cfe919b364c6c78d211b2a233467681a913461e6438289fa919b00ec6c98d2100a622f60e38073063a21241a7488980a201ca443c0670006075469091cd19da16a4033800303aa23ba36fc3430dbd16a60d28d5c8007348400185a90bee364c6c385cf1225214e67f87778a9e1cde87e870c8d93051c95540039b2634842d48d870b9e033466384d706ca1b24676819d0e6a365405d8c191fc233fc2a785710f321e741cd86fd23d6000c4364735833a135c62b87990f3a1c1437e919d000221b2385cd951b0e033460c9395133d16a62d482188d93534c03345a99a42331c03380cd06ca0e146bf856d1b1e06d473e456d998e348429e8ced033a39f229ec053039e2a32033c0671766348417680cd01bb0e2c28b40679766348428b8d2117660bb46c980cd070a35fc26a80dd176634841b281f519fe153c0338d8f0b9a391c9f7406781ba07d467f80cd1a422ecc0d98d95070a35fc06e8bb30052135469080cd06ca02dc60c8b6319da01340d3853d063a0bdc3a886c900cd14f669080dd176602dc60c8b6319da13e42ef84e10a9e14f43288d5d034e013426a80cd06ca060c383870b0f361cac2b88223052d0dae8f5871305f31b040c141b3870a35fc26a8365285e1e643ce87050736388c99e93ef19da363c27f81c903ea33fc8d98a2c81bb2ecc69080cd01ba145c6908cc703660d941c5838f1b0e30cc6bf40dd9766348428b8d2117660374176c0c31b0d03765d980cd06ca34846c98cc7004e06cc43687010e9e0e1417d8d7e819b037417c82010ada361c2d4831d198e037417682f9040e2f9c01689d7019a29a436786fd06d635fc6708d8f09a222a48c6436b89b20dac52845a981ba0bb417c820717ce0334a5a89ad1afe252c1f1831f1342255a2b6ccc705da033424882f901ba17a4204833f1afe26d46c7820717ce275c0f88cff14a61ddc6ca42f99a421cd42b6831d05da16a48c58d7f01ba08345f3802f10a6363c2678d21019a12440fb82f88adb0334248840901ba16a41068be703ee33fc03c88531b1e033424885bd0bb636548d587170e6e15b46eb48538b5203741068a6701ba0bb4066849115211e5636786fd144916a66908735198e348417680dd019a124454b8be70b520c741a18d8f09a2297a2d4ccc7019a0bb406e8a9717ce348424894b51afe28944ff86fb0b7a17942ed871b1b1e365405981b518322a54165ccff190a22f4165822485db0bb42d4820101b916a65d985a91b0e1e543d1c0bf17cd1e56176820701b916a65d98cc705da0374103888717cd0bb65d98d210a2e0bb410680dc85db2ecc69082ed0a2f02f45f342ed9a422ecc06e80cd05da0c7439a8cc71a4212445428d8f14b61aca176cd2101ba033439a8bb309222a144e88d8e81bb03746c98be70f2a16a406e8be71b2603342488517136a363c1768cc703a200ec8c58d7f06de23dc3d1831d14c91e8e03980530c1733b4256c1ad1ab90bb606684910b52145c4da8d8f01ba2f9c6c982ed063a267419f8a651afd0bb624889b51b1e0f0c20485bd0bc6365445484f30a92057c266806328c244e48c894110df21c0c21f8d7f0d8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27de01d86df0686101c039888924e127963c1869a8e43115c390478388ae413a33fc4592101054e0798152804f07bc01341a19416015447e403595fe01544b34027804e024410d80031b2633b467f854f006a07fc66388730f06027c0d089ef08da2d9c80741a18342068c5d98d8f13ca44948aa867f22bd1e0e67681ff18321e0c38986c128de013a01acced0006024410d81ff198e51bc02a8a0b141211b41f4900f155612a401886f910d9009e0f781ff006a17842f18d9319da33fc6638d8f1b0e153c27a81a30e16009c7278d7f22ae306201ac22b0006364c6768cc71b2a01544f48a470342068c5d98d8f0bd600d46c383df1485278e52389e180aa24424e8c05d1b1126d62708e408ab726d42828b5123ce065415b864b00be1adc230855b22d526d627c85b70b66213c2ae90191c8120ce1f38832935b153c386499989da01241148180917b22f44cc8d57033e33024d5ce29134526865d88b83016a2e2a4cfc0592279266645e81ad034632da4cbc51d1625134627a84d10a3244dc8c648f7a24a0fcca1148bd99d6327c0dc8ce2916b031c60648a98abe416a44bc4f50a31221e05c8c0c9103041c21e46ab8d56244a431c6130cc5155697d890886431554190479f88f60e7a3cac4f90a02199a3a5c4e11c7d1b3e24794aa8c1740340a94555818602f45f244d989f213842a14005800a2ec405d8b8a899f37ec14240c78ab2235a054c0a9018e39121cec10705d109660ab8258870f0cf47004321970603045db4307860e2e0c0598b8a860f02dc05e8bc4819b386c03940c780ae02a2033ce352679009e18f8a868003009c3cc879d0e0a1bf40b9886d19d200048ce402b89ae463c401402789ae50ba011c31d060d001606180b71829000e00180230402001400186cb198e008c0028003019a0d940138bb300ce33fc1038be7005a031c36786fd1b8205cc2688d7f1b1e075c1a08e50804f331c01180cd06ca00ac67683871b0e019c67f802717ce031c36786c10739009e0138365071e35fc26c832105ee133c3a34387998e008c066836507060e2c6bf8be709b2019c67f80c7222a4652033c02303e2000a015ccc700c600140118003019a141443483570056464c0ca81cd1b1e07c40338cfe8057008c00280cd07163c3c5f383871831008e00280030056363c2aa80230c151c562b88e271cb915562aa80cd000600146c9802b1b1e13341b28023176646e40e8803b19da13d415c8d870b9607ac67f854f1c9e15c460c879d00a21e4c039831d0a350ae68dc8ced03a20ae460c81eb19fe1b462a78e4e8573178c1d98f41291208bc15c89e480471b446768003000a03346c9802b1b1e1c2c5f380230aaa0d940f58cff1cba1b3c36087448da3033400180051b2600ac6c7870b17ce15540e28b5114a915560158d8f000a000c66386d11aa2068c2aa46d1819a000c0028d930056363c3858be7005a0d94a3087010da2031c04b8cff00ea16e2305cbb32372182a385c70b03fe331a385c1ef19fe153c1b28393176646e467681a3237233b427a81ef19fe153c2668e4f1832014489e83b31b0e172c2b887990f3a1c1437e886d00023fa21c9c4cd06ca1acc38087030e9e1b149f785711afe172c1c28d868057364c0028003019a178427c802b19da19fc5f383930e16000c36580048e1703340018005005633b433f8be709f217846c9870b198e0e4e1c981eb19fe1c545d986df06820e5238ac0cd06ca008c38a86cf1cb91c5618e8e23116a02fc6bf833d1b0d1c2e0668003000a00ac676867f17ce13e42f08d9306ca00b4a3087010da2031c04b8cff00ee381460c83b3076919fe6c981ff0d9607fc66381ef19fe135c27c85e10cfe306425486f9100605cc5d98d7f03ae0d045b9467f83fe331c2f085d91766075c955822f02aa03ea2ecd1950df2133e382839d809a060a015c00509f2000c2f08b6f039a479c0ca805f00ba3624427864b215500160018005040200aa1c3c0b117650b2e06391152319019e06683650d661c04368874f018e4fbc6bf838f17cd00ae66380051b2a000c0668365040e07c45f38cff13ae1544a3b80c6800b36546c98549000603341b280051b1e13cc2df89a30f320e6c3c3802b00ce2ecc0f58cff1cf646ac2d08c1900f20e74028913d17cd06268e780f71d1d019e0158d95019a0d944d1879f0da2000c066836503d633fc0ff8be700f2008c04b402b9b2a03341b289a30f3e1b443ce86fd0f320e6c3828003198e1acc5d9802b19fe39ec60c80c717ce019c67681a32859031e0168e5c80cf072c028913d22be4492015c5bf0a92331c00180cd06ca07bc5f388a9232100166c98d95000603341b2800503fe074c5f380671766501c0f58cff00f246ac38a86d1012e00ac62992a10e49019e00181ff17ce03341b2802303d6031a002cd931b2a000c0668365198e00145d9803517ce00b403380c7a8f233fa033ccc7019a000c6ca8d93000a2ecc01a8be7005a0d9442c8067183201dc04b86cf0dfa51bca30406783ae014404392a9103e457c8e98073206a17ac760822e806b075c66384d70a920d940f78cff00ce33b427b8035183251bc727403589ae01448928a8d063a0d046c38d7f18ae00d43a582f680cf39e429e8c191b0e39ec70c8c56800b331c26b8d95000a2f9c0338ced144e000a002c4d71b2a) (ReplayFast.packedGroup 6 0x13e6c98d210b9a000c02a804e806b364c0008d8f19da13d4001802703360a5c5f382f903a2331c6ae94610df208a410b8705006a16fc2e58d951b0e313c8cf8c18806b518438186c5099a134401a8653012a46442ba854b1d750be667680011b1e13d400180551b26009c0cd8bb305f201342de85bf0b9636546c381eb19fe1b4460c81771e822314a4481331ab241dc8968ab715062ae488c8aba85f30a5c5f380011b1e000c6c980270336331ca308703042e1b140588c191fc2365404a89a2852f00046c78d93004e0a5c0f7822910c21c2c6ca85bf02c10a5e0ff8bb31b1e33b40cd8cc7009a16fc2e58d951b0e07bc38588c519fe0a5c60c404d84520582000cd93004e000429b852509b2348402685c30b9e36546c382f9043208540ea8827060d0be66c984d91a4201342e78d870b86365401380010a7614dc17c81d51766060c86f8c18830702dc690404d804e000429b81608003009c26c8d2100022f9c10c81d5005302f45d9400189b234846768d93004e066c00085bd0b86173c6ca8d8709f2217c6bf84d505f207545d98e0f009a00a418e80b7183244a41b282f70e8e1c140c142f990be35fc27c8d21004e08444138c19016e2ecc2138812800333b400081d517660134690800300aa066c11282f90e3900066c98ced1a4213dc60c819b198e084415c8bb322aa0d947f08d9500021cd442f8d868573000c02a836b1b2a030c6c385df057113de0cd84f7198e07541ba44f78006015426b82250e3a1c6c37e86c10f3646540b9919f176635fc8c3836519c113660138ced1b26074c66384d703ae2ecc0cd85d889570bf470944a988ce022c2dc44258d6a4f4c79d439d910e346a00ec01d0b710da633a912c869f0c7420442b989f2209a14bc4a90df2200a0fbcbcf01622ff20c3c18717ca02c460a4187817e02e45e241618eaa244a013c0271b2633b469082970572363c0d4816106d200ec0c38be7042a299c0598c19189e22246ca831d133a0d3a0c3cd211b1e06a414b8d930b9a05841b484cd030e07d46c38cff03ee153c18e8a7c86d334840d48d930b9a000c02a8cc704321e44112831d0e3a44943608b3d1831058669081a90006015427a8bb306d2145c0d4804d1b26173442084cd09ea058402081f5084a33fc34b8d970a9e1c3450e878d296d0da65d98d931a4217341b482ec8573009c67682971a42364c2d482b917660e744f885cf0b86361c36f8d94873b0ae45d98d931a4216a46638219073a361c1a1885f20ca35fc213c3650ad90e760fb831d06822a1c6bf42b9852e0e7432880031a42364c15c85170186361c02a85a906d636544da833d1afe00a426a831d1ae201040fa8243084a33fc6cb854f016e30641d9840506ca0bdc3a687510f6a1c34255860e857334842d482b8873b364c69080030b522dbc02a8545063a109c5d9929f0682361c6bf85cf150e282c663839d26f9109e6c98d21000616a402a82b90e9636541b5c5c300cd0ae66908d93198e084440186f90e0a4cf405b8d950186306427c88271b0d0a5e6908d930b7a0a5c32882b91b1e17dc2f784f5099a06a4a41851918321e3c382839b06d61364627818719fe54145f3436b8e8a2eca15ccd210006015429a85a905722ecc1b585df1b0e109c10a80bb1fc23062213cd871a4207de89281f6857316a415c42978b7a348414b8d8f0bee17bc0d4842709b2061c5f3897d0429061e466818689b334840d4800300aa08446278c19095b38d459e44278b7a0a5c6c785f709ea34840d483691766145c6908d8f0352364c26684f50bee16f4213831d0a3607d43c589ad19fd109e6908d8f0352364c26684f5016e306453c81f506ca214a212d2a11896314c6ae8d471892109439343699766364c2668d21198e1acc3818219016e1e2c60c851b2916506214bcd210006015414b82b917660dac2ef8d87017630642ef8d8709f2509c6bf842709b2059c001836905d20b8c3a986c904290da62ef8d871b2613e4a138d7f06d2015441d8283140d109e6c98cc704322a1c18e912486d734842de800300aa17cc6ca8343287a306444491250076086215cc5bd00ce36542ef82ec852f16a46904295807649d2027ce350e89009e256804f052a009c5f38ced1b26086c14b81eb06d633fc5d9854f00760ae407d82dd13ce3774625827e85732ecc00180551416282404a8f1707d2281c3c28d870db627dc06484271b1d0a5e0278651052a000c02a802717ce364c66394610dfe1cac14b8d5c809f0a5401384ad009e2f9c6768d9303d633fc2a7836b176627ec01d8d8f09ea393c60c805100e60c744ce834f1b2a0ae46c385cb13e10dae0f58cff00f201341b5404f99da0a540138be71b26331c10b94610df21c14380874f095a13dc5d9822f10e603ec0278c1900a2021c4578d3d014d13de66384d719da01346ae8e671b2a26a47f4804f09e2363c60c853f104e137c43844ad852a08ac001805513d10a560138ced095a51bc6c98be70f4a2ecc328800300aa35740d681eb1b1e33fca038079048647ac3898729052912b627b802717ce33b46c987a5176651bc25689fba53e1d2c2a281eb1b0e36541a08cff0b821afc6bf44f7804e2f9c6c9946f19da13dc256c4ad1b1d13de2de800300aa33b42f585e11b0e36540f5822b09ee152467f807903ca291c38b83d52869)) (q (ReplayFast.packedGroup 6 0x37669081a701ba00020fbc1c5176634841768001017a46bc5f341c9844e07220e7c36500021d246bf838f0f4507265d981c91b0e030c69041c9839233b45d981df1a42066c00081cf1b2a4cf438386fb01bb03740008409067a35fc05e8be703f633fc1069109198d073e2a983b320b5072611381c5889630620ded1d10a0e014c8e5866683670e2c20441a5960a01544b741878aa613e472885b5076e0d1a0b1c48d0d6212a207cceb11c05012e07c9420806b002c11c402b834a06a46ab402986422e9c5ed80bf1a35009e2c8907c80030004013802903d6348401581c7176607d428b402b8002009c58a80010052009c0f58d211b2636542e1802b13e20004013802903d6348401a8c190aca217201ac029004e07d45f381eb01663482015c1eb1a4217bc2f9856503ee00aa014c027005200d42af9120806b012c01a819b198e364c0148d21004e000c0008d9502c6363c2f78bfb012213cc2a485c309ae01541128e3d14de1c7438c871b08e61bf43c987870f36200c0b98a6b0b4250bc21f8eca82c734840e782e905c62ecc05b825d1831012e0148027043202042dc8029000601546c98d211b2a170c5248d93005234846ca85c3006a066c663800300aa00042f781cf17661e8440140359b2600a401380010096086401a8d21162a36542e189f0806b348458a80348097331c5118d20806b17bc2f985650a7a00ae1ba8c188053331c0148027005607bc5f3800103962ecc7f08a548057089c00081cd1b1e364c6ca85bf0a92072c5d9819b004e000c02a822915fe07bc5f3919122720d9418e89d2805300040138b151b26365401480350056363c2df822b13e100ae00080271cf2216460c8bb303de093a014c00300aa00d44f440279b262dbc00080290b7a009c0158d210b9a363c0e481b28057009c0148d93000207140158d9523722d445d98c1903fe093a015c1c50b7a2dbc2df81b31b1d009e1088027044e331c000802703962ecc67f8d93039a363c2a7800300aa085c1c98323148d009e6c98cc70002012c10b802b1b2a141401381951b1e1c2c7d3402b805233fc6c9802b000100d666380350001012e01485bd045d00ae2df85c11b1e361c29e804b176500a6000802b0052058c0e281c7030734845d982e905c6060c60c82970a2d058e014802b044e0842014ccff000601546c98001005234840b18b51183246cc0c3839b1b1e1c64424822482c700a46c98cff1a4206f42a78163000601545b68d95030e363c26684f3052628544208e3d044a1c7438c871b0f261e243c3879b0a3619bc6eb8119285e10fca1f4293909234820c3c001030e06f45b781b2837b00a4690818719fe000c02a8d93000208541498b51183246cc1cd8719044a02ec05b8d871766177c0de4293842a17bc2f984ff0a7a2ecc7108183183100a6000802b030e08ac4f88b6f1aba06cc6c781c300522eca0d9c4e1009f013c8f84187842200ac6638001045627c401acd5d036e06e40d9402b800200ac01a81c50392071c6908bb30306085460c818711960bb20c3c5ef02c100d60158d9319fe153c00180550002331c10b8211039a072c1148d8f17662bfc1c98322805733fc00180551b26000401580351a4208540c38b51183246cc1cd8719044a02dc05d8bb31b0e1b7c0dec8cd0e11061e0158035042a357400180551a4200040c38a0b037e06f40d9cd8f239a2eca0c3cd95008234846c980010bde17cc29e8bb303660a4a01ac02b0002061c28291b916a206540c98c1900be01746ae8bb3000601545b78307141600d417c43079766178c05c8d86830f00ac67f800300aa061c52442f98386363a0c3cd5d1b2a364c2a78003000207fc5f382f90ca2265c5d981871b1e133427981c30a32025481241879cf217ac0c342f9800601546ae8b6f00020be46c780291766070c4f442f99b2a000c02a84ff1cf217ac27085431832361c6f683a1148900ae6c98cff0a9e0004663821704220be428291b9032a2ecc365802a85f333fc6c98cc70422085c26b854f00020be42b883651aba0c1c117402b80560d947d34307800601546c980011f4e472c6c785ed0372167c1918a0885f336543cc879d07361bf473d8c191cf208bc6c785ed11ee1acc5d942b98bf6496a14bc059028e4a6a12ec14726310016002839d174d07de0e48343007649720c4c1f71721061e0c389a0809f13fc8e5805f13a100d62708d88805306248e84027839a39e42f091ad23ce472c080855b1f4e009c32582b70d6e04cc5b48c6e804f213c2db8def1c810006013819b0006364c6768055000200d4690804f04ba2f9c14b8d8f0b9a12b460c875300510a5e6c98d2117ce000c02a819b01663064043821903aa2ecc1b585b91b290976676825d03ea076a12ec0811a42364c12e85bd0b86173c6ca8d8709f2209c60c81f51a42217c6bf80b71766229c2b6425d9a42066c27b8c1905721d4c5d9404f806a348400180551b26009c0cd8cff0a9e013c5f3918511a60e6c66380bd0e322ecc11281d504b9013e01a8cff1a42000c02a8ced1b26009c0cd82971b1e13d426685cd009e12b43bb8bb31fb6306214bc035042233b46908001000601546c98027033607545d982e303060dac0ac8c191b2a3d0417640358002089c013400199da364c013819b0002363c27a80351a42173400180550fc9) (ReplayFast.packedGroup 6 0x55c23a8e0101260ff41f880ed027611bc15482af14063caa09dc0550ab6152a091d059124103b602a88e112ae538c4a94093834a0154a6f8cb3148a0c2c17781a500aa32cc1318477093e0f0ca6f81230c7e087c08b90630dc60c6c7088133048641dc42688b10cd6028408b848923ee3b94155910b0ece04dc076872f0de604ec14d829d0ed6166c80a844506aa04ac09481e501261b7218dc1a51bd2537c3ed4123834a015409194df14950c2e17781a500aa048c65984771e3e128ca6f8de9160a0c2ca4a81328617015458289bf15c22bdc31f904a85df069402a812308ee32cc78f84a329be05841858af9111e1d7c4dd8afd05522bec18d82ee8617537c23b84a31e3e048c0d2816100aa12441858517292a0aa218dcf210c8603dc34f430b961a3d644e043078c8603dc142421f860e0696a6f89091966243c2b6924b0ada028410f81231966098c23b849f07863c7ca6f8de9034a20044a6863f0236418c70886d30cf619f4868907720de23f210fd4df043e2422176c3a704960bb4268424b89e6069210fc56d19663c7ca6f890f02c2538c48c412384960edc33a821f0616015423b8cb31e3e128ca6f8de9091212a455a80f70c96493c70685030b6a410418d81231bf912a66f4847729be127c1e18055022e19d42548e110c9628c2254c11700aa2ac407b864b24c20c2470643b7a9be0aa41db830b0496087c02a8477093e0f0c65994df1bd212a457d8add08e6523c33883ff0886143c7f78819156a036c3ea842b1f821d649b144a980aa127c1e184a90886143c5268473291e19c47f788190f9618c483144a980aa127c1e18ae508e6523c77c8ab10a321f2a1dbc24b19663c7ca6f8de9091228e407b864b05520cae9c2825b05090c2e10f830780aa11dc25194df1311092e10f849102720c2c10f84911bd211dca6f84a31e3e32cc18382a700aa0edca47824b15fa4f6c195424b80aa19c423981170496110c28788191fde10bc80987ca876f13dc587424b95ce092c572430b9966537c78f821f00aa2bdc23b84911bd2128c183805525b22c22183c055072626ec4df89c5061604e433682a70a95087e10f94df1211087e328847719663c7c25194df1bd20d9418384a90d020edc09990210ae2235c2ca8fe50c12087c2ba850f1b6a167c3558d328b3f07b40fe82031a06333c6178bf28aeb4b6c48f457191ce25344af8a390c961522254c30729be0aa2183c477076e15b478f8cb3093e0f0c48986510946088c183864b064a018c48790630da612a22b6c4770946235a1dbc477093e0f0c6598f1f0946537c6f483b7074e15b44b282ed12e515b631a856d29c613422b6d05912bd156e4b194e30ab50ede4738223076d15964ba80551615156e583805512e1152e4e1805511d5152608d8e108a7f309c0598d3a8a7b48dc19045198c96418a28bc2a70271141e412894289ef2b9457d87a90ce6046c050859d0d4610bc09d424f854e093a279c05511ce25cc7578a39046240c226dc05512711366408901c89a3088c22544ad80aa055c47692d511b112a61eb8eb48897015440243a980aa23841d488e2884f015448243cfa44622021dbc8ed11c61eac46f43a18d860254559439d88ea52521c9c9b700aa237a177c11b04960bbc55a438f8f76293a1bac67326d90dae05e8be086432af48ed89a6860f041402a83070e7a1e5c3ab832107ce143c191c0e91fd90c86357892c860f015498188da85f3015449a42ef844601547d988da852f01543eb8743052e236a176c11b26150a5e15882d2852715ac3dc425d80aa201a127c05512e625bc96a89248473015448641f79e86298a0f8c7ad0bad073e39c8dd08393015448941c582ae41a20e0c05511ad06ce02a88db1fd603b46f841af80aa24620d3c0bb01822df20c3c0bf1785041602a891481bb015448b406780aa241a027c05511dd000e02a890a8003013c0008067045d000602780671766000c02a800103ee306406e81051b0e2b7c05f834d17ce0e3c8ab410581ba363c02780011766019c0018055040e2f9c04a8201198e1acc380874f27de35fc1c18a4281bb2ecc027800101ba361c05f81ce81bb074c6638bb303ee306473c8ced000207c467f820717ce0e346ca83b30471013e0828d2100ce2ecc0018055009e363c0e089e8809f041400084db01ba2dbc02741059a422ecc000819b038a02f40618be71b0e522c0d98d7f063a083445c8cc680cf04140338bb30002069c0f88cff030e2d4473c82011b2a363c6638551040e1acc5f386f913ae43da0d3c2270209061e127810483070c742a141058306019e5d9800119da041403385dd0bce36540d78d8e80cf04142de8ced1766000c02a8d21034e061c0338d94830f2ecc0828d210002176c176410599da2ecc00081c901ba04146c781871b2a06be0f88cff035e073e1038be6835f06bc00089d7079d061e5d981af049e061c6c381af039e27c44f783dd13d5061e00083b3118a101c1b2838304020c746bf8875198d041606e81c9176633b4000825d03e233fc0828d95030e081c000418797ce0e341008cc6820b000426d8bb3194a08e463187a50766061c17781051062433212ec0dd049f2ecc0fb8c18847313e443441f78002081c12740dd99da2ecc00180551a42069c0fb8d95267a030c3838d870df603746c785c700cd))) (q (q (ReplayFast.packedGroup 6 0xbb458642659472099406e81af055e11ac751431ba192239a185cf071e2d0bbe86d930085db11041ec8af3088219c4076829284cb0a8451840dd975a099402a80dd12290b3600a8ee085371994304926a852f05ac87187c684cb0a84132429388d63b42132ce9704c909a6007906e84cb03745254263801e3b9207ec01513c1037607e801501ba278207ec0150542291c06ec26301fa0372131c2a1149a03f607e82630542015400a890701d2181a07ec26300aa11ac989877b1d9e3be4304842900ce356415d94850c9603cc24694eb215622740c682bb1d3e08dc32580f3091a0f14901938501ca412471c83af01f9098e150890905424c4c3bd8fbd0c1211047558fc701b6096e78682599182290a127c725127908164a0807b11c9072615d93471de500960748024834b06fc64940ed88f6523a06fc2b7290a233c11b88b7270635b428283c4814300544884093a7224c4a012c47b08310056915801501da081200ac20508f2028401281c9026600540498489034a1bd412c80df04b6408402a8095049e2fca12dc093004a028400a820508f2096c06f81c90266069412c805525a61b1a12dc0a100aa07240d28093004a00540998205134e096691983c308f20154244864b1e8e493c90182ab0b320c241d785030806477c2da83311bfa47ec08a80db04b211c409486e31c2a1d941e68f19137509664dc926115d1093e51c8ab10a1e2ae2102c2a903933d8400a80a103920e8c5458160839302840748e0108ea024c8fd89f5252a3f04795860900aa0e8457841c180aa2aea00ad22b0029048e74d83cc802b00540d280250142024c0e0812325860154a608a44824752fc961805513760e4c091876523be0d420e0c1332586015457489b9022e52fc56d8e110c962aca0d2cf7b055100561508093004a4b0c131801502623b6c23a80e9297e04944fa92971f82003481540158126028402a82a70dce009496180df002a152c4dd86d5079603a48fd82f51bea1d8c3768bc0802b519412783fd0029037e04980df0141053e3df8ff481db3ea401240a1804a081405080ed026635b449a84d305b63b6a050c093004a03b41028259039204cc0509233091211e486989150c7e134c30d82bd27ba3c8430880c5034a100a050cfa50382053c12d8265129e02844a2876f2151099623c858b0d2a41cc91985a70bc6006c006816702d60274109425ba586098c3fc8ef712b1096607682a8840b03b401281330f8a242401280ed0552081423c865104b248cc1e1825b0dd628e4132893125a6408459d892c84cb088c16b873911b60ab49da425ba4660f0c23c81331e8e493c35582ab0b32241414682cd0e721cfc3d7825b121e4b4c4898f451215096e9da88d684b303b415481c9004908160e48fa52586241c099864b121e235c2a4890a83933f4448341c1a586098c4b087fd1ded053e96182630fce3bdc47440ed9db60a9c15080251d2e070409880ed004a024c0a7847501d23cac0928cbb26aa27d430c8fc1001a16bc15e915c829f09640e0813101da024c2018b11015a156460f40ed8542053c12c8909038215643558131015a245c0768c11040a308c2b581c884b30a840e080252586156409880ad297e096407b80250c9612241954259857a230c60e41c183823b6a00ac0252586098c049946504b2128c0e2801500a2115c8aa881f015650c40bb82290a5a15ec10941c18382096c15088dc84b7009482a89088383055c0e0424f804a4b0c1318d591d1653842dd81690a0a01641dd8e210cf644f40bb822921cd009676d815b0049092e59794c113b5053e23a92d2827719c408c8770804b04ec2488025027103ae02a8ab0804b0094312814f012611d443f80ea829f0094700921d067a19a209dc0250276053c404875e829f053c3fa80250ebe04ea0a7c14f004a04ec7bd8fab11b6297451c41a589123e4c32180f72219053e012813b0c3a1a0a09dc24f01da04ec4a4897912e6088c76688ed12920e9c88e413b8276093c0768025122e053c484891307c2088c149856b0fa60a5c3d790611f25053e012848928ca053c12c80f30762296421e413b9232093c07680250276069412589430a0e24fc46e829328ce1f2a125c0ed049e009409d81a50ca2024c12582ed07510696012824f0126519420182a928ca07140d28c8c8277251c4b889630276088c2ce8259013e0f242868f93126d093e48492d701da245c766802511ae108c225821d11f253cc498421f8d4e2e120d9c5eb0cd1069613483430cd103b6049890c81bf01545214025a45600945258105004b124407680251292037c0b7cf610271037e4a4809315e62c3c7008edb02ae2714a608afd07ea2a2c584402581da037c012412582125112091c0950dc61d6c0928fbf090d037e7b08ed508f218d42488139123a126c7ad87b70842106c7d092d30d4224ec2878942804b03b40498e011db6009431a8491027224f44a3891d093619b4237860d1d3a1f2c3b28edf2046037c49d84432152206449f850f07ea250a06fc3fd07e2141a012cedb1c0211d4076809304ca096c07491fb13ea4a547e0824302ae0b041908bb518aa33246a48d5f036e00940b78e6f01bd03b60d78edb01da3d8425681230d42297412741238c6a015496a812281db3b6c0ab809301da0aa407494431f8206ca076c6351db6) (ReplayFast.packedGroup 6 0x3f54304861306122bc42bc828286130464a77846d00aa444c77c8ae9159a1f520e0c0551532444c547412ba9de0cb2075c27102320564236805501d6059c0b5888b09ce53bc3bd877d111a3aac3ab847b0b1a04ac048938d04260e9c447822911223dcc41c40eb80aa056423683090f4e1dec755844b079209c408c80f301d62a0c88c8f0329de04ac0e080db1566024423e858b08264e3417a8ab521aa45da225c05502b211b418487a70ef63aac13881190896125488c8f030256036c04883a308fa162c20982f5090e4e34a228fc0890f036c2438a44892b05641e4873a8613056402a830915720564184846d01d610fc273877b1d563c0c06d8f6300aa0464a778ab31e1a18249358aba861309c408c8159091e11b402a83a906122b8c273877b29de3aac577858d02563c0c23d809101b64e342098af905ea121e8bb80631f810c2613886431e3a112c08c83c929de11b41f284e728ae0c221e4c0e9090e1824a758f0d0791121e0ac8f6101d2121c24a8fbd0745125602a8ae30aca10fc33888c105262144577448781d21894a8b94a307931b8413a43a9a402224a1d3c05527bd09c6138815902c109c61d38441023205642368055079209c41f484950ef63aac1d4846d1efe3a42138c3c9074e110423683e9092a1dec75582711f464b8a138c46d074e11041f484950efa1e5c3bd8ecf1d56046424382711e923dfc0ac805529de281c5788f8125e909c6243846d074e110402a815907d212543bf87af0efa1e5c138811913f22a3c2888fc9118243b42cc8a9901b6538454d8efe890f11b41d3844107920fa424a877b08b33aac7d18e90879311b41d3844100aa05649d084950efa1d5c3cb877b1d9e3aac138811901e628847a4844b0a1e3e8c02a8fed079211f4095809515e1112e02a815914810f26086810f1fda0492138cf6107920284248827100e20002138c3a702b201543d387790ef61cb47558ecf149a08bc13843c98792036c1d3846d088201540ac93a1092a43643bd43c982b20e9c050805508960f243048fbd102a2932225c65100aa15146c78a0526522b821d3c15900aa112c525430982b20aa423684990efa1d5c3bd8ecf01e6123c02a810f00c610f418483a70c123fbc5728af1087e0c9c17a82ce874f3c341d38a8e889704640ac846d00aa2eb4225848709363d8c9e880db08b204a224dc46d00aa4e8424c86e50ef5121e22580f3091e190c243861d22fa381c332448782b211b402a93a109321dec7558fa31ec6112e0ac849100aa0aa4000844b190a04246ae8d9b18922a0a225c0f3091e190c7c98fcb02b211b402a93a109321dec767844a88b33aac3bd932f1565113e0b6816704dd112e02a8f210c123fbc526440d80aa21e214dcc2d18f505660ac8155045637e2116c22d0a6e5374079815528fa3b04903887b0a6e41ec2fa9079250218f420784eb21de082426485ef0aba10342d287f282b3056476080db053634f408a8a3908da3ab478b44498b7e34aa1dec56308cd0ad63208fd8853705540798151856a0544898829b05ce53441de87ee888b2e4c63b80bd17a510a66ea823e884703fc15a848f0c8653cc855828686e3165434b41c981fe192c21181c886cf1b841b8413b96da0d9c09d4237846e3ed2211c0a1096205f42c39122853f3f346ae412d8ce2406c3ee8eab0e5e3b3c0964271888202842368fbd05de0a7c30480db046209c214fc119178219c43428639053d0e3e2af8553042104ee239813a812711ac049432b8b7a0e3a179c2f30655106e00a8d8e8643228c19042ed85da3b72069c45f01a51066050916887eb028441643d9802a35721e6c0a102710e1e1c386e0820304049af43c981424a721e2c63d10c509c6050827084eb028413a426f814209ba136c0a104d90aa605082a8829719dc0a543bb802a3c021d8c0a124ad0ebe1218f4a874f090c64d432b907e113a190c83f0b110bb64518de6859b00546bd404584860112158c4751cfd0abe00a8d20854f21ec850429d81421654936909c825b19b40508119289a3a74607829d046218242b381e302590a8605087fe853702849f942658116462212dc2b10655028615380a0829f19d40a7424f85620bb2050c265054202820d7cab700aa24ca050c0a1049d037633186690a521c7a050c0a101ba06bc06e82a1149e0286235825b00aa0abc86480a10536405c474429b859a0286050825b00aa11ac19040a181e6096c1578055054219c40508d731dae18241d3829b083e10fc35287e31e0e03a4a5183af25c215521d7d32f12950a6e1578d7300aa3cb4318829b043a14dc47843a780aa3acc29b855484b70a8412d80dd074e0a8412d8b6912550b3615082cc84b70a841d7811907621abc12d8441076f53bc57743b184b61104a19425b81d249ac304825a875f0a845b4811929460ea6a778ab2874f251440890168743064c65a43938f96356c3ea435588d6432446b435188b23d42127c01513c5028612780a1002a093c15086e886570b4c176c7390f92385476f8449088e482a127c24f04cb0a841d18916849f093c1508160849f09945b482ed08d6093c02a8321a0222452127c2a1049d09660aa8fb6849f0bb43368a4b08823aec1ec8609049e1104a47847b04b10bb606e82ed12e601541508b0885db03740d782ed16d20992176c0dd0542)) (q (ReplayFast.packedGroup 6 0xf32076c54d01da009412f8d1907ba2b42076c54d01da24da049c0cd02b6024a096c641277d024e04981bd04e2070477e8b690271024e04981550199024e13880cd025a086c0498d071ea504b613881bd012629c4683813914e604b453a409381260702138c0250379097e1108a38838310340de419f833e2e6a0dec0cd01f7056c066815501f6235c48891c9122d03ee48c80cd02b6241c77e8f9104e203ec48a4151999e35ac0db8bb881f73e4406f82b702663dd42cc8917122603ec48840ed926624d446d8a3926261dfc3d7877d0eae1e5c3bc8e15088208841f485110bae17542b585992232046c497891b01da1954791842f125a42f48af893081f7144417940cd82a2033407d8459037a1ccc1418eb701b607040128a1913021f3c50d41c191f6240448191c911a906f64f380cd9db606f40a881c1050600940668138837b05440e082830e661d744888499079a23aa066cb4d037a3adc7f180390c8603dc85590b9019a521c12f8828879b25e479f897085b3009453941c1920e321401283cd190a02840a88f8518ce41dc0e082d91ca505460a889f302a203ec21082e705560adc225849123061204477444b875223ec48090171205054676d815085cb25a44ba88e9239225da0a8c44b084203dc0a8842105ca126c01282b709023ada24dc91712220adc24cc8d7090f11ac8ea42e585ca121c0128d07079a3202172c48705ca245a24bc49312da248c24ac2b3051e357a249c46b09250b9646b82e5122608ac1734493a232432449442e584420b9405084931246341c147944a89271fc479f8a2e890f1ab421042f3888211ac179448181d204e2210cedb0841116600a82e8825b11cc096444b922a00945384421920e10360128a3687bb0a3c54443c9982630240cf8c04806b00d489d43b7804a04e21d8cf0727f10ea601289ee874f03ac09c43a5888214447ce93a285c30a942c583670b4e503a139cef10cea1234152847d0dea49bc170827286cf006c006816702d60ddc04e858d04210d8e4b4896b124618340cd89670442144469d92871a650c2e48b8309920a446448a42f387d20c22178c04706cd09c611089128497348c5da80bd17d104ee1c18ebe826b285c07588fe81bb005c455409381ee123432590ab116d00960498119004a53bc53040938126092c075813522322612049c24b004a04d405093130ef63aac5e084810ef219c4049813b01b904d612580eb026a264a125c24b026a009413882f3147609c67cb811704e24c4c88c877b17d635b4a778aa284e33e5c08b854d29de2caa125c0250496045ca778a328497045c01294ef1f2e037c531413581d604d44ca813504e23a5c09990730b3218fc01280eb04960bc484383a71dc60e94459424b826a09c474b84d3055604cc839802501d641dc45883c51d7a298418588c7119216bc125430b87ba1da499085ad23e904d61388e97026635b407581351f0a182418582f1101a0e9a185cfef0faa3c1c0758f17135d04d674b84d3055643947f7926b026a1f2a177ce731c3a004c0874271804a09c408c94ef1f32298a138c025023253bc06ec0eb13190096012827101ba04cc6b68a3c81bb09c406e8f99150109c613880dd1f2e009488982ef088210fc560854d163d0bce88c8a1e84e303740128f9722260bbc1388421087e1bc485682ab09a6295a06ec0eb132a11ec075846d22260bbc220843f1396207440d82710ef63c5c24c89c907860f5428e89c7078a15e406e8fd70c124c6a138ceab1d9e3f1c8878fee804b09c401294a31f3228f407483b106c62a02138c02501d211ec20982f51d223cac30480eb04e2528c05089df139a1e9c1f2877d211a143428a822b0b1a260c0bb830b17f5009607483b11d2211ec795860904e2528c5a3802505e63e641778fbd087e2c7ca668ac085e703a423d8e911e561824a5182f28617084404c83850b7217c2179c0eb05de3ef441042718616528c23d8f2b0c1203a4748841305ea0ec4138836315ae1e9c3be8a39197e45c4561427188da03ac1388f9905e62cdc59c83a90f6109c64ef89db139a0ea4138430b88f6528c79580e90c123a4418543a987d2143c846877c86170bbc7f78b1d06161f521d3c3351f090d8e45b92030a122d1c01290ba85df0bbc887926a8027004c5d4432d8cc6526434b4309a686125a179cf99164106f60de82dd27d906f607b864321960a1c0de82b59ce63c820dec0f7037a043a141c2b718cd09c64ed84931399070695082950225056642383171bfd04ae6e590be81d704640ac846d00aa03ac141812b0f4e53bc3bd8459111904ae075827102b20bcc0e0811902550706075815905060ad413882f303821e9c3be87970ef63aac220811908da3f44a778055151e298c78180db25c63bfc1848a068383046402a94ef09860702184c6090cb10bce1798836856b0a0c07580e91d223d84220815900aa290c46083a28507056402a828327be2242141c0eb04e204640ac80f3091e01541418321076e0c0423e85350c3a0ad4a808f1b1f5d0a0e14180eb04e204640ac80f3091e0154a778309056a01542068ab307f211ec17e8f0b05e6184c1b1428381d609c408c815900aa0a0c19090f5076d0a0e075811902b20154a778283061315948898aee850704640ac94ef01d6123c07992ef00aa0ea413886431f9e) (ReplayFast.packedGroup 6 0x3dc326818d050a049411681d104521e046ac9299074e101c4828c59162e2442116d2991f81049600f864d01ee063414284bb1ec2383409281d1253241c2092c4af01ee1e0400f8229045a193470685030912442c0c6828500de12fc25e84bb09723d8423e81dd024a4a6411f8c8d00320b0c0f486750849049620181251c2d08b62ca8a2881af0424642408d8c9a12ec66c401f803e193407b8f6108fa02347478505031a13fc08b8b4f01ae1994116404f809e27a2116cb6b16f62d5c5bb825310b5035e34885ef2521023600f80f70c9a12ec7b08287050a4a6475b82db2346007c32680f7050e12ec7b0828525323adc16d8eff0d1611f4209801501f24bbc885843d1b9e4d54281837f06f24f5c7978607028e0e9c3558d2d17be02d4608401f811a11f400f845d0d35007e04680f70c9a442c21e85030bde023425c912301ee4bbc326843d06323a3c04680170f0212fc25e84bb1ec211f408b806f050a08b400f825f0d564a6407b864d087a0c649778017097e12f407c847d08264d541bf944101ae119c33a82c31c0209c607589e2803f100c04c9441070a007c209425f81ee193421e85032216005c1158160845b03dc747864d050a023425d84b91ec208547f381e8845708ac6938d2f0b8234c2115c22b0b96171469a422b889234a20fdcda30b92173c6d9419d8b8e17446d5408d81ee1e0432680f91ec211f42c58595011a045c106818d045a0a140ce92ef22164d549d2840310dd067600b848f091239cc303408d8b2a03e407b847d011a07ec0ce841104564b1a0cec08d0b2a162c07c80f708fa1a240ce8dc525de36fc9aa419d83f613c45ab8b6116b646b45bc855104be13fc5ac819d1c9e2d2212fcb79086241345bb81b513d902362ca820f011a08b62ca80f708fa3bfc20882f104574bbc22e8698811b03e423e868916de03dc3c0808d0c9a12fc25e92ef087a119c9aa831901163d3a07cc47d01ee03e20b7c45d19ad0556145828d11fd052e146891481f7094c64c40f981ce4baa06fc6bf1ac1007e005801f01a2133a06ed4011e4a08ea012c47d0cb9005e91580df002e3eac012401d88ba442c7d84017804a037c00e80170c3e0a8c22785910afe080407c4017845a055400e8017004a037c30e822b01ba009406f82a50d2e0cb410080fb1089007600b816f0049005e01280df045a0a94a128fdf106a19d477890750c7e0b747cd8d9b0cc6199c45882e102963af412f82710d1e005c2048405217e031400e9038802f41d400b86751d7a18fc7cd8885018a381481c8211217e22645888bb71a5a02dc60f42718cea0a9434d83c71b99097e00d800d013a0dda0b7c2a504e1037e0128caf01be055411641179c76453493a841081bf09f408b8a71004a037c7ef8a7f1f32264a08bc27d01be045c0128fdf02dd045e06f80f7004a3f7c152846d0f4e11f47b087790ef61cb476f8eab022e08ac2c5836724d2447c34b82ab0cd6189c80d825f134a3c0c6ed82471ab9097e9e28a6d001e1e041af4117804a3d847ef81171f32264431a87a70efa1d5c3cb877b1d5611b41f4898504be25ec08c8f0301b653bc971898d0fb2262a08bc7a70efa1d5c3cb877b1d5611b408b89dd07d2046478194ef01b6275474887d9139d045e23687a70ef63aac3be87570f2e045c53d83e91e0653bc06d8a631d221f6452b427d804a037c7ef891512220094152844104fa08ac2c592690d2e0aac30489190c6a1c8c32a850d0bde17dc2cc83c304b21aa213ec91911ae3cfc4894273a29a450410c4271858e0b8a12cc3b10fc5037e06f8025195e28da06fc22d02aa261c12c822d004a0a9424688350cea3bc416e847d1ec238c4057869b078e09cc37a857f06ee3cec26480271d7a037a12fc28f07490966483846d14761ef451f40f9883212ec26380f8845b3c24012421f9096087a00bd293002e387a113c27d2155087e4198b1b07b62ca20e0d2f1037b087c05b80bd1791024e6738ba3036e328a012c02501260b6448b415b8dde07a2049c025012504ae2e58d1c81f7441c782870e804b0054012822702b60ba2076c0691f59036607180d88127024c076802502ee4594155812b01b603ea095ccb907fe08c4304826e81f709b413a8609046218ea076c093076e1534206809281bf1414281888103bd024e488802501be024c48380ed04b20d52076c2270142121c3ff88ec81bf06f407680df084624cc2358025037a037c0768093044e055411680fb20f60b9c40587f70c620aac21f83e521e503b60de802501da04aca798932825700940de80ed29e603b401281bd20f21824049812b127219b49cc8293072610fc15988de81db2444049848701d906f64888907004a089c04981bd0e660a8418541bd922211ac0de831b12e506f646b8f3f1231037e18589108127244448382b7004a024c06f830881f701c49b240cd819a10e418b87c6819b1db41e084630c15024e8b284d2804b03340ad8093004a0ea2049c8ef004b033404982db0142009426983b701f503b647288eb11b244644744025819a024c0768015037a00940aa898e837b0334076815511ad03b6066809305b6028407683b70262028400a82e5092e25e424a892681db0334049801501420b7c16d80ed1f2204cc35c8a370b3216ac01283ab126103b609880ed076e04c417283630926)))) (q (q (q (ReplayFast.packedGroup 6 0x15435588b48247477c60884f30d5626242398123024d0a1e659809c82c722a41d6816284d709ac2978f8484d73e1415184eb0c2a005400b80c5093e09ac14382e9076e123428c4287897219f420686df050e085402083ab021d0e4e00a8506818b0e4c31f91791f0a0a8c27b8cb31f06184406243938c7e45e400b82a3091a199c1c9851704c61466a39910a8a2f18fc33384f720e63af44334509871e448a283c47924dd13de27b863f1dc513de78f863f08ea314465482a3066913ce9628a4c89e332f466a8653199d13be074841284eb09d4277427b84f6193a277c70f049d09be137824e85434abc0ee420f8542083a213c4271239139e2f585e50431061e25c84c1030d0c0617e8f0b11360c0430b835905d1099e0d4826686eb12c41ba401da90a0072217c2a3085d0236050808c85f30a3417c40218b1e00821afc2a306bd124e3028560850f05ac143445182da17fc17443d3835229f21d0c19b0741069e228844a830f0f4c1aa869a8187124c57140bb81862edc0d380bb1711030e0c380c289a718647ff44d18b2a0e52267c0eb11e5069e0d38d99176d13264a280eb1601069e6cc81a6850f13e414344c7851a130e55b80eb125512fe1b68c5723ca1e6225ec6751fc912b60cd822e8953137462644a38d020b7a14ad2a1052a043a14dc29b18fd126e24d85c90b9e36ea24dcdad0b8636ba24cc4990936345468582471879126e24d84a3048e30fc2df8c3a8947344c2df8d16893734342df8d08893312642e185cd18ba35341238d688933359c24c824718b6171c62f44999a96171c6a744978c3a0aa2241c257090d0b261d38908855b004402f84188417005c105858b0551096e3438486817702ec05a8b80830f02e424140c3978e030c0c3423191aa03f4479420b85be082c24380a1002a1a44346859504ae09340d592991e0a191c07b843d2a1a42d47e78331056e067c6b2416f8a7a4b72098c3df07c229ba07ec0fd00ce0b2404782a881fb015448c82c902620b0c03380fd055a121c0b7825b1d5e08c41238f57190e2dc462a8103021210f45da8631016e1eda0aac05502a9125607190d6892701544a74487802e121a127c017049d121e050824e890736645e380b117b9120626a8e62846702842ca862b0d2d08ae2eb8cb1046505361d8814c83f70c6422f4125845604942e681fa86eb12e41ac837488bf0f6c21e445981d6291a227c63d0c820d54178869c856b0ad4782444b802e0582224c01522da189c90e4439a8da435a217c3db0cc901fe03f8bcc829f046c0a742878abe0ba200ec643074a0a1a007c00f00390096007802485ff003c17f40cd801e03320acc00f02b110b60079440884b003c8ac4297801e0a5a0e4c00f0391108e0078dc88843003c8ae4419801e1b3a206c00f200d10260078cc4866b003c19a4027801e009a1eec00f1a7d0f6e0078f1482cb003c0b24143801e050a062c00f01890f5e007926287a7003c2bb43cd801e42521e3c00f21610ede00790cc8763003c80643ab801e10b21d4c00f11410e960078dfa873f003c8fc4393801e47da1bac00f207d0d7e007835e86cf003c8624363801e16ba1aac00f1f610cb60078df28637003c79d430b801e227a184c00f0f8d0bce007857c85e3003c6e642e9801e13220a8c15105d206e40dd8bae85d33df465e42e79b86095a172c28f15710b8e121813885c30c742a0421f843e316216fc01705510b766e1824c835706ac5b542d982ba0b6463f42db995a34641228d0e85b3057414d42c796d62d5c1228b6483572d5c1298b7a833f33341298db081f731fc07d8c688127024c41181ab033d0ade16382b707960f5459442c787ae0f841f48b22856f2cb41ef8b24856718fc52c42a59d424e8a144c64b02d205b415d80ff05110a8e15180550fd50a8e00b884c854317a410b4283895e452a13ec4572269097e007816b21c5093e39d8904845b39cc94c86050d39073e29f8bf8833b3a04333418f8c463b1c13a416f849e4d5a0a7c2b306ea407209bccdf03562eaa092c21b033a07ea07cc1ad112d023e32580f7247a023a06ccaeb00aa2552057ca93051e2822047d205003e023c33a847d2406192c2468e8b1e5e03646fe85ad0d7a19d423e864b1e5e4814901801f1fbe023c06c848d1bfa04542d686b705563a2c7d58f61015e242446b8559026e385448a81cf120902be33a847d0c963cbc9029203003e3f7c04780d90aa61a5430485ad0d6e0aac7458fab015e03e40928f61029e0154523847d158a036c209922306621914089414f80aa26f44cd89bb138225fc23683d308824de2092c64b240a007c7ef86751d1602bc0ae90fe81b316d418780d8815f19d423e80150d3638c405790c11e5d03e6902801f011e3f7c0b040d9815e22fc264408f8cea3f7c7e8814f0b46160a010c47d0c4e0e7c18184ee803f005c00f80f725de1e04246848f058602b48e18b451696477a00fc01f1ec2049407b84bb25320bbc77f401f803e03dc3c0864d097e12f407c822d09060a24247845b08be063c05680d9004205bc10181ed011d05be092801f002e03dc326822d045e162c3c0816f090508fe4f180eb120908b600b864d01ee0a148d18e8e824b007c32684bb01ee3d840c6806f050a049416e92991d6d049607b822d1ec20634092808d0c0d08b600f8f610976) (ReplayFast.packedGroup 6 0x1b849214119890e378c5e540fd88fa5112062c11901fa031409781f303da00e441491b7036d046607e80c503e607b472640fd825e07cc01c80fd03e607e40f681b71fc2076c2829259038103f609781a101fa03cc0f9820b03f207b4243803903b606dc0f08df725060424672812081fb03f40a781a1025e005c0508139075a03f40a780a1034204e423682df002e04640f98487002a1e9c3bd8eab0252036c77f8607280205ba0a7c1a1025e005c0f1814e81fb068409780fc818b0684097801703c6089c06280550461089e00b8015025e068424380a106bd068616f81a10cea12342b182650b71068616f8675249e1ad4324812f03e6082c0f6801700720e842f780d7250206820dbc20b03da06ae2f7844b01af035c6db8db50b8634ca045c08b08e1045621885030659035ea0a8d370b7e173469c40af8922024e0208138811f035c09780d700aa045404980f7052a1a1c04784130d260b7a047ceb7002a13a4388808f074e0572049c0d7090e024c75c82568127015408a80f701ae121c00a80db036e09340d580af141a03ec0848227012502be02a828f015e1104069909f12fd06de06b8e3b2a1a0b7a06bc0551aba092408a80f7049e06dc14a8d9704aa314c4328d8f053e28340e180d7176506de1248d5d049e331c12881b718a509261278d5d04a60ad46cb86630492095431e8d471b86314a15ac245198e49d4950800b0fc10916122825107f6351a129cd5d1e4203dc14a8cc7048a09446a382b518a506de6638b6f1aba01540db8139022a192c07b83611b2e094c4fc90ab28dd045608a8a8286c32dbc07b864b1ce642e20dbc05501d632140848bb3036e2834874897e868f12ec25983550ee509d624182748603121c7398c2a8243084c2f785b91fc204840a9412f802e125c09742dd97ea17345f942d39b3e17346ce42cb902e0154261412f85963c8405084870cc619a47b6863d025e219416e412f890e02840879407047604ba165c48705960b4c3348f6d021e075412b42d3802e125a165c2df0c3a0b7c165863d10f60a8c334853b0a620d541e690b485970b7c331840f22f90b1e30b862705d104ae16385cf02550b1e6c085cd1a3509fe48080eb1431096e07680e683ef07a42dc9116839b3fdc3ce40a9973206e405440fd81fa015424388ed25aa23a20d7c05503ee25620aac05504463a8c16984470e721d0476f8f072746107c35289388287015422682d10e824d24783895b22e63c2c4a840cf89b22522026c017009a27a2036c44122e60a3475340398072096c2518017002a05742438e73053500e6036848704b60b7c2518e730072080c16386930d16371415180e702aa01a40ec406d8546096c01c848705be128c73982c70d261a2c6e2803f0762039c88584a91f4e0c0474240398142096c25184871ce6005400b808d00da07b416d814300da06bc0f6848704b60b7c2518e73058e1a2c349820b0546076401c8459019e01a486b40cf8d161a4c06783bc835f121c12d84a31ce607b416d80150142005c046814302aa121c12d82df094639cc163868b0d26082c151845901cd05560cd80150142121c00b825b094639cc04680110316103c17c849a8287005c2aa406d8946137412d820b042601b427f81cd1d0a150ca2991d10bd60c4c207834680db00540508487002e0b7c12d84a31ce60234340820b00da050c24a8155051e13220a1cd6f19f62f8c03c854f076e26ca046c3a701d641440d7406d8416084c114819b090e096c16f84a31ce60b1c349801700da32f46b78cfb17c6135c165840f248501b60eb8e7309ba0a8c24382f901fe0234142827f1fc6374c0a1880f028201b46fe836101cd128e16f825b0416121c0508c4704991256243801502aa034a08dca4701d6242208cc11902362372073c0e70929126e1058cbd1ac239f41b28dbf2485096e243825701ab005c24380a109ba128c12d886b2802387406a849a89471c44343449b8d260a8c00a82ef0826043c6708375091e181a0a7c949128a053c46e44719d1207a222ccdc5060e084a206c2a3019e0504076842c880703cc9ac43cb80aa005422c42f985f224aa1dbc02f09aa0dbc71543ad93823e64586437d894615921afc3a70637034c09a92d51205098e1e582628633435c183c08b0a8d0bbe3138617003e0ba2172c49b1a6e34e42e08d2c850f282402a88fa825b03dc7c9812d0a4a13fc177830684db44b42ca878280bf0a8c309862108be0c64174405d80be01746c2819084d7154c18d426388e202544d888d101b61d6c4ec4163a83609b41274145803e0d7a093cbf317aa068c5eb4123863248fa08ac11505160a34500411585ca27f2069c4cf141103165068a0f029e25fa054c1ad03862e52020c017008213dc11782a30152034c83988b1078a0d8a054c4f70546010411780d31eca3e1431f8115015211d406240a9845e02a415e8fc11f2603dc9e490c2822b385c85f883c81a718fc33d867d04d2199a062c4f70c7e12347b29073028a05049ce40a983ae199a020c47500810206a0386668083031400a80410a12031400a80410422086404090730cfa07a2020c63f0cce3e142758e0b093e03141c98017054613dc31f8015091a0edc155826b0a4a14ec206826302c6085404880411b8a0a1c201837d08ce04540a080d30152435c84480db0246)) (q (ReplayFast.packedGroup 6 0x1e603e82a9041601b401c812f236a00cc06282a308fa007c03c821b03fa0b5c3a08f07265e45cc0d7802106aa1a5417793d306ea157433f839907860bf49fc80c280f3004c03c407d8552028401c801502ba01b41d3812f0066004c165807f00fa086c0de8147049501fe00a84c280fb0a8c22682d102aa06bc3a0844b1e0e0c8449a91731b16254203ccd1917c602f45d7406d807200540ae83cb007200540ae80a11056241a01cc2df00662f4c0098b93007202c460040398d02004c5c9803317a600e40fe80bd18ed00e61058c9500262e4c0628c7100662f4c03c8c690072325c0368365115a1e7437e946103362d449a8406d80262e4c0198bd3002a231405f8c9080730e346368e79192606ec2df92148067004c0628015041200cc16f820304161a046388b9318d231dc97e8c951006135c37c870307361b148d98dd9115a30042e685c30b9e0d946498c9711063242019c033002e00540098d768067005c00a815d014201b44158033040604bc00984870cbe00e416d808d03c21552036c203002e00540ae812f0026121c05083a7007239340f0831a806f387434340338406005c00a815d01e604bc00982a300663e9c241803f27c236fc01c8e4d006e0c2492281e1050e034c09a82ab092a050a019c203002e00540ae812f006600de0098487002a00e472681e1029e09fca2c81348067121c0508fe50cee120c94c824c802700cc084808f090e03ec04780170066121c00a80131ce60b62009c0130066042401b807d00fd00de00b80130066042405082a30846123c304808f025e00e41018037090e00546df809110d6047c20690d7011a01ac0298e1b105218c409a828701a601b447a4091806604241518bcd00a2039a019c033002e47ca019c487011e095c1058013040603140198cfb197a34646b7854f05be1a2c04881b5019635aa019c20b011e121c0198cd104a23182019c01701660aa40478c350026080c0628ca7090e095c343886b041600dc34086930d16373c22c809d06ca411c1bf8c59199600cc26a84810f3a388c17b831f199e032e09780d48167023c24382570026080c0628251188230dc0d8854f05be1a2c048c4d7090e023c34382570416004c10180370d021a4c6e78459013a0d941bf85730bf20732047c2090027004c062848701422cfc5a08bd917c602440fe803b280e2f7c5f9820b17ea0b740598bd7038e49d45fc808f023102ce266854f037e13d40ed870d0eee47ac362878b06a604742b780f908de032a048c01317c6121c5ea82511796023e0848bd280f303140594013811e121c009868702120a6a009c0df0242042416f86930826037c05082df2802048400a85ff021204a424780f31c3a05bc00992ef0d261a2c6e7820b00f2023c04882a3090e13a419f845118b20bfc2ae835d0bda0ada0b7c0a101be0b7c70e800b28021a4c09081090252123c43580c50122082c0478213054608a4038816f20020dd4177416f8416121c00a848508d2087a0a7c017090e1254147837c8253005c00a815c8243037c047830081bf023c2438257021203ea03cc08f0122031400b820b0426075c03c85e1045d01e606280910416023c10981d700f2014406f803d068201ca06fc0c50122082c047821301be17ac10580910fda0e5407ec0170472290a06fc0c50122082c047821301af075c060c017045d01e606280910416023c10981d7002e08bc2f580c101ae03146058c05183e309403c84d7097d035e06280910416023c109801703ae08bc2f58487016a32440848c588183082c61180b51b5902ce1058212811f02840598e3b007649d40478109082d023e06081fd0142501c01d820b016638ec0c084cb011e31dc64a8c931916153c2e6802f06de1c52047c2df018200ec10580a101660604265808f192a153c04a80790d0243e42b9408f816602440fe8017090e0284084808f01bd030606280a1007602cc93a8d0503fa02442438c71021230dc12a80de816702440fe80c5090e037c0598cf716b631c40848c3704aa091c6828cf90bfe21ac07e80d70182340207ec109025e01c416780fd04c1035e050918b07020de4233812f0d16450a059c1fd0122037c0e3819b04160284a0380b301ae34cc66f8d3709ea153c09084cd02521cda06bc5bd038e07f40598cdf0142501c69984f5033600541058d3701ae1b442e58c11030a34b2059c1fd0142501c105814f0b7a035c0b785cd0ba236b410580150166308c0c2c3b300e2101a0b7c5bd041600546da95050b9e0e6c6d480b318420ecc2038de1067e0b4a0a7c14f041601e40fe809101be066c0509407090e00540b78db5016613d461181db03ca46ac2538dbb036e0d940d087ed0766100418e851b0f1e1c140c241db8e261b040c241b789ea1f9402a828d0d9a03e20d0c20b0142501c0fe801506ca462c2fb81311b5905be0a781fd0122037c0e3819b0142501c09095050e261c5c36086c5030a12940949186829f082c03c81fd0122037c0e380a1280e33cc67a85cd099a153c09090fb0253153c1b2836d0dc2462c18e8da919e20f4c69641218142501c243819b038e1afc6928d9d19de1334a82871307361e4c38c80f9051a089206fc0c50142346467d820b042635bca038d6b0b9a048471d80de824335bc26685cd0a9e066c0e38ce709ea0f4c3bb831d06ca) (ReplayFast.packedGroup 6 0x12a015c02b03d904d60df81ad02d903e60b780f9035204d2025c04b08710cd61a58002865b08041ca430f861e000a16ec041020909ae286850f1da6000a0c0c3930776138c79a826b1fe900ee01d8b130ff612bc5a681808043255c02a82dc802f005c010423f802e08fa195c01708050be600b82f88643005c1d1431f802e109a18dc017098d0ace00b82b281b3005c06c4315802e46d2102c01704090c2e00b832a8603005c8ef42ff802e204217bc01711850bce00b8b42858b005c16242ed802e51ca0aec01702b90b9e00b8abc85bf005c55942dd802e2bb216dc01715690b6600b8af48587005c16142d7802e290a169c01713110b0600b82c085a3038c23d80e7085a38b20b4c16903220e9485542cb802e291215dc2390209061e23c818703d100de01b824e85130d3400141bd88aa11840de423780e2000a11ac01f0049041608282ca80df01bc79c84571d1507de1ab80b3a12e000a037cecd002e02cc168882b0b0a0a2407f82bb046e01bc3258e2f20a208d40fb822902ee0f5c0d742d1891a0004033864b29c216ec7998e391101019e033811a8597005c525429787ce4a2a0fbc297001207da164c56b01210a96220828d0549000e00180171481013e00b804e8237005c08d42bf815202f407542bd81d60abc05e806c856f0a8c31f83350cc50ad600b8a30855303d472142a181e20384087429f802e278a14dc01712110a660b3816b00390a5600b82bc851f0b9c12641238246039a061c09101be16fc0614287819601b405880ea84ff4e940818e8e8027004c1a3424580260912139c01313c904ae009812a841f004c1074271802649920b1c01302c509b6009826c84df004c1c74265802622f212ec01309cd00160098004830f004c0c3425980262e7212ac0131ebd094e00987cc84a3004c227424b80260dda06ec01301b909260098272804b004c012413b802604ea11cc013053d00ae009802a8053004c014418980260622119c01306d108c60099044845f004c1d7422d802638c2113c013187108960098c48843f004c9374219802612d210bc0130629085600982148427004c59842118026360a105c01328dd0826009940c8407004c10c41fd80264cea0fdc013198507e6009916c83e7004c89141ed802633aa0f2c0131981078e009869883b7004c6be41cd80261a720dec0130d3506ee0098c14836f004c68f41b58026331a0d8c013042d06be00982108343004c6a14185802634720bac0131b1905be0098d5682db004c66d41618026346a0aac01317c9053e0098b828297004c5d841478026301a0a1c01318d504d60098ce2825f004c63a412d80263552094c01318f904860098c16823f004c601411d80262f1208cc013171503e60098d1081d7004c5f340df8026363a06ac01319d9034e0098d968197004c60c40c580263484a818be68143004c1aa82f31ebd01161ab93b8806335641fa402184ba470200ec0130b2a01140108211002e0d94340801d018a0c546298091198e05b4456803105da032a00ec01308fe165434d80450042085c04d809906ca33fc00986810d2e085c6298091198e135c45680310f321e741cd86fd236621b40ba8c190486506c4cf940119da007405090e1028901160098595008a085c0108e7481971e7437e84ad10d903160098cfe808b004c00b83690b2a084406582bf042e008402280c501364b8c069925f0001034e0098021002e0da42ca821101960afc15192e30586085c02280c508961a5c3048b9d08fe1a6c15580d300d2075c2168f9320060e9c4f18919122a3a9448540d380260a8c33b81dd022641c4870839f101e41b2065c0130b2a084402280c1018b004c15182ec808b004c02283c308fe165434d86790d2e0da400b82c3057e278c07589090fd624649fd89151af204b41ee404580260da400b808d0586278c07583d5121d00860098595042e038c0108013054610b430e80d30ee500860098017018a08cc2ca8217008a008406580cf0166051476e40cb802608cc2ca80c5042e038c02282a3085a032c03480008197004c065404580260a8c04c824f02ae096c02240d38cf2117401080f503f60d52062c01301a6165410b82a3002e0314108822f002e057404c825a8197165400b80ca81a703140099375002e05742ca8697058639cc14c40cf80260dc2065c22f0421031600980171e3e16541c9816101c6085c108847f045e0b0c65980ad0b6e033c06281030212034c11680cb049e01541958cc281a719dc33c859507263c7c244809b0132034c85b86290c3e0c2c6f48e930541034e0b69167085a38bc21b8100818b004c2ca82171c2e0e140678679018a0a8c1778b74819f004c2ca82170132026c5e840cb802616dc0d38cc3084d03162ca8393002e0312000c0130001031600982c10a7a3202061c0131b2902ce13889068153004c69040a1802621dc66340918026364a047c0131ab902360098d8680ff004c34b407d8026441c137407980263212036c013176500e68a083aa806702a45cc8033173e2e5a019c1bb1085005618e8f128027005c0508039002a057403683a7025e121c009894112d24b544b64013814200e400a815d00da0e9c09784870026052c01c801502ba028403682c8802701e401c80150142057403683a7025e1324019801317c62ebc05f8259019d))) (q (q (ReplayFast.packedGroup 6 0x11dc1b2850f088601542659331260e1e7c18184eb012218240ed81e50ad22064175815f05f618dc31990dc80ab013401386510672005478f813500aa45bc25d82b101b602241ff4055804e0ce400a8f1f0896143c09a804d0ca2093c306817505021c440d0824707fd009e00a8233015d005602a82d7020e0ce4026801509221124116813905460ce41c98363004d005607e8015020f02bc083833900aa055413182d2820f01344158342815f0134127814f067102568a691410361005604a833925ae112c09a8475009a015416b856b012202bc8a293311cda005490e409586724b5c225813508ea013415184890922015407c830f05ae093c2b582e3012249ec99888bb08c60c4a026c339012a01341294095812a0ce496b810700aa0b5ca608154812b112c04a804d037e013c11081ef032e041428881371a66013c0cc8c831c9904de22581bf012a013c0f78221009a06e40cc84ff026e34620dcc1bf009e112c04a81ef032e04142888f88832f013c1108095009a34640cb81450372190443e87950a15065e0278221012a09246998f93038606b45d5819719bd092619c804d01f2066412441ef889601540f7844b037e013c11080951a5906fe225809504960ce4026823702ee49240c984ff037e09ac13784d305d109be04a804d04de0924187932c84d7013411b844b067203e4124c33d00aa0b4c16b815513621d8436c41ef87c20b5a0bdc1ef03fe007204ac33908ea13bc02682db05ea3d8409a8339073a041410d833d00aa0b4c16b809504c6055496b844b01820f842b5826b0f660dca026c33900aa11d40bd819b049201341f3839d1ec213bc7ff8105026a0bd4304831a849303a419c94e7020a4d0409a8249089639b430491fb05ea0f9c18dd1710fa23fba124c3391cda18648fd847513ea05ec0bb8f1f0046092c1248e7107ae14840f0417b867211d4027831b073a13bc07489f506ae008c0bd8e711c990c6e074821b009e041c19c94e7020a1b5c18d80c086af0414027851506723c7c22583011f110d4e180841a820f0cf4083434da5ae112a1a5c2a321ad0d1e16d921c868b0b6c8fd433d867a0d0e02a82b48497006c006809d04950cfe2de80c080df01bc225433d8672055c7db433b81fe199219cc05502360cde0ae8078829f12441714119829e02d408c42d987ca0b62199c14506690cc61f3808c86570e0c011432187c60a7a18ec3e5053d0c6e96b8154846b08d422540e181c2523201dd1cf01ee00ea0d2c12f034a04a210fc21f08950c6606e849e862b021424f431386c60ee2029c05300e50c4678f844a8617163422542f78452112a01dc1c700750a66229834683db16540f6406780ce0bda00fc01f2141028614c80a084e711fc139427b8c0609ea0a4c595029109562ca825480e70c740394309863a101a180c31d0a89000e1a2800285fb0fac00142f187e6000a173c33d00050b7e19f800285b70bf4001427f8672000a128c333000508fe1988002846b14e4001421f8a6a000a0fec5270005078e28f8002839b14ac00141bf8a66000a0dcc5230005069e19d800283330d0c00141638626000a0a2c311000504c615182e882570b7c02a892e824b0b6c02a8930822f136c1734111a35a3fe2086c027043d041e02a82d281ff14ec00140ef81fe192ca708e8b08ae11949ce405d80ba065206ec3fd0005022623a948f0c1a093a042c3f70005020e5f493af183901c61aa82f1039901ae0958090807317c40924029834e112a010c06b00423d8408780f1045e093a012c48d0c9210f2010cf61009213b423e81170dc2059c207803900e2086c01281cd0afe0084821842e804b040c22e86790616020a010c071043600e4081840f1ec213b423e81170dc2059c010833d274a00940f1845d1d1d00860b384ed0052162c11a820d020a01c401c8f6100d60574010823f06360dac5db402980e2086c01c8f6109da11f408b8167091200a413f8024805301ac207807f041a01c410d8775005101c601c8103081e13b423e8167037e103c276847d02ce01c41288664810709fc1aa407180e2080403f40719cc2041201ccf6108fa045c076816701ce103c7b0847d022e1b840358111086a00e403881cd04020cdc042808880e341ac734810502ce19e433b836701dd00e6370806b20d204440b380e71ec211f408b90ff03fe455c0418039248a19e433b832b002e0d9c0fe81df03320c045ff406b80d61b8423e8f6100e2045a035cce1007a04c420784e9200211f4038833f009e0374035858b1c0200840dc8ccc81bb3d8c7b0814501ba058a035c2a300d6041c0868435007203c418c81b0820f01c40278107062a1fec132413199c201fc2bf85910b1652d477f8071067e042402781311c2e041401084f1037335940dc8da8827b014c13241318c3a10ba06cc13d027e05041844021826203641f48020830b17dc22541358642245a07cc3f1000500ae07c8135005606121a4c6651d66515213bc61d0b1601fa0c9c1e11c96013a092c125089501f60c9827700f90a5614a86ba868f116c5a68e7686170d9c3008e0682ab243c02a82ca817302e405f811c8297052c0aa81ba834f069c02a830a82ab02e4058815486830d2400142d985b201544ae42539bd2000a0f6c3551ecd06fe00781e283530fe4001416d87f2094c001404b81e6) (ReplayFast.packedGroup 6 0x2664094844a817700ec096800301e2040c0248e3b01764244063805b000903c608180d501e2031e247815c8177059c05d8099085a041c7fe815c8177059c33f80bb018d03c6081812d0092059c06a8881079e05640ae4039807604b400181031c7613b40b3840f08f6184c844812f026207fc21680f1291a043c0ae81d5091e3ff442a8038820704b416d812d08ee040c24f412f800604bc1cb4103825a00ec01081031c76093c1f683850272103c3099089054e1f7c1ec822f044a03c411d86431c1904e623b8f0d1c160424a5982bc820704b478f844b091200ec0108135049e13b4082860d0272143c0a48f0d2436040c0a28db88293112c082850f09da0084850916f08350516885916e8273094c096412f86b204c2096c12d070e04b401d8e3b09da0124011812f081e04e40a1c669020904e601d8e3b09da0124011812d025e04de2078238825f08dc1278fc1021e10ec333801507b104b601d8e3b09da01240118237025a041407f8669081e0672096c03b004204d41279119053d0086007802081ab00ec12784ed009238ec17a806303a2071c11b8023001e04d409683c307060a7c8b9843f0efa1e5c3ab80d5064e10ac18680891e6204bc0488267028504b611b831d192100ee03c812d007602be0ae80e9112900ee0578ce102ee00ec027412d815e05dc02780e929ce0414700812d23160a4419282b4825b11d4276804900460e1c18c844b0a2235aa094c3e71ac904563328251087902be05782da81ab0ca420e832e815f11ec795860902ee045406a804f0092528c082851508862d340398e1b0c6202bc32a411582ee3c7c225804f04a6144ca51835281ab11ec024817701aa04a408a808506660cd40b18177009e06540b382a1105e10b486b82011c5904560278065064a0452094cf1f05b6528c1804115a9462ebc0828291056903560748113021e03cc0ae40c7914a435a01dc03b01aa037c0d6808e8177085404380ba817f087404440b7982602dc5d74015802a0be205ec015018d028600a8204812f00544d54071802a0bfa035c015012d017e00a890680af005448c404d802a235a022cbf9177e02fc6d8403f845205e4101401f89c20972009c0eb00da02f469d4003801e00fc23d90a10c82007c292801308960a8c02f9141013201ac20c804500060f9c0264045897212bc245804508be015c053406b8a06084202fc01f001e004c225803f08f6428429282a30cfe0e541cb83b5060a0b6c1ad83e7009a0454108404d802a19041518419015a031c0dd403f802a007c009844b097612e400782a3007e07f4134804d063e04d4082860d07ce067c6b1404d807e13e400f80130896074c172403f802a007c009844b097212bc007803f063e04d4026803903a210bc19983e7020a143c3068da6809b0054009844b063e003c09a85010cc20414306808d1b72172c6de403f802a007c18f803f04ae0a8c168806903b900fe25d818d051d007e009844b003e00fc27c806a807f004c172844a803f004c060401d820a183406940139e3e3794009801d03c5004e02682cf1c66004c026847b0722116c1ad803f03fe093c0078229009e007c12690a10c8205a4132401f807e12ec25c82a301a2370c5ba90d7003e0e9402f404d9e3e379416d801d82460232009c5ed1c660e544cc81b1049e12ec0098687081e0932009cfe70b71003e2ca800f002606f40a44013801e0074009859502f638ca009c00f08fe1654151804d00263f9403886790e4209f4276817b03e5013600782a3009a05241ac82c6809b028400e8f1f04ee093c007859502f60414026803902521694091813702360a34096413782ba3242094c2a3058d013615184dd0099048e1e882d8815f1f0c7839173053d028600e82a30142073402640a1801e02840bd82db09a1028600e800f2291007600785950142048c01c80af025200741198e8c815f165400780a1024600e4281844b015e041403f947100070b6c00141298b2a003c050812300720a8c094847f002612f4427807082530a8c275804c8247028405781050896003c0bd84d1052e0b6a050c00f0142048c0bd81d3029200741ac835b03d1048e050812902f202bc225800f054604dc1f381fd024607b209bc44b00fe003c0b041298b2a112c03f800f040604a41f3816080ff005403f4129813211fc2ca820909ba028415181fd0099048e23f8595058e12ac81740a1815e165406082312546028404c81e88143003c2ca84d11c76080a013c0c10405003e00a80a1063e033c007802708fe165412c825508ba1a1c20787830132056a083cfdd0751036e01485b703f502be30e80ce8143003c0fa826d002a003c0fa80cf03d60c7c013859501420b6c7b18105015e3c7c225850f057a00547b181eb063e0a8ca03849902de157c17782f8815f00540578eb705f204a2057c15d1ffa08ba050c40f019d024e0d480c08113005414d407f84460a6a007c59500fe00542ca847f012a007401382a309d6185c93a831f011202641c281ff0826039c03480f50b2a0a8c12a80a108ba003c74781230356140402d40898b2a096413988a5081e08ba02ac14503fa0d02026c35504a9009e12a80cf280219e415182ee802b0ce40268491002a024c082401586720054013813500aa0d1c3f4834480ab009c09a867108e60ce400a8f1f0896)) (q (ReplayFast.packedGroup 6 0x84107821502ce08a42f185eb009e4f4c018810508120f6c040816c8043008411480c5057e00ec036402182ba123c02780210bd607ac01881051f26064413240318bd614541488d6a805b046c0ae4021843a02a2003c02502ba123c00382f31cb610840b283b31fe63f8410b80ef282e0902003c025000e1434010802d035241dc0828515009e08a4062402d861200b406080c4805b08dc00040218a1a0bf41f7844b0a1e41dc0824007800e0fbc016802101bd00b600383ef004a0002010c0d70189001e0128005000e06a42c6878301be17ac75e81c1056e00840c1400788960c2403f802d1a66001c11b80c0805b066400040259e3e02141f6844b005a00c401e8041020a143c021800722de13ec27e84f9004a0bb435d40439e3e0fb40168031007a02b47dc805e807b00a42db8bf7177a02c46128157015900de1198041026a041403d86f7009900c601683ed03121bdc056402d88ee001470580238212104a010c1d503ae080a00cc0770041005e88582e080231634008400380060cb2008c3950006080a005c05100e500266668cf1034636a2002c0050012037417382df0006002c02780c11c95002e004800501f20374173823f05be000c0058105038a077405680bd002210ec07b80f51ff60a540148c24802304dc087400b8912010401485b7038a02b405e801718360b0416291fe8013001417382df00060024005804f005a08a4008815d01e60064082810f01d2103c127834904990066008815d01e60b7c328810f05460574079848f05ce08fc16f804703ba0b6c074840f01c610f47478405049e093411e8603084a09ec214401185be3f8c02f400b800a0b7c00582f10001002e001800505be0b9c1c184050bd2064a004c003000a0b7c1738150800b0064002807902ba03cc0048047021d002600c800500f205740798003001600b4004834f10ae008c01b85e304520c5c25784b709d20294066807d00c10026005802d003201e40028003070a0e040d8816b06ca05742478031002203640ad80750002178c11485eb009e001c032800880230574247801102b616e423281410d7201c4041403182ba123c043813f02b5006601e8003000a01e4084827509d2008c00594b90362102c016815d008a0c2408482a3007a030403481cb01b2123c786884702b6010c2fe8561003200c40994045800600f4005802d045217ac027813d00e500de01184af1fe2002c001802d0452013c0398195006500b6001813b0089002e272832a80132e145cd8bbb177a00b404b400797e630840588bb8800b000c003813b008a0014001800702761394011800b008e39b49a08036800f001c225800507860bd410d80090ace13942ca8023008e3d8c73681050c1200e2021c4e9004618ac0074009801200141c9821b000e112c1e182f50086003c1f68d79005204146a0850f0f5a423430480ce808700140fc80228013000c02181b10012001423c84890426056a003c00508f23c7c2c581f900460024006818701290016001800508963c7c96b8059008a161c01180070012010c01e804880b300142258f1f000608a42f5804f00ca016401e815080b3008c27484751db601b40848414809302ac0e04045840606bc02191528077021c85240398a1e45c40f840058112001401d804500da012401180070012010c02380eb016200e406540498b7a12bc25884e509be030c20d85b30a1e0b72022c49d19c24a542748239028500ee0018005007600f4011847509d23cac07d824e807704d4002803b012215ac7f1812a8077139401180070012010c02381890073042c05340058b7a000c09d80c100060e0c1c281b102760fb41bc838106ca0014121816b003a03b499380e104be435c0c4804b00ea075c0e580bd0242051c08e811f02e200b4010d11500d500760ab8013817a02b4065400587da16f41ec824f09120a34082804101b6124c0458466800700ec0968103000600140098005020603542078112802738ec1bc8381070a0e0c0248021081e057407981672112043c00981d1026617f42b082148027057424780d908cd001601d8e3b002604b40018381070a0e0c08184ed02ce00741148537042a19942178f0d0866079c0ad825b0212001200ec03b0026040c33494070001004e01d8021026a093c082860d01a602ec01d8021020a04b4001837907020e141c1810309da012471d8167045206a410a84430072011410a8135049e0414306815d091e0164034801d08ce426c0094059891e036423384932136229412f81ce808b04b40018385020603542224039826a093c082860d091a04cc2338307003a039c86b84a11ffa19c40ae8293014100760348445000b057409f81c0800700ec01c8021000604d400e824e800700e401d8e3b000608dc07f833b086e0cd2001c03b1c7604b40228003007213b40b3847b1e1a0b4403480ed018e130409781ff01e214dc9d28059000903c6198844a818f13b41e28130808b00e4081812d0076093c27680211c76059c106858d0b02011406383db0cc5031e2258135020a18341908db0808b04d411b80c7020a183402240c787b60cea01cc12d007216042c684ed007638ec05d861310f604c205dc10300760084276909b057242840788000807304b401d824f09da00840018039081e426c15c826105b603c47e080150176) (q (ReplayFast.packedGroup 6 0x1403c8047008a0c3c11b834100760574079848f002e0154019850d00460a7c008810527f21dfc3d7800b0b32284c3be8797088200dc2b3804d051a093c39880e5008606c40b584250202435a026d34d0cb500ee0238045061e01e40ae8005046e0d042868023053e0044079848f002e04149fc877f0f5e002c2cc8a13088200dc2b3804d0076093a026c17701ca010c101401781fe08dc0878017066a0a2421b840f0229005e0228005061e0d02003c017000d01261648006807300e40034001800e00040264047800201240034045800e0004023404380020272014c029000d00fe19f8006807b0004095403b854a001a01bc22b000d00d6000931c806700d400340318066001a017c2d5000d00b60038001006100ae000802d000d009e00380010055009600380012335008e111800680431674003401f8ad6001a00ec0011caa001a009c3e1000d00461f48006801f174c003400b8baa001a004c5d7000f0224004829f00f2055c004829f069a001c8eb80bd015a0b0c60e400980be00040058105007a04d4004846b01fa4cbc3bd8ecf2775002e000800901fa0f7c9fd400980ae001e00380091056017a004c007001200ec02f40098016000407e8007265e1e143a182f70b0a00fc08280090112013c0338f9e80170a7c004c00700de017a003c337069a004a001c0fd0003001c000801d0022002c17b8003001e013c00f800923720542004c007000200740088003001e002409380b50791007e00e830b0002001c008800303623f84005c01d0616001c007800a803b001c00e808c8003001c0078001003e0c2c0c2401f8002001c03f801d1a5900060008477000e127a000c00105ee013c10381ff001e001c005815123720992000c00706620cfc11b8000803301c416182cc801f006400780070002023423b83e7062900761f483e704a60a7a00cc01903ae00940074019801e013c1108043015100560a580b90231003e1888007001e007c17b804f0032041414f801507ca0f540fb82cb0522023a00cc21f002a003c188802105ee013c00f8123005e39e4105400f801e006400e400f801e007600e804e801f0c4411a831d06220a7c0828235001e04d42869119228e093c3be87970eae0c8a010c00703fe000a00ac0070119003e7b0800e800f00540278007003b02fc0544007800e07fc00a804f013600740118053004e00841324027802a0cfa011c0150125007600381ff002a013c19f802102a1005600a831107da001c04d80990046009c12782a300822d74014807f003a06dc07681ff21ae0114068948c804f008c1278015062202140288135020a143c30680270cae0a340444027802a0c4403f8105010a0fb43e087af01123504014801d006d008e00a802307da0072011c0070136026407080ed0695005603c8023002a04240004023800e0e240028412802b001c1c5809905ee09c4011801504b6044a00ac02300b2001c1c582f704e2009c028838901360264002815d091e0ec400a81e103b2409c3178410802b001c0fa809b07160bdc138809902ba008c02c80510712001400a801903be001c04d838b04e202641d8810f000a2dd4073861303160ab48b382b3042d00560ae83b1091e093c209841101ce0ae413082a900b60a1400a80b71a31008e0038389000a008c003809907160e2400282f704e2096c2094059800e0e2400284ee80a3003c0bb800702f60a7200bc5bd002d0046008844a809b16f42cb40498b7a0d3a023c5bd080900a62de8028808b16f406d40438b7a035a01fc2b7089500f613b844a8077072422540018b7a000201ac5bd191100ce2de884e806316f41e3402fa0ce112a016c5bd24f500ae2de9144804f0fbc22540218bd6112a00fc5e10895006629b844a801717b42254007804206a40038593007e013c032801f07de00642578e21004e05fc005806c804f06c401d80328043001c25880190b2600840bc93ff0361008622580070b2612c4257804f004e138427580df0a26144417e81050cc218fc2d880c280330014003859306a200841018019005611dc1f684af022200b406b8286805b030c225402b800e164c01082030032012400385930042080c00c80050182066c3c1802b05fa08dc1418043262a0d02015c005000e164c00c83510f06211c18440198032001c2c9802104063c7c0d4801f007e0574247802d009e12bc018810500ba099200cc0070b2600141a8801907de30045e680bc8033001c00280210b26080c1b280c10336322c00c8bd2804300840038179009e05fc27584e1005e06a401a81c100a600aa01ac1b3057500be00381790182001c0bc804f089608840be824f0b260a64270800506a200bc042815d02a60704084827f044e09e401a402f889608847c54021800e05e402784e1034a00841f780c08043001c25b817f000a164c1a88179009e13840d281eb274e05340104019805e31a4600801902e5008605e8c00800f01e401080070896009603f80a8800f0084225807f000e00941e180c1033600f402280430ace0dec2c082fd008e0414221850f04560a7a023c0c1007a21ec10c80470093035c00040478cce40dc1ed83c105e6396a022c00506a21e0c01080c10336001c012803d108e010e002836500520c242db8da110ea334a01ec1d100010086012800507de06a42c68783005a) (ReplayFast.packedGroup 4 0x890006001c00081351ef60062001c005049e0a8c0038001026a11e40018013004601041c98181021a04142b382ab0b320a340079253005d00160008f6102690006340800b000a05dc00680070006004c0008009003203cc0ab80e501da0384025802d21ae028c0148c8e801b12dc00d800d02d61314021801d036100260018681000200c40128048800b000c00f86810026001c011824f0122004408280050c124b7c3e987af0012143404780a91f26080412281b4800b00ac12780050402095c1268f211b8500160b080052439004634086510c1a009c06940018006007c3408007008204140488001049e009c14694588003000c00f8091000e010408286810026002c011801102ae0abc10384751ffe18b400084ef0c1200942ab82f5000a00e40598237015a0052008c035000d002e0038023007e0aba003c007002e008c01f8d18800f005c02780070a1a0a4408286670c86017a003c079002e013c14881050516093c0ae80f3091e0a7c00880230066018c08480370016063c4408007007e349a003c007034d002e00884370c8618fc08b803d265e1e143bf86db0f5e0324005809f0b3200841df8124806f0014a8b403380f2005c027828b015e093a00bc29f002e0044046401780be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31255 : (runProg 6 (evenMask 217) (s31255,get4 s31255 0) p31255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h27 h29 h30 h64 h72 h76 h78 h86 h87 h92 h93 h106 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u22 := (R u86 Z1095 86)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s31255 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4174 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z1134 86),(R Z5360 u27 27),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R Z2097 u72 72),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u65 Z226 65),(R Z4496 u27 27),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1408 u92 92),(R (R Z5586 u23 23) u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7362 u16 16) u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3158⟩,⟨⟨(R u107 Z558 107),(R Z5086 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u106 Z1771 106),Z5780,(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨(R u113 Z2612 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3495⟩,⟨⟨Z933,Z5203,Z933,Z933⟩,⟨Z1980,Z6719,Z1980,Z1980⟩,⟨(R u86 Z2770 86),(R Z7782 u30 30),(R u86 Z2770 86),(R u86 Z2770 86)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4234,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u8 Z1220 8),(R (R Z5511 u23 23) u87 87),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u43 Z2214 43),(R (R Z7166 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u106 Z2986 106)⟩,⟨⟨(R u8 Z309 8),Z4608,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u86 Z1556 86),Z5628,(R u86 Z1556 86),(R u86 Z1556 86)⟩,⟨(R Z2483 u108 108),Z7406,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3211⟩,⟨⟨(R u109 Z659 109),(R Z5120 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1850,Z5816,Z1850,Z1850⟩,⟨Z2661,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2661,Z2661⟩,Z3557⟩,⟨⟨Z992,Z5243,Z992,Z992⟩,⟨Z2006,Z6801,Z2006,Z2006⟩,⟨(R Z2810 u23 23),(R (R Z7831 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4299,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1306 u93 93),(R (R Z5542 u23 23) u87 87),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2248 43),(R (R Z7237 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u8 Z369 8),Z4704,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1621 u93 93),(R Z5677 u27 27),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2515 113),(R Z7456 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3322⟩,⟨⟨Z753,(R Z5152 u78 78),Z753,Z753⟩,⟨Z1879,(R (R Z6099 u64 64) u128 128),Z1879,Z1879⟩,⟨Z2677,(R Z7697 u30 30),Z2677,Z2677⟩,Z3618⟩,⟨⟨Z1008,Z5274,Z1008,Z1008⟩,⟨Z2048,(R Z6885 u16 16),Z2048,Z2048⟩,Z2843,Z3862⟩⟩,⟨⟨⟨Z139,(R (R Z4411 u23 23) u87 87),Z139,Z139⟩,⟨Z1342,(R (R Z5564 u23 23) u87 87),Z1342,Z1342⟩,⟨(R u109 Z2325 109),(R (R Z7289 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R u76 Z488 76),(R Z5065 u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1672 u92 92),Z5757,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2552 113),(R Z7513 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3418⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5175 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1936 109),(R (R Z6492 u64 64) u128 128),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2725 113),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3677⟩,⟨⟨(R Z1041 u92 92),Z5311,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u8 Z2065 8),(R Z6995 u92 92),(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2873,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4186 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1138 86),Z5377,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R Z2101 u72 72),(R (R Z7094 u64 64) u128 128),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2946⟩,⟨⟨(R u65 Z233 65),(R Z4512 u27 27),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1412,(R Z5593 u27 27),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7377 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3189⟩,⟨⟨(R u76 Z602 76),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1784,Z5785,Z1784,Z1784⟩,⟨(R u113 Z2617 113),Z7638,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3501⟩,⟨⟨(R Z960 u27 27),(R (R Z5225 u23 23) u87 87),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1984,Z6736,Z1984,Z1984⟩,⟨Z2774,(R Z7787 u30 30),Z2774,Z2774⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4244,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1240 86),(R (R Z5517 u23 23) u87 87),(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u43 Z2221 43),(R (R Z7179 u16 16) u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2990⟩,⟨⟨(R Z348 u72 72),Z4620,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5637,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u49 Z2495 49),(R Z7424 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5126 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1860,Z5828,Z1860,Z1860⟩,⟨Z2665,Z7674,Z2665,Z2665⟩,Z3583⟩,⟨⟨Z996,(R Z5249 u27 27),Z996,Z996⟩,⟨Z2021,Z6824,Z2021,Z2021⟩,⟨Z2819,(R (R Z7836 u64 64) u128 128),Z2819,Z2819⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4374 u23 23) u27 27) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1311,(R (R Z5547 u23 23) u87 87),Z1311,Z1311⟩,⟨(R u45 Z2301 45),(R (R Z7248 u30 30) u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4716,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1625,(R Z5685 u27 27),Z1625,Z1625⟩,⟨(R u113 Z2521 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3359⟩,⟨⟨Z764,(R Z5156 u78 78),Z764,Z764⟩,⟨(R Z1887 u108 108),(R (R Z6168 u64 64) u128 128),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u49 Z2682 49),(R (R Z7711 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3633⟩,⟨⟨Z1019,Z5281,Z1019,Z1019⟩,⟨Z2052,(R (R Z6900 u64 64) u128 128),Z2052,Z2052⟩,Z2850,Z3868⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4420 u23 23) u87 87),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1352,(R (R Z5569 u23 23) u87 87),Z1352,Z1352⟩,⟨(R u45 Z2331 45),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R (R Z3104 u92 92) u108 108) u128 128)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),(R Z5070 u78 78),(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5761,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2556 113),(R Z7532 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3455⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5184 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1955,(R Z6552 u92 92),Z1955,Z1955⟩,⟨Z2736,(R Z7760 u92 92),Z2736,Z2736⟩,Z3683⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R Z5330 u23 23) u87 87),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u8 Z2069 8),(R (R Z7015 u64 64) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2882,(R Z4124 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4202,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1143 86),Z5382,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨(R (R u106 (R Z2202 u105 105) 106) u108 108),(R (R Z7117 u64 64) u128 128),(R (R u106 (R Z2202 u105 105) 106) u108 108),(R (R u106 (R Z2202 u105 105) 106) u108 108)⟩,Z2973⟩,⟨⟨Z247,Z4578,Z247,Z247⟩,⟨Z1431,Z5610,Z1431,Z1431⟩,⟨Z2435,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2435,Z2435⟩,Z3202⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R Z5110 u23 23) u78 78) u87 87),(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨(R u107 Z1818 107),Z5789,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2646,(R (R Z7643 u30 30) u92 92),Z2646,Z2646⟩,Z3519⟩,⟨⟨(R Z983 u87 87),(R (R Z5231 u23 23) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1990,(R (R Z6770 u16 16) u30 30),Z1990,Z1990⟩,⟨(R u86 Z2778 86),(R Z7791 u30 30),(R u86 Z2778 86),(R u86 Z2778 86)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4258 u23 23) u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1254,(R (R (R Z5522 u23 23) u27 27) u87 87),Z1254,Z1254⟩,⟨(R u107 Z2235 107),(R Z7193 u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2999⟩,⟨⟨(R u8 Z354 8),Z4640,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1582,(R Z5663 u27 27),Z1582,Z1582⟩,⟨(R u113 Z2507 113),(R Z7435 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3252⟩,⟨⟨Z724,(R (R Z5131 u27 27) u78 78),Z724,Z724⟩,⟨Z1864,Z5851,Z1864,Z1864⟩,⟨Z2669,Z7679,Z2669,Z2669⟩,Z3593⟩,⟨⟨Z1000,(R Z5255 u27 27),Z1000,Z1000⟩,⟨Z2029,(R Z6850 u30 30),Z2029,Z2029⟩,⟨Z2834,(R (R Z7842 u64 64) u128 128),Z2834,Z2834⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4388 u23 23) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1321,(R (R Z5554 u23 23) u87 87),Z1321,Z1321⟩,⟨(R u45 Z2312 45),(R Z7263 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3052⟩,⟨⟨(R u65 Z440 65),Z4728,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5699 u27 27),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z7485 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3378⟩,⟨⟨Z775,(R Z5164 u78 78),Z775,Z775⟩,⟨(R u45 Z1892 45),(R Z6312 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2694 49),(R (R Z7732 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3641⟩,⟨⟨Z1027,Z5288,Z1027,Z1027⟩,⟨(R u8 Z2056 8),(R Z6926 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2859,Z3876⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4454,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1356 u92 92),(R (R Z5578 u23 23) u87 87),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2338 45),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z5076 u27 27) u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5766,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2575,(R (R Z7556 u64 64) u128 128),Z2575,Z2575⟩,Z3462⟩,⟨⟨(R Z905 u22 22),(R Z5188 u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1965,(R (R Z6628 u64 64) u128 128),Z1965,Z1965⟩,⟨(R Z2757 u22 22),(R (R (R Z7768 u64 64) u92 92) u128 128),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3733⟩,⟨⟨(R u86 Z1125 86),(R (R Z5336 u23 23) u87 87),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2080,Z7027,Z2080,Z2080⟩,Z2889,(R (R Z4142 u27 27) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4216,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1147 86),Z5410,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u106 (R Z2206 u105 105) 106),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,(R u106 Z2982 106)⟩,⟨⟨(R u86 Z283 86),Z4589,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u29 Z1477 29),Z5615,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7397 u16 16) u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u107 Z1830 107),Z5801,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2650,(R (R (R Z7651 u64 64) u92 92) u128 128),Z2650,Z2650⟩,Z3545⟩,⟨⟨(R Z988 u87 87),(R Z5235 u27 27),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1994,Z6788,Z1994,Z1994⟩,⟨Z2787,(R (R Z7817 u64 64) u128 128),Z2787,Z2787⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4274,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1301 u93 93),(R (R (R Z5528 u23 23) u27 27) u87 87),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u107 Z2239 107),(R Z7229 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u8 Z360 8),Z4656,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1608,(R Z5669 u27 27),Z1608,Z1608⟩,⟨(R u113 Z2511 113),(R Z7448 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z749 u16 16),(R (R Z5137 u27 27) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1870,Z5872,Z1870,Z1870⟩,⟨Z2673,(R (R Z7686 u64 64) u128 128),Z2673,Z2673⟩,Z3614⟩,⟨⟨Z1004,Z5269,Z1004,Z1004⟩,⟨Z2043,(R (R Z6877 u64 64) u128 128),Z2043,Z2043⟩,⟨(R Z2838 u87 87),(R (R Z7848 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4404 u23 23) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1333 u30 30),(R (R Z5559 u23 23) u87 87),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u109 Z2317 109),(R (R Z7282 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z455 u105 105),(R Z5060 u78 78),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1653,(R Z5707 u27 27),Z1653,Z1653⟩,⟨(R u49 Z2532 49),(R Z7502 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3395⟩,⟨⟨Z813,(R Z5169 u78 78),Z813,Z813⟩,⟨(R u109 Z1924 109),(R (R Z6400 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2714 113),(R (R Z7738 u30 30) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3658⟩,⟨⟨(R Z1036 u92 92),Z5296,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2060,(R (R Z6970 u64 64) u128 128),Z2060,Z2060⟩,Z2867,Z3880⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4476 u27 27),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1398,(R (R Z5582 u23 23) u87 87),Z1398,Z1398⟩,⟨(R u109 Z2358 109),(R (R Z7344 u16 16) u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u107 Z551 107),(R Z5081 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1755 u42 42),Z5771,(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u113 Z2602 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3488⟩,⟨⟨(R u86 Z922 86),(R Z5192 u78 78),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1970,(R (R Z6708 u64 64) u128 128),Z1970,Z1970⟩,⟨Z2763,(R Z7774 u30 30),Z2763,Z2763⟩,Z3758⟩,⟨⟨(R u86 Z1129 86),Z5342,(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z2087,(R (R Z7036 u64 64) u128 128),Z2087,Z2087⟩,(R u49 Z2902 49),(R Z4158 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4176 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1135 86),(R Z5362 u27 27),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R Z2098 u72 72),(R Z7073 u30 30),(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z227 65),(R Z4504 u27 27),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1409 u92 92),(R Z5588 u27 27),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7368 u16 16) u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u76 Z592 76),(R Z5087 u78 78),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u106 Z1774 106),Z5782,(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨(R u113 Z2613 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3496⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z5206,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1981,(R Z6722 u30 30),Z1981,Z1981⟩,⟨Z2771,(R Z7783 u30 30),Z2771,Z2771⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4236,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u8 Z1221 8),(R (R Z5513 u23 23) u87 87),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2216 43),(R (R Z7169 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2987⟩,⟨⟨Z341,Z4612,Z341,Z341⟩,⟨Z1558,Z5631,Z1558,Z1558⟩,⟨(R (R Z2484 u108 108) u128 128),(R (R Z7410 u64 64) u128 128),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5122 u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1853,Z5818,Z1853,Z1853⟩,⟨Z2662,(R (R Z7666 u64 64) u128 128),Z2662,Z2662⟩,Z3560⟩,⟨⟨Z993,Z5245,Z993,Z993⟩,⟨Z2017,(R (R Z6805 u64 64) u128 128),Z2017,Z2017⟩,⟨Z2815,Z7833,Z2815,Z2815⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4312,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1307,(R (R Z5543 u23 23) u87 87),Z1307,Z1307⟩,⟨(R u43 Z2250 43),(R Z7238 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u8 Z372 8),Z4708,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z5678 u27 27),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2516 113),(R Z7458 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3326⟩,⟨⟨Z755,(R Z5153 u78 78),Z755,Z755⟩,⟨Z1882,(R Z6108 u16 16),Z1882,Z1882⟩,⟨Z2678,(R Z7700 u30 30),Z2678,Z2678⟩,Z3619⟩,⟨⟨Z1009,Z5275,Z1009,Z1009⟩,⟨Z2049,Z6889,Z2049,Z2049⟩,Z2844,Z3863⟩⟩,⟨⟨⟨Z141,(R (R Z4412 u23 23) u87 87),Z141,Z141⟩,⟨Z1343,(R (R Z5565 u23 23) u87 87),Z1343,Z1343⟩,⟨(R u109 Z2326 109),(R (R Z7292 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R (R Z3101 u92 92) u108 108) u128 128)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R Z5066 u78 78),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5758,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2553 113),(R (R Z7522 u30 30) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3451⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5176 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1939,(R Z6497 u30 30),Z1939,Z1939⟩,⟨(R u113 Z2726 113),(R Z7757 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3679⟩,⟨⟨Z1042,Z5312,Z1042,Z1042⟩,⟨Z2066,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2066,Z2066⟩,Z2876,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4188 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1139 86),Z5378,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u106 Z2198 106),(R (R Z7106 u64 64) u128 128),(R u106 Z2198 106),(R u106 Z2198 106)⟩,Z2947⟩,⟨⟨(R u65 Z237 65),Z4554,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1424,(R Z5595 u27 27),Z1424,Z1424⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3191⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R (R (R Z5106 u23 23) u78 78) u87 87),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u43 Z1789 43),Z5786,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2626,Z7639,Z2626,Z2626⟩,Z3503⟩,⟨⟨Z970,(R (R Z5226 u23 23) u87 87),Z970,Z970⟩,⟨Z1985,(R Z6739 u30 30),Z1985,Z1985⟩,⟨(R u86 Z2775 86),(R Z7788 u30 30),(R u86 Z2775 86),(R u86 Z2775 86)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4246,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1242 86),(R (R Z5518 u23 23) u87 87),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u43 Z2222 43),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u106 Z2991 106)⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4624,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1572,Z5647,Z1572,Z1572⟩,⟨(R u49 Z2496 49),Z7429,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3237⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5128 u27 27) u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1861,Z5836,Z1861,Z1861⟩,⟨Z2666,Z7675,Z2666,Z2666⟩,Z3585⟩,⟨⟨Z997,(R Z5250 u27 27),Z997,Z997⟩,⟨Z2022,(R (R Z6828 u64 64) u128 128),Z2022,Z2022⟩,⟨Z2821,Z7837,Z2821,Z2821⟩,Z3826⟩⟩,⟨⟨⟨Z88,(R (R (R Z4376 u23 23) u27 27) u87 87),Z88,Z88⟩,⟨Z1315,(R (R Z5548 u23 23) u87 87),Z1315,Z1315⟩,⟨(R u45 Z2309 45),(R Z7255 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4720,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1630,(R Z5686 u27 27),Z1630,Z1630⟩,⟨Z2522,(R (R Z7473 u64 64) u128 128),Z2522,Z2522⟩,Z3372⟩,⟨⟨Z767,(R Z5157 u78 78),Z767,Z767⟩,⟨(R Z1888 u108 108),(R Z6264 u16 16),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u49 Z2686 49),Z7723,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3635⟩,⟨⟨Z1021,Z5282,Z1021,Z1021⟩,⟨(R u8 Z2053 8),(R (R Z6916 u64 64) u128 128),(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2852,Z3873⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4424 u27 27),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1353,(R (R Z5570 u23 23) u87 87),Z1353,Z1353⟩,⟨(R u45 Z2332 45),(R (R Z7311 u16 16) u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3105⟩,⟨⟨(R u106 Z505 106),(R Z5071 u78 78),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5763,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2557 113),(R Z7534 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3456⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5185 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1956,(R (R (R Z6568 u64 64) u92 92) u128 128),Z1956,Z1956⟩,⟨Z2748,(R (R (R Z7762 u64 64) u92 92) u128 128),Z2748,Z2748⟩,Z3684⟩,⟨⟨(R u86 Z1122 86),(R (R Z5332 u23 23) u87 87),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2076,(R (R Z7021 u64 64) u128 128),Z2076,Z2076⟩,Z2885,(R (R (R Z4134 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4204,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1144 86),Z5393,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨(R (R u106 (R Z2203 u105 105) 106) u108 108),(R (R (R Z7136 u64 64) u92 92) u128 128),(R (R u106 (R Z2203 u105 105) 106) u108 108),(R (R u106 (R Z2203 u105 105) 106) u108 108)⟩,(R u106 Z2975 106)⟩,⟨⟨(R u8 Z258 8),Z4580,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R (R Z1434 u12 12) u27 27),Z5612,(R (R Z1434 u12 12) u27 27),(R (R Z1434 u12 12) u27 27)⟩,⟨(R Z2456 u64 64),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3203⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R Z5111 u23 23) u78 78) u87 87),(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨(R u107 Z1819 107),Z5791,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2647,(R Z7647 u92 92),Z2647,Z2647⟩,Z3521⟩,⟨⟨(R Z984 u87 87),(R (R Z5232 u23 23) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1991,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1991,Z1991⟩,⟨(R u86 Z2779 86),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u86 Z2779 86),(R u86 Z2779 86)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4260 u23 23) u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1278 u27 27),(R (R (R Z5524 u23 23) u27 27) u87 87),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 Z2236 107),Z7200,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u8 Z356 8),Z4642,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u29 Z1588 29),(R Z5664 u27 27),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2508 113),Z7442,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3255⟩,⟨⟨(R Z746 u16 16),(R (R Z5133 u27 27) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1866,Z5852,Z1866,Z1866⟩,⟨Z2670,(R (R Z7681 u64 64) u128 128),Z2670,Z2670⟩,Z3595⟩,⟨⟨Z1001,(R Z5256 u27 27),Z1001,Z1001⟩,⟨Z2032,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2032,Z2032⟩,⟨(R Z2835 u87 87),Z7843,(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4392 u23 23) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1322,(R (R Z5556 u23 23) u87 87),Z1322,Z1322⟩,⟨(R u109 Z2313 109),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3067⟩,⟨⟨(R u65 Z443 65),Z4732,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5700 u27 27),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z7487 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3392⟩,⟨⟨Z776,(R Z5165 u78 78),Z776,Z776⟩,⟨(R u45 Z1899 45),(R Z6313 u30 30),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2708 113),(R (R Z7733 u30 30) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3652⟩,⟨⟨Z1028,Z5290,Z1028,Z1028⟩,⟨Z2057,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2057,Z2057⟩,(R Z2864 u64 64),Z3877⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4456,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1357 u92 92),(R (R Z5579 u23 23) u87 87),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2339 45),(R Z7332 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z5078 u78 78),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5767,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2576 49),(R (R Z7560 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3464⟩,⟨⟨(R Z906 u22 22),(R Z5189 u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1966,Z6664,Z1966,Z1966⟩,⟨(R Z2759 u22 22),(R Z7771 u30 30),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3735⟩,⟨⟨(R u86 Z1126 86),(R (R Z5337 u23 23) u87 87),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2081,(R (R Z7030 u64 64) u128 128),Z2081,Z2081⟩,(R Z2890 u128 128),(R (R Z4144 u27 27) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4218,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1201,Z5411,Z1201,Z1201⟩,⟨(R u43 Z2210 43),Z7149,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2983⟩,⟨⟨(R u86 Z292 86),Z4592,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R (R u29 Z1489 29) u30 30),Z5616,(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7399,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5115 u27 27) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1833,Z5807,Z1833,Z1833⟩,⟨Z2651,(R Z7654 u30 30),Z2651,Z2651⟩,Z3546⟩,⟨⟨Z989,Z5237,Z989,Z989⟩,⟨Z1995,(R (R Z6792 u64 64) u128 128),Z1995,Z1995⟩,⟨Z2790,(R (R Z7822 u64 64) u128 128),Z2790,Z2790⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4276,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1302 u93 93),(R (R (R Z5529 u23 23) u27 27) u87 87),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2240 107),Z7233,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u8 Z363 8),Z4666,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1617,(R Z5670 u27 27),Z1617,Z1617⟩,⟨(R u113 Z2512 113),(R Z7451 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3262 u128 128)⟩,⟨⟨Z750,(R Z5148 u78 78),Z750,Z750⟩,⟨Z1873,(R Z6037 u16 16),Z1873,Z1873⟩,⟨Z2674,(R (R Z7687 u64 64) u128 128),Z2674,Z2674⟩,Z3615⟩,⟨⟨Z1005,Z5270,Z1005,Z1005⟩,⟨Z2044,(R (R Z6880 u64 64) u128 128),Z2044,Z2044⟩,⟨(R Z2839 u87 87),(R (R Z7850 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4408 u23 23) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1339,(R (R Z5561 u23 23) u87 87),Z1339,Z1339⟩,⟨(R u109 Z2319 109),Z7283,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3077 u64 64)⟩,⟨⟨Z459,(R (R Z5061 u27 27) u78 78),Z459,Z459⟩,⟨Z1654,Z5753,Z1654,Z1654⟩,⟨(R u113 Z2549 113),(R Z7503 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3399⟩,⟨⟨(R u76 Z822 76),(R Z5171 u78 78),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u109 Z1925 109),(R (R Z6448 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2718 113),(R (R Z7739 u30 30) u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3671⟩,⟨⟨(R Z1037 u92 92),Z5308,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u8 Z2062 8),(R Z6973 u30 30),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2869,Z3881⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4480 u27 27),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1399,(R (R Z5583 u23 23) u87 87),Z1399,Z1399⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u107 Z554 107),(R Z5083 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1756 u42 42),Z5772,(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u113 Z2603 113),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3489⟩,⟨⟨(R u86 Z926 86),(R (R Z5194 u23 23) u87 87),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1972,(R (R Z6712 u64 64) u128 128),Z1972,Z1972⟩,⟨(R u86 Z2764 86),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u86 Z2764 86),(R u86 Z2764 86)⟩,Z3759⟩,⟨⟨(R u86 Z1131 86),Z5349,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z2089,(R Z7056 u16 16),Z2089,Z2089⟩,(R u113 Z2921 113),(R Z4160 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4180 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1136 86),Z5373,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R Z2099 u72 72),(R (R Z7081 u64 64) u128 128),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z231 65),(R Z4508 u27 27),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1410 u92 92),(R Z5590 u27 27),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u106 Z1775 106),Z5783,(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨(R u113 Z2614 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3498⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R (R Z5222 u23 23) u87 87),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1982,(R (R Z6730 u64 64) u128 128),Z1982,Z1982⟩,⟨Z2772,(R Z7784 u30 30),Z2772,Z2772⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4238,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z5514 u23 23) u87 87),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u43 Z2217 43),(R (R Z7171 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u106 Z2988 106)⟩,⟨⟨Z344,Z4614,Z344,Z344⟩,⟨(R u86 Z1560 86),Z5634,(R u86 Z1560 86),(R u86 Z1560 86)⟩,⟨(R u49 Z2490 49),(R Z7414 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5123 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1858,Z5819,Z1858,Z1858⟩,⟨Z2663,(R (R Z7672 u64 64) u128 128),Z2663,Z2663⟩,Z3566⟩,⟨⟨Z994,Z5246,Z994,Z994⟩,⟨Z2018,(R Z6819 u92 92),Z2018,Z2018⟩,⟨Z2816,Z7834,Z2816,Z2816⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4370 u23 23) u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1309,(R (R Z5544 u23 23) u87 87),Z1309,Z1309⟩,⟨(R u45 Z2299 45),Z7246,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4712,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1623 u87 87),(R Z5679 u27 27),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2517 113),(R Z7459 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3328⟩,⟨⟨Z756,(R Z5154 u78 78),Z756,Z756⟩,⟨(R Z1884 u108 108),Z6140,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2679,(R Z7702 u30 30),Z2679,Z2679⟩,Z3620⟩,⟨⟨Z1016,Z5276,Z1016,Z1016⟩,⟨Z2050,(R Z6892 u30 30),Z2050,Z2050⟩,Z2846,Z3864⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4414 u23 23) u87 87),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1350,(R (R Z5567 u23 23) u87 87),Z1350,Z1350⟩,⟨(R u109 Z2327 109),(R Z7296 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R u76 Z499 76),(R Z5068 u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5759,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2554 113),(R Z7526 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3452⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5177 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1943,(R (R Z6532 u64 64) u128 128),Z1943,Z1943⟩,⟨Z2731,(R (R (R Z7758 u64 64) u92 92) u128 128),Z2731,Z2731⟩,Z3680⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (R Z5327 u23 23) u87 87),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u8 Z2067 8),(R Z7003 u30 30),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2878,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4198 u23 23) u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1140 86),Z5379,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u106 Z2200 106),(R Z7109 u30 30),(R u106 Z2200 106),(R u106 Z2200 106)⟩,Z2959⟩,⟨⟨(R u65 Z239 65),Z4558,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1426,(R Z5597 u27 27),Z1426,Z1426⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7384 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3193⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R Z5107 u23 23) u78 78) u87 87),(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨(R u43 Z1793 43),Z5787,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2628,Z7640,Z2628,Z2628⟩,Z3506⟩,⟨⟨Z971,(R (R Z5227 u23 23) u87 87),Z971,Z971⟩,⟨Z1987,(R (R Z6747 u64 64) u128 128),Z1987,Z1987⟩,⟨(R u86 Z2776 86),(R Z7789 u30 30),(R u86 Z2776 86),(R u86 Z2776 86)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4248,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1245,(R (R Z5519 u23 23) u87 87),Z1245,Z1245⟩,⟨(R u43 Z2223 43),Z7191,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u106 Z2992 106)⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4632,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u29 Z1575 29),Z5649,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u49 Z2505 49),(R (R Z7433 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3248⟩,⟨⟨(R Z696 u30 30),(R (R Z5129 u27 27) u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1862,Z5843,Z1862,Z1862⟩,⟨Z2667,(R (R Z7677 u64 64) u128 128),Z2667,Z2667⟩,Z3589⟩,⟨⟨Z998,(R Z5253 u27 27),Z998,Z998⟩,⟨Z2025,(R Z6843 u92 92),Z2025,Z2025⟩,⟨Z2827,(R (R Z7839 u64 64) u128 128),Z2827,Z2827⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4382 u23 23) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1316,(R (R Z5549 u23 23) u87 87),Z1316,Z1316⟩,⟨(R u45 Z2310 45),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u1 Z414 1),Z4724,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5691 u27 27),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2523 49),(R (R Z7478 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3373⟩,⟨⟨Z772,(R Z5161 u78 78),Z772,Z772⟩,⟨(R Z1889 u108 108),(R (R (R Z6292 u16 16) u64 64) u128 128),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u49 Z2687 49),Z7724,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3637⟩,⟨⟨Z1022,Z5283,Z1022,Z1022⟩,⟨Z2054,(R Z6920 u16 16),Z2054,Z2054⟩,Z2853,Z3874⟩⟩,⟨⟨⟨Z177,Z4440,Z177,Z177⟩,⟨(R Z1354 u92 92),(R (R Z5571 u23 23) u87 87),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2333 45),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u45 Z3108 45)⟩,⟨⟨Z512,(R Z5072 u78 78),Z512,Z512⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5764,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2558 113),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3458⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5186 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1959,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1959,Z1959⟩,⟨Z2755,(R Z7763 u92 92),Z2755,Z2755⟩,Z3686⟩,⟨⟨(R u86 Z1123 86),(R (R Z5333 u23 23) u87 87),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2077,Z7023,Z2077,Z2077⟩,(R Z2887 u128 128),(R (R (R Z4136 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4206 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1145 86),Z5408,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨(R (R u106 (R Z2204 u105 105) 106) u108 108),(R Z7139 u30 30),(R (R u106 (R Z2204 u105 105) 106) u108 108),(R (R u106 (R Z2204 u105 105) 106) u108 108)⟩,Z2976⟩,⟨⟨(R u8 Z262 8),Z4582,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R (R Z1436 u12 12) u27 27),Z5613,(R (R Z1436 u12 12) u27 27),(R (R Z1436 u12 12) u27 27)⟩,⟨(R Z2457 u16 16),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3205 u128 128)⟩,⟨⟨Z618,(R (R (R Z5112 u23 23) u78 78) u87 87),Z618,Z618⟩,⟨(R u107 Z1827 107),Z5792,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2648,(R Z7648 u92 92),Z2648,Z2648⟩,Z3524⟩,⟨⟨(R Z985 u87 87),(R (R Z5233 u23 23) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1992,Z6779,Z1992,Z1992⟩,⟨(R u86 Z2780 86),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u86 Z2780 86),(R u86 Z2780 86)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4266 u27 27),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1283,(R (R (R Z5525 u23 23) u27 27) u87 87),Z1283,Z1283⟩,⟨(R u107 Z2237 107),(R (R Z7201 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u8 Z357 8),Z4644,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1604,(R Z5665 u27 27),Z1604,Z1604⟩,⟨(R u113 Z2509 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z747 u16 16),(R (R Z5135 u27 27) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1867,Z5866,Z1867,Z1867⟩,⟨Z2671,Z7682,Z2671,Z2671⟩,Z3596⟩,⟨⟨Z1002,(R Z5257 u27 27),Z1002,Z1002⟩,⟨Z2038,(R (R Z6862 u64 64) u128 128),Z2038,Z2038⟩,⟨(R Z2836 u87 87),(R (R Z7845 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4396 u23 23) u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1323,(R (R Z5557 u23 23) u87 87),Z1323,Z1323⟩,⟨(R u109 Z2315 109),(R (R Z7271 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z5057 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5701 u27 27),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z7488 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3393⟩,⟨⟨(R u76 Z809 76),(R Z5167 u78 78),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u45 Z1905 45),Z6332,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2712 113),(R (R Z7735 u30 30) u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3653⟩,⟨⟨Z1031,Z5291,Z1031,Z1031⟩,⟨(R u8 Z2058 8),(R (R Z6945 u64 64) u128 128),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R Z2865 u64 64),Z3878⟩⟩,⟨⟨⟨Z194,Z4468,Z194,Z194⟩,⟨(R Z1359 u92 92),(R (R Z5580 u23 23) u87 87),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z7334 u16 16) u30 30),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z5079 u78 78),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1731,Z5769,Z1731,Z1731⟩,⟨(R u49 Z2579 49),(R (R Z7563 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3465⟩,⟨⟨(R Z908 u22 22),(R Z5190 u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1967,(R (R Z6669 u64 64) u128 128),Z1967,Z1967⟩,⟨(R Z2760 u22 22),(R Z7772 u30 30),(R Z2760 u22 22),(R Z2760 u22 22)⟩,Z3739⟩,⟨⟨(R u86 Z1127 86),(R (R Z5338 u23 23) u87 87),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2083,(R (R Z7033 u64 64) u128 128),Z2083,Z2083⟩,(R Z2891 u128 128),(R Z4150 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4220,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u8 Z1218 8),Z5413,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u43 Z2212 43),(R (R Z7151 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u106 Z2984 106)⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4596,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R (R u29 Z1490 29) u30 30),Z5621,(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨Z2476,(R Z7401 u92 92),Z2476,Z2476⟩,Z3209⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5117 u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1837,Z5811,Z1837,Z1837⟩,⟨Z2659,(R Z7655 u30 30),Z2659,Z2659⟩,Z3547⟩,⟨⟨Z990,Z5238,Z990,Z990⟩,⟨Z1996,Z6794,Z1996,Z1996⟩,⟨Z2795,(R (R Z7826 u64 64) u128 128),Z2795,Z2795⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4284,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1304,(R (R (R Z5530 u23 23) u27 27) u87 87),Z1304,Z1304⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u108 108),Z7234,(R (R u107 (R Z2241 u105 105) 107) u108 108),(R (R u107 (R Z2241 u105 105) 107) u108 108)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u8 Z365 8),Z4696,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5671 u27 27),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3263⟩,⟨⟨Z751,(R Z5149 u78 78),Z751,Z751⟩,⟨Z1875,Z6077,Z1875,Z1875⟩,⟨Z2675,(R Z7695 u92 92),Z2675,Z2675⟩,Z3616⟩,⟨⟨Z1006,Z5272,Z1006,Z1006⟩,⟨Z2046,(R (R Z6882 u64 64) u128 128),Z2046,Z2046⟩,⟨Z2840,(R (R Z7851 u64 64) u128 128),Z2840,Z2840⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4409 u23 23) u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1340,(R (R Z5562 u23 23) u87 87),Z1340,Z1340⟩,⟨(R u109 Z2320 109),Z7284,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z480 u12 12),(R Z5063 u78 78),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1659,Z5754,Z1659,Z1659⟩,⟨(R u113 Z2550 113),Z7507,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3415⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z5173 u78 78),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u109 Z1930 109),(R Z6456 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3672⟩,⟨⟨(R Z1039 u92 92),Z5309,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2063,Z6976,Z2063,Z2063⟩,Z2870,Z3882⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4484 u27 27),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1401,(R (R Z5584 u23 23) u87 87),Z1401,Z1401⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u107 Z556 107),(R Z5084 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u106 Z1768 106),Z5773,(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R u113 Z2604 113),(R Z7600 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3491⟩,⟨⟨(R u86 Z927 86),(R Z5196 u27 27),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1973,Z6713,Z1973,Z1973⟩,⟨Z2768,(R Z7777 u30 30),Z2768,Z2768⟩,Z3760⟩,⟨⟨(R u86 Z1132 86),(R Z5353 u27 27),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z2092,(R (R Z7059 u16 16) u30 30),Z2092,Z2092⟩,(R u113 Z2924 113),(R Z4162 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4184 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1137 86),Z5374,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R Z2100 u72 72),(R Z7086 u30 30),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R Z2942 u105 105)⟩,⟨⟨(R u65 Z232 65),(R Z4510 u27 27),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1411 u92 92),(R Z5591 u27 27),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u76 Z596 76),(R (R (R (R Z5103 u23 23) u27 27) u78 78) u87 87),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1780,Z5784,Z1780,Z1780⟩,⟨(R u113 Z2616 113),(R Z7634 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3500⟩,⟨⟨(R Z959 u23 23),(R (R (R Z5223 u23 23) u27 27) u87 87),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1983,(R Z6732 u16 16),Z1983,Z1983⟩,⟨(R u86 Z2773 86),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u86 Z2773 86),(R u86 Z2773 86)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4240,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1238 86),(R (R Z5516 u23 23) u87 87),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u43 Z2218 43),(R (R Z7172 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u106 Z2989 106)⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4616,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u86 Z1563 86),Z5636,(R u86 Z1563 86),(R u86 Z1563 86)⟩,⟨(R u49 Z2491 49),(R (R Z7422 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z693 u16 16),(R Z5125 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1859,Z5821,Z1859,Z1859⟩,⟨Z2664,Z7673,Z2664,Z2664⟩,Z3581⟩,⟨⟨Z995,(R Z5248 u27 27),Z995,Z995⟩,⟨Z2020,(R Z6820 u30 30),Z2020,Z2020⟩,⟨Z2818,Z7835,Z2818,Z2818⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4372 u23 23) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1310,(R (R Z5546 u23 23) u87 87),Z1310,Z1310⟩,⟨(R u45 Z2300 45),(R (R Z7247 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4714,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z5682 u27 27),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2518 113),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3337⟩,⟨⟨Z758,(R Z5155 u78 78),Z758,Z758⟩,⟨(R Z1885 u108 108),Z6148,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2680,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2680,Z2680⟩,Z3632⟩,⟨⟨Z1018,Z5278,Z1018,Z1018⟩,⟨Z2051,Z6895,Z2051,Z2051⟩,Z2847,Z3866⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4416 u23 23) u87 87),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1351,(R (R Z5568 u23 23) u87 87),Z1351,Z1351⟩,⟨(R u109 (R Z2328 u105 105) 109),(R (R Z7298 u16 16) u30 30),(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,(R (R (R Z3103 u92 92) u108 108) u128 128)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R Z5069 u78 78),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5760,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2555 113),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3454⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5183 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1953,(R (R Z6533 u30 30) u92 92),Z1953,Z1953⟩,⟨Z2734,(R Z7759 u92 92),Z2734,Z2734⟩,Z3682⟩,⟨⟨(R u86 Z1078 86),(R (R (R Z5328 u23 23) u27 27) u87 87),(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨(R u8 Z2068 8),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2879,(R Z4122 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4200 u23 23) u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1142 86),Z5381,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨(R u106 Z2201 106),Z7112,(R u106 Z2201 106),(R u106 Z2201 106)⟩,(R Z2970 u42 42)⟩,⟨⟨Z244,Z4562,Z244,Z244⟩,⟨Z1428,Z5609,Z1428,Z1428⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7385 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3201⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R Z5108 u23 23) u78 78) u87 87),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u107 Z1815 107),Z5788,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2645,(R (R Z7642 u64 64) u128 128),Z2645,Z2645⟩,Z3517⟩,⟨⟨Z982,(R (R Z5230 u23 23) u87 87),Z982,Z982⟩,⟨Z1988,(R Z6767 u16 16),Z1988,Z1988⟩,⟨Z2777,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2777,Z2777⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4252,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5520 u23 23) u87 87),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u43 Z2224 43),(R Z7192 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2994⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4636,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u29 Z1576 29),Z5652,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u113 Z2506 113),(R Z7434 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3250⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5130 u27 27) u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1863,Z5848,Z1863,Z1863⟩,⟨Z2668,Z7678,Z2668,Z2668⟩,Z3591⟩,⟨⟨Z999,(R Z5254 u27 27),Z999,Z999⟩,⟨Z2028,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2028,Z2028⟩,⟨Z2830,(R (R Z7841 u64 64) u128 128),Z2830,Z2830⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4384 u23 23) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1317,(R (R Z5550 u23 23) u87 87),Z1317,Z1317⟩,⟨(R u45 Z2311 45),(R Z7257 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3047⟩,⟨⟨(R u65 Z437 65),Z4726,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5692 u27 27),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z7482 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3375⟩,⟨⟨Z773,(R Z5162 u78 78),Z773,Z773⟩,⟨Z1890,Z6304,Z1890,Z1890⟩,⟨(R u49 Z2688 49),Z7727,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3639⟩,⟨⟨Z1025,Z5284,Z1025,Z1025⟩,⟨Z2055,(R (R Z6923 u16 16) u30 30),Z2055,Z2055⟩,Z2856,Z3875⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4450,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1355 u92 92),(R (R Z5577 u23 23) u87 87),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2337 45),(R (R Z7323 u16 16) u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u43 Z525 43),(R (R (R Z5074 u23 23) u78 78) u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5765,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2574,(R (R Z7551 u64 64) u128 128),Z2574,Z2574⟩,Z3460⟩,⟨⟨(R Z904 u22 22),(R Z5187 u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1962,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1962,Z1962⟩,⟨(R Z2756 u22 22),(R (R (R Z7765 u64 64) u92 92) u128 128),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3688⟩,⟨⟨(R u86 Z1124 86),(R (R Z5335 u23 23) u87 87),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2078,(R (R Z7026 u64 64) u128 128),Z2078,Z2078⟩,(R Z2888 u128 128),(R Z4140 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4208 u27 27),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1146 86),Z5409,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R (R u106 (R Z2205 u105 105) 106) u108 108),(R Z7140 u30 30),(R (R u106 (R Z2205 u105 105) 106) u108 108),(R (R u106 (R Z2205 u105 105) 106) u108 108)⟩,(R u106 Z2978 106)⟩,⟨⟨(R Z272 u22 22),Z4584,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R Z1438 u12 12) u27 27),Z5614,(R (R Z1438 u12 12) u27 27),(R (R Z1438 u12 12) u27 27)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7396 u16 16) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1828 107),Z5798,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2649,(R Z7649 u92 92),Z2649,Z2649⟩,Z3525⟩,⟨⟨Z986,(R (R Z5234 u23 23) u87 87),Z986,Z986⟩,⟨Z1993,(R Z6783 u92 92),Z1993,Z1993⟩,⟨Z2781,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2781,Z2781⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4268 u27 27),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1284,(R (R (R Z5527 u23 23) u27 27) u87 87),Z1284,Z1284⟩,⟨(R u107 Z2238 107),(R (R Z7226 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u8 Z359 8),Z4648,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1605,(R Z5667 u27 27),Z1605,Z1605⟩,⟨(R u113 Z2510 113),(R (R Z7444 u30 30) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z748 u16 16),(R (R Z5136 u27 27) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1869,Z5871,Z1869,Z1869⟩,⟨Z2672,(R (R Z7684 u64 64) u128 128),Z2672,Z2672⟩,Z3613⟩,⟨⟨Z1003,Z5268,Z1003,Z1003⟩,⟨Z2041,(R (R Z6873 u64 64) u128 128),Z2041,Z2041⟩,⟨(R Z2837 u87 87),(R (R Z7847 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4402 u23 23) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1327,(R (R Z5558 u23 23) u87 87),Z1327,Z1327⟩,⟨(R u109 Z2316 109),(R (R Z7277 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5705 u27 27),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2529 49),(R Z7492 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3394⟩,⟨⟨(R u76 Z810 76),(R Z5168 u78 78),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u109 Z1918 109),(R (R Z6348 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2713 113),(R (R Z7736 u30 30) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3654⟩,⟨⟨Z1034,Z5294,Z1034,Z1034⟩,⟨(R u8 Z2059 8),(R (R Z6958 u64 64) u128 128),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R Z2866 u64 64),Z3879⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4474 u27 27),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1397,(R (R Z5581 u23 23) u87 87),Z1397,Z1397⟩,⟨(R u109 Z2357 109),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z5080 u78 78),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1754,Z5770,Z1754,Z1754⟩,⟨(R u49 Z2588 49),(R (R Z7577 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3467⟩,⟨⟨(R u86 Z920 86),(R Z5191 u78 78),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1969,(R (R Z6688 u64 64) u128 128),Z1969,Z1969⟩,⟨Z2762,(R Z7773 u30 30),Z2762,Z2762⟩,Z3756⟩,⟨⟨(R u86 Z1128 86),(R (R Z5339 u23 23) u87 87),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2086,(R (R Z7035 u64 64) u128 128),Z2086,Z2086⟩,(R Z2892 u128 128),(R Z4156 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4224,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1219,(R (R (R Z5509 u23 23) u27 27) u87 87),Z1219,Z1219⟩,⟨(R u43 Z2213 43),(R (R Z7162 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2985⟩,⟨⟨Z300,Z4604,Z300,Z300⟩,⟨(R (R u29 Z1491 29) u30 30),Z5623,(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z7402 u30 30),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u109 Z657 109),(R Z5118 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1849,Z5815,Z1849,Z1849⟩,⟨Z2660,(R Z7657 u30 30),Z2660,Z2660⟩,Z3553⟩,⟨⟨Z991,Z5239,Z991,Z991⟩,⟨Z2000,(R Z6796 u92 92),Z2000,Z2000⟩,⟨Z2808,(R (R Z7829 u64 64) u128 128),Z2808,Z2808⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4296,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1305 u93 93),(R (R (R Z5531 u23 23) u27 27) u87 87),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2247 43),Z7235,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u8 Z366 8),Z4700,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z5675 u27 27),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2514 113),(R Z7453 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3318⟩,⟨⟨Z752,(R Z5150 u78 78),Z752,Z752⟩,⟨Z1876,(R (R Z6097 u64 64) u128 128),Z1876,Z1876⟩,⟨Z2676,(R (R (R Z7696 u64 64) u92 92) u128 128),Z2676,Z2676⟩,Z3617⟩,⟨⟨Z1007,Z5273,Z1007,Z1007⟩,⟨Z2047,(R (R Z6883 u64 64) u128 128),Z2047,Z2047⟩,Z2841,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4410 u23 23) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1341,(R (R Z5563 u23 23) u87 87),Z1341,Z1341⟩,⟨(R u109 Z2321 109),Z7287,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3080⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z5064 u78 78),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1665,Z5756,Z1665,Z1665⟩,⟨(R u113 Z2551 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3417⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5174 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1931 109),Z6476,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3675⟩,⟨⟨(R Z1040 u92 92),Z5310,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u8 Z2064 8),(R (R Z6981 u64 64) u128 128),(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2872,Z3883⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4494 u27 27),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1407 u92 92),(R (R Z5585 u23 23) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2363 109),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3153 u93 93)⟩,⟨⟨(R u107 Z557 107),(R Z5085 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1769,Z5779,Z1769,Z1769⟩,⟨(R u113 Z2605 113),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3493⟩,⟨⟨(R u86 Z928 86),Z5198,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1976,(R Z6715 u16 16),Z1976,Z1976⟩,⟨(R u86 Z2769 86),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u86 Z2769 86),(R u86 Z2769 86)⟩,Z3761⟩,⟨⟨(R u86 Z1133 86),(R Z5358 u27 27),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2096,(R Z7060 u16 16),Z2096,Z2096⟩,(R u113 Z2928 113),(R Z4172 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31255 ok31255)
