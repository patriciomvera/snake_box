import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s14218 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1062950677062189076) (lf 57349) (lf 57349)) (lf 531454995955236886) (lf 16040911047) (lf 109961363914776)) (node (lf 112161729912964) (lf 1614019) (lf 8389566579) (lf 12214599734)) (node (lf 14563877013) (lf 53331750412361) (lf 2080960) (lf 105565196288028)) (node (lf 129205167038635) (lf 1007691) (lf 13087637532) (lf 7527109350565335220276))) (node (node (node (lf 4630618117) (lf 1071984267011932264) (lf 4630618117) (lf 4630618117)) (lf 106115288703129) (lf 16040960235) (lf 786460)) (node (lf 12013707411) (lf 98531217785703672605851654) (lf 1135041811574325428) (lf 112163608428616)) (node (lf 414364153013288972) (lf 64327135043605) (lf 3227973) (lf 837764099294576670)) (node (lf 516135) (lf 6510321693) (lf 112163273637964) (lf 1135009369001033786))) (node (node (lf 13355786375) (lf 68723570860085) (lf 1135037413930598604) (lf 12483625018)) (node (lf 117110136316053) (lf 8560262142083443753096) (lf 8523849851) (lf 1143997876691763224)) (node (lf 1368227) (lf 4353854988144442130454) (lf 1409059) (lf 1134993975838244894)) (node (lf 102816619585683) (lf 106994141370981130044981282) (lf 954870335600754742) (lf 1099000914021089292))) (node (node (lf 1006739467) (lf 106115691405471) (lf 131407344877774) (lf 16912842876)) (node (lf 10268893319) (lf 8707854107422429315212) (lf 563017031416119356) (lf 9371756720948718764056)) (node (lf 1368103) (lf 5973385289) (lf 16912769148) (lf 918834391085056054)) (node (lf 64324987297813) (lf 7852564549) (lf 112163273048140) (lf 1071979319612260414)))) (node (node (node (node (lf 1597573) (lf 8781587009179482718228) (lf 1597573) (lf 1597573)) (lf 9076653869361651925158) (lf 9076870068535266164902) (lf 10201333784)) (node (lf 5301854223) (lf 46734412161093) (lf 7852564565) (lf 109963645616186)) (node (lf 1269787) (lf 6510223433) (lf 3318163) (lf 1135009369000722460)) (node (lf 1053944578863022218) (lf 1827037) (lf 13087801372) (lf 1135012671294242868))) (node (node (node (lf 10000375941) (lf 8560226106682844512324) (lf 10000375941) (lf 10000375941)) (lf 67624193466427) (lf 16846282987) (lf 11544018974)) (node (lf 46731190509587) (lf 13893165191) (lf 17114783987) (lf 138552290541646)) (node (lf 423372451913875470) (lf 134705007239381) (lf 3162467) (lf 1144008873956327454)) (node (lf 909375) (lf 6241755165) (lf 112163273670732) (lf 138551351017568))) (node (node (lf 1122313) (lf 1564735) (lf 7449960527) (lf 14228455508)) (node (lf 954862087250813074) (lf 99740291179273090748661770) (lf 17114833147) (lf 810742501127651352)) (node (lf 99517413531813) (lf 1777815) (lf 12215148598) (lf 1144014372185554998)) (node (lf 8929061901273753084066) (lf 1876163) (lf 107215270133818) (lf 1004407180038225934))) (node (node (lf 10403029131) (lf 140200686117023) (lf 7449976937) (lf 12886376500)) (node (lf 12282224791) (lf 4058707078566841466894) (lf 16980549869) (lf 9297996766251510611992)) (node (lf 1035920284480454790) (lf 794713) (lf 17047249022) (lf 1144014372453990454)) (node (lf 134702322573477) (lf 15638241445) (lf 1135023667417153620) (lf 7674485120582419595272)))) (node (node (node (node (lf 1204363) (lf 8781695107665167712298) (lf 1204363) (lf 1204363)) (lf 9076653868811560468630) (lf 860233) (lf 1376284)) (node (lf 927828394254614662) (lf 125908377215173) (lf 139104664461525) (lf 139650460008506)) (node (lf 10671579283) (lf 14027423944) (lf 3244301) (lf 837761900271321118)) (node (lf 95119165653132) (lf 2056415) (lf 116561319460892) (lf 837769592691966006))) (node (node (lf 13221666949) (lf 105015911276715) (lf 1941613) (lf 109961766567966)) (node (lf 46731190509573) (lf 3837319128084159971336) (lf 16577781943) (lf 139652204838996)) (node (lf 1294488) (lf 9003002018649834406036) (lf 3252619) (lf 810734800788160542)) (node (lf 32439284441139) (lf 16980353229) (lf 107215270084660) (lf 1004380791624548364))) (node (node (lf 92919001325703) (lf 4228341791) (lf 8523735119) (lf 12081004596)) (node (lf 2080579607) (lf 8634004080183119200394) (lf 17114816755) (lf 954857689203769368)) (node (lf 125906229469349) (lf 1827015) (lf 1572899) (lf 109964049055816)) (node (lf 1482805) (lf 1892547) (lf 116561320345684) (lf 1004396186398179364))) (node (node (lf 13624270987) (lf 140200551833759) (lf 60480388137040) (lf 116560312827956)) (node (lf 396330512580509704) (lf 131405666967695) (lf 572024230268092478) (lf 819741997224149020)) (node (lf 1044936279962468516) (lf 729113) (lf 878301993096364056) (lf 1144016571477246010)) (node (lf 828761849185206420) (lf 16443547845) (lf 1144052856904466556) (lf 936849886690279432)))) (node (node (node (node (lf 872488965) (lf 134152767569980) (lf 872488965) (lf 872488965)) (lf 106115288719529) (lf 128108541542568) (lf 12482723868)) (node (lf 927828394254614662) (lf 7822338331541218279556) (lf 1135041812513980628) (lf 14228652116)) (node (lf 12550627467) (lf 1728707) (lf 3162419) (lf 1134999475678314526)) (node (lf 352295) (lf 2056347) (lf 918841536971112478) (lf 1135007169977778230))) (node (node (lf 2617319431) (lf 1126004372998013082) (lf 130307900154029) (lf 139648580960286)) (node (lf 117108257235091) (lf 8560262142083443769540) (lf 7919796312) (lf 810731499300290584)) (node (lf 303139) (lf 729111) (lf 1597468) (lf 9297996769550045495326)) (node (lf 100617462112403) (lf 778271) (lf 1144021519816441908) (lf 950363984375562252))) (node (node (lf 110511187370117) (lf 8523341879) (lf 140203773485263) (lf 13423181896)) (node (lf 2080563207) (lf 3984857050227617071116) (lf 16846250171) (lf 7527082313574408159256)) (node (lf 8412526040113757855906) (lf 1630359) (lf 13826023502) (lf 1144052855092527228)) (node (lf 64324987412501) (lf 1990819) (lf 954873085252239432) (lf 122607895920682))) (node (node (lf 1207006482449645572) (lf 1581247) (lf 16577880243) (lf 102266795671606)) (node (lf 10268893333) (lf 8191291231262545068174) (lf 9408965512754617893054) (lf 113260972589084)) (node (lf 1400875) (lf 761931) (lf 918841536568459288) (lf 138550008840288)) (node (lf 1098977826827436180) (lf 16040927463) (lf 11543969816) (lf 936826793187835918))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1098979474081218580) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 531458844581478422) (lf 16040911015) (lf 112160387203096)) (node (lf 1171471) (lf 1630403) (lf 7852679253) (lf 138550679928886)) (node (lf 12416393353) (lf 6510223439) (lf 2064576) (lf 1135006070465789980)) (node (lf 129205167022219) (lf 614427) (lf 107214463729692) (lf 9297996781644673400884))) (node (node (node (lf 9463472261) (lf 936853181466918972) (lf 9463472261) (lf 9463472261)) (lf 101716973658265) (lf 16846266603) (lf 16912449564)) (node (lf 7748434236364146507923) (lf 13893181639) (lf 1040503) (lf 139651399532616)) (node (lf 1302559) (lf 4280059004650550607940) (lf 3293511) (lf 900814494077878302)) (node (lf 319503) (lf 8389369941) (lf 116561320149076) (lf 1144016568389992506))) (node (node (lf 11208351879) (lf 68723570860061) (lf 1067481769849749676) (lf 1573032)) (node (lf 117110136283269) (lf 1663051) (lf 8389615675) (lf 774706007527112728)) (node (lf 1400995) (lf 1827033) (lf 12080021539) (lf 1144001175227203614)) (node (lf 133603213631667) (lf 1892581) (lf 1135014320695902262) (lf 1004392886386851854))) (node (node (lf 5033271307) (lf 140200686117051) (lf 139654017663182) (lf 17047060606)) (node (lf 12282175639) (lf 4058707078566841499718) (lf 563017031415988284) (lf 7527091320773662916632)) (node (lf 100616656707719) (lf 729173) (lf 16913031292) (lf 954863188104085558)) (node (lf 101716973740181) (lf 15906709733) (lf 1135019269370642508) (lf 1071979320820219984)))) (node (node (node (node (lf 1138823) (lf 828760198977306660) (lf 1138823) (lf 1138823)) (lf 9076653869361651925142) (lf 1908841) (lf 138548666662936)) (node (lf 113810124955787) (lf 46734412128261) (lf 7852433461) (lf 116560715481146)) (node (lf 2080612379) (lf 114912858317001) (lf 3326211) (lf 138546787385372)) (node (lf 95119232770189) (lf 1810635) (lf 109964249595932) (lf 954862083492184116))) (node (node (node (lf 11074117765) (lf 9003056057440805912656) (lf 11074117765) (lf 11074117765)) (lf 4501284810151336230938) (lf 16040943819) (lf 98966650126366)) (node (lf 29139004497941) (lf 8486430125394151096454) (lf 16577880247) (lf 139651802185806)) (node (lf 423372451913842702) (lf 121510599237781) (lf 3309923) (lf 6715425577628246376478)) (node (lf 909327) (lf 8389369885) (lf 116561320181844) (lf 1135023662652194900))) (node (node (lf 1188989884648439812) (lf 4228341815) (lf 909419) (lf 1376352)) (node (lf 954862087250813060) (lf 13893214411) (lf 16980599027) (lf 819749700382408728)) (node (lf 95119098552453) (lf 1728711) (lf 13087719478) (lf 918836589839876154)) (node (lf 8929043885775664726162) (lf 1876131) (lf 1135009369000722467) (lf 1062972117136277518))) (node (node (lf 11476770955) (lf 105015911309471) (lf 909421) (lf 109963242962996)) (node (lf 12282159239) (lf 4058707078016750108686) (lf 1139548161054703836) (lf 9371846792941266337816)) (node (lf 1035927981061849222) (lf 6510288921) (lf 107212584484888) (lf 918836590108311610)) (node (lf 134702322573461) (lf 16443613413) (lf 1144030866671910996) (lf 7674593206973476683784)))) (node (node (node (node (lf 1597579) (lf 101167015624754) (lf 1597579) (lf 1597579)) (lf 106115288719541) (lf 128108608430249) (lf 1409052)) (node (lf 113259295359110) (lf 117111478853765) (lf 139104664461493) (lf 13423345736)) (node (lf 10671579275) (lf 696403) (lf 3293461) (lf 918826693564137502)) (node (lf 129753983303844) (lf 1826971) (lf 13087014940) (lf 9297996782744185028662))) (node (node (lf 13221798021) (lf 855786745484361882) (lf 8389501005) (lf 116558836432926)) (node (lf 46732801187861) (lf 128107132035271) (lf 1144050111280365750) (lf 16912449632)) (node (lf 12886196376) (lf 9002984002601856041108) (lf 3187075) (lf 9297969747952281223198)) (node (lf 92487031319406406334308386) (lf 794719) (lf 918841538447507508) (lf 1004393985764278284))) (node (node (lf 110511187370119) (lf 8523341883) (lf 1040495) (lf 12215222326)) (node (lf 1677910023) (lf 1679437) (lf 17114816747) (lf 94568201322520)) (node (lf 99517413499013) (lf 2023647) (lf 1597632) (lf 109962437853256)) (node (lf 33538661834789) (lf 1990891) (lf 13087801440) (lf 1071979317867429924))) (node (node (lf 13624500363) (lf 1144019871287689374) (lf 7852679219) (lf 12080382004)) (node (lf 48380189523988) (lf 113813078204559) (lf 572022031244836926) (lf 837756396002066460)) (node (lf 1044928033423917192) (lf 14564368585) (lf 900827138058944536) (lf 954876382243618894)) (node (lf 1098979476296319140) (lf 16443547813) (lf 10200776728) (lf 7674701293364533772296)))) (node (node (node (node (lf 1409359877) (lf 936856486981271620) (lf 1409359877) (lf 1409359877)) (lf 106115288719513) (lf 128108541313192) (lf 1572892)) (node (lf 3422724115) (lf 8412634141899923931268) (lf 1135041812513980596) (lf 1572960)) (node (lf 33537050976269) (lf 1990867) (lf 3309875) (lf 1144006674933071902)) (node (lf 516139) (lf 9224371956932425629850) (lf 954870333990141982) (lf 1135012671696896058))) (node (node (lf 4764803079) (lf 1126002723126591642) (lf 139104127590573) (lf 1409192)) (node (lf 117110136283283) (lf 7969930299079227113608) (lf 7919698008) (lf 837753097467166744)) (node (lf 319523) (lf 974919) (lf 13087522846) (lf 1135012669817847838)) (node (lf 133602945179827) (lf 1827023) (lf 107215270101046) (lf 1004407179904008204))) (node (node (lf 110512261111941) (lf 69823216672799) (lf 140203773452495) (lf 13691617356)) (node (lf 3691241495) (lf 3984911095072614285324) (lf 2072701) (lf 7822230218754297856024)) (node (lf 8412490009117514285188) (lf 2023575) (lf 14228414548) (lf 819754099771097140)) (node (lf 33538661720085) (lf 8929278100447367282850) (lf 1135017070347386952) (lf 1071979318270083114))) (node (node (lf 94567463469188) (lf 1581241) (lf 16846315699) (lf 12886392886)) (node (lf 10268893321) (lf 8781650092016033906830) (lf 17114833089) (lf 138549740404764)) (node (lf 3959775243) (lf 1007709) (lf 1135014318682636312) (lf 139649520484448)) (node (lf 1098979476296204436) (lf 16577798375) (lf 98966247473176) (lf 828752501322055700))))) (node (node (node (node (node (lf 1138821) (lf 1098959680723976212) (lf 1138821) (lf 1138821)) (lf 101717107957927) (lf 16577781927) (lf 113259898847256)) (node (lf 2080497675) (lf 1663171) (lf 8389566549) (lf 139650191573046)) (node (lf 14563877001) (lf 53331750395977) (lf 3162371) (lf 837769590141796380)) (node (lf 1053944578930204834) (lf 1007643) (lf 100066497314844) (lf 900825490670551092))) (node (node (node (lf 10000343173) (lf 1044949469739221052) (lf 10000343173) (lf 10000343173)) (lf 106115288604825) (lf 15906726091) (lf 17046683676)) (node (lf 1220629) (lf 15503794375) (lf 974903) (lf 138552156323916)) (node (lf 423355409148067854) (lf 3394597273064513765396) (lf 3342667) (lf 918828892587393054)) (node (lf 909351) (lf 6241820701) (lf 138551552704636) (lf 1135017070146060360))) (node (node (lf 13355835527) (lf 68723570810909) (lf 1957999) (lf 13423149128)) (node (lf 810731505810817156) (lf 5302231115) (lf 8523833403) (lf 6862900447727854010392)) (node (lf 1466531) (lf 1777863) (lf 12080930868) (lf 105565197238324)) (node (lf 133602945163411) (lf 1925349) (lf 1144021519950659638) (lf 1004393985898496014))) (node (node (lf 5033517067) (lf 106115691372703) (lf 139654017630414) (lf 100067638165556)) (node (lf 10671546515) (lf 3468348217263261270030) (lf 563017030879117372) (lf 9371765728147973521432)) (node (lf 127005875314855) (lf 5973385241) (lf 17046683683) (lf 100067101638710)) (node (lf 134702591025331) (lf 16443580645) (lf 1144026468625399884) (lf 1071984269629177960)))) (node (node (node (node (lf 1204359) (lf 101166076100644) (lf 1204359) (lf 1204359)) (lf 9076626847213796245654) (lf 860263) (lf 139648178307096)) (node (lf 113810124955783) (lf 97926681079912863791333380) (lf 68727329169461) (lf 12483035194)) (node (lf 3959660571) (lf 14027440332) (lf 3350935) (lf 810740302507048990)) (node (lf 130303739125925) (lf 2056413) (lf 112163272884252) (lf 1135006070466150452))) (node (node (lf 13221601413) (lf 4501284810151336165402) (lf 16040943787) (lf 100066161770526)) (node (lf 46731190542357) (lf 1646665) (lf 17114783975) (lf 14227865684)) (node (lf 8191210140077751713934) (lf 9003002018649834406084) (lf 3342701) (lf 7527082316872943042590)) (node (lf 7449436175) (lf 14832804045) (lf 138551552737404) (lf 1004379691844468744))) (node (node (lf 1188989885655097350) (lf 34638576148511) (lf 7449927759) (lf 16912810108)) (node (lf 1237015) (lf 15772278987) (lf 16980599019) (lf 837764098891923480)) (node (lf 125905692598437) (lf 2023635) (lf 12483584058) (lf 927843789094633530)) (node (lf 8929061900174174208146) (lf 1925351) (lf 1135009369000796218) (lf 1071979316391034894))) (node (node (lf 13624254603) (lf 140200551866551) (lf 893033) (lf 112162266251316)) (node (lf 1253401) (lf 114912858300559) (lf 572024230805094494) (lf 1134990677303361560)) (node (lf 92919941079177) (lf 729161) (lf 94568939978776) (lf 954865387127341114)) (node (lf 134702591025317) (lf 15906676933) (lf 138551552344160) (lf 7674611221371986198536)))) (node (node (node (node (lf 1597587) (lf 1098979476094484530) (lf 1597587) (lf 1597587)) (lf 101717107974313) (lf 128108474212521) (lf 12080021532)) (node (lf 113260302033034) (lf 125908377247941) (lf 139104664330421) (lf 13691781196)) (node (lf 12550660251) (lf 679955) (lf 3260709) (lf 927833892818894878)) (node (lf 129753983303820) (lf 2056395) (lf 138551552344092) (lf 900825490804768822))) (node (node (lf 7231862348606289805445) (lf 1126004372998078634) (lf 13429788191944845590604) (lf 10603986974)) (node (lf 83418980840614172431630340) (lf 128107668971721) (lf 64878971519064) (lf 17046683744)) (node (lf 1573022) (lf 9003002017000365523092) (lf 10939990040) (lf 9297978755151535980574)) (node (lf 92487031301390908245950482) (lf 778319) (lf 954870335466537012) (lf 122607895674892))) (node (node (lf 110512261111943) (lf 69823216705567) (lf 909391) (lf 12483657786)) (node (lf 3691192343) (lf 42336231399437) (lf 17114816699) (lf 1135001674298916888)) (node (lf 125906229502117) (lf 1826967) (lf 13423370312) (lf 1144027566325088334)) (node (lf 64325524299827) (lf 1925315) (lf 139651064529022) (lf 1004396186532397094))) (node (node (lf 7453250302387237781643) (lf 1144019871287656606) (lf 16577896691) (lf 138550545711156)) (node (lf 48380189523976) (lf 131405532717199) (lf 17114816759) (lf 86867861291036)) (node (lf 1044936279962468488) (lf 14564368537) (lf 918817891967852568) (lf 116559776055380)) (node (lf 1098979476296319124) (lf 15369543845) (lf 86871619387416) (lf 8781587002582412951560)))) (node (node (node (node (lf 2483101701) (lf 1044949475108126800) (lf 2483101701) (lf 2483101701)) (lf 101717107875993) (lf 128108407095464) (lf 13422362652)) (node (lf 3025491222364862709779) (lf 1630279) (lf 1135041812513849524) (lf 16913006716)) (node (lf 414347110381682700) (lf 1728659) (lf 3277117) (lf 810742501530304542)) (node (lf 352271) (lf 6510321749) (lf 1135014319085289502) (lf 9371864826031473524794))) (node (node (lf 9597689991) (lf 9224227823600260169882) (lf 130307497500845) (lf 12080971828)) (node (lf 99516071190661) (lf 8560226109437932765320) (lf 7785480280) (lf 83569326391320)) (node (lf 417827) (lf 581655) (lf 1376323) (lf 954849988864278558)) (node (lf 102816485367955) (lf 2089183) (lf 900827140072210486) (lf 1062972117002059788))) (node (node (lf 110512261243017) (lf 8523341855) (lf 1144045712696983758) (lf 14228488276)) (node (lf 10268893331) (lf 130305886822541) (lf 68727329366077) (lf 810731502253277208)) (node (lf 8412526037914533249156) (lf 9076798002143725928598) (lf 14228676692) (lf 954862088592457780)) (node (lf 64325524299813) (lf 7852597349) (lf 1144024269602144328) (lf 122608298688574))) (node (node (lf 112159649513604) (lf 565315) (lf 9224480056519836713138) (lf 109963377180726)) (node (lf 10268876937) (lf 44535523156041) (lf 2081020) (lf 102266124582940)) (node (lf 7181131819) (lf 778315) (lf 1144021517937393688) (lf 864791196093300788)) (node (lf 1499191) (lf 15638257863) (lf 100065759117336) (lf 101165002358804))))) (node (node (node (node (node (lf 1204357) (lf 8560226080294565445652) (lf 1204357) (lf 1204357)) (lf 7010591510958326464662) (lf 15503777959) (lf 116558433779736)) (node (lf 2080497671) (lf 1613893) (lf 8389566517) (lf 12886425658)) (node (lf 7969822186296669536392) (lf 6510223437) (lf 3293443) (lf 1135007169977434140)) (node (lf 1053936882281627786) (lf 4501428942933141831706) (lf 107214597963804) (lf 954868686199095348))) (node (node (node (lf 13221568645) (lf 1071971067906097212) (lf 13221568645) (lf 13221568645)) (lf 1531963) (lf 15906726059) (lf 11275583518)) (node (lf 15944596496403) (lf 13490512007) (lf 8523800631) (lf 139651667968076)) (node (lf 423372451913875478) (lf 4280059004650550607892) (lf 3318163) (lf 94568603975710)) (node (lf 516111) (lf 8389369933) (lf 139651064332414) (lf 1135023667215827028))) (node (node (lf 13356032135) (lf 1423205656064114740) (lf 8523735147) (lf 13825802318)) (node (lf 954846693886673028) (lf 7181279307) (lf 8255266875) (lf 92369178066968)) (node (lf 1315079680977813508) (lf 2023641) (lf 13087703092) (lf 1135007172930797622)) (node (lf 133603213598867) (lf 1990885) (lf 105565599850554) (lf 1004396184921784334))) (node (node (lf 9597722763) (lf 140200686117047) (lf 1144045712696983758) (lf 102266661453876)) (node (lf 10671546503) (lf 4058707078566841499662) (lf 563013732344234044) (lf 837753100017549336)) (node (lf 127005875298439) (lf 6510288969) (lf 17046683715) (lf 1135007173199233078)) (node (lf 99517816152213) (lf 15638241477) (lf 116561319559252) (lf 1071986468652433516)))) (node (node (node (node (lf 1597575) (lf 1098979475154960420) (lf 1597575) (lf 1597575)) (lf 9076653869361651826838) (lf 860261) (lf 10603446300)) (node (lf 86871016292486) (lf 117111747322053) (lf 139104664576181) (lf 138550948364346)) (node (lf 3959676955) (lf 14027440328) (lf 3178761) (lf 819747501761806366)) (node (lf 130303739125901) (lf 1810587) (lf 116559171977244) (lf 7527109351664846848054))) (node (node (lf 11074183301) (lf 4501275802401721630746) (lf 15772246187) (lf 102265185058846)) (node (lf 46732801155093) (lf 3837319128084159971396) (lf 17114783927) (lf 138552693194836)) (node (lf 12953313433) (lf 8117540287063797563540) (lf 3285391) (lf 7822230222052832739358)) (node (lf 1466419) (lf 16980353237) (lf 139651064365182) (lf 1071979315988381704))) (node (node (lf 1188989885655097348) (lf 69823216705591) (lf 909415) (lf 17047027838)) (node (lf 1677910035) (lf 13893197963) (lf 16980598971) (lf 900814493675225112)) (node (lf 99517145063557) (lf 1728663) (lf 13087752250) (lf 1144016571208810554)) (node (lf 8929061901273685835922) (lf 1990887) (lf 109964250579016) (lf 1004393987374891044))) (node (node (lf 11476787339) (lf 140200551866527) (lf 893009) (lf 113261777895476)) (node (lf 13745371906056) (lf 131405666967751) (lf 572024230804963390) (lf 810734797835190300)) (node (lf 828755251310133384) (lf 5973286937) (lf 107213927677976) (lf 102266124894266)) (node (lf 134702322458773) (lf 15906676901) (lf 139651063988320) (lf 7674647250169005228040)))) (node (node (node (node (lf 7158066364012550996100) (lf 104465953177660) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 101717107974297) (lf 128108541542600) (lf 12214255644)) (node (lf 113260302033030) (lf 125908377182341) (lf 134705544077493) (lf 13825998926)) (node (lf 12550627475) (lf 1745107) (lf 3326245) (lf 92369580720158)) (node (lf 129753983254668) (lf 1663131) (lf 139651063988252) (lf 9298113876334496874550))) (node (node (lf 1006706695) (lf 1126004372998078618) (lf 139104127639725) (lf 138549069316126)) (node (lf 99516071190675) (lf 128107132035209) (lf 7919796328) (lf 139654889193596)) (node (lf 1573016) (lf 974937) (lf 13087473688) (lf 837756398552432670)) (node (lf 102816619602099) (lf 1040479) (lf 1135014320561684532) (lf 122604942229516))) (node (node (lf 92919001325701) (lf 4228309023) (lf 8523735119) (lf 1573036)) (node (lf 2080563219) (lf 3984911095072614334532) (lf 16846315707) (lf 1144008873553674264)) (node (lf 6641602578041397330052) (lf 2023623) (lf 13691805772) (lf 138549740404832)) (node (lf 64324987412517) (lf 1990851) (lf 918844288233209928) (lf 1004407181648838694))) (node (node (lf 1155085) (lf 12953575609) (lf 16443662515) (lf 139650057355316)) (node (lf 48380189507592) (lf 131405532684431) (lf 17114816703) (lf 1134993975837704220)) (node (lf 1044936279962452104) (lf 14564270233) (lf 918817891968114712) (lf 1135023665873649748)) (node (lf 9002839869819446395028) (lf 7047274535) (lf 11275534360) (lf 8560226075896518934540)))) (node (node (node (node (lf 1409392645) (lf 1071971072872398928) (lf 1409392645) (lf 1409392645)) (lf 106115288703145) (lf 1925227) (lf 14227767324)) (node (lf 10403094675) (lf 5302198343) (lf 1103514964915290292) (lf 17047224446)) (node (lf 414364153013288980) (lf 1744981) (lf 3350935) (lf 819749700785061918)) (node (lf 909355) (lf 8389402717) (lf 13087801512) (lf 9298113878533520130106))) (node (node (lf 11208302727) (lf 33539064504349) (lf 139104127393965) (lf 12215189558)) (node (lf 117108257235077) (lf 8560262138234951729288) (lf 2056315) (lf 1134990677302804504)) (node (lf 1351843) (lf 974871) (lf 1597608) (lf 9298113863140357341214)) (node (lf 133603213615283) (lf 1826975) (lf 918841538581725238) (lf 1071979316256817164))) (node (node (lf 900803497552822404) (lf 106115691405495) (lf 139654017663206) (lf 1409120)) (node (lf 10671562903) (lf 8707854109071898132676) (lf 563017031416119388) (lf 9297969744653746339864)) (node (lf 8412526040113556504708) (lf 6510288981) (lf 1597536) (lf 900819992575541302)) (node (lf 64325524299797) (lf 7315693605) (lf 954875284275494988) (lf 130856849883196))) (node (node (lf 112161729912970) (lf 614467) (lf 2007157) (lf 116560447045686)) (node (lf 12416393365) (lf 53331750412365) (lf 17047716032) (lf 837768490630152220)) (node (lf 102815948431499) (lf 680011) (lf 13087604764) (lf 864793395116589108)) (node (lf 531458844581576726) (lf 15638257831) (lf 102264782405656) (lf 936849887495585812))))))
set_option maxRecDepth 524288 in
private def p14218 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x81a292c45304b213ca291c4c1110103ae0528872804f0094013832e808303ac020835c865b0c5c196451f874a21a2089c3bf022513c61ce87ec873309541cc41e183be0782276c3bf10d50ee60a18854876b0dd441d4129877204a20dac13d036906ce09e81b2851b09f414642e5876a0b92191c313064504961dc812482570ee409543b7876e13c2175c3b709d90ba61da82ea85cf0ed417442e3876a0b8a0a3c3b505cd04e609c81468593147c16442a18a4e0a821e0c533078114162998504878314a41e0450b8a560f02164c52505910a8629182a08007142c00148f781b6049a147c373075a0a3a279c3b709e520be252882e91870ebc46141a18282068220ec143083914b60a0852c9083050c420484787e6211a3f7c40309ad11960a1846482bf04fc0af415d827e057223ec31b08f9028e18e80a282b304fc0ac415b827e056a0abc13f02ad05ae0a0816a82d305040b44335862e0cd2197c317065d0cce18b833285a30a14168429985020a6214dc28105350be61dd82f885570a0c1554189828606220c2c1430309061e0a1818685f70eec17d44f9877a13e2040c0810fdd07360a281cc839f05140e741cb828a072a0e4c145039120b60a2882c916709ac4594837877e20da096c3bf025923d6152835c8407035410148c3862e124446148f387760a8c1ae48f184b222920f0c1e1101923be13580e9041523b61d5810d0486047a46ac48d11a923ae085806c91ab0eac46a48e9894a12e2473c24311cb130c44b48e3890e138a470c0a510e1133626684cb07b5215e262825309df0edc42b424f898a0edc12784a709dd237e26288db821a236a444c4c5049e222246ec2af067612ea46dc2550fd5236625284ba910f0dd4443432586260c92457c4a3098a22ba196c32d051e0a4422141278772049a46bc33f09752356059886091a700bc06348d18166047a0ecc1d903aa047a467c51b0a0f000c2938506917f09b445f48cd821621b61dc886c910f125444348498232050c4244331862e0ebc19848cb815603ca464c0a5023d0c9e18980a5064d03de267886481df03dc19c80ee918f0e141bd811e918b0c4c1b180b309160e94193428f862e0a3a297c3170a5d22fe0db88be91870a441964851862e0ebc24a8850909712bc425887491230d944484887862e0ebc443487b876e128c43d48c1815a047a45fc2170fd122f618b888690fb0eac43e484b89aa09b408a884b116522ee05588b986e203ca45bc3b709dd22be1d988ae916b130445840bb818602ec00b48b3877e03a408a812c916309142438896915f094c27748ad821a08fc455c0ab023d0d5e1ac8357041522a61d784ea914f0b2c1cd41f983f608140fc489986d22262452c3b3098213ba451c0b3074a08262458860840f081c1ad820890c70e9405688629143130c243889f8482138a43fc4c510fd22761c6838f046d224e1d58892913709b442f4899891612e244bc39f09c5225625484ad07b521761c2885c86630dd41984893815a12144314891815a03ca036c3b904b601b2447c10b111b0ee412b806c90631294418488b87661294262824f09dd212e4258238911306c411a488781820cc2442c36d1107104425d4881876e097442b487f84aa043c3f5487d8156091408f487b88a613ca43cc36b01e521de26984d107b521d61de84d504de13e2439c317075a0cc2438c31706610a3e147832c90df0c5c196486d81a2049a435c0e7054e0d72434c0ad10c1219e0db823290cb06dc11b47eb876e1faa431c36510c30c4c193485f836e082a3f8c0b30fe121761db84a704b613ba42bc45309e11fd626187f38362093411547f1874a1fb6189835f064d1fae093833f09dd1fa607184af041514be1d6828f065d1016203840506b906861ff8856810306843f8407f80fe0014040451d87e2126a284c52f0a391076037818683cb05140f28477039506860d0841d040a0514284816b08061fd40cf87ed046206a43f9450980861fa40ce87ed0462069c3f9441d834208140a2841d001600440b583cf039d10760a2841d02d6003402181cf0fd20f4c0ce885c883b0f3420181890fea067c3f641a1828a1fac0d1841d034a06843f487f50fe601bc284485d83121fb242dc37306b9216608c8117002d215e021816a8a0b141400148558086061c1e6816a90a7045c11b485186e60cc228cc5330a31213e023835c8a5b010c0b4450d8a1a14b2212c283008a0bdc20082aa8847108c212839a909b0f6c00b816707b6005c258853181d6083a289c28100660fd414d45098462119205ac0b50a12144a16fc3ad05bd14862988520909701bc424c42d030d025e1fc8832812b02540058096908f11dc0f4849e87d305d40b783e9082d2116039839a908711dc1f28498908301bc21381888f73100c2108466883b1fac0cc87ec883710741e1841a89af10b4230442b8f721eec1ae42c189b2135c1ed4113906e04b40898016857b0b041a282bc885310ac214839a907f0ddc083483d8742047241dc2230182041a185c3bb05460b2c18582f89073133c2754465885a0622231c465079a118a1ccc3b9021e04a211ac10d047e08aa119c235073208ca41bc0e5022204b241ac14d082a05c2419c3e5082d10ee21b843b07b520c60d881fe905f0dc425c406d81b6049a034c06900da0e6a416c0a10395) (q (ReplayFast.packedGroup 6 0x11943d981a50f7d09560a4823b031607b4113835106a60ef41aa83bf0686096c12a842b04f209ca12dc3bb077a0efc38a84570463118c3df41ed8476062c0c681490c820e441c98231046e0d541df83890686096c12f827509d607b40f787b5073109d61de84fe84b70ef41df827904e908c63de87b707220ef41df838903d208c40db87c109d61eec26e87590e32096c3a348498f6201bc43047d9821620f23dac3bf0266040c3da4399820e04ca11dc1490fb2212444088830c7e0e643208393072208ea441c88100da2122440c3bd0c9d21261df8626847706dc11d47d9833a1f6237cc8df0df1119e20184668fb321241df813504421f6243ec1a30fa9218601e809090930efc098484187760ef42314831880614b204cc3bb077e01bc02180988603094c12e872085cb0a7c18082e48feb115418181468fdb11dc0e5476780461d9a171c29f0602115c171477980861d8a3bbc33d024d1dd61b687ec80d706140c4806b032d1d4e20887528ee710442c5476d83f602840e744b986d212e203dc42d030901a603482c700f5180e18386028117023404580168ecf019c03e403380d601f2017c02f00660cba3b1c16b095a100c27c454186d2220a297c3730a5e04f60528322827704ec09e820081e70dc4417842901e50dfe437837f10e1142e08a8130872f21c443780a106ff00c40624359871a0e3c11c42cf906e0b3c0968113072e0aa417c42cf86b2039c17c82cf002d0d061b9852e858f00a4016832e85430dc42a0403b86fe0b1416383410a1600ec150475d84c2045411b43f187e20afa24fc3d3093d1b5e08888808483043c12087f480b7034402d42e1887e0b8236ac0d510f11b4e011807c8da3045c0e540e581ce0392367c36310c11b3621984c309c909361b880491201036e06d824d10611b261cf88a087fb06444208196856b121c242878a82bf0fcc0af42b3856a0acc1ae43fb87fa0fec1ae456f873a21822b6c0d501e5150620888d888d3122c33a445989461294372445186e212ec19f80f2888f00140c3441d83020f6a1abc36311b90c8e06a88b8824b04341d582430241033e1d0891c8197097c0db889c8193032c00380c880c70ffc0b540038006197202dc0ab10f1000e32b812500b613ec30983a50eea000c36b88c50d92018c42b86cc80c7084c27d86d70946097c46981b710be11fc1038861064612d40528287081610440f886cf0c7605b41ab40038cbe195c309877500b6049427d8131015a0e9419288c5076602b432b8879067e033c0698003083a1942001c6630caa150413e83a506260434262811d070e0bac010806305aa000a02dc1250eea184c0988469118a016a1dcc06f002d016e32b86cb094a1b2422c888309761b3c205863b0d9613ec13c86d7049e1b342678115046e06f41dc805b029e05da1dcc115099e08dc0d782390d9615bc2b68939019a04b41dc806f02ea015400b400388a2111c00143b9899e045411c812d00de0ee2234c8910ca5116610f863a824b1dd430981250cba116433083a5112615b4361848508d2215436b884b0d991076132841c88b311643b386d488b3224c2fc41258eea184c36986d1119a0494128876c824b1ddc085887d0eba2334446876301a2049412481b7046613f404484af126213543b984f9023211640c346d38cae0e943bc86d30daa235424288e70d921b3423486d704c6135447486cb036e21223bcc94111261de2424c931095e08cc42484f89283034405688788ecf22443b3493f850a0e6a478c4a711e110be1ad812c80e710bc039818690bf0d241a3825f10bd24f60878251025124ee08a80f68dfb215c37e493984b207fa49bc10904ba21b2469c1b701ee07d40f9809f11a524d625184b89267104c20a83da913f130c44f4931836e137e26a823688d3130425184df096a11a4175492f824604c2496c0d501e603d4052804903ea05d40d78161040124ae087825110d90d5e0bb82bf108e0d5a3bac92b0da20dac3ba492b86ca0d7c369492988b611641ed429b87da0a6a493c10b024d2496155835c891b127424680b3048a2012491c3e510660f3c24d492189aa13e23f6c4110fd9247e1d68873065e11fc14387ec923b042c08f4299805a0a621cac39d06be0a241924345872a13aa164c34506b2041a001c2c90005128614f84a09087129444c452983e2210c0fd42ff85fe14a248dc24d021e23da48cc2a30619245e01f8170922b0a1c23f886e912303544484913805a0a6a488c0e9095e09c41054395872a0b82487c07705c1242e01e805e864f128c485420988fe0c9a057c36b015e0822486c0f3067e12e2485c45105d5217625581bb08f90b8e17184d987020baa036c85d00d9107608a81b7116608dc11984d908392426260890789460baa482c1150259240e1e7849889df131427748e188ae13ca214c47f11c10b4621482f505a1240606a80f4914b128c45248ff81a223f6085812484130e7410440e581ca005a47dc8c709c523e61f8829a89431154173449d89420f1c24e48dd890a0e8c43048d7858a0b92440c0e50145141e283850a90d7114c279486986e2235c44848558756130c12184e28a63058c29847ed8fda12d241dc43308e114ae2958533050e11fc19a43f580660fd40af47ed86760aba299c411097914ae20888dc8a530b141714527836e) (ReplayFast.packedGroup 6 0x24a19cc339067a0ac226cc7630ef2039c096438386ea22f213ac25f04e9074e40a881903a6203a03cc06100f10ba62028924813f027c0624147895e13e2095c2e7028e0cec26c4129825604a419e838305d113ce3fe880303ba1fea1dbc48511cd0df624388e68147045c051403b86fa00ea1b6c36d123d09d609f827480d30c5c034431d86e22432093c25d08a60edc2798385024d0c6e18e831b0395054610f8150866f11fc19b452b844614aa3eac21502ed1f4e18c893e8fa30c2434947cf80a21d52051c1c1014512de0a284b680a7014c41f47cd887e13aa0e7c31d0636073a295c05d107d146e1dd88a684030da420883090a3614aa0b0c16104011f2e0a581968f93121425a47c784a2233216cc11b05b11f16184836d075e14aa23dc0a108f51f0e19788f910e1119e05b8466806b0ddc05f80348f8302c428347bf925213e23dec145028608ca3ddc495115111e612284788f730fb41f5886e8f6f121c47447b5875a0e6a233c11708cd02d604d80b4852b125c14a83348a37029422840b5816a146a3d9c21507511ec6163807c806b0a4c01382c7005e00d23d7c0a506ad1eb605280ce8a3b118449043a7877a12bc071892105de0d721c0c32f0a3a21c216bc3a709ca0e0416b44bd88220db425e833b11091e8e20887508f0f088c38a42a781c20a9a1f8c4b111e906a61bb805d0446052416481a903f614a41f8476d804e041a3acc4af04da24823aac0e3043a041a3a7c0e300ba087441f42cd859a22523a6c40b08fe12d225ec4bd122a0aba3a4c28705ad05762488870805700ac0ae41db9032076c40744b387920f5c24d446b87a20f5c259846a8e370f241e8841687f70fec20b41a182de06840bb42fb87a20a0c1ea828505f51c560a481fa86f31db40f941cd8142073202ac50d00aa05da154c2a906b90a9e15383de85b705dc499870e85b30b641bc82da8e1f05dc0b783ff10651be60a481968d9b028411b4591884e11022c7c3c507a612620b5c17102d605da273c47709cd0f1e1e383d30881161624385088a2b05fc28a420d89460974106453382fe08e21f9c531002d05761f9815c8a4b097412887a283ff129441781ff08fe06bc0fa416182c2129a28bc3bb05460f7a28ac163002d14360bb891700bd14261b4890c857b0afc48c82bc89cf0fcc24d44e1877a1354422823889bb0fac035416b807e05aa24fc3c5093d12de09f81f0894f0dc407a84bb0092102c0ba432d86e60cb2106c20d116d05460a881fa88f720b43f683c707a6110c2754479890e10cc118446f88de121c242878688df1e2424587a688d70a0c18c835c88cf06f4051c0dd0145013e2c78591002d01362c38585002d00060268001009d0cde25b8337097911960fd81f108ee073a0ccc1410331118e1d386cc821f043c3f9445f81aa232a1b3c3670a650a2610f82888873129c292443584da24c218ac3711201027618a809c8857084c42f426b84d624ea20fc47907a60f3c230847b09f110661b988c282f306bc117817903290d8e1b188d4872702cc1c94275836e05440a7827487bf0c5c42d42d1873601c416843a9895e226a1cec0e300ba0ed20d4c1a903f50e6608a83bf099e0ec41cd4393873a2472162c2c505c90e261c485b5090a16da1c8c3d1079210621c4c48b090e17a21bdc28107ae0f241ba832f10de030424d436f80ba0dba17dc45f05f50dbe140828306ee0afa093c33f024d01ae035819286ab0ef418c828306a712bc071835c868708fc086811e856f03a41074289829205da13ac20702c6059442c82c1046d09ce0a481f284b7128c44c425587520dbc1448247815a0c92118c4e106f6139a0c7c10b031d08361c2886c835b0dc446c41ab83f60fac0d4c1f108ee12620d2c3d5030d068e1288728833f079c11b409987260e444324091807e05a200ec01d04f2095200ec255003a01dc0cf8149043e0644420809100de02620cfc255033e0e441c98237036e068c13d87dc83470efc0d183bd077e1c6c12b87488347097412c870e833f06941df81a30f92189c044819e834b0ef40d2825d04a21d3a0d2c3bd077e1c6c1298710833f0eec1de83bf0e2a1d3437c875481330eec1df809910c205ba048c19f035202420cfc7cd034e1f820ccc169001e0f6a0c7c4c10fd5059e0b3820c8317130c46d4091835606943e480990fad00761dd83bd012208c41dd83bd08c6007209cc4a305c50076048819f03a206b400e8139031606640c785170a1a145428487e707be11bc3f187e70fbe07441dd83bd09fa136c123822700d6107c21a82d3061909561de8500833f02440c5819f0333064c0d183bb077a09543dc825b0f8e06643e2425b833a21f212ac7db033a1f320d1c3bb077e02520cfc091033e063c3df87ad07760ef41df87b90f66068c424419f81220eec42087af0fce11b423787e50fc60adc187409184aa02440c783bb077e06ac04a846b0f95024612a83bb077e067c0d281ab0faa1f1c021809084ab062c0c881a503561ecc04c87b083db136c27e41ad831607b43e883bb077a0efc04a84630f8606b43e9423b88720f6a048c067012107b60c5823b01321f0c0f681ab0fa507b61dd83bd03d908ee1dd83bf047602543e1423b83461f3a0f6c42d08cd062e0a4823b031607b41138255077a0eec3aa83bf0e3602243d8806f0132))) (q (ReplayFast.packedGroup 6 0x1342e441898312097427f82b9875e1f0a12ec18909fe06242ac85890ba2175425188c50b6209ac24785ba8313140c26a873306d20a1418c8399075e06242c685df118a16cc13585bf094a22442a084bb0af216841b785d683131354137811507aa0f440c4846107fd06762ec858b0b7a22442b941898ab20a1418c839901060b142e7830d033a04da094c08908ae0974094404d8aa6089c2ac800907ae005400983c9001e0b7c0c483030572165419386c90b2e16042c183bd009a12bc15d87d306aa013c24c8377090a1c6c3b9830f10550aee2ca86c90b06089c2c0804d042600241eb801507920aec24c80c703f605242bf42bb844e16542c086c90b0601342bf821302920024141813101d20f7c38d850c809b00241eb801500260f24007804d0afe087c0a4837908ca11fc24c80c1105e15aa15cc32709f6165a0c4c5590aa60b7c1b48009002a0e8419382b905760e444568189018e0b4c448851f08fe13ec2dc85af0b8a084c0fd81490b4d062616f85530ab2089c181832705720aec1ea83d10b3a1c6c27d845d0bba0a7c2088188872313ec2be42e787422302169c4fb0bd50aee15c82df0742154c00480150576031c16984c304861b2442a848509ca16ac2da8431024a01dc37c839085a70f5c1e48499074204341b4857b0bd222442e080ad0b86047c10985ad03f605241c842bb85be0ae415d85630486118c2d485788577158c1d6810d0986090c2f142b98ab20c9c15c82bb0be21f2442a87d70fb90aee15c82df0aa60c6414182bb05a61f5c173837706a6115448d812f0b3111562cd85c2872316941db85a285cf156416f830305720aec3eb871b061e0b9c20885db076e1762173c8250486158a15dc3c907aa0ae42208009002601f415d823f048616b42db86f90b490aee2b184630aad0ae62a984fb0ab20c9c2b4419d86ee0a0414182b9057601741c8418987aa004c0c4845505ce0674408459388fe215216fc5530ab20b7c27d83270bdd14b603b863285bf15642a985e10b2617b40f085e70b26090c1d584c309c60b7c23f852c8bc70eac140828502421ab427245e18b26178419385ef09f6012c2f645ad848616b22d4c3a1115a178c2d984c30486049427280770862168437c85a88b830e243ef459d86e60ebc1408009002a1f6c197459b876e17022ccc5990b3a1f5c1db859a8fbf147c45685b48fbb17ac24285f086df102c1b747db90de125406242df8756130c140828510aa1394242843105be179a3ebc3ad06f51f4e18c828306ea0d4a262c40b08220dbc2e74327898a0c9a0eec1d303ba075a3e4c5e50be2012c2cb42558b2e17ac12a85dc8f87133c39947bf8026003c3d9c09311651cce1df81150fa519261b486488d330dd434c472f847e04341d0811e831f09740c746b1875e21ba1b0c36108221f2220fc41f0395018e0b7806302ed123e12c88e081a7123c06946af8956070c10546ad8862243a34cc0c10665196e229890882bf00bc0af465988221c8a174c84f05d10c1632d83050cb11a2e1ba886e8cff1854243862281e703540794671826e04d406f89048cbb03941ae44cb843612bc10740d38996217201bc03701a603c2324c4850add161605585848c670e94056811c8c3f0dcc15d4607875e0e6a276c057020d11b60a4846c887f13b400b4345876210fc1a242e187620b82103c1450282081a2aec11509aa09bc11c455b87c61102299c1910cad14b6186828f061d13ce24584f28a1305140a1823c89e713cc399407180e2024a245c48709161cfa27cc8770f7d13ce242872e86a70ef41a9446981ea121423441e1890a21520edc4f303c2076a0eec1dd101507560ea81d283af20340eb88128983078440c446d851205c401fc03f0ec50df600b88590a6503de1d288d0812b0bdc04a40f58d3203dc33f80f5025e18cc447861e81eb1ab407a80f70cfe1b5430340f58c3e181c055865d06e203dc33f80d501ea01240d6840b0d3219c4144864881ef1a6413d84c10c0e03dc338861f0156032434c837d04be1ff412286af0cba133c356850b0472142423f845109e611b40c68800898303dc33884f90d5e187c35683ab0d320df4097863302160914243821b04be15742ad88b109821ac425787e9024208c40e0807708621974324819702960654298817f002d13e634c812f0c6613ec27c86b081ef1a641be80f7025e22fc31986b10a5a13e612e84f88a5b1abc1be88bf0d621a6409786330d5a097445240f78c0e0df434c825f0a5a12bc35884fd04d603dc49b86328a5b0df40db8699042623bc0984055802e102c02a437d8d5a14b4358869909f61abc1cf868b09860df413d861f021a090c473812511da139423f80a503ea10c403b868b02f21972296c8570d150df6356868b0ce2187c11f810d07420df4455860686fb14b4345867106fa1ac426288b10c3d0df634c861f09f60df4357452d8d5e14b409786988a5b1a2c319861f0d32237c27d86b08457130c121810d045513e634c84fb10f61ac2239c855014a06bc23f81f684231ecc108442f808e05a21ffc42f09f1009e01387c28423051c257883104210afe1ff852c836b11cc0da42a5854a0afa24dc3e509351c5e006801101251c461b484ba8e1b1c5c38687190d921c423bcc369082212d2025c24308c5006601b801900950cf601e805f000a) (q (ReplayFast.packedGroup 6 0x2e405141c983920f6a1eac89510e90f4624a87148793124441c43c388761eea075c47f01d50f0611986d104710eee38b8836808b011417b809285f30a4c199400985f20022148c29106650ec62c9828e841308240f94167830205fc1ed80170962059a047c493011d07c605e815303e10eae0a48273041308240f843a786ba10142174141828204fc0b7423b887a08ea12ac0bd04a908461388210873311341e0850e842303a410888b2856f12bc13882b6847b09bc08a823c8057064c015819482f310c40bc4393845611cc47643918e9a05da1c5c26f0ce10dbe19f88fd034e249a1b2c4a511090d3e255820a869b0174031434b82921be4019c03303250d2610d87e8805300a40cb430388fe07e2117c4310df107de128822a82f305e40fb419b8986090c115819b045d077e0ef8934842306dc26a82108257115c181812a866b034446681a711f90c9e06a84a5094d0c66128801e83b310c40bc401f821a08ac1d5885511da04940ec801e83a7065c0c887b90b2101c6022834b0736074c038430f8efe1e24121870080eb0e2c1c78074860306f4429415b888e056a129c3010a4a094c3a1430d862e181a0e2c3d90956005c0e2847c8603149439b42fd86ea057e1d783f502be1ac217dc3af06690bce07e802501890b8e1a7834d04150b7e1e18902858b12943bc41e384ce078a13fc3b10f99095e1b983f080a70384029403980720fdc2834173860e20ea09ec13d02e506160c38073030a04641cd415d875e057212ac22309d908d61d588fa83d709bc0f5409380de024a0eec3ad0a35072624b8870813708d412a8257013607240ee82c504fe090c08682e701e90b160f0878a83bb19cc1c681c90136095c121810d058a07741b98201840219aa162c2550bf50a7e12582510e5509fe36e83b70db5095612a809b0392095c1c684c909a204bc13f829f048612fc3398897019e02941238468853f0eac450427f871a09fc05288ec84ff091c24e827f0e6213cc473427f8486122c40280b30d921cf2136c35f11a909760b2820e84af135433382358136072412283ab097e238a0e4c4d5039218620e6c3690f6d072630a809b0d921882087c6c90d7903de0748267095e09ec105409b8992188c13f80f7025e09fc04d84d1099213541c687a907421e6c086823f1192072207bc27f099203dc04d810f0f5107263cd823f04b9043e26884c909aa12fc1c684f509ee09b4071821b0416073412388c50f5503de27b809b0992135407b8739047e1cec13f810f0e6a06c40e4422587ce0f9443741c98992135426881c910260894386410f89920da426a84d1071a12bc071821b0416073412388a30e7d03de13f809b09a2132426a838d053e13dc07b84af01c6086c10581af039a091c08788c50f3d043e25f823481ef134426484d5097e0e3407b823f0f26095c26484d5071a12fc268810b01ee08fc47b879281ef042c06780f7014a091c3cf810f0f2d0a7e264809b09aa1e6c11f827f09a20e341c987a70f5a091a13fc2c5053e09fc04d84c909aa0e84055887901a222b439c42c5853e09fc26484d50f421f1c3a0429f84fe026c264829f0f5209fc264809b053e13543d08269047e02ac26884f506461e64074827b041607343fe429f899213541d088ad0d1d09fe264860a846b094411a426d8f421d043cc823f021d097612387a7016612742378804816b0e84456409b899219d200fc09b003e02d40da42558992140a123c375070107761d584bf071a047c21484e283af064433041a38602068c3b841d5842e041a0aac1fb09d206aa048c16d0121028601280a0811f05540f9400f801e004c04741d387760d2c179839a818f031c0eb81d2818f07540ee40a18142031a0ffc39f09c907ae08a84de83cb0d7c12e41e381c6132a0cec365048d066623a849a83130bec004403b84fe00ea0b9c0d503fd04e6103884c826709b41d341038232138202fc171020605ca004c05f001213f2026c22107aa0f5c00983d10792097c29380cb036e0dec1198499033206dc1398186801314e42af8369009a002402f81330a8e23142b180f50f6e1f4c2a54133917e0da414085630a96129429f81290ef212d41b78554825311fc242869901e903360a48528801324bc004405f819a017c2e940cd80be01340048123026614042c480cd0b7612942cf84c50e21033645f87d30b6223142e8405f89f600242ac81290ad1013e14f82fd11ad00262af853b031204bc026804f0ab20a1418c8013001e09840048093116624140ce835b027207ac1cc84fb0bca095402f40098026003c3d982b904c2045402783bf0ab20a04009800f012624141a482d3058a0024399886f065e1354066805f8ae61164171857c80130a0400a889d001207940f183328013003c004805f00c614fa162c2c5071a22740cf81e906650b1643781ef065d07ae1ea83d10a3a13f2027c53703d611fc02682810f7e013c1b98333014a0da42b6854a809f1564181804d0a6e07ac00480150026003c162804f06d21efc1408285063212142c385950ada0e64190827b061a206a162c04d0f7e14dc07a88910a9507ae02682c50f7e0b7a066c0a503d608dc26a846b019a21e216fc82f0a950b4e1408009002a03142598332858b1efc2b882bb894a12e212ec0ad0add06260c4853a809b01342a741898312) (ReplayFast.packedGroup 6 0xa4c275800d00220444038843b0845054615c83af08760f241ed408d808613f4074826500060efc1d085450cee151c251863d04f609740a88115099e22cc20e82370472020c0e0812b08a619bc175808d070a05ec0c6811d00ee194421d87ca831b133c11c80a5015a03d4186818d04ea01ca0dac667009602c433680f507620eb4100419b8f7a03d4064849d03ca076c1c481b482f31a3c05a867482a3199c42b867682770c5c0ee40558776107a021c0430006015427d860b0bf607342fe404382a20454130800300aa026c28484fb077e03a43ac84af116603dc0e0827b1096157415b817f008a010c049883105ea182c2fd8537048a09b400b848701ea052c11a83170652130202ac15104c20454001819b099e08dc09d80550dc21b94462836908b203d41d788e908fe0e5c1b985410dd5015602a813b8c1a04ec0a88261033604542678237038222cc11c87bd0006231407a83bf061a0ebc18b83690a6e01bc041803d08a604ac302808d0a360bb417a80170c06209c0ef81791012180401882f30c3d066e306860b116a066a0dac14d04e9066e00186df0cb61b820a8c1510bfd064e143877482a3064c09d84fb02a1064e0da85fe82f3128c2a041518d92182a059c0b30e5d04ee2fd8003800604da092c513053502ee0dd834e812f053c0fd40238aba06040f581bf126605240fd80cd092e025c1ea401b8486049426184e500ee08ba001c19b04060dac00182690036087c0a48023017608f42a4854b0cf2157426a81eb01ce060416d81bf0092102c499867d06120ce415880f10676029425a847f03f502ee1348149043e13ec25780e90422081c105853104ba153c34781b90376224c05380f5092e054406180bb02f6044c03381908047052410f84fb004604ec11e86828277090c0bc4023821a089c1348149043e13ec25780e9040e0adc1058531004609740dc81bb0ac6029c1e2806b07c60fac0bb8151014a009441e817b00ee075a053c3db007321dc0a3842d0842064a00dc0030406066c134801b007219043de855d03d606040bf81bd0c7e2244191882f054214fc07a80a508fe191418b828305220dcc44a843e80730844320401b8006080c0cd84fb021a076431f80d5062a1294191882f035a006c09d864d0a7a029c20782430986120401c41d984d213ec25780e90426082c326810d0742049412184c300ee0764272423d86d61294417847f0479066e101800304d213ec31d821f03361954108811509aa136419386528337066c3298249849604f20cdc4af01d2082c0d78661021a066a101c0030bf209a412482af0bee087c0a485370a6a17fc2fe8369022a157426a81eb01ce12940c0817f05b606fc499840b096a11fc0fd802504050abe27d85f7043e052430585fd04960e4a124c0030bf213ec1088213056e182c2ff85f70292008a11ec1ad081624b2013c375004d002600482ce831b12440c6422d910e0bf20b3c2dd05e1050e0a18166838b0efc168407187ae071201ec35100e1008e12188ed11ca0294181400389fa00f400180230d0a0a8419188910459008e001826b04ca03a4011823d021a1a4211ec213040e034c2b4823d0c9d08b6052822d0d45008e331800386d6114c42b84390946241c43584bf04920abc17d821f0006152c33c8549022a008a001c3bf0cf2045411c8073061a000a17dc4390c7d0abe251886b0492114c483885704d6034c10980e9040e0abc12e82fb0a9e12fc1c283c3087603d429686f885f7215c32a42af90ae190211ec14904ba10ec37c806b00ee0f1431983e701e908b642880f4807b00f43068055887217f201ec4fd0c1a09ac45785fe8047039c11b8239037a05fc0118025002e00f407240238292087c1e8871502aa11fc0cb84b500460152073c2610292018c0d080e7120908ae1848688836b215c306405986ee01620c6c29705f50366208835f124e1ddc19f82af06421de2032c25100c902c605688ec80cb043426183b3019e239400f839b016202a4493822d045601940da80d9119d05f60a28143047a171a0bdc1430772044a0bcc4c3021a0e84476812510aa1394052807708fe05e201cc24b02fa08b40bd81ad062a00e40c6439b86260e8c1c342178182085a17cc47f090a0fdc07a42958ef21a22148c37305f10a1648d831885070dcc1484217875a0a5202cc21701c602f402c8106804f03f40134203921603920c6c4a50405056e183869482b3109c0c683ef02b5002614182850011055e0ac8157078a111a082c10501f60d72194c329073504b61df865c81cb0394096432986520d72049c0430125115618383090d410bc61f68912818b0bc426b409f818a027c366444d88fe110e05283308847108c221442f81ea2314339427984f609e440b442988220db213ac2c104e9107625581c311dd0ffe24380ab0469091e1ba80e3048e21c4255847704150976258825c875706dc1d5407f816e06e436b406980fe0eb4034429b8536065a1fbc3ad07050726269838d0fa60dd406081c882fb131c0be822c87eb21cc28943f186e60e5a159c2b3082d0a9621b843b12660a921f3c4cd078509d620e8238842b085413a434984ce0d2211ec4d504790e960f484e6833b0e940ce42db843e11b20a0c14105b5075607181d487cb02941a142d1822a135445982d10eb102e611284168147)))) (q (q (ReplayFast.packedGroup 6 0x6ac11d855b01fa0a22030c349035e07dc3264059800613ec07a8001076e18da010c00301ea016427d8021076e182a010c10d06260e841d981e5119a0b9c47f8633033a08a401083e1070e0b5403c85110a4200dc1464059800603d400085f5016213ec31b400380060164348401982160d7c05681e501a223fc319819d0646006201bc41110d1006624180f1006e018400c80210a1e146428281b3013901660938003009f0004317400381ea000c01388df016619da013c001118a18aa001c0f500de000c46f891b0d0a01c4027805900fe237c1af83a1127a09440428089010e020c49386ab067e035c18584b50d4e1224183802680ff102c327805d0511009e35385670aca12d4241802708e210c41a5864e804f113c2258026809f237c351830911be0edc35b810d06be0e8449e82510112036402786ab0fb20c9435382cb00ee0a1c17040718006237c331406f8006237c495860c804f009c283828b0649013e06c83948007000442b8638800301c400180df00fe1354021838b022a00040be83bf0aa601bc18b8375009e140c20c830d01021a5c16688f28103135408a83bf061a0b0c04187f4809f000c037837500e201fc021838b0106135408a800102fa0efc34987d1009e1a5c09d8695011619a423c80810d39022e2a980df08ce022c12a8642809f0c5c172804f05861ed434a406f80e2000c06f807f008613541c5826f022a01bc45f86430446025c295805d033e068204bc00300e201fc021806f117e190c11184670aa60e2c041800102fa1a4c3e8811108fe128434b808b011b02f404b407f8002010c343402781521f02000c043021a009c00083a106d2000c046823f114219ec34e807f11d10006000806f808603d44628668804f009c000804300060e84077806f0e9d023602180010cd101be05283430cd1009e000804300061f44013806f011a03d41ba80ab014a020408683a1018a047a055c08d01ea009c03780430f8a140a046c02700de010c00088c506ca1df2037c3a106d2010c00080030f0a1e5445088c511d21e9407a847f08860d0a013c06f0742010c3e880010006037c10e86691142231407a808d08220f9401383af0d390236021869281030ebc25e402786ea009a037c0430002140c3e8800300de03d41ba83af097a0202013c10706da009a040c0430ea101fe226811e80df010c46287448003000c03f8377055a0da408682270086037c07683bf074201bc44380f5016e029405e80ef04460174278865708fe120c244814904e602ac08e8325035e01dc13e8287068a056c2a982bd082a104c0698379039e023425488f305660d74040829d0aa21a5434b800105fe11241cc40d38292034c152803281df010c32140b7800601fc02180df0a56190a03fc00301ee030407a80a5008613c423f80ff0d260e5403f80b7099203bc13f869481df010c32b40b78086023203fc0f7014a000c06080f5008613c423f80ef044602ac05b80bd01be01c413884af122214c40f3855300fe05ec08980670a6503fe07b8003018203d402181e10d3903be07b8003018203d4021806f0a0213243d1841b014a1f44278847f01de0c4407f881c80ff088c13884af00fe0fca07bc043023603dc23f81118d260b1433d40f78006044407b411b800601bc03880f7044612dc02180df04e2034c488825d0236124c0f482710aa6029c32b411b8006044602187870cad03de02187d100e2000c20d87a30a06221c26480f5066e03bc1888807104a20ac190811b10520a643fb40ef84fe195a062c227047e0c3a055c145027e07ca019c033032d023634f824f0cf501c6021850080df010c2814049828a0f2c09f83d9093207ca022c3cf05be0de2021c12f000500ee33383b70ce9000e09b8043007601bc27d836b08be000c2c286828007010c01d80ab000601bc04d807104d2045428484fb077e03a43ac84af116603dc13d81c30aba212c15b80451062100c3f7819b018a04ec18b83df038a0d7422a832b0ffd00ee001806f0086023427d83a10cea1994417831508d201244178481035a0f7420584a501aa150c1b582a1081a19ac29783730cda0af4219830700761d22046c071022a000c03784fb0136010c0748759095e111413d82b70aba1fbc33a889301ea04ec28b866d0cd610440b94071800601bc27d804300e216140bc40718086000c03784fb00e101ce1a384a9070101c60da867480df010c1b5807308be02ac0388261022a13f4267823700de000c07783af011902d613d8176811b0c74228841108fe0fc433e407380de000c33b84390cc901c6037804306d601c405a845f0cf101c6001806f0cee1994445866680df010c27e807104ca04542678237038608e43de808d01d20efc037821904ba01cc0c0815101dd01ce2678073061a03ba037c4fd00e20234037864f04ca045426782390302010c11b81c311661ef407483bf015e03d41d7830d02a200f425883df083612c4041812b02760bb417a845508120814229881e80df13f40388265022a133c11c88b300de023400183bf022104ae0958646822301cc0c38157061a127c064827b03b501c6021808d09fa000c05580b500e103be05780f480e303a413283bf0a9e1534348825b09460c7422880f5110a03bc23f840b0c820c5c1d786890092086412e828f06e6106415e84cd06fe) (q (ReplayFast.packedGroup 6 0x9743f48539040e12bc29883a900fa070c0e08615002e015c0a581770072029c02983e30052076a018c4fd0092188430b827b094a04bc2f985410c3a01e430c8249006101e630b86210a7209a401b827b022a135426c81cd106a1854041841305b50126024862500f210e437840798092148c31240498092183c30b891b0c31011607a83a3029209ec07a8045090a05ac04080cc809304c401b84d500fa098c13d86210c2e0da425281cd0c2a0b6c0a48049081612d417c8079025100de0438611006e192a043c0870e8e1bec3ab8001111e1c62043c0870c2203b409880430c95021e3088087025e010c36340878c4e192c31f81cd003a18f2027c673009e1aca042c085025e1ae435d810f0d7d021637a86f70dde1b24379408384c21ef41608275037e1d72040c0a50d9d01fe1ba831700e500c6018861480fb098c26a800480f71e8406d87988067035445d40318c4618843648618805b1c2438281cd0dfd004e34686b30ce618d412086808023133c13f83af0d160cc441c816700620492005c0f501921232002c013001600140088070800f00cc003802c80df0c1c037404f848a0ffa019c7b103a5001e1d6889d06b21fb40bf800700fa00cc1f5804e805b0dd41d6889d005a0ccc05f882d078e00ca016c079052e00b4027407980fa00cc1f6804e806f000c03c8036801f003c0c4407986ea0c5c27e807381c60ef425783a703c5017e3de8347095a12a403982d3071e09d2029c3a508ee0502025c46701820dd41c1869903f607d41c6828102a6012c0298070803b00dc001801f003a13f431d80598082135413183bd0442030425b8375062e016424b807900ae014407d805d0ec60fec02f83a5113a08dc1bd885880f3016426a83bd062e0ed41ad80e11242018c1d28233113a10b40c2405989aa03041ba869903f621cc04682810a26014c02e876300b205d200ec003006e13f4020801f09aa098c00e822101820dd418b8079004e1e1c0a482db0e1e125c07d83fa80f3223c00180410c7d01c63de837c80cb0fe4490405986021ef400b8859046e08e40df81831265013e0c8819703021102025c1e707ea0cca01dc1830471007e00d80010c6e00ec00f801b12361a0a01dc01b000218dc00183170036007c43f804b06ea013c071803b0d6e12bc133809b06a6051c14e84450d4a0bfc33a823f0d52145c177825108aa208a027c04b003e21fc00d800300821ada025c01f003624ac305401f8d1e006e00d804f0986090c00f803b00021b240ff84330e59006e027801f0076012c00083a10e4a006c389404f809e007e03880ed00ca0164001831f000201e4364891b053e007a03cc00301da0c7c0fe831880e3019402c803b0d9201c449586d880e3012c032c0590076019403c8781039a1e3a032c07100b200ec032807988f2199a032c00306ea042c1d08781048a121c45a8121019e08c43ce8077014a1d2c218876b03c61d540b6819680b301e402c80ed00060c7c142405980b201e4110800301821954320867902921e1c252846508fe0374295829480b301e407681d1000607f402080590486062c2b3856500c9016600180790082063c348404181820dd40ea80e304420c5c1de87d3095e099c0f18041017610140b48091073a07ec24b805880f300ec03880790f8e012c48d86e280f301c4025803b00e21f1c0fe824303a215dc2ba806480e30cd42ff4039878a0f3401c406f814a0ccc14382d905ad01661de8221096e099c257835303c60754020840709f20aaa01dc03b0d1e0da402c803b006e000c1d6806f0cce09143db88b5019e19e434880a50436099c123406f86ea0eb417c80c106820cbc344822b03250186184842880b3013c01dc003006e0dd41d0805911be00ec48d83ad0d6e158434182670436018433a83e5048d01860f18375062e0d4c20380e304360d2413383bd0fae0eb410b8383017607241d280a700d2051c03d81d680b3000431b8003006e0dd401dc24311da03ac472402784420524029834c804323c439440198b1e126442384dc800703d446280f50006006401384fb024e19da00cc00301ea11a43f880f5000611a41af801911d2199200cc0f50006006433a80370c92029431e874f0cd60dbc1b04019800218ac1368636800703d402c810b000600ec0108019111e098c001803b01ea008402c810b003213ec26a803704421a0c32480a50ca618fc06682da80b303d4001803b004200dc000863909f6000431684a50c6e12143bc863106ae029431381a90c51008601b835f074222fc010403b800603d4093803a804308840db825f0856149c04c80cb10ce038c01082e30412101427e8159012220e40f781d4807700041d0803b087218b2024c14f00ae0e44046403b86be00843134037800204c2010c213036e082412f88670756085400981a480332234342400381ea008400c800309f600dc1368666806f23143c14019800613ec010801901ea1a3c32480a50442195401b81490f0e05542c7806a806f00843204019800613ec01d80f50042074400c88930bfd00662e585cd0dd200dc00c403b81ea008400080030d8a02b432484fb0e71008600184fb01ea0084059803a8043000c27d805901ea246c01083b70d050086001802100b20884024826703c60d240d781bb03ee158c330806102ca052405383c500d6) (ReplayFast.packedGroup 6 0x40a004c4db003e028c133814703c60c5c1ba8353008e086c10384af00820ef4071800505d210940998073007e046409d83050ca2091441181a70ff1001e05f876c800b002c0028009000e13ec35a800d10ae1a32006c00709f61ad413d826508a6188410380e9077e133c459811504d6107411c86730302231407a83af02a200f4258825d041e0f7c15f84030ea62082004c00b000a010c003812f024613ec012800d0946002442b86188013010c003827b04ca081c07483bf099e0454135841d047218540c080af0a8203d430e831704ae0542002c019000a04c400480110946001c27d825310d50046002813100320054004c00709f6004409380088023000c00388870c721a4433b8251047e09e2002c00b00320044003813109f6003c00281270c69001600280068023006400581310022005600384fb0d69004600384fb001e001600180a306ea0ebc13d825f002a038c35784cf000a1ef400884e90922008c0388139079a060413a8195005601dc3e780a5021220f2011c02f058e065a008c0a3075e038c35784cf000a004441c8419006a10dc09c40198032049c3074019800e13ec312401581c61abc0db886708ce023c0f881428017002c00c861700021a02006c0150d69002e011800b001a09ec01386b50c4209641b8813d08be19ca013c4390029008e01181310016182402184390d8100962fa8609008617ca011c12f0033001c27d800d0c5a10e431c400d800e13ec00640158c72004e0218624801b0034091888f006100360938684801713ec00340098c72215c317400780160024006801f0bda001c0098014801b0034003c00b001200dc0038015003209ec233825f036e219c02682070a4e07c428a40158016002400a8019803e1aca00ac00d002a04bc0058009003e1e643d0891b0e8100560038009006e002c27e802700061aca009c007006e13f40128130801b001c01181308013002c3114007800e002c359801f0c45001e003813100161acc0008622800f13f4003825f006e09ec103800b095e1fa403e8531038200fc359800b0006188a003c00709fa0054006800b006e09ec00480130e161e6401986ec8027004c091801f005a1c1c04281b1094a03540b0400981360c5c01b827b04c601f4098850b0f7a1d742ae805509b20604004400789fa001c0064013802601ec3a04007800e0062009c01f002500560058703002a1e3200cc00b025e004c00a874100f61e32009c7070e061bdc06d8708800f00dc13d826300fa001a006c00b01ea0034462870710861c2a006c70300061e32005c029006e002c024801f0026003427e855f00490036009800b006e09ec09780290092007c0a4801911da029400640198052012400c40138052012401b800b0026007c129814904f60e4c00cc01f0d19004e02480370016052413d801304ce081c09881e30082038c3f48165017600643c3810101fa0d5414480a700720f8c0354013802604c2006c1fb08ca11fc006885500c61e4412686e6802700a4024801f001600dc00980c10089004e3c3847f002501260058049004713f413087bd025e045401b814904f6157403e84d503d610d416d80e7030206fc26c805300960eb409d8733004624cc061833d01c9012e05080cc809313f4005803704c6135409888bf004e03d413d82db0f5e0332013c8bf09aa098c13d831706ea030402582db004e125c024400b89fa00a4005801f0ce6121c009c8550d19002e0058029006e09ec03e804f00ae04bc0094057809e099c10384af0a6204c43f481c1007e03d41b18672807f0c5c01f404f84ce081c25785310006000418b8131014600fe3e98375002e0d4c02b80bf0591002e27e8029002a002c009c04f0c11002e0148015001604bc009400b8052005404d803704f6098c03e87bd007e04c4285875d0aba0c6c02a818109b2002c004c13b00a605340a5809f00be248422d805d07d20c44485800880bb0dcc15182d30259014e0b8816f0ab61b4c0cb400b81ea002c15a88630db900fe01b827b04c601f40148015000e10ba00ac03704f6007c001800104c601f4098800786ea1ef418b809b077a001c0a6814b007e012400a838f022e0dec038805101c205d4023805306b900fe1ba831700ba00fc209801480bb1ef41de838f022e0dec03882a700a712a444a81810781005611b8015047206043de83bd112a24840298403080204140ba4053847208dc3de827509ae071c03880e1055101261de83fb082e0d6c032403f846e00fc00ac01507ae072a01fc239030208dc3de83bd07b622540e382a700e1001e1ba809b077a001c1d6804900a605c401f817680a70dd418b8923044a0fec07c887080930174147817700c6066415340318c1e185c0368624805300a427e402584ce09ec07480bb0292097415b8207095e14c401c80a700d610f41f583e303f21f5401281130ece0ff2014c03104ce00dc13d802901d2097448882b7040e12bc29885390c42012430c8053029202ec0dc8039014e01ac1f583e303f21f5401280170226019c1fe40538c421b2430a404984f612bc09785f3056e03a41de88b304221d642ae809305ee185433f80af01ea0f7c1b3861c805304c4310839f006e00c4133827b01c61fa401486190092010405d80f50032192405287868093185433f889e8053099c01b827b01c6))) (q (ReplayFast.packedGroup 4 0x24006400f801e184c0008015002e198400986c3105e1b540d6847f014a195c00180010cb20d041b98725086601ba00bc657000600041d7888f0d8606b407983730cb10056309800f0002195c00586cb0e3e004c27d820d0ed1004e00e8656801f002c3098657001e1d9400080030e3e221c00e401189f6195a007c00f0c26195c1138011025e246c3934011803e221c001400f8c26195c0078661110e000c27d877b0cae000c09788eb0e4d003e309800f01ea004c008863a8027136c32b801b0edd0046309865709b604bc02c80110e4e23ac3bd401189b6195c00e8020801f184c32b831f000604bc006c88f0e4d002e32b80070cbd002630980010cbd001e002800909f6198c0058009000a13ec00381a309de1952005c007000a010c37e800909f6004a004c0090015001e004800709f6002e0028660800f002c00081310006000427e821b01c60ebc0038005045a133c12f86af040e028c1ba863b04ba003c00680fd00a2057442c801700760f6a006c25f040e02d40b780b91266058c42c803b002d001e1ba800680130024001800a80130024021800b800a184a004c13106ea00140f683bd0082026c034861304ce051c0f184af06ea038c18b84db003e002447987ef00fe028c0f1831706ea0d4c023821b04ce081c01f809500ea) (q (ReplayFast.packedGroup 2 0x4439488890e42133c15d847f09d615043918373065a0a3c0af887107a6109c23d83c104ee031a006c6130cae001c000871f039a1982005c6130cae001c001800900161d6c02d86cb06ea003433088b1048a231c05284790ec20d04030875e801b195c27d81270ed1002e44786128013002c309800f0eca) (ReplayFast.packedGroup 1 0xa000c0004005800604d2000c69b0002186a001c0050cbe002430986570002000c003800b0e3e1c74252800d075e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14218 : (runProg 6 (evenMask 217) (s14218,get4 s14218 0) p14218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h16 h23 h24 h28 h56 h60 h64 h72 h78 h80 h87 h94 h112 h120 h124 h128 h176
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u176 := posOk (f:=f) (i:=176) ((endpointIff z 47 (by decide)).mpr h176)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u22 := (R u56 (R u24 (R u23 Z1205 23) 24) 56)
  have u20 := (R u56 (R u24 (R u23 Z1208 23) 24) 56)
  have u32 := (R u56 (R u24 (R u23 Z1210 23) 24) 56)
  have u8 := (R u56 (R u24 (R u23 Z1211 23) 24) 56)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u206 := (R u176 Z3758 176)
  have u208 := (R u176 Z3759 176)
  have u210 := (R u176 Z3760 176)
  have u213 := (R u176 Z3762 176)
  have u214 := (R u213 Z3763 213)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3885 u214 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3654 u209 209)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have good : Claims4 f s14218 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7253 u28 28),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1384 u28 28) u155 155),(R u113 Z2613 113),(R (R Z4742 u8 8) u72 72)⟩,⟨(R (R Z299 u72 72) u78 78),(R u113 (R u65 Z1714 65) 113),(R u60 Z2947 60),(R (R (R Z4844 u8 8) u72 72) u112 112)⟩,⟨(R u80 Z604 80),Z2054,(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128),(R (R Z5117 u32 32) u78 78)⟩,⟨Z1077,(R u45 Z2309 45),(R (R Z4132 u22 22) u78 78),Z5600⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7760 u28 28),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1451,(R u113 Z2708 113),(R (R (R (R Z4763 u8 8) u72 72) u78 78) u112 112)⟩,⟨(R u65 Z440 65),Z1807,(R Z2998 u124 124),(R (R Z4868 u8 8) u72 72)⟩,⟨(R (R Z695 u16 16) u142 142),Z2175,Z3635,(R Z5211 u22 22)⟩,⟨(R u24 (R u23 Z1153 23) 24),(R u45 Z2333 45),(R Z4284 u20 20),(R Z5745 u112 112)⟩⟩,⟨⟨(R u65 Z118 65),Z1526,(R Z2781 u120 120),(R (R (R Z4788 u8 8) u20 20) u72 72)⟩,⟨Z501,Z1889,(R u45 Z3108 45),(R Z4920 u78 78)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R u43 Z2225 43) u171 171),(R (R (R Z3989 u8 8) u22 22) u72 72),(R Z5305 u112 112)⟩,⟨Z1292,(R u49 Z2505 49),Z4492,Z6096⟩⟩,⟨⟨(R u1 Z195 1),Z1601,(R (R Z2836 u87 87) u120 120),(R (R (R Z4811 u8 8) u22 22) u72 72)⟩,⟨(R u107 Z547 107),Z1994,(R (R Z3180 u64 64) u190 190),Z4990⟩,⟨Z936,(R u43 Z2244 43),(R (R Z4042 u8 8) u72 72),(R Z5446 u22 22)⟩,⟨Z1327,(R u49 Z2530 49),(R Z4632 u112 112),Z6620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7280,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1408,Z2626,(R (R (R Z4746 u8 8) u72 72) u112 112)⟩,⟨(R u23 Z320 23),Z1742,(R u60 Z2960 60),(R (R Z4850 u8 8) u72 72)⟩,⟨Z618,(R u56 Z2066 56),Z3326,(R Z5146 u78 78)⟩,⟨(R Z1094 u87 87),(R u109 Z2313 109),(R (R Z4152 u32 32) u78 78),(R Z5615 u32 32)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7818,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1470,(R u113 Z2718 113),(R (R (R Z4769 u8 8) u22 22) u72 72)⟩,⟨Z466,(R u107 Z1828 107),(R u107 Z3037 107),(R (R Z4887 u8 8) u72 72)⟩,⟨(R (R Z748 u16 16) u143 143),Z2193,Z3765,(R Z5221 u22 22)⟩,⟨(R u24 (R u23 Z1157 23) 24),(R u45 Z2338 45),(R Z4340 u22 22),(R (R Z5781 u32 32) u112 112)⟩⟩,⟨⟨Z141,Z1572,(R u56 Z2790 56),(R (R (R Z4793 u8 8) u20 20) u72 72)⟩,⟨(R Z508 u78 78),Z1913,(R u109 Z3134 109),(R Z4953 u22 22)⟩,⟨Z920,(R u107 Z2230 107),(R (R Z4002 u8 8) u72 72),(R Z5362 u20 20)⟩,⟨Z1302,(R u113 Z2509 113),(R Z4516 u32 32),Z6140⟩⟩,⟨⟨(R u65 Z225 65),Z1608,(R u56 Z2841 56),(R (R (R Z4828 u8 8) u32 32) u72 72)⟩,⟨(R u107 Z557 107),(R Z2021 u167 167),(R u128 Z3195 128),Z5010⟩,⟨(R Z985 u87 87),(R u60 (R u43 Z2248 43) 60),(R (R Z4048 u8 8) u72 72),(R Z5453 u22 22)⟩,⟨Z1342,(R u113 Z2552 113),Z4688,Z6742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7624,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1412,(R u60 (R u56 Z2645 56) 60),(R (R (R (R Z4752 u8 8) u20 20) u72 72) u78 78)⟩,⟨(R Z348 u72 72),Z1771,Z2989,(R (R Z4858 u8 8) u72 72)⟩,⟨(R u109 Z657 109),(R (R (R Z2101 u72 72) u112 112) u120 120),Z3375,(R Z5197 u20 20)⟩,⟨(R (R Z1142 u88 88) u94 94),(R u109 Z2320 109),(R Z4168 u78 78),(R Z5658 u112 112)⟩⟩,⟨⟨(R u65 Z70 65),Z1503,Z2734,(R (R Z4775 u8 8) u72 72)⟩,⟨Z477,(R Z1862 u164 164),(R u107 Z3045 107),(R (R Z4893 u8 8) u72 72)⟩,⟨(R (R u80 (R (R Z825 u72 72) u78 78) 80) u112 112),Z2204,Z3854,(R Z5242 u112 112)⟩,⟨Z1255,(R u109 Z2363 109),(R Z4432 u32 32),Z6032⟩⟩,⟨⟨Z175,(R u23 Z1586 23),(R u56 Z2795 56),(R (R (R Z4800 u8 8) u22 22) u72 72)⟩,⟨(R u43 Z519 43),Z1939,(R u109 Z3143 109),(R Z4960 u22 22)⟩,⟨Z924,(R u107 Z2235 107),(R (R (R Z4009 u8 8) u32 32) u72 72),(R (R Z5373 u20 20) u32 32)⟩,⟨Z1307,(R u113 Z2513 113),(R Z4568 u32 32),Z6300⟩⟩,⟨⟨(R u65 Z233 65),Z1617,(R (R (R u56 Z2861 56) u64 64) u184 184),(R (R Z4832 u8 8) u72 72)⟩,⟨(R (R Z587 u16 16) u140 140),Z2032,(R (R Z3235 u64 64) u191 191),(R Z5061 u78 78)⟩,⟨(R Z1037 u88 88),(R u60 (R u43 Z2252 43) 60),Z4076,(R Z5463 u22 22)⟩,⟨(R Z1354 u94 94),(R u113 Z2556 113),Z4732,(R Z6842 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7739 u28 28) u94 94),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1444,(R (R Z2676 u120 120) u124 124),(R (R (R Z4757 u8 8) u72 72) u78 78)⟩,⟨(R Z352 u87 87),Z1779,(R Z2993 u124 124),(R (R (R Z4862 u8 8) u32 32) u72 72)⟩,⟨(R u109 Z664 109),(R u109 (R u107 Z2139 107) 109),Z3553,(R Z5206 u20 20)⟩,⟨(R u24 (R u23 Z1149 23) 24),(R u109 Z2327 109),Z4224,(R Z5700 u112 112)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1516 u94 94),Z2770,(R (R Z4783 u8 8) u72 72)⟩,⟨Z489,Z1884,(R (R (R u60 (R Z3075 u28 28) 60) u64 64) u188 188),(R Z4908 u78 78)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u43 Z2214 43),(R (R (R Z3980 u8 8) u72 72) u78 78),Z5266⟩,⟨Z1283,(R u45 (R u43 Z2395 43) 45),Z4468,Z6070⟩⟩,⟨⟨Z182,(R u23 Z1590 23),Z2827,(R (R (R Z4804 u8 8) u22 22) u72 72)⟩,⟨(R u43 Z530 43),(R Z1966 u166 166),(R u109 Z3151 109),Z4983⟩,⟨Z931,(R u107 Z2239 107),(R (R Z4024 u8 8) u72 72),(R Z5417 u20 20)⟩,⟨Z1317,(R u113 Z2519 113),Z4600,(R Z6412 u28 28)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R u128 (R u80 Z1661 80) 128),(R u113 Z2934 113),(R (R Z4838 u8 8) u72 72)⟩,⟨(R u80 Z592 80),Z2044,Z3263,(R (R Z5081 u20 20) u78 78)⟩,⟨Z1042,(R u45 Z2299 45),Z4092,(R (R Z5501 u22 22) u112 112)⟩,⟨(R Z1358 u94 94),(R u113 Z2602 113),(R (R (R Z4736 u8 8) u22 22) u72 72),(R Z7139 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z7255 u28 28),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R Z1385 u28 28) u155 155),(R u113 Z2614 113),(R (R Z4743 u8 8) u72 72)⟩,⟨Z300,(R u113 (R u65 Z1720 65) 113),(R u60 Z2949 60),(R (R Z4847 u8 8) u72 72)⟩,⟨(R u80 Z608 80),(R u56 Z2057 56),(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128),(R Z5125 u78 78)⟩,⟨Z1088,(R u45 Z2310 45),(R Z4140 u78 78),Z5606⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7770 u94 94),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1453,(R u113 Z2712 113),(R (R (R Z4766 u8 8) u72 72) u78 78)⟩,⟨Z455,(R u107 Z1815 107),(R u60 (R u43 Z3005 43) 60),(R (R Z4875 u8 8) u72 72)⟩,⟨Z724,(R Z2176 u170 170),Z3649,(R Z5213 u22 22)⟩,⟨(R u24 (R u23 Z1154 23) 24),(R u45 Z2335 45),(R Z4292 u20 20),(R Z5746 u112 112)⟩⟩,⟨⟨(R u65 Z126 65),Z1529,(R Z2783 u120 120),(R (R (R (R Z4789 u8 8) u20 20) u32 32) u72 72)⟩,⟨Z505,Z1890,(R u45 Z3115 45),(R Z4922 u22 22)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u107 Z2227 107),(R (R Z3997 u8 8) u72 72),(R Z5306 u112 112)⟩,⟨Z1293,(R u113 Z2506 113),Z4508,Z6112⟩⟩,⟨⟨(R u1 Z201 1),Z1602,(R (R Z2837 u87 87) u120 120),(R (R (R Z4812 u8 8) u22 22) u72 72)⟩,⟨(R u107 Z548 107),(R Z2017 u167 167),(R (R Z3181 u64 64) u190 190),Z4994⟩,⟨Z970,(R u60 (R u43 Z2245 43) 60),(R (R Z4044 u8 8) u72 72),(R Z5448 u22 22)⟩,⟨Z1336,(R u113 Z2549 113),Z4644,Z6664⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7434 u28 28),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1409,Z2628,(R (R Z4749 u8 8) u72 72)⟩,⟨Z341,Z1749,(R u60 Z2962 60),(R (R Z4853 u8 8) u72 72)⟩,⟨(R u45 Z622 45),Z2076,Z3327,(R (R Z5185 u78 78) u112 112)⟩,⟨Z1127,(R u109 Z2315 109),(R Z4156 u78 78),(R Z5638 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7835,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1489 u157 157),(R u113 Z2719 113),(R (R Z4771 u8 8) u72 72)⟩,⟨Z471,Z1833,(R u107 Z3041 107),(R (R Z4888 u8 8) u72 72)⟩,⟨(R (R Z749 u16 16) u143 143),Z2194,Z3773,Z5235⟩,⟨(R u24 (R u23 Z1158 23) 24),(R u45 Z2339 45),(R Z4348 u22 22),(R Z5855 u112 112)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R u23 Z1583 23),(R u56 (R u23 Z2791 23) 56),(R (R (R (R Z4794 u8 8) u20 20) u72 72) u112 112)⟩,⟨(R Z511 u78 78),(R u109 Z1918 109),(R u109 Z3137 109),(R Z4954 u22 22)⟩,⟨Z921,(R u107 Z2232 107),(R (R Z4004 u8 8) u72 72),(R Z5365 u20 20)⟩,⟨Z1304,(R u113 Z2510 113),Z4545,Z6156⟩⟩,⟨⟨(R u65 Z226 65),Z1610,(R u56 (R u24 Z2844 24) 56),(R (R Z4829 u8 8) u72 72)⟩,⟨(R u107 Z558 107),(R Z2022 u167 167),(R Z3209 u94 94),Z5028⟩,⟨(R Z988 u87 87),(R u43 Z2249 43),(R Z4052 u78 78),(R Z5456 u22 22)⟩,⟨Z1343,(R u113 Z2553 113),Z4692,Z6800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7688 u28 28) u94 94),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1440,Z2664,(R (R (R (R Z4753 u8 8) u22 22) u72 72) u78 78)⟩,⟨(R (R Z349 u72 72) u87 87),Z1772,Z2990,(R (R (R Z4859 u8 8) u32 32) u72 72)⟩,⟨(R u109 Z659 109),(R u45 (R u43 Z2103 43) 45),Z3418,(R Z5200 u20 20)⟩,⟨(R (R Z1143 u88 88) u94 94),(R u109 Z2321 109),(R (R Z4172 u78 78) u112 112),Z5661⟩⟩,⟨⟨(R u65 Z71 65),(R Z1513 u94 94),(R u56 Z2748 56),(R (R Z4778 u8 8) u72 72)⟩,⟨Z478,Z1869,(R Z3047 u124 124),(R (R (R Z4896 u8 8) u72 72) u112 112)⟩,⟨(R (R u80 (R Z826 u78 78) 80) u112 112),Z2205,Z3866,Z5245⟩,⟨Z1276,(R u45 (R u43 Z2383 43) 45),Z4440,Z6048⟩⟩,⟨⟨Z176,(R u23 Z1587 23),(R u56 (R u23 Z2796 23) 56),(R (R (R Z4801 u8 8) u22 22) u72 72)⟩,⟨(R u43 Z521 43),Z1943,(R u109 Z3145 109),(R (R Z4961 u22 22) u112 112)⟩,⟨Z926,(R u107 Z2236 107),(R (R (R Z4012 u8 8) u32 32) u72 72),(R (R Z5385 u20 20) u112 112)⟩,⟨Z1312,(R u113 Z2515 113),(R (R Z4572 u32 32) u112 112),Z6340⟩⟩,⟨⟨(R u65 Z239 65),(R Z1622 u87 87),(R u49 Z2902 49),(R (R (R Z4833 u8 8) u72 72) u112 112)⟩,⟨(R (R (R Z588 u16 16) u28 28) u140 140),Z2035,(R (R Z3236 u64 64) u191 191),(R Z5062 u78 78)⟩,⟨(R Z1038 u88 88),(R u107 Z2270 107),Z4088,(R Z5488 u22 22)⟩,⟨(R Z1355 u94 94),(R u113 Z2557 113),(R (R (R Z4733 u8 8) u72 72) u78 78),Z6857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7748 u28 28),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1445,(R (R Z2679 u120 120) u124 124),(R (R (R (R Z4758 u8 8) u32 32) u72 72) u78 78)⟩,⟨(R u1 Z414 1),Z1780,(R Z2994 u124 124),(R (R (R (R Z4863 u8 8) u32 32) u72 72) u112 112)⟩,⟨Z688,(R u109 (R u107 Z2140 107) 109),Z3560,(R Z5207 u20 20)⟩,⟨(R u24 (R u23 Z1150 23) 24),(R u109 Z2328 109),Z4232,(R Z5715 u32 32)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1517 u94 94),Z2778,(R (R (R (R Z4784 u8 8) u20 20) u22 22) u72 72)⟩,⟨Z495,Z1885,(R (R (R u60 (R Z3077 u28 28) 60) u64 64) u188 188),(R Z4910 u78 78)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u43 Z2222 43),(R (R Z3984 u8 8) u72 72),(R Z5275 u32 32)⟩,⟨Z1284,(R u109 (R u107 Z2419 107) 109),(R Z4476 u32 32),Z6072⟩⟩,⟨⟨Z183,Z1591,Z2830,(R (R (R Z4805 u8 8) u22 22) u72 72)⟩,⟨(R u43 Z531 43),(R Z1969 u166 166),Z3158,Z4985⟩,⟨Z932,(R u107 Z2240 107),(R (R Z4026 u8 8) u72 72),(R Z5431 u22 22)⟩,⟨Z1324,(R u113 Z2521 113),Z4616,Z6440⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R u128 (R u80 Z1670 80) 128),(R u113 Z2937 113),(R (R (R Z4839 u8 8) u32 32) u72 72)⟩,⟨(R u80 Z596 80),Z2048,(R u128 Z3294 128),(R (R Z5086 u20 20) u78 78)⟩,⟨(R u23 Z1056 23),(R u45 Z2300 45),Z4116,(R (R Z5502 u22 22) u112 112)⟩,⟨(R Z1359 u94 94),(R u113 Z2603 113),(R (R Z4738 u8 8) u72 72),(R Z7192 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z7263 u94 94),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1388,(R u113 Z2616 113),(R (R Z4744 u8 8) u72 72)⟩,⟨(R u23 Z314 23),(R u113 (R u65 Z1723 65) 113),(R u60 Z2958 60),(R (R Z4848 u8 8) u72 72)⟩,⟨(R u80 Z609 80),Z2060,Z3317,(R Z5127 u78 78)⟩,⟨(R Z1090 u87 87),(R u45 Z2311 45),(R Z4142 u78 78),(R Z5608 u32 32)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7782 u94 94),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1456,(R u113 Z2713 113),(R (R (R Z4767 u8 8) u72 72) u78 78)⟩,⟨Z459,(R u107 Z1818 107),(R u60 (R u43 Z3009 43) 60),(R (R Z4881 u8 8) u72 72)⟩,⟨(R (R Z746 u16 16) u143 143),(R Z2177 u170 170),Z3670,(R Z5214 u22 22)⟩,⟨(R u24 (R u23 Z1155 23) 24),(R u45 Z2336 45),(R Z4308 u20 20),(R Z5759 u32 32)⟩⟩,⟨⟨(R u65 Z127 65),Z1538,Z2787,(R (R (R Z4790 u8 8) u20 20) u72 72)⟩,⟨(R Z506 u78 78),(R u45 Z1892 45),(R u45 Z3121 45),Z4926⟩,⟨(R u113 (R u65 Z876 65) 113),(R u107 Z2228 107),(R (R Z3998 u8 8) u72 72),(R (R Z5342 u20 20) u32 32)⟩,⟨Z1296,(R u113 Z2507 113),Z4512,Z6116⟩⟩,⟨⟨(R u1 Z213 1),Z1604,(R (R Z2838 u87 87) u120 120),(R (R Z4826 u8 8) u72 72)⟩,⟨(R u107 Z551 107),(R Z2018 u167 167),(R (R Z3182 u64 64) u190 190),Z5001⟩,⟨Z971,(R u43 Z2246 43),(R (R Z4045 u8 8) u72 72),(R (R Z5449 u22 22) u112 112)⟩,⟨Z1337,(R u113 Z2550 113),Z4648,Z6680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7444 u28 28) u94 94),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1410,(R u60 (R u56 Z2633 56) 60),(R (R Z4750 u8 8) u72 72)⟩,⟨Z344,Z1754,Z2965,(R (R (R Z4854 u8 8) u72 72) u112 112)⟩,⟨(R u45 Z628 45),(R (R (R Z2099 u72 72) u112 112) u120 120),Z3328,(R Z5195 u20 20)⟩,⟨Z1128,(R u109 Z2316 109),(R Z4160 u78 78),(R Z5645 u112 112)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1490 u157 157),(R u113 Z2720 113),(R (R Z4772 u8 8) u72 72)⟩,⟨Z472,Z1837,(R u107 Z3042 107),(R (R (R Z4889 u8 8) u72 72) u112 112)⟩,⟨Z776,Z2202,Z3817,Z5239⟩,⟨(R u23 Z1164 23),(R u109 Z2360 109),(R Z4364 u22 22),Z5956⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z1584,(R u56 Z2793 56),(R (R (R Z4797 u8 8) u20 20) u72 72)⟩,⟨Z512,(R u109 Z1930 109),(R u109 Z3139 109),(R Z4955 u22 22)⟩,⟨Z922,(R u107 Z2233 107),(R (R Z4006 u8 8) u72 72),(R Z5366 u20 20)⟩,⟨Z1305,(R u113 Z2511 113),Z4547,Z6160⟩⟩,⟨⟨(R u65 Z227 65),Z1611,(R u56 (R u24 Z2853 24) 56),(R (R Z4830 u8 8) u72 72)⟩,⟨Z565,Z2026,(R (R Z3232 u64 64) u191 191),(R Z5049 u112 112)⟩,⟨Z1018,(R u60 (R u43 Z2250 43) 60),(R Z4062 u22 22),(R Z5458 u22 22)⟩,⟨Z1348,(R u113 Z2554 113),(R Z4704 u112 112),Z6812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7695 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1441,Z2670,(R (R (R Z4755 u8 8) u72 72) u78 78)⟩,⟨(R (R Z350 u72 72) u87 87),Z1774,Z2991,(R (R (R Z4860 u8 8) u32 32) u72 72)⟩,⟨(R u109 Z660 109),(R u45 (R u43 Z2115 43) 45),Z3493,(R Z5201 u20 20)⟩,⟨(R (R Z1145 u88 88) u94 94),(R u109 Z2325 109),(R Z4184 u78 78),(R Z5663 u32 32)⟩⟩,⟨⟨Z87,(R Z1514 u94 94),(R Z2759 u22 22),(R (R (R Z4779 u8 8) u72 72) u112 112)⟩,⟨Z483,Z1880,(R (R (R u60 Z3073 60) u64 64) u188 188),(R (R (R Z4897 u8 8) u72 72) u112 112)⟩,⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u112 112),Z2206,(R (R Z3974 u8 8) u72 72),Z5256⟩,⟨Z1278,(R u45 (R u43 Z2393 43) 45),Z4448,(R Z6064 u28 28)⟩⟩,⟨⟨Z177,Z1588,(R u56 (R u23 Z2797 23) 56),(R (R (R Z4802 u8 8) u22 22) u72 72)⟩,⟨(R u43 Z522 43),Z1950,(R u109 Z3147 109),(R Z4964 u22 22)⟩,⟨Z927,(R u107 Z2237 107),(R (R Z4016 u8 8) u72 72),(R Z5402 u20 20)⟩,⟨Z1314,(R u113 Z2516 113),(R Z4588 u32 32),Z6352⟩⟩,⟨⟨Z244,(R Z1623 u87 87),(R u113 Z2921 113),(R (R Z4836 u8 8) u72 72)⟩,⟨(R (R (R Z590 u16 16) u28 28) u140 140),Z2038,(R u128 Z3238 128),(R (R Z5068 u78 78) u112 112)⟩,⟨(R Z1040 u88 88),(R u107 Z2272 107),Z4089,(R (R Z5494 u22 22) u112 112)⟩,⟨(R Z1356 u94 94),(R u113 Z2558 113),(R (R Z4734 u8 8) u72 72),Z6871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7754 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1447,(R (R Z2680 u120 120) u124 124),(R (R (R Z4759 u8 8) u72 72) u78 78)⟩,⟨(R Z429 u137 137),Z1784,(R Z2995 u124 124),(R (R (R Z4866 u8 8) u32 32) u72 72)⟩,⟨(R (R Z693 u16 16) u142 142),(R u109 (R u107 Z2141 107) 109),Z3602,(R Z5209 u22 22)⟩,⟨(R u24 (R u23 Z1151 23) 24),(R u45 Z2330 45),Z4248,Z5731⟩⟩,⟨⟨(R u65 Z115 65),Z1518,Z2779,(R (R (R Z4786 u8 8) u20 20) u72 72)⟩,⟨Z499,Z1886,(R (R (R u60 (R Z3078 u28 28) 60) u64 64) u188 188),(R (R Z4916 u78 78) u112 112)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u43 Z2223 43),(R (R (R Z3987 u8 8) u20 20) u72 72),(R Z5298 u112 112)⟩,⟨Z1286,(R u109 (R u107 Z2420 107) 109),Z4480,Z6088⟩⟩,⟨⟨Z187,(R u23 Z1592 23),(R Z2834 u120 120),(R (R (R Z4807 u8 8) u22 22) u72 72)⟩,⟨(R u107 Z542 107),Z1988,Z3176,(R Z4986 u112 112)⟩,⟨Z933,(R u107 Z2241 107),(R (R Z4028 u8 8) u72 72),(R Z5437 u22 22)⟩,⟨Z1325,(R u49 Z2524 49),Z4620,(R Z6540 u28 28)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R u49 (R u1 Z1688 1) 49),Z2942,(R (R Z4840 u8 8) u72 72)⟩,⟨(R u80 Z602 80),Z2050,(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128),(R (R Z5091 u22 22) u78 78)⟩,⟨(R u23 Z1057 23),(R u45 Z2303 45),Z4120,(R Z5588 u32 32)⟩,⟨Z1360,(R u113 Z2604 113),(R (R Z4739 u8 8) u72 72),(R (R Z7248 u28 28) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7278,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1407,(R u113 Z2617 113),(R (R Z4745 u8 8) u72 72)⟩,⟨(R u23 Z317 23),Z1731,(R u60 Z2959 60),(R (R (R Z4849 u8 8) u32 32) u72 72)⟩,⟨Z615,(R u56 Z2063 56),Z3325,(R Z5136 u78 78)⟩,⟨(R Z1091 u87 87),(R (R u45 Z2312 45) u173 173),(R Z4144 u78 78),(R Z5611 u32 32)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7784 u94 94),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1466,(R u113 Z2714 113),(R (R (R Z4768 u8 8) u20 20) u72 72)⟩,⟨Z460,(R u107 Z1819 107),(R u43 Z3018 43),(R (R Z4882 u8 8) u72 72)⟩,⟨(R (R Z747 u16 16) u143 143),(R Z2178 u170 170),Z3756,(R (R Z5217 u22 22) u112 112)⟩,⟨(R u24 (R u23 Z1156 23) 24),(R u45 Z2337 45),(R Z4312 u20 20),(R Z5777 u32 32)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1541 u22 22) u32 32),(R u56 Z2789 56),(R (R (R Z4792 u8 8) u20 20) u72 72)⟩,⟨(R Z507 u78 78),(R u45 Z1898 45),(R u45 Z3125 45),(R (R Z4947 u20 20) u112 112)⟩,⟨(R (R Z904 u20 20) u22 22),(R u107 Z2229 107),(R (R Z4000 u8 8) u72 72),(R Z5361 u20 20)⟩,⟨Z1299,(R u113 Z2508 113),(R Z4514 u32 32),Z6120⟩⟩,⟨⟨(R u65 Z221 65),Z1605,(R Z2839 u87 87),(R (R Z4827 u8 8) u72 72)⟩,⟨(R u107 Z556 107),(R Z2020 u167 167),(R (R Z3184 u64 64) u190 190),(R Z5007 u112 112)⟩,⟨Z982,(R u43 Z2247 43),(R (R Z4047 u8 8) u72 72),(R Z5452 u22 22)⟩,⟨Z1341,(R u113 Z2551 113),(R Z4676 u112 112),Z6692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7451 u28 28),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1411,(R u60 (R u56 Z2639 56) 60),(R (R (R Z4751 u8 8) u72 72) u78 78)⟩,⟨(R (R Z347 u72 72) u87 87),Z1768,Z2979,(R (R Z4857 u8 8) u72 72)⟩,⟨(R u45 Z634 45),(R (R (R Z2100 u72 72) u112 112) u120 120),Z3351,(R Z5196 u20 20)⟩,⟨Z1131,(R u109 Z2317 109),(R Z4166 u78 78),Z5655⟩⟩,⟨⟨(R u65 Z69 65),(R Z1491 u157 157),(R u113 Z2726 113),(R (R Z4773 u8 8) u72 72)⟩,⟨Z475,(R Z1858 u164 164),(R u107 Z3044 107),(R (R Z4892 u8 8) u72 72)⟩,⟨(R u80 Z809 80),Z2203,Z3823,Z5241⟩,⟨Z1254,(R u109 Z2361 109),(R Z4368 u22 22),Z6020⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z1585,(R u56 (R u23 Z2794 23) 56),(R (R (R Z4798 u8 8) u20 20) u72 72)⟩,⟨(R u43 Z516 43),(R u109 Z1931 109),(R u109 Z3141 109),(R Z4957 u22 22)⟩,⟨Z923,(R u107 Z2234 107),(R (R Z4008 u8 8) u72 72),(R Z5372 u20 20)⟩,⟨Z1306,(R u113 Z2512 113),(R Z4556 u32 32),Z6296⟩⟩,⟨⟨(R u65 Z232 65),Z1614,(R u56 (R u24 Z2856 24) 56),(R (R Z4831 u8 8) u72 72)⟩,⟨(R (R (R Z586 u16 16) u28 28) u140 140),Z2028,(R (R Z3234 u64 64) u191 191),(R Z5060 u78 78)⟩,⟨(R Z1036 u88 88),(R u43 Z2251 43),(R Z4064 u22 22),(R (R Z5459 u22 22) u112 112)⟩,⟨Z1353,(R u113 Z2555 113),(R Z4708 u112 112),Z6833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7733 u28 28) u94 94),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1442,(R (R Z2675 u120 120) u124 124),(R (R (R Z4756 u8 8) u72 72) u78 78)⟩,⟨(R (R Z351 u72 72) u87 87),Z1777,Z2992,(R (R (R Z4861 u8 8) u32 32) u72 72)⟩,⟨(R u109 Z663 109),(R u109 (R u107 Z2129 107) 109),Z3496,(R (R Z5203 u20 20) u112 112)⟩,⟨(R (R Z1147 u88 88) u94 94),(R u109 Z2326 109),(R Z4188 u78 78),Z5696⟩⟩,⟨⟨(R u1 Z89 1),(R Z1515 u94 94),Z2769,(R (R Z4782 u8 8) u72 72)⟩,⟨Z488,Z1882,(R (R (R u60 (R Z3074 u28 28) 60) u64 64) u188 188),(R (R Z4903 u8 8) u72 72)⟩,⟨(R (R u80 (R (R Z829 u72 72) u78 78) 80) u112 112),(R u43 Z2213 43),(R (R Z3976 u8 8) u72 72),(R Z5263 u112 112)⟩,⟨Z1281,(R u45 (R u43 Z2394 43) 45),Z4464,(R Z6068 u94 94)⟩⟩,⟨⟨Z181,(R u23 Z1589 23),(R u23 Z2807 23),(R (R (R (R Z4803 u8 8) u22 22) u32 32) u72 72)⟩,⟨(R u43 Z525 43),(R Z1964 u166 166),(R u109 Z3150 109),(R Z4965 u22 22)⟩,⟨Z930,(R u107 Z2238 107),(R (R Z4020 u8 8) u72 72),(R (R Z5410 u20 20) u112 112)⟩,⟨Z1316,(R u113 Z2518 113),Z4592,Z6372⟩⟩,⟨⟨Z247,(R u128 Z1658 128),(R u113 Z2928 113),(R (R Z4837 u8 8) u72 72)⟩,⟨(R (R (R Z591 u16 16) u28 28) u140 140),Z2041,(R u128 Z3241 128),(R Z5071 u78 78)⟩,⟨(R Z1041 u88 88),(R u107 Z2277 107),Z4091,(R Z5497 u22 22)⟩,⟨Z1357,(R u49 Z2579 49),(R (R (R Z4735 u8 8) u20 20) u72 72),Z7022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z7756 u28 28),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1450,Z2681,(R (R (R Z4762 u8 8) u72 72) u78 78)⟩,⟨(R u65 Z437 65),(R u43 Z1789 43),(R Z2996 u124 124),(R (R (R Z4867 u8 8) u32 32) u72 72)⟩,⟨(R (R Z694 u16 16) u142 142),Z2155,Z3613,(R Z5210 u22 22)⟩,⟨(R u24 (R u23 Z1152 23) 24),(R u45 Z2332 45),(R (R Z4276 u20 20) u32 32),Z5741⟩⟩,⟨⟨(R u65 Z117 65),Z1525,Z2780,(R (R (R Z4787 u8 8) u20 20) u72 72)⟩,⟨Z500,Z1887,Z3105,(R Z4919 u78 78)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u43 Z2224 43),(R (R (R Z3988 u8 8) u20 20) u72 72),Z5301⟩,⟨Z1287,(R u109 (R u107 Z2421 107) 109),Z4484,Z6092⟩⟩,⟨⟨(R Z189 u72 72),Z1599,(R (R Z2835 u87 87) u120 120),(R (R (R (R Z4808 u8 8) u22 22) u72 72) u112 112)⟩,⟨(R u107 Z545 107),Z1990,(R (R Z3179 u64 64) u190 190),Z4989⟩,⟨Z934,(R u43 Z2243 43),(R (R (R Z4032 u8 8) u72 72) u112 112),(R Z5445 u22 22)⟩,⟨Z1326,(R u49 Z2529 49),Z4628,(R Z6592 u94 94)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R u49 (R u1 Z1697 1) 49),Z2946,(R (R Z4843 u8 8) u72 72)⟩,⟨(R u80 Z603 80),Z2051,(R u128 (R (R Z3313 u112 112) u124 124) 128),(R Z5116 u78 78)⟩,⟨Z1076,(R u45 Z2306 45),(R (R Z4128 u20 20) u78 78),(R Z5598 u32 32)⟩,⟨(R (R Z1383 u28 28) u155 155),(R u113 Z2605 113),(R (R Z4740 u8 8) u72 72),(R Z7251 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14218 ok14218)
