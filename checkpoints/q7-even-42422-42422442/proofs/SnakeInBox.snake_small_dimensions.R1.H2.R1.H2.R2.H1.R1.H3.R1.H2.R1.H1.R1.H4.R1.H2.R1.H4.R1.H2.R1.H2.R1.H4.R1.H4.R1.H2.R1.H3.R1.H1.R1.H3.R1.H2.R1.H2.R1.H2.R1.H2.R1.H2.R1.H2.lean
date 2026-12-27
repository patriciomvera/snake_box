import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s33485 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954852740864573456) (lf 57349) (lf 57349)) (node (lf 8191075032088930599054) (lf 837768490630152220) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356228145) (lf 16376389748) (lf 35738356228145) (lf 35738356228145)) (node (lf 16040927463) (lf 17181425726) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379382255801213173892) (lf 878307492533633076) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8633913990596238000266) (lf 9371846796239801221150) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595131529) (lf 1153018271025725452) (lf 128106595131529) (lf 128106595131529)) (lf 13724904574675183108148)) (node (node (lf 13892837519) (lf 79171279880208) (lf 13892837519) (lf 13892837519)) (node (lf 11879686289) (lf 900822186498523194) (lf 11879686289) (lf 11879686289)) (node (lf 1745107) (lf 828759099197292592) (lf 1745107) (lf 1745107)) (lf 3285391)) (node (node (lf 2080563207) (lf 7084261376612771282968) (lf 2080563207) (lf 2080563207)) (node (lf 1107986675349635222) (lf 116009483894820) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 2056403) (lf 101166210285606) (lf 2056403) (lf 2056403)) (lf 3547567))) (node (node (node (lf 1597587) (lf 927848735823216664) (lf 1597587) (lf 1597587)) (node (lf 352291) (lf 918839882200645660) (lf 352291) (lf 352291)) (node (lf 869299194036617376) (lf 127554087354376) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7315742763) (lf 140753462165614) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 918839888039215168) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125925) (lf 7527109346167288709164) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893197963) (lf 91268994875406) (lf 13893197963) (lf 13893197963)) (lf 2089207)) (node (node (lf 88520417992841) (lf 9371720687753653223440) (lf 88520417992841) (lf 88520417992841)) (node (lf 16308920467) (lf 7822338327135587500096) (lf 16308920467) (lf 16308920467)) (node (lf 9003002017000365523092) (lf 13154648132) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3457297)) (node (node (lf 10330573028832560988168) (lf 7527082313574408159256) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953526425) (lf 14966620196) (lf 12953526425) (lf 12953526425)) (node (lf 794719) (lf 8707691958588081111082) (lf 794719) (lf 794719)) (lf 3391835))) (node (node (node (lf 11074117765) (lf 112161125400604) (lf 11074117765) (lf 11074117765)) (node (lf 1026919682161262724) (lf 1144027563506122780) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115943859833552900) (lf 101164197019656) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906726061)) (node (node (lf 95117487743115) (lf 954875284275494988) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879637135) (lf 9371900847131911159852) (lf 11879637135) (lf 11879637135)) (node (lf 1062962225558880396) (lf 6789194534027151147028) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16846315707)) (node (node (lf 10403094675) (lf 7527136352371890192400) (lf 10403094675) (lf 10403094675)) (node (lf 11363716797751741530132) (lf 7822347340931912024140) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 2023647) (lf 140753461575790) (lf 2023647) (lf 2023647)) (lf 3178789)) (node (node (lf 119309428007049) (lf 864774697781821464) (lf 119309428007049) (lf 119309428007049)) (node (lf 138001260109995) (lf 14966669354) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 104465416306736) (lf 1876131) (lf 1876131)) (lf 3482023))) (node (node (node (lf 13356032135) (lf 89620801650718) (lf 13356032135) (lf 13356032135)) (node (lf 3825508361) (lf 810734800788160542) (lf 3825508361) (lf 3825508361)) (node (lf 13893181639) (lf 738678309214519308) (lf 13893181639) (lf 13893181639)) (lf 17114718415)) (node (node (lf 9961593089371192508422) (lf 6862873421732043227152) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1071953479747289230) (lf 7822338320538517733428) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 647241) (lf 828752502127525924) (lf 647241) (lf 647241)) (lf 14093884496544902529118)) (node (node (lf 117110136283283) (lf 9371900831738748370960) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098977826827436180) (lf 140752454746120) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564368537) (lf 1153022670682914852) (lf 14564368537) (lf 14564368537)) (lf 3309875)) (node (node (lf 12550627467) (lf 837756396002066460) (lf 12550627467) (lf 12550627467)) (node (lf 106115691405471) (lf 1004407182856798264) (lf 106115691405471) (lf 106115691405471)) (node (lf 7852564549) (lf 129754318340146) (lf 7852564549) (lf 7852564549)) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 79171280199696) (lf 1138821) (lf 1138821)) (node (lf 8191210140077751713934) (lf 927840484519739420) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047669808) (lf 1099000917376532542) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16040911047) (lf 15839592556) (lf 16040911047) (lf 16040911047))) (node (node (lf 900803498022609028) (lf 107214464090164) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 59926672416811) (lf 7822347315643144585246) (lf 59926672416811) (lf 59926672416811)) (node (lf 1044945627757707400) (lf 107761535320076) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16443547861)) (node (node (lf 26939175854093) (lf 6862900443329807499280) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466419) (lf 9371864826031473524794) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1062946279820984368) (lf 1744981) (lf 1744981)) (lf 3227913)) (node (node (lf 1253527) (lf 7822131139562495524888) (lf 1253527) (lf 1253527)) (node (lf 4362543157) (lf 116010289201200) (lf 4362543157) (lf 4362543157)) (node (lf 2056347) (lf 129753513033766) (lf 2056347) (lf 2056347)) (lf 3260741))) (node (node (node (lf 4630585349) (lf 89620801110044) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 1144019866924613660) (lf 1400995) (lf 1400995)) (node (lf 1153027619828400288) (lf 7231862342004387381256) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 15906726091)) (node (node (lf 15944059559947) (lf 954870336271843392) (lf 15944059559947) (lf 15944059559947)) (node (lf 130304007577741) (lf 7379562415175108132908) (lf 130304007577741) (lf 130304007577741)) (node (lf 7315497029) (lf 129751902421006) (lf 7315497029) (lf 7315497029)) (lf 1693418338862694456)) (node (node (lf 97316510998665) (lf 7600869285471334072336) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339638579237) (lf 927847082797678656) (lf 31339638579237) (lf 31339638579237)) (node (lf 778263) (lf 16375873652) (lf 778263) (lf 778263)) (lf 3408153)) (node (node (lf 101715094462613) (lf 9371756720948718764056) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638576115755) (lf 127558315442212) (lf 34638576115755) (lf 34638576115755)) (node (lf 2089183) (lf 129753781469226) (lf 2089183) (lf 2089183)) (lf 3408225))) (node (node (node (lf 13221798021) (lf 116561319460892) (lf 13221798021) (lf 13221798021)) (node (lf 1368199) (lf 6641602572536254922782) (lf 1368199) (lf 1368199)) (node (lf 125908377215173) (lf 15570370568) (lf 125908377215173) (lf 125908377215173)) (lf 15906480301)) (node (node (lf 112709673787525) (lf 954876383787122766) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040468623) (lf 7600896326860307644468) (lf 16040468623) (lf 16040468623)) (node (lf 1695823) (lf 101165002326036) (lf 1695823) (lf 1695823)) (lf 16846332141)) (node (node (lf 1220629) (lf 9371810759746200797200) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 1144026463994642508) (lf 101716973740181) (lf 101716973740181)) (node (lf 2023575) (lf 6789167521225479897124) (lf 2023575) (lf 2023575)) (lf 3227943)) (node (node (lf 7969822186296669536392) (lf 7600977376260437671960) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1126004372998013082) (lf 14161412144) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892515) (lf 130853695766576) (lf 1892515) (lf 1892515)) (lf 3408249))) (node (node (node (lf 40133852274697) (lf 878300894926897196) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 7527109338470707314718) (lf 1400875) (lf 1400875)) (node (lf 13893165191) (lf 10738565132) (lf 13893165191) (lf 13893165191)) (lf 909361)) (node (node (lf 87420906365063) (lf 7822104113566684741648) (lf 87420906365063) (lf 87420906365063)) (node (lf 1450033) (lf 927840485727911988) (lf 1450033) (lf 1450033)) (node (lf 6510190665) (lf 1062939682751217700) (lf 6510190665) (lf 6510190665)) (lf 141304358953199)) (node (node (lf 117110136283269) (lf 810731499300290584) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416606359) (lf 1004403881369075724) (lf 12416606359) (lf 12416606359)) (node (lf 761883) (lf 129753378816036) (lf 761883) (lf 761883)) (lf 3359035)) (node (node (lf 1279072873654468628) (lf 927828389891653660) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12953575583) (lf 14161526846) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 104465953177656) (lf 16443580645) (lf 16443580645)) (lf 107212047613968)))) (node (node (node (node (lf 1138823) (lf 89620398440472) (lf 1138823) (lf 1138823)) (node (lf 106113677861009) (lf 864793387331960860) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197744825) (lf 76974940848136) (lf 141300197744825) (lf 141300197744825)) (node (lf 128108541542600) (lf 134156257230956) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5033287691) (lf 878307492936286266) (lf 5033287691) (lf 5033287691)) (node (lf 26941055082509) (lf 1144001175227203614) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 134149814779916) (lf 1663051) (lf 1663051)) (lf 1103514964915290292)) (node (node (lf 26939175837705) (lf 7600770206279531741200) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031319405306755432466) (lf 9371900854828492554298) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102762974726248130400632852) (lf 12349341752) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3244301)) (node (node (lf 1302679) (lf 6862963498122637312024) (lf 1302679) (lf 1302679)) (node (lf 466997) (lf 1826976) (lf 466997) (lf 466997)) (node (lf 6510321741) (lf 1071984265803972646) (lf 6510321741) (lf 6510321741)) (lf 3244363))) (node (node (node (lf 2483200005) (lf 98966985670684) (lf 2483200005) (lf 2483200005)) (node (lf 6778363941) (lf 109957605818396) (lf 6778363941) (lf 6778363941)) (node (lf 1630403) (lf 1044926382142177288) (lf 1630403) (lf 1630403)) (lf 16040943787)) (node (node (lf 42333143965709) (lf 107215269396544) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062946280693907596) (lf 864785692898099244) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886871749) (lf 855771900063236116) (lf 130305886871749) (lf 130305886871749)) (lf 8255332411)) (node (node (lf 720655664502898824) (lf 7084387473004291375120) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64324987412517) (lf 1144019866924875840) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827033) (lf 127556503470148) (lf 1827033) (lf 1827033)) (lf 3375389)) (node (node (lf 88520954912905) (lf 7600896311467144855576) (lf 88520954912905) (lf 88520954912905)) (node (lf 11585104751532957843482) (lf 1004399485067329574) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 942181) (lf 1044939578563608618) (lf 942181) (lf 942181)) (lf 3539297))) (node (node (node (lf 2617319431) (lf 139651063988252) (lf 2617319431) (lf 2617319431)) (node (lf 3288653861) (lf 7822194193255813709854) (lf 3288653861) (lf 3288653861)) (node (lf 125908377182341) (lf 17180983304) (lf 125908377182341) (lf 125908377182341)) (lf 8523735143)) (node (node (lf 918813498284261508) (lf 116561319559252) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040583339) (lf 7379562419573154644020) (lf 16040583339) (lf 16040583339)) (node (lf 999912930287337614) (lf 129752305074196) (lf 999912930287337614) (lf 999912930287337614)) (lf 16443613405)) (node (node (lf 46731190542357) (lf 900799096754339856) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573461) (lf 122606285029384) (lf 134702322573461) (lf 134702322573461)) (node (lf 729173) (lf 7010555471708161441828) (lf 729173) (lf 729173)) (lf 3162411)) (node (node (lf 2080612379) (lf 7822347312344609701912) (lf 2080612379) (lf 2080612379)) (node (lf 35738356244511) (lf 950367285326413872) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990851) (lf 1153025970023153712) (lf 1990851) (lf 1990851)) (lf 3506553))) (node (node (node (lf 84122371432583) (lf 954870334929666092) (lf 84122371432583) (lf 84122371432583)) (node (lf 10994736881380117200906) (lf 9371783745845017919518) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 40136939708425) (lf 140748226920460) (lf 40136939708425) (lf 40136939708425)) (lf 16846332147)) (node (node (lf 113810124972175) (lf 774698303697944592) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416605713) (lf 7379562422871689527354) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510190609) (lf 828753601639153702) (lf 6510190609) (lf 6510190609)) (lf 9445881521099733975230)) (node (node (lf 7822230218758660702340) (lf 918817891967795224) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16577454265) (lf 14966439950) (lf 16577454265) (lf 16577454265)) (node (lf 1810643) (lf 1153025969217847332) (lf 1810643) (lf 1810643)) (lf 3244351)) (node (node (lf 1302559) (lf 837764092583575580) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 1900755) (lf 12819325087) (lf 12819325087)) (node (lf 15906676933) (lf 17181376568) (lf 15906676933) (lf 15906676933)) (lf 810737552788455440)))) (node (node (node (node (lf 1204363) (lf 837759151089598488) (lf 1204363) (lf 1204363)) (node (lf 864779649745617040) (lf 954865381221548060) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115288670369) (lf 81372987424776) (lf 106115288670369) (lf 106115288670369)) (node (lf 15638249672) (lf 1153052359242137662) (lf 15638249672) (lf 15638249672))) (node (node (lf 13624254603) (lf 102265520914490) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292645) (lf 7822230229749414133804) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893214411) (lf 828750301896310798) (lf 13893214411) (lf 13893214411)) (lf 974951)) (node (node (lf 10035244958226898321416) (lf 6641602564839673528336) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 102816485367955) (lf 7822320312737077985344) (lf 102816485367955) (lf 102816485367955)) (node (lf 9003002018649834406084) (lf 1062950677867495480) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3211535)) (node (node (lf 31337759285257) (lf 774702705234247704) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543129) (lf 1004399484933111844) (lf 4362543129) (lf 4362543129)) (node (lf 6241755165) (lf 6789203553321033809962) (lf 6241755165) (lf 6241755165)) (lf 3424597))) (node (node (node (lf 10000343173) (lf 105564055535644) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 112156629106716) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115943860034904130) (lf 96766150443016) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1941613)) (node (node (lf 81000833945388945089052676) (lf 927851487487967304) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243179) (lf 918828888426643500) (lf 12819243179) (lf 12819243179)) (node (lf 130305886822541) (lf 6567806583544469602324) (lf 130305886822541) (lf 130305886822541)) (lf 2056379)) (node (node (lf 792721505079361672) (lf 7822257235954015617040) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 64325255864341) (lf 7822347338732888768584) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728711) (lf 134155989155956) (lf 1728711) (lf 1728711)) (lf 3359007)) (node (node (lf 119307280490633) (lf 7379562404179991855128) (lf 119307280490633) (lf 119307280490633)) (node (lf 138001528610995) (lf 1004410480183771174) (lf 138001528610995) (lf 138001528610995)) (node (lf 1892581) (lf 7231952435987167510576) (lf 1892581) (lf 1892581)) (lf 3342691))) (node (node (node (lf 11208302727) (lf 878307491057238046) (lf 11208302727) (lf 11208302727)) (node (lf 3288653833) (lf 7084360459103108497438) (lf 3288653833) (lf 3288653833)) (node (lf 8412670170696942895236) (lf 720654015100207116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040943823)) (node (node (lf 1171471) (lf 684626310076760080) (lf 1171471) (lf 1171471)) (node (lf 16040386703) (lf 9371810779537410097204) (lf 16040386703) (lf 16040386703)) (node (lf 6510207053) (lf 140753058824212) (lf 6510207053) (lf 6510207053)) (lf 140754267504860)) (node (node (lf 83418980840614172431630340) (lf 9371864802941729341456) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 14161084424) (lf 134702322458773) (lf 134702322458773)) (node (lf 729161) (lf 97867541135396) (lf 729161) (lf 729161)) (lf 3309867)) (node (node (lf 10671579283) (lf 9371900836136794882072) (lf 10671579283) (lf 10671579283)) (node (lf 1432179870104240158) (lf 140752455073840) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1876069) (lf 140753059053616) (lf 1876069) (lf 1876069)) (lf 3416479))) (node (node (node (lf 110510650499205) (lf 107213927219244) (lf 110510650499205) (lf 110510650499205)) (node (lf 102815948431499) (lf 7822284265248361283614) (lf 102815948431499) (lf 102815948431499)) (node (lf 110514274869385) (lf 93467883945996) (lf 110514274869385) (lf 110514274869385)) (lf 2007157)) (node (node (lf 13892706443) (lf 900799095143366672) (lf 13892706443) (lf 13892706443)) (node (lf 532529) (lf 864793389479493690) (lf 532529) (lf 532529)) (node (lf 598033) (lf 1071947981517602854) (lf 598033) (lf 598033)) (lf 17249059008)) (node (node (lf 1677910035) (lf 1143997876691763224) (lf 1677910035) (lf 1677910035)) (node (lf 16577355943) (lf 1004403881905946644) (lf 16577355943) (lf 16577355943)) (node (lf 1827019) (lf 93469628776486) (lf 1827019) (lf 1827019)) (lf 3440961)) (node (node (lf 88521357615255) (lf 927836086473162780) (lf 88521357615255) (lf 88521357615255)) (node (lf 2089151) (lf 15839518828) (lf 2089151) (lf 2089151)) (node (lf 15369543845) (lf 8781713129760258621496) (lf 15369543845) (lf 15369543845)) (lf 864780748316999696))))) (node (node (node (node (node (lf 155655) (lf 954870333050617872) (lf 155655) (lf 155655)) (node (lf 8191210140627843104918) (lf 864790088797028380) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1441187619047669808) (lf 2097363) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16577798375) (lf 15570862148) (lf 16577798375) (lf 16577798375))) (node (node (lf 900799099506311300) (lf 900827139937992756) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1417261) (lf 7822338308443889827870) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 97865930522636) (lf 128107668906121) (lf 128107668906121)) (lf 16443662549)) (node (node (lf 7600770206283894702214) (lf 1143993478645252112) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12953460881) (lf 9371846811632964010042) (lf 12953460881) (lf 12953460881)) (node (lf 1728707) (lf 11812470832) (lf 1728707) (lf 1728707)) (lf 3293443)) (node (node (lf 10268893331) (lf 7379409281792660979736) (lf 10268893331) (lf 10268893331)) (node (lf 1107989974287171734) (lf 122606553661476) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1728667) (lf 1044936279760240678) (lf 1728667) (lf 1728667)) (lf 3178821))) (node (node (node (lf 7158066364012550996100) (lf 89620398997528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 417827) (lf 927847081589604380) (lf 417827) (lf 417827)) (node (lf 1153027620231119024) (lf 1062937482117349384) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7449960491)) (node (node (lf 13624500363) (lf 927847087293972544) (lf 13624500363) (lf 13624500363)) (node (lf 130303739125901) (lf 7822257251347178405932) (lf 130303739125901) (lf 130303739125901)) (node (lf 8634004080183119200394) (lf 96766553096206) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2023655)) (node (node (lf 97316511015049) (lf 6862999522521609830416) (lf 97316511015049) (lf 97316511015049)) (node (lf 133603213598867) (lf 918839883542921280) (lf 133603213598867) (lf 133603213598867)) (node (lf 974937) (lf 1900704) (lf 974937) (lf 974937)) (lf 3178773)) (node (node (lf 10330573028832560971784) (lf 7600869289869380583448) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288703129) (lf 950363985986175012) (lf 106115288703129) (lf 106115288703129)) (node (lf 1040479) (lf 9002839863767970807850) (lf 1040479) (lf 1040479)) (lf 3490139))) (node (node (node (lf 13221601413) (lf 113260637044764) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 116554675683356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 1044936277746974728) (lf 117111747322053) (lf 117111747322053)) (lf 130307900154029)) (node (node (lf 112709673787531) (lf 112163273048140) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040468647) (lf 1144008871808598060) (lf 16040468647) (lf 16040468647)) (node (lf 1062970472097464460) (lf 96766955749396) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16846250171)) (node (node (lf 12013707411) (lf 7600923328666862616592) (lf 12013707411) (lf 12013707411)) (node (lf 11363716796102272647188) (lf 927853679867445324) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1826967) (lf 91270471270436) (lf 1826967) (lf 1826967)) (lf 3227941)) (node (node (lf 6789122479188201341064) (lf 9371810764144247308312) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 855786745484361882) (lf 1071979318270083114) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925351) (lf 107763951239216) (lf 1925351) (lf 1925351)) (lf 3277173))) (node (node (node (lf 7305658333200028598407) (lf 107212987695134) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3825606665) (lf 9371756724247253647390) (lf 3825606665) (lf 3825606665)) (node (lf 15503794375) (lf 747685508469276684) (lf 15503794375) (lf 15503794375)) (lf 1144045712696983758)) (node (node (lf 87420906365067) (lf 7084234350616960499728) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176731369614) (lf 918833286473154612) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 794703) (lf 11007164452) (lf 794703) (lf 794703)) (lf 14093884496544902398014)) (node (node (lf 99516071190661) (lf 1143993478645809168) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098979476296204436) (lf 116009215295500) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14564270233) (lf 104464611000356) (lf 14564270233) (lf 14564270233)) (lf 3391797)) (node (node (lf 837756402512576650) (lf 864777994168942620) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1581247) (lf 1004410481391730744) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 134152364916786) (lf 7852564517) (lf 7852564517)) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 107212048171024) (lf 1204357) (lf 1204357)) (node (lf 88521357598865) (lf 954862082686615580) (lf 88521357598865) (lf 88521357598865)) (node (lf 175926222979120) (lf 5239505895649074839560) (lf 175926222979120) (lf 175926222979120)) (node (lf 16577781927) (lf 15973810286) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 1144013272338382900) (lf 1006739467) (lf 1006739467)) (node (lf 24741897609229) (lf 927828391100006430) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262138234951729288) (lf 15570403340) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16443547829)) (node (node (lf 1140973581) (lf 7084261372214724771856) (lf 1140973581) (lf 1140973581)) (node (lf 63225878454323) (lf 7822347331036307374138) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327135043605) (lf 1071953479075741744) (lf 64327135043605) (lf 64327135043605)) (lf 3326217)) (node (node (lf 10671546515) (lf 711652310450946072) (lf 10671546515) (lf 10671546515)) (node (lf 35737953542169) (lf 122607358967856) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956932425629850) (lf 130853024677926) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3293509))) (node (node (node (lf 1409392645) (lf 107212987154460) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 918844280247222300) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 1044925282630533128) (lf 565315) (lf 565315)) (lf 15906726059)) (node (node (lf 24740957888523) (lf 105559559241763) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739076749) (lf 7527136367765052981292) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167947789) (lf 17181032462) (lf 5167947789) (lf 5167947789)) (lf 206716105588792)) (node (node (lf 97317584773261) (lf 7822230214356251344912) (lf 97317584773261) (lf 97317584773261)) (node (lf 31339638579221) (lf 9371873836529263165504) (lf 31339638579221) (lf 31339638579221)) (node (lf 974871) (lf 2097312) (lf 974871) (lf 974871)) (lf 3424537)) (node (node (lf 88520954929289) (lf 7084387477402337886232) (lf 88520954929289) (lf 88520954929289)) (node (lf 11584834533905444192282) (lf 1062965521542905892) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1826975) (lf 130853293113386) (lf 1826975) (lf 1826975)) (lf 3440993))) (node (node (node (lf 7231862348606289805445) (lf 10939531292) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1892519) (lf 6862963501421172195358) (lf 1892519) (lf 1892519)) (node (lf 117111478853765) (lf 129751499767816) (lf 117111478853765) (lf 117111478853765)) (lf 1067481769849749676)) (node (node (lf 112711552868493) (lf 113262784675918) (lf 112711552868493) (lf 112711552868493)) (node (lf 11476983951) (lf 7822257255745224917044) (lf 11476983951) (lf 11476983951)) (node (lf 7449731087) (lf 8707691946493453205524) (lf 7449731087) (lf 7449731087)) (lf 17248985325)) (node (node (lf 46731190509587) (lf 7527172381168909221904) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702591025331) (lf 954876377143345230) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002143725928598) (lf 93469494558756) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3309863)) (node (node (lf 7969822190145161576584) (lf 7822338305145354944536) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126002723126591642) (lf 14966718512) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990891) (lf 134152230699056) (lf 1990891) (lf 1990891)) (lf 3424633))) (node (node (node (lf 4899086345) (lf 864785697394393132) (lf 4899086345) (lf 4899086345)) (node (lf 10994520700901422022666) (lf 7600896314765679738910) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15503777927) (lf 882793497290637324) (lf 15503777927) (lf 15503777927)) (lf 892977)) (node (node (lf 9731956871) (lf 684626314640162832) (lf 9731956871) (lf 9731956871)) (node (lf 4362477613) (lf 954862083492184116) (lf 4362477613) (lf 4362477613)) (node (lf 630857) (lf 1098968479770247204) (lf 630857) (lf 630857)) (lf 141304358953151)) (node (node (lf 810731505810817156) (lf 837753097467166744) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577405107) (lf 14161117196) (lf 16577405107) (lf 16577405107)) (node (lf 1007643) (lf 130852890460196) (lf 1007643) (lf 1007643)) (lf 3391803)) (node (node (lf 1279072873654468620) (lf 86867861291036) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1564859) (lf 14966833214) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 15570763832) (lf 15638241477) (lf 15638241477)) (lf 734173610343907344)))) (node (node (node (node (lf 1204359) (lf 107212584484888) (lf 1204359) (lf 1204359)) (node (lf 88521290481808) (lf 900822184887795740) (lf 88521290481808) (lf 88521290481808)) (node (lf 106115691323553) (lf 7231754255613330292744) (lf 106115691323553) (lf 106115691323553)) (node (lf 15638249700) (lf 17181802604) (lf 15638249700) (lf 15638249700))) (node (node (lf 9597722763) (lf 927848738104918074) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416805) (lf 6862999537914772619308) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302231115) (lf 17181016076) (lf 5302231115) (lf 5302231115)) (lf 2023543)) (node (node (lf 1140957193) (lf 7822131135164449013776) (lf 1140957193) (lf 1140957193)) (node (lf 12550840499) (lf 1144016568389992506) (lf 12550840499) (lf 12550840499)) (node (lf 134704738771141) (lf 855785095008075832) (lf 134704738771141) (lf 134704738771141)) (lf 3293453)) (node (node (lf 1237127) (lf 7084324427007554584600) (lf 1237127) (lf 1237127)) (node (lf 3825639449) (lf 116011631378500) (lf 3825639449) (lf 3825639449)) (node (lf 6510321693) (lf 140753058971686) (lf 6510321693) (lf 6510321693)) (lf 3342673))) (node (node (node (lf 4630683653) (lf 107214463729692) (lf 4630683653) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 1144024264971190300) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 1153012773199069192) (lf 1663171) (lf 1663171)) (lf 16846250155)) (node (node (lf 42334217707533) (lf 1144019869408149568) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062944631225090188) (lf 9371810775139363586092) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 112713566560397) (lf 127554087452692) (lf 112713566560397) (lf 112713566560397)) (lf 2089211)) (node (node (lf 792713258540826760) (lf 7379535378184181071888) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64324987412501) (lf 7600977402648716738632) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777863) (lf 140750643003460) (lf 1777863) (lf 1777863)) (lf 3391773)) (node (node (lf 101715631349909) (lf 7822257240352062128152) (lf 101715631349909) (lf 101715631349909)) (node (lf 94905178124557991190806554) (lf 1004403883113906214) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 942183) (lf 1099005863836680234) (lf 942183) (lf 942183)) (lf 3162467))) (node (node (node (lf 2617368583) (lf 837759151492251678) (lf 2617368583) (lf 2617368583)) (node (lf 3825524773) (lf 774706003769131038) (lf 3825524773) (lf 3825524773)) (node (lf 8412670172896167502018) (lf 1062977064535949320) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8523735119)) (node (node (lf 918828891648401546) (lf 1144030866671910996) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040419471) (lf 7600923348458071916596) (lf 16040419471) (lf 16040419471)) (node (lf 1071978770998050958) (lf 130851816718356) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1153058959936815324)) (node (node (lf 46732801155093) (lf 9371846788543219826704) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 1004392885984198664) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973385241) (lf 1044931881579446308) (lf 5973385241) (lf 5973385241)) (lf 3195179)) (node (node (lf 1946378251) (lf 927825092565123096) (lf 1946378251) (lf 1946378251)) (node (lf 69823350956091) (lf 1004410480854859824) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990819) (lf 1153029268558086192) (lf 1990819) (lf 1990819)) (lf 3539321))) (node (node (node (lf 110510650499207) (lf 94564442800163) (lf 110510650499207) (lf 110510650499207)) (node (lf 12550774955) (lf 7379562407478526738462) (lf 12550774955) (lf 12550774955)) (node (lf 4899512329) (lf 90169349013516) (lf 4899512329) (lf 4899512329)) (lf 16443662515)) (node (node (lf 13892722831) (lf 810727101253779472) (lf 13892722831) (lf 13892722831)) (node (lf 4362477613) (lf 7527136375461634375738) (lf 4362477613) (lf 4362477613)) (node (lf 630801) (lf 11141382182) (lf 630801) (lf 630801)) (lf 9445881521099197104318)) (node (node (lf 954862087049461892) (lf 927825091356753944) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416508055) (lf 116009215361044) (lf 12416508055) (lf 12416508055)) (node (lf 1810635) (lf 1062977066414997540) (lf 1810635) (lf 1810635)) (lf 3350935)) (node (node (lf 10551960965571011592206) (lf 864785690750451740) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325179) (lf 1900767) (lf 17114325179) (lf 17114325179)) (node (lf 15906676901) (lf 1044942878038065208) (lf 15906676901) (lf 15906676901)) (lf 878300893047848976)))) (node (node (node (node (lf 1335435) (lf 878304192119652376) (lf 1335435) (lf 1335435)) (node (lf 105563922038928) (lf 102261024309276) (lf 105563922038928) (lf 105563922038928)) (node (lf 141300197695665) (lf 738678308946083848) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638233288) (lf 1071986469256413292) (lf 15638233288) (lf 15638233288))) (node (node (lf 10403045515) (lf 107214866743354) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292621) (lf 810742497369554988) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772262603) (lf 10738581518) (lf 15772262603) (lf 15772262603)) (lf 17114783987)) (node (node (lf 79724190736521) (lf 7084324422609508073488) (lf 79724190736521) (lf 79724190736521)) (node (lf 133603213615283) (lf 900825485033406528) (lf 133603213615283) (lf 133603213615283)) (node (lf 8117540287063797563540) (lf 1071957877122252856) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3244303)) (node (node (lf 10330428896601853558792) (lf 9371720692151699734552) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 466969) (lf 950360687451242532) (lf 466969) (lf 466969)) (node (lf 14832804045) (lf 97867943788586) (lf 14832804045) (lf 14832804045)) (lf 3539285))) (node (node (node (lf 11074084997) (lf 107215269134364) (lf 11074084997) (lf 11074084997)) (node (lf 810742502000967812) (lf 1144026463994478620) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926090784102505085681668) (lf 1044931879700398088) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7315497005)) (node (node (lf 81000834017446539126980612) (lf 109964249792584) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879669903) (lf 9371864818334892130348) (lf 11879669903) (lf 11879669903)) (node (lf 130306960629901) (lf 6789167512429386874900) (lf 130306960629901) (lf 130306960629901)) (lf 17114816755)) (node (node (lf 1204243) (lf 837748701971038224) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 927851480844189768) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023635) (lf 17181769888) (lf 2023635) (lf 2023635)) (lf 3440927)) (node (node (lf 101715631349897) (lf 7527136356769936703512) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015911211163) (lf 127558315458598) (lf 105015911211163) (lf 105015911211163)) (node (lf 1925349) (lf 1044936280431329328) (lf 1925349) (lf 1925349)) (lf 3244397))) (node (node (node (lf 13355786375) (lf 927848736225869854) (lf 13355786375) (lf 13355786375)) (node (lf 3825524745) (lf 7379508364282998194206) (lf 3825524745) (lf 3825524745)) (node (lf 8412670172895966150788) (lf 6493893502061884063756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 140203773452495)) (node (node (lf 17043571204107) (lf 5829855753602429288464) (lf 17043571204107) (lf 17043571204107)) (node (lf 16040583311) (lf 7600959377255090946100) (lf 16040583311) (lf 16040583311)) (node (lf 647245) (lf 9003074038853966594068) (lf 647245) (lf 647245)) (lf 137455329968348)) (node (node (lf 83418980840616371454885892) (lf 7822347307946563190800) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 828761849185206420) (lf 14966390792) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5973286937) (lf 101166076067876) (lf 5973286937) (lf 5973286937)) (lf 3326251)) (node (node (lf 10671579275) (lf 1143997876692320280) (lf 10671579275) (lf 10671579275)) (node (lf 1432213954964701214) (lf 14161428530) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 7852630117) (lf 101167015591986) (lf 7852630117) (lf 7852630117)) (lf 3359103))) (node (node (node (lf 110511187370117) (lf 837768497676632116) (lf 110511187370117) (lf 110511187370117)) (node (lf 129205167038635) (lf 864777996316704798) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595147913) (lf 7010528436916257636364) (lf 128106595147913) (lf 128106595147913)) (lf 7852679253)) (node (node (lf 10671480967) (lf 918813493921284112) (lf 10671480967) (lf 10671480967)) (node (lf 401425) (lf 9371810782835944980538) (lf 401425) (lf 401425)) (node (lf 794641) (lf 140748629737510) (lf 794641) (lf 794641)) (lf 3162371)) (node (node (lf 2080579607) (lf 6346391613663047041048) (lf 2080579607) (lf 2080579607)) (node (lf 855785096216887446) (lf 14161182740) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 2056415) (lf 96768163708966) (lf 2056415) (lf 2056415)) (lf 3473729)) (node (node (lf 88521357615247) (lf 954857684640038940) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325151) (lf 15973638254) (lf 17114325151) (lf 17114325151)) (node (lf 9003074085041038983332) (lf 9003074058645175894072) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 864770297789153296))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 79171279937552) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140627843104910) (lf 900818886352863260) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 175926223028280) (lf 2097375) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638257863) (lf 129755526299716) (lf 15638257863) (lf 15638257863))) (node (node (lf 900803497552822404) (lf 927848737702264884) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941055131685) (lf 918821191845249054) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044953874296258756) (lf 101164465455116) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16443662517)) (node (node (lf 1187857) (lf 6346391609265000529936) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 7822338323837052616762) (lf 106114751766673) (lf 106114751766673)) (node (lf 1990867) (lf 855780696961564720) (lf 1990867) (lf 1990867)) (lf 3350935)) (node (node (lf 10671562903) (lf 7526983234382605828120) (lf 10671562903) (lf 10671562903)) (node (lf 1107989973884518550) (lf 116009618112550) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 2056395) (lf 107763280150566) (lf 2056395) (lf 2056395)) (lf 3195205))) (node (node (node (lf 872488965) (lf 107212585041944) (lf 872488965) (lf 872488965)) (node (lf 1351843) (lf 954868679756480540) (lf 1351843) (lf 1351843)) (node (lf 1153027620231119008) (lf 140748226887688) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16040960235)) (node (node (lf 7453250302387237781643) (lf 927848738507571264) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 837764095133827116) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 1044931880103051278) (lf 1679437) (lf 1679437)) (lf 206716105818200)) (node (node (lf 97317584773263) (lf 7084360451406527102992) (lf 97317584773263) (lf 97317584773263)) (node (lf 8929061900174174208146) (lf 9371864829330008408128) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 729111) (lf 15839002732) (lf 729111) (lf 729111)) (lf 3326229)) (node (node (lf 88520954929301) (lf 7822230218754297856024) (lf 88520954929301) (lf 88520954929301)) (node (lf 105565532881048) (lf 1004407181514620964) (lf 105565532881048) (lf 105565532881048)) (node (lf 778271) (lf 107763548586026) (lf 778271) (lf 778271)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 113262784528412) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 1144030862041055260) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 1153022668803866632) (lf 125907840344261) (lf 125907840344261)) (lf 15906676941)) (node (node (lf 112711552835723) (lf 1144026463994478627) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819243151) (lf 7084387492795500675124) (lf 12819243151) (lf 12819243151)) (node (lf 8707854107422429315212) (lf 97866467393556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17249034485)) (node (node (lf 12013756563) (lf 7822284257551779889168) (lf 12013756563) (lf 12013756563)) (node (lf 11363716797751741415444) (lf 954875277631717452) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 2023623) (lf 1044926384021225508) (lf 2023623) (lf 2023623)) (lf 3326245)) (node (node (lf 7969714099905612644488) (lf 7822320290746845429784) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1126004372998078634) (lf 140752455024682) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990887) (lf 15570698288) (lf 1990887) (lf 1990887)) (lf 3252619))) (node (node (node (lf 1122313) (lf 1144003926154002462) (lf 1122313) (lf 1122313)) (node (lf 1333096279248781348) (lf 7084387480700872769566) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 13490512007) (lf 792721504743063564) (lf 13490512007) (lf 13490512007)) (lf 909421)) (node (node (lf 9731956875) (lf 7526956208386795044880) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176731336846) (lf 9371864822732938641460) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 6510206993) (lf 882795697656070180) (lf 6510206993) (lf 6510206993)) (lf 14093884496544365527102)) (node (node (lf 117108257235077) (lf 711652306021744664) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819308723) (lf 1004392886252634124) (lf 12819308723) (lf 12819308723)) (node (lf 119311240331416) (lf 107763145932836) (lf 119311240331416) (lf 119311240331416)) (lf 3424565)) (node (node (lf 1279038238836817932) (lf 900806791724777500) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575583) (lf 127558315606072) (lf 12953575583) (lf 12953575583)) (node (lf 6778560549) (lf 17181327410) (lf 6778560549) (lf 6778560549)) (lf 89619861569552)))) (node (node (node (node (lf 1335429) (lf 1144003925214478352) (lf 1335429) (lf 1335429)) (node (lf 106113677910169) (lf 98962489376796) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691389105) (lf 720652915320127496) (lf 106115691389105) (lf 106115691389105)) (node (lf 15503777959) (lf 2097384) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885787659) (lf 1144021519816441908) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964965) (lf 954849988864278558) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044953874296258696) (lf 129751768203276) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16443416757)) (node (node (lf 1140973577) (lf 7379409277394614468624) (lf 1140973577) (lf 1140973577)) (node (lf 11289668610479358230546) (lf 927843784262795322) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 102762974726248130400632900) (lf 140749300826160) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3178765)) (node (node (lf 1237139) (lf 9371657641756916432920) (lf 1237139) (lf 1237139)) (node (lf 4362543157) (lf 116010826072120) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 17181229094) (lf 1810525) (lf 1810525)) (lf 3342661))) (node (node (node (lf 2483134469) (lf 94568939094044) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 927851479636181020) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 1153011673687425032) (lf 614467) (lf 614467)) (lf 16846282987)) (node (node (lf 15944059559941) (lf 105564055797824) (lf 15944059559941) (lf 15944059559941)) (node (lf 792728653582860428) (lf 7600923344060025405484) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7315496973) (lf 738678309751390228) (lf 7315496973) (lf 7315496973)) (lf 206715971371064)) (node (node (lf 97317584773257) (lf 810727104206766096) (lf 97317584773257) (lf 97317584773257)) (node (lf 64325255864371) (lf 954868680561950784) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038938879508502) (lf 127556100816958) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3490073)) (node (node (lf 101715631349911) (lf 7379535382582227583000) (lf 101715631349911) (lf 101715631349911)) (node (lf 11585104751532957909034) (lf 1071972720797663268) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1585320401457348696) (lf 134151828045866) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490145))) (node (node (node (lf 1105927) (lf 13087014940) (lf 1105927) (lf 1105927)) (node (lf 15503515783) (lf 7084324430306089467934) (lf 15503515783) (lf 15503515783)) (node (lf 125908377247941) (lf 130851011411976) (lf 125908377247941) (lf 125908377247941)) (lf 1957999)) (node (node (lf 112711552835717) (lf 1144027568137027662) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040419495) (lf 837768493180338228) (lf 16040419495) (lf 16040419495)) (node (lf 131405532717199) (lf 104463537258516) (lf 131405532717199) (lf 131405532717199)) (lf 17248985309)) (node (node (lf 46732801122323) (lf 7600959357463881646096) (lf 46732801122323) (lf 46732801122323)) (node (lf 99517816152213) (lf 1144027563506270286) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 6789194542823244169252) (lf 1777753) (lf 1777753)) (lf 3424553)) (node (node (lf 7969822190145161560200) (lf 918817893310365720) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9224227823600260169882) (lf 950363986791481392) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 17181311024) (lf 1925315) (lf 1925315)) (lf 3449251))) (node (node (node (lf 4899151881) (lf 927848737165393964) (lf 4899151881) (lf 4899151881)) (node (lf 10994736881380184383522) (lf 7822257243650597011486) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8486430125394151096454) (lf 127554087387148) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 202317522370608)) (node (node (lf 113809185431687) (lf 9371630615761105649680) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288702993) (lf 9371900851529957670964) (lf 3288702993) (lf 3288702993)) (node (lf 5167980561) (lf 140748495519780) (lf 5167980561) (lf 5167980561)) (lf 141304358887615)) (node (node (lf 954846693886673028) (lf 864774695634042904) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819308711) (lf 14966423564) (lf 12819308711) (lf 12819308711)) (node (lf 104576584825608356753915930) (lf 134151425392676) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3506491)) (node (node (lf 10478164980977407000588) (lf 1144001175226662940) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819325087) (lf 14161576004) (lf 12819325087) (lf 12819325087)) (node (lf 15638241445) (lf 129754720993336) (lf 15638241445) (lf 15638241445)) (lf 878288798419763216)))) (node (node (node (node (lf 1335431) (lf 878288798956634136) (lf 1335431) (lf 1335431)) (node (lf 105563922088088) (lf 918836583665713180) (lf 105563922088088) (lf 105563922088088)) (node (lf 141300197744817) (lf 6493893499862860808200) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108541542600) (lf 17181818990) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10403029131) (lf 954865386523361338) (lf 10403029131) (lf 10403029131)) (node (lf 59926672416781) (lf 7084360466799689891884) (lf 59926672416781) (lf 59926672416781)) (node (lf 7181279307) (lf 738678309348737038) (lf 7181279307) (lf 7181279307)) (lf 974963)) (node (node (lf 3288473613) (lf 711647912404434960) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 7527172407557188288576) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771093) (lf 882806692772347960) (lf 134704738771093) (lf 134704738771093)) (lf 3326221)) (node (node (lf 1253401) (lf 7600833261072361553944) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 134154579869812) (lf 4362543129) (lf 4362543129)) (node (lf 6241820749) (lf 6789194546121779052586) (lf 6241820749) (lf 6241820749)) (lf 3375445))) (node (node (node (lf 4630814725) (lf 102265520603164) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499013) (lf 927853678659469340) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 93467615510536) (lf 1613893) (lf 1613893)) (lf 15772246187)) (node (node (lf 42334217805837) (lf 1144021520621748288) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693858444) (lf 900814489917128748) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886871693) (lf 140748226986004) (lf 130305886871693) (lf 130305886871693)) (lf 2056435)) (node (node (lf 792721505079378060) (lf 7527109330774125920272) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 31339638464533) (lf 918844281589432392) (lf 31339638464533) (lf 31339638464533)) (node (lf 2023641) (lf 129757942644844) (lf 2023641) (lf 2023641)) (lf 3440925)) (node (node (lf 119307817394325) (lf 837753100017549336) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015911276715) (lf 14161330214) (lf 105015911276715) (lf 105015911276715)) (node (lf 876611) (lf 97868346441776) (lf 876611) (lf 876611)) (lf 3228003))) (node (node (node (lf 9597689991) (lf 878304192522305566) (lf 9597689991) (lf 9597689991)) (node (lf 2617548809) (lf 9371720695450234617886) (lf 2617548809) (lf 2617548809)) (node (lf 7822338331541218279556) (lf 1071984263790706696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 140203773485263)) (node (node (lf 918828891447050372) (lf 139648916504672) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819161231) (lf 7822284277342989189172) (lf 12819161231) (lf 12819161231)) (node (lf 1071978770998018190) (lf 134150351650836) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 140754267570412)) (node (node (lf 46731190509573) (lf 7600977371862391160848) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702591025317) (lf 1004399483054063624) (lf 134702591025317) (lf 134702591025317)) (node (lf 794713) (lf 8707655926492527198244) (lf 794713) (lf 794713)) (lf 3244331)) (node (node (lf 3959660571) (lf 9371873814539030609944) (lf 3959660571) (lf 3959660571)) (node (lf 69823350956063) (lf 127558315540528) (lf 69823350956063) (lf 69823350956063)) (node (lf 1597603) (lf 1062977067220303920) (lf 1597603) (lf 1597603)) (lf 3187075))) (node (node (node (lf 110511187370119) (lf 94568939520044) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611234443) (lf 7527136360068471586846) (lf 11611234443) (lf 11611234443)) (node (lf 12101460469257547055112) (lf 7231862344203410636812) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16577880243)) (node (node (lf 10671480971) (lf 837748699420655632) (lf 10671480971) (lf 10671480971)) (node (lf 3288702993) (lf 7600923351756606799930) (lf 3288702993) (lf 3288702993)) (node (lf 794697) (lf 127554490204198) (lf 794697) (lf 794697)) (lf 9408965512754617893054)) (node (node (lf 954862087250813060) (lf 954846689523630104) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16577405095) (lf 122606285127700) (lf 16577405095) (lf 16577405095)) (node (lf 2056413) (lf 1071984265669754916) (lf 2056413) (lf 2056413)) (lf 3375425)) (node (node (lf 10551960982613777399830) (lf 900814488306286620) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200551866527) (lf 15838576723) (lf 140200551866527) (lf 140200551866527)) (node (lf 16443547845) (lf 1071984267011932216) (lf 16443547845) (lf 16443547845)) (lf 837759150552727568)))) (node (node (node (node (lf 1597579) (lf 864780748853870616) (lf 1597579) (lf 1597579)) (node (lf 303139) (lf 1144016568389681180) (lf 303139) (lf 303139)) (node (lf 141300197695649) (lf 828750301493657608) (lf 141300197695649) (lf 141300197695649)) (node (lf 1925227) (lf 1099008067020685420) (lf 1925227) (lf 1925227))) (node (node (lf 11476787339) (lf 900825489529700416) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577771) (lf 9371756731943835041836) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980235) (lf 140748226936846) (lf 13758980235) (lf 13758980235)) (lf 2023667)) (node (node (lf 88520417992845) (lf 7822194185559232315408) (lf 88520417992845) (lf 88520417992845)) (node (lf 12550824083) (lf 9371846814931498893376) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406036) (lf 140749837697080) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293455)) (node (node (lf 10330573011789929414664) (lf 6862999526919656341528) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953526453) (lf 1004403882979688484) (lf 12953526453) (lf 12953526453)) (node (lf 1810645) (lf 9002812842170206535722) (lf 1810645) (lf 1810645)) (lf 3490135))) (node (node (node (lf 13221568645) (lf 109962102112284) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682631049378) (lf 954876376337989660) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681079912863791333380) (lf 1153018270757289992) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13429720636300764741676)) (node (node (lf 81000834017453136196747268) (lf 927853686511222860) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16040468651) (lf 927836087681400876) (lf 16040468651) (lf 16040468651)) (node (lf 1062970472097464516) (lf 93468420816916) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 17114816747)) (node (node (lf 3422724115) (lf 9371783738148436525072) (lf 3422724115) (lf 3422724115)) (node (lf 11363446580124630417428) (lf 954873078608461896) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1728663) (lf 1071986464424575084) (lf 1728663) (lf 1728663)) (lf 3490079)) (node (node (lf 119307817394313) (lf 7600923333064909127704) (lf 119307817394313) (lf 119307817394313)) (node (lf 138001528610987) (lf 1099000915765919782) (lf 138001528610987) (lf 138001528610987)) (node (lf 1990885) (lf 8707691961886615994416) (lf 1990885) (lf 1990885)) (lf 3285391))) (node (node (node (lf 10134610055) (lf 954849988058570782) (lf 10134610055) (lf 10134610055)) (node (lf 3825606693) (lf 7600869293167915466782) (lf 3825606693) (lf 3825606693)) (node (lf 1630279) (lf 720657313635139596) (lf 1630279) (lf 1630279)) (lf 17114718439)) (node (node (lf 43432789811215) (lf 6346364587667236257808) (lf 43432789811215) (lf 43432789811215)) (node (lf 855780697633505422) (lf 900818887963639860) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 5302231057) (lf 747687708834709540) (lf 5302231057) (lf 5302231057)) (lf 140753864851676)) (node (node (lf 99516071190675) (lf 927820694518611984) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098979476296319140) (lf 1004407179635572744) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 729113) (lf 1044936279626022948) (lf 729113) (lf 729113)) (lf 3227955)) (node (node (lf 12550660251) (lf 774706000279355420) (lf 12550660251) (lf 12550660251)) (node (lf 12953575611) (lf 14161477688) (lf 12953575611) (lf 12953575611)) (node (lf 7315693637) (lf 8707691962986127622194) (lf 7315693637) (lf 7315693637)) (lf 3383707))) (node (node (node (lf 110511187435657) (lf 878304193998700596) (lf 110511187435657) (lf 110511187435657)) (node (lf 12550758539) (lf 7822320294045380313118) (lf 12550758539) (lf 12550758539)) (node (lf 128107668906181) (lf 1153014972490792972) (lf 128107668906181) (lf 128107668906181)) (lf 7852564565)) (node (node (lf 113810124955783) (lf 927820693310242832) (lf 113810124955783) (lf 113810124955783)) (node (lf 4362477585) (lf 7600959380553625829434) (lf 4362477585) (lf 4362477585)) (node (lf 12396644405983100600336) (lf 828755800662409258) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 3227907)) (node (node (lf 1677910023) (lf 6641539518842936737816) (lf 1677910023) (lf 1677910023)) (node (lf 1107989974287270054) (lf 14966489108) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1826971) (lf 1044931881713664038) (lf 1826971) (lf 1826971)) (lf 3506497)) (node (node (lf 105014166282395) (lf 94564442800156) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325151) (lf 15973736558) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 129755123646526) (lf 1892455) (lf 1892455)) (lf 878307490117713936))))) (node (node (node (node (node (lf 1106053) (lf 89619862126608) (lf 1106053) (lf 1106053)) (node (lf 8191210140627843072142) (lf 918833285130780700) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 175926223028272) (lf 1004410481794383934) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638257831) (lf 17181474884) (lf 15638257831) (lf 15638257831))) (node (node (lf 900803498022609030) (lf 98966986031156) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26941055131661) (lf 9371864810638310735902) (lf 26941055131661) (lf 26941055131661)) (node (lf 972888033719779464) (lf 104463000387596) (lf 972888033719779464) (lf 972888033719779464)) (lf 134706483601589)) (node (node (lf 9346855575561) (lf 6641539514444890226704) (lf 9346855575561) (lf 9346855575561)) (node (lf 105564995944592) (lf 918836585008037946) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728659) (lf 127555161292848) (lf 1728659) (lf 1728659)) (lf 3547567)) (node (node (lf 10268893319) (lf 7600770210677578252312) (lf 10268893319) (lf 10268893319)) (node (lf 1515577) (lf 122606956314666) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 15570616358) (lf 1663131) (lf 1663131)) (lf 3227973))) (node (node (node (lf 2483101701) (lf 1144021517937393688) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 105559559241756) (lf 1368227) (lf 1368227)) (node (lf 1153027620231053472) (lf 90169080578056) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 16846266603)) (node (node (lf 1155085) (lf 954868685058244672) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 9371783753541599313964) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 8781442890692871716878) (lf 42336231399437) (lf 42336231399437)) (lf 206716105818168)) (node (node (lf 88520417976457) (lf 7527082309176361648144) (lf 88520417976457) (lf 88520417976457)) (node (lf 1482805) (lf 7822347334334842257472) (lf 1482805) (lf 1482805)) (node (lf 679959) (lf 15973220462) (lf 679959) (lf 679959)) (lf 3375385)) (node (node (lf 84122774184073) (lf 810731502253277208) (lf 84122774184073) (lf 84122774184073)) (node (lf 1531963) (lf 1004410480049553444) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 15570649130) (lf 1827023) (lf 1827023)) (lf 3375457))) (node (node (node (lf 13221666949) (lf 116559171977244) (lf 13221666949) (lf 13221666949)) (node (lf 1324114368157466630) (lf 139646433230876) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 112713432342661) (lf 107761266884616) (lf 112713432342661) (lf 112713432342661)) (lf 15906676909)) (node (node (lf 95117487743109) (lf 1144026463994478659) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040583345) (lf 7379535397975390371892) (lf 16040583345) (lf 16040583345)) (node (lf 1062970472097415308) (lf 8707664924895688933396) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 17249034477)) (node (node (lf 7748434236364146507923) (lf 864770299735310352) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 9371900864724097204300) (lf 101716973740197) (lf 101716973740197)) (node (lf 1630359) (lf 1153012775078117412) (lf 1630359) (lf 1630359)) (lf 3211559)) (node (node (lf 7969822190145161576596) (lf 900803494800850968) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126004372998078618) (lf 1004403883784994864) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892547) (lf 129754184122416) (lf 1892547) (lf 1892547)) (lf 3375481))) (node (node (node (lf 1677860873) (lf 1144021518340046878) (lf 1677860873) (lf 1677860873)) (node (lf 1333096279248764936) (lf 7379535385880762466334) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 15503843527) (lf 828750301762093068) (lf 15503843527) (lf 15503843527)) (lf 7449976881)) (node (node (lf 113809185431691) (lf 7600743184681767469072) (lf 113809185431691) (lf 113809185431691)) (node (lf 1071961176328683662) (lf 7822347327737772490804) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 647185) (lf 127554355986468) (lf 647185) (lf 647185)) (lf 14093884494345342271550)) (node (node (lf 117110136316053) (lf 774702701744455704) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416606375) (lf 1004399483322499084) (lf 12416606375) (lf 12416606375)) (node (lf 1007709) (lf 15570599972) (lf 1007709) (lf 1007709)) (lf 3522869)) (node (node (lf 10478164980977407000588) (lf 918821190502694940) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114341567) (lf 1099000916973879352) (lf 17114341567) (lf 17114341567)) (node (lf 15906709733) (lf 9003074055346641010738) (lf 15906709733) (lf 15906709733)) (lf 79169333723152)))) (node (node (node (node (lf 1597573) (lf 1144021517400522768) (lf 1597573) (lf 1597573)) (node (lf 106113677910161) (lf 1144013269854748700) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691389089) (lf 6493884492663606050824) (lf 106115691389089) (lf 106115691389089)) (node (lf 9076870068535266164902) (lf 130857722298476) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885804043) (lf 864793393975787578) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964941) (lf 9371900839435329765406) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044953874296242312) (lf 130851279847436) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 134705544077493)) (node (node (lf 3288473615) (lf 7526983229984559317008) (lf 3288473615) (lf 3288473615)) (node (lf 11289920812058490978322) (lf 954865382027067450) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 102762089264516544363790356) (lf 11946688562) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3195149)) (node (node (lf 10671546503) (lf 6641602569237720039448) (lf 10671546503) (lf 10671546503)) (node (lf 3825639449) (lf 1728672) (lf 3825639449) (lf 3825639449)) (node (lf 6510321749) (lf 1062977066549215270) (lf 6510321749) (lf 6510321749)) (lf 3457353))) (node (node (node (lf 4630618117) (lf 107213926793244) (lf 4630618117) (lf 4630618117)) (node (lf 3557138469) (lf 954873077803057180) (lf 3557138469) (lf 3557138469)) (node (lf 1614019) (lf 91268592222216) (lf 1614019) (lf 1614019)) (lf 16040943819)) (node (node (lf 24740957921293) (lf 105559559266368) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062946280693907620) (lf 7822284272944942678060) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 59928551661581) (lf 10738630676) (lf 59928551661581) (lf 59928551661581)) (lf 8523833403)) (node (node (lf 6493974569610265067656) (lf 9371756716550672252944) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 29140480991253) (lf 9371900858127027437632) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777875) (lf 140750240350270) (lf 1777875) (lf 1777875)) (lf 3522841)) (node (node (lf 101715094462601) (lf 7527109335172172431384) (lf 101715094462601) (lf 101715094462601)) (node (lf 11585104751532957909018) (lf 140752454975524) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 876645) (lf 17181261866) (lf 876645) (lf 876645)) (lf 3514795))) (node (node (node (lf 1006706695) (lf 139648916504604) (lf 1006706695) (lf 1006706695)) (node (lf 15503515783) (lf 7527046288075924013086) (lf 15503515783) (lf 15503515783)) (node (lf 117111747289221) (lf 134149546344456) (lf 117111747289221) (lf 117111747289221)) (lf 8523735147)) (node (node (lf 774698310208405636) (lf 116559172075604) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819193999) (lf 9371783757939645825076) (lf 12819193999) (lf 12819193999)) (node (lf 1071978770998051014) (lf 15570468884) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 17248919773)) (node (node (lf 29139004497941) (lf 7822320286348798918672) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573477) (lf 1144030862041153620) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288981) (lf 96768029491236) (lf 6510288981) (lf 6510288981)) (lf 3522857)) (node (node (lf 1269787) (lf 9371864807339775852568) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1004407182319927344) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 1044939578966261808) (lf 1925283) (lf 1925283)) (lf 3473785))) (node (node (node (lf 79791760533807327459983364) (lf 954857689941966892) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994736873683535806474) (lf 837756398552432670) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1646665) (lf 1098966279404814348) (lf 1646665) (lf 1646665)) (lf 7852679219)) (node (node (lf 10671497359) (lf 711647907975233552) (lf 10671497359) (lf 10671497359)) (node (lf 401453) (lf 1144013269855109172) (lf 401453) (lf 401453)) (node (lf 794701) (lf 792724804620124198) (lf 794701) (lf 794701)) (lf 140204310388927)) (node (node (lf 954862087250813074) (lf 900803493189877784) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819308695) (lf 14161133582) (lf 12819308695) (lf 12819308695)) (node (lf 1827037) (lf 17181212708) (lf 1827037) (lf 1827037)) (lf 3211583)) (node (node (lf 1279072873654419468) (lf 810742494416699420) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 17114325179) (lf 14966882372) (lf 17114325179) (lf 17114325179)) (node (lf 16443613413) (lf 134152767569976) (lf 16443613413) (lf 16443613413)) (lf 878296495001272336)))) (node (node (node (node (lf 1597575) (lf 878300893584719896) (lf 1597575) (lf 1597575)) (node (lf 105563922088080) (lf 927843783054671900) (lf 105563922088080) (lf 105563922088080)) (node (lf 141300197744801) (lf 78074452492296) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108541542600) (lf 17181868148) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11476770955) (lf 954870335869190202) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 7379508371979579588652) (lf 59926403915789) (lf 59926403915789)) (node (lf 99740291179273090748661770) (lf 792721504877281294) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1040503)) (node (node (lf 3288473609) (lf 9371657637358869921808) (lf 3288473609) (lf 3288473609)) (node (lf 16308936883) (lf 7600959383852160712768) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 127555698163768) (lf 134704470204565) (lf 134704470204565)) (lf 3162383)) (node (node (lf 13745439023113) (lf 7822194189957278826520) (lf 13745439023113) (lf 13745439023113)) (node (lf 532537) (lf 1004393987374891044) (lf 532537) (lf 532537)) (node (lf 6241820701) (lf 96768432144426) (lf 6241820701) (lf 6241820701)) (lf 3391829))) (node (node (node (lf 9463472261) (lf 107214866432028) (lf 9463472261) (lf 9463472261)) (node (lf 125906229502117) (lf 954875276826345500) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 6789194527430081380360) (lf 46734412161093) (lf 46734412161093)) (lf 9224444023324234301610)) (node (node (lf 80999653353768227677749252) (lf 918844288233209928) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879669927) (lf 7822338316140471222316) (lf 11879669927) (lf 11879669927)) (node (lf 130306960629957) (lf 90169885884436) (lf 130306960629957) (lf 130306960629957)) (lf 2056427)) (node (node (lf 792721505079378056) (lf 7600896307069098344464) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 64325255864357) (lf 9371864833728054919240) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777815) (lf 130857454272622) (lf 1777815) (lf 1777815)) (lf 3522845)) (node (node (lf 101715094446217) (lf 9371783742546483036184) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911276699) (lf 14966636582) (lf 105015911276699) (lf 105015911276699)) (node (lf 106994141370981130044981282) (lf 101166881374256) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309923))) (node (node (node (lf 10134560903) (lf 864780749256523806) (lf 10134560903) (lf 10134560903)) (node (lf 3825606695) (lf 6862999530218191224862) (lf 3825606695) (lf 3825606695)) (node (lf 8412634141899923931268) (lf 140753058725896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 17114718443)) (node (node (lf 918828891648401540) (lf 139651063988320) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040583335) (lf 864790090944610356) (lf 16040583335) (lf 16040583335)) (node (lf 8781650092016033906830) (lf 17181081620) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140754267570396)) (node (node (lf 46732801187861) (lf 918813495263854608) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 1004403881100640264) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288921) (lf 1153018272636338212) (lf 6510288921) (lf 6510288921)) (lf 3260715)) (node (node (lf 3959676955) (lf 954846690329395224) (lf 3959676955) (lf 3959676955)) (node (lf 69823216705567) (lf 140751649767472) (lf 69823216705567) (lf 69823216705567)) (node (lf 8929278100447367282850) (lf 1071984266475061296) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3219847))) (node (node (node (lf 84122371432581) (lf 94564442988588) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772000427) (lf 7600923336363444011038) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 91268860657676) (lf 128106595147973) (lf 128106595147973)) (lf 9224480056519836713138)) (node (node (lf 113810124955787) (lf 864770297587531792) (lf 113810124955787) (lf 113810124955787)) (node (lf 4362477585) (lf 7822284280641524072506) (lf 4362477585) (lf 4362477585)) (node (lf 6510157841) (lf 1062940782262845478) (lf 6510157841) (lf 6510157841)) (lf 17249067201)) (node (node (lf 1237015) (lf 83569326391320) (lf 1237015) (lf 1237015)) (node (lf 12819259559) (lf 1004393986301149204) (lf 12819259559) (lf 12819259559)) (node (lf 1810587) (lf 140753058955300) (lf 1810587) (lf 1810587)) (lf 3408193)) (node (node (lf 10551960982613777399822) (lf 918828887084204060) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564831) (lf 15839420524) (lf 1564831) (lf 1564831)) (node (lf 16443547813) (lf 140753059119160) (lf 16443547813) (lf 16443547813)) (lf 878304191582781456)))) (node (node (node (node (lf 1335443) (lf 878307490654584856) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 900825483422728220) (lf 319523) (lf 319523)) (node (lf 141300197630113) (lf 10738532360) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449976939) (lf 140753327947884) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 900827140743299136) (lf 13624270987) (lf 13624270987)) (node (lf 95119232770189) (lf 7084387488397454164012) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772278987) (lf 90169483231246) (lf 15772278987) (lf 15772278987)) (lf 17114783975)) (node (node (lf 97316511015053) (lf 774698307187736592) (lf 97316511015053) (lf 97316511015053)) (node (lf 16308986035) (lf 7600977398250670227520) (lf 16308986035) (lf 16308986035)) (node (lf 9002984002601856041108) (lf 12751994942) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326223)) (node (node (lf 10330573028832560988180) (lf 7084360455804573614104) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416622745) (lf 14161313828) (lf 12416622745) (lf 12416622745)) (node (lf 1810637) (lf 101166478721066) (lf 1810637) (lf 1810637)) (lf 3359067))) (node (node (node (lf 10000375941) (lf 109964249595932) (lf 10000375941) (lf 10000375941)) (node (lf 1026915284114751620) (lf 113256140750876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 97865662087176) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906726093)) (node (node (lf 81000834017453136398098436) (lf 954875282128011340) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12819243175) (lf 954857685445673004) (lf 12819243175) (lf 12819243175)) (node (lf 990904631520952460) (lf 9002776801278559600660) (lf 990904631520952460) (lf 990904631520952460)) (lf 17114816699)) (node (node (lf 10134659219) (lf 7379562399781945344016) (lf 10134659219) (lf 10134659219)) (node (lf 11363716797751741530148) (lf 1144024264971386952) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1827015) (lf 140753327358060) (lf 1827015) (lf 1827015)) (lf 3522847)) (node (node (lf 119309428072601) (lf 7822284261949826400280) (lf 119309428072601) (lf 119309428072601)) (node (lf 102816351084699) (lf 14161362986) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 1153022671488221232) (lf 1876163) (lf 1876163)) (lf 3457393))) (node (node (node (lf 11208351879) (lf 954849988058832926) (lf 11208351879) (lf 11208351879)) (node (lf 3288637449) (lf 7822230222052832739358) (lf 3288637449) (lf 3288637449)) (node (lf 5302198343) (lf 81373255860236) (lf 5302198343) (lf 5302198343)) (lf 16040911055)) (node (node (lf 9961376916589078724614) (lf 6641512492847125954576) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1071961176731369638) (lf 9371846808334429126708) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 6510207049) (lf 792723705108496420) (lf 6510207049) (lf 6510207049)) (lf 2089087)) (node (node (lf 117108257235091) (lf 954842292282884112) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098979476296319124) (lf 127558315212808) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14564368585) (lf 8707691955289546227748) (lf 14564368585) (lf 14564368585)) (lf 3277107)) (node (node (lf 12550627475) (lf 810734797835190300) (lf 12550627475) (lf 12550627475)) (node (lf 12953575611) (lf 14966784056) (lf 12953575611) (lf 12953575611)) (node (lf 7315693605) (lf 104465550524466) (lf 7315693605) (lf 7315693605)) (lf 3408255))) (node (node (node (lf 684626317392527492) (lf 864790095440904244) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15772115115) (lf 900806793335734302) (lf 15772115115) (lf 15772115115)) (node (lf 119310502109321) (lf 96766418878476) (lf 119310502109321) (lf 119310502109321)) (lf 7852433461)) (node (node (lf 13892706439) (lf 954842291477118992) (lf 13892706439) (lf 13892706439)) (node (lf 12953460909) (lf 7822320309438543102010) (lf 12953460909) (lf 12953460909)) (node (lf 696403) (lf 11409817642) (lf 696403) (lf 696403)) (lf 3252619)) (node (node (lf 2080563219) (lf 6862900447727854010392) (lf 2080563219) (lf 2080563219)) (node (lf 1107989974287270038) (lf 1004407180440879124) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1728715) (lf 1153018272770555942) (lf 1728715) (lf 1728715)) (lf 3522881)) (node (node (lf 105014166282383) (lf 1144008871808172060) (lf 105014166282383) (lf 105014166282383)) (node (lf 1581121) (lf 16376291444) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 134153170223166) (lf 7449927719) (lf 7449927719)) (lf 927848735286345744))))))
set_option maxRecDepth 524288 in
private def p33485 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc2c98fab829207a27d4c5611e8d3c362bb856f1e193e9e2d08ed71f053e9603e8e4c9f4739243e44fa180ee01c40114f9f871a3e7633f86a89edf0e847b7476b8fb21daa7cdc6571f2d3bbe27f858f185219fc7774f999e0a1f1a7cbc69b0d3e175a7cac5610a393e4e33c86a89f1f1f347c74f918c32345a7c7c7ab0b591dfe3c0877e9f1b1acc3784f8b8d1a167436b4f8985fa102a7c3c151033d3e161d181c29f0715542c985ac9f0316ac1fa8e249eff059c28e4f7d8ab21aaa7bcce511ef13dee0788e3c9ef30fac1e383c9063e3bea7bbc6070c293dd60a781e89ee70c0c2114f718bda08f27b7c1c7039600e47b64f6b8b563daa7b6c5ab07ca3db402a82069edb16ac1f28f0f1d8207640114f6b87c238927b4c0f31c793d9e2c98ef29ecb03bc10d4f638c9a0b8a78fc7750efa1f743d787390f5a3c7c0fa473f9de605ec3d881f50f021cfa7b0c3eb06fd3d7e6888d29066e338a7aec5890dad3d6e2c985571de6067c7acc7ab1eaf1f343954f558d721b5a7a9c7750efa1f743d787390f5a07d42b485ac9d9b3b340fa4ec99d921f6a7a8c5ab07e23892761c5ab07e23b0a35dc6bd0d76175a7a7c03f02d6006406a4f4d8a0a1aec33b4f4b8b521afc1fa86f49e9303c42684f478a02166c28e4f458a0214727a1c4430a313d0624c84be9e7f029c0f54f3d8a3a3cee0a4819e9e73140428c4f378f5e1eb279ac6251d593cce0ea81e89e63067c797c1e91e5b3b543944ec583a205ec76281f49c6338c40cf408982f63bb2043c087000e0222795c5a907fa1bc2794c7391e4f1f743ba84069e4b1804791c5e70c293c861fc8e009e3f14942d64ed386263b4a78ecde51ade335c19481b31be13c6e32b865d0bad3c661fc86f09e2f0b341e14f1582a21e6627f87989e270c4c1e14f1186260f1a770c5a31dc13c3e2d583e51e1b06441014ee18b5a1e9c3ee87390fb63b82771c55309fe3b8a785c4051e131eb43d7877c9e0f1e9c782c7dd0fb53c0e189837e9dd3055c7744f0187da3be62d58ef89dff1e9c6144efd84963bee13f85d69df306447124ef784960e1277ac3e306fd3bce2ab85ac9de31b8c3ed87dd0eea1012777ce4b0a213bb62d283d103ae07d2775c7a918513ba62cb8ee789fe153c2888ee59c9630a2771c511033e1e5c3ec87289dc307d429586e29dbf0fbc37847998a221e643e68edd8e6a07a276dc189038d1cf63d7873c9db30f3c0fa4ed79c8207a276ac7d90e653b4e1f98ec69da31aa4767c7ad0f5e1f42766c4051d971ce4764c7dd0ee93b1e0c486a106fd3b160f487390fba1cc2761c1851c493b060ed82029d7f166c221851a9d7b0e642ae81a08c1b1834305854a9d771afc75cc6a10de13ade01f80d49d6b09dc2eb4eb38fa21cb63d7872c9d63025c0674eaf849639f2756c5e70c953aae08f80ce9d5318ac04b82a30501035e050858a81a7034c00480d69d4f179c752c6070c253a8e2dd85c30c253a7e1158e9e9d43188c74e4e9f82860d447314e9d811e09ba74dc42b095e1102259c58b182612cc06a4e998ea21d023c5c7a50f153a5e06a8e95896a12ec2c54e9388c61232748c1431d1f00fc0b54e8d8c4218f2745c6030bad3a2623280229d0f023405e443f8856142c21f4e858c0a184a741c55f0a953a062f386129cff011c28b81729cfb17a43094e7b83c2077c0114e7987be0f0a387c7d70e1d39de32c85d68df71bec0024e7583be0f1a3e1c7c50f75116e21784b908b51ef621585e10a1611023dcc55f0a391cbe25b84b10b151c1e383872e8dbb161426146d58daa15d436e4789885e116a340c42b08821a043c487bd0f851d6e11280490bf209023a4c6010c251bfe37f874884db09b4310875b0e0b16dc38287b884db18841364e738c4e18a42c54e718bae008c12785d700461a8c0c983828ebf0234143826a8ea71f5c3a9430d827a0c32380c7010ebd39be3a8870c9cdb10bc02485f908ad1bb637686f89cd710bc02485f908b11d463ea87509cd318ac32540038446000c18744c78a6e0e0a260c4c70ae61302389c7a50e25399e3888e658f8a1e1a731c6730649091e10f82469cc3089402485f9047d1d0e3e287429cbf18d405182808f6b1bfc3da85b69cbb1f7439c4e5b8bd6184272cc5f10da5395e339834f0d2125364a684f909d6395a4a6ce591cae136c4a64e5989e6139c5994e5792aa13844a54e559ace0cec6674e538bda18423e7c0a30b151e3e34b86ab08121f2c3e687788c371f3c3e0878e8c33186c2dc86189c6f09446154bd38b4e38da23ec0970536033a23bc47d08ee152a5e8cbd317a2152a728c6c30d82175a317ce2d0412123e0ed80228913123c29984888c5b18bc316858a9c9f158c0e44e4d8ac6072a725c7a91c931f643cb4e4783b60292722c1e71c871e643e687349c831ccc3ec87a89c7f128426b45298a5614a43714e3d8b4e118424c84d09c771ae471cc273079138de23084d49c6b1ae436d4e338b521a8435f86f505a60f22718c7390fba1c9a717c5a503ae1abc0fb83c58dc61cf43d787e2839b18d42c541c3839a14dc0e143c3878a16241e14e2d831607641044e2b871a1012714c63f0c8a175a713c6410c8e175a712c1dd040531d63328e08985316842a7858f0b59304e04a80990b15009e614802d004e304a614cc75004a30a2711c03f01a1) (ReplayFast.packedGroup 6 0x2aa45268593202e2acc35081890b52409c2b1807d08c212342a584870bd615fc309865b099d3c662d486a11e31405e2aa86af07ae3b82554cab115522acc48d8ff7830a082c7fb4f498b5611847a44ff78b560fec7fb500b8b56402a34cc5610d313ae62d583fb1d71402e1fe82029f1f0324011450f89fe143a554c697156215547c786ab070e246c0c2820b09ea3e945544f8f8b26168c7c787caa00316ac7fec3cf1fef03bc10345198a323d0c224864a9feb053c805840a8f1f0be47d885250f1d3f3e33f8ee29f6316947d84fcb8b4a10243ba87790fba1f3439c87cb03ea3f1e29586aa9f2b3b543bb4f278b4a0f5417c8f950a4a148c7938fc69f930be41cb84089f2b0f5417c83970f1d34162cb8fec90d708941ae4799808a05b23cbc15703d11a561ae902506bd14760ab879884db147435c886b0d2a21d443c87970b5234141e786a10dea197417c826d202a0c4c7e5857707860af468386130bce3fda136c6950f2e14744358d05079e16a435c86a10dea198455e82f9072e07c41d38a9b08161de43e687cb09c2136c55a8ab90b3e3e542a68563042a09b27cacfc90a461ab433c867f1f293f2635586a70aa219e47cacf43157d34162d4887910ea1ae47ca8a9b0d420fbc18986f507863f2c17c82bd1a093e560e883971c563b343bc85250a563dfe3e687cb0d551e5e28e886b0d2a0e5c43c887503e22b0c1ea879715363e544cc831307d640540ef81e11efd3e561ea8697072e16940bd855d1fea3f1a7bfc39f1f9e344a3cbc3d50d2e07447158ef11d9a1ddc3bc85670a4a05ec3ec87cd13321ccc3cb87cb03d2405c3548149157e19e45574703800a1e943814ed987de3ff2769c3eb042e34ba68ac59303a21cfe2d2873e99fb0c4c1f5901503be07847e446998d1a3dfa34ac51d1da621aa136c397074a197413645d982f6067a136c6ab1a2e1a6434a86130bb2179c2f585ed1a323454670842b043a09b467e82cd057a33c41288d009da716948004aaf8a0216747ca4aab8b4a1a4c2958ed906fd2a5603381a090d714740f88ab1203e085443586f91da6164c2aa85a50b5a1e9c3ee87390f521f643cb87ad0f5e1f4481181d10d561ab4295867903ea0f3c27a8aa915562abc80b8ffd15292aae2b18f4309de2aaa811c5770b3a2abc80b8a951d770fbc80a486b8aaa164c28e85a50b5a1e9c3d487ad0fba1f643d787390f2e1f44435902b0d2e3aec559486b90d614740e885770b3a2abc80b8a9520461aac35283870cf21b54189835f06ba058c2f9823ea0571ae480886a49d7716a475d502987d6405280fcab1203e246e27d891aa04313fc0a48510a03f2ac42aa85930a3a16942d687a70f521eb43d587dd0fb21ebc3e687390e661f443959021132640a403e901f00fa158c0e885a50d5614ac0f980d9031207140a481e7014e04c2814cab1204f13d45544ed3870e0e447698a94a04b011411f50238b4a14ac0fa83cf202940860bd839b1fe1407e1c381891c9940760c4854aa03701f42b190198312071280bc4ff02ae19fc2884ff98f961f347fc50158d723c420d1c037019d066e0d185250335404e34b86aaa02319e436b4fff8b423ffa807c56b0ace07a2806c33303d1402e0cf8f570ef1402627f855102ae19fc2cb85109e8714047a14ebf8a023afa803c5a107123ffa802c2f908153c262d08f831e1238aa7f5c44509811efe3e087be8a3b14747f58a53149a400e2d09001872e3ffe7c1891985f224627fec3131d8d3fee22485189ff31de42054ff78d161b6a7f8c19f034205240a7815100da2a545578aa90f7314042ce868d0f713e4e1f68e25832207742d58e251eca08227c3c5531f0d3dfe280859d1efd295616583828a3b14745598ac314aa0e5c2d08f830f5a1ebc3be83f11fba102c17b80ef124114762d186971fe20e5c1f5851d14a615547f98f828a3b1a5c2d186b903ba0f1c1e4822b1fba3c0418e83131eca02741cb820b0a3a0bdc7c98879153603ec15d8bc9004636dc0d981bb037e330c61c815700d62afc55a859d0896146a7c9c2f7072e3e0c48cc7ad0f5e1df4205451d923e1fbc48c85551f0603ec76887ad004624743d781650a0216742b087d11f2614727fac7dd0f8e1aaa7f8cab11fe229327f9c7ad0f5e1f443554ff183ba164c2aa86970b461ae42d687ad0f5e1f441f883c706262a547f7c3910d553fb60a881e89d9b16947664ec7873e3b1a765c3d102f610147658eec9fd70fbc0ee8e331fb93fa61eb83c58b460f127e2c55d1f893f9e7d186a89de3168c7784fe58bae008c7f1c68b02c60d7a7f0c3c30d1f0b341bd46879fbe0d7c343868f0bad3f7e0b4816100453f762d5819103ba08227edc1d51ee93f662a3854506fd3f5e2ce86da9fab12642c54fd382be008a7e8c36306ce0d827e7cfc9042d3b462aa8c290cfe3b427e6c39f04353f2e18983c703be07840ee8217042a3f260c4839f06f60dfc29a8fa1049207240b180229f8f1ce43ed81f50ad61b8a7e2c19f1d661aa27e1c1570b2e19fc3cc4fc18ca6349a7dfc3131f7b0f0c1bec2b706f70dec2a4837c878b0f140fa4f8d8d420f9c7c64fbb8c32348a7dcc1891f6f15840e34f8d8b521bdc7c64fb58aea15dc1e34ebb87de3aea7d9c69707a63bc27d8c1f51d961022798c55d0b2e05447984faf9d92101a7d6c7a90fb2)) (q (ReplayFast.packedGroup 6 0x153c4cc474584661e343a250d78cb619542eb50d58be2115a869c1d103e94346236854aa19f055c66b50cd9f461a92296c52d0fa1432e76f90c99c8216b2863cf370b5943160c38082a187024c06750c18f261aa285fc6bf0de942f60c481caa177118426750b99c52407c36950b78a92071a85ac5870985414e8298510a16711642f884c281f7082407ac0f501f6008a84bd0970db542c61f786f4a15f0c7c33b50ad8cc2135a855c5f90f1142a62a481caa14f189432550a5879e07d2851c5850db5428606e87a49fcf3f9c288509f87ae408a84ec04308ad426e7248510a133064435083fb06fd425e2c284c4a12b1a841fd86f4a12715ac0f34f2b8d663caa844c69721114246009816aa11f407c2c550218cf24082846c393033e422e29586a8a113194c3705087807e033a842c49b0bad420e804867f1fcd420634e83170ced41fe2b586e2a0fb09f41e4507b872619fc0a98fc4a0f31a5c370507783ba082283ac01902d541ce011904b831a412a838c011010141be357906d8d2e1b8a266c62d099a128a835c46109a141a635986f8a0cf127425f5065807a1152831c537041141861fe8208a0bf126c2c5505d81260352719c1931c65416e07984d2a0b303cc09b505782f607440f950559e0e16b2829ce490f5216b22b6c56d0fc541460c58022a09f161c26b504d8d1a1482825c315028d41262fa8456a08f029c06c8130a08b1264267504381b207ca820c18b028d405e3468f389feb148473683629f071c0c3ce4f6d9eae1e4c2ae8fc71f0d3d6e04b80d49ea719e42904f1f809217e41214f1586260dea762cec501753bce0778fdc9dcf12642684ec5800a1c424f9c26d13e53a7601c803d0a353a6e0c9805b0a9538de07380229c6706340114e2f8ac23bca28cc5010a311f761c58ff48a3b165c28e47d983223db23ebc5a11eb51f562d08f528f9b169476247cb8b2e3c523e2c5a11e3d1a062f086808c5f16ac31747c183ae405a3dbc2f91bb11ece2c78ee68f5f0fac71947a587ae38ba3d1c5a11f051e8610f8e9c8f3f177474d478184b238da186c22306191d7e110875e83ef16940fb430f84460c3a188c223062109be110826e84d708841354271844209c221ec42b087910ee215843a887310ac21c444188561102119c21d0465144627f85108a1b13fc28646e38b461b8a0f9c5a503e51b962d186e48dc3168c370474f8f021d3a3b3c7810ecd15b63d7856c8a5b1ebc29640058f8a0012384c7c50e111e163eb87848e431f04390474d8f9a1d323c9c7cd0f951d963e687648dfb1f6437e47638fb21d8a3c8c7dd0f211da63ee87688ee71dcc3c9478d8ee61e3238ec7a50e3916de3ea85b68df71f5437d47178faa1c5a2dbc7b30b6d1e763db85b68adb1e8c2b647918f3e15b237ec7a10ad914b63ce852c892f1e4424b40058dfa001281fc6971fd31abc0eb8fe883eb16940fa503d80320c927a1c55f0b363d0a81dc18504051b9e2d186e69ff716747fd4ec18b563b023dec0330f793a861108ea09caf17dc72b4e638456398a71fc5a71c7d090e1128242848308941204453885e114a22cc42f08b119de2828676828f141c0a3423d844a08f211fc225047d08ee112823a8a431404290451b8a02146a28fc5010a3d128e21984a288ab10bc22a4457885e115a268c5a709a111b6218846c850308a414044d38b4e134a267c5a7099d13562d384d489af169c26b46f58b521bd2379c5a90de50c961158324840f16ac10342018b560802101c5ab040508162d582048de316a43784fdd87da3f727a6c69b1e993aa61148ea89cbf08a472f4e2d8b5638b281cc183038940de01e807ea06b06441fb82098b560822819c3170bad40c6231854aa05f1184246502d806e01fa815c5c50c253fee28086891ff53f3e0a98fce9fe3169c230854a9ecf0ce419d8d5a9de7071c0e5815f1f411f0e23d854a8f0f1f0c3c34edf83a207a23d6c5a90d7e3b7a395c5a11de61eb43d587af0f9a1f443958ab281d316847b340e381c603a40114ab38aba0e6c0368ab29d0b122424385e91d0916b62d085ac9e7b3cbc0cd491b8aba0e6c036873983421cce75986aa8a9b0e7c0b38fb884db3fc439c891b04da0e5c5528f3d0a9a0be44cc840b0eee1de43ec87cd0e661f2c3958ffd0d5614ac75e8abf00da157c55a4f3d923609b439c8ff1154a0e5c17c840b0eee1de43ec87cd0e661f2c39589991ffa2afc2ae85010b3a1aac356852b0cf23cf2811c5a502f607d27fec59702a23cca7b8c7ad0f5e1df4764c39708152ac61128f708e73246c1cb891b20460754558900305f21acc2d48739079e0f4452981850d421bd43308abd09ce247c1058ffc8e73102c3ba87dd0e723b24529902b060e0fec6e04ec99d923bb2815c20b07f6347a813c1491e892ac648d83971236408c7f88ab0a04b0f447668ec98a4a3f2a201cec90805408e7f8826d15493fc648d83971fe1407e35b86b50bad3fc67ff891a9f6715dc2c486da9eb33d640cd4ee18f623ccc39bc7810e6d2ace7e381a095632aa45614aad872e2aa62d186af1f652a7e35587c70fb71f742d187db0dc51d763e2875c949b164c35781d507ae3b8429289938a460f1248dc91b1562264c2d0839b0aba3d9c3d687ab0f5e1f343e8872b0d5614ac7f8491b9562246c52684e3155929361368a9f03aa) (ReplayFast.packedGroup 6 0x465e01b811b232d2cce2778b32a3eb136c2708b349667138c27a8b32a3e7113425e508f8b3e423a8f8c4810bd600f422c51ef8282026c01151ed93723d0c4dd51eb83220f941078206a3d3158403b81650389479e2c98f0b0b59479663f8d4f052e371a8f1c03d0bd6120422b51e18c5617cc150864aa3bf0a7c02080d49c5b1a5c71651dd8b3a167c3c451db88de18428ecc00d0036033a8ebc5f10bea1b528eacdcd1ade0a4464951d38bee0d5434851d19b4e359c1428dc4a39f359c64582911b8947362cf86450db1472e6108cf504aa339a8e4c039010946ce8d98d6ea35b47248d68c79051a31ca8d6c28f235947266468d69051636a28e3c5f30da94716004801902d9470e003801302d9470600e800f01a946fe0d8807ea37b00ec8ddc5f3047d22de8dc84f509de22da8dcc8bb09c2232a8dbc3a91b5d46d61068202a367324c1458daea35f17dc11e4935a35e02d40578934a34f19fc8d351b1a20e184a8d7c8f5016628528d6c2971a9546ae020823aa353304c8434e598b3a1a2472c8f38a34f40240ab879b0ece0d127f9c5551fe616b2720ce411fb54696177822f19bd468e6099177019d46862f9823ca33f00fc0b941ef8b3202d40f641e583ca15a40f748e589f613bc472519d8aaa16b28cdc1491d7d46660219197812603428cac41b1a05464e33c8f42a323025c068518f808a14828c6c0450092146a8c5c55d033d460e79c91831e89462671386d8a30f077410951859e8a3ce40a19183808e05aa7ccc5750aee0f22716c6a91f321b820c7ce2d031e0824317858708d213420c7c547031e13448c0c4a1004545fe26a84d30a8e45f62c382089d7f157c75f517b841e038a8bcc55f091945de01f80430a35038e8b180e3091f458c1038205031e123a8bac0e5225303ac0114f9b808244a2379c6bb0de31bc47cd86f2a2e7155c2d6511b841e446a8b8c585097945be1f081dd078d45b60ee8204a2d714dc2a3848aa2d310f43c28718a2cf11a407684d0a24f103c89351659a1e32bc1978ce2a2c707640c58202a0a7163c829504183b241028b0c17b2231457e13982b0a2bb167c8adc6490db1456601b80d0a2af19e47e250838aa2420a8aac5511f85454e13983c2a2a31ae41e3514f829e32ba828c18f20a1446e1f480ef040d14b629686aa8683446c1a0514d87d2081a8a5c0b10b3207aa8a4c4a30b151af614082d30d7a1bd28a3c7430e21450e16986f4a28345048a291431b2d4516142829118f1450e1458c7ea283353c89dd13b1a9544fe14282931b5144f61468dc6a2770a1c6395139808a44de2fb8242a26315548984e3182f638c481151359f321aaa899c5670b5944c62a8855d13ad44be30286030a9544b62fb8690a20f17a4883512b9c2e37941988d6ea243448469451298be60aac1215127882234aa892c67f0b2a3f9a891c55d0f263d5c355852b033d4486687833119c5447e1ef8e38a23b09cc156427b84f6175a88dc7670fa53b7e2c98edea1fb164c87e87a2a233053c3eb511783aa07aa88ac3dd06263ed2886c7c11321392e72590089dd70e6c88641759daa3baa0b7c175001605ba889d0810bad44460a887d6a1b7040471e50d980ce3cf2866c59721fa30a27dec6af07ae1b8c3f087930d492476866851090e30bec6e2486f87ba0e747de40a9a1b627cc86c80a9157e3e34560886f15462934528820f09f62472437cf8d15821a5c2c985ad0f561e4c4cb886f14a2441454c83930d5521be4378871132e05ec8858a99221f053c1c987d6a2170f741ce8efd86261e641bd83c30d0a19ee3458efc815327cc7c690db21b202a44cc899b18521ea43d58e490f2640244c7867b132229344bd820f09f6237233dc39d1f1a266c34b83dd0f32193e33c86a4815327cc7c690db21b2193c107910b123e2b0c1cd869702a2165c7f3867f01522a6c8828aa481531a5c43b887302a219ec33e80a9221b019c0cd40a98d5e07542d1859709fe1c9c3948f050f223b5437080a903cd442e87590daa2130104067464fa1b627cc7c6864f21d6294c561817b0d2e41ec54d839b02f607440a885971f0e3b8c39386791cba408c84f83cf0f322a92875c39b18523db43d5464f870e0e743278a5315862a6c0bd90ea8c9f054461487d70f5205ec72490091491125e04e8022815302c405486530ca2193c3da8496a20f179c36a510587ca0e747ee910386260dec16583c28b6f16dc3c1510182a2165c76b4e419c8203a287fc1510b2e03a487ec7a91daa3b7a76bced701d143ee3398690952b0e6c54a50f98866162a87ac3df0845436e4fe90db09ea27d2879c24900453c0e29b853507ba3c0a86dd0db13f943ae34b907aa1b727cc7c690eb21b2259c4fd89ff0b1e30a43d387a90f563c14724879321b6041410983e5032243cc288815313de43d487bc1dd202943ce0c883e521e643d64f886970d5e1b84326865313f20404230904f0411436e72e89ff12ce436c84f89f121ca43ce1ee89fb0cf21e6433f89ee8f330c4c80a835f06ba05043cc50f18be643be0208242a1db1a5c35450eba1b23e344fe89fb18521eac3c98387202627fa874c6250bad3ef61898fbd0845439e733843ca1cb0e6c35650e38cc21bd2870c0dd03e5437e732843ca13f075c84f50dd87c6108a86dc8f1041e277286cd0d9132e155c55f50d98aa6))) (q (q (ReplayFast.packedGroup 6 0x11b26bac1dd0b561ae42cf858a98ab0c0c09c4bd9885e10c42e385bf0abe2f62604c303084130066f68e11066e35a25fec3df08412fbe2e385bf0c252fae1d1842097cb0f8c1724bd98c2612125e1c5890db12d4e62a8d9104aa35d23c0cb530f02351412f8c30974f0bfc86e4ba183ae2e661eb8b878dc62e0e29581f496ef0c1421443bb8776162a5b8cb691b420a4c6ca4b69850a0a346de4b678d721b625b2c5a90a0610c45b0c6a120392d5e217843100fa158c2434b539876354c12a8d7c96a306441c14aa1853a192a1d6c3992315039e07384a109a10eae1d6856b07551f2e2a987ca94ef0e74210473f8ace15ac39f4a4f97962fbc5e0457987be3aa22a0cb2b14ee15041ce8bb08a8315e453b854116562d4c20e8a4e8af329dc2a08578949f2e0c5a88b8a8af32ebc5b0825f17b11506595839d00b22d5c1138b2b14ee0ddc2a085a90a8616ac8fe860707c62f541bf8421062e2da4753857923c62e9c5b28aa11576293c1eb8b668af315e42b784c296d30ddc2bc856f006e049c0418481019e034c00e8e2909792d5e5958a77172e2f841ce8b5323fa0f8c900921317aa3aa4171445b808617c422d4b2b94ee2f2c5958ba114ee0ddc5e889f316562e5c1428be117823aa41f58bd496572e641bb8b57165608fa5abc5f30bee2d5a595c04500762ddc5c84a7794ee2f3c2098b9094ef2fac5e88b8714ee16a42d38b2b09c62cc253bcb8716e20f3c5e8857d0af62da416182b707922f0c53b8c0896d32f945c383cf17a215042a185ab0ade14c41c18385073e0d241a58f45042a2da25f2cb87079e2f442a085430ade14c41eb8bd507060e1457c838706920d2c7a2869715ee2f162c78ff2970f2dc45f282b7170e107c5e24be5879e2f925b8d20f079e09a45e883770a82150c4f98b7107060e141a38bfd05ce2d6c5d0920105162db25fec269174248746004b7197a215f42bd83cf04d20f2416182c116e230245fe85a70b5229dc2658b2a94ef169c2d583d70ca629da604c5a715f2138c57a4c07869a0f1a600cbc1051a2fe25dbc6370bad2d6e5ad8ba104aa2eda5a8c25f16a12fce11482810b9a008a5f7c28517412f8e00680d497c32fe45e5829317412f461ff8bcfa43e30125e3d21f0db12ef602091ba96cf2d9c5e74bb98bda2e96020823e973b0f541e889b6973316ac90b43118cde0c425cbcb6d17420a445e54b5d805a09b45ae4b7f83ae408a5bec5ed16e92dde2a185ab0a62482a5bac03b047d2d7e2e1864a96af15ec2b786da86ef0ddc17f830124092d562be857b1c710dde1bb839d06ee15e42a085430ade2d7c8fe8bb1044e181c5a9805907c60dfc21083151d020abc15a8275006e049c011842f097a03425a9cb5716a62e641308b5496a7098c12e8b5296af2f1c5ce825f16ad2d7e1bb8235046e0f8c5f282490a82150c1bf8317062a489c1a6834f16ea2f2c12584211d32169c2d485ab003a1734309866316be0b8c090810296eb089413b8275053e0a84738842f0ade15e42628b7d16da30045fc91f917dd0dde1bb8b9096cf2f8412e8ba496bb451c119437786ee0e7c78843779e220ddc1cb8bde86ef14fc2a185ab0a620ddc42b885916ba0724901815d17a20924075806296bb16ac42c88570afa06c48258b7486ef2d9c9038bf3179615042a18b7704560c541bb8be1070609741318249174a2d74913834f069a2f448f888a918122dfc2858c0696ef15042d485430a620e04113824916ee07240ae8bd11076224445a8a4d11612dde2a1854107020924113857d0b5215bc29881b120962f4444888b511621f04217858f0a3622a21bbc5430a6208ac1bb8315172e489c1a7834d177a07245bb91f124362f8c12b8bb8a437142c4548b7596ea480a126c5c7049a008a903c273240d2d9e2be857b079e38e42d58b672436485e1cf921696cf0f3c5b39228a1e709d487952298a82150c74c922906aa0d2c3458685070a089c12585d71c4e48ae13b82aea45315ec2d4856f244b1be436b4e998af615042a1856f07060dfc113824b062e389c36d834f0d163ad41574bd18afa15e42a185ab0a62085410b8b750392058c011827501ca03040524b758afa15e4093922496d316ac4f18a79130205445ba4b678b5216ac44888b507ae21625b2cb6516d209742558b6696d312ac5b44b6589562d925d3c53f0a82150c2988ba717a209745f146ff8dfe091a2d8c7430eba08cc2d8830e97673a641194bb1972e2f1c5cc825317612e5e9148b9704ba2eca914c25704a22e728fcc50b095e47e25bcc62104dd2dde5bc825716ed1ce60bd8738a41f301420f8b9097cf05748254be58a82150c9074bbd97ce095c5de4b5f96be098c5f24f118b5608525eac57d0af63c425ddc03901052ea65ea8bbb04a22ea2913c56f0a620d341a78f44a437486c5e55147a28e02da912c1211f4209d405252238b1e1f02910c08f04dd487e2d486f8a403169c2d59200a43b484c5f952018126480290dc40117bd4866311826ea403046c9005217842a2e4290ac0590045484e30085a70b5218943315211873e072a907c39d070548360e8859303cd482e0e48214a4131a5c3d252078afa15ec18983caa40b2e44901c5ab042d480602a8102a3fb47f45f251ff866a35b28fecbd504ba2ea28fdc08d04dd47e646088bf004547de18182110841) (ReplayFast.packedGroup 6 0x4d9624e9344a6c74d4c29053619daa3b7a9afc6a107de42fc1c282cd07994d76804935b9f464c129acc4870bd6184a9abc27d05cd4d562f885ef1e714d4e0a48edea6a313645114edd9eda3b729a7c03f02d94d3679685d89e2f0fbc18990bf1e2e0e129a5c22f19c14d26395896c95fb13d42718afc967313d42718b38a68f08bc6ad5345888612fa821c1cf20854d0e02a80229f2b101c7ca81ea9f5f3ebc7945341a26641b290ec1df24394cfe072812ea16742cc25f533d9f2a1ac62cc80b503d50eae38183b107561d84358830ea3cf0f448f3473d83ae1cf293ac1f30342036493a533b889a148299cc49909854cde1fc89da9db70e7c76d533587e6454a999c2f1080d4cc62f28232a65f02bc0f5532d87d6454a225d17701a1012e2258e9d22ee463402553219e364b9275dc3131d760f0c1148e7aa47f15541ea869702f648fc39f83c58f4e4c841e252e983d607cc20580a725d14cae1d28d1ca6533d0c221807d1d094c9e0658138a64b052487e4f1185fa03747884bbb84922eea991c49b04fe18da990c5690b594c7e33f86a6a63b0e3498282f91ff14c6e51b815312e1422e292908aa633198497253178b3202c40f593159daa1ddc7c4531387f2347a988c3d507d634ba28ec5510cfe074428e530f872e3fca986c3d108094c2e1e88e2a88130e5c17b8408a6131a5c7f953078ab24bba982c3910d4d4c0e350929187de4a42980c39115a14bfe0c392a0a0631a8c81852fd969e1a6457752fb8b4e1184282869d0a954be674e81c8a5ef1a8497ac3ef217d409617c839720494ba606c92e8a5e71a2c34285d69d9b0e340eb83d125d6149476652eb87a2075c1c68e2b1d9a4bac3bc52f18cf21a9a977c69703ae0f5c35792b320da1f7c3f0876b0f261a9419683aea5db0e3455450c18d2e3ca47f487e10a4a4302973ce6d25ce115a3e7c6bf0f9e18d61e484a38c6a128a975c79321154ba6174812e9d1310c474452e78be20aba967d01f259d4b9635083f90de94b8e1428d6ea5c30be481252df8cf2439296ec6db2102389a96dc2eb08154b6634586851e354b5e0c992a0a5ab1a247a252d38d12191c36d52d187d60b9291ece5d1e0a48f2967c6d90dae1a0c71352cda07e2cc2965d2cb15f20f5458952cb87a20f5c59852c9965a0f4458752c793820f444da52c5808249c2961c38d07262702960cd5b1bb60cbc66452bf8b7e171c30852bda25e184295dc5c10b92184a95cc5511fcd4ade0c48382a56b0e0c1bd869d064934c630c8d30a157012485552b38d2e1abc1eb8a9ea5630d4c957c04504814ab60338738a557088411183b2a553011493952a785f636ea952c14306494a8e351869d1c4d173e2e085cf0c954a862328da0a53f18ac140529d844a08a4156529b9e0a41b2934c6f724d13fd63468ff4a5330bec6db526d8d5649b43e8529782860f1a6fccdbd0cd237e294ac39b131d4a4e2f98240a523198485f528f85fe494a946c5350a6e0dfa7e2c17b1f894a2e0bd83930d2e3f12944c05500fd4a1e2fb9285854a2e92941c2fb12594a061cd8391134d49fe1bd8383031a0c9293ec5310b1549ee2f785f10a4149e617f8420a4ef15442ac8b3ca4eb019409b52738be6090a13cc279079149c62fb8240a4df0e1c211526d8e5a1762935c73b1eae2a52934c6b30db1499e13982e2a4cb0f8c70052638d2e47e2930c5a708c2368292fc27305bd497607f8022a4b7161c2685259845e35ba92bc2350569131e29a84c6a4ab0f5c837525387c61082879c2e521e60b8a846c5550b5a1eac3c98f572119039e23080e6a4a30164041524fa28e1e02926c3c306ce0b7a3e7c5a90d7e1f3c1e4524b85fe108a2cac3930b293fd67a2855f1fe94926112835aa48f1b6c28cc55f0a3145ce2c89172a48b17dc36d52439d3a07128fcc17b1fd116568fc852b0b2940960eb9024a47f3974782923ea4830bc42054fcf83ae0f447d845958b2a3f3a3edc69707aa10247d887750ad61f6a91fc3d5247b41b42b5902288070f4c2018f28a477397478281f70ad641b291cc3eb1e2948de2ae83990d551ce62ae87389bfb37f46d483a91bc148d614085bb048548ce21885030a9548c62d485010b3a1acc609522f8182031c01150398ac2057c81c522d9d02179c5af42bf85860afc37a522981d60924908522785720adc1c1521d8632051e0c18146a16f14d485b521b830e018a90bc22b044e0e02909cdc31b96142c661521188ca018a907c3d507a6295a905c055006e020a7cec5511f39481e27984ef09b62572424c4ff0b2a1bf2423c8471092008a356c18924211a9e35385230d5948160c38075038948061f8916ca3ff03cc83551f98aba054c89251f583220fdc10351df81e6198426a51bf8b92089c11485cf0cc60b7a35ec09d0d792a562ae8a94a1cb15748724aa18c562a82126c227049946ee27191f4a36b17a43a45181807246fa8a2c33923fd44f6142913ca277451489d51478c023a0289cc185236943de04b91dea1bb00ec11d4f03873a3c0a805c191201540761f690f68f3f00bc3cf4e83830a3a0a7fdc35922713dae2af8ffa9e531abc1e9906c97431ae47c5431b86363d323b6c15721991cf61d7876d0ed61cf43ef8ba09e233ca40fb4e9989aa134c23491809d0708347b54da18a023a0a266c58b013e13326c8c05b08f2)) (q (ReplayFast.packedGroup 6 0x2bfe7b084048c5b18b42378fba9417420448cce290db5210e1fc8d2c8c5b210c5058fbb123218b457f4d1d8df2347257fd19315fe34bc78b8aef0a3a2d3a697cf6b0b3a42fc120807d16ae34ba6b8cc2519da095467d4d2fa4520fac37c8d2f19da0f5457788d5045e39ec71d826c95ff01f42b191932032052457f8a47141a1a5c1ea8d711486154433f8f9d1fce1f1c2b3929a9ae33dac2ce90bf048201f45068b57109648a41f58e7b1c7627f437c822f1ae140a60ae921c8c5b210c5058fbb0ac601f435c81890d5a18b40e2902902e600fc09c8b9d026124667dd8a0b1086246484d856300fa062499281c4a137464c2b1807d031207140a4922321363c5e1ea8f169ec315547b0509b8aaa4e045078a450f52163c33f909aa44706245ab919300fa3dac8f4824124520fac37c8d2f19da0f544278a0f1cf608bc71d89fea327158c03e86aca23b0c0413982dc9233210c50589191f7542fe2b18165009524662b1807d03120fbc3508fa5038a42fc0a4862d21fa0e1c48c8c2909c64c6a860c301223940a60a0814326bd18b60c483ef0d42286485f856316ca16a435c85011ed616746d092a123d2118c73d862d26be0c7c2eb4fcf9cf640a27b0c7750efa3c1479b9340958f1a5c7684a9f8a6a3d8250cc22b044e0e12505c843158e282c911856300fa286c0c486ad1432071457f8acd25962c4c0a48e2b0d2e3bc43bb8ed5201d28662d481d11132158c03e81890d421ab40e28aff159a052428e8b0f0b3a40e48f48da11d1248c450c87771daa07a42cc9365160d286620582e9267d282e4218ac714322a7c2aa856300fa06243568fa5070e479c7e7858f0b22282c7668aa90cf229147a18a3a9417283c5058a07232643027e7c3d103ae1f043e2930b141d2a7e2aa856300fa06247e781c5071a052487e8a1d0d2e0f549848567153d286650c8843244706247d2838725c1286642185550ac601f40c481c502923f3c87e92231dde2862911c8350ac62d9435081890b5201f4280859d207247a49508ff1004648c491193651429488e26c8a169f9f01f42b18189038a052435690fd14012e7616492e495ff0e1c0c48fa4958f0e5c57f8b9d158e4b0c2aa91e7155228ca563cfcf16022b1c7848a12973b1acc9708b0126da4b9257fc39710862e7434c8aff24464b0e5548b3ea44715548f38a33244628ba57fcfcf0d322c0457f8a130b1e07448b5c7c508093f3e1e883d516052e7698986b307a22c04350936e93670c4c996484390863eec4d986b91f9e45ac4128823134e4b0c4bb851d13ae3dac1f58b9d07aa276c35092e51e364b1e34190aea2d73f3c1cc887c9f9f26cc9c282f907e61ae418992e507860af468149b390863eec4d98fcf0aba0e64765817b159a4dcc50d4fcf934e4b0c4da92c715524cdc5ce49b393664b1c4da9313155a276a4d9c399136605ec17c8fcf1f62074450d49b382f60f44965889b1132286c88981d11e624b22421c84313653c5e1f586f91a5d344e1c6887c973b0e9468949b3872e21f61d28d109087210c43e8fbb13664e12200c4011a0526ce1f986b906261a8497283c31e2e198415e82d3032626cc75d84e3104126ce03c812f007e0104021936b236a45aa421c87d1f764c344d98843264e1e8c4b492ed12f1210e1cb86b307a2075c2aa91e712d238ac97587c50cfe164442189749367267440d896b10323c2428e90fd079e2e744d986a102921acc7b5859d0abe4dfc37a53278f4e1ec4782877f1e524c2c4d4530da64e1ec43bf930d072e2e74202530da64e0e5c98653278aaa1e8c61485ad12ea16443468f4312e14c363d8877f261a1acc972866109c626c2889c6b322264b928efc46123bd4ba60399229832648a243ecfbb10fa4de497483990df24caa974c6b925d245cc3d18c291086138c9c1531b8cc228f2421cbd909c64b947b586610cae197451a88430bae1a0c7a152e9873215540bd87a70f521eac3d88e5d1daa3d5c3bf81a100ca4ba42aa83990f561e4c7ab85d902924e240bd81a100ca1ec43bf86b92636054c972866109c6282298dc6b914164b6c97289fb0cc20c049938a3d09b24c6a9c4c3f30d723dac2ce855f1e8a146c33c8683085e1aa434986f51e364e1e115822907854de67dd887d26f24e1637c8d2aa7031e8c6148a44a6f31ae49bc91730f4630a4271938127074c6451e53818d721a347b58bd91e860c6c4208a3521ae4b92974c1d10b264ba29bcc55507321eac7ab87a71cba0fcc35c92758626405497283c3039e0af493a5377a3ae1e2243ec3991d964de491f839902f621f45679119143921f69bc86b3073205ec43e911926ed21f6359817b140221ec43e87d72222052456592e51ed616742af937f9e361a0c7a24b0ba6322c2a9bec68326414de61cc8ecb247e0e640bd855526fa1eac7ab85d902921ee49bc8a1d22222c429bed1730f4630a450a8a1926f71a347a15379873205ec2aa87ab0f623d5c3bf85d90342052403287b9073205ec9bc830109de4c9c50a911116094de63dc86b3073205ec9bb911115474b6c5515377a5ca19849bac4e3142d3f5e3468fd69feb16747fa51138cae19743468f6b22254dce17c87dca6e31ccc7c3536f879e0f4437a936d8cc22bf293ac17b24e94dae1898360a6d30524053920ca6bb01f42b186ad26ba2b5a9b3d1671cf5) (q (ReplayFast.packedGroup 6 0x167c35681312166127489446ad91620e7c0e1816302ba06245d092170d5a14cc7774a9f9a3a06841cf81c3029207d42ac8a9e9ddf030c01180eb14493b3e97587de9a77164c864920c9a3b07d431684f5144d2c5635992e4944b092490d41f59a3a2c540fa81a10c5a289456b8b2d0cfe4d745134a2583422c5403e8563031207140a48fa5070e34740fa862d0aaa28940e885930b5a1e9c3d48e5d1daa4834053813101b207cc2958ff2944b280c7678a249a3b347458ac62d03ea2c6458d8d3b16292c5e2718b169a7718b40fa8b19034210dc58d859f073e287c69d8149038601dc76d853309c62c5c24c90b30236134269dd0cd163501c63568edb00ee01c40ae8023093a030c8594b1595a234c450f41f58342158421b93291a7606842b084372652068435086b30d3218b458d93010aaa287c0e885930b5a07d427183cf21c62c5a21bc62d162a10dc5914e4b88ce152a21bc4eb086d34c67258c28962b13d421bc437034218b47778b1516462c6c5988ad7144e01f42b186971a622cb42a88157224a0e1c85e4d31834218b458a8b1b03123dac280856300fa2c8c69885a7205e3e1e89786129ddf18b458a8b1b034218b4513843715ae2c8c7778b2d0cfe4d72777c62d0342158c0c486a10a023fc4698c4db16512c5631681a1162a01f49854b158c5a13bc58a862d0342158c2aa9019029234c2767c5551ddd34c65108a9f8b26432a421cecf260910de42181a10c5a2a7c21b4ba18a6a42a221bcb230d322cb421b846f073e34c40e18077174134c65918699165a10dc2378163174311546984a9f908618b4237930a908706848c98843174206843168b1b163a227c44e8a4d15e22a7c03b80711f9d2a7e1cf8a4d15e20c4c0c48a9f0d59210e68e88429d7739ec83e80229a3b464c0d048438c5a1acc68e861910853476350909b16352e8631681a12326287a0d0c1a10c5a2e844cf8ebb1a3a27042aa85930b5a1ea43d58e490f2640244df84f5094a47b476fc67926093b7635586a5067207a2759c3eb1ded2e869c2862d034227045d084f513712e860d0862d1d7634745d089bf0aa2165c4e085ad0f4e397435086b303a23acc76e81f69d670f3c37a86611d653b7606c8e3d1d67138c4de4ba183423aec31684a50d1a47b427a89c083432e840d08d1d02f618b47598b2d264e2cc2759cd1d01d23acc35c8d1d01d21eac3c981a11d76167c37c92df0dad14460a885109d671eac7ab8ba1034234742ae817b0c5a4c4c0a8819d00ca3b725d0c1a11a3a3aec3168ba11dbe3eb456b8b310d2e3aca76fc17b1dbe2c6c56b8b311e860e4c0a786971f893b7e8878ad1265a3afa5d0c1a102f63aec316868d1e862e8498690b11f5a347243ec1511dbd06863168d1d10fa1acc2ae817b03a21a847d6839b00da06843938e5d20460f3c27086f50cc22ca276ec1510b2e05ec0e887a70f52397476a81f3208e079a43ec62d1a3a21f47c383cf0d661a8437a934902a2165c0e8839b1db94d2659693418cc24cde2718b2690fb347475d862d266e3d0c346839b10f94cfe006801f02d54cde0bd8b1b01d2443c3d48ad11daa1a3444e889f0d66167c972865d0cae42042eb844d26c54c9e34b92d78aba0e6c9b84eb38aba0e4c0a78eb30bb13aee75d862d13824b3627789baa1370f3c84d86f497431be45d0511398260352858d2cd15f13aee9c28d1d0c5a3aec99f8fad8b261caa75dd1131a3a07443168ebb268205ec1cd8fac9fc30c4c7f04fada22213bc5904ebb8d6615740bd81d11f5a2c6c1cd8f6b1d760e9456b8d17029e184c718869f0c020f3c37a4ebb873622c42d4855d03a21ee40b481490bb238c438383cf0fa61aac34992d71d753eb607487ab0f263eb488790b09f5b3eb407450b18b3a1acc993889f113a2b443468b33063638d4858927b21ad444e31691130d664cdc99fc4eb16454cde23793191665444e3168d1d266e1acc0e89113267e4d065918b2d073616640a88edc894f129c424533f873605ec8888b2125ca198426c8b26a66f15740bd8393029e44642ec8b2315f21ca42cc8ed51fb5444e99b88b1115a2c6c8898ad6a66f1a84359817b01d234543d583cf0f261bd484d9327265b05241cd87d6a64f157c2ce92df1e893e1e0bd81d12046345439d8b2d1eae0e6c7c353259e8a14842af8e6ca637448c3d55313965e40fc57b530d963a40fc57841538b1e054c33f908ca61713d42778b14a5d71dac1d852758be21e2268ec62d24ea0e949708d1d0c5a49d497083a525d628842cf8a271a2e18642718a2308c2411424c865b228e12f42228612a5d71acc9758a26a4eb18b44b6855d2586289c93a86f914521a5c9598ff31422163c5d08a24a4eb18b4513896d0aba4b0c35992eb14424c2c512858f18524d243d387ab143e39747ab86b3261a28441f79274a61b05ec0eb81f301b238f42718a22a61728843468f4309ea287a975d2e50cc24d427e2c6791f894b861cd8391133d4b261468cfea5870e6c4b64ced99da094467d52a18c020b7a858c6a12161499e1798406a45311ac0314f7da45e0ac2759ceb31ef9488e2378d3b8c321be469d521d82923cca824c51b20923d1284dc66116653f1e1f5926683eb1e9c3d58e5d0f263f1c0fa4fe78eb60ad27cec3d107aa287278bc59f0196192499c4d2f808a08ea696c793263d) (ReplayFast.packedGroup 6 0x244c0bd880112560e4c8c58f570f563b5c4af53d992b623a4400892b11fe3f8e0a7816f12c30e4c664495ba18e2514400892b0dee257c4b08697218e25143f18e83122623fc401c55503a2164c2d687a90f563b543c98edc9003431c4a287e307ba200c400839d06263c541e1895b03120dfc351869d202a09fc12485d71fc639ea9c6c2b70841256e3f190c7128a0f741ce87990fc6431c4a283dd073a3c5412587e30626431c4a283dd0786200c40086850d163bea49cc14f11fd1f8e4af90c7128a1f8c7c689608fc7431c4a2895b073a24e440188010fc60f5c48988ff0b26253c47491398d2e32924a7c19107c6083489c938d08411f8e49c86af20da1f8c9ed88e9129e4f629edcf371dad4e36103938d058214d41c153d9a7b2244a76bc0e911fd256e4ad89131272257c9ed93d912c1256e4af8939125623fc0ea8593129e23a40a78ed6929f431c4a283e50322200c400820d264e081c4a7810109be256a9edd0c71f1a25129ecca4d11fd41fe0ee907ea18f431c4af93d912c24c3e34b930ea7b31acc1cb93d9079e4d744af866109c6256a9eccf0b218e46744af50c792be164c47f45238a46431a9ebd05f0bad41fe1f88e3a87130e2480250558aaa415479445298eea14a43e28f050a4641fa9eac18700ea39329e9ce131ade4f461468daea79f0e6455453cd8e061d629e5c09722114f2674e9048a78f031406680229efb0c547be53c583223d961018f650411100668f84011a214f0e1ef8280a78349ec2908f450972157c84e4bb78a0614142bf8581176d4efe6578d2906723442910c62124414ef6254847308794eee30c85e906d20d2c3398613225e157c34853b9855212e491653b78506192a9dacd1f075233fa9d9c5ed1d494ec61ef9152a75f120472d53ad802200240414de385422df2662cce31a060944679432f865e32dc6b683331ab10cbe1978cc506623352197c33b065e378a632c10b18c94eae008800900fd11f6094803708f907060e08483010d056609e8158861f19bc18753a9811e3a849d3c0e10e3a1d629d2c00904ea08fa8ccd199232e121a9d1c5631d12008c03a8486a7430764100539f8202086c8fa539d80fa158c2cd84431d7e42fc243815f1d12030c83350c5838e43140e14e8d851a3a32340c66f0d0135fe12a825f1afd4e6e6b78cd7065e37929ccc14103c54e5e1ef9278a6a306249a853958b1e16442c98a36a6a308449a84f85842201f47c25365a6ca339a2d9c5b3061d4e4e94982b104754e462a8855515d54e3e0db8d70a71b072c0e38055007247ba9c5c03b271317b412053838a0e14040b953818cd237629bfc5d1001e0c940b990b706fd4de60c2820d2299490e2b0816524854dce0c2911aa55f0d649575371837601fa9b7c111183d4b7680481570f361cdc0f251e5a3ca4b72025c55f009518ce3198280a6db378c6b683291bdd4dae1aa9270a3cb4dac8f2829119194dae14b829318fd4b766b492dd23c94d96683825d1a2d32b66758cad0a163392868c60d21a14d8e0a0816aa6bf0ffc0dc535d8d421bd29a8c3a11f494d2608290b109f22c6a99dc15718bd4cb60a88e30a65305ec8875327841a06241d08e4d00f61f62989c5930b594c360eb83d103ed48ee1ea923a8d771aec990530187163b2a83ec1df20f914362a7850ca15f1a7485752778aaa49da905c11b241548162b19204a34714048d152eb893618da5ccc1d71e0a39743578b98a267197c7144b838712102a373c65f09ad15ae72e8f050dca1b9c2b58b828a530f543ba877d0faa3c1479b91330a514b7e158929305594b7614a8c72a4db0114121525d9ff64aa436d5193a3263732924d249083210746ab52499ac2107c6a65239a26e4cec121522384e60c0415851ed886610bc2625193852635ba8abc6611fa944a613e80a4a24b38f416486f0962f13d458b473f8d420fe450c9320878b1cfc0bd85550d2e48f41e250f98d664b9496c865d25b9117e2aa845ea1c7127405250d794161a142eb868b1415432e28190f8a1930e5c35350b189ea13ec49f50a99c2236b41448dcaa1371414348507d863a051a823c249247141161159248a03301d47274fd581e63f3e24c84d29f8b192436d43ad82f60eb2286c58f0a193eb603281c89f47169c7ea4f91889e146a777c0870c321e0273bcebf1e8605248ab47858f0a10f271bc0f924b90b8e16e82e3049639da652c39b1fe52a7e17d8ca48de3126485d462d87e61bc222fc3930bb110de22284bc83eb15541cd926c837318b40d0843703ea11bc03881b900ca2a7c56b839108be06dc7c8445f8722289c22f8b2d1a3b19fc8048fa30d4d117e45688b10b3e15847a3851b0cf21a0c34484351a3a117422f8b29208a435c9114d1d8ab21a9c30d8474837318b40388a9f15ae3474596867f03724c1268ec1a10ac201c480c81650c5a2a7c21b81f508de186445688b120722b5c68e8eef1652126409891671c6d3bbe27081f49a3b032c4f9823b0d5b08bc6b341b98f9239248048a2680e3068421b869903ea11bc2cf862d0d5a2a7c45681b9115a22c423780c302363e84038815d209614cc2c384e109a22ca20dcc077216610cc2c3849d00e23e840dc904a953f13d40fa46ad834207d421b862d153e1ab25d0c3f9057e0e0a356c8b1073e070c0b1815d03122e8490b869908de))))) (q (q (q (ReplayFast.packedGroup 6 0x158c27a88b8875721143d187a71cba1ae443688bd10b607440c48f53110a0c4c1cf8aab21fa1ffc45287a306261eac3c9855502920eaa7a9c42f0a3a43f446481490ac2146a45ec5ab03ba432a436c8450f461ea47248ed50b3e167445e88c920122214436901d10b521b60e886b1136621b23ffd017110a1ffc2ce88cb108a34c446447ffa02e22143ff842f1ea62084741885b1196155442285931a62074498988c90f52158476a8fab0a353d4e7c688cd202e065446588850d2e10bc0078021108a05ac0a7859327c642347a988c8a02f1ffc21791151e06405c3ff8845073a0f749c688210aba23243cc81510cf2414c465538d8ffe003c00e85c70b7e0e8c1ee83131e2a0f0c9c6821113660adc309886d047e033c8e7546387360bbc6db47ff9126232c42285931f1a23343e0885b0322446c27d87fea8c307542c98fa695cb2b94671545f841e5042a2ec5ab032248ca2b7c56f0ae244baa2dc067136d2f0e2bb8bc2a8b31ae4a2c4771800a1dc29a6d34d03c951667da86d8a8af167479c54558d421be2a29c5931fe614ac3eb545185322dd2836c73122953ede0b38fb69e0f1abc8368f072339471e1aa91c7047d513e43586948e0b087c2ff87049a87309c12c8d42a89b167c7d1544b9d363a7403f544987fe09b29f1c14f0b2e4f8aa23c31d078d51161298dbaa1031a14840473d8d5e1cf2a21c2c1070551062cb8151257150fe2c384bca87b1a7418f837ea8770e8485e4eff82c642da2b5c56b1dfd50e63508ba0a86f06141058f509ddb16b42928eeca86b0c1c681543387a63ebaa09c66128254f86189839d27c14f368c691368f9707443e541cd839a0f32796d3cd04dd0676796819ca8631714351832506fd50be1f38382a85b25146174171807205c2996c1d10aa64cb2a15c01d0042078c8655429a34246bc36a5427a35e463c11d4f3b8e5a3cea718c1d11c614ef676a8ffc8967010c25953a78bd64272138c08f09964e9c138470b86ea152a014c04f0052177423993bd021a1c2aa12c46f0c314c362ce8520a5e30a0c5dc52c98ac23ce290ec12901a5434601b81292185400631c92c919c61da41418bb91a4510fe019843e9d8b0a0c7304eab80ae06bc03f4311827a0c42584c0931d551da63b48c6895cb4b246924abb836e0e92543c03d21a9231e67f828b19c523161aa91a08ed334941478cfe875b340c634828719fd02ae14180d280e328ec03889cf20022a1c0e888c5118e0eb45a385510b2e14745728b490f461e9c3d487ab0f6239743b48ed50f261dfc0c4839f21fa07ac0a4814b02aa3b1455d80ab16120c4c55583ab86be19e41cb86a8815702ac0e883d11dda101c0c0828707553b168008a87118a231c14189b316120f449868eed080e022c0c081091d89409e33c931c966f092486843ada0022a1c03889cf0d322b941c685610b3a2d243d190fd0f5605243c992f11e8901c68008a87075a409c59b9001150e06541ff814f15ca2d2410a84f700e22562813d0270292053c0a8921ca04f400454383ad875a3d5c3d587a3169140061ff9001139e409c5a45001947640044ac941d1691508e07a862ea0032d243d187b10efe0614105839720021012a10c38b2231507e730851ea83b0bdc7b8541b84165042813ca3b0f46409c4ac85930e562cdc3d187a91daa506c7798b08a8373ccc7ed8ffd0292487657287b9168d409e082921d168e409c27b8b36a43b1eac7ab87a91daa2c940ca8a3b04363ff40a88b09075a3c045435027820a1eac7ab8793164a0e640ca8a3b0436409c33c908b1529409e2af87ab1eae487454383ad0b3a409a90ec5930abe1ea476a83f71e023c34584921d1e895066205877f0fa643222b5c3d50ad5505e2af8086a31f01248c75415a506340aa09d00b0b124252a08c0ef23e9503e10d8217030a41daa06d0510a95502e1d086a10705420635a9080a813167c3248b668a1f054428741a1842a0682a03c3d51a29501610793f6a8070c14a00c20f084114462cb8510a2ff0404326917ea7ff165c0a881e6a7fb050c1e153fb8b3a162a9fcc18507e241da7b8cf710f451f6e0bd83990fb54fde0779200a7eb0c0c21353f38a8a121a937c5870aee111c06484bea047074481185d9079e49ba84bc59f0c92425a9f8c5ed1f0d4abe2fb92aea7df08ac113837aa7db077435f83f50791009e0148026a7d7166c22184bca7d30ff408086f50b0a162426b854704114f9e1cd8db6a7cb450415689f29eb33d642d653e38cfe0e4c95c53e187ba3c549c683c2a7bf397c31580d705013c2e78580e8a7bb041c0ce53db812a03429ecc02d0c42023405e92ad9cde09ba89fc22b04520f32385c78d0e1601ba89ece6701792d862d48b60a18f089c11482e09f7b0e6c9564f6788ee186263acc751c153b5e76b913f227a365a76bcd4f1ad20a246a54def9be235bc1298d8c9bb7076c100495f8d2e3ef24a2c26104b6350a495c92b19910cc6198832d066e3562198cd5b0662376a495cf671bdd23fe0a183dd064909e60118e7b04f11e5e2cb8796835b06fc0d6854a91d306dc01c81232511200620d837c8fc720044958391218e25144af88ff11d20e843f18df091ff23fc400892b12b70e4c074814f263524e620e8d0292270aec21047e3900224ac4ad88e91272256c47487e3218e25149ec841d1e02) (ReplayFast.packedGroup 6 0x2de618683a90eaf2fa416b8bfa8b6b16d41374701861e0c341d48b9b06da2e8a187cb9f06120a1c046832728160d545bd8bff027a0c3c380875716f248645fb8bfb228e2fc2a05c53b0a7a0e02186c287011a0c9c5bd830d0e021d5c135538d8a162dea3dacbdd0f6a4e329f4cbdd271b098c5ac47b5977e08945be8283271a43a43da84ab011a1ef43c1875124322fea3dac4ab0f690b5616a80a48f6b4e345be802f177e023411290e90506178421585ed04422dec5fd834d0c462f6c137866f0eaa39943da843d0bfa476a9c6cb7d05062efc29d853d27d22dec1a6938ca7d32fdc285808d0f3e1e0c3a88b78a71b0e042f682250a7614f43038bb705ae0dfa9b8c03d24e94db62378086a1d3180487453458bd6121a9a1c50b095e2ada0b8c1b702e10c461d38310a62b141428083bca1d3141428185e721d14b862bf85010ae242cc22a52c7806e140c2838093268549f6297927ca57f132c07086ff0e35365e6e38c7f051e365a8a2c07116492cd659a84f309de254259ac94b09f62cd2495c92b228a32dc19b8cd4877b17a434843bb877a0eea745c69d1d154a9e0a1816c8a530f54294462d8d7e18b2400c41510013d4e2a78f52a4ef0624a05450f8aa6143a910c12d26e13a362ef8e8c88831794220517985124882188c3330621009e03280268a23154c288443f8bc210fa360c6c122f1493601d936aa48f0a945dc4bbd85562ef2251c0a30945435e2cf90d69417167c50550f3a18e43ca738d3ef1ce148e62ce92468f9f15cc3e7491d8aa22472911c3eb249948062cd92389fdf15647f751b98aae17628bcc69d258d3ace3518eb2a2230e5c97050af8b364d12220c0350881423671392a320a7092c1c1504f806e430a826c9a902a2283a815c6c1215d3e4602283530475360e021845b097245e486a4d7d8b363e42618d02b1b0635f41318c309b07360c815d02b209a0964621504d9b7640ae12b825b187535166a2902b1aba095c6a94d459a8a360c12e8d7ca0570944a2242038b56162c29e820291cb239447584f31399405e1148009003a02742474fed847a08ec2dd800905013f0e0f580af156d34de69b8d070cce34d27e0c191256935066a086651a7d3e062de902a9e973e042a48f4a9f5f0f84078916c9e5319849f44e198cc206141fe810127d208242a2904e9c1705cc01181871c5d21b61c892a6815b165c056815503cd16561758f7089bf26cc11f43ab90da3e3426f859503720eac27383ab09c6202a653c0dd193521b61d585950b9a171c3318fc10756138c46b45959f5e137c2ca886d194e07c442682151beb3b6445288890a3a2342653c5cd0b8e198c653886d0b2a3ebc26f83ab1bea194c46b4df591ae0f5437c83eb1c31329e43688b10b2b21b42ca85cd0b8e3e3433188d70756194c70a4595883e10742e685c71f1a198c1d5886d11ae194c2ca8211104a171c2df8613073637d22cac3ab0ca63ebc26f81f1003a005c081880b01ba329c17a8e0a89bf137c2ca886d113516564368fc3104a3ca421985031aea3cbc46188d1203a16544444fc39e523ebc761886d1e523ebc2198503041621344058d751e5e230c46880b125ba40744444faf90da137c44d4f639ec61b827d6cf3906b2146a7d5c34d069e14827d2c16b0a413d4e0a890529e6f086c7804f2f8b3a1ffa794c3ab09c6218a705cfc710f1334e03e8e4e97df503c9004bd182923eb25d0c0cb0c92488a5b2c50b19a12d5e17a8c7e89bf0eac27184de919b164c7f648cb9c1a348c20e8dea91930e6ca2948bb8ac610bc21888ba911b1abc84444df89be3e3444685cd0756171c33188d70ca6232495f8e0a91932d5c273880a911b21342e684df0756003c01085c7104a3e3433188d70ca646e4442816d11a2054466948858abe220e2ce842f001e0084441851a89bf0eac271888509be22344648bd911a1232646488d7279e2d5c41248c9909a232c2b188c91049232e4648b651049224e10581851f49223626f888510da2234449880a91930e647fe815122461cd2449c84d05fa2324a1988251126235a464c399262a3ff2446c86d111a234245dcbef0909223626f888510da003c2af842f0b3a146c0108f390d1a05ac4468b6511ad22361e992ed1f5e0bf43f94883917a3ce226fc88509be167421788830ac21a6479c86791176155446486a70d4a0e3434b88a5111923263e387d11e0a3cdc79487a3114a214245dc4df11064afc45288cc9107221426f859d257e10bc4368825109a22ec290868d1106333a45dc8250732052445bd1230ef24012441c14f1105137e45b84df1672234226fc3ab09be138c45d44df8756232426f884c9193221495f88c9119623362e685c70756235c33186f90ca63882465c8c903aa49dc7e1888917a2167c95f83a70d6650ac350945d032215941cf8ba105f20e5c6dd48c989be0eaa441c88909ea220a45ec68d02d522e66d78dcd0512384a452c503086215845b048938a0610c42b18b60910b22c4436c4e307550cc6198936c90b739bc5bc484587a61abc32986e4872b0e54802482183a23cbc2ec47ff8d7222f21d5c8cb075620843ff88a5108a03a442d87ab0a561e4c91b485b875620843ff88a5073210bc888910f0fae232444281490b3a41321d5c8cb0ffe229442287a30f4e3c141d588931e522334218850316c2)) (q (ReplayFast.packedGroup 6 0x2d14a4f8b470b2614a45268b0507aa3c2457089b324ce2adaa4fcb450d661a841fc86f50cc2138c5a0549d87a60f545828ef31505526e7048d67052e322aa4cc3e306f5038e1f480e29cf308a41158e78a92f36dc6ad82511b014e260209388a92b08ac112832ea90f4e542d65167a2ce1264a4354938aae3d62865c3ab0b4e432aa48cd6d1b960a44648548f9b960a146d6548d8ac206dc9e4548b8a0245dc88945db8bb63792a44d273226e1b52a43c00700220352a42c5330a6a183a1e5c6b907952f066e68bc11b5d520e671948199fe0a1468152e39b5e4b8c6e644cf886210cc26783aaa8ff36dc64282951bd90c6618c8e74a8fb025c75486330db1368e04b8da2a8f7025c14054798d6a175aa3bcf0712fd1ad62ce86b50d061b5a138c62304e151d63cf8019001216748c1930d0abe4352a39cf4f278136766ce8acaa8e3003400f816d20892f8e00d8be2a8df372c64882871b59365e6cb8db6a8db181c1724d9799860cac6da4bc1850e324a5b6cbcb17820a1c5b64c799b2e31e4a368287191951b66d48c79852a0a2463c546b8032002c06a53fb8a024feaa33c5d30d3a519c011546986420e12a33c3210ced33b66768d0c9c872a6c54e89ef152629345244b71801a007c0b941ef82ae402472181ee96d32dc45b454658c9a194c7ea8ae8a8bb055c2cb8e459c8a402248ec157123935361c98d10891f03d4247491d8cfe24725b4cb691a99514e11782ef1a9951162b08d48a81f4ad41c18143216d4fa61eb8d1e9d2f13ec4834da3806e03526ceca5f15da1f045754d9982020eaa6a4c59d197f3c7c6a44cbb8312072429a837e997332e465d8da30666366265cccb9197e0cac6ce4cb986720cb465c4d49a79a3ce20a2c14503c52dc65b88d489abf002c0a28e969a9335241448d5ea76b006400580cea74b08bc1c88d4ca07b16ec2de903d050143be2fb90ee9b2b14f429d837e96d32da46ca534d815e4b729a2c393029e15749a651498f3e4d8c8a4534386aa46ba93bc65d0d3e4bd21f3c3e724ed33d667a8d1704a6339a996c39b265933366878ccd1ebe3a7c7e24ccd999a343e6888d0f06520cb41958d2919c64abc657515b8b1215dc8ad4fc59a22338c19a8cae9cff1ae46ffc59f1f89377e2c381df1cfe1312666cccd277e398c0058ef0999b011495285bd04810cde6f48d631bbe0cdc19a8dff1d3e33326efcde91ac60ca46ef52e18b123ae203bc21100ee070a80cc18720314b56189824906f549d635c8eba9abb19242604d539aba09841318d529abb36ec12f8d5ca05f158c8174787893212f231ec5dd1c821e1c31e4ee18b263b846144d098cca19a468451f3a6be2a328ded1bb165146de0b792a706b945ae32284c4a1b309b44f750cf8b3a4b52848c1d707a245aa83ac19107ee03ea7e8cfdf1d7d3bc61a792709c831774017843c97f700f49704be9854e39825eec4ef12ed2d7e2dc8b5e97b7167c2614bb786de152a5d9c5ed0c252eb62cf84be8de70eac3798662975716142ba91f297474d1430c4b9ba76a343a5bcce01236e37925aec00721211ed60a7838f21b11e7e00490748f3b18341c2478b8c3238323bec5eb0bd23ce23aec6191bd51d5e1c9918a8e03164c72045e38016020a2edc32b19ad16c602293888a47064407782088a071abc1e984051de2148c3be430f82de433a186c39f03910b563658362844712bc5f6410981521082015c66717f5000e0018bbf0056096408482d50542088a16ac5b1005504260158251061a04240158257043e0c340538b7b17ba2fdc5fd834706aa187c2ff85e317b62ffc5f6866f0bb6142c215879d0f161e7a111d1bd16b100ae0158bb482132eb43338baa80570b540018bbf059600ac7e88701064e0e745cf810904be2d62084c2290a0a140c2808b9f16de0a44045810917e247c42f48bed0bae179413b8b5c80572dec0018bbf0452029c2bf85010ae20b54187802b0eae09d49d28e610bee13145fb8bff17da0a549a1402b96b21d740018bbf05aa0c3c5bd82630056029c5fb8bff17ba0d1c16585e317b62dbc5f68223027a022c027842b0a161bec3c1879e8ebb0d549f447578a06141c01d92148bc715fc2808571098642aa187c2290a0a140c31585f30bad0c360018bbf061a0c3c2d8c251173d0c3e0018bbf045218c45f885050a0618042f685d6861b0b345da4003800619ac5fb4003800608ac18690e917e1000e0018bda861b000c5ed830d061e0d1c5da825717b90c365cf830d061f2dec0018287011a0c9c0158bdb061e0d1c1a58bfb173e2ffc90c85e317650c3e0018bdb061e16c4380cbdd04ba2e7a2d8c34f17fd0c3e11382690a0a140c280830f17e2181c2f687b5176e175c5f690ab0c863982187c67906c5000e5bd8003005a0a1c0468327027a0c3c90c85b10ea90c3e0018b79061b09445da4003973e0c341d480030eae0c3a026c1ff0429000e001804d04ae2ed2026c08d050e48643ac864d061a0ea43808237046a013416ac60717e10136112808d04d2088405385830afe141428185010a0e175c5db864324ea2dec5f48bed005604f42158703009a0b54011470184c62fc45be8b5880070a1c046830f0e022de490c87550eb22f743898287011a0884193850106aa2dec5ff802b027a000c5f690ab094a045405d40038cde1d7421580030e05) (ReplayFast.packedGroup 6 0x21741bb86db0b122766104810113a10dde324859f28e20ddc36283591d3e0ad49468d95019a40c40b690d70282417a4b0cb4f13ae1a5c8fc8a8d11a21f8c42e896113a3139c5a549618c92126471e8bdb03f603f407b80cd20e521763f187c589f22cf2281c16f094a0f6c28187c513ae453c52147c58a0605bc25283db1486275c0a78cd7083a25822edcdf119ae176c19c8e631c2d140e2528aeb07b722fc0bc83da82fb0f8c8fb417982fa05e427d941b0fc5102613b92ea872b458c07a820682f305e40be8395081207542c9850310ba28f41e887c51f912176359885d073e06240ea859309f61e8c3f187a91daa07a40a48cd309ea2c6242ec1d50b26274451e83d10f8a499c42e49d193a22b52281c8bf02f20e9c0be8395081216a4359859f28561a840c489d90a060e7c90b90f88a07140c8038a5e8a0706242c988bf2122140c42283871e661f8c0a48f1719a62ce24ecc3a7081216a4359859f2856229c4e890f915a927463d187ab0f261ea476a87a71cba155453c81d50b2627441e7934126b92746869852b1db9234e2ba8585097d21160ea859307a21f142038503022a07aa281c7311daa39743d48eec8813164c20483972122140c547440994f229345974395953205f21c5c20d030a0e841f2820727de04041d5894e82fb234c1c580e90f621dfc20486a102fa3ca41ca933682fb234c1c580e90f621dfc3d58f57042a0e540be4409871603a43d8877f0f4e3c140bc88d3117e274420486e5165e1abc83c90890c9a2c9c7ea939e8dcb1ec43bf839488132a3c53c86af07a621143728409151219347ea87e293a303a43d38e5d149a0224597438b91a605e458586a107163ca427189d0871726fc10a898926be0e2a469c179117e3e344ec838b01d21e9c7828e5d0e0207542c983a728be0c0c6ce839d1d66234ca318ac091a7517c54788d307c60e749f783030196190c840864905620ad413a8237046a32947388e33062a2aaa759c6af149a41e4844864d1faa2a224ecc9d9149a2624a2f838a996b07549974cb181b218ba585c593137e41544ec4af7883a347a573c41f1b812b2e2cf864924d105e645f817907b52a8e1d0880387d647da0bcc17910062a648018af695330e2c53ec3e313970e848fb480382f222fc40189cb286e0e2a4e5c9cb071529464d98a3d8b2a29420f0c77f07110396061849d03c2039489449cb89ea29f42718f6915112716066925690bb3c2454c480390ba05e445f8803139626cc4e249cb90060fac2cf89cb0b2a09b499a86491c7639fc18f85870d2217d425e49cb90061be4a0489c58b2a09b2401c8a9114e06244608ad510064d0497b48c18d720fac1898eb3078609fc86b4803965e1a5c4014897842e34aa42ec85d02f1225618990291e264b541bf8eb304fa09fc34e8fe490bf3cfc158485d87420f748fb838a8ee3135c1d54179917e05e41edc4f5145e138c51e8f69071713ec3f14179917e27148be817907162b2c1ed8af70f461ec43bf87ab0f260e6444b88950aae167c1fb93c50b121dc487c8aa28ee3167c58890ed0bb319e491243db95ee1e8c3d38e5d042a29b4a03817b03a206e458887e30d664384585438ba2fa05e457b87a30f523b544e28593029e3c2488790fd03d20f3c0bb89cb14d9074e1e789cb03d105e68be8f9322fa22fc10a8179270a067e97b83ef1e2618c49c386b924ee19841d590d682fb29e40bd81b9152a1f8a0bcd17d042a27140b7817d01d21e9c72e819f0dbe4bdc1f7817914be05ec0e881b90cc21f8c8708ae6833f05f437c88c11f8505f656a932914f105e607487ab1eae1ea476a85570b26053c1c58cb103ca067c7ac85d903d20f6c012817902fa217c42e81d30ee12306a0388c11969490654a852b1949190e3218277056145f64e288bf1f1a45f49208b47162149061f281910b3e1ae43ff81dd1e023f7480e9387078e0f2418f9241083e107416583830d4638a47bc86db0bee17a46a252418d72167c7aa91cd0d2145f67c6859322fa44e4588517d9f1a3ebc5a38fc3951e4ca45764faf87ba4e1c35c831327c20e74789837b042609fc12582cd21ae3f541d54b478b2644e25a2c14f12c12d063248e7f22a60bfc1398b219cae0aba582c41f1985271645f84f509f6138c4e287e31ed2274255bc2fb0fc52a0e0618f8e946f083c7d74939927237324e5c1cf1ec923060a78a5e917f230459088bf160a527c5a38b45272a4152460c8c115062adc10689cb146e2d141f280e90f4e3c1445f8b050322527c5a386af0d2e1b84326888d16823bf6080917d09a52b861d0894e956f23045418b4503220f94103945f02021f8c2728b4091832d14a4f8b47117e2c145268a36917f22fc46092411641230645f8ab7168a155451b8efd0fc6521c3d48ed5272a22fc0e88ae113960e844604efd946e22fc77e8fc316420f7457089cb07423f0c8fb8b2095c32d1445f817b221e4f845705241a9422ada7e1c8bf29423bf69fb8a82956f3c0454148c1a72e3f0a45fc8bf16422adc570838d11812adea50901d1505230645f8b2129422a0ca4f8b47168a28dc3d18f090f6252743bf87e320fe490455b48bf87ba2d149ca8a37118222fc98494a30fc6083c1088a83139605ec8878efd15c1528e27d8b44a613527c5a38b45070e4c22a50d4a1146d40be03e902ea943))) (q (q (ReplayFast.packedGroup 6 0x42341c4431b8d0a0c6a4d2c2f31a05265e35083fb16a126261fe941322c60eac24748d1995e34842858d28919f1acc37a43f587ea07741e64895806e4eb406847db855e4e24158474d855e4b14158465f8cc20eac78d465984c2353a264cafd16022bf42708b0c87b703c47e7426581e23b9a0f0cb9d1a05067e5a2819f048a0994597859928362a343d183db14a21ec40f08a5e87b7506c54683db14da415454743db9fee400c5464265848a2cbc5a28245099207441ed82650f461ea476a86b11e4e2b044d9900715d90f6e26490251e4e2c421c4c249059a3df2122cb45033e0ddc45f83db048a1f8c17e8389169e1be4a198b0f0cb22a340c281dd07e2276232cd433161e0ddc0f883d51da50e2645f82450fc61acc972866113a10916122826528362a32132cf27169d091646788d11fee455c5468b4b0d66409458783f324ee2e840728abf05e606243508b1915d60e5c117931d071219e43bc902b0e9a4c847148265048a13841c28b3d063a4ba47c78fea886f126437886590cbe4bec2eb8e29086d1ed61fa8bee8dcb4cf496d419f86ee2d140cf86e50f6a275c3d187a90f623b543bf87db0fc6086c17e8f01170626244d281d10d6226cc4cb47db9de60ddc4c4821526bd1ed63da84ef033d1ed65a286e506ee067c3da87e304360bf47808a8d0fb613745a7930316951b960cf86e509de275a372cb45033e1b943f18399112a13ec587489583aa4c5a372cb45112a330437280e899832c3c9e78b4e912b067c264c4ef1d65067e2648b4507b6275c45f8377033e2d3c37c9409157e0fac17987db1c4a2a320cfc4c9168a0f6c4eb88bf22620ddc44a87e304360bf47808a8d02f61f740cf8aea912b13241ed87b59de61ed2264c3db168a275c58793cf169e0e647658a8d117e0fec2648cc10fc63e243bc87931eae2252660c8cf11a215960c8852301de4ba4937862e89930f6c59e84c909f21f8a264c3db168a275c58793cf169e22fc2649157169513261ed8565168a275c58793cf169e0e647658a8d07f6064435990950d4216a446788d1117e0ddc26485230cba195c2c18b370706435c1d24b4586ee2cb427783da94870b641d28382947b49bc73d4895952a14ac91b47b586ee2cb410a91f286ef0ddc51e8a428a071a741bf438b85fe39e21bbc377112a0e2c3da88be8717140c551838a96730e8c40148958716140c5a2850307160f740c483a1119e23441bb8211112a2bac59c841f198239e671d915304e615dc18f908d16432c8471a4cc1917e1f8c05880d316ae2afa44ac3dd03120e8444a4a45a3220aba4bac16300ed0e2e281838b06ee22fc73c87e312ea13c4587497586ee22fc73c87e312ea13c454649759cf233044ba8377117e29143f14e7994fa140a660c377117e3e342778b4e948b2e64836497583a2075453645038a063e34522869712ea330452145038a0628f44eb450386ee22fc2818e79280a2cba73ccedd0a060ddc45f8f8d1cf23f0c2cc91389cf339e41ef8313073a3c4c78a8fd91dda1e6413f824b05960b3426b83ab25e53b767ac8aeb029e2a340bd81d11f1a2d3c1bb88bf0b3244c43ab86970e521c1c76a87d31db93d6628188d1119e442a79fc03f254d1f5e0a487d69ddb16142c383c69d6713ac26d8b3d23be2d2a74fc5731b3b161436b4cc186ee22fc604c591194929e62c891388a07140c51ec37709de22fa3dac4f10fc5140e5878a4303aa0ddc45f859913ae140c5758f8d169e28f4a2f87b50fc5140e2818f8d169e28f453c8377117e2cbe27987e294f30c1453c8ae696171a5c7de4377961612941ed8377161e2cbc5a2d3e115d60e841c88d10965f12941ed8b2f15d60ddc25283db161e0f7c58582110fc62d0455f82f507422ce420f83911b6d2ce61c88df0965f2c2c25283db06ee2c3c46888cf163306244604b0b86ee12941ed8b0f16163c0425283db1616290c58c816f15d6453c4eb4b279bda0a4c6ad4b0b9616083c3f18b27083a107c1bb84a507b62c3c1f081dd13ae290c35c83c7062605bc575814f07260bec6604b2786ee12941ed8b0f16160f840ee91050b3e1ae47aa91cd21f60f1a585c4a507b63e345a782131616107425283db1486275c58c816f168a2baa58cc4a507b60ddc7d78b0e961712941ed8a8d14860ddc58789d722621a5c18183df08460e1c35587c70fa239743969023029e0e745754ae787ca29da565c3d715132a2468f494f882e2b9a1bbc377094a0f6c55f894f0a052a2669584151a05253e5658a890742234446783e3129e4fa45464acb84221f8c17a8a89041a2a341eb8a9987c62b9c70045038a062a267c68b4e8a07275c5218abf147a06441f2945f0fc602bc281820718d2413c0338c1e8a072afca2f87e305ea140c20e84191b991f161f18c0886ef0ddc1d084a507b60ddc947818904221f8c3e28b4f0d422a2417d856305fe2f247f889d09513186417d8e0d083e37123e2c2110fc6083454686970f4a036406e8b4b1c7a1f121bbcacb06ed140e10787e30736217420f8df086ef140c25283db073a0ddc1828a7924a528f651e89d694f3083c4eb8b4f147b498c546496187ae499242ec2fb27cd0dde281839d094a0f6c4eb8b4f0d2e47e454683e5249649e428184a507b60e744eb87e3169e1a5c8fc8a8d07ca19242cf819111a251c41d3841f12c2) (ReplayFast.packedGroup 6 0x1374571459582ba0c5482043958d0a165434281e1030a32d41ca87cf0d660bcc1cf9439072e36da3e7cff7125a0e348f987cf045e469c3f1439583c21a1465a8e1907560ff40c28d21073e1a8476393ef168a0c5c1ca86b3162a1cfc96c823906c5348634280af03c232d470c91f30f9e067c96e91de996b34841788f1b064e407497e8b130b2e45f465a4395873e0fdc0c2816302ba2d441ca80f5284615140d88a249963061480c8e4f00ca01ec65881189e3702bc08288d711aa0a0c57792dd169e15842ce8d4912522f0e1178c72925316ac9da8f9522ee41ca342c1e107fe3cac3d187a91c92506c86a8bc31c321a148e6819f20125074271892897874354a0d83f70f461eac3c987a91c923b542c9818507fe5074490893d101e203479991170292029c78d892f073e42045e1908d072e3dc468882e903f60ad45f3823520e93c6ea0d90090fc615842ce8edf1e892f0e0c283f7073e4fbc840908d04121be45e147cf87e2077435f913f24ee2a3c1d593f90b5614042b0859d1e363e24867858b0d063d043e74f89951e0eac9fc85610b3a3c6c7a24f2b83c243541ff8f8923e61a161fe81850d4228641cf8e1907562d140b1868504da3cac3668b10a3e738647fb91cd033e47cc496838d1a3947ce8c881d522aa477e2738ae8a39b0ff40c286a1143238641d5904d0ac2408a8c8c4e71619102620492f29f13078486a83ff1f120e7c1cb90f18df237c27c4d41b12c62c4c0ea88d711aa2bbc1c69155169e41347c48b1303aa2bbc8aa8b4f0ac216747a28679071a1de43c986a6a1ab0ffc83f826c97a302bc5e881e4a1930a0c142828719c643c46344e39815e38e27cac0d30b36468a556d0d50569290e89789d78efa184a4cac93b161a237626e8b0683c30ffc4ca821511ba07844eb81b90b2a25ea4ebc3ff132a085446e81b9131526565218595132a2ab44eb4a4393ae237477981e1133226442c9905493af275c2ca88dd07fe27440e783f713ae208c41289db20fa274c1cb86e5139a159486449d783c251224cacef311bb23744eb8a430f461ec43bf899524ce0f5427d88da932b2374521859320aa0ffc36f86f913ae086c0f0897b2622264246ecf950b2a3e540f0899b11ba1acc972866109ca26527cac9db11d6139c4e98aed8d664c62521c9d703c22664475898b015e0bc40e883d51f2a4ccc2b3919093af07841ff8a430b261e8c82a87a91daa2bb44c888e113ae4cba521c3ff043607844cc88eb05e250cc78089b483c3290c0f08d138b264c3a521c3ff1486344c10a935f1315344e52181e11de62ab655689b49487078436f83ff0df2086c47582fd286626d452193111315290e1ff81e111d60bf4a198f371369078680181e0908b0fec35081911486081a0f0c8450d66344c1ff89b503aa078410a898b07a206e44758f112632274a0f0cd13104a208c42286a107fe06441fd89d10aee076487c81e10602269c1c683ff074a0dfc17c83251f0236ea0f0c6b307fe086c47591f505fa0782864c4e1138d211668983ff13b6211437c87a3131a1eac3c989d10aee162486486d69a2747344d983ef270e4bdc1ff907f042a344c3d187ab0f2649dc99a82730cc20c7c7cc83ab1c4e432471a4d1387fe344c4d350c98cf243228e6c3ff20fe471e10a9384908b0ffc0f88215136e276c42281b911d93f2e1cb8fca9eff3dfc3bc5191a5361dd28beced50eee3b22771c5971dc545ae17c8ff89dc705441cc8ee29ff30e5ca0c4ee39dc614ac95c46a99ff21aa28a7d083033d44a69218395830a0fdc1ca510fa03e401a13dc27b0791012e1f586b9009639eca238eba86830d04876510ba25e383287ed1c70475253e4a78d1e8f9f161c3e74e99899e3a62361c6c3264543ee2cf916a9abb032c6ae50e18d4250ba35ec2cf0d790fd635f83f492eb0e8c4ba4e41895e3902827c11b209d148e1fb8522918b0a9c462450f8b2e143a7e1c5611f853b4e010937e85c73b4c1714ebba70e3aea3e7c57f0f9d1e760118275055d112e609844a839b0734351879c861b062418644758ab211d285cc34b078522de1cc88b6a10b1df4308507d8d423ca2839c58920e941b60af907ca09b05940c483f7209a0e5282fc3f71c0141360c2816502be06cca1182492569392e2d386a31c9535f654783ab1fba07742b08f1b20fa35f483a4771886210cc3b850238d661674867937d1e894086226930c9e97086c3da8f4b05a64fb2803ce271fad073672881cd0bad3f963f184f102f13f26090917502ca07226e8c2f91ba13f0e0b28d7c9f5f0fe497293ef0cbd3e3e0bd94209efb1404a254f5983ba0fc47ac4989808e26227acd13f01f53d0672893d69e37057c0b280f49dcf0c046e64edd89a20eaa769c22704520b725e8cbd102313ace1d591749cf315dc2c4922495832b041ae4e39816a255a712c29718d13486a0d89629983167c85c4bef87fe3e4a5cec22f15852d460c28b4587ee0dfc1c183150492508a597c16316210b8630082e0962308d41b14afd8b3e3d02576c3ff1e6d111626084c3088a4212560d02106b52afe0ee83f11c712a3e08093f894db0aec6d74a5f81ea4fe2528c21b1a5527660ab904c93af073c4e8c3f727891a16359908103120e7c350921725ca09b432f85bf21f10e2684086b303120e7c350921707f24b94a1c8ec70706)) (q (ReplayFast.packedGroup 6 0x4c347a2842f0a6a286487c945b12790bde17587a30f621dfc3d48ed50b260794840804b07320bdc35992e50cc219741d582fd1ffa445c205819f014e0ba494e900685fb0bdc35992e50cc2079417586c31bfe26cc31c8a6909b229aa17bc1e505d61e8c3d48ed50b26012c31c82f7279e3ccc7fe8149033e1ee43958a8085ef07944d982eb0f461eac3c98639009629c434b923685d70794025819507fe18e410a839913660bac17b86b325ca198432e83ab03723b2c49d8899161a4b6450588dc85ef012c17581e5136606541ff8639042a4b2c025817b03a20e641ff81b91d963ec417b893a85d707944d9804b0c72218c4308a6f279e2a4487c859f0b3a0be43bd819e83cb012c0ca83ff0c7208542ae83990f1e1acc972866105d6079417e91e7037243fc0cf8a43159213944914a438d664b9433083ab0cba0fe471d86c1270e389c3eb8fb285fb0bac0f2878f0d664b94330863909c62972175c78f0d664b9433083ab009606541ff8639042a0e644ca888714c206e4765892d159a0bf4175499580961f760a788b68e4338cc93041e58f461ec43bf87a91daa164c025819507fe18e410a83991f1e3c240a787010e422e0c1e7949303ca073c1748065014e044471d813912111efe54893cf14dd0e261e783888a57012c2ae852b0d2e1f7457746398f7e0ffc025819513a215dc1fb81910c721a847948a19108b0eac87c463987fe012c0ca89d10b121be431c8e788f7f0be43df47d78d124df23dfc3ff009606543c787bf04360e641d283011b6d1f3e0a791228f7f0ffc58a804b032a21123c7c3ff009606541cc86f905f24cac10d8301074a36fa3bdc04b02a20e6420587771daa39247fe81e50a1e12ac58347218f461ea476a85931eea012a36fc2511add1b4e0c581d91ec91b0e02586858cf21a347a9819e8cdb012c1cc853702ee1f5c7a241d38f461ea476a859300960e640ca83ff22323c240a7817703a518e67c586791dc6067a038c1890ac21ad472c80708097400c02544c987d609cc8a98e3b063e389c3a68fb28803085c9c243958266085a1c4c67903c339e471d40719c96175a025c04b00e20e5c1ea81d10f1d04669cc858a80970464431886100e207841cb804b073e0e5467e8388872b0e5c1ff8915042e0bdc5548d0114de0fac7df404b82320e5c03886970dbe07845309083151a012c2ce85610a0229840c483ff0df20be47738a531a9208bc6bb8baf1485012e08c839700e21a5c8418a8d03c20ffc48a821705ee2aa42058a6f0eee1de476a87931fde29fc02590271e85012e48a859d10c6218454280b103ca0524902804a87132aa4537407180e20e241ca84010d6607841ff81b90d0a067c2a885970a3a0be40e886391d921ddc76a81e902924b9433081891f960f44566839f19a6132231cd2e50cc20eac32681891db22ba417c916b072e19e4205902b0eee1dec39f8ed50f7e07ac33680a709b6138431c8ae31fd62b72342c6b325ca19841d586a103120fe450c85612046057c0b281b303623f24a1c83830492008c91881328803078440586b303124b94330902512ba45ac49d86791db240ac496873f0a3a13843f18f6b12a10e561c4807103c2258c46b88d503120ffc1cb86f9037245ac812867916260fac35c8cfd20562bbc28e8b4f0ac21674a2b8f450da61d6c0d9908d173a35821c4c1e1031201c408c88631522245435986a125ca0fe417c839708022a3468e8a61073e42041c4943907060e547d78a531d4e0b342f68b6888030e5c35982f925ca1984545865d10c621840c485010ac216748118b6113ae057c0b29175072a06dc0d984e114fe3a249188130872b50e46dd41f78d9648ac97941cd863649dc2cf8e291c6a4b6436192f2837f04ac09481c480e301c408c83ff020a085c0f08189073e06fc35983f9287210020dfc3ff0232041410b83ff270901c603881e1037e073435992e50cc240948c841cd87fe4b2c5778b130a3a2d3c2b0851d169e16741c681d1080a3b343ba87770cf2397476a8f4503ee052408581e4837f046454886b3037d01c608c83ff020a085c0f08071205206241cf83131db20fac823837f11ae1ae477f8eba80e304641ff8105042e07840e683eb031204141ff80711bea1a8417e8a1905d650d2178c50b033d0bae93b83eb266a09cc18f8f991c4e38d433c8ff880e30bdc577838d03a204141ff840b0eee3b548a580710df23434a048306839b046435c8a91037f4b9433084e7151504661ca8d13072a07841cb8119203a1a6434b8aa9161e40142a88f7e82332654a0d8119071a24b41789433159a2a3c8ef41198d2e2aa4a0d83f7030a1f3c34b89950d722a3c1d5941b030a0bac20587790f26046449690831fde1f8c4a8906d0b3a42fc7ac411985d6102c3bd87210ef21e4c3bb87631daa07741fb86b9227e4fe406c8a8f075606147a880af03ca04640a4806b160206fc0e6914f27221aaa0e6c1dd07ee1ae489f8a8f075606142d585011afa433c7c486c10b3a1a1433c81cd045e0c2419f4b0188161ddc76a80af03ca05243bd8721030a2f44658856115ba420c59e4995872e1b7c4ca839f07fe43c24cac39728360fdc34b8185155243543e7c89b11322b348418b0f209a420c587893b05ee102c3bb87791daa1e4c7f78b011d7e2c1c8a581cf041204044ca468595d2) (q (ReplayFast.packedGroup 6 0x1c602589c1031216742b08501116222b435c86c10dbe1be436c8c050c82389c038903123791b7e37c94088ca3066c0f88400889749543f087930fbe3b540e8903f201a3ccc195908a87b3140422542e393ae348a0e9d03f0a4a4bba0cdc2e30336074c5308aef153606441f283d90ea62b342ae865128be0bfc3b746518d2e0e1c20e82070d561f1c7828101111a2ba21ecc19507b218e69408df087b30654940928f083e0f94a0192831b6d074e171819b029e074c52983d919ae0e4c6f882ff1b9a383488391b10c0e4ac436f8d8c87b32a444318861029e06542ae83930d2e0f64208841b0d561f1c3e487d11e0a1d8c3968eeb122a18e453786af111a1b84545864d01e62f4c1728a7f0c3209240368ccf2392312231cc27322a61324911830906ce16e43a4833d1b0e09446e243d995221dfc1bb8393029e33241ec83e3092737ac30c8f811ed64a94309860706f50f661ec819504264e5a0e9c2e3029e066c0ca81d30926335c5ae945f0c72247a249c2e30336074c0a784930726517c48f8d110ab7107c3bd41d3829e06542ad81d30ca2124e249841d1e0119460ca8fe30ab70f940a7819520fe156c2498cd716ba517c17f8dcd084e4604628825f1ade16c4706463980ce34ac8c08c5089270e1c1f28191083a106c10391630926517c0808963127625742ae8697226a22322adc39307ca41fc2ce8cc90ab64a942de85c50c3f184c6f5455ba51a0dec12589d71bd5124e0ca8caf1a0605ac01f803906834dbc634430b832a1e3a0cdc04b15ae012c4f982e314f6066c0258b3106160e4c0258b310b460d0459185990ab62be4357861f16361f3c24884931e922ca230fc59903aa053c0368f3c8ab716ac35c81dd07da3f749fd83c901e2128a1a0c64901960d0221cc4431ab90d065ed81950c71066e02582e31662066c185c77f1659066e171804b166229ec4f987d9070e066c0258b31032a086c7808af90d5e168c1858b230b321f3c249939f16510c2e0258b310aba2c6c3578509032a086c45588af029e12943248f4308861be433c8d331a7e0d0471685dd0872187c18586510b6d066e02587d9070e251c0a7855b00d2066c38387d320251f661c98195043634423e7c1d5029e3f6c39887350f223d5c293918a8edf4a0c6e6475f95ee38023a9c1951e023f741078419083a24b40338c5100aa01fc01d8273006e0ab213dce5104f50f6618283dd074e218c430814f032a012c1c78cc91b6e37a45ae83d904e61dbc1e18d9f0ea60c743af922f19091efe20d87b1883234aa3c7c37702de054466b477f8d2e4f8a361c3e1280518e62c389d085c70b8c31c86c314a60e8453082ff07c647dc48a877b87224a623bcc59d03121b04139908d22be38d496282ae8eef1864372c3911bd51b0e10686a906ee165c1d0928f15862a6c34b891c8d5308340c285610b3a490c1f283a12876081c9f78d990fb119b620d8d4e8c730b8c02589f315ae29ec83f8af903aa18e432bd155165918e6025907f116222b4826941b128e13e458d8ebf09e62c8a171c04b1382269c4c5899920fe26d40ea82e30bb345541bb42e38096270417f852b0abe0b8a295d45f11d6186443842e380962704a2f88eb05fe14041f281910b56208c412852b138e3dac81884e713a60404930869d1d6a0b8a295d45f09f223aa187d0090cfe4d6a17ec39121050bde1fb81851e1a44a2175c6972105079620884151b6d074e18783768097012c0e983ff032a07c410a81b903ca0be4a1a41d380960e647ff82f70d66012c17581d303ca0e64529886310c2420497293210cc24b6496d82f30eee3b542958a6f03aa3ff417e819e8a570bdc35992e507f2012c0ca83ff05d608540e98f13057a2692205c1490f722a0217bc04b032a0ffc8e382eb83a6400c1ff804b032a27442c481cf07ee06447c9839905d61a8483e909514320eac84092d90e7e0bdc17c840b05fa1ddc9de819e85fb3dac0f283ff04da012c1cc840b0eee1de476a86b122460524986844d23762d0a17bc1e507fe09b40258399116e1b940a48151160e40840cf42eb87fe012c0ca89d1039e3e4c1cc852b05d64f3c96d86e50eee1de45a48ed50f263d5c7fe819f0d1a3d0c5598b3e85d70ffc02581951f2614ac4e885890aee15741cc8b130d2e1be417990110d51074e0f2804b07320bdc3d187b10efe0bf431c86b30f461ec43bf87a91daa164c0f2804b073206541ff81d307fa0bac20586a125ca41f40c889d11432195c1d581cf03b623340f481eb0502067c0a480a70fae4c3491c8f1f227613d454b42eb809606541ff82ea85fb0bdc025839905fa19b478585d9241e298a336c7a30f621dfc025839903a64b6c0f2804b15264f3c54e42fd85ee1e8c3d8877f03ca012c1cc82fd0c73176496d8a488bb3012c17b87a30f560e643e742fd809606545f742f783ca012c1cc82f705fa1acc4ca8a611112221c54d8acd25ca41f432b8ae925b61ddc76a8ffd033e1f5c91c84e115b90bf617b82fd0f7e012a17ec52b07fe012c0ca89d10aee162417982fc8a5707940258ac3279e2a9217ec04b0aba0e641ff852b0bb21aa217bc04b032a0ffc7c987dd14c10bae7798f4a83cb012c2ae8399032a0ffc31c821503ca0bac3d186c30f563d5c4d982f7280e479c0bd90ff1a2a46e40dc8ebd033e0f3c0a4859d0cda) (ReplayFast.packedGroup 6 0x1c40f681d303de0f841d0855a87c30e840e882830d7251741f08376879b324c2648c6885fb033c04b8095079107be17b81ed03a601c471c81d10bb2167c1d08283068a0e449a341d385ee07b4038828305fa034c71c83a1190a074c1c88a6083a70e841f293ef03a6222457041d3841a3c3c0e783a107ca4fbc14180d3079a202c4ab81d303de15841bb43cd841a0f9478781cf07424fbc1e681d30ac214741bb43cd850616fc2e688c30c9618ec38342fd85ee07b41a183cd100e24b440589150d2e074c2b082fc879b07b417b83a1068601c414180af0a56298434b83cd0ab20f8c1178391234e0ddc2498fb88ab31ae42ac82fd85fa0dda2acc3a107c315841c883e0879b298403880af05ee07b42cf828325ba0ddc1a283cc8a5706241d0820d1d060f949f786a91da62b8228ec597015e1b7a1f0cbdf1f2a32121e6c22f07220bb492443458ac23c7c9e692c8867b1a8c82942f780e20a0c47580af05ee034c19e81f1042631a219ec07105060bdc06989cd11d602bc0f6898b0a3a47d408084db13a50bde4d381ed068601c417b88eb03e2084c0e880af22aa0ddc280859b067a26d41eb83e31a3d0cf647582830d722e446958c69182646a488482f5232a3f1217bc98b11d60cf48fa810105ed0cfe1f08ef8867b23ac0f684e713a6436c2958419083e18e217bc4e713a507b61a180710096270456b8345164615640f68a7b03a2012c45888ad0d2e45543588b2d0e621cd42ce8b990eca1e4c57c906d0d720fac11783911fde2c6c85f92e91cf6008c13e83cd06120cfc19e867902922aba0f6c04b164602d4105804b15ae07b417b8b2c8ab301c41a2804b0ab22cb40258ad7164602d496e4559809627041a28071050615846a4828301a6012c59180b517862b5a1a2d385068a085c0258a7b03a22b5c45689c106864554596939d1636156439b92ef15f11cde02588ad273a2c6c7e185010b3e22c435c87290e671384594472989324d9c7d1434580962704038834528361ca2371c7950f363c1439b90930dc51ca60258ad7165a1ca44a380af03db055c2cb804b20121e6c39b8f0103da075457c472980962b5c596820b269a251a1a2c04b13820d1417bc04b116222b417b434580e2012c4e0820b0ac2167c37c804b128e02bc45888ad05060d12393cf9523c91c1e0578c8c8dbf055c7224629a14e192c31490ba8d5b050c8cf46579ad6323c1458daa871347948a093551cd10d164948c9286870d0c4ed8aef00962cc41a2830f06ed0d160388aef07120d144b1804b16620a0c2b08d4915de4d4430c86ac8ca31864a4d434580962cc40e88105015e45541bb8561068a19e427c8b3f1e8613cc5a443459a5616741418c691a522e441a2438980962cc403882830422258c057838901a6147664984c9883e2d5a1c4c04b16620744577915506ee08444b183890cf23d0c264438980e2012c598821112c60a0c0e88aef22aa0ddc2b08d4905ea1674057851d1d7e3d0c0a4815f0d060e246028c931e3a468c35c83248713107c5e583888a3b258c264c4f9167d0e262ce841f1b9631fc1a2c6c523450d0e577807100962cc454889db1d062c4c0ea820d030a235c46a834506ee165c0ab867f20120f941d0932703a61e6c1039163256a50c494687670e6e0b2c18483251cc60d0c0f685bd051618446d9434593b6012c5988a9111ae23542b081d3841a06147b7419b9ff635ba038c19b00e2074c5618a9b029e05ec2ae83930d2e1ccc3ab41d38712066c03881d3068a221c444819503e2498c56684c905d62e840798ae309b62ba2264c2ff042650521c4c19b00e2074c1a2838905fe053c0bd81d1268a498c9458757014e19e43948ed503d2166458386491fce425a1c4c14f02f61a5c3ab83dd05fe1c9c3948e5d1e0a3b5482b900f04e603647b1434595de066c03881d3029e05ec0e88393268a1d5c05387291daa1d8c17f81e90b322d2432482b5045a0d1433c875b212d074e0cd807103a6012c56b814f00960e4c931928b09920e2457c44c982f607443e68e310ace264a175c30107d6447412584c883a7012c598407180e2066c1758ac31536266428e81d31549147654d83a10a3a4d443bb451d874206241ee887510f22a6c0e8891f22aa0ddc836859d0d721b043bb8f6b217e3aec0088249203201d40678e712422170c07f8f79157a137455c8f431c52377a1c5c7070cad0bae038819b0ca20ddc175851d134e2bbc56683a10ebe24b4108928e85d701c4328837707160e1c1d089db05d6269a1c5c071033619441bb83dd270e14744d3888903120e2a328c0710336194436f83a10dbe07440c4875315de22244438acd0d5e0f5c92a87df0ed60ec4134875f125a084418291e91c5e030496f475f87ae0f8c5d382fb129d1d4e3a9875f0ede0f5c1c886568edf156c49d47538ea61d7e1088ccc8ea7258c2adcccd0722156c6f846df93b626d41eb87072502195a328c0710ca20f741d093870ac20bfc13986df174e10bca2b873d8d961d32383d1270ebd1b7e1ee83a105fe1de232bcd111be2105c6f4465180e2066c328830507ba208c4129281099216e4125925f0e92232a328c1f111d6084c17f844b85f6340a038c04b15ae066c0e886570336012c598869713e627044568ad70ca201c457c92cb17321cf43e3844b0b322c8c9ce8fef1635)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34aa135ca39192612b470984ab1c0e17c429185150166136c51f826b0c51148e51884eb147109ae6288025020a09aa1d3c25f1add09ae14183a704e636bc046826b1cde02da28eca6d1955145651c84f3120111c61b5854a83db022c08380b683a700dc94440b383da286c0598d2b041e082c513897703a64f3c52341d3a5c2148a059ca1b03da074c69580b3144e086c70c8a4707a6417a059c0b312020bfc17d8dcc87c346ec59d84eb16850f36275895683a7481c0e9433f8516324a185cf9d14220f5c51441ed83da0c2c5238a271e4e27aa0f6c30b143627ac0f68a26816727f451c890101a602cc649430b93d63e3450d8961148d07b61e88f2083a7255c2738b4283370b0c6f74197930a49544d740e398ba31ac2858c6e80e3405c94f4069809601c414181d3032a038c6028c03033601a40f6816f16ba4cfc284859d15ae22240cb8f4f007e1294541948926c6050c6b78de5061612e474a8e070d9200d43408e1686170a0c5b38e1328fa4f420f6c0690336038c0e9807115de07b40ec82ef1b9907b666b815103da221c44486b519260f3405a8ae31c52383430094651c2907b6025830b15a901a60cd80e303a60654038828300d21e7c8438c93015e24b2034c28303da0c2c49680af1926034c75f806883db012c56b41d9825634aa0cbc2831926065c954830323a9066e03880e303a6053c28e8cd6832f0a0c70986d5052e066a071c1d3032a01c4025833f03da2bbc56b80e3032e2bac0b7815107c2106c9408cc8832f1b2c36386cf00962b5c14181d90ebe0a0c0258ad703b24aa4367819715c62d7c05a847105ee157c39b447188364a0464241978506076495486cb1e86065a0ecc6cb0d9e0a0c9e0930d1e8a3c7c2af8197832e18648e7419788364a043ae40e380962b5c34b8887111206540cb8aeb02de0544668863b15c6167c0ec80a7019211c433c8e35159a498c530820f01c511c60a88597110e22240258ad70a221f2c3718a61079e45ea0ecccd118be0a541818cc2832f012c56b888711120654141859d032e1e7c5ae84711e9e2a0c09f81d91c6a2b34931911b14c107660ca8b5d1112221c1418f4f1506050c01f93630f3e012c56b85151ff6145c0ec85d915ba04a4742447185061d4c20d8d2f2502156464241978b3a1a5c2d18283079a18e4571863b19a2065c9868f450abe4e9c704419797f22fd42ce85010aba1b14a4591130abe144c01b8add1c0a312c2388199032e14b231cc04b15ae0f342ce82831d7e03240618add24020764181849283b303242ce8501110e222436284e115d2459c3948fa315062b340ec926314c10f3631c83cd15c518e62ce82831d7e2b743288f1f0f0e138457443e185de330a1e6c0b5076318ec64641ed867e074c0ca80710506012c56b892d015e0f3406981ed00962b5c1d8815106ee3afc1f04493850638d436d86331dad0cfe03881d3067e124c31c819502de167414186f90d521b1c36587350ebf51cc01f84b9096a4d8c93e94568e6b124c0388283067e074c31c86f90d524aa436586c7032a05bc2ce879f228218ac94f93c30dbe002c01c91830a6a14dc39a47379e46473a39ad14118aa04cc20e8a548dbf05ac9b192968d53074c0ca816f0b3a1e7c03882830ea63d3c01f816b26c6050c2ec925d175649b2336d0011a4917661418be11dae132439b93fa8993126c72f93c31dd9124e03881d3067e053c33686a91986053c0cf85d919a2124c14982950512167c65b84c926751aa631c833e8cdb0a0c2ce863919861b7c1418293052a32dc62f8f1f21de4c3231cc3030df1124e1418cd105260a541448cb7267632f402090ef012e38d491a433f83a6053c0ca807109260cfc0b783770d5219b219fc07103a606540a784930506167431c879f210e1cd43a986c70d964aa48a0929f067e084c3abcd0318d20a44671433f87be16740ca833f03ba10741e391850a6a14dc52a90768ea70a0c63c91e524ba1cde35c86328e6b01c40e98195029e124c20d841f1a991c1e6428d5b0516367a31cc59d032a053c24982830d52330c31c86df99a21b2c98693c11e3e317c1488cb68c730a0c1498295051232dc31c8c5e8d53053c20f8cae8cdb330c33685d919a119b61418293052a0a2465b933b0c734f2c65e45d98d9619fc66a455b9a4a389467145599ab60a5c6f6452b85060c1a034c92d032a2b740348c51006e41c4067451d850608bc1c78d6f1f2237c2264d0f71979124e141804b128e086c0578caf03da31a21d8c2f5160a32ba1c4c17b25ad0bf612c8d4683db1e7c84341d383a607b417e8a7d134d0bf60e981ed14fa0bf21a1d0dd047601140e142fd85fa074c0f68343071201c21d7c3e528010e264da86af03aa0c0ca2f83e313160f5c92a87df0ed60ebc1d88dc1061209a414382850512321c6b18f9b1bf90bf60e981ed14fa07b40e99405131607442ec80710d720a0c2ce82fd1e3e49748d7930c85fb07b403882fd045e0bbc3368d6e85fb01c4940934685ef0a0c1c441ef8d9651ca0e9c1d305ee07b41a1807103de0bf456683d707c63804941894e85fb0a0c49680af079a06241d086b907ba0bf401f80371c9e0f8627c8adc83df074c0f681ef09260ddc2ce83e089270744a2e43e180e20d0c0f682f703a607bc1f083a105060d14249893b07ae0f8c19b449385ee) (ReplayFast.packedGroup 6 0xa646d7808d0c4209bc70687550c32399423784811c82381a39ace1305660af439a41ad980a300c12a825b1ade38346f88bb30c0a180c6958419035a086a39bc8d106ed1b763ad868d2155189e2ba86dc83b315dc85a4111830a0822047c08f02220c0c3bc411185360764183408f811e04a46c68c5104aa189a047c11105fe363406987371ade023c868825518a1023e6c68def081a383404782e68ef31b5494387788223363418382a51ade37bc12a8c51022234aa3bccd6f1b1a30146018def04aa314470680bf220e07047c34777843608123b7c7b11bdd1d9e61a8c4b051e30423b2c25319e51d8e27c8b348ebf1d7ca168d808ebf1d7c12a89451ab51d7e613825318811d766c38deb04a6359a3a9ce0308e63122379c6f31c111c5629a93f28de7359c1468da68dc7359c62482551b0d1ad612a8c388ca3043465141bd837a06ac2a5463980220024042462d8b5650322acd0510411148e08b810f182d1456719838088fb000c5b542d797fe4e345f642a99892098c6f5426b852638220cdcd6704be31220b8cd4304be0944617413b99c60a4c69240bd88de115a03cc0bd00f2451c70640bf806e04a475540799c1a384c05e80bf00f218040b88d8d011e324c0cd8e53027602fc05e82bd1b5e0a3c0468079094a009416b419b80f202fc05e81711b1a023c6498e13094a35bc14b819b27b236ba0cdc0bf057a02f209dcc5109021302047c6011c2612949238d6f057a36bc310828d0336095462882c91956014c04787a10eaa09ac01a813a84d74ebc7034171817a0b0c05f40bd9c1a02fc13580bd0c5231442f982a71c2a01e42528ab1047e39840228e0719ae10ac0b88daf0442188c1548d8d0bfe096c6f888c5068e385c6f285e10a450aa6753826a82e302f413580bf054e17cc11f80090c52314403c82b7253e36342cf86b90dae231412d8df0817b383405e8d6f055209ac05f8ea71b1a11f46d7828b1926095462881711bdd11f603c80bf04d635bc7538d8d0bce385425282bb1956014c23e8c930a2a00b408580b90e1a1c5c26580e088fb01e42cf80bf04d60aec65582291c2a300c60284b51d52133c7e78d750c5a0eec35c84cb1c023a541df8a4113d20f546958a2308320dea0a6c04f021a038205ece0d1ade0aa470a80bf00f2129405e8daf0c4605346c68def04aa31440b88c930a2a18e20b8c129060e434420682e6829b09ac2f380bf1c2a01e425282c11eee32ac2378ea10eaa1d6473287130ab2324c25c8e07006a179421e40bd817e35bc70a8079094a0aec6558651056e3634029847d1926145401680bd0e1a1c5c265810b01c104ee7328743043a10ac2f28441000a08cc284813b029a0c9c0b88cd68ca335bc05f865118a10aa61358e15017e01e4252828305520a746498daf0a2a188c31cd2ad0ab1189e39b8d6e8b6f384c6b7829708fa324a2acc02d1d0d148e3de866f0b6d0b5e42d80bc84d738540f6c6651c2502fe706826b0a461b8c0f68dcd16fa0a0c1558f25192611bc24080bf1c0d09ae7068d6f1b9a01e4371852305ae18042f38625044e09aa291c7151b991476141823e874f120430c42d784a23632135c2d91e4a38f416b86f283db07b46e68c511c1a3a9c12c8d8c83db384c70683a71b9a199c70a80b38bda1d2203cc1ed00f202cc3148e0d0c7211bc6b780b303da01e41358c930a2a179c8f18aa11c0e36bc14585e509561562135c2a9243902ce7068dcd016607b2088c1bb043501e603c81ed02220a9c5af8bb31c1904466288d6f0a3a07b203cce0d1b9a07b41358c51074e01e464987531b9a044401281ed044a0a0c15086270a4636bc3868e07011a1d4421790ab2432385430086b51c4d1d4e7368e07095611cc515462785060a8405b808d1b5d01e61d38dcd03da0aac7cd91c100f209ac2448d832156118c3a986271f151d4e2f9822528f109ae79a871480f33144135807888e30da4238463980f212b427a807884d709ac256c4ef145507b637181ed0a5a384c31c8c93095a01e42d7c4fb11f507b670685af03da384c394c5ed0cca1d2470a45af9c2618e464984ad00f213d451541ed8dc618e46498e1308de16bc0f68e068c73384c3718729025218e439bd2471c191cd63328e148e531b8c7098729232e00dc06888950132383403c91e308f6381c26884a9146a139447d472981a60a9431c43a798a20e9c6e640b38cd202ca38ac6691c291b8e70986a98cd63732259c4fb0965194612a86508d030d9c7da4651856e363231ccd6f18a209546c686650bb30b0c70a45af8cca385470685eb0e9102fe2558115005e176405f85af0e1a38343a88de323f636ba314c5f3054e2dd22ecc02f022a12ac87380be8ab300bc89e843c8a4711bc62881110a46384c01784ab017e1c443868e650ea210f42d791fb23c236ba291c02f052a12bc7208e67017d147670682551d4e36320f6cd6f18a200bc72082970f1a095438a8d8d03da0b0465544b389de12ca28ac08d01161472259c4f51295127e2f8909c84d711cc70693a71c0d01e603c8dcd0cd619a47098e0d0167451c70a407980f21454094811f1472300c60284eb09b628c451f906b0ae616142c3849f0db20aa475684b3091101e628a80b30a4609ac03c85591b9a0bbc17c89fd144e09cc86092df07be4ec41a384228ab309ac28a852d825a)) (q (ReplayFast.packedGroup 6 0x3ba245dd43709b1224e80e80f78c2203dc26c941b123903f64a58595030a0fdc52a80f52846151403a8a2481ef012c26c86110d3626ac07e819f09f6201c75f8fc302be03da07ec4fb135603f4308804b02ae249207ec89309b2075434c8a45117503de3fc84e3100e03dc4a180fd1c7922ee02584d90c221a6c449859512960e7c80c904501ef13ec27188071176250c01180f71c79201e27d88069127136434d839f11251bb637c80788d37012c30890b109b2082c7dd40f18dda03c2204c69f0d36389c359915d1bfe1ba42044a45829205d2435c22b10d5279652282b482eb164c0f481751fc926aea0d84d887d30fa424748458c32158c9f84685a6e61362308c4d9041a06141f282071e1a458c1d093ef0c22490c07a461189b21a141f283a1041a458c9f7861102e6003c5704611841a06141f282071d060e848b18fc100be50c478785891d82071c0e18563251a0c9473185bd0ba2184401d82c126c91a1626c8185041a0e841f2820722c64fbc07a820d030a0f941038ae702c60e8485b944289b326ac42286850096086c26c87011e0213ec49849ab8d0a012c42289e489b3211402584d90d0a24949cf84e715a521167c6884512b626aa4e4d2e328fa47524d5c9ab0b26211407487ab1eae49024d5c8450d0a13642c99139125d21167c684fb1089269e34b86a4908b2114342859311da239e34b88cd87223fca0abc1571dc1211626c868509f6237a342cef30d0a517c02588450e02269a422d45f00962332342d45f0096136434284e320fa2b4a370c4ef09c62722342c68528be1364779884500961b82422cb470d091b8656c870115f51a16025945f1386164c77983f7135646743d38f050dc113660c884d911ce1a141fd86a11432274483e857710891a1626c88e700961be44e88a9722b61a149664a9b9cda2ab2466c4f511992a5e2bb8f5c89b3012c47389f3032227442bb81cf0b1213648408593220203a43d48ed503d21ac40a481790d1a3e2c7eb930d0df249ec217873e89b3239c4e883f72102012c40e881f13ca504454b812d00f2515437c88cf20fa4b6432e84d91f6638a44dd4a978096239c177881f103a27441fb8dcd28aa1be446792d90cba37147408fb28a070c5c2814a939cc23eaa11ad3ef046a05840b48a92846b4fbc1b1835f046a0c54549c0f50c792a361ce835e92731efc49c4a11883e01e2473cf8d1422239c540c0e90f563d5c2c992409423284447349458ac225123ecc0950fb1132624e84c8831f1e3c0c74271821a09c23b1c1050ec529fe8b3877888a31a2422841d38236074a53dc6992889127e25c849e94e74e0c8a44a6d9c1605aa532d3ef211929860b3904c888b47b42224a55873e2d422edc3270bb5292600c8d5e8c7b1dc4879456587ee15922e8c5d128cd12be257863c94830c9c6664a11968e517c50840f582020eac07a4a23a3623832473c4fb03220fa4a2f901d11da238435787a30f4e3c1483c90890c9a3bf44734a1181d21eac2c9839b11921cac7b6814912a61ee41bb4a0b89c613bc4ea8f17139d252e2b1894a88a31144986440787aa101a26cc4d91379269e4d384f515e1279627d88e2934f138c2778af51ef62bca466c4ef119914a61ea8528934b0e7477a4995a4c627aa458c84d009622c23bac2271a8915a653d804b13d5101e20385298eea14a472e8f050ad2159c5c34993820223f2466c9bb119a26e24c2c39b0d5525865ee8970919b13ec47184e31ef626f23e9c1d511991d3e3a787d2834307c40d0493389ea24ca078c0f104ca151c10345118a220dda4a7cdd3095632024a5c39f0312058c03d81c8928b06c49e4492983ae2842450c24b254106760e8817b0339154e90b92150a2906762a98d0502a20672420c8a10096210248ec931009623d246ec90b009623ba46aca7300962792465c93f009623e2370c6af0d2e2234370917f137922de0e88a64915f30746338107193122ae3578ece912b1f8c33f89248e43039c390448fa2c6123a443c17b03a23cc2438d025143921861b88bb690b7043c08a8c0a9097044c62d48239846306c14b8c0c84e3013c138480789de25023c6c2a11cc101e6706878d1d4e01e23c6ce0d00f2201c6c68c5104aa096c6b78df11d020a9c92388c50b863ab4730878c900f363462882591b991c2e1b9870a8f971f2c60847dd89ba13c459447958f2a212a3ecd3b503c51f3e6d28cbd0a1636b23e6d01f0cee389a1f0cb3307c11f2e61a828b184d1e866d3828b1acd1e6e01d82408f2b012c456418b83164e823c7c43108663b72148cb9f17920a445b5478d8b3e36745d6478788fa2f223bfcc5f1912142c648477b84ae37aa354cc5f0656320a328d1d91c52034a2eccd6719160a2c6d341ad918e31a20b8c1ad02e235ea0f6c297192501e670986a900f207b42ec42a9855237120cdc19b1b89148e29186511871023e0478c1e8ef3001c00880ce8edf049c8ac451f824a3492178c12b1a49023e6348107193501e6706808f1b1a373403c825104b2095c6b78c511be217b492692b119ae385c30c84810906381c28f82f08e6b0704755912e8e5300ec93846b58506033a296c577287d06b60b886b51a9d023e6c68e13011e06b42968c50835b09540d68d6e811f384c04781ad8e523832047c08f1b1a1dbc64981ad18a2384c18382830e6a) (ReplayFast.packedGroup 6 0x26d45378fbd1275241634b85931fe523f65678b1311cb256c4db487d81ee01a242ac3a110aa21f40c888e5120225dc03382fb1bb22f5c61e84e7236218642418e4b147d23961f281911f1a13ec46c8903227223842c8820922b623ea43ec41d03220f9410388e510fa2402472c19107ca081c27d88e189c6264a43ec4e7020228fa42ac87d07423e3442a47299a1a33ec67682590e52309242ac8bb13d624044bb8855148d22ee45184fb11b2498c47748a389f6240a43ec2d91436217e27d88f490ab427c0bd926a901f44e450742d9873a0f7442a880f060a38ec5aa827322a62e842c1874d24464eec1b386cb05ba109c09082d901e61d6c1f0c48907c10ef67c083bc8fef1fdc673485587be1ae44078305270e38ec13991530aee077c54b841d073a0d9c16e80f301d60eac9178ebb21821d6c8c780450e6d05ae063816b2781011e0238a9a901f0e74407485386a64c92407c2ff07ba09cc8a9836724460e841398e3b0aee077c8a9907f0426109c407873d0aee3ecc8c1855f1dde463c94948178c921d3473f480fa0fe084c13983770d6205bc59086cb228e239440781511965203e6838d3905f619fc47942fd902e203c6bf82fc85b30b649274817901e30b41288c32901f30f46bf8d56901b00e436f47ff803a0044004801904f11fde683825f18411fce27184fb11f91fc62af87eda30a39d48c14279a70e09e23f5cef1069a507a3e9c6191b9d1e7675f92e902c23f44541849d215d1db635c911e8d630f7c5a046a5856a0ac411b8eb481fb13ec07e4643a21a266a2f1c0130bc507ae3d58f570f523b543d38e5d03a205440bd905727ba4ffa07ec3770c8607ac352876d06ee03f432181eb0d6230a43d5879307ba06241d0833d1f1a24bc2a789a70fe61fc435c867920561e4427789268f23167c48c46b183d6190c1bb90eb11bd1a9607b8d31120d07ae1bb87910eda03f455180fd06ee1e4432190cd1f1a30a43d587930a9e276434b86a50b260544614881707ba4e1c3d48ed503a219e4271902b134603cc175898f102e07ac35880a71342167c7ea913326711e4607e8aa306ee190c6988f8d01ee164c531869ba27225f2321c37701fa1a6c2a7859318521ea472486430746079418983dd1e063c545ea91151e2606246ca8ac105960b343068771163209fc8f092f31c691bc617789388d3703f41ee839d1e2a4fbc78982cd16721e64125827f05961dc4979464381ee168610993e089b30c0c87a41e58456089456040fd9f1a03f20cbc6190c263a044a582370f3905d60f28df082af08445bb40fd86ee055c07e8d3112460f8c87589cb133903f60ab837701fa24f40ba90eb26a226da0bac4f5160503f61bb815701fa1a5c2a78c290f561e4c0cb84d90d4a0ddc61487a703a239741d185a102ea19e44a587f50fee052480c835f09c60c5449b802308c2128407c84d08b4301f41088e4d02ee42948fb44d98fa624ca0cbc37702ae03f42c9819709b244e447044d998521ea476a887d09c613bc4d88f69135d065e0ab84f50b2644e44d640fd82ae0ddc07b8a7112121a5c07e8a5727c613d44bf935114cd03f607b885510a6065c1d1821112ea13647c293d502ba03f401144d989ea299a0cbc69701ee164c652897e82af0ddc0cb84d90b4229340ab8a7d125d168626c80f714fa1ffa26cc4d9185229343d489d926c113660ea84ff01ee164c2d084d90d361abc321815718521e9c7828791111a12448ff8a5c8c8703dc0ab84f514b5065e0ea83770a9e164c0cb83a30de230a452687a70f521eac72e8ed50f261f4c407880d031242043f687eb12960f8c17f833d14ca228c32189e5046e175c13b885e8c87252c32180a7018a34ec01181492031228e0c48be7062a3ecc555864e912b167c21b47eb949a1faa3f6c377032e1bc43e98a4d185242040c4880d101e1ea476a83a303aa164c49086b103d62564053859f07c60cf47148445098239ac72d949a8fd713d44a946f1832e0e8c07b86f102fa245a378c1970fa603dc34b87eb0fda1abc1d183770a9e0624378890507c60bfc19e85031c4e30a43d387ab1e0a1e4c44690791222193435286791f662cbc5f388079c6e18f2378c0f70d5e07541bb8c290f4e1ea47828ed5111a41e435889110c9a243c37884f512191f4e10883a30f89065e1bb8197149a1f4c87f88ec8fa7065c1bb90ff100e1f4a449c0cb0c85201e5268a0a8c8742043248643138a0ad4158823704ea175c719833c8fa70ddc61487a91daa29340ea859313361ac40f589cf014e167c18184e313aa3da40798afd093204cc01e90b289d31b1c9ef419783aa0ddc07b8197220226320cbc1d506ee03dc0cb910111b5065e0ea85930d5e16841bb84ff18521e9c3c884910f523b5478280f70fa61abc4469079130e19348ff8fd5130613a40cb47ff82ae241a34dc0f7120e1c0446d44d981ee055c53140fd89ea138c53380e714d503de26c869b01fa167485f80f71e5e1ae43ff8105030a18440258f5902be3afc40347ff81fa136434d80f70c22012c2ce90bf1e5e41b444a8a5e81fb136407b8a8f112603f4308804b02f313c42738b1e81fb03dc26c8a8f094a05e444980f70d36167c3ff8c290f52392430884d909ca012c45180fd20122b4a44ad4370ff103de27d80f69127224c07b88bb0c22012c3f18925112a))) (q (q (ReplayFast.packedGroup 6 0x18f43a48df285d71b94048830505b20ebc13d807705d625a44ef926314010bae7c68a0e84f726cc03b8f8d04f603f404887a30f561e4c1ee859307160bac34b8ca5174213bc4d042eb8b3a1ae44d4872b21ca2b7c33c87f084f726cc13d8697071601dc4b482eb085a1cea175c09107ba4e1c0b5838b00ee277c419896902f61db482182ea84f73e3403b89b3141d05ae04882d90d8501de03b869704f6164c466407784f601dc048816b1f1a23943808a0a82d7024416c84d9089609ec07e8077064e024418282d9082e2e843b6827303be1cf435c859d064e38d4499816b0dbe463c860407784f603f42ce832701220c1416c821102ae1bdc9a88741095a01dc02392c90d961cb203bc56101220b6403b9048895b1584063904902be12b23a0c091060a167406586490e5b205c15a44ad829203dc05380c1095a155469d44ad90ca219c536438b81220b64401427b84f615541c58091060a0b641d786e5095a0e4c396890f13c11cb60489263121112b6048830505b20ebc193890d12d509ee048827b09ea2e84256427b8d720f743ff938701220c1416c8bfd21ea1b94193872d02a60ddc2ce88851ed6157c22f86cb12b238cc19e92e904f51cb60488ba112c1117e2ce86b90dae105c3f6438b8dca024418282d91f1a0ebc4bc89ed02a60ddc2ce84f51466157c22f87d102a60ddc1c983270716439449e83cf0cf21a4c8c19185031a0dfa372c091042224da342c2250d09143e2cd92c8894f392476a93ff094e143a33ec96b12ca1f044bc44b381e63aca1ecc887033a019412d826304c20aa46bd93b31a9d0f363b184b3079a254217fc59d259d08d642a892e83ef214407e88d682ab16042bd912f203d03ee47d80f712ad024604882d9126e0bfc1ec823510ba0f9416c8191067a2e9c17f93ef041a3e34412897705f601a48408a650d4a1b940fb81550cfa24647d9816901f51b965d98dc48cfb07dc0aa8f3f06b9187e80f9188846b0b641f293ef032224dc1068f8d11d6258c40589010d2e0bfc4a9833d129624ec84081d50d5e299435280a7127a0bfc1f282d90f8e1f247828ed51c9241e49ff85110c9a08d21ecc4fb07b114963d5842d8f2624f21ecc09107ca0b640c88937041a18440f88f8d11b6245c3f483d92102299434b8611073623845e2820906ee1a347d943d98c220f940c8833d11e60e4c0a984f506ee23e47b5861e832f1934403415583ee0d8a048c525126e084c47a869906ee0c9c1ec86e50e5a062416c83e3067a4fbc17f890701220554431819682ab1abc0ea859709fe1a5c2d1833d05062e6492a8fe907ae1e9439887df02fe060406d80ad0ed61bf4955842d0df61d041eb855105f6257c6e7867d176608cc6a84091926e084c1ec85250dca1cb447a869906ee165c48386af03aa154427f90810d2e168c0c482d907c60cf49f782ff05062454402880910162e6492a8fe907ae1e9453286a50e621f7c0bf8181014e257c0f386fd0cf205240aa809106c624840028bb3053e18743aa826f1b61241e0c482d907c60cf49f782ff1276226c0cbc2fb032d23d649b821307b2149437288fc8e5b3e3403482d907c64fbc46b818905fe0cf439681979b8a186473e86131766158c48c8363032e06c42328ba28dcb062416c83e3067a3e3407e859d0ac2275c372869909f61a5c2c988cd120e293449146e58d3213ec37248178ac21d6c8c6927125911b96372892e8a4b0f641f182d905fe24dc1098f8d102e27ac50d8a47207e149447a92ef141923d648083d709ce28fc2d386970f4a036481f8525109a06248408a6505f6257c6e78bcd0cf218644228b2f1c7a279240bcf8d102e0ddc34c84fb0aaa23bc47a890325de23ca40bcf8d0b1e13ec358c8ef11ea1f0448143d985b224dc109818905fe0f8c3b68577287a2d5435c8ba70d62158440b83d922be2994365842f2591205e13989b305fe205a358c76d0aee0b640c483e3287a454c13989b305fe1ac45908a65001e4f6c96f4959a31a45dc15a45118cf21a342884917922e258a46dc8db11d6184446c4953a30e1db24a5c069120124f62ae8984922f245c3088902926f0b649474933a64a24aa493ca991511248616c8363151a08dc8194323996e35942858d6c84f7394473d8023078e0c8c13d491986c6050c1ae49119222151c234862e922338fc26b85870ab103fe0b0863d01f203fc7ef4905814e1a9246fcc37083e311211ac23506ed1dd66bb8df704c2315a396c2fb12c51a1695d877488974e5c16cc2d91f1a1cb41ce806885b3112c3968f8d074203f434282d9070e0e7446f86a78d4e2414531870113191a9e2aa859d149a4c4c3d587930d4e19e4a30814909ea3d14986855f0eb6186472a8ade8e5b112c16c83871f1a0e843968a1b148e25dc2ae92b328be27aa396c44b28be3e341d0839d0e5a0e1c16c844b121224342ae890f8d2e1aac95987c71e0a223427789e91e2e279a486c96512d21554977472d941e27b44bc815306ee167427a8a330abe117c3e893050cf24614a2b875b22421074895445f8e5a13bc22f919b147524262778a151e2e4dd247ecf8d00d1112e1ce844a91db03f4034444b85fe112a46fc90511f92156483926311bd112e42a8f8d10fa0e8442a8f8d05b20e1c109890908962414034444b80d2112c497870111d9242647e8697120a) (ReplayFast.packedGroup 6 0x58420e91d50ef240b417e416182c20bb49d2416182c22362171c1ed049201dc78082e311e227fc4ee8b0b12cd0b8e12481ed1e020b8c03b82f7060a50a48d78d2f08364efa182c2f705d224e403b824903da3c0417186b907ba10947e28f5f08161e7c40686cb0496421c4118305045e096c66e42f7849207b478082e300ee469478f91af047608f469784510e6d0b8e50788f313be2c2c4b441ed80ee0e8417181ed05ee50a486e8ab1083e0aa20f6ce83049201dc4ff89ef03da0d0c1bb42f785c6092417b841f09f6496447942f785c60f741d08189287a092417b837709f6240c479834387222b1a171c3a100ee0d0c12484fb05c5102e1ee8425270e1ae47e28d0f1ebe052433c86cb0d9a1ecc5728377077e1a248658f7885c723c4479839126950b6646f841d083230f2124c3dd04920b8c03b80f70f461eac3c980fd0b3a1ae41098593284e0bac13d8305260a19e47aa87ed0836157c16c435fa70e0d9c1258efb07850c166708fc51ebe203460e82551a2e3abc67842e384920f7417187bf00ee03f42ce942701ee084c21383050abe03dc10982d8860b167435c8d490fda2e44365872685c7092407b821307ba108407e86c10b3a01dc17185350a6e4a34263833d244e0c7416082c30ee20d7c78f830486bf157c30c8ae5118e194463642e380ee03dc10983dd084a03f42ce86b91a921fb43658b911f2a156a124c0fd01ee0b8c0f6c249074206242ce816b00ee29ec35c83dd20da158419e89d706be107c36b81ed0816072428b8488881715840d880750a3610bc75d435fa17a33d402c82c105861dc475d4249874201dc1ee81890b3a05ac53d86b920da158419e89d71a8a0d7c1248eba82d715840b5435f90d221b43f742e385c603f42ce86b907ba0e840c4943d05ee107c36b833d1cfa383217bc59d00ee29ec1d093ef0ac2062421183d9039205941af86cb259210bc19e859d0ca238a417b43d98b3a29ec2b081b11d3a2abc365835e85c703f42ce818901fa15841d083dd067a0b8a084c39d00ee0ffc1ee8b3902110f160a98966871f0cd4549928c87170b2c263413b827624e21c4cb271b6d0d7e8f28eb11dad0c168d78304866b39847d6431587c63dca182d18f1f490bae1c8929485b3186404387f684f7263c89c8a9c83db15841d080770c3235246bb8df70eea094c12e8d931bb22eec9288cd91d3a0f8c15b83351f32390a0cbce1303da35ba0bbcbbb070105ae0b292f882c30e3ca2940ff80d22832048c189281e0dea03bc6e501220c1416c83af1f1a09ec0b580ff00ee1a141f182eb21020c540cf816103a20d7c0cb8825136a224c5cc903f139a3fd439881770b320524532833d120a079a0cbc697127a48f43e341618d2e262c5378863127a1abc44987c7150a3fd478284db02d2058483c819715150d7e34b83d7136a226c2ae839b02f624f444987d11e763fd218ac5a306be074418a932d104a26d444986af20de273426d87df1092274c275849123fe271a1afc6970b46262c5378863127a075435788930f92129c54243158d2e0f5c1c489b485d71a1446b89db1522224c2ae839b169216641ec819f1fea0524410427b936605aa0f9c6cb06b905ae7c680ff00ee01a20abc6f700d103fe03b80ff1436024418282d91f1a0ebc52389eb0d2e1b948fc897681ff26cc07f815700ee024418282d9143625dc7c68a47075e26520abc077141a05ac4f58f8d148e024418282d901fe25dc34b817b21ea2ff483d8377123628c42af845f04e61cf207fc07701220c1416c821102ae4d4450684210dee28c4523838b14364c1c1f289ea80ef07cc2c9835f227201dc07f835f0dca07cc2c98091060a0b641d7827b28ed01de07f835f05b20244182807704f63e341d781f301fa1b941758555262629341e287a91daa0f8c20540ff85b20244182827b1f1a0ebc0f980fd0dca01dc175835f079e1e8c3d38f05062a2d1c346886b12fe20543578893111a41e47fa89870c9a05a407f440b85b203f4346886b21020244182881b112610b47fa8537032606340b494571fbe48bc8ba8a9b089209d4887824b05b90d7e16c8091060a01dc13d8f8d075e07cc07e86e505d60d7c20581f301220c1416c83af1f1a1b943d187a91daa1e9c72e807704f603f41758d1521a6209c0bb842d85b203f4346886b2102024418283e31126299419e8ff526d21a92205c1f301220c1416c83af1f1a1b9403b827b01fa0bac18a835f931a164c464872b08150c560f98091060a0b641d78f8d0dca01dc13d80fd05d61e8c048830505b21ea476a80fd062a0f3c346886b0b3a032c32491ed11250c569a98ff485d70bac2c9869b0b26293489c899c85d72b3c4d4839b0d4d07ce17581f30d2e1b94048830505b20ebc13d831513c22594837842d0fc10c5617581f30dca02441e284ef12e23c5c271897285d707cc34b82eb0dca024418282d9075e09ec1e793ef062a20ac4b288931812279a18ac3cf27de0f5c41b896b112629e450a41f38dca07cc048830505b20ebc7c6827b12f227b450e8b7f1cba1e9c8b984f5185228ec519843906ed07ce17586e501220c1416c83af1f1a09ec1e793ef12f227b44288a1d02f6075c4498a3b0b2245cc3d387ab1cba1e4c7ab81f301b243941cd872b0cf2462c51981490f722c441af836306ee0c5411b90ab0a16)) (q (ReplayFast.packedGroup 6 0x19ac70d40478d32167440b864900ee04ec0c485610b3a140402382a302c24b240b292e682c3011c32486a30b92171c09d81890ac2167428086cb0d92301460990310a964124235815f245e388a023c649055a05843248077031215842ce8501155e4b240238165a06215ec90f86d682c304ec2ce86cb0d9230142b085010312392c25186a30b92171c818854b0b16412423580a11fa504ee0b2859d031205ac55783a1001e003409d86c50fae1be209dc1650b3a062422890bf0a02158409d92bd1c1904ee2ce818902d60e845e740fb81220e841ce8387027601dc7c680fb02c203dc2c98e4305c645843808a4a82c302441d08f8d01f604ec03b89ff13e2259c93189dd28be01dc0f680fb8de202460488f8d01f607c4a2f84fb122d03ee04883e527de1844a2f8161037a1fcca2f819107ca184408082090aee079c61484ef09f613d41bb80fb0fd223e42af843683cf1a5c29241bd8c2213ec46c416187ca4fbc9bc810107562b82048c13b0122079c0be81611f1a06f403b83e3060607bc4b5867d0d5e16342c8858f03ea0dda0f7c1e706060f8c0de816102761a5c1778077073644e45e2858d0ace07bc1bb41f5a7de0bbc0f7896b12ca204c486897107ae1e743e941ef8d2e0e6c49e8dbb0f8e18647828f6b0abe41e4309827b0cca170c34685191b7905860488f8d03ce05f44bc81bd05de05841bb81ef0f8905864bc839b00ee30a40a987ab141e0c0c3c9912321ca0524285867902c107be1cd82ef0b3a13d4519855f03de3d0c7a28a3b02924c6c8b941ef80ee1a348d78a0f045e49220f3c0911f1a04ec0f381ef09f61554358890311de163c1bb92ef0d3223ca0f7c1e701223e3445d41e7812204ec42f41bd80ee02444ee813b13e23e344ff87c10b1e27ec2aa926312ce1a649778e42812306f418a83e3012203f42ce85931f1a04ec03b81e70f460b8c11c87a90e0239247218511071e0d8c0a488c883cf06f404880fd0b3a04ec03b8235083e079c0fa868d071e246408c82ed03de47920fac59d284e046472f81ef23ca030c9f582810c3218c463a41ef8b3a14043638ea903e904662ce850122823b5c52780c30d961b1c25a81192781079e2ce87a30f523b540f3942705d651ac17681ef1dad0bb672f80971d52078c3198be127f50bae8f291410d9651d494f41e78b3a14041c78ff50a8205240f380a723ca13a48a041e78b2648340f381d509de29a211ac7c5037b0f8c07e813b1f1a02440de868d0b3a164c03b838f06c6052411a88c905c7190c4bd4239932244e4553423582763e3407e8091037a01dc2ce838f0d1a0d8c0a482130b26344411a81d51f4d08d610982350abe3eea11ac59d28ae348c30c89d709023d0c30380d3126a48b4411825b18c506f61098a410b2606f427d8234837b267489c8ace812305f41f1809101fa158434c859d027609ec706409187c603f42ce85610d3201dc7c6813b012209ec0de82391c8509ee7c089d70d46181c93f41bd8122107c07e859d031205ac2b0869900ee0d142808d4523fa066c0d892510a3611e40de837904930e449604239883e1a6403b859d068a0f640cd41f5972e4f7a048c0fd0d3201dc2ce83451f1a04ec7dc84210122052415b8a411c86155474b88c71a7505861b18e611b7104ee7c683dd270e058403b813b03ea0e7459c8f031e263c5488a9081066a0b3416587990ee219ea0fac13b07ba058403b9429235e437411d91a11562010471a8f99060607d420e812f05a634da0fac161027601dc1818ab121ba0aa209dc13b073a0c4c1ad835d029219e434687b306ed04ee03b8249074207d413d807703ea09241d08161280a04ec1c386b907ba0ffc6958419015216743608b670dae17bc33c82ed13fe27744b3882f0d2e1ce41af806505f907d609d824902c20f749fa8419047104ee12483a100ee04ec0fa827b84f6164c4f741f58276092420d841d07420584a02807703ea03f41e2837683eb0b8c17689ff13ba259c34b81f509ea13bc0a489f51d7e27da171c67922420d9c662413b84920b8c1bb858f074205bc07e841d02761b2c18e8b9122ca0da41b5822f05ee2e047b38cac85c7092420d83a107ba0bac17142f7845e339a175c41d0d7201dc09d86cb1f7618ac91c413b883a04ea124c16109b2092417580fd06ee05bc2c782f7063b203c4b442f798521eac3c98edf12550bb642187a285d709240b0940500ee0bdc17689ff13de27744b382eb0d2e05ec47384f50b2227d473b89f685ef05843e2830304921ae41ee80770b260bdc3d182eb04f61eac3c993050cf2117c495855f101a1864182cd5318850bde0b082ed8f8a0c0c360859d0a020f749c386b900ee0b8c13e827f05da124c91c861908be14c494691cf077e3a54a3942ed8b3a1b2c34491e5023a1e3c2eb833d0a6e45dc71942e38b3a0f0c8a08ed7063a1b2c74793c084930f748fb816084734754093807882c33e341ee8161073a44147898f1505960b343b885a107ba1ae418c9081073a0c4c6ca938717aa3c547898f030d3206241bb860d0a9e163c61487a91c922b04823827f24ea08e42eb4161849201dc0b081ed89f623c20b0c24903da0b8c1098fdd05da01dc35c83dd230e0f2415d82cb02c250a486e8ab1083a30c2176c4fb11e5058603b86b907ba07b417191870792084c7ee82cb0492) (q (ReplayFast.packedGroup 6 0x3bb49c39115220a03ec9f0886f208e09fc13e880104960b2c3b884d70d0e02a40848a53157a2c6448f80dd25e638d49168a9e83db07b413c829d04f606844ee427b84f627f214ec0fb13f909e613c83cf03da0a744e589f2853b0a744ff827903da0f541e989dd286e27c214ec1ed053a3fdc4ee429d93fa09e47c689f307a20bac4f8427993fa03ec4fe89f303da0b8c4f8829d13fe09e44ee81a103da20bc4168aff071a33f44f7427983da506c4ff89671ec209e214ec2e313e20a74175c1ed03424bdc27184f513f227d432d856300fa40bc230935885c727cc171896705d640944ee42eba83607b2171c1ed032a068414ec9dd04f707b427184ef09ea27e44fb8f7b13e909e61cc840484db03ec4f942078436081a0b4c16903db07b44fe4169809603dc4f988fd01ee012c4f985ab0a0209b42af83e503220e74281903126f62ae407b887510f216ac28087b91ed6167434681690bae407c36d86251ce607ec26d8911157909b607b891f09f22ad2128c37713e6012c4fd42398512369a0bbc47908fe152a072c8a503121acc0bb83f901c904ee591804b147104c60258a3481cb08e40c48f6b114a1acc07286c10e7d0396359935d0d4216a411c92ff031249847b58561114a011c7c6813b0b3a14045b090230fae197c53092c91e8619dc2e88d91246204c49fd84cd01460392098c13b0d4216a411c92ff0d662294023818924c21f5c7b5935d0cbe174491885010ac22d842ce92c91b2219dc8118a611f1a47bc05080e581ca50e41ca90bc81cb0d9c0d982dd02620394183423995da14042b08b61008e11b435085a91d36062459b88a50b3a421434c902307f2205c1c181b3239507d62ce86890efa11342fd415f916622b441c888f01ee293442b40e5808e039411a82ff046a03941d0804703ea1a0c0af41f5846a07d407286990b3a205c0238aaf0db606dc9518e810f9a0d9c8e542358b3a4b4a0fac0e50b3a0e84023856103662abc867868302be187a072c59d0312039436c817707421be20f7c0f7107105de2e985c10e7d039607286990b3a205c1d0818902ee0ba40fa8a1907f2089c37c8235271e08ac0f7423584560e1c0d9939b10fe21ec201888a83eb0e842ce8699102e1a840fa81b703661be41138d7083eb16741158699102e0e8455786cb03df4e6c0ddc87f009620c20bbc5610b3a011c4eb82270d32205c3c081b703762abc365872881cb09cc35c81890ac207d42be8177246603920bbc37106d60f0a0b5d4551d350396360804701ca389c35c859d0db61a245b383a102bf1aec37c40e587d64e1a023c13b031215842ce8501008e039481885a90af615f40af816b02ee07bc0fa829d0df22d9a0fac3c906ca0f2a0f7d06d0b92171c12583eb03de180418392e922ea4d5c01141ef88c60fac12585010ac20624818857d0af61a8c30782bd079105de0af83eb03dd05ae0af818907420f7419e415f808e062434c816b074205dc0af83e3286105de1d081891f72104c19e416b8a0215840c480e52062487c28085610312301481840e58b8a1a64072817702d608e411a83250bc607d211ac235027606242b0850120da0fac35c86a30b8e09e42358b550a9508e611a86a30b8e04ec0c485610a0216ac2a5846b04721ae483683ed04f108e609d81890a02158435185ab0a9611ac072808302d605dc34c85c90b8e171495290230dd908d60bb80e5060e011a0b5c1890d463bdc0bb80e5008e0c1c0b5836d02ee039402385610a02062472586a30b92171c2dc813b058e0ae430c860f0a7e11ac0418235047219244a6423980461a642ce88170ac214041598c13278e115c82492c903661b146a0423587ee07d610b903883cf19946b98d8f04aa314a0b5c6a3031205aa0bbc0e5008e1a8c2e2813b0312158434c83a103ea104c0f3943b02ee43120fac3a103df062419e41e7882623fc86240e5808e0c0c2e485c70ac203943c590230df1039634c859d03121a8c2e285610a02079c07286d90af61ae430681f481cb079c0af8699031217242e386a30b8a04ec0f7824b22ea07d435c83eb01ca3aec7d0922883eb06249528381157601e20f7c04706022d7a0f3c5c70b8a16e40c481e70d8e07ba0f3c5c70b8a16e40c4859d03ce1b140f7c73f0df1079e83486da837b030c24e8bda82cb4e04710404783121584280804714f6059412581bd225e35120dec24b1761059612583a1179e0e840238a7b0d4606242b086990b3a1404818912f0a9611740de867902ca079c8f2826d0f0201940db851b086a43644fa93050c3611d20f3c0470a0215840c4912f037a29ec0f386c51aee37641288d9283cf059409d8047074214042b081890d46152c2358a7b1c9617242e385c30b3a304c011906d05023b5c13689f909c627f20b2c13b008e14042b08189206244bc351854b08d606f42e485c70b3a1b240b2849f18263f4c28d41658276011c1d085010ac20624818912f0d46152c23581bd0d921b2c53d859d02ca52343c0416594f617242e385610b3a14040b2851b0e5e39ec9ef87b727c906f653d8aaf02cb06dc3c04047808e01dc2ce81650af62f1a0b5c24b0701059609d85010ac2062481886a30a9611ac306912f008e17242e3859d02ca0ad415780970046057c82480cb01061e020b2c6990b3a205a0b0c1611baa19946eb41618cd2) (ReplayFast.packedGroup 6 0xcfe007922e8673003c7194337801e423a19ac00f23dd0ca60078e7a863b003c7174315801e407a184c00f1f410c1e0078fde8603003c7cb42fd801e18ba17bc00f1c510bb60078e2685d7003c2eb4023801e008a171c07705de02a216ec0fb05190ace09484c0855f17ac057426b9ace09ac6e2429d8a8e14dc243427384e602a2146c32700d109ee0b482bd23c909b653a804b13cd08be58b8733163508468589349128d07be07d8a0c83d70cfc6b741bb837607ac6ee83331bf507ae0dd83390656379a0ddccdb198e0cb46654175a40e05d427184e712ad05d6903895502bf13ec5a1401b82ea006c108887f02be20741c9883901ee458442b415f82ea006c10881ef003605d442b821110fe20e469887a3114e1ea476a81bb0cf203940af41bba6a62aba0afc01b02ea0844459815f10721e8c3d587930aaa43b41c383eb27dd006e0dd801b03d6012c108884f01ba20a20ddc04b045208ac0dd822f106906ee0ba81bb0036012c976884e803709ec00d804b02ea06ec136882926020394408427b803608440258175045208ac41a83f5105213ec3f280e5034109e699a80a88037012c0ba801f001a006c00a81bb108e19fc98e426d8d42089c11583fb03220e12128d15b015108be0ee83ca842305d43ca41f78452089494e9141015107b61578ed7015107ae0dd817583d600740f6841502e907b603b80a90452089476b92e3044a08ac208821082eb01dc0548229044a08ac6b78de51b5e4b8c1948285081a05d20f5c01d03d608a411583c31f1a089c0f691bf05ba03cc3fa84fb113107b6114822b078601dc0548225001a005418187f5045e4fbc1d0881900fe019c61341eb803a01dc0548229044a08ac0f581ed03ee35641468dfd16f2106c108c6cb066107de0f6801d045208ac1e1822507520cdc20d8e0083db007411482250456366c6a583291b3e106c5bc41eb80ee02a411482251dae173c1148077015208948a08ed7097200741158b790d96525499f850f16e1036e73f80a8815f15d48b84021801e08a424b401d81f6283402588fd15ad003e06d827901b603ec01080db001e226c00e86991e06220a00ec8fd01b5003e06d800f10c600847c688d724c6209400bc69900d1003e01080db1f1a01dc05483ab001e007400b826d019e202c13d82f5015e01a414e8c9318fe040434c841f0102023a06dc1eb01b6012c42c80f71161036e06d81f683d707ac12881ed042206820f6c04b004207b44528021110a227c27b88b084a307ac0108211110a07de0fb883e8423229401041eb83d60844793883a8423012c06d889f03ef13d445841eb916a012c42840db97b20086159804b01b6084400785bf004222c442c88b51152164c3d18a4d0aaa34c43d481eb112222047248313073e137c56040218566036c108800f004217541bb81f701fa094443181d100ee02a41d584330862202c057945d11120b8c26b839d00ee02a41f182f51fc2226c1eb892685c70e7443180d924120f8c881889a8567036c108800f0042007400b8851108e20ac42680fb107615ac32684ce85634f4c76b841f15c90a7686d83aa81b710bc0078433003a036c03b826d019e09e407b880b175a09ee03b80a9015e03dc2e685bf1186192c1d8427981f62132136c0770756003c2e68021086200742df801704ca28dc8e0864b06062fcc0c040db916208440078021003a005c07b8851108e163c07b8555107630a482a87ab106e1e4c06d901d106508463599319075507ae02588b101ee21642a88211034207ac0f64269860202a2128c4b30f1d084640f804b102507b63f4804b0ff9060663c82b1015105fe1518f5a82fb40046928cff2192340a0b4c2b3235a02a2084c3eb1e25037629483d51c55036e34b8f9e81a70fac19e8f78815b109426c8212815307b402589f31f1a07b405680a900d102b60f6804b04d902a60b481ed009627cc07d80ad01a6294c0c891eb01524532069c1ed009627cc07d80ad1332037455292631586012c7c689f2815b04240f680dd009627cc07d8aa504d208341088a5302fa02b434c8250815b07b402589f301f6247c904869721422af406d8b990e6240fc0c0817f0a4e49543ef86af07ae0f8c2d2818903aa21d4439887710f2165c37e84f9156a158c44a80d3157202c424a80ad18f509a60f6804b13e60f8c0f6804b13e603ec0b48189229a294c06e8aa517d60ba40be804b159627ca056c0ad1e5905a606c80dd03da012c4f980fb154a0e740b48a53241205f20b4c1ed009627cc07d887510f2517c570899901520e6c688410983da012c4f980fb10ea21e41ce810907ca517c57080a9122647d2054c1ed009605a4054410981ba09a40f6804b13e603ec55281d5073a294c0848279157a09ec56183d70d5e41bc3ef876b07660c24a4c427b9cbe1a8487086bd0a8e42b213cc1ed009627cc07d8a5304d22a940ea827b15860f9c35086bd04f2247c1098ca684f70f5c455906e84f3012c4f9830313e609e43188be484f327cc1ce83e30502131c1bd842123ee00244cc80a907361faca4b41099cbe09a4552804b13e60b2c166810902fb3e34561410983aa012c4f9839d07ae1abc837869724c61f7c4cc876b03120ecc1848109157a135c2a289a48213012c4f990a102fa247a06ec1ed009627cc1ee8f13073a3c541898fd9059a))))) (q (q (q (ReplayFast.packedGroup 6 0x32c319858c87db13a403c43c987da0f22319c5850b3e1b242614631a8be1be2317c62f147e1384518462f89ea138c516462d86f2080224dc5c309360cda30fc59f1d8a147405792448a1b08940118395009212fa141cee50a19070e14181c2819f0a0c0674239850608e230dc283268508d6141947a815308d405442ff85fe02a2308c283197d103620680a88bf727940544409881202a203bc0770151175e14189c883470a0c0d143e787ce02a22eac2831b450f8e14183e28ba70a0c5d245cf85061f62264c283099117361418f348b8f0a0c8434071850601c22e2c283291516fe1418f9483c3078405445b9948602a22d1cabf0151168659080a88b331f6c05445918e9a02a22c6d15d015115ee14191128acf0a0c82e456585062f8a2aec28314fd1566141903c8aa70a0c5af4547850646a22a2c283221114fe141904e8a530a0c9da452785062922292c28327bd146e141929e8a330a0c7c8451585063ab2288c2831611140e14190a689d30a0c5ba44df8506434226cc2831e3d135e141869489a7502405444cf85062ac2266c2830c6512ce1419200895b0a0c89b4345868a02a2253cfc70151128e1419272892f0a0c95444958506173a1a1c34301510cfe19f80a889270a0c916448f85062df223ac283218511b614190dc88bf0a0c7fd445d85063d3a228c2831d6d11361418e5e889738ec05442ed85da02a2224c64101510aae15580a8854f0a9c05442438506090a14fc29f01510a9615280a885470a8c05440cd819a02a2150c2a101510a6614c80a885370a6c054427784ee02a213ac2750151031606280a8847b0a0c11e40d585060352140c28305010ad615a80a88873191c0544237846e02a2156c2ad0151030606080a8818f031c05444379bfe02a2219c6490151032e06580a8885b10b405443dd87ba3c4a205c41325c5070e2c1857d0b1202548d481a303850e3e7aa834b08450b4683f80a8855326cc05440cf8ef2033c194809707910a366ed8022847f2efc5e48285173d08ee249809703d908e609481a28377484c3e7828916ca3812071cc051d29029e04882e31a9e01dc05480a723ca24e46db8253239e3a9c6bd409180ee02a421980910bee2dd45d280a30d96038ca3f81bb04720a541318c4a847301dc054947f1872096c6bd93b3055106ee219809101461b2c03b85f7174a02a4071947f16ea31fc1318c1081c7024405186cb00ee17dc5d291af0d1a395c21980a9083e10541be8768814701dc04885f716ea01e2048c0e300ee398405185f3047e0114986800908660244a278bbd01520ddc21c8313253d038e03b80a30be62dd4730823f008a4c341bb8a1111a1028e11280770daa3ecc0518ba50b7216ec2de80e3083e10540dd86b9081643dc1e441bb80ee02a4a3d866c81c701dc05480a3174a16ec2dc85bd01c651ec5dc812f9b8a08e470440e38daa089403b80a90d7238d420590f70cda105c7cc40a39f661b5404880771cc202a411d80a3082e038c35c8fd7180e0a32071c23b00ee398405480e3008a04ba071c23b00ee398405480e3025f4c3414640e380ee08ec0c0823f0b760a0436a80a3082e024421980e314fa47142ce838e81c702441a680770476060411f8e5f1cc243ec36a80a3082e10cc347818100ee08fc2dd8281013a397c0dd40a38476060421980771cc210840718045047e16ec9e1809d014604bc87d82d1037508ee36a8fb3012201dc730841f082a038c022834d047e454403b80a90ed2398415e82bb1cbe0c0c87d81bb89a605d2071d30d0e6d024603b80a9285246848d580911fda1da420f8180812301dc11d8d2f047a11442de85b9234250a48d584331cc2089405486b908160ddc0488431083e0c0c0dd80e31c722832219c0771cc23e449a18433234246ac21b443380ee3e447309343261a10cc1bb834707be3ed47aa841d11a110ce03b8f911cc24d0c98680a9086600240208437253e0ddc21c841911a110e6a3792130efe0a1c65e850b1b4910de986807701521b5420d828c886701dc7c88e6126864c34054823f21fa16ec2f9841b083a19b4a3d828d88620dda097c01914fa04bc0b68f6b0c7106ee112807701520c9ca1491a1156208f411d8d2f235e1bdc2dc85bd001611441bb81bb064a1ae407d840b051a28e433f863b1c3906ee03b83270476002411e85bb235e34bc8d591a1285239840dd8fed27863ed471a41bb80ee02a40c0841b037632e4147877e8863484c3bf829519a238142858e10833301dc21780a8805301dc0548ed723ca025c6d18eb701aa010c217811d033210c403b80a900f2327c6138cb71aca1074014443185c635520ccc1991896097c6e3419980ee02a41498ca31986370c61c8939005300a40cc8388885f349467182931a05034e31882ea801f003c0694155801e055217fc00f05fd10b600786a4881b003c9e3440b801e1e421f4c00f07d110260078408880b003c2a94403801e123a1fac00f0e410f9e00787cc87c7003c32843d9801e14521ebc00f0c590f560078558839b003c0e643cb801e1f5a1e2c00f14c10ece00794228763003c51e43ab801e15921d4c00f19f90e560078a828727003c4604387801e3a2a1c0c00f19810dee00792f286f3003c828436b801e4e8a1b4c00f0e7d0d9600790d686bf003c96c4345801e43e21a1c00f2545) (ReplayFast.packedGroup 6 0x140428291d285b31404855857f0ae22fa415284c285af00cc7628501006642ac2c0843684473b14019c4bf00660d341a9940b0b0212fc019822306b215c436d82250a0a0bb429c852f0c0e1212111c4bf00660d4c1ac834d17e217b426b4033806614bc29c8486806700cc11186291791088e11185f709d200cc11185f708de2fb45e48bf7054a51445b584af177d00ce237822505ae0b645df847d258e2ef45bd8bed16de2fdc01985dd22f212a486f875488fb11f425f42d9897e0ba42b3878685af12fc111852f0a72122c00185f716d6174c0018b6b05d20aac015d1b50055088e16b822305b214e42979247054a122c09480aa85af2f2411182d70b5e089428385390a5e121c242848f09bd16be2808ab68acf0b6487b44df80e60cfa111c4bf0f0e15c429785390446122c16c85810db6124c1534223897e088c314878684470b6428082d7117e2fdc1118b6a897f1414280912d097e00ec9498428897f137c03b84be89bf14bc29c84cf091512fe2978539091608942c08571262a12fc87486d7098f4b9437c44bf8a5e14e42459315085112be31084ae885316042b886da80572fdc0158bc888172efc5b5828717910b662bf85390ae214bc25e84bf090e121424782aa826f140484d40a7814e01dc09b840b05b1109e27785ae83d701c403b80790c5246ca053c0a70122102c09b807703d604dc20582ac83d701c40f5441f80e20fa2205c62b026e01dc8f093b70bce0fa43158077276e179c0388e0c87d3473c03b43e1a75601e21d7c75700ed0b660388091236504de03b80ab0aca04dc01b812707d201dc05581370baa04a45de841e826f2ef403b80ab060604dc16c8423085215e420542d9826e01dc05583af0aa604640bf87c5007e3a0416a84c705c6354c16c413780ee154c74086fd00ee02ac09b8079083a416209bc1370dfa2ef403b840f0af2520a09bc6fd00ee02ac213841d026e159c02183e0884f01dc7c68553177a02ac213811d25c618ac75493b70cc61ae42f782e50d021b5a20fc11925c510562e78e9482331054365807100ee08fc1568a4f082a046435a8071055a1b3c01f832287bb1b3c73993b707731b1c74a4285855a05f69a78284823305f408c839d06c504660be83dd08220d7403882ad007e01dc11f8a4f082a107c08c83b9076f0edc74a411994fa01c4156803f07ba10448db8077082a293c11f811887bb01c40be8a7714fa01c4156803f083a46dc03b823f149e10541ee81198232107e36786c70af50f761ee817d94fa01c4156807702fa105c26f8e8f27fa107a26fc41500e21b3c19144c794fa03ec940441f855a117408c816e86470ab49e08285855a01dc1bb845b24261f3c142832288370c9c1988e911255105603881ec835b1cb43f984e7147d03f65c98b730a162e52038c41b083e024403b807115ca06b4378841519ea186474091472772181417384df098e121a038c077083e024439886f108360ba415d872919ea1b2c30c8e81092617f42528f5f00e203f43b286c081fb11bc67a8ce119ba1c0464a8ceb00a61204630824719ca00bc3a385e10f0901c603b841b083e1bc4048873106061bdc39986530e521b2c67a84930c323d0c892841500e208a404b93b901fa25745748b4d15160b5448c8b0b007e0dac4e940fd89f603f4396465389ce138c32989628e670af420f8d268e63199480082bd1a4d1ca668c8cf71a6a1ca4129848f19d1138639884e109ea2ba2398cadd09c62b6a396c7f3120101c615d916d00e11cae74d807e8e53346467b825b18451c9e266858a8e4314cc29b80628e03337412d8c1a8de31bc415b841f0cda01da37ec303015601da378c41f1d4e348a35ac0ab0d6a12ec3638c128ddb17cc022851c83d707ac63e46e58756280a319c63325c5102e03b841708151b7e04b81a28c6722e47cd8bc081ff03ec07f43ff859a07b21d5c04b0756277c1ff86df0c66075c1e886ed11e61b9435992e50cc23c4450446df80961bb447986e50d424a4436f46ed8096283402584ef140e1b9402584e322ae2822372c04b141e0eac79389de8dbf139c50446cd83ba1eba1d5c04b07561b1647984fb14190eae0258a0d003613d42778a070756281224dc5bb09351b0e9c982ac8d8324e468841f58c8a07d20f2c1e50035132626480768d7b006c18a4035806a4cc202fc22700bd034e11480d2855b450415646bb90d6006a358c22b0ce60baa0f0c07703c10f9e21c83e68d4f01dc73c45278a0e149a26bc86b09ad0f2e35983ca856b479415a46a582da0d82343c1810a8a07b213ec27d0045125e1a684968ca32e7c5fb82931791008602a80208c97192c62c8115192d192e0878c648bc72f4c2f18e98821b0434328868718290436086864a8d37312c61c8293184d1a5604e822900420ce4a34468f8866130202fc09300be008a343c11710b5034e30080d28d0b251c07b88f6810b11bc042467d8362086a33dc25d1875137645f87e309e213745a54651821e042c607464b822e212a1c2c6a10709192628380228c8f13bc27989468c870c0497a464189de138c09886408c5f18bc59484e7128d18be27d84e3128508be117804b0c5d190627784e3163d18f61c690908c77012c4bc46339402012c562463195f2012c50d458d8c5201e21f6c6310b1a1b542f983ed0865163631885f707da)) (q (ReplayFast.packedGroup 6 0xbc4646808b0976013c0128e090bda01b46d48299056e0af476284cf0a3a36247078e050012011410f825b0bfe10ac6688ded0c360d1c7088de10bc204f43378f830e0618743b08311050101b670485ed05e23234012851f1952013c04581052766362412d8ded25623344036850902b238442858e050eb642ac1a384a51bc204f47628221017505661aa83bc80db01b413484ba80db38242f693b31b12096c6f692b119a208841788c8d004a147c654804f01163b14267861b1c0a0c9c1a38e110856378409e86fb0e461e0c0ac806d087d02ee05d87110e1a00143a885b485e30bc425dcdc70a8612ea14fd2f1053d150e2a18d890a8e4ecc70445478a860ffc6c445439a4a38242a180b30569150e6e3812704b2312a298c6691b8d147e28f8d25023a06046e382d3097514a60258a2a8a4304b4692450f84b2143a177c0771c2601c41778dc68a1f0b2c6c444bb8cd2383a132c2651c2112c636687b48423012c10844218d7e4c640d640e388be038c36591d48807085c3ab40e388be17bc01f86c90da2038c2a993b7080618ac527857a81c71b2422f80e30822171a20eca4f047e151a208c097012a293c11f8e9481c71b24365845f25c608a406184110a0e0504071441188220c2403c44119d1e3e2c9a744038a0a08fc114862b05d5046608c820f03310fb62ce93fb24fa2cac3088a4e87d3047c09487208783085ca4141558daa39f488392bb0ade055436c43b9883a06620d9c1b304350ebe1fb840287430c0474d4223806e024c111438b825214aa1c4c49b003d0dae7108e1f0cce37621a4c5670b8d0c4e10a83ed04350b8e7408168850b15346e6426b87761c9a132cdcb052a3242106ceed0899080e3358dc4838716ac25d84b90a024f0479c85470a6609920ccc07105c6340a0bec66d29022ef467141579a4a340c14a8c68828716ec12140d3812200a6038802901a603f636582b481a700a43658071033201dc07e8071014e07b4055811d082e00a433981570bd2034ca36861281fb107420b80290ce608ac038807701fa07b45f0865102860efc24d81570bd2034c358860705ca14fc1c4869a82af01dc038826a828701c407e81ed00ee08d42dd85c300e201dc309826a81fb1b2c01440fb9d520f0474a40298052029c038807701f614042cd80fd082e050c2d5820f02ae0ab425c93c1007e151c79c84750b12418a0abc0fd0286107420b8029014e03ec2cd80770bfa055c79c8537071608220a1c0fb005204640a1815780ee17f4053859b0a0201c425c84b1172e1b1c2c5414380521b1c07d8029014e166c79c85310a4201dc08c85fd038603f4109841d082e14040388e950a4a0e2c0998313101903f601480a701f6070c0388077028603f4929414389721d5a07ec59b0a42050c1a48e8f0ead03ee014807101f6055c07e84210af20f9408c40fd8052029c0ab84b9096a12ec07d8377038601dc0be81191d520f042fe8b910a4e162c9a780fc82fb104401480a702ae12d425d80fb038601c403b9163050a17f475483c10405055e07d8071075d03ee0e1802900ee10740be80fb0ba60d8a07dc16f125603ec0ab8a0c82fb070c014807100ee0464156820f0a5205f20e1c0290d9e00a43638029014e070c1068071055a01dc5cb829104561cbc2928fa30bba143c1d7841d074240a41b1816306d618641f443a194fa0ddc0388077292203ec1d0867f23bd0e8633f892c841b00a40e180a7096a08347548097078249f41dc8e950a860e821dcc53d074329f403b81a30b8e071420e81c8841b029c0e1807100ee293c11f83b8838729f403880770aee17f408c82ad041a0e840e145fd8b1215f42c18577077e14922eec09720cd174e8e283130a350cee19d8cc284770cec6b4402980e20ad403b823b0b3e00a405543898712098c32c45cf92da03dc4e045afa25e39f20eac5af03aa22da2d7c92913c5156e1fd855a8aff1d2458a456d8ad213bc136456794fa05ba2adc1910709153664982951c2515260d6804b0c5d06a62a4835700361acc9578f19074a1b2c0d486a107964b941fc82bf057a0e1435681688a930d5c00d86b3255e0e940d48f1907964b941fc86cb03da0ad416686ad0709007e3448683008e0baa006c22b001a007c352453b85ea0bcc08445399b6e0cb46da4535844a08a40f6452f8c6a162a26fc5490a6a068c2e381c884fb26f426d89ba821304243f18947129223dc34282170b26242c3e0893102a246742aa87ab0f261534492859d0d72489433c839121d904260848925128e30a43d48e49201223da084c151128e163c4a4810912621f04342890a821323dc4a3839f20521fe407b821709be058c823827d0211137e189839f1db60fac946415185b2251c47b868512164ca449288c902a21f8c0a484f50f72232a26bd08105d913361408268898719c435e80470d2112fe35c84cc895f32740858c7089531f7409d448b830a0804162903a84ff08a413f864288fb11ac90d4425842e156a202c21b0ab50d66020861e86a7174c03b42d991b2012c47180fb11d50b5e21280710841088e02a802283af075c357856d24a9081e40487e701f6012c3fd40338322081a015c2d706a6088c0198501215610cc16c802a86a70b5c1a9803300921404855857f0a0e14e429d853d0a5e1234111843317b60314778840486a7) (q (ReplayFast.packedGroup 6 0x37e20e82ac81a300c40f680bf0a55033605f80cc80a302fc02880cd81021be2028c031017e014444b80c581064b8a05fc0bb019a1b2406280bf010200c42cf91b325c6301406885011826036e11c8078819b031401891b3018a3a7c05f80bb010200c406684b90b3e03449e08f4328ae00fc27085330a221342068c8ed03dd03362cf80c51eaa175c01840c5817600c42cf86cb023201c436382ad0822171c19140bf817602fc36583b901a60cc205fc0bb0c8a006c01891b325c612d405f8079180a300c04182390a7e06b404a8fcf09a2182419b40bf81020b7205dc2b1006102de572803081033e3404040afa5c600c2040c0af010202dc1e08030816f006c04082ad006207b4359841101920ce40578645047e16a474a80b707de4bdc1e1831f05ee18048e840b783da1acc0a292e30d963d341b440af81020ab40f680310d6610442cf8eb900a21b2c057941b074a106a057c051055a10740d1832f12560d9c0b8408380f204a48d940818d6600c4972865d01020b8c2ec408187f21a8435982bf0062017c0408189070a16a400d812b01ca1ab40df901b07d218641ca85270de5020600d83a522220e0c3838193031a0e5202fc52b0063017c3598031086605a40658077098e19842a4405f806201dc37c4035872e4b0a018c59f08661b6401a8169019612946d7807714a21b5466b80011ade177c74680310f761d0c11983271c1a441c261403983ba0f2201ac43302d2033401c805f0b5600d400d81731d1e4e0c04080db03ba0e22040c03500be10cc0b480cd007205cc00d83c51d1d01b618088ce806b017c01c843303da05a4041835706a242643468679029203340628077006a00543ca80f70f66211a01ac59f086601dc37c86d90d6e09440668035018a032c206837b08d603d4126848b0cfa486a02fc43300ee020421981690072017c20680770196085c0668035030e01b40b993830ac207d434180af0b521acc32f81a925d60e840e540af80ee10cc0b480cb080101b62198169019a00e401a805f081a01dc065821706ae4f54219816900be01dc065821703da186420086b308120afc67a405f80da017a041c43300ee020636a9069086d01b603b8795002a10cc0b480cb00720334062806d006a05b47a1808080db006c00a814902ce06dc35d86790f66067c423405f8866089c2e485c1002a01dc0b480cb042e03140f6805f0206449430a91ca80bf1e5427a854909f638f44654039886607b401c86b3086e01dc09f81a92871014637283ab01ee2b5a01cc43302d2032c03b81ed027e004c37c84010072062c1629162807346040d9821b036a05543ba4035917a05b2016c5fd01f5009689580e3273500162b0941680030bbc69280051c260004707802517ee086c10b81850ac61be43748ff10a91001600280251196085c342804b09ea2402002c0051b8e043c6548d2505de009410b81010a91001601680011c1e00d4002810b191900d61648ca8800b00d462580051b12009405d852b054900d67098d25000a362401a82a5006e00945fb8bf90072488470481c102d500e66b482531bd900d6012852a800b00041618e0e8003014465480050a6200d40a58c8d021634940128531006a00b429580511952001414c8da91d421d6438e814b191a022c00080df03e2085a000c051195200142988025006a00b429582991b52349475087590e26052c646808b000202dc0258685042d00d62988005006a00e414c8da8807300142988051195200e401a8c4b191a041c02784cb275100e6012803880a300140418c4b00be01446e3850f0301014600280831896017c01282ef0a56312c1608d8900a201b464682bb1b52188c046826f0dfe1d5202fc02500be371c01cc0390549017e0208093004a2fdc5fc826304b237b47048d890bda4e2402f860725620dd41b9904b0c2e11dc29680d08107001405f8e09053e0014012803b25120894111818300aa020c2b1864d17ee2fe42f6938908f61204897815d0a96466429680af028e4bac33a82ea829700b41c582a4817f323400280bf004a00b429582991b52023401d928900aa020c2b1846f17ee2fe490c87551cca38242408e05005e12ac21e85e11a4a38440d585ae817f009401d8bf717f2371c0c082cb1b12095c7048ded0e6a2eca036c5ff017d0016002864d00da312c0a5853118ea35a44748cd100620094016852b17ee2fe41d38e050bca0aec0b4803724161cd42378e7d1c2208ec3a2843e829700146b48ded04ba094c6e380bf85823622036c6691b8e00146b482c100d900d60128038800b14c40a58c4b000a056414d8da919523a8470487550e8600dc6b4802517ee2fe405f860724a211ec24184810e16381473e8c01006902fe326802517ee2fe46c482e704a637b405f81c10c320dc43e141598296312c016838b0009052e0028ca91ad20094016852b02950536265814c82970a6c1308ded04aa36246d4836d06ce37f413840059ad20ad4002816880db09546c440398a5600b60388e12800b193463a806d189600946548c8d0216081c2658229005a022c10e864d056e362402980e10e361c6473280050e1e0e9c70284c10956255422080b90bc6052c01c8cd080db095415b8d88804b12ec03682f1004a05a425d82b71b1202ee12a8d68804b12ec012806d8a42312a012c51f1952) (ReplayFast.packedGroup 6 0x28e179840681230244040c005014e028c50f808111aa164c44e80af163a293457880bb11ce2b4205dc00507520842057c6b3263200a2053c0051372020446a817b042a028c50f80e90f563d5c0dc8a95127d024600280910096028c41e80bb142602bca1b88d501ba029a05dc04b07a63c1c976858f07561a6451740af800a232c27d80a28123024400280af0096028c509896f043648fc78088d481230014057804b1426068404840af80964f3c4b7409181222352053c3a90755028e0028b1b009628c2050c005043502460028f92810730e42398dc28103001406840778aee0774292407184ea391a02fc00502f212a2020c005144203dc09d403f830605740e4402d800a4c2c27784f50a5100a6002822e803b3c9c00e4025800a4e1200ec005009600740dc88a2803b001437c81f1042e0074134804b10e20fac6e8401d800a012c1e7830b04d209cc15487b711423a042cc400f801e2f043658180801f003c2fb84e900f200140078ec50bee08f40fb859f0d96131437c81cd0899003e07e91d4801b0014112822900190016048800f06060104002801d004a02bc4374025800a007435c8319001e29f415a8fd7269e0094211945906961b52012c3b900520d6a00ec00507be3e3400280ff003a003c53e8077077200a47da8eed00be0cc412482b502de145c25e845c803b01dc971801d180630148ea8025005a029a007c091001e0ee40cc8081005200149c383c322a2461c03880a70c56191401f841f0c260e1c30392b6807f003c1dc8199000a0244014808122a2461c03b83c3014200fa038c00f033200140488029010245448c383c301420ee40388077056a00fe2e381a31975003e007803f0832024403b91d50146025c04180768147024400780770f624b8a007c09100ee003c9e9800f012201dc0cb80970105003e002800f07be0b5a007c005001e029c04880770d721914018859f1eaa028c8b784c9042602ec09b80bf08462e5c1dd40bf8062104c1be40bb814e00c4114863f0d7201dc2a0837b06b6038c0d881a5036a058c20982bb078e160c194860d08f9028e00280a70b3e3d540488031077e0ed42119015014502b65fd872e8147001405386450c7e1ac40488031057619cc3488fdd008e084a007c0a7012200c404b80a70af2108c15b8ea9045212d43228077001e35d405684df256d003e29e8583001d00766e6801d1add020e0d18078808b3b1428c861b086101061ef8004803b0a4c00040118002322c14a8dc4800b024402083b900220014014804506b60072022c07103da01dc15a8235012e2f8432885350332171c228820f2732126a020c041000a011403b919305dd01160028077008222e414282350b760d4a020c0a3000a01dc9e98197012e036a008c00500ee0c9c177801100f2010423685b727a501063198dcd050a0a4c11a8037028635ba008c327003601dc03883b9002207b415a865117c200a41248331012e08d422883490936145c2964011877201c4177832700ee13640088243095a16f402092a5064a156400c8181215203540dd84b306ed01061938011048616ec2568041046a42a429c82891b3e0cb46cd4041a8fe099429c832d052a320a008c3270012002c0208045030251fc14085cb064a365c14a86a8800b01dc002801100e20ee4069809100bf0924071833080230014193807700f2017c754851b0022002400c84a323aa0ba41818d2b127246042ed405f800a01e419380a700ee18cc0f581290c52017a002c0a700ee167c00280710d8e02440188ea90a3611341488b9701ad0016053859f00ee001404885d6800b029c32280770106024401883030a360024050800507460f82002cf8d0d8a01dc0488031089a08a44768079180a300c0028eab22160cda041c091014e00c415b8dee8103105c0cc4031801a00c401fc1991a5500c60068031007e0ab403891b2807f0034040859f010602bc01f8f550176103c85c40bb801a167c0408083015e00fc7aa86b90a8200c405d80bf047e0edc1c740bf810600342cf8081015e00fc7aa8031017608ac35c84130256033c01b807881770d6c1e1841301c502be1dc80d303e500fe018803f02564b8a01fc031001a020c040839d210202bc01f854118061052057c3e5041e064419e83e2807f0204840800d073a00c404184b90c8a15042cf85810b121b2448c86bb06c60e0401f80af269e3ce405d853708ea084c1f2820881770e5408e8127049e1c82057c6a3034a06d430692e308260e0a041c0bb001b02bc3228081006202dc04186cb0d8e031406684b90192030c05f80df1e86122403e8073001a008a06fc031010202bc32280830d961b1c06680bf016e037c07880f5072a157411740bf8a82141c05f83dc81eb1e540dc84f511a903c611780f107b5037e06180c90a8204ac08e823f07ba02fc06f820b03fa08bc0e1800d031d037e37c82151db2078a068cb1b01ee287a066c0c50bb200c2062c0af01061be48a38b14817f15040a0852706c1020e01892e3016e020c01840b7806202dc05f80af0d8e0204018859f0a56107416a8fcd290502fe018852b25c502de29582ac80db197c03640af83da05a405b812b006214ac0f64081819a017c062803080bf017c057805180a202fc04080310b3e034436586c700be037c29d8d4f0676523a02fc0bf00bd)))) (q (q (ReplayFast.packedGroup 6 0x3841a784cf01ad038604a87cb0ece125c60c80e9186a02246238c110956028e0448c47189e0414046804d0f7a1e0c38b8c1f024a035c60b805301c2132c0598c4c812b01340c9804d0576305c15b8c2f00a60af462685ff1822022c08292be811301340c9804d015e0222049c2bd012502267628089000209ec3328093991e0a5c6b54089812a02240518ec50aa6024a04ac0a3012a17c4227851d006103a60c9804c814702542f8804d1542110c02682b71d8a028a04ac5f1009a0254735845300620adc051c6190dc502766bc828b18ed0256026809500f21b1c04e80e902a60adc5ad80a30e5d054e0748030813b01340c9809d0afa160c04a84b700f21b1c02681530d9600c411485fd0a4a0ec415b84652436470c1b081110ebd054e15d8030813b17c404a84470a39025604485f1009a154c55090ab01273a042ec40898be212e424f845b0abe154c24a819b062a01e40d485c4809b01340498089008612e42f8845b0aca03540bf80950132154c18a821a81130134044809c8273078c09d84db022705640258a3e813b0134002852301ae024c2f3807905ea2f2c5e48d0307ba07ec0d24093813a00140268523012615140a9868681d7085c07e4083862a020a04ec0890099020e2cf86da809b01340c08001022604cc16980be809b02741568ec5022606b404e8083010203ac1568b6d081604cc09c829d009a2ecc156404d91a618043018845043e013437a4083810606ec2398c11050e30d20ddcc89050e36920d6c49301d5066e367807881d7035c04e8ec505590276089862b0336035c09985f10596027407593b70a3612fc0dd81ad0f0206ac26c41bb81be0a420d6c1f70e5e1e0402483288337179c0898133013a0b4c28d827f020601e2089c113000905ee2cf84bf0db5054e165817082a3040c08bc6b30db5045605081568227045408b811318fd045661c8115182104ae1aa8852821304d43258004819f098c62b40bf8cd60422044c0af017e049c0678001040604ac05780bf024e033c9d980b302a231340448dc882a31994000412b815e02fc09380cf000219ac05f80af024e033c0f68171059a0004084c6651b91033e5de81711d4e066a05fc0af017e2ef46918ea7198902fe0578d030cd6000205bcd0304be09646718d23276633ca057c12b0252307c05780010cca349c15e866d04d102be5de8ce304aa348c7538cf2814f1dec6c340a3973e2d6412a8bb48123305c6508255193d022612c8d8a80b7062c0608037067e0de4039805b0402496c014403983160a32015d0810d664b9432f835f0c8a1b6a00ec2a70981003e2308080800b00ac00281090096240c480801d0376003c057401d81460072007c00f1d8600aa007c005021202241d5838d0206012c481869700561ae448081c1034a3b440ee87e30a0216742b093fb0b464fe41f88a8f00721b5c04f85bf0a5e0aec00740898056022480e81a481130014012402b800a042401583ab0096240c97681be805706fc00281090096240401587e30b1e4154481402b800a042434c8222800b00140dd802b05b205ec048804b120210842ab81bf01120f449808e5d0faa0eac3d3917318521acc47d87e30d1a499c21b409182a200ae01586b326320732015c04b1202001401581ba80a30e3498f402b872e409407281bf0fc63b6461483ab1a5a1eaa002c005014e06fa002c213009624043f280910d6600142b18b151d7206b421380cf1c7a196c32a836500560b4c0284005842607ac05082d90096240404883fb162a00141698b9b1a220d9c117855f0fc6054c1d580bf016e109a117c0a12016160c109804b0122033c0d6422385b20e6402587e5032a088c0508ecb0b3a06ec048855f045e3ce44c48f44845f012c3f283ca8447012c554890283d70b641cc815082cf07ac0b584fb02cd051e4b8804b028d00ce0f6812902d100160028032806b001401a40b7800a02da10fc005062508760028402843700141f64219800a15b20eac00503a9085e00285ce842b001413e4213800a1a12084c005021108460028548841f00142024151800a0542105c0050849082600286e4840f001488841f5800a18c20f9c00504d907be002856883d7001432341e3800a19020e6c0050c5d070e00287948277001409d41c1800a480a0d0c005034106fe002891c8377001446e41b9800a2102026c005009906de00286d2836b00148a241b3800a51520d5c005165506a6002921e834b001410b4199800a215a0cbc0051159064e002852a831f001410a4179800a08620b9c005103905be0028b2482db001458f416b800a2c8a0b3c0051281058e0028ad282b300145944155800a26fa0a5c0051659051e00289ba828700144e04141800a270a09fc00515e504de0028a26823300145104111800a0e92087c00515ad042e002899e8207001437c40ff800a296207ec005130103ee0028ad881eb001459840f1a562002c825824081d3001426c80df16561cba071d4851d25037e280802b1cd503760028a2901ee2cc206dc07d0101035e3a984890101034e0028a1700962bd2068c5730b0a1b62067c6a103223fc2023c00501ca011c37c82fe819b126485d8080819300144e840c5800a06e205fc997068e156a05dc00502221dda057c0051e6d029e00284b0812341f401440818122020402580af1465) (ReplayFast.packedGroup 6 0x1c0048073006608a40054009807a0054004402d807a001c21c9371150e47740168044802b005481b402d8f72157c0d5804d00e6013c0168306809f06e427781c2809b001c7be807f002a0d0a016c02d014d01165438479007a001c21c91dd26e201143658111040e37c2022c1110abe3d1402282071be2006c003834307ea112436381a914e5011600d80070686013c6d09475067100be01e8007044a037c8558e6d0abe11e40178045009a013c1a18da103220ce40bc8d2b0d9651d2027c5a702e9013611281ab06861caa022c007005e0a8415582a71cda42ac01e85f923ba08948f180730dba1b0c992812b060e039c6f5839b072e0852017c03d004b17e48ee86dd02a21b52008c6b30205002e13a830680130c54351872a800f00240128007004e0ad42478010800f002c04b8027000e068a005c027001200940f6848f025d00260138093001200948e7800b0d7200240128027091e0ab431585e7276e2e5c1488007043a01dca268210801700240128027091e2e5c148802f009a4752004c027000e1b7c05a80ab000f015c04e8025000e0114156400780ae0224012802f000e0a445cb80090a4a1b1c8ea400980120224012809d0bce184c303860125a100260278121004d001e044809d0bce18ac9db802500ae07dc017848f0a3a133c0038009001604cc167850d041a0d3c0368e9e813b013c0518025013a473a014c1f90051027604e8089804a015c008802500ae011415a40578146013e02b804f0cd900b601680e70271013e02b8089009e009487b842e809f015c012804f06b2022202bc089004e02bc06180b90a3612fc5de8057015a141c0ef8b911d2902b606180ad072a0c2403980590222009430c8d4480af00bc04480ad004e02bc05c80c3097e146c25a80bb072a015c1c940bb8356141c0ef826b063102e60578089016b2ef401840af8112009c01b80d502fe2ef4012802f149e08fc60986c725c502b60068564811300940ab8089013b024c0134089804a1d5a014c1fb03fa0bf2012c025010200a427c8004805300a4012802c80bf04c40b640298052017c05780892935017e01286188053017c3638585004a00a42c68031057a416a02fc05f004e009409480290b4e02b457e405f8b0e009402f8031057a416c014405f8c8a4a142c38ec51759009602f8193015e00947c0809d004d02be76280270c520aca012c19300be00340178031057a0adc01282f7037a11140bd81291cfa079c5a9402580be00c415e8193005e170c0578603016a177426692f5004e04b401240b58326017c01880af088647c401340af856e0af4071809d825a348a02fc05f0325025627384f302bd017e02f812d004d017e09c805f20d62f4c2c382c7040a014a02fc0f3027100be2b9859f005e04e48ff802c808b123c013402f813a16742cf8095215615d400280ab015e02040c9828503020114247810d0e2a055c0d2802f0205011600280af010202ac8558193022a158c242846100be1374022839728fd02be27b84ed027502762cf80950ae617cc2818139217600b204ac59f0aee15cc04e80950d9e02bc05c811d016902e68d991d5057602d609c906b005902be05581a52366475415d82b9017502562cf8095014f00140b384f30096109c09d4095813a167c2b98095056a028e0938026813b0274217809d0b3e1b3c8ea92e30156175482c8138813b167c2b9809d0d9e028c09c802d217641ac28185cd0246475c24440a3800a02ac8d982bb095d02762cf85770ae60254055820b0916083a04ac139005a42ec835811f04f500b6040802d09d604ea049c5f309d1024615e8c74811304a4013401984ee0222009c69d0076004c00c832107b249343cd92b10ba21624825408d814e3712045c563010102262e181ed08923a048e8406f860a354c33d8c2a80b70ad402780cb232e07b404b876f0a6a016c0f682b5012e013c065876f00a7031410c404f856a07b4029869b012e013c0d1405380ca009a027c127085d013615682b50d8e1492017c1ff2285009e0268193004e02bc0264027811200bc04680270126025405a80531aca327c04880d70bce028c32b84ab08e6022c02781070996053438d87190e3e3994384870f0ee610f421d806f017213f42f08f528123024c04a802f016a02340298c9f011602246b28027009a11cc25582bd00f235ac365814d1ada1c6c2f090de80a7024c04e862b016a02540178089011a009c026825504620adc15e86e3012236146c5851501161294029409d812a024c046802f04aa1e84753809c816b0234049804d0576022406b80310925028e0188502812b00bc0468c730112024c06b82551d4e31da049c08d009a00040b486650125023604680950be6089403c806d07f2040a04ac08901ad023604480d7011a013415c85ed044a01e4036cf8102063a8c036408d811a17b403c857f020502360008da7051e322a029c47322d20532017c089012a1f2c0178c2f2766035a017c0e9012a30d43b387cb1822038461f8053005e1bb460c402f989e19bc0448c470bc217cc215802f027a0ccc051850b094a02d40ad85030e4a3134311870480a7038461f80e91822025461a808d04421f2c3b38089188e10ac017804d08be231460c8c41027a0cac0a98053182e049460f41538e061d2c3b085b3048d038604a87cb0112)) (q (ReplayFast.packedGroup 6 0x540a18c290f52392400b90090215005e35980210096050c0b9931900561b8200ac015009600840a180eb02aa013403b8a4d028205cc35983cb263200b40f14015809600540a580e5002d00de0208a4d0369005600a803700ed005600a8059033e1a6400d80070f461ea476a85931e6613c40868149023d0166025824500822934072816e802b03dc02584a5048a013434c807701ca005402680770f461eac3c987a91daa164c7998149023900860038195004203dc0c780031502043201bc04d033d008602c802103de012c1cd819507fa06dc01b80b9032e2c540c886a1019215dc074810f02224ad40a7837f059a33246f58e910b620ab202cc04b004207bc06e887d032a0e6c34b805901c2032202cc04b0cf21a34a20814a807702840014037800e065408680a100ce307c025802103de0654003810d0142065c1d7802103de0654003810d014200ec8fa82bb020200c409c4021800e012c0108065033a052c0ca81f1031e2e3c5c88059021a045c04980991d3601fc01b8e9d18d2166c058816a813306cc6954059832a07c4013c18f000500860ca81f1031e009c60f800300ce0432009c3411a05000e6818003024e096467940038026000c0f68d2301663424685866b1a79000e69194250006004c071802105f6030460f8037024e348c03992bb0c920bec06d85e7228e184c04e80b703560442010c003177a008460f80371a46179c00980e317162e2468080590132184c301912f016e3a6c0d7807e816f01cc04c85c9025244ba02cc0031a46179c60f8013024e13e48ed80ed05c1000e6818d23183e004c156938b03ee179c00180b70c021894175831700b2034a05bc127013b027412b866919f102763348d1a8007348c60f8013055a4e2c05d83470006034c9c581ab284a026404e886080b30b6c0844013802602dc60f40138026049c6624021824e0084677825d19b9008612b825319bd004e093812b0042004c5c28b8904ae2e32010cd23284a0262009cd2300760a7c08480211bc608a40c68d23271606ac24785ed024e44bc0098058825b05740c181c6810b3a6c04240039712000c5b1412b9a464e2c1cf803b03560a7c084805500420214283818d01324fc2093cd232766049a094c03703120ce403f80c0824f340c69181271d4e07b2093c2cb0212001c16682a30cd619a469e40d397360f0c03b40ab81560024040407783ea13d40fa80d303ea13ec00781f501e6134424c84ef00ed049624c8104824701d41d940d389c6034a090c00f09a9047e2ce8aaf102e006400f411d9dbe3ea208dc1012069041600784d080ff041403f4117820a4db208ac1050349028608280a0800b04d4002407380e6001206dc0db0009032e0658004821b09a40024107823a0012079c0f3000903be077800481db046c00240c781da0012060c0c10009029e063800480a7014c05340fd8b4a075a015c59f005503a6003834481cf001c26b40e382fa0eb2041c0af0105038600386a6809b03dc02640d7800e1a3a06ac00704f1033e0578bda818b001c22540c3800e0bb205dc5ed256102e600382d0816b001c21b40af800e10ca056c46f08b1020624680808157121404040a9890e0202051c4430101027e23c8080813b11ec04040998906020204bc4810101025623f808080e701cc040407580ea020203dc07b0101024e2af808081131194040408788c6020203ec01b05d501de09f804b142901b631d814080bb001c2d0405b8d3a1a5202cc5350859015e00381e0809f119c373404d809a001c02783eb270e011c08181a109a6029a027c0070b7101362aa804c808f001c35c80a9008d01362c985ad0f523b5402583eb0332001c35c82a9089602a407f81cf03d2053c02380fc808b012c3cb81628083012c02081f2805b001c2cf8433022d009600382a88017002c85580490bf24774095875a8023080c000400b8dba1d6c85580490bf24774992800b004a39b42af80df0012001c00886db055600cc0d5822527e20174016830680230044736800b1d3e02cc85d813880170094004800b1bee033c6ec400b8dba08942fc804923ba0094004800b008a1b6c18a860b1861011611280070685002e0048049215639b42fc91dd00164c940a880070abe089474983e7069a4612019c10d005f04cc0024025800e0a9c0248024805b0cd404f86d703524fea005d0ab0d3201242fc91dd102d002601e8009001617e485591dd0d32205a005c009007a002c2fa8789000e1a6400d804680170024005869926e210a4004800b005a06bc0d38362805b002401e800b0d3211549bb81ab005d002e004800b150e01f4053400b8012478c01e8007001600b403e85fb22b202440b4402f836605da016c00b00360024832859d291a2abc4a281a7063a0f3200ac0fb149a03fa005c00700164eb423c8005000e09d40b491970132134404a400b84ea00ca004c009005a00bc8f18007001600cc00a8127053604449b24015805e00b4005800704d20ad2005c009005e478c81b805902221d72004c02d005e00f4003800908ae419405486b9007a115c2dd8639010e00cc266805a801306ac017803d08fe11e400485710b3a47749bb85c10d16002c2388361238a0ce40d9854a801300f401680090f124ddc345815080170d749538362801300b47eb87b91ed6140423f81ab005e) (q (ReplayFast.packedGroup 6 0x600081ef000e029c060818b0386008c006862c8003000400880188003007c007800b002207c4013808b002e000c00085eb020e0072005c01103e203cc009802f09d6002a010c94f0025007e2758012803b1d24090401b89de004a00ac01309de00c2009c01b0022004c00a803501de138c00f811b0b0e041200ac4f50069004e01a8013032a063c01d4013805a004c0148025005600cc61487ab0f26008400a801d008218f4025401d803a0144025402198521e9c0038011173215ac91d864d01b204340104025805a00940728699002a4bb40254001800202aa004c001001100ee00080528073000409c403780021dba01ac001027500ce0009394805b00040dc402b800222fa014c001028d007e000805e803700040154015800206d2009c00103e5004600084f309f604ea006c5870029002e06d8026800302bc000801f01ae001c0058169057a004a000c0af0022003400d80010c0200a4751837a805302bc2cf800d0db60abc0414001815e0002012c04700ed00862538076803b3b6403b400b8016007200cc0070219005e04580db0151005623480c709a1004e009810d09f213cc27384fb0276033408940138016005c009803d002a1e02009c0170032092c35181610026183c04380af017900660058017004235143c0801300320094282802d055a00a4172805500b500a600580171a8a1e045d48161002610cc3c480bd005100b600580171a8a1e045d48161002612e422d82a3017a0b7c014c093013e2182012c2eb00fa07dc863839f03a50086009800b0032089c175869d0016005c0098019044e0bac0b0816508660c5436580090cee0d9c037401780265094752800b012e05c200ac043007a0ab41658032802717c42f5816080171d6c0058017002600940c780ef0bf2012401b80ad002e009410f80150a2600b200ac5f9009200dc0568017004a087c01a80210d3e00548ed8dea8043005c012818f0026032c010849d00e1008602480df002e06ac01b80850bf202b401a8025031e004c065822506f20f5c01c802900c2018c0108c308073012400b8025031e08941bc9061043d00de00b8025043e012401b936b005900de0098017004a063c10f810d01de028c065804901be089401791f1012a01cc04f8029006e1274052878d008a058201bc22507ae0f5437580af0dde0daa012c013006d008606f8f668027005c01d8049044a0084009829901420054026803f058a22bc1b6836f183e009401c403f8552004c14c8017007600840508015009a01242fc803f058a013411288af21c603c460f836d06de008c012c06b0049013606983471a2100fe0508299007600fc04d8145058a034a01fc0a1011d004e00b803b0042004a01dc2a50075008600b81170356037c04a804900fe3a6c051913100ca08b4349803b002a0ba402b40178bf2089401f805d00ea005c0d892b102ba0084206849d019d005e112803f00ba01d406d8017054a10342ca804e802f089402e80170099015e133874f0d5501362cf803f00ba036c08a804d009e0a9c31386da809f0454001404d807e017406d924d00ae008201fc04d0b0a17e40248059044a013c1aa92af007e07240c3840d019d013e0278078809b17e40248059044a019c06582a500d200fc026840c80cf167c2fc804900b2037c0348067030e072495780b480d34dac05a40678356089401f8023093a162c04d81db00ce04540474067805e018e15381d880bb17e402486990159015e27d84e7022603e409240218bf2012402c812d004101360c385f9009201640d580df00ae022402640218bf2012402c82250046061c02e8021015a00d47db405d838a4ac40e5405785f601ac61c4035a6d64ac47a34015802a00d2025c015041100c600a81368057005408c401b815e006c00f80d7019e00ac02e80af0036007c06b875b012200c200fc0070095006e0578057002a08240578007003616441c88277002217a41de8749003e02fc6fc405d877a5094051401f803e044202cc08b0ac202b2009c0a10025015e36a804f805a040a010c07b00410136422808080970a6c1528030800302fc0004045859a023201bc10d000500960448062804301d40114017830a022c186859507ee01ec09140158096009400b810f061e005200bc04b004a065c0108041002d009601086b3000e009406a83f324ee09cc11580c50b0e00dc18d80c31f660d7c31b837a806f009401083f3002a30a43d48e492012001c1398f9901aa08ac93b850900961a843d6929102c61394086805d0d9640ac0614025802a30a43d48e490042005c012803700832c5432e86a107f206243598007073e420407394391f5e0e0c11b83fe806f00843599319002a30a43d48ed5009603dc0ea84e30089009600a854f002e165c00d839f03c9008600380210552009403b804109de00da020c59f015e009400a81030daa034433c8283086a12f2015c5732145009602580f50042005c00a859709fe1544012807703120e7c081802b03de0fdc19e8a2280571a5c0cb87a501fa257c06c84910cf21b5405780e702d6013c26d8158804b0094010c069002a15442cb804b01ee30a43d487ab1c921e4c80480ff01f61f0434b807707d6193c02b4017802a165c010804b028603ac61481d10f523b54003801700da1f0403b82a90f2e042a00bc0210096) (ReplayFast.packedGroup 1 0x72004400f80f30032000c002801b0001000e07981050006128400c8007006e01e2003c015005e002417c8020800703cc09086610205)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33485 : (runProg 6 (evenMask 217) (s33485,get4 s33485 0) p33485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h30 h40 h56 h60 h64 h78 h84 h87 h91 h94 h112 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u60 (R u56 (R u20 Z2646 20) 56) 60)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s33485 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4026,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z772,(R Z5116 u78 78),Z772,Z772⟩,⟨Z1630,(R (R Z6596 u30 30) u94 94),Z1630,Z1630⟩,⟨(R u113 Z2602 113),(R (R (R Z7775 u30 30) u64 64) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z189,Z4432,Z189,Z189⟩,⟨Z1093,Z5284,Z1093,Z1093⟩,⟨Z1879,(R Z6981 u64 64),Z1879,Z1879⟩,(R Z2971 u62 62)⟩,⟨⟨(R u87 Z346 87),(R (R Z4763 u78 78) u112 112),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1230 87),(R Z5720 u112 112),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7333 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3324⟩,⟨⟨(R u43 Z530 43),Z4927,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u91 Z1410 91),(R Z6234 u16 16),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2323 109),(R (R Z7522 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4096,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5149 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1672 u94 94),(R (R Z6774 u16 16) u52 52),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u49 Z2688 49),(R (R Z7847 u52 52) u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4558,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1128,Z5456,Z1128,Z1128⟩,⟨(R u109 Z1931 109),(R (R Z7086 u30 30) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨Z384,Z4812,Z384,Z384⟩,⟨(R u91 Z1296 91),Z5762,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2206,(R (R (R Z7363 u16 16) u30 30) u94 94),Z2206,Z2206⟩,Z3395⟩,⟨⟨(R Z590 u16 16),Z4983,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u91 Z1445 91),(R (R Z6316 u30 30) u94 94),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7593,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4158 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z933 u84 84),(R Z5177 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1756,(R (R Z6839 u30 30) u94 94),Z1756,Z1756⟩,(R u126 Z2769 126)⟩,⟨⟨Z276,Z4628,Z276,Z276⟩,⟨(R u87 Z1180 87),Z5498,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z1992 u104 104),Z7228,(R Z1992 u104 104),(R Z1992 u104 104)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u65 Z437 65),Z4860,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1330 u30 30),Z5817,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2236 107),(R (R Z7396 u16 16) u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3488⟩,⟨⟨Z611,(R Z5016 u112 112),Z611,Z611⟩,⟨Z1510,(R (R Z6416 u30 30) u94 94),Z1510,Z1510⟩,⟨(R u113 Z2510 113),(R (R Z7652 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4234 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1003 20),(R Z5242 u112 112),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u107 Z1815 107),(R Z6917 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u87 Z2833 87)⟩,⟨⟨(R Z323 u23 23),Z4740,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1197 87),Z5626,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u56 (R u40 Z2055 40) 56),(R Z7297 u16 16),(R u56 (R u40 Z2055 40) 56),(R u56 (R u40 Z2055 40) 56)⟩,(R Z3232 u64 64)⟩,⟨⟨Z495,Z4893,Z495,Z495⟩,⟨(R Z1358 u94 94),(R Z6028 u64 64),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2272 107),(R Z7452 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3560⟩,⟨⟨(R u109 Z664 109),(R Z5062 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1601,Z6540,Z1601,Z1601⟩,⟨(R u49 Z2530 49),(R (R Z7701 u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4031 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z776,(R Z5120 u78 78),Z776,Z776⟩,⟨(R (R Z1650 u16 16) u64 64),Z6624,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2613 113),(R (R (R Z7787 u30 30) u52 52) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4452 u112 112),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1099,Z5292,Z1099,Z1099⟩,⟨(R Z1886 u104 104),(R (R Z7002 u30 30) u94 94),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R u126 Z2989 126)⟩,⟨⟨Z356,Z4773,Z356,Z356⟩,⟨Z1254,Z5731,Z1254,Z1254⟩,⟨Z2155,(R Z7339 u16 16),Z2155,Z2155⟩,Z3353⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4931,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u20 Z1424 20),(R Z6246 u16 16),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2327 109),(R (R Z7535 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4122 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5156 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1677 u94 94),Z6786,(R Z1677 u94 94),(R Z1677 u94 94)⟩,(R u113 Z2713 113)⟩,⟨⟨Z249,Z4568,Z249,Z249⟩,⟨Z1137,Z5464,Z1137,Z1137⟩,⟨(R u40 Z1955 40),(R (R Z7141 u30 30) u94 94),(R u40 Z1955 40),(R u40 Z1955 40)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z391,Z4831,Z391,Z391⟩,⟨Z1309,(R Z5769 u112 112),Z1309,Z1309⟩,⟨(R u43 Z2221 43),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3433⟩,⟨⟨Z594,Z4990,Z594,Z594⟩,⟨Z1477,(R Z6332 u52 52),Z1477,Z1477⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7601 u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4168 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 (R u87 Z979 87) 91),Z5209,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1771,(R (R (R Z6851 u30 30) u52 52) u94 94),Z1771,Z1771⟩,(R u126 Z2780 126)⟩,⟨⟨Z286,Z4652,Z286,Z286⟩,⟨(R u87 Z1184 87),Z5601,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1996,(R (R Z7248 u30 30) u94 94),Z1996,Z1996⟩,(R u126 Z3189 126)⟩,⟨⟨Z459,Z4867,Z459,Z459⟩,⟨Z1336,(R Z5831 u112 112),Z1336,Z1336⟩,⟨(R u107 Z2240 107),Z7413,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3501⟩,⟨⟨Z615,Z5029,Z615,Z615⟩,⟨(R Z1516 u94 94),(R (R Z6458 u30 30) u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2514 113),(R (R Z7657 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3859⟩⟩,⟨⟨⟨Z159,Z4320,Z159,Z159⟩,⟨Z1042,Z5260,Z1042,Z1042⟩,⟨(R u107 Z1828 107),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u56 (R u40 Z2850 40) 56)⟩,⟨⟨Z331,Z4745,Z331,Z331⟩,⟨Z1201,(R Z5633 u112 112),Z1201,Z1201⟩,⟨(R u40 Z2060 40),(R Z7303 u16 16),(R u40 Z2060 40),(R u40 Z2060 40)⟩,Z3242⟩,⟨⟨Z505,(R Z4908 u78 78),Z505,Z505⟩,⟨(R u91 Z1389 91),Z6064,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u45 Z2301 45),(R (R Z7457 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3589⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5066 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u87 Z1606 87),(R (R Z6570 u30 30) u94 94),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2550 113),(R (R Z7733 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4050 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z820,(R Z5138 u78 78),Z820,Z820⟩,⟨Z1658,(R (R Z6722 u30 30) u94 94),Z1658,Z1658⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7792 u30 30) u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z207 1),Z4516,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1107,(R Z5306 u112 112),Z1107,Z1107⟩,⟨Z1890,(R (R Z7007 u30 30) u94 94),Z1890,Z1890⟩,(R Z2996 u124 124)⟩,⟨⟨Z365,Z4777,Z365,Z365⟩,⟨Z1279,Z5742,Z1279,Z1279⟩,⟨Z2178,(R (R (R Z7353 u16 16) u30 30) u94 94),Z2178,Z2178⟩,Z3375⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4955,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2331 45),(R Z7558 u52 52),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4138 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z896 20),(R (R Z5160 u78 78) u112 112),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6801 u52 52),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2720 113)⟩,⟨⟨Z262,(R Z4572 u112 112),Z262,Z262⟩,⟨(R Z1145 u94 94),(R Z5468 u112 112),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1975,(R Z7180 u16 16),Z1975,Z1975⟩,(R u45 Z3124 45)⟩,⟨⟨(R Z401 u104 104),Z4849,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1316,(R Z5782 u112 112),Z1316,Z1316⟩,⟨(R u107 Z2227 107),(R (R Z7378 u16 16) u52 52),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3451⟩,⟨⟨Z602,Z5005,Z602,Z602⟩,⟨(R Z1490 u30 30),Z6356,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u49 Z2492 49),(R Z7607 u52 52),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4188 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z990 20),Z5216,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1777,(R (R (R Z6855 u30 30) u64 64) u94 94),Z1777,Z1777⟩,(R u56 Z2792 56)⟩,⟨⟨(R Z295 u78 78),(R Z4676 u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1189 87),Z5608,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z2044 u104 104),(R (R Z7261 u30 30) u94 94),(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R u126 Z3201 126)⟩,⟨⟨Z472,(R Z4871 u112 112),Z472,Z472⟩,⟨Z1343,(R Z5968 u16 16),Z1343,Z1343⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7426,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3517⟩,⟨⟨(R u45 Z622 45),Z5036,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1575,Z6466,Z1575,Z1575⟩,⟨(R u113 Z2518 113),(R Z7666 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3863⟩⟩,⟨⟨⟨Z172,Z4348,Z172,Z172⟩,⟨(R Z1068 u23 23),Z5267,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1841,(R (R Z6931 u16 16) u64 64),Z1841,Z1841⟩,(R u113 Z2924 113)⟩,⟨⟨Z335,(R Z4753 u78 78),Z335,Z335⟩,⟨Z1215,Z5708,Z1215,Z1215⟩,⟨(R u40 Z2064 40),(R Z7310 u16 16),(R u40 Z2064 40),(R u40 Z2064 40)⟩,Z3260⟩,⟨⟨Z509,(R Z4913 u78 78),Z509,Z509⟩,⟨(R u91 Z1393 91),(R (R Z6136 u30 30) u94 94),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u109 Z2314 109),(R Z7467 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3609⟩,⟨⟨Z724,(R Z5091 u78 78),Z724,Z724⟩,⟨(R u87 Z1612 87),(R (R (R Z6582 u30 30) u52 52) u94 94),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2554 113),(R (R (R Z7740 u30 30) u64 64) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4078,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z828 u112 112),(R Z5142 u78 78),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1668,(R (R Z6755 u30 30) u94 94),Z1668,Z1668⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7816 u64 64),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4534 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1122,Z5437,Z1122,Z1122⟩,⟨(R u109 Z1918 109),(R Z7058 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨(R Z374 u16 16),Z4800,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1286,Z5755,Z1286,Z1286⟩,⟨Z2202,(R Z7358 u16 16),Z2202,Z2202⟩,Z3384⟩,⟨⟨Z579,(R Z4961 u112 112),Z579,Z579⟩,⟨(R u60 Z1432 60),Z6304,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2338 45),Z7578,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4150 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z929,(R (R Z5167 u78 78) u112 112),Z929,Z929⟩,⟨Z1752,(R (R Z6820 u30 30) u94 94),Z1752,Z1752⟩,Z2734⟩,⟨⟨Z269,Z4596,Z269,Z269⟩,⟨(R u87 Z1176 87),(R Z5483 u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1988,Z7216,Z1988,Z1988⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R Z405 u104 104),Z4853,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1323,Z5796,Z1323,Z1323⟩,⟨(R u107 Z2232 107),(R (R Z7390 u16 16) u52 52),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3460⟩,⟨⟨Z606,Z5012,Z606,Z606⟩,⟨Z1505,Z6376,Z1505,Z1505⟩,⟨(R u113 Z2506 113),Z7645,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4216,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z995 20),Z5237,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1781,(R Z6885 u16 16),Z1781,Z1781⟩,(R u87 Z2829 87)⟩,⟨⟨Z300,(R Z4733 u78 78),Z300,Z300⟩,⟨(R u87 Z1193 87),Z5616,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u40 Z2051 40),(R (R Z7286 u52 52) u64 64),(R u40 Z2051 40),(R u40 Z2051 40)⟩,(R u126 (R Z3208 u94 94) 126)⟩,⟨⟨Z483,Z4882,Z483,Z483⟩,⟨Z1353,(R (R Z5994 u30 30) u94 94),Z1353,Z1353⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7435 u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3524⟩,⟨⟨(R u109 Z657 109),Z5046,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z6492 u64 64),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨Z2522,(R (R Z7681 u52 52) u64 64),Z2522,Z2522⟩,Z3875⟩⟩,⟨⟨⟨Z180,(R Z4352 u112 112),Z180,Z180⟩,⟨Z1076,Z5271,Z1076,Z1076⟩,⟨Z1867,(R (R Z6962 u30 30) u94 94),Z1867,Z1867⟩,Z2946⟩,⟨⟨(R u87 Z342 87),(R Z4759 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u56 (R u20 Z1219 20) 56),(R Z5712 u112 112),(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨(R u56 (R u40 Z2068 40) 56),(R Z7317 u16 16),(R u56 (R u40 Z2068 40) 56),(R u56 (R u40 Z2068 40) 56)⟩,(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨⟨(R u43 Z516 43),(R Z4920 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u91 Z1401 91),Z6196,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u109 Z2319 109),(R (R Z7492 u30 30) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3616⟩,⟨⟨Z751,(R Z5095 u78 78),Z751,Z751⟩,⟨(R u91 (R u87 Z1616 87) 91),(R (R Z6588 u30 30) u94 94),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u113 Z2558 113),Z7763,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4028,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z773,(R Z5117 u78 78),Z773,Z773⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R (R Z6598 u30 30) u64 64) u94 94),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2603 113),(R (R (R Z7777 u30 30) u52 52) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4436,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1095,Z5286,Z1095,Z1095⟩,⟨Z1883,(R (R Z6983 u30 30) u94 94),Z1883,Z1883⟩,(R u126 Z2978 126)⟩,⟨⟨Z348,(R Z4767 u78 78),Z348,Z348⟩,⟨(R u87 Z1235 87),Z5724,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7334 u16 16) u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3325⟩,⟨⟨(R u107 Z542 107),Z4928,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u91 Z1411 91),(R Z6236 u16 16),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2324 109),(R Z7526 u52 52),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4102 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5150 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1673 u94 94),(R Z6775 u16 16),(R Z1673 u94 94),(R Z1673 u94 94)⟩,(R u49 Z2694 49)⟩,⟨⟨(R u65 Z239 65),Z4562,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1131,Z5458,Z1131,Z1131⟩,⟨Z1939,(R (R Z7109 u30 30) u94 94),Z1939,Z1939⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨Z385,Z4827,Z385,Z385⟩,⟨Z1299,(R Z5763 u112 112),Z1299,Z1299⟩,⟨(R u43 Z2213 43),(R (R (R (R Z7365 u16 16) u30 30) u52 52) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3412⟩,⟨⟨(R Z591 u16 16),Z4984,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1451,Z6318,Z1451,Z1451⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7595,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4162 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z934,(R (R Z5178 u78 78) u112 112),Z934,Z934⟩,⟨Z1768,(R Z6843 u52 52),Z1768,Z1768⟩,Z2770⟩,⟨⟨Z277,(R Z4632 u112 112),Z277,Z277⟩,⟨(R u87 Z1181 87),(R Z5502 u112 112),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z1993 u104 104),(R (R Z7229 u30 30) u94 94),(R Z1993 u104 104),(R Z1993 u104 104)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u65 Z440 65),Z4861,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1332 u30 30),(R Z5818 u112 112),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u107 Z2237 107),(R (R Z7402 u30 30) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3491⟩,⟨⟨Z612,Z5020,Z612,Z612⟩,⟨(R Z1513 u94 94),Z6440,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2511 113),(R (R Z7653 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3847⟩⟩,⟨⟨⟨Z139,(R Z4236 u112 112),Z139,Z139⟩,⟨(R u20 Z1006 20),Z5246,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u107 Z1818 107),(R Z6918 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2834 u120 120)⟩,⟨⟨Z328,Z4741,Z328,Z328⟩,⟨(R u87 Z1198 87),(R Z5627 u112 112),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u56 (R u40 Z2057 40) 56),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u56 (R u40 Z2057 40) 56),(R u56 (R u40 Z2057 40) 56)⟩,(R Z3234 u64 64)⟩,⟨⟨Z499,(R Z4897 u112 112),Z499,Z499⟩,⟨(R Z1359 u94 94),(R Z6038 u16 16),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2277 107),(R (R Z7453 u30 30) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3564⟩,⟨⟨(R Z665 u78 78),(R Z5063 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u91 (R u87 Z1603 87) 91),Z6544,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u49 Z2531 49),(R (R Z7703 u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4032 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z808,(R Z5121 u78 78),Z808,Z808⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6713,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2616 113),(R (R (R Z7788 u30 30) u52 52) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4466,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1101,(R Z5293 u112 112),Z1101,Z1101⟩,⟨Z1887,(R (R (R Z7004 u30 30) u52 52) u94 94),Z1887,Z1887⟩,(R u126 Z2990 126)⟩,⟨⟨(R u40 Z357 40),Z4774,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1261,Z5732,Z1261,Z1261⟩,⟨Z2175,(R Z7340 u16 16),Z2175,Z2175⟩,Z3359⟩,⟨⟨(R u107 Z551 107),(R Z4932 u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1425,(R Z6248 u16 16),Z1425,Z1425⟩,⟨(R u109 Z2328 109),(R (R Z7536 u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4124 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5157 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6788 u52 52),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2714 113)⟩,⟨⟨Z255,(R Z4569 u112 112),Z255,Z255⟩,⟨Z1140,Z5465,Z1140,Z1140⟩,⟨(R u40 Z1956 40),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u40 Z1956 40),(R u40 Z1956 40)⟩,(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩,⟨⟨Z393,Z4832,Z393,Z393⟩,⟨Z1310,Z5773,Z1310,Z1310⟩,⟨(R u43 Z2224 43),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3434⟩,⟨⟨Z596,Z5002,Z596,Z596⟩,⟨(R Z1487 u30 30),Z6334,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7602 u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3760⟩⟩,⟨⟨⟨Z87,(R (R Z4170 u78 78) u112 112),Z87,Z87⟩,⟨(R u91 (R u87 Z980 87) 91),Z5211,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1772,(R (R Z6852 u30 30) u94 94),Z1772,Z1772⟩,(R Z2783 u120 120)⟩,⟨⟨Z289,(R Z4656 u112 112),Z289,Z289⟩,⟨(R u87 Z1186 87),Z5602,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u40 Z2006 40),Z7253,(R u40 Z2006 40),(R u40 Z2006 40)⟩,(R u126 Z3195 126)⟩,⟨⟨Z466,Z4868,Z466,Z466⟩,⟨Z1337,(R Z5838 u112 112),Z1337,Z1337⟩,⟨(R u107 Z2241 107),(R (R Z7414 u30 30) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3505⟩,⟨⟨Z616,Z5030,Z616,Z616⟩,⟨(R Z1517 u94 94),(R (R Z6460 u30 30) u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2515 113),(R (R Z7658 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4330,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1063 u23 23),Z5261,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u107 Z1830 107),(R Z6925 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u56 (R u40 Z2856 40) 56)⟩,⟨⟨(R u87 Z332 87),(R Z4746 u112 112),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u20 Z1212 20),(R Z5638 u112 112),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u56 (R u40 Z2061 40) 56),(R Z7305 u16 16),(R u56 (R u40 Z2061 40) 56),(R u56 (R u40 Z2061 40) 56)⟩,Z3244⟩,⟨⟨(R Z506 u78 78),(R Z4910 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u91 Z1390 91),(R (R Z6066 u30 30) u94 94),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u45 Z2311 45),(R (R Z7458 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3591⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5068 u78 78) u112 112),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R (R Z6572 u30 30) u94 94),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u113 Z2551 113),(R (R (R Z7736 u30 30) u52 52) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4052 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z825 u78 78) u112 112),(R Z5139 u78 78),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1659,Z6724,Z1659,Z1659⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z7793 u30 30) u64 64) u94 94),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z4528,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1108,Z5432,Z1108,Z1108⟩,⟨(R u45 Z1892 45),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2999⟩,⟨⟨(R u40 Z366 40),Z4778,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u91 Z1281 91),(R Z5746 u112 112),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2195,(R Z7354 u16 16),Z2195,Z2195⟩,Z3378⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4956,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u60 Z1429 60),(R Z6266 u16 16),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2333 45),(R (R Z7560 u52 52) u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4140 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z908,(R Z5164 u78 78),Z908,Z908⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6805 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2725 113)⟩,⟨⟨Z263,Z4586,Z263,Z263⟩,⟨(R Z1146 u94 94),Z5472,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1976,(R (R Z7183 u16 16) u52 52),Z1976,Z1976⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R Z402 u104 104),Z4850,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1317,Z5789,Z1317,Z1317⟩,⟨(R u107 Z2228 107),(R (R Z7382 u16 16) u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3452⟩,⟨⟨Z603,Z5006,Z603,Z603⟩,⟨Z1492,Z6364,Z1492,Z1492⟩,⟨(R u49 Z2496 49),(R Z7625 u52 52),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4210,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z991 20),(R Z5217 u112 112),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1778,(R Z6874 u52 52),Z1778,Z1778⟩,(R u56 Z2795 56)⟩,⟨⟨(R Z297 u78 78),Z4692,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1190 87),Z5610,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2046 u104 104),(R (R Z7262 u30 30) u94 94),(R Z2046 u104 104),(R Z2046 u104 104)⟩,(R u126 Z3205 126)⟩,⟨⟨Z475,Z4875,Z475,Z475⟩,⟨Z1347,Z5972,Z1347,Z1347⟩,⟨(R u43 Z2246 43),(R Z7429 u52 52),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3519⟩,⟨⟨(R u45 Z627 45),(R Z5037 u112 112),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1576,Z6468,Z1576,Z1576⟩,⟨(R u113 Z2519 113),(R Z7672 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3864⟩⟩,⟨⟨⟨Z174,(R Z4349 u112 112),Z174,Z174⟩,⟨(R u87 Z1070 87),Z5268,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u40 Z1850 40),(R (R Z6937 u30 30) u94 94),(R u40 Z1850 40),(R u40 Z1850 40)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u87 Z336 87),(R Z4755 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u56 Z1216 56),Z5709,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 (R u40 Z2065 40) 56),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u56 (R u40 Z2065 40) 56),(R u56 (R u40 Z2065 40) 56)⟩,Z3261⟩,⟨⟨(R Z510 u78 78),(R Z4914 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1394 91),(R Z6170 u16 16),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u109 Z2315 109),(R Z7479 u52 52),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3613⟩,⟨⟨(R Z746 u16 16),(R Z5092 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1613 87),(R (R (R Z6584 u30 30) u52 52) u94 94),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2555 113),(R Z7749 u52 52),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4080,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z829 u78 78) u112 112),(R (R Z5143 u78 78) u112 112),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨Z1669,(R Z6764 u16 16),Z1669,Z1669⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z7843 u52 52),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4536 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1124,(R Z5438 u112 112),Z1124,Z1124⟩,⟨(R u109 Z1924 109),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u107 Z3037 107)⟩,⟨⟨Z380,Z4803,Z380,Z380⟩,⟨Z1287,(R Z5756 u112 112),Z1287,Z1287⟩,⟨Z2203,(R Z7359 u16 16),Z2203,Z2203⟩,Z3385⟩,⟨⟨(R Z586 u16 16),Z4965,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z6310,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2360 109),(R (R Z7579 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4152 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z930 u84 84),(R Z5171 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1753,(R Z6824 u52 52),Z1753,Z1753⟩,(R u56 Z2750 56)⟩,⟨⟨Z270,(R Z4604 u112 112),Z270,Z270⟩,⟨(R u87 Z1177 87),Z5487,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1989,Z7217,Z1989,Z1989⟩,(R u109 Z3143 109)⟩,⟨⟨Z406,(R Z4854 u112 112),Z406,Z406⟩,⟨Z1327,(R Z5797 u112 112),Z1327,Z1327⟩,⟨(R u107 Z2233 107),(R (R (R Z7391 u16 16) u52 52) u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3463⟩,⟨⟨Z608,Z5013,Z608,Z608⟩,⟨Z1506,(R Z6384 u52 52),Z1506,Z1506⟩,⟨(R u113 Z2507 113),(R Z7647 u52 52),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4228,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z997 20),Z5238,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1782,Z6889,Z1782,Z1782⟩,Z2830⟩,⟨⟨Z302,Z4734,Z302,Z302⟩,⟨(R u87 Z1194 87),Z5618,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u56 (R u40 Z2052 40) 56),Z7288,(R u56 (R u40 Z2052 40) 56),(R u56 (R u40 Z2052 40) 56)⟩,(R u126 (R Z3209 u94 94) 126)⟩,⟨⟨Z484,Z4883,Z484,Z484⟩,⟨(R Z1354 u94 94),(R (R Z5996 u30 30) u94 94),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u43 Z2251 43),(R (R Z7444 u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3525⟩,⟨⟨(R u109 Z659 109),(R Z5050 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1598 u23 23) u27 27),(R (R Z6498 u30 30) u94 94),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u49 Z2527 49),(R (R Z7688 u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3880⟩⟩,⟨⟨⟨Z182,Z4426,Z182,Z182⟩,⟨Z1077,(R Z5272 u112 112),Z1077,Z1077⟩,⟨Z1873,Z6963,Z1873,Z1873⟩,(R u60 Z2949 60)⟩,⟨⟨(R u87 Z343 87),(R Z4760 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u56 (R u20 Z1220 20) 56),Z5716,(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨(R u56 (R u40 Z2069 40) 56),(R (R Z7319 u16 16) u64 64),(R u56 (R u40 Z2069 40) 56),(R u56 (R u40 Z2069 40) 56)⟩,Z3317⟩,⟨⟨(R u43 Z519 43),Z4922,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u91 Z1407 91),(R (R Z6198 u30 30) u94 94),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2320 109),(R (R Z7503 u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3617⟩,⟨⟨Z752,(R Z5096 u78 78),Z752,Z752⟩,⟨(R u91 Z1617 91),(R (R Z6590 u30 30) u94 94),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨Z2574,Z7764,Z2574,Z2574⟩,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4029 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z774,(R Z5118 u78 78),Z774,Z774⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z6600 u30 30) u64 64) u94 94),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2604 113),(R (R Z7778 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4444,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1096,(R Z5287 u112 112),Z1096,Z1096⟩,⟨(R Z1884 u104 104),(R (R Z6992 u30 30) u94 94),(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R u126 Z2979 126)⟩,⟨⟨Z353,Z4769,Z353,Z353⟩,⟨Z1241,Z5726,Z1241,Z1241⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7335 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3328⟩,⟨⟨(R u107 Z545 107),Z4929,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u91 Z1412 91),(R Z6238 u16 16),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2325 109),(R (R Z7532 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4104 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5151 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1674 u94 94),(R (R Z6778 u16 16) u64 64),(R Z1674 u94 94),(R Z1674 u94 94)⟩,(R u113 Z2708 113)⟩,⟨⟨Z244,Z4564,Z244,Z244⟩,⟨Z1133,(R Z5459 u112 112),Z1133,Z1133⟩,⟨Z1943,(R Z7113 u52 52),Z1943,Z1943⟩,(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩,⟨⟨Z387,Z4828,Z387,Z387⟩,⟨Z1305,Z5767,Z1305,Z1305⟩,⟨(R u43 Z2214 43),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3420⟩,⟨⟨Z592,Z4985,Z592,Z592⟩,⟨(R (R Z1465 u84 84) u124 124),Z6320,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7598 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4164 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,(R Z5182 u78 78),Z936,Z936⟩,⟨Z1769,(R Z6847 u64 64),Z1769,Z1769⟩,(R u126 Z2777 126)⟩,⟨⟨Z283,Z4645,Z283,Z283⟩,⟨(R u87 Z1182 87),Z5598,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1994,(R (R Z7239 u30 30) u94 94),Z1994,Z1994⟩,(R u126 Z3185 126)⟩,⟨⟨(R u65 Z449 65),Z4862,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1333 u30 30),(R Z5823 u112 112),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2238 107),(R Z7406 u52 52),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3496⟩,⟨⟨Z613,Z5023,Z613,Z613⟩,⟨(R Z1514 u94 94),(R Z6448 u64 64),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2512 113),(R (R (R Z7655 u30 30) u52 52) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3854⟩⟩,⟨⟨⟨Z141,Z4250,Z141,Z141⟩,⟨(R (R u20 Z1011 20) u52 52),Z5258,(R (R u20 Z1011 20) u52 52),(R (R u20 Z1011 20) u52 52)⟩,⟨(R u107 Z1819 107),(R Z6920 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u56 (R u40 Z2843 40) 56)⟩,⟨⟨(R u87 Z329 87),Z4743,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1199 87),Z5631,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u40 Z2058 40),(R Z7300 u16 16),(R u40 Z2058 40),(R u40 Z2058 40)⟩,(R Z3235 u64 64)⟩,⟨⟨Z500,(R Z4904 u78 78),Z500,Z500⟩,⟨(R u91 Z1387 91),Z6044,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R Z7454 u30 30) u94 94),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3566⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5064 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u91 Z1604 91),(R Z6552 u52 52),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u49 Z2532 49),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4046,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z809,(R (R Z5122 u78 78) u112 112),Z809,Z809⟩,⟨Z1656,(R Z6715 u16 16),Z1656,Z1656⟩,⟨(R u113 Z2617 113),(R (R (R (R Z7790 u30 30) u52 52) u64 64) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4468,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1102,(R Z5298 u112 112),Z1102,Z1102⟩,⟨(R Z1888 u104 104),(R (R Z7005 u30 30) u94 94),(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R u126 Z2991 126)⟩,⟨⟨(R u40 Z360 40),Z4775,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R Z1275 u27 27),(R Z5733 u112 112),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2176,(R (R Z7342 u16 16) u64 64),Z2176,Z2176⟩,Z3372⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4936,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u60 Z1426 60),(R Z6254 u16 16),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2329,(R (R (R Z7538 u30 30) u64 64) u94 94),Z2329,Z2329⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4130 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,(R Z5158 u78 78),Z883,Z883⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6792 u64 64),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2718 113)⟩,⟨⟨Z258,(R Z4570 u112 112),Z258,Z258⟩,⟨(R Z1142 u94 94),Z5466,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u40 Z1959 40),(R Z7173 u16 16),(R u40 Z1959 40),(R u40 Z1959 40)⟩,(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩,⟨⟨Z396,(R Z4833 u112 112),Z396,Z396⟩,⟨Z1311,(R Z5774 u112 112),Z1311,Z1311⟩,⟨(R u43 Z2225 43),(R (R Z7372 u16 16) u52 52),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3437⟩,⟨⟨Z597,Z5003,Z597,Z597⟩,⟨(R Z1488 u30 30),Z6338,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7603 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3762⟩⟩,⟨⟨⟨Z88,(R (R Z4172 u78 78) u112 112),Z88,Z88⟩,⟨(R u87 Z981 87),Z5212,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1774,(R (R Z6853 u30 30) u94 94),Z1774,Z1774⟩,Z2787⟩,⟨⟨Z292,Z4672,Z292,Z292⟩,⟨(R u87 Z1187 87),(R Z5603 u112 112),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2038,(R (R Z7257 u30 30) u94 94),Z2038,Z2038⟩,(R u126 Z3196 126)⟩,⟨⟨Z469,Z4869,Z469,Z469⟩,⟨Z1341,(R Z5846 u112 112),Z1341,Z1341⟩,⟨Z2242,Z7424,Z2242,Z2242⟩,Z3510⟩,⟨⟨Z617,(R Z5031 u112 112),Z617,Z617⟩,⟨Z1518,Z6462,Z1518,Z1518⟩,⟨(R u113 Z2516 113),(R (R (R Z7659 u30 30) u64 64) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4344,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1064 u23 23),Z5262,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1833,(R (R Z6927 u16 16) u52 52),Z1833,Z1833⟩,(R (R u56 (R Z2862 u52 52) 56) u64 64)⟩,⟨⟨Z333,Z4750,Z333,Z333⟩,⟨(R u20 Z1213 20),Z5642,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u40 Z2062 40),(R (R Z7306 u16 16) u64 64),(R u40 Z2062 40),(R u40 Z2062 40)⟩,Z3246⟩,⟨⟨(R Z507 u78 78),(R Z4911 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1391 91),(R (R Z6068 u30 30) u94 94),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u45 Z2312 45),(R (R Z7459 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3595⟩,⟨⟨(R Z696 u30 30),(R Z5072 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u91 Z1610 91),(R (R Z6574 u30 30) u94 94),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u113 Z2552 113),(R (R Z7737 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z826 u78 78) u112 112),(R Z5140 u78 78),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1660,Z6736,Z1660,Z1660⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R (R Z7795 u30 30) u64 64) u94 94),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z225 65),Z4530,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1111,Z5433,Z1111,Z1111⟩,⟨(R u45 Z1898 45),(R Z7053 u16 16),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨(R u40 Z369 40),(R Z4779 u112 112),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R u91 Z1283 91),Z5753,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2197,(R Z7355 u16 16),Z2197,Z2197⟩,Z3380⟩,⟨⟨Z565,Z4959,Z565,Z565⟩,⟨(R u20 Z1430 20),(R Z6286 u16 16),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2334 45),Z7568,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4146 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,(R Z5165 u78 78),Z926,Z926⟩,⟨Z1731,(R (R Z6809 u30 30) u94 94),Z1731,Z1731⟩,(R u113 Z2726 113)⟩,⟨⟨Z267,Z4588,Z267,Z267⟩,⟨(R Z1147 u94 94),(R Z5476 u112 112),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1979,(R (R Z7187 u16 16) u64 64),Z1979,Z1979⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R Z403 u104 104),Z4851,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1321,(R Z5791 u112 112),Z1321,Z1321⟩,⟨(R u107 Z2229 107),(R (R Z7388 u16 16) u52 52),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3454⟩,⟨⟨Z604,(R Z5007 u112 112),Z604,Z604⟩,⟨Z1503,(R (R Z6366 u30 30) u94 94),Z1503,Z1503⟩,⟨(R u49 Z2500 49),(R (R Z7634 u30 30) u94 94),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4212,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z992 20),Z5221,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1779,(R Z6875 u52 52),Z1779,Z1779⟩,Z2827⟩,⟨⟨(R Z298 u78 78),(R Z4706 u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1191 87),Z5611,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2047 u104 104),(R (R Z7263 u30 30) u94 94),(R Z2047 u104 104),(R Z2047 u104 104)⟩,(R u126 (R Z3206 u94 94) 126)⟩,⟨⟨Z477,Z4876,Z477,Z477⟩,⟨Z1348,Z5984,Z1348,Z1348⟩,⟨(R u60 (R u43 Z2248 43) 60),Z7430,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3521⟩,⟨⟨(R u45 Z628 45),Z5041,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1582,(R Z6476 u52 52),Z1582,Z1582⟩,⟨(R u113 Z2520 113),(R Z7678 u52 52),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3866⟩⟩,⟨⟨⟨Z176,(R Z4350 u112 112),Z176,Z176⟩,⟨(R u87 Z1071 87),Z5269,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z1861 u52 52),Z6939,(R Z1861 u52 52),(R Z1861 u52 52)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u87 Z340 87),(R Z4757 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u56 Z1217 56),Z5710,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 (R u40 Z2066 40) 56),(R (R Z7315 u16 16) u52 52),(R u56 (R u40 Z2066 40) 56),(R u56 (R u40 Z2066 40) 56)⟩,Z3263⟩,⟨⟨(R Z511 u78 78),(R Z4915 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1395 91),(R Z6172 u16 16),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u109 Z2316 109),(R Z7480 u52 52),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3614⟩,⟨⟨(R Z747 u16 16),(R Z5093 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1614,(R (R Z6585 u30 30) u94 94),Z1614,Z1614⟩,⟨(R u113 Z2556 113),(R Z7760 u52 52),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4082,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5147 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1670,(R Z6769 u16 16),Z1670,Z1670⟩,⟨Z2681,(R Z7844 u52 52),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z232 65),Z4554,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1125,Z5442,Z1125,Z1125⟩,⟨(R u109 Z1925 109),(R (R Z7067 u16 16) u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨Z381,Z4807,Z381,Z381⟩,⟨(R u91 Z1292 91),Z5760,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2204,(R (R Z7361 u16 16) u64 64),Z2204,Z2204⟩,Z3388⟩,⟨⟨(R Z587 u16 16),Z4980,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u91 Z1440 91),Z6312,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7586,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4154 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z931 u84 84),(R Z5172 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1754,(R Z6828 u64 64),Z1754,Z1754⟩,(R Z2759 u62 62)⟩,⟨⟨Z272,Z4624,Z272,Z272⟩,⟨(R u87 Z1178 87),(R Z5489 u112 112),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z1990 u104 104),(R (R Z7218 u30 30) u94 94),(R Z1990 u104 104),(R Z1990 u104 104)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u1 Z414 1),Z4858,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1328 u30 30),(R Z5802 u112 112),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u107 Z2234 107),(R Z7392 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3465⟩,⟨⟨Z609,Z5014,Z609,Z609⟩,⟨Z1507,Z6396,Z1507,Z1507⟩,⟨(R u113 Z2508 113),Z7648,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4229,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1000 20),Z5240,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1784,(R Z6901 u16 16),Z1784,Z1784⟩,(R u87 Z2831 87)⟩,⟨⟨Z309,Z4736,Z309,Z309⟩,⟨(R u87 Z1195 87),(R Z5620 u112 112),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u40 Z2053 40),(R Z7293 u16 16),(R u40 Z2053 40),(R u40 Z2053 40)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z488,(R Z4884 u112 112),Z488,Z488⟩,⟨(R Z1355 u94 94),Z6000,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7448 u52 52),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3557⟩,⟨⟨(R u109 Z660 109),(R Z5058 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u91 Z1599 91),(R (R Z6534 u30 30) u94 94),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u49 Z2528 49),Z7693,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3881⟩⟩,⟨⟨⟨Z185,Z4428,Z185,Z185⟩,⟨(R u87 Z1082 87),Z5279,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1877,(R Z6970 u64 64),Z1877,Z1877⟩,(R u60 Z2960 60)⟩,⟨⟨Z344,(R Z4761 u78 78),Z344,Z344⟩,⟨(R u56 Z1221 56),Z5718,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u40 Z2071 40),(R Z7322 u16 16),(R u40 Z2071 40),(R u40 Z2071 40)⟩,Z3321⟩,⟨⟨(R u43 Z521 43),Z4924,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u91 Z1408 91),(R (R Z6200 u30 30) u94 94),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2321 109),(R Z7507 u52 52),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3618⟩,⟨⟨Z753,(R (R Z5097 u78 78) u112 112),Z753,Z753⟩,⟨(R u87 Z1618 87),(R (R Z6592 u30 30) u94 94),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2575,(R (R Z7772 u30 30) u94 94),Z2575,Z2575⟩,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4030 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z775,(R Z5119 u78 78),Z775,Z775⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6604,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2605 113),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4450 u112 112),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1098,Z5291,Z1098,Z1098⟩,⟨(R Z1885 u104 104),(R (R Z7001 u30 30) u94 94),(R Z1885 u104 104),(R Z1885 u104 104)⟩,Z2982⟩,⟨⟨Z354,Z4771,Z354,Z354⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5727 u112 112),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7338 u16 16) u52 52),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3339⟩,⟨⟨(R u107 Z547 107),Z4930,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1413,(R Z6244 u16 16),Z1413,Z1413⟩,⟨(R u109 Z2326 109),(R (R (R Z7534 u30 30) u52 52) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4120,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5152 u78 78) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1675 u94 94),(R (R Z6784 u30 30) u94 94),(R Z1675 u94 94),(R Z1675 u94 94)⟩,(R u113 Z2712 113)⟩,⟨⟨Z247,Z4566,Z247,Z247⟩,⟨Z1134,Z5463,Z1134,Z1134⟩,⟨Z1950,Z7115,Z1950,Z1950⟩,(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩,⟨⟨Z390,Z4830,Z390,Z390⟩,⟨Z1307,Z5768,Z1307,Z1307⟩,⟨(R u43 Z2218 43),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3432⟩,⟨⟨Z593,(R Z4986 u112 112),Z593,Z593⟩,⟨Z1466,Z6324,Z1466,Z1466⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7600 u30 30) u52 52) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4166 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z962 u23 23) u27 27),(R (R Z5186 u78 78) u112 112),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1770,(R (R Z6849 u30 30) u94 94),Z1770,Z1770⟩,(R u126 Z2778 126)⟩,⟨⟨Z285,Z4647,Z285,Z285⟩,⟨(R u87 Z1183 87),Z5599,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z1995 u104 104),Z7244,(R Z1995 u104 104),(R Z1995 u104 104)⟩,(R u126 Z3186 126)⟩,⟨⟨Z455,(R Z4863 u112 112),Z455,Z455⟩,⟨Z1335,Z5827,Z1335,Z1335⟩,⟨(R u107 Z2239 107),(R Z7410 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3500⟩,⟨⟨Z614,(R Z5024 u112 112),Z614,Z614⟩,⟨(R Z1515 u94 94),Z6456,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2513 113),(R (R Z7656 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4252,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R u20 Z1015 20) u52 52),Z5259,(R (R u20 Z1015 20) u52 52),(R (R u20 Z1015 20) u52 52)⟩,⟨(R u107 Z1827 107),(R Z6922 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u56 Z2844 56)⟩,⟨⟨Z330,Z4744,Z330,Z330⟩,⟨(R u87 Z1200 87),Z5632,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u56 (R u40 Z2059 40) 56),(R (R Z7302 u16 16) u52 52),(R u56 (R u40 Z2059 40) 56),(R u56 (R u40 Z2059 40) 56)⟩,(R Z3236 u64 64)⟩,⟨⟨Z501,(R Z4906 u78 78),Z501,Z501⟩,⟨(R u91 Z1388 91),Z6056,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u45 Z2300 45),(R (R (R Z7456 u30 30) u52 52) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3570⟩,⟨⟨(R Z693 u16 16),(R Z5065 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u91 Z1605 91),Z6564,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u113 Z2549 113),Z7728,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3979 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4048,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,(R Z5126 u78 78),Z811,Z811⟩,⟨Z1657,Z6719,Z1657,Z1657⟩,⟨Z2626,(R (R Z7791 u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z206 1),Z4514,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1105,Z5302,Z1105,Z1105⟩,⟨(R Z1889 u104 104),(R (R Z7006 u30 30) u94 94),(R Z1889 u104 104),(R Z1889 u104 104)⟩,Z2992⟩,⟨⟨(R u40 Z363 40),Z4776,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨(R Z1278 u27 27),(R Z5738 u112 112),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2177,(R (R (R Z7344 u16 16) u30 30) u94 94),Z2177,Z2177⟩,Z3373⟩,⟨⟨(R u107 Z556 107),Z4953,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u20 Z1427 20),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2330 45),(R Z7557 u52 52),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4132 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z894 20),(R Z5159 u78 78),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6797 u30 30) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2719 113)⟩,⟨⟨Z261,(R Z4571 u112 112),Z261,Z261⟩,⟨(R Z1143 u94 94),Z5467,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1962,(R (R (R Z7179 u16 16) u30 30) u94 94),Z1962,Z1962⟩,(R u45 Z3121 45)⟩,⟨⟨Z400,Z4837,Z400,Z400⟩,⟨Z1315,Z5778,Z1315,Z1315⟩,⟨(R u107 Z2226 107),(R (R Z7376 u16 16) u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3439⟩,⟨⟨Z599,Z5004,Z599,Z599⟩,⟨(R Z1489 u30 30),(R Z6348 u64 64),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u49 Z2491 49),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4186 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z982 91),Z5214,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1775,(R (R Z6854 u30 30) u94 94),Z1775,Z1775⟩,(R u56 Z2789 56)⟩,⟨⟨(R Z294 u78 78),(R Z4674 u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1188 87),Z5607,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2043 u104 104),(R (R (R Z7260 u30 30) u52 52) u94 94),(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R u126 Z3198 126)⟩,⟨⟨Z471,Z4870,Z471,Z471⟩,⟨Z1342,(R Z5856 u112 112),Z1342,Z1342⟩,⟨(R u43 Z2243 43),(R (R Z7425 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3515⟩,⟨⟨Z618,Z5035,Z618,Z618⟩,⟨Z1572,Z6464,Z1572,Z1572⟩,⟨(R u113 Z2517 113),(R Z7662 u52 52),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3862⟩⟩,⟨⟨⟨Z163,Z4346,Z163,Z163⟩,⟨(R Z1065 u23 23),(R Z5263 u112 112),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1837,(R Z6930 u16 16),Z1837,Z1837⟩,(R u49 Z2902 49)⟩,⟨⟨(R u87 Z334 87),(R Z4751 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u56 (R u20 Z1214 20) 56),(R Z5646 u112 112),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨(R u56 (R u40 Z2063 40) 56),(R Z7308 u16 16),(R u56 (R u40 Z2063 40) 56),(R u56 (R u40 Z2063 40) 56)⟩,Z3255⟩,⟨⟨(R Z508 u78 78),(R Z4912 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1392 91),(R (R Z6134 u30 30) u94 94),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u109 Z2313 109),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3608⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5089 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u91 Z1611 91),(R (R Z6576 u30 30) u94 94),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u113 Z2553 113),(R (R Z7739 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4072,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z827 u78 78) u112 112),(R Z5141 u78 78),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨Z1661,(R (R Z6739 u30 30) u94 94),Z1661,Z1661⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R (R Z7796 u30 30) u64 64) u94 94),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z4532,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1114,Z5434,Z1114,Z1114⟩,⟨Z1913,(R Z7056 u16 16),Z1913,Z1913⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R u40 Z372 40),Z4783,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R u91 Z1284 91),Z5754,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2201,(R (R Z7357 u16 16) u52 52),Z2201,Z2201⟩,Z3382⟩,⟨⟨Z567,Z4960,Z567,Z567⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6296,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2336 45),(R (R Z7569 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4148 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z927,(R Z5166 u78 78),Z927,Z927⟩,⟨Z1742,Z6819,Z1742,Z1742⟩,Z2731⟩,⟨⟨Z268,Z4592,Z268,Z268⟩,⟨(R u87 Z1175 87),Z5482,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1986,(R (R Z7193 u30 30) u94 94),Z1986,Z1986⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R Z404 u104 104),Z4852,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1322,Z5795,Z1322,Z1322⟩,⟨(R u107 Z2230 107),(R (R Z7389 u16 16) u52 52),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3458⟩,⟨⟨Z605,Z5011,Z605,Z605⟩,⟨Z1504,(R (R Z6368 u30 30) u94 94),Z1504,Z1504⟩,⟨(R u49 Z2505 49),(R (R Z7643 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4214,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z994 20),Z5236,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1780,(R (R Z6877 u52 52) u64 64),Z1780,Z1780⟩,(R u87 Z2828 87)⟩,⟨⟨(R Z299 u78 78),(R Z4708 u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1192 87),(R Z5612 u112 112),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2048,(R (R (R Z7264 u30 30) u64 64) u94 94),Z2048,Z2048⟩,(R u126 (R Z3207 u94 94) 126)⟩,⟨⟨Z478,(R Z4878 u112 112),Z478,Z478⟩,⟨Z1349,Z5992,Z1349,Z1349⟩,⟨(R u43 Z2249 43),(R Z7433 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3522⟩,⟨⟨(R u45 Z634 45),(R Z5042 u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1588,(R Z6490 u64 64),Z1588,Z1588⟩,⟨(R u113 Z2521 113),(R Z7679 u52 52),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3868⟩⟩,⟨⟨⟨Z178,(R Z4351 u112 112),Z178,Z178⟩,⟨(R u87 Z1072 87),Z5270,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1866,(R (R Z6950 u30 30) u94 94),Z1866,Z1866⟩,Z2942⟩,⟨⟨Z341,(R Z4758 u78 78),Z341,Z341⟩,⟨(R u20 Z1218 20),Z5711,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u40 Z2067 40),(R Z7316 u16 16),(R u40 Z2067 40),(R u40 Z2067 40)⟩,(R u126 Z3294 126)⟩,⟨⟨Z512,(R (R Z4916 u78 78) u112 112),Z512,Z512⟩,⟨(R u91 Z1397 91),Z6180,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u109 Z2317 109),(R (R Z7482 u52 52) u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3615⟩,⟨⟨(R Z748 u16 16),(R Z5094 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R (R Z6586 u30 30) u94 94),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u113 Z2557 113),(R (R Z7762 u52 52) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5148 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1671,(R (R (R Z6770 u16 16) u30 30) u94 94),Z1671,Z1671⟩,⟨(R u49 Z2682 49),(R (R Z7845 u52 52) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4556,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1127,Z5454,Z1127,Z1127⟩,⟨(R u109 Z1930 109),(R (R Z7073 u30 30) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u107 Z3042 107)⟩,⟨⟨Z382,(R Z4808 u112 112),Z382,Z382⟩,⟨(R u91 Z1293 91),Z5761,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2205,(R (R (R Z7362 u16 16) u30 30) u94 94),Z2205,Z2205⟩,Z3390⟩,⟨⟨(R Z588 u16 16),Z4981,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u91 Z1442 91),(R (R Z6314 u30 30) u94 94),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7588 u30 30) u94 94),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4156 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z932 u84 84),(R (R Z5173 u78 78) u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1755,(R (R Z6830 u30 30) u94 94),Z1755,Z1755⟩,(R u126 Z2768 126)⟩,⟨⟨Z273,Z4626,Z273,Z273⟩,⟨(R u87 Z1179 87),(R Z5494 u112 112),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z1991 u104 104),Z7225,(R Z1991 u104 104),(R Z1991 u104 104)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u65 Z434 65),Z4859,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1329 u30 30),(R Z5810 u112 112),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u107 Z2235 107),(R (R Z7394 u16 16) u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3467⟩,⟨⟨Z610,Z5015,Z610,Z610⟩,⟨Z1509,(R (R Z6414 u30 30) u94 94),Z1509,Z1509⟩,⟨(R u113 Z2509 113),(R Z7651 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4231,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1001 20),Z5241,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u43 Z1789 43),(R (R Z6908 u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u87 Z2832 87)⟩,⟨⟨(R Z321 u23 23),Z4738,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1196 87),Z5624,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u40 Z2054 40),(R Z7295 u16 16),(R u40 Z2054 40),(R u40 Z2054 40)⟩,Z3211⟩,⟨⟨Z489,(R Z4889 u112 112),Z489,Z489⟩,⟨(R Z1356 u94 94),(R Z6012 u52 52),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2270 107),Z7449,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3559⟩,⟨⟨(R u109 Z663 109),(R Z5060 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u87 Z1600 87),(R (R Z6536 u30 30) u94 94),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2529 49),(R (R Z7697 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3882⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4430,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u87 Z1083 87),(R Z5280 u112 112),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1878,(R (R Z6973 u30 30) u94 94),Z1878,Z1878⟩,(R u60 Z2962 60)⟩,⟨⟨(R u87 Z345 87),(R Z4762 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1229 87),Z5719,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3322⟩,⟨⟨(R u43 Z525 43),Z4926,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u91 Z1409 91),Z6204,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2322 109),(R Z7511 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3619⟩,⟨⟨Z758,(R Z5101 u78 78),Z758,Z758⟩,⟨Z1625,(R (R Z6594 u30 30) u94 94),Z1625,Z1625⟩,⟨(R u49 Z2588 49),(R (R Z7774 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4024⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33485 ok33485)
