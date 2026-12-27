import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s31240 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375485) (lf 90117) (lf 90117)) (node (lf 10920724715757726105608) (lf 8855256894083166552088) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 99135754527527676485877768) (lf 90169080578056) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175145191) (lf 7231925407792333471780) (lf 16175145191) (lf 16175145191))) (node (node (lf 110511187370117) (lf 954852741804097566) (lf 110511187370117) (lf 110511187370117)) (node (lf 102816619585683) (lf 7600959365160463040542) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535523156041) (lf 11945787404) (lf 44535523156041) (lf 44535523156041)) (node (lf 1974385) (lf 8707709972986590625834) (lf 1974385) (lf 1974385))) (node (node (lf 3691192343) (lf 1080969474624847936) (lf 3691192343) (lf 3691192343)) (node (lf 12953526441) (lf 7822347323339725979692) (lf 12953526441) (lf 12953526441)) (node (lf 1777815) (lf 846766893925957652) (lf 1777815) (lf 1777815)) (node (lf 1711434936395595836) (lf 7674701316454277955634) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 105014166282391) (lf 954863186225037366) (lf 105014166282391) (lf 105014166282391)) (node (lf 1581121) (lf 8855355999663247949896) (lf 1581121) (lf 1581121)) (node (lf 141302345441441) (lf 1098969579281874982) (lf 141302345441441) (lf 141302345441441)) (lf 3391803))) (node (node (node (lf 1597587) (lf 100066498052150) (lf 1597587) (lf 1597587)) (node (lf 10994520700901422022666) (lf 7822320290746845429784) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8560226109437932765320) (lf 134149546344456) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 9002857874867945439268) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 864785690750451747) (lf 11476787339) (lf 11476787339)) (node (lf 7852154917) (lf 7084324435803647606824) (lf 7852154917) (lf 7852154917)) (node (lf 114912858284177) (lf 855785088431357964) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419314385) (lf 127555295051826) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10330573011789929414664) (lf 1008922871206674499) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001394393267) (lf 7600959378354602573878) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101272265) (lf 12616957972) (lf 15101272265) (lf 15101272265)) (node (lf 17248952545) (lf 8707718987882426777656) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805780625) (lf 918844284810657864) (lf 10805780625) (lf 10805780625)) (node (lf 141300197695649) (lf 8855446078252865290324) (lf 141300197695649) (lf 141300197695649)) (node (lf 1990887) (lf 882803394237464626) (lf 1990887) (lf 1990887)) (lf 3375433))) (node (node (node (lf 107763146489989) (lf 878288798956634136) (lf 107763146489989) (lf 107763146489989)) (node (lf 59926403964941) (lf 7822176178857304195102) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162573) (lf 10737582092) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315497005) (lf 101166210285606) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731956871) (lf 927848737836482614) (lf 9731956871) (lf 9731956871)) (node (lf 93694038668630720082395158) (lf 7600896320263237877800) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8855446076609906966672) (lf 9529622542) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16443662549) (lf 127555966140476) (lf 16443662549) (lf 16443662549))) (node (node (lf 1269787) (lf 1080947483117223960) (lf 1269787) (lf 1269787)) (node (lf 4362575917) (lf 8855301948771138011194) (lf 4362575917) (lf 4362575917)) (node (lf 1810587) (lf 855785088431357972) (lf 1810587) (lf 1810587)) (node (lf 3195149) (lf 9002947960054632546364) (lf 3195149) (lf 3195149))) (node (node (lf 3020234789) (lf 6346391613663047041048) (lf 3020234789) (lf 3020234789)) (node (lf 97926681115941660810297348) (lf 14161510460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 140750106132540) (lf 7315693637) (lf 7315693637)) (lf 3359067))) (node (node (node (lf 40133852209159) (lf 1008913529116033048) (lf 40133852209159) (lf 40133852209159)) (node (lf 11476983951) (lf 8264961087021922041886) (lf 11476983951) (lf 11476983951)) (node (lf 100948774286038799349235726) (lf 11006148620) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856897103) (lf 107763548586026) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 114909770817673) (lf 954865381221621818) (lf 114909770817673) (lf 114909770817673)) (node (lf 3825655849) (lf 7527091331768779194412) (lf 3825655849) (lf 3825655849)) (node (lf 134704738771141) (lf 91270202834964) (lf 134704738771141) (lf 134704738771141)) (node (lf 140753864818904) (lf 130857453863016) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 14832607393) (lf 900812294115098664) (lf 14832607393) (lf 14832607393)) (node (lf 12953575611) (lf 7822320312737077985344) (lf 12953575611) (lf 12953575611)) (node (lf 15101305037) (lf 1099005860212703252) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 1153055658985029712) (lf 3162407) (lf 3162407))) (node (node (lf 127005875314855) (lf 8264898033328603856920) (lf 127005875314855) (lf 127005875314855)) (node (lf 6912860231) (lf 9126903816) (lf 6912860231) (lf 6912860231)) (node (lf 7047274535) (lf 7674593222366639472676) (lf 7047274535) (lf 7047274535)) (lf 3342697)))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 1138821) (lf 1138821)) (node (lf 101716168335497) (lf 7600896311467144855576) (lf 101716168335497) (lf 101716168335497)) (node (lf 110514274869385) (lf 91268592222216) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145189) (lf 9002812838871671652388) (lf 16175145189) (lf 16175145189))) (node (node (lf 110512261177481) (lf 1080953531370700830) (lf 110512261177481) (lf 110512261177481)) (node (lf 1089973376620322978) (lf 7600977379558972555294) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 62127843434569) (lf 13959299084) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695761) (lf 8707800044979138199594) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268893319) (lf 954873085252239432) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 8855446056262632734764) (lf 1531963) (lf 1531963)) (node (lf 118761350283414) (lf 1071946878649925652) (lf 118761350283414) (lf 118761350283414)) (node (lf 1711431637323710524) (lf 1153035865762168882) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 720663361889681550) (lf 900822189719748666) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 175926223028284) (lf 8265096218100487585864) (lf 175926223028284) (lf 175926223028284)) (node (lf 1153045214430691488) (lf 12349341752) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3375425))) (node (node (node (lf 1409359877) (lf 105564056191040) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 8265060162915189489688) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 9002812823478508863496) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 8560226089090658467876) (lf 16846282987) (lf 16846282987))) (node (node (lf 909820593553129611) (lf 918841537910636588) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 7852236857) (lf 7822194198753371848744) (lf 7852236857) (lf 7852236857)) (node (lf 132505178579145) (lf 1044938474622779404) (lf 132505178579145) (lf 132505178579145)) (node (lf 1153054011731804368) (lf 17181327410) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 88520954929289) (lf 1080987068958376032) (lf 88520954929289) (lf 88520954929289)) (node (lf 7010609527555859234970) (lf 8265060179407863906358) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14564270233) (lf 15838576660) (lf 14564270233) (lf 14564270233)) (node (lf 17248821441) (lf 1153035866164822072) (lf 17248821441) (lf 17248821441))) (node (node (lf 15100813457) (lf 1080973871396290632) (lf 15100813457) (lf 15100813457)) (node (lf 1153027620231119008) (lf 116010422517772) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925315) (lf 1098976176351641650) (lf 1925315) (lf 1925315)) (lf 3375437))) (node (node (node (lf 2617368583) (lf 878296495538143256) (lf 2617368583) (lf 2617368583)) (node (lf 59927477723149) (lf 6862963501421172195358) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912724082885) (lf 97859890479116) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057823949) (lf 129753513033766) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13892722831) (lf 1080963977066709046) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 7527136365566029725736) (lf 101717107957927) (lf 101717107957927)) (node (lf 942163) (lf 103363622961166) (lf 942163) (lf 942163)) (node (lf 7986798647) (lf 17181409340) (lf 7986798647) (lf 7986798647))) (node (node (lf 3959644179) (lf 837756401773658142) (lf 3959644179) (lf 3959644179)) (node (lf 106115557187757) (lf 8265042167208377647162) (lf 106115557187757) (lf 106115557187757)) (node (lf 2056395) (lf 1098979471933243412) (lf 2056395) (lf 2056395)) (node (lf 3408153) (lf 1153051259596275772) (lf 3408153) (lf 3408153))) (node (node (lf 774711505958748292) (lf 7379409281792660979736) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 112713432342661) (lf 16376291444) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 1062957274937262148) (lf 6778560549) (lf 6778560549)) (lf 3408225))) (node (node (node (lf 40134926082057) (lf 774708756708950046) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040419471) (lf 7527109338470707314718) (lf 16040419471) (lf 16040419471)) (node (lf 131405666967755) (lf 882795691481792524) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194343) (lf 130853293113386) (lf 16175194343) (lf 16175194343))) (node (node (lf 114359947894926) (lf 1080966176089964602) (lf 114359947894926) (lf 114359947894926)) (node (lf 31339772715033) (lf 7084387488397454164012) (lf 31339772715033) (lf 31339772715033)) (node (lf 1098997070630109380) (lf 101165807632404) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140753059381432) (lf 134156257230956) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 120958896832666) (lf 837764098355052588) (lf 120958896832666) (lf 120958896832666)) (node (lf 1581247) (lf 7822338327135587500096) (lf 1581247) (lf 1581247)) (node (lf 1810637) (lf 11007164452) (lf 1810637) (lf 1810637)) (node (lf 3326247) (lf 1153055660864077932) (lf 3326247) (lf 3326247))) (node (node (lf 127005875298439) (lf 7379472332187444281368) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503843527) (lf 87970057191432) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 8707628904894762926116) (lf 15638257831) (lf 15638257831)) (lf 3162479)))) (node (node (node (node (lf 1138823) (lf 107214866432035) (lf 1138823) (lf 1138823)) (node (lf 128105521160357) (lf 7379562404179991855128) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035269) (lf 97865662087176) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145161) (lf 8707691955289546227748) (lf 16175145161) (lf 16175145161))) (node (node (lf 7379454313395251101828) (lf 819747502097350696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4094107699) (lf 7822347315643144585246) (lf 4094107699) (lf 4094107699)) (node (lf 62128917192781) (lf 16375513100) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662138960) (lf 9003074050948594499626) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10671546503) (lf 954875282128011340) (lf 10671546503) (lf 10671546503)) (node (lf 94902964506261946789871642) (lf 7822257256844736544822) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 5973385241) (lf 936839987327189012) (lf 5973385241) (lf 5973385241)) (node (lf 17181917422) (lf 1153055656971763762) (lf 17181917422) (lf 17181917422))) (node (node (lf 855771350710796430) (lf 1008908580776837178) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115691421857) (lf 8265069198701746569292) (lf 106115691421857) (lf 106115691421857)) (node (lf 876647) (lf 13959954512) (lf 876647) (lf 876647)) (lf 3506497))) (node (node (node (lf 2483134469) (lf 113262785069134) (lf 2483134469) (lf 2483134469)) (node (lf 15771984011) (lf 8265096191712208519192) (lf 15771984011) (lf 15771984011)) (node (lf 13758980235) (lf 7231970428395444469768) (lf 13758980235) (lf 13758980235)) (node (lf 15772246187) (lf 1153049058962374692) (lf 15772246187) (lf 15772246187))) (node (node (lf 1207006484530044938) (lf 1008900885470511148) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 4093943829) (lf 7084369471799921393704) (lf 4093943829) (lf 4093943829)) (node (lf 132505178579089) (lf 140750642249740) (lf 132505178579089) (lf 132505178579089)) (node (lf 16443662515) (lf 127555697705016) (lf 16443662515) (lf 16443662515))) (node (node (lf 119309428072601) (lf 819738704729260056) (lf 119309428072601) (lf 119309428072601)) (node (lf 9224218816401005428890) (lf 8265096208204882935862) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 761883) (lf 828760191729549332) (lf 761883) (lf 761883)) (node (lf 3252619) (lf 1153055657374416952) (lf 3252619) (lf 3252619))) (node (node (lf 303139) (lf 1080976070419546188) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 116012436029460) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 936849888300892216) (lf 1597603) (lf 1597603)) (lf 3408207))) (node (node (node (lf 13355786375) (lf 878304192119652376) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884139) (lf 7600833264370896437278) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306960662733) (lf 114354578161676) (lf 130306960662733) (lf 130306960662733)) (node (lf 1080994218402152652) (lf 1153029267886997542) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10671480967) (lf 864793387533336634) (lf 10671480967) (lf 10671480967)) (node (lf 105015642841239) (lf 7822338313941447966760) (lf 105015642841239) (lf 105015642841239)) (node (lf 1990867) (lf 129751902421006) (lf 1990867) (lf 1990867)) (node (lf 17248985273) (lf 134153572876356) (lf 17248985273) (lf 17248985273))) (node (node (lf 1269899) (lf 927828394321231902) (lf 1269899) (lf 1269899)) (node (lf 105565801365676) (lf 8855355991966666555450) (lf 105565801365676) (lf 105565801365676)) (node (lf 1810525) (lf 1098981670956531732) (lf 1810525) (lf 1810525)) (node (lf 3408159) (lf 8707800059272789360708) (lf 3408159) (lf 3408159))) (node (node (lf 1026915284114751620) (lf 8264852997332330070040) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747289221) (lf 1062965522482430002) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 1098992669026058320) (lf 15638241445) (lf 15638241445)) (lf 3514795))) (node (node (node (lf 110510650499207) (lf 878304192522305566) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040583311) (lf 8855274911780210950174) (lf 16040583311) (lf 16040583311)) (node (lf 131405532717199) (lf 11140382732) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974511) (lf 6936777505910978658346) (lf 1974511) (lf 1974511))) (node (node (lf 945853788618670227) (lf 918839888039215168) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35737953443865) (lf 7527136367765052981292) (lf 35737953443865) (lf 35737953443865)) (node (lf 729111) (lf 127554087092244) (lf 729111) (lf 729111)) (node (lf 1007675) (lf 6936804531906789441586) (lf 1007675) (lf 1007675))) (node (node (lf 34636696870927) (lf 927836090902626348) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325111) (lf 8265069192104676802624) (lf 12819325111) (lf 12819325111)) (node (lf 1843297) (lf 936838893184614436) (lf 1843297) (lf 1843297)) (lf 3244331)) (node (node (lf 22542605918217) (lf 8264916047727113371672) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 828737101985120264) (lf 1646665) (lf 1646665)) (node (lf 1071984270166769830) (lf 107763145932836) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 107212988088350) (lf 1204363) (lf 1204363)) (node (lf 1044928033423917192) (lf 8265006119719660945432) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595131529) (lf 114358336749576) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855486620552901755048) (lf 7010609514903689986084) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1138699) (lf 954870334661230632) (lf 1138699) (lf 1138699)) (node (lf 4094058533) (lf 8855392005370522796062) (lf 4094058533) (lf 4094058533)) (node (lf 132505178595533) (lf 1062947375842476044) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192107217) (lf 103366038880306) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1253401) (lf 954876383787122766) (lf 1253401) (lf 1253401)) (node (lf 105016045559987) (lf 7600923349557583544374) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101272277) (lf 1062942977795899412) (lf 15101272277) (lf 15101272277)) (node (lf 16779165886) (lf 8707709980683172020280) (lf 16779165886) (lf 16779165886))) (node (node (lf 15100813471) (lf 927847086018904128) (lf 15100813471) (lf 15100813471)) (node (lf 141300197744801) (lf 8855446073854818779212) (lf 141300197744801) (lf 141300197744801)) (node (lf 1990885) (lf 16375873652) (lf 1990885) (lf 1990885)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 123158389719136) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 6715371534432717832222) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 1153024867827154952) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 1153055656032239652) (lf 7584194661) (lf 7584194661))) (node (node (lf 43432789794827) (lf 878304194132918326) (lf 43432789794827) (lf 43432789794827)) (node (lf 11363716799950966112292) (lf 8855256902879259574312) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 132506252353681) (lf 1099005860212703244) (lf 132506252353681) (lf 132506252353681)) (node (lf 7852679253) (lf 17181376568) (lf 7852679253) (lf 7852679253))) (node (node (lf 972878685320454294) (lf 918817896531591192) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 35738222026797) (lf 7527136375461634375738) (lf 35738222026797) (lf 35738222026797)) (node (lf 104576584825608356753915930) (lf 1062947375842476052) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178761) (lf 7674728343549600366652) (lf 3178761) (lf 3178761))) (node (node (lf 1368227) (lf 1008922874427998292) (lf 1368227) (lf 1368227)) (node (lf 55531042054213) (lf 950360687451242532) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852597349) (lf 855787294031331388) (lf 7852597349) (lf 7852597349)) (lf 3391829))) (node (node (node (lf 11208417415) (lf 918841536568459288) (lf 11208417415) (lf 11208417415)) (node (lf 129754989961386) (lf 7379517371482252951582) (lf 129754989961386) (lf 129754989961386)) (node (lf 1062970472298815690) (lf 1310732) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1067481769849749676) (lf 1153049059096592422) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7600770206283894702214) (lf 918841538850160698) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 855785096552431766) (lf 8855446054063609479208) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 102762974726248130400632900) (lf 7674674275065304383502) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248887001) (lf 130855843250256) (lf 17248887001) (lf 17248887001))) (node (node (lf 12550660251) (lf 774711504548495400) (lf 12550660251) (lf 12550660251)) (node (lf 35738356211743) (lf 8855392020763685584954) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241820749) (lf 1044949469739221012) (lf 6241820749) (lf 6241820749)) (node (lf 3178789) (lf 9003056057440805912656) (lf 3178789) (lf 3178789))) (node (node (lf 12282306727) (lf 6862945483724127797272) (lf 12282306727) (lf 12282306727)) (node (lf 8412670170696942895236) (lf 1098994320709419076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 1099008062188847212) (lf 16443547845) (lf 16443547845)) (lf 3178857))) (node (node (node (lf 84122371432581) (lf 900827138461597726) (lf 84122371432581) (lf 84122371432581)) (node (lf 130854635782286) (lf 7822284265248361283614) (lf 130854635782286) (lf 130854635782286)) (node (lf 1071971074416656526) (lf 846770192460890124) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040911055) (lf 7674674290458467172394) (lf 16040911055) (lf 16040911055))) (node (node (lf 5704458261) (lf 954868685058244672) (lf 5704458261) (lf 5704458261)) (node (lf 101717107875993) (lf 8855301941074556616748) (lf 101717107875993) (lf 101717107875993)) (node (lf 974871) (lf 765702099425329172) (lf 974871) (lf 974871)) (node (lf 16846315707) (lf 1153022671622438962) (lf 16846315707) (lf 16846315707))) (node (node (lf 86441664369572064459407374) (lf 837769595913191478) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292319) (lf 8855446067257749012544) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 11141382182) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424565)) (node (node (lf 31338833158153) (lf 7379517368183718068248) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259970569) (lf 855771899257929736) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 134151425392676) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3277175))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (node (lf 101716168335525) (lf 7084387477402337886232) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485861384) (lf 6567779555349635563528) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257865) (lf 7674647265562168016932) (lf 15638257865) (lf 15638257865))) (node (node (lf 110512261111941) (lf 954870333990141982) (lf 110512261111941) (lf 110512261111941)) (node (lf 133603213631667) (lf 7822320294045380313118) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750412365) (lf 12348489740) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946281) (lf 1153024870108856362) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691241495) (lf 1080971125838446656) (lf 3691241495) (lf 3691241495)) (node (lf 12953526425) (lf 8265069181109560524844) (lf 12953526425) (lf 12953526425)) (node (lf 1728711) (lf 882795691481792532) (lf 1728711) (lf 1728711)) (node (lf 1711434936395464764) (lf 1153025970157371442) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 105014166282383) (lf 1008906381753581622) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356260921) (lf 7822347338732888768584) (lf 35738356260921) (lf 35738356260921)) (node (lf 141302345375905) (lf 11409817642) (lf 141302345375905) (lf 141302345375905)) (lf 3506491))) (node (node (node (lf 7158066364012550996100) (lf 107214598701110) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736873683535806474) (lf 8265042148516679974936) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262138234951729288) (lf 17180983304) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 1153024869706203172) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624270987) (lf 864785697394393132) (lf 13624270987) (lf 13624270987)) (node (lf 7852154901) (lf 7379472340983537303592) (lf 7852154901) (lf 7852154901)) (node (lf 132506252353743) (lf 1098979471933243404) (lf 132506252353743) (lf 132506252353743)) (node (lf 9445818464107210014928) (lf 129754318340146) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10330573028832560988180) (lf 1008922877850550356) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 103916399583387) (lf 8265042165009354391606) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843417) (lf 13153894420) (lf 1843417) (lf 1843417)) (node (lf 17248952513) (lf 7674728341350577111096) (lf 17248952513) (lf 17248952513))) (node (node (lf 12953329817) (lf 927851484065415240) (lf 12953329817) (lf 12953329817)) (node (lf 1153027620231151800) (lf 14161084424) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 936846589766008882) (lf 1892547) (lf 1892547)) (lf 3424585))) (node (node (node (lf 1105927) (lf 774702701744513048) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 8264898036627138740254) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551661581) (lf 90162369560588) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 103365233573926) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 113809185431687) (lf 954870335600754742) (lf 113809185431687) (lf 113809185431687)) (node (lf 93696104730989123407855654) (lf 7822257249148155150376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8855446076609906933904) (lf 10738581518) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16443547861) (lf 129754989428796) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080595987) (lf 756691608480841758) (lf 2080595987) (lf 2080595987)) (node (lf 532541) (lf 7527172404258653405242) (lf 532541) (lf 532541)) (node (lf 1728715) (lf 936849882931986452) (lf 1728715) (lf 1728715)) (node (lf 3244301) (lf 1153035866433257532) (lf 3244301) (lf 3244301))) (node (node (lf 88255274378863047984037892) (lf 6715326495137909162008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943859833552900) (lf 14161576004) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 1044939577892864062) (lf 7315693605) (lf 7315693605)) (lf 3391835))) (node (node (node (lf 40134925950983) (lf 1080953530968047640) (lf 40134925950983) (lf 40134925950983)) (node (lf 16040419495) (lf 8855256897381701435422) (lf 16040419495) (lf 16040419495)) (node (lf 100949364644900102929465358) (lf 801730896981164044) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1648379043718709350) (lf 114360618450986) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 87970662170760) (lf 954870335869190202) (lf 87970662170760) (lf 87970662170760)) (node (lf 3825655833) (lf 7822239236948668891180) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834406084) (lf 93469226123284) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140753864818872) (lf 134155988795496) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 12617777306) (lf 954855489643642920) (lf 12617777306) (lf 12617777306)) (node (lf 12953575607) (lf 8265042170506912530496) (lf 12953575607) (lf 12953575607)) (node (lf 1843421) (lf 1099008059235991572) (lf 1843421) (lf 1843421)) (node (lf 3211559) (lf 1153051262549065832) (lf 3211559) (lf 3211559))) (node (node (lf 12282290311) (lf 6715389545532692463640) (lf 12282290311) (lf 12282290311)) (node (lf 13893181639) (lf 801715503818178568) (lf 13893181639) (lf 13893181639)) (node (lf 7449927719) (lf 93469494558756) (lf 7449927719) (lf 7449927719)) (lf 3178861)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 128105521160359) (lf 7822257240352062128152) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035271) (lf 1153012773199069192) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241481) (lf 1153019372147982372) (lf 15638241481) (lf 15638241481))) (node (node (lf 110512261243017) (lf 1080971123556745246) (lf 110512261243017) (lf 110512261243017)) (node (lf 1089971177395601554) (lf 7822338308443889827870) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62128917192783) (lf 15570108428) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992464) (lf 1153035865225297962) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12282175639) (lf 1008916280780783688) (lf 12282175639) (lf 12282175639)) (node (lf 34638710399019) (lf 7084387493895012302902) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777753) (lf 1098968476816801812) (lf 1777753) (lf 1777753)) (node (lf 17249034479) (lf 9003056040948131495986) (lf 17249034479) (lf 17249034479))) (node (node (lf 855771900802187414) (lf 918836588229263418) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 175926223028280) (lf 8855392028460266979400) (lf 175926223028280) (lf 175926223028280)) (node (lf 1153045214430625952) (lf 12617777212) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3408193))) (node (node (node (lf 2483101701) (lf 107215269789760) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431499) (lf 8855355973274968883224) (lf 102815948431499) (lf 102815948431499)) (node (lf 5302231115) (lf 6936804508817045258248) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 8707800041680603316260) (lf 16040943819) (lf 16040943819))) (node (node (lf 1206988890263601156) (lf 927848737165393964) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3825508373) (lf 8264916056523206393896) (lf 3825508373) (lf 3825508373)) (node (lf 114912724066449) (lf 1062952873400696844) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153054011597586640) (lf 103366441533496) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 101715631349911) (lf 711652313672171544) (lf 101715631349911) (lf 101715631349911)) (node (lf 9224227824150620029098) (lf 8855355989767643299894) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777817) (lf 15972810772) (lf 1777817) (lf 1777817)) (node (lf 3187075) (lf 9003074058645175894072) (lf 3187075) (lf 3187075))) (node (node (lf 15101075617) (lf 927853683088670796) (lf 15101075617) (lf 15101075617)) (node (lf 1597507) (lf 134154579509260) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 140749435043890) (lf 1925283) (lf 1925283)) (lf 3391821))) (node (node (node (lf 9597689991) (lf 878301993096364056) (lf 9597689991) (lf 9597689991)) (node (lf 11068532865973856059428) (lf 7084324430306089467934) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130306155323595) (lf 101158828015628) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057823917) (lf 134151559610406) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671480971) (lf 1080971125167358006) (lf 10671480971) (lf 10671480971)) (node (lf 101717107957911) (lf 7822284270745919422504) (lf 101717107957911) (lf 101717107957911)) (node (lf 679955) (lf 107761669537806) (lf 679955) (lf 679955)) (node (lf 1684411689229664310) (lf 114362363281476) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 3959644171) (lf 864777999537930270) (lf 3959644171) (lf 3959644171)) (node (lf 12953559227) (lf 8855337977568157040698) (lf 12953559227) (lf 12953559227)) (node (lf 1663131) (lf 140749836845076) (lf 1663131) (lf 1663131)) (node (lf 3424537) (lf 1153055657642852412) (lf 3424537) (lf 3424537))) (node (node (lf 1026915284316102818) (lf 7526983234382605828120) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 125908377215173) (lf 2097363) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 1098986071956291652) (lf 15906709733) (lf 15906709733)) (lf 3440993))) (node (node (node (lf 9740205152082650513412) (lf 819744752982736926) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12819161231) (lf 7600896314765679738910) (lf 12819161231) (lf 12819161231)) (node (lf 114912858267791) (lf 936838887815544844) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192058063) (lf 134151828045866) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 114359947894920) (lf 1080971125435793466) (lf 114359947894920) (lf 114359947894920)) (node (lf 4362543145) (lf 7822257251347178405932) (lf 4362543145) (lf 4362543145)) (node (lf 1098999269653364932) (lf 103364830920724) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056315) (lf 17181802604) (lf 2056315) (lf 2056315))) (node (node (lf 14765490330) (lf 864785696119324716) (lf 14765490330) (lf 14765490330)) (node (lf 12953575583) (lf 8265060184905422045248) (lf 12953575583) (lf 12953575583)) (node (lf 794719) (lf 801730904363253796) (lf 794719) (lf 794719)) (lf 3424553)) (node (node (lf 8486322021408760414342) (lf 7527046284777389129752) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893165191) (lf 738665108095533064) (lf 13893165191) (lf 13893165191)) (node (lf 16040911047) (lf 97867541135396) (lf 16040911047) (lf 16040911047)) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 89620399390744) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 7527136356769936703512) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 101164197019656) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145129) (lf 8781478931584518651940) (lf 16175145129) (lf 16175145129))) (node (node (lf 7379454317793297612932) (lf 837761900606865448) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3825623077) (lf 8265069173412979130398) (lf 3825623077) (lf 3825623077)) (node (lf 62128917192777) (lf 2097164) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792527921232) (lf 1153051258388316202) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 12282224791) (lf 954875284275494988) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124558541550665770) (lf 8264979114614571089974) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288969) (lf 11408850964) (lf 6510288969) (lf 6510288969)) (node (lf 17181917374) (lf 7010609525898806263864) (lf 17181917374) (lf 17181917374))) (node (node (lf 10805829785) (lf 1080966174814896186) (lf 10805829785) (lf 10805829785)) (node (lf 141300197744829) (lf 8855365009061525962828) (lf 141300197744829) (lf 141300197744829)) (node (lf 106994141370981130044981282) (lf 15570567272) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522881))) (node (node (node (lf 4630618117) (lf 116559172468820) (lf 4630618117) (lf 4630618117)) (node (lf 8633913990596238000266) (lf 8855392002071987912728) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15772278987) (lf 7674692286165279014920) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 9003074047650059616292) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887797121270128132100) (lf 1008913530458210348) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7852236837) (lf 7527091329569755938856) (lf 7852236837) (lf 7852236837)) (node (lf 132506252353737) (lf 1062963868517138444) (lf 132506252353737) (lf 132506252353737)) (node (lf 16846315699) (lf 129754720993336) (lf 16846315699) (lf 16846315699))) (node (node (lf 119309428007049) (lf 837753103238774808) (lf 119309428007049) (lf 119309428007049)) (node (lf 9224227823600260169882) (lf 8855392018564662329398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007691) (lf 846774590507466772) (lf 1007691) (lf 1007691)) (node (lf 3293443) (lf 7674701321951836094524) (lf 3293443) (lf 3293443))) (node (node (lf 319523) (lf 954876380364570702) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 129756532932628) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1062950677867495480) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457359))) (node (node (node (lf 10134610055) (lf 864780748853870616) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884133) (lf 7822194193255813709854) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 127550328307724) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218402152620) (lf 8560226090190170095654) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 113810124955783) (lf 878307492936286266) (lf 113810124955783) (lf 113810124955783)) (node (lf 855785096552530086) (lf 7822347321140702724136) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1728659) (lf 134149948997646) (lf 1728659) (lf 1728659)) (node (lf 16443580633) (lf 17181474884) (lf 16443580633) (lf 16443580633))) (node (node (lf 1532059) (lf 954849992085504030) (lf 1532059) (lf 1532059)) (node (lf 1564735) (lf 7822347331036307374138) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 140750105313300) (lf 6510321749) (lf 6510321749)) (node (lf 3473695) (lf 9002947964452679057476) (lf 3473695) (lf 3473695))) (node (node (lf 1368103) (lf 8855148807692109463576) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 140750105501756) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 140751448309840) (lf 16443613413) (lf 16443613413)) (lf 3539297))) (node (node (node (lf 92919001325703) (lf 864780749256523806) (lf 92919001325703) (lf 92919001325703)) (node (lf 104465014505614) (lf 7379562407478526738462) (lf 104465014505614) (lf 104465014505614)) (node (lf 131405532684431) (lf 801731996492808204) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 8707664936990316838954) (lf 16175194319) (lf 16175194319))) (node (node (lf 46730922074131) (lf 918841539252813888) (lf 46730922074131) (lf 46730922074131)) (node (lf 106115288719529) (lf 7600923344060025405484) (lf 106115288719529) (lf 106115288719529)) (node (lf 680007) (lf 129753110380564) (lf 680007) (lf 680007)) (node (lf 2056435) (lf 7674674294856513683506) (lf 2056435) (lf 2056435))) (node (node (lf 10551960965571011592206) (lf 954857688666898476) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819325087) (lf 8855365002464456196160) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738600517712) (lf 1062939682751217700) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326251)) (node (node (lf 57727112241189) (lf 8855211858086892765208) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 1098953083653881864) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 114360215797796) (lf 1908841) (lf 1908841)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 94567664025635) (lf 1335435) (lf 1335435)) (node (lf 1044936279962468488) (lf 8855301930079440338968) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107668971721) (lf 127552476479496) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449976939) (lf 7674692301558441803812) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 1080971124227833896) (lf 1006739467) (lf 1006739467)) (node (lf 4094058517) (lf 8855446048566051340318) (lf 4094058517) (lf 4094058517)) (node (lf 114912858316945) (lf 1098976173398310924) (lf 114912858316945) (lf 114912858316945)) (node (lf 141303419347177) (lf 104465550524466) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13745439023113) (lf 1008919579315667022) (lf 13745439023113) (lf 13745439023113)) (node (lf 105016045559979) (lf 7822284278442500816950) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564368585) (lf 1098971775351734292) (lf 14564368585) (lf 14564368585)) (node (lf 2105585) (lf 9002857885863061717048) (lf 2105585) (lf 2105585))) (node (node (lf 88521357598865) (lf 954868683783176256) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115557171361) (lf 8265096221399022469198) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876163) (lf 2097312) (lf 1876163) (lf 1876163)) (lf 3227973))) (node (node (node (lf 11074084997) (lf 131952335257712) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964965) (lf 6862945487022662680606) (lf 59926403964965) (lf 59926403964965)) (node (lf 42336231399437) (lf 8560226073697495678984) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194637) (lf 93469628776486) (lf 7584194637) (lf 7584194637))) (node (node (lf 43432789794823) (lf 864791194952532022) (lf 43432789794823) (lf 43432789794823)) (node (lf 11363716799950966112276) (lf 7084387486198430908456) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 8855446076609906966728) (lf 140753058463756) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7852564565) (lf 104466221613116) (lf 7852564565) (lf 7852564565))) (node (node (lf 972878684850667656) (lf 927825095786348568) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575931) (lf 7600923351756606799930) (lf 4362575931) (lf 4362575931)) (node (lf 1810643) (lf 1098976173398310932) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 8560172059089269456956) (lf 3211529) (lf 3211529))) (node (node (lf 1400995) (lf 1080980468466057300) (lf 1400995) (lf 1400995)) (node (lf 55531042086981) (lf 950373881590972452) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258181) (lf 936852087324147772) (lf 7047258181) (lf 7047258181)) (lf 3424597))) (node (node (node (lf 13356032135) (lf 927848735823216664) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877763674276) (lf 7527091324072197799966) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097464516) (lf 114359947362316) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080994217999302828) (lf 97867943788586) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 88520417992841) (lf 927848738104918074) (lf 88520417992841) (lf 88520417992841)) (node (lf 855784546461073558) (lf 6863008545114027376684) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 102762089264516544363790356) (lf 1153022669206519822) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248886969) (lf 134154378182736) (lf 17248886969) (lf 17248886969))) (node (node (lf 12550627475) (lf 819747500822282280) (lf 12550627475) (lf 12550627475)) (node (lf 34638576148511) (lf 8855446063959214129210) (lf 34638576148511) (lf 34638576148511)) (node (lf 761941) (lf 1062963868517138452) (lf 761941) (lf 761941)) (node (lf 3227941) (lf 1153049061915164752) (lf 3227941) (lf 3227941))) (node (node (lf 11342766215) (lf 7084306412609045069848) (lf 11342766215) (lf 11342766215)) (node (lf 8412670172895966150788) (lf 1098994321514725456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 140753327358060) (lf 16443547813) (lf 16443547813)) (lf 3211625))) (node (node (node (lf 92918464454789) (lf 918823944785068062) (lf 92918464454789) (lf 92918464454789)) (node (lf 130854635749518) (lf 8265006123018195828766) (lf 130854635749518) (lf 130854635749518)) (node (lf 1071971074416623758) (lf 882798990016725004) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1958119) (lf 8707691958588081111082) (lf 1958119) (lf 1958119))) (node (node (lf 5704425477) (lf 954870336271843392) (lf 5704425477) (lf 5704425477)) (node (lf 12416639145) (lf 8265042159511796252716) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038938879508502) (lf 11006148628) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846250171) (lf 7010609522600271380530) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521357615247) (lf 864791193677463606) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564855) (lf 7600977402648716738632) (lf 1564855) (lf 1564855)) (node (lf 1585320401457315920) (lf 801732003874881574) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3506485)) (node (node (lf 57728185999397) (lf 7600878297068635340824) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 936836692550746120) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 17181212708) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3449251))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 7379535382582227583000) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614661) (lf 6789140484234552836104) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257833) (lf 8560090981101837107236) (lf 15638257833) (lf 15638257833))) (node (node (lf 92919001391241) (lf 1008895937332641822) (lf 92919001391241) (lf 92919001391241)) (node (lf 133602945163411) (lf 8265042151815214858270) (lf 133602945163411) (lf 133602945163411)) (node (lf 62127843434573) (lf 12616957964) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946257) (lf 8707746001783609655338) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268893331) (lf 918844288233209928) (lf 10268893331) (lf 10268893331)) (node (lf 12416524441) (lf 8265096202707324796972) (lf 12416524441) (lf 12416524441)) (node (lf 1728663) (lf 936838887815544852) (lf 1728663) (lf 1728663)) (node (lf 1711434935858593852) (lf 8707800049377184710706) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 87421577519247) (lf 1080963975791640630) (lf 87421577519247) (lf 87421577519247)) (node (lf 1441187619047702584) (lf 8265069196502723313736) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214430691536) (lf 1062942981286101034) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3522875))) (node (node (node (lf 1089541) (lf 102265521307706) (lf 1089541) (lf 1089541)) (node (lf 12550774955) (lf 8855337958876459368472) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443769480) (lf 6789203534629336137736) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 7674728330355460833316) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476885643) (lf 864785690951942188) (lf 11476885643) (lf 11476885643)) (node (lf 4094107685) (lf 7527046293573482151976) (lf 4094107685) (lf 4094107685)) (node (lf 132505178595473) (lf 140749836845068) (lf 132505178595473) (lf 132505178595473)) (node (lf 1153054011731837160) (lf 130853829984306) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10330573028832560988168) (lf 1080980471888609364) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 138001394393259) (lf 8855337975369133785142) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101272217) (lf 13959299092) (lf 15101272217) (lf 15101272217)) (node (lf 17248952545) (lf 1153029269094957112) (lf 17248952545) (lf 17248952545))) (node (node (lf 15100813465) (lf 954873081829687368) (lf 15100813465) (lf 15100813465)) (node (lf 9445602264933595545760) (lf 14160134156) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892515) (lf 1044932980823097394) (lf 1892515) (lf 1892515)) (lf 3457353))) (node (node (node (lf 1006706695) (lf 774708756306296856) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723173) (lf 8855193846986918133790) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939109294114947140) (lf 91262015406092) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873069) (lf 114360350015526) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671497359) (lf 1008906383028650038) (lf 10671497359) (lf 10671497359)) (node (lf 93696104730989123407855638) (lf 8264979106917989695528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8855446076609772716176) (lf 90169483231246) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 134706416615636) (lf 130854501072956) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 2080595979) (lf 774706006990356510) (lf 2080595979) (lf 2080595979)) (node (lf 4362575917) (lf 7600959380553625829434) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 1062950674377408532) (lf 2056403) (lf 2056403)) (node (lf 3293453) (lf 9003056046445689634876) (lf 3293453) (lf 3293453))) (node (node (lf 95119098552453) (lf 6862900447727854010392) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747322053) (lf 15570985064) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 1071961175657136190) (lf 7852564549) (lf 7852564549)) (lf 3318163))) (node (node (node (lf 40133852209157) (lf 1080971123154092056) (lf 40133852209157) (lf 40133852209157)) (node (lf 12819193999) (lf 7084387480700872769566) (lf 12819193999) (lf 12819193999)) (node (lf 100949364644900102929432590) (lf 828752495148040204) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194347) (lf 127554758180906) (lf 16175194347) (lf 16175194347))) (node (node (lf 936836693155233928) (lf 1008908582051905594) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35737953558569) (lf 8264961094718503436332) (lf 35737953558569) (lf 35737953558569)) (node (lf 990910679573217476) (lf 1310740) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140753864687800) (lf 17181769832) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 14765260954) (lf 1008898685172187176) (lf 14765260954) (lf 14765260954)) (node (lf 12953575607) (lf 8855337980866691924032) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 140753326931988) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 1153052362060709992) (lf 3227943) (lf 3227943))) (node (node (lf 15503646887) (lf 6862963498122637312024) (lf 15503646887) (lf 15503646887)) (node (lf 15503794375) (lf 140746615259144) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 6936741473815424745508) (lf 16040927463) (lf 16040927463)) (lf 3309933)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (node (lf 128104447402121) (lf 8264979098121896673304) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614601) (lf 93467615510536) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241449) (lf 6936804524210208047140) (lf 15638241449) (lf 15638241449))) (node (node (lf 6198790635083801870468) (lf 774711505823563816) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1089973376418857106) (lf 8265060166213724373022) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53331750395977) (lf 15838576652) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792662171752) (lf 8707908131370195288106) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10671546515) (lf 1080973874818842696) (lf 10671546515) (lf 10671546515)) (node (lf 33539064487979) (lf 7379535399074901999670) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288981) (lf 140748494503956) (lf 6510288981) (lf 6510288981)) (node (lf 17249034431) (lf 9003074055346641010738) (lf 17249034431) (lf 17249034431))) (node (node (lf 855771900802187406) (lf 927843787484020794) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 175926223011896) (lf 8855446071655795523656) (lf 175926223011896) (lf 175926223011896)) (node (lf 1153045214162190496) (lf 12751994942) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3440961))) (node (node (node (lf 4630585349) (lf 109964250185800) (lf 4630585349) (lf 4630585349)) (node (lf 12550758539) (lf 7822347312344609701912) (lf 12550758539) (lf 12550758539)) (node (lf 13893214411) (lf 8560117987306438590472) (lf 13893214411) (lf 13893214411)) (node (lf 16040943787) (lf 9002947946860493013028) (lf 16040943787) (lf 16040943787))) (node (node (lf 1207006482449645572) (lf 954857689941966892) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 7852204069) (lf 8855211866882985787432) (lf 7852204069) (lf 7852204069)) (node (lf 132506252353741) (lf 1098981670956531724) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986913395) (lf 107764488110136) (lf 7986913395) (lf 7986913395))) (node (node (lf 101715094462601) (lf 756688309945958424) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150620029082) (lf 7822347328837284118582) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761931) (lf 16375513108) (lf 761931) (lf 761931)) (node (lf 3195139) (lf 1153051259327840312) (lf 3195139) (lf 3195139))) (node (node (lf 106113677861009) (lf 954875280852942924) (lf 106113677861009) (lf 106113677861009)) (node (lf 565315) (lf 1728532) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 846777895753318456) (lf 1990851) (lf 1990851)) (lf 3490125))) (node (node (node (lf 10134560903) (lf 837753097467224088) (lf 10134560903) (lf 10134560903)) (node (lf 103915460059301) (lf 7379472335485979164702) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886871749) (lf 103358119706636) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 17181229094) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113810124955787) (lf 864793387331960867) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015777091751) (lf 8265006128515753967656) (lf 105015777091751) (lf 105015777091751)) (node (lf 1745107) (lf 114358739402766) (lf 1745107) (lf 1745107)) (node (lf 17248985321) (lf 127556503011396) (lf 17248985321) (lf 17248985321))) (node (node (lf 1302683) (lf 900806796556959774) (lf 1302683) (lf 1302683)) (node (lf 12685107373) (lf 7822338323837052616762) (lf 12685107373) (lf 12685107373)) (node (lf 2056347) (lf 855787287454646292) (lf 2056347) (lf 2056347)) (node (lf 3522841) (lf 9003074061943710777406) (lf 3522841) (lf 3522841))) (node (node (lf 8412490009117514285188) (lf 7600770210677578252312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111478853765) (lf 950367285460631602) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 1044949473497514064) (lf 16443580645) (lf 16443580645)) (lf 3473761))) (node (node (node (lf 84122371432583) (lf 878301993499017246) (lf 84122371432583) (lf 84122371432583)) (node (lf 16040583335) (lf 7822257243650597011486) (lf 16040583335) (lf 16040583335)) (node (lf 131405666967695) (lf 1062939679260966924) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194343) (lf 17181261866) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 900825489529700416) (lf 12013723795) (lf 12013723795)) (node (lf 4362543129) (lf 8264979109117012951084) (lf 4362543129) (lf 4362543129)) (node (lf 729159) (lf 107762877497364) (lf 729159) (lf 729159)) (node (lf 1007731) (lf 17181818990) (lf 1007731) (lf 1007731))) (node (node (lf 14765490336) (lf 900814493138354220) (lf 14765490336) (lf 14765490336)) (node (lf 12819325111) (lf 8855355995265201438784) (lf 12819325111) (lf 12819325111)) (node (lf 778319) (lf 828752502127525924) (lf 778319) (lf 778319)) (lf 3162411)) (node (node (lf 1384489) (lf 7600833261072361553944) (lf 1384489) (lf 1384489)) (node (lf 15503777927) (lf 9126969352) (lf 15503777927) (lf 15503777927)) (node (lf 16040911015) (lf 101166076067876) (lf 16040911015) (lf 16040911015)) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 107212585435160) (lf 1335431) (lf 1335431)) (node (lf 828755251310133384) (lf 7600923333064909127704) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668906181) (lf 103363220307976) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 9002839860469435924516) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7379454317793767399558) (lf 878304193193394216) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3825623061) (lf 8855364983772758523934) (lf 3825623061) (lf 3825623061)) (node (lf 114912858317001) (lf 882803388063301644) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192107241) (lf 1153055656434892842) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159239) (lf 1008918479804039244) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 8855274924974350483510) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288921) (lf 801734195516096532) (lf 6510288921) (lf 6510288921)) (node (lf 140754267521214) (lf 7231970454783723536440) (lf 140754267521214) (lf 140754267521214))) (node (node (lf 10805829777) (lf 900825488254632000) (lf 10805829777) (lf 10805829777)) (node (lf 106115691389089) (lf 8265096220299510841420) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892581) (lf 15839002732) (lf 1892581) (lf 1892581)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 116561319952468) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 8855446045267516456984) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 8560136001704948105224) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 1153051257985663012) (lf 1941613) (lf 1941613))) (node (node (lf 1207006484530044932) (lf 1080971124496269356) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 7852236821) (lf 7822239234749645635624) (lf 7852236821) (lf 7852236821)) (node (lf 123709085524113) (lf 1098992666072973324) (lf 123709085524113) (lf 123709085524113)) (node (lf 1126034063570387122) (lf 130854232637496) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 828750302635278472) (lf 864774701003046936) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1548349) (lf 8855446061760190873654) (lf 1548349) (lf 1548349)) (node (lf 614427) (lf 936846584397053972) (lf 614427) (lf 614427)) (node (lf 3350935) (lf 8707718990081450033212) (lf 3350935) (lf 3350935))) (node (node (lf 352291) (lf 1008919575893114958) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 116011228725310) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1098979474886524984) (lf 1876069) (lf 1876069)) (lf 3539279))) (node (node (node (lf 11208351879) (lf 878307490654584856) (lf 11208351879) (lf 11208351879)) (node (lf 103365704237220) (lf 8264916051025648255006) (lf 103365704237220) (lf 103365704237220)) (node (lf 990906280989769924) (lf 134148203380748) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8855504637150434525356) (lf 9002947947960004640806) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13892706439) (lf 900827140340645946) (lf 13892706439) (lf 13892706439)) (node (lf 855785096552530070) (lf 8265096200508301541416) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1744981) (lf 17181032462) (lf 1744981) (lf 1744981)) (node (lf 16443580601) (lf 127557308317776) (lf 16443580601) (lf 16443580601))) (node (node (lf 10671579283) (lf 1008893187614048286) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244535) (lf 8855364999165921312826) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321741) (lf 936856480001851412) (lf 6510321741) (lf 6510321741)) (node (lf 3490079) (lf 1153035866970128452) (lf 3490079) (lf 3490079))) (node (node (lf 10847144904496058220550) (lf 6346436649659320827928) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7822338331541218279556) (lf 140751649865788) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 1062977066146562152) (lf 15906676933) (lf 15906676933)) (lf 3260771))) (node (node (node (lf 110511187370119) (lf 878307491057238046) (lf 110511187370119) (lf 110511187370119)) (node (lf 130854635782310) (lf 7527136360068471586846) (lf 130854635782310) (lf 130854635782310)) (node (lf 1071971074416656582) (lf 140748628738060) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16040943823) (lf 9002812842170206535722) (lf 16040943823) (lf 16040943823))) (node (node (lf 5704425491) (lf 927847087293972544) (lf 5704425491) (lf 5704425491)) (node (lf 106115288719513) (lf 7822284272944942678060) (lf 106115288719513) (lf 106115288719513)) (node (lf 679959) (lf 134151156957204) (lf 679959) (lf 679959)) (node (lf 2056427) (lf 8707691962986127622194) (lf 2056427) (lf 2056427))) (node (node (lf 10551960982613777399830) (lf 1008900884195442732) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564859) (lf 8265096213702441074752) (lf 1564859) (lf 1564859)) (node (lf 12986944728738600517712) (lf 1098968479770247204) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391789)) (node (node (lf 57728185999399) (lf 6863008534118911098904) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874309) (lf 10738532360) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129453998121) (lf 127554355527716) (lf 62129453998121) (lf 62129453998121)) (lf 3506545)))) (node (node (node (node (lf 1597579) (lf 94567664214060) (lf 1597579) (lf 1597579)) (node (lf 1044936279962452104) (lf 7527172385566955733016) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8560262142083443769540) (lf 129751499767816) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742763) (lf 8560136017098110894116) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885787659) (lf 837764099630121004) (lf 2885787659) (lf 2885787659)) (node (lf 7852236851) (lf 6715389554328785485864) (lf 7852236851) (lf 7852236851)) (node (lf 123709085573321) (lf 140749434142732) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057856721) (lf 107764085456946) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 31337759285257) (lf 1080977173353726030) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648939) (lf 8265006136212335362102) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777877) (lf 11945787412) (lf 1777877) (lf 1777877)) (node (lf 2105569) (lf 1153024871048380472) (lf 2105569) (lf 2105569))) (node (node (lf 106113677910169) (lf 1008911879311720512) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197728441) (lf 8855392031758801862734) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 828760198708920370) (lf 1876131) (lf 1876131)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 131954482741360) (lf 13221568645) (lf 13221568645)) (node (lf 33538124898317) (lf 7379454321087469649950) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928820162629) (lf 1153049057083326472) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194605) (lf 8707628905994274553894) (lf 7584194605) (lf 7584194605))) (node (node (lf 87420906365067) (lf 878307492667850806) (lf 87420906365067) (lf 87420906365067)) (node (lf 1499191) (lf 7379535391378320605224) (lf 1499191) (lf 1499191)) (node (lf 8265082710607389065360) (lf 1099008059235991564) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 958565) (lf 107764756545596) (lf 958565) (lf 958565))) (node (node (lf 7969822190145161576584) (lf 954846693550620696) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 499771) (lf 7822284280641524072506) (lf 499771) (lf 499771)) (node (lf 1810635) (lf 140749434142740) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 1153029269363392572) (lf 3293449) (lf 3293449))) (node (node (lf 1466531) (lf 1080987065535823968) (lf 1466531) (lf 1466531)) (node (lf 46734412128261) (lf 14161362986) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258149) (lf 1062952876890751036) (lf 7047258149) (lf 7047258149)) (lf 3490133))) (node (node (node (lf 7305658333200028598407) (lf 954870333587488792) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129754989961380) (lf 7600878300367170224158) (lf 129754989961380) (lf 129754989961380)) (node (lf 1062970472298815684) (lf 129753110380556) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1957999) (lf 101166478721066) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059465) (lf 954865381221548067) (lf 114908697059465) (lf 114908697059465)) (node (lf 1515577) (lf 7084369473998944649260) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 8560136005003482988558) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248755897) (lf 17181573200) (lf 17248755897) (lf 17248755897))) (node (node (lf 12550627467) (lf 837761899331797032) (lf 12550627467) (lf 12550627467)) (node (lf 106115691405495) (lf 7527172407557188288576) (lf 106115691405495) (lf 106115691405495)) (node (lf 761933) (lf 1098992666072973332) (lf 761933) (lf 761933)) (node (lf 3309861) (lf 9003074071839315427408) (lf 3309861) (lf 3309861))) (node (node (lf 15503532199) (lf 7600815246673852039192) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 1099008065611399276) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 140753864228980) (lf 15369543845) (lf 15369543845)) (lf 3228009))) (node (node (node (lf 110510650499205) (lf 918841536971112478) (lf 110510650499205) (lf 110510650499205)) (node (lf 1466419) (lf 8855301933377975222302) (lf 1466419) (lf 1466419)) (node (lf 1071970524325265550) (lf 936842186350477324) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040911055) (lf 9002839863767970807850) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 1008911880586788928) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 7822338316140471222316) (lf 12416639129) (lf 12416639129)) (node (lf 1777875) (lf 801730896981164052) (lf 1777875) (lf 1777875)) (node (lf 7852630077) (lf 9002857882564526833714) (lf 7852630077) (lf 7852630077))) (node (node (lf 105014166282395) (lf 900819990696493110) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819292319) (lf 7822338331533634011208) (lf 12819292319) (lf 12819292319)) (node (lf 123709890896033) (lf 855775199403425830) (lf 123709890896033) (lf 123709890896033)) (lf 3359031)) (node (node (lf 57727112224777) (lf 7822239225953552613400) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 1062937482117349384) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282160193960348811304) (lf 6789203550022498926628) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3187075))))) (node (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (node (lf 128104447402149) (lf 7527109335172172431384) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 9002749773083725561864) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608430249) (lf 8707664933691781955620) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 110511187435657) (lf 1008913529518686238) (lf 110511187435657) (lf 110511187435657)) (node (lf 837769598262853778) (lf 8855337962174994251806) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53331750412361) (lf 13153894412) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913489) (lf 1153029268155433002) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671562903) (lf 927851485340483656) (lf 10671562903) (lf 10671562903)) (node (lf 864792845495894168) (lf 8855392013067104190508) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1630359) (lf 1062939679260966932) (lf 1630359) (lf 1630359)) (node (lf 14020074998952721350716) (lf 9002947954557074407474) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 105014031999119) (lf 864793392700719162) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441187619047702584) (lf 8855365006862502707272) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1013430876934635680) (lf 11946688562) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3350935))) (node (node (node (lf 872488965) (lf 107214867136570) (lf 872488965) (lf 872488965)) (node (lf 11611234443) (lf 7822338305145354944536) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443753096) (lf 7231925392399170682888) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 9002893903664964468772) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 878307491996762156) (lf 13624500363) (lf 13624500363)) (node (lf 4094107669) (lf 7600833269868454576168) (lf 4094107669) (lf 4094107669)) (node (lf 123709085556937) (lf 882808885621522444) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367919587536) (lf 134152364916786) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10330573028832560971784) (lf 1080987066810892384) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 102816351084699) (lf 7822338321638029361206) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777865) (lf 15570108436) (lf 1777865) (lf 1777865)) (node (lf 17248952513) (lf 8560226100085774745656) (lf 17248952513) (lf 17248952513))) (node (node (lf 12953329809) (lf 1008916277358231624) (lf 12953329809) (lf 12953329809)) (node (lf 1153027620231151776) (lf 1728524) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990891) (lf 1062947379332612146) (lf 1990891) (lf 1990891)) (lf 3539273))) (node (node (node (lf 2617319431) (lf 774702703288090648) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 6715389548831227346974) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 163852) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 127554489745446) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113810124972175) (lf 1008913531129298998) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015777091763) (lf 8855274917277769089064) (lf 105015777091763) (lf 105015777091763)) (node (lf 696403) (lf 101164599672846) (lf 696403) (lf 696403)) (node (lf 7986896951) (lf 134153036005436) (lf 7986896951) (lf 7986896951))) (node (node (lf 3959676955) (lf 819742003264143390) (lf 3959676955) (lf 3959676955)) (node (lf 499757) (lf 7822320309438543102010) (lf 499757) (lf 499757)) (node (lf 1728667) (lf 1071957873766367252) (lf 1728667) (lf 1728667)) (node (lf 3375385) (lf 1153049060572987452) (lf 3375385) (lf 3375385))) (node (node (lf 125905692598437) (lf 7084261376612771282968) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840344261) (lf 15973638254) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 936856485370658884) (lf 7852564517) (lf 7852564517)) (lf 3375457))) (node (node (node (lf 40134925950981) (lf 756694358199435294) (lf 40134925950981) (lf 40134925950981)) (node (lf 16040583339) (lf 7379535385880762466334) (lf 16040583339) (lf 16040583339)) (node (lf 100949364644899552838074382) (lf 846766893925957644) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194347) (lf 129753781469226) (lf 16175194347) (lf 16175194347))) (node (node (lf 114358941237384) (lf 1008913531397734458) (lf 114358941237384) (lf 114358941237384)) (node (lf 35737953558553) (lf 8855256905078282829868) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098999269854716114) (lf 97867272699924) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 134155989614776) (lf 130857722298476) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 120958896832666) (lf 819749699845537836) (lf 120958896832666) (lf 120958896832666)) (node (lf 12953575583) (lf 7600977398250670227520) (lf 12953575583) (lf 12953575583)) (node (lf 1810645) (lf 140753863868436) (lf 1810645) (lf 1810645)) (node (lf 3309863) (lf 1153055660595642472) (lf 3309863) (lf 3309863))) (node (node (lf 15503515783) (lf 7084324427007554584600) (lf 15503515783) (lf 15503515783)) (node (lf 13490512007) (lf 78074452492296) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 7674611236765148987428) (lf 15638257863) (lf 15638257863)) (lf 3342701)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 101716168319113) (lf 8855274908481676066840) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147913) (lf 8707628889501600137224) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 7674674287159932289060) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7379382255801213173892) (lf 878296496611885096) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8929061901273685835922) (lf 8855355976573503766558) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843418185) (lf 15972810764) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792662171728) (lf 1153049059365027882) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12282159251) (lf 927853686511222860) (lf 12282159251) (lf 12282159251)) (node (lf 34638576115755) (lf 7527109351664846848054) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385289) (lf 11140382740) (lf 5973385289) (lf 5973385289)) (node (lf 17248936127) (lf 1153051258925187122) (lf 17248936127) (lf 17248936127))) (node (node (lf 855771900802154638) (lf 954865385248292922) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 106115691421881) (lf 7822347340931912024140) (lf 106115691421881) (lf 106115691421881)) (node (lf 843877) (lf 13154648132) (lf 843877) (lf 843877)) (lf 3473729))) (node (node (node (lf 1409392645) (lf 112163273441356) (lf 1409392645) (lf 1409392645)) (node (lf 15772115115) (lf 8855364980474223640600) (lf 15772115115) (lf 15772115115)) (node (lf 15772262603) (lf 9002839845076273135624) (lf 15772262603) (lf 15772262603)) (node (lf 16846250155) (lf 1153035864822644772) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887797121270128132100) (lf 954870334929666092) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7852204053) (lf 6863008542915004121128) (lf 7852204053) (lf 7852204053)) (node (lf 123709085556881) (lf 140750105313292) (lf 123709085556881) (lf 123709085556881)) (node (lf 16846332147) (lf 114361557975096) (lf 16846332147) (lf 16846332147))) (node (node (lf 101715631349897) (lf 774702708455473176) (lf 101715631349897) (lf 101715631349897)) (node (lf 9224227824150619963546) (lf 8265069186607118663734) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007709) (lf 2097172) (lf 1007709) (lf 1007709)) (node (lf 3227907) (lf 9003083065844430651448) (lf 3227907) (lf 3227907))) (node (node (lf 8265006124671624741008) (lf 1008918476381487180) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1614019) (lf 116011630624788) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 855785095008075832) (lf 1990819) (lf 1990819)) (lf 3359055))) (node (node (node (lf 11208302727) (lf 837759151089598488) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 7527046288075924013086) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323589) (lf 107756703088652) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 1153022670817132582) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13892706443) (lf 864793393975787578) (lf 13892706443) (lf 13892706443)) (node (lf 101717107859607) (lf 8855301938875533361192) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728707) (lf 127552879132686) (lf 1728707) (lf 1728707)) (node (lf 17248985305) (lf 129755526299716) (lf 17248985305) (lf 17248985305))) (node (node (lf 1269907) (lf 918821195066474526) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 8265060181606887161914) (lf 12953559213) (lf 12953559213)) (node (lf 1126020867216195738) (lf 936852081955274772) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 3359007) (lf 1153051259730493502) (lf 3359007) (lf 3359007))) (node (node (lf 1026913085091496068) (lf 7822131139562495524888) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 125908377247941) (lf 950373882530496562) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 1062963872007028816) (lf 15638241477) (lf 15638241477)) (lf 3490145))) (node (node (node (lf 92918464454791) (lf 837759151492251678) (lf 92918464454791) (lf 92918464454791)) (node (lf 16040386703) (lf 8264979101420431556638) (lf 16040386703) (lf 16040386703)) (node (lf 113813078204559) (lf 1098968476816801804) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194319) (lf 6789203553321033809962) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013756563) (lf 900827140743299136) (lf 12013756563) (lf 12013756563)) (node (lf 3825541145) (lf 7379562415175108132908) (lf 3825541145) (lf 3825541145)) (node (lf 974937) (lf 114359947362324) (lf 974937) (lf 974937)) (node (lf 1007723) (lf 17181868148) (lf 1007723) (lf 1007723))) (node (node (lf 1302559) (lf 918828891647868972) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 7822347334334842257472) (lf 105015911309471) (lf 105015911309471)) (node (lf 778271) (lf 846766900637040676) (lf 778271) (lf 778271)) (lf 3195179)) (node (node (lf 31338833174565) (lf 7822194189957278826520) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486430125394151096454) (lf 801715503818244104) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 103365099356196) (lf 15503777959) (lf 15503777959)) (lf 3408241)))) (node (node (node (node (lf 1597575) (lf 89620802043934) (lf 1597575) (lf 1597575)) (node (lf 1044936279962468516) (lf 7822284261949826400280) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119310502109321) (lf 107761266884616) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638012073) (lf 1153022670682914852) (lf 15638012073) (lf 15638012073))) (node (node (lf 7379454317793767399556) (lf 864783498371137576) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7852204083) (lf 8265096195010743402526) (lf 7852204083) (lf 7852204083)) (node (lf 123709085573325) (lf 1044932977064558604) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419363565) (lf 101167015591986) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6715326495144419672198) (lf 1080976073842098252) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 94905178124558541550600218) (lf 7527136373262611120182) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973286937) (lf 828755793682972692) (lf 5973286937) (lf 5973286937)) (node (lf 17181819070) (lf 7674692312553558081592) (lf 17181819070) (lf 17181819070))) (node (node (lf 12953329823) (lf 918839886764146752) (lf 12953329823) (lf 12953329823)) (node (lf 141300197744825) (lf 8855392030659290234956) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925349) (lf 15973220462) (lf 1925349) (lf 1925349)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 123156242235488) (lf 4630683653) (lf 4630683653)) (node (lf 33538124898341) (lf 6346436652957855711262) (lf 33538124898341) (lf 33538124898341)) (node (lf 8634004080183119200394) (lf 9002857859474782650376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584194667) (lf 9003083054849314373668) (lf 7584194667) (lf 7584194667))) (node (node (lf 1171471) (lf 837769597188259894) (lf 1171471) (lf 1171471)) (node (lf 7852040213) (lf 8264961092519480180776) (lf 7852040213) (lf 7852040213)) (node (lf 132505178546321) (lf 140751447654412) (lf 132505178546321) (lf 132505178546321)) (node (lf 2007157) (lf 134152767569976) (lf 2007157) (lf 2007157))) (node (node (lf 972865490711134344) (lf 900803498022076440) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4362575931) (lf 7379562422871689527354) (lf 4362575931) (lf 4362575931)) (node (lf 1007643) (lf 1044932977064558612) (lf 1007643) (lf 1007643)) (node (lf 3547567) (lf 1153025970828460092) (lf 3547567) (lf 3547567))) (node (node (lf 1351843) (lf 1080977169931173966) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 14161313828) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 140749837697080) (lf 7315726437) (lf 7315726437)) (lf 3375445))) (node (node (node (lf 13355835527) (lf 900827138058944536) (lf 13355835527) (lf 13355835527)) (node (lf 129753983303844) (lf 8855211861385427648542) (lf 129753983303844) (lf 129753983303844)) (node (lf 1062963875027697860) (lf 17180033036) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1080994218401956012) (lf 1153035864956862502) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 13892837519) (lf 918836589504331834) (lf 13892837519) (lf 13892837519)) (node (lf 828762948696850582) (lf 8855392010868080934952) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 64327135043605) (lf 6936804512115580141582) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443449529) (lf 129756331606096) (lf 16443449529) (lf 16443449529))) (node (node (lf 10671579275) (lf 1080950781652107294) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244511) (lf 8265096210403906191418) (lf 35738356244511) (lf 35738356244511)) (node (lf 794717) (lf 1062957271447273492) (lf 794717) (lf 794717)) (node (lf 3522847) (lf 1153051260133146692) (lf 3522847) (lf 3522847))) (node (node (lf 88859811120682653817520134) (lf 6715371531134182948888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 140750105600060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 1099005863165591656) (lf 15906676901) (lf 15906676901)) (lf 3309923))) (node (node (node (lf 110512261111943) (lf 900809546275553310) (lf 110512261111943) (lf 110512261111943)) (node (lf 130853293572238) (lf 7600923336363444011038) (lf 130853293572238) (lf 130853293572238)) (node (lf 936862535504150670) (lf 11408850956) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1958123) (lf 6936804527508742930474) (lf 1958123) (lf 1958123))) (node (node (lf 1677893637) (lf 927848738507571264) (lf 1677893637) (lf 1677893637)) (node (lf 12953526455) (lf 8265006130714777223212) (lf 12953526455) (lf 12953526455)) (node (lf 581655) (lf 17181179924) (lf 581655) (lf 581655)) (node (lf 2056379) (lf 9002839868166017318962) (lf 2056379) (lf 2056379))) (node (node (lf 10551960982613777367054) (lf 1080958478233501740) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819325087) (lf 8855392024062220468288) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401457348696) (lf 140748495519780) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457325)) (node (node (lf 57727112241161) (lf 7084369463003828371480) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120437257) (lf 801728703729385480) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040680) (lf 129753378816036) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 107213927612460) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 7600959361861928157208) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 130851011411976) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 8707709969688055742500) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885804043) (lf 878304193461829676) (lf 2885804043) (lf 2885804043)) (node (lf 3422855189) (lf 6862963506918730334248) (lf 3422855189) (lf 3422855189)) (node (lf 132505178595529) (lf 846777889042399244) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419347153) (lf 114361155321906) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10330428896601853558792) (lf 1008922871206674467) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 103916399648923) (lf 8855301946572114755638) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368537) (lf 12348489748) (lf 14564368537) (lf 14564368537)) (node (lf 2105537) (lf 7674701319752812838968) (lf 2105537) (lf 2105537))) (node (node (lf 106113677910161) (lf 1080969473349779520) (lf 106113677910161) (lf 106113677910161)) (node (lf 141300197728417) (lf 8855446074954330406990) (lf 141300197728417) (lf 141300197728417)) (node (lf 1925351) (lf 846774597218435122) (lf 1925351) (lf 1925351)) (lf 3342661))) (node (node (node (lf 13221798021) (lf 734173610880778264) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723179) (lf 7527028273677414498334) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535388872717) (lf 9529573388) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 97867675353126) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956875) (lf 927841589735833654) (lf 9731956875) (lf 9731956875)) (node (lf 65425170178103) (lf 7527109343968265453608) (lf 65425170178103) (lf 65425170178103)) (node (lf 8855378520966094717072) (lf 140753326931980) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 958549) (lf 114361826410556) (lf 958549) (lf 958549))) (node (node (lf 972878685320454280) (lf 1008889889079164952) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094124077) (lf 8265006138411358617658) (lf 4094124077) (lf 4094124077)) (node (lf 2056413) (lf 846777889042399252) (lf 2056413) (lf 2056413)) (node (lf 3178765) (lf 8560226102284798001212) (lf 3178765) (lf 3178765))) (node (node (lf 1351717) (lf 6198817661073102192664) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 14161477688) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 1098981673909780540) (lf 7852630117) (lf 7852630117)) (lf 3359063))) (node (node (node (lf 1122313) (lf 1008895936929988632) (lf 1122313) (lf 1122313)) (node (lf 12819194023) (lf 7822239229252087496734) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644900102929465414) (lf 765702099425329164) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856929871) (lf 103365502009386) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 114909770817679) (lf 954865386523361338) (lf 114909770817679) (lf 114909770817679)) (node (lf 4362543159) (lf 7379517379178834346028) (lf 4362543159) (lf 4362543159)) (node (lf 102762974726246480931749908) (lf 90170691190804) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 15638143161) (lf 129757942218856) (lf 15638143161) (lf 15638143161))) (node (node (lf 12684894363) (lf 864783497096069160) (lf 12684894363) (lf 12684894363)) (node (lf 12953575611) (lf 7600959383852160712768) (lf 12953575611) (lf 12953575611)) (node (lf 15101305045) (lf 140751447654420) (lf 15101305045) (lf 15101305045)) (node (lf 3326245) (lf 1153051260938453072) (lf 3326245) (lf 3326245))) (node (node (lf 100616656707719) (lf 7822176175558769311768) (lf 100616656707719) (lf 100616656707719)) (node (lf 5302198343) (lf 74768132964360) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 91270471270436) (lf 7449944167) (lf 7449944167)) (lf 3309929))) (node (node (node (lf 92919001325701) (lf 927848736225869854) (lf 92919001325701) (lf 92919001325701)) (node (lf 3959873587) (lf 7527172388865490616350) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 1062942977795899404) (lf 1712209) (lf 1712209)) (node (lf 1958095) (lf 1153022671085568042) (lf 1958095) (lf 1958095))) (node (node (lf 2080579607) (lf 1008913531800387648) (lf 2080579607) (lf 2080579607)) (node (lf 106115288604825) (lf 8265060173910305767468) (lf 106115288604825) (lf 106115288604825)) (node (lf 1777863) (lf 828752495148040212) (lf 1777863) (lf 1777863)) (node (lf 1711434936395595868) (lf 1153024870645727282) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 88521357582479) (lf 927841588460765238) (lf 88521357582479) (lf 88521357582479)) (node (lf 1564831) (lf 8265060189303468556360) (lf 1564831) (lf 1564831)) (node (lf 123709622460577) (lf 1062940782262845478) (lf 123709622460577) (lf 123709622460577)) (lf 3359035)) (node (node (lf 57728185999369) (lf 8264961083723387158552) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135164195684672269221896) (lf 1098966279136378888) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282160193960214593576) (lf 6936777502612443775012) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p31240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x57c7b78aa90ace155c2b586c1066a1adc446888f0aee1f243e788050fa2200c3c887030dd61bc454f834b15420bb41c3835320994086805819303464082823c5150aed402e7b78aa90a3a159c8058a37208e2a848288a9d20a641245555055901e1e241c35053866a4072828cf6f1552411c1a881530ace1b04446888f0dee0dc4826d04d0e31411e8058a371ede2aa42b38335111a223c1a58a9f205a2a7417b86c10a3a1c7c1b286e90e261c5c2f2854d204540b60a386f10ade040c13f835b062a1e04402875102e9402e7b78aa90ace1b04446814d208e0434089828b20162a8481686c1111a223c38f8717209b19ec811500b829a0e048058351031a1bdc38c82690665411e7b8902da0160dac550500b87020ddc1a84f6f8ab640b426386b7208e20143dc904d09ba03e44ea852b20163dbc55585630b113dbe8238805098e1ee435b8f6f205a413426e80f913aa40841a8904f86ee4022805c52b205a3dbc3688139020e4084805504d8a161434555904b8ac6412638e8588a08f40b47b787c91ee62aac2b1903f86a2054c0b2502d898e1adc81f8a37032606644ea8aab0a2240b2822c3e30849410e7c48702a0832014401503f9ede05bc81f89d5034a4084555503f9ede2a8435b80ff0a22131c2ad82ed01f240aa81ec511098e40b62a9902ca07715bc1ab814702e93dbe7b79037834e25627b7c34b153e1bc42ad84c7066a1adc7b7850b0a5640dc4ea4f6f8ab60d2c54f84c7066a1adc3948aab0a1a40e451b8f6f13aa40b607c902ca0731ca4555903913aa0c0c81350398a1a1bc42ad84c7206f03e481b42bb84fe0aea394c5630e52162281bc4dd206b1ef43e8880b0e0540ce3818f891ee540c613f8314833b14ac181819c8f771fec3dd502f898e1434816c4dd0bfe3dca815c4dd02461d263dc88050e9140a61ba871286c31bdc38f83610e2506760ce9027820e04e27c4cf891005199630085b30dea19943884f6f860614ac7b75025821604e27b7c34b153e1bc40a384d5066a15bc38f86e90b9a1b14379871306a60d9454e827f062a1e0440287511edd408619a8a370a562a8480b901d153a042c8105023899a1b0c31485b2a04304e480fc1a112b140762ab86b720330d6480c901b85be0e1a80cc56f0f121e2c40788050e9e200c7ba85370e05405e19a856f0a560b7417e8a9d06b20e1c3c4878b0f22203c40287d10e9e200c3e78f751ee614c429b8aa9202b13342b384e70d6e1c0a809c7d10ea940461c3900f8e9e203c3c4500d82160b52805c71d155540260838f7aa00f147437241c38072070a802c51b0ace13923b0c565078a139239cc06b0ec21ff439c50038bde1422800c6f70e25016e0dc85ef00b53ffe2d385ab01de0a327fec5d30cb10296052854e9ff7169c3294ff98a561b9a7fbc61f013d3fd602985088aff13fc2bf409f813e088a7f9c5270c2e1b9a7f8c56702d10f0e1d6844307853fbe0de86b105151e763e2879c8eb33f2c3ac4fed837a16641454feb87ce008a7f4c3ad09ae0f027f3c09b01553f9634086509fc7146c2844fe18b9a18627efc4070c313f7634a861880b7016c0f54fdb8d620a223eec7f70fb93f66310865282b705740ad80229faf1a5c32947418ffe1d023b8c7710e623e82396c72d00093f562eb86528e9b0eb42e284d70785114e229844d0a9d1cde09287370e993f4e2a48458839f06dc2e881ce9fa3175c7e7c1b7039d3f3602b850887b70ebc1ed4fa580b614223f3c5e50c311cae30e81b50e551f8e2ed81cb836e072a395c09d08861caa3b6c1b71f49196e0db865a8e57190c3f1872b0eda088a39ac7350fcd3f2e3fe87609f9306dc01f85dd039d1d962df83ad0066110c35f83c28e631cc43b244738762015c23985eb07dd3f1e3288fc58c4618942a741e98b66008c0f480231f87045416c41d1836e176c35881d100160a2a3b7c7630ffe1dba7e0c1b703a13efe7da873e9f7b0ebc01f85dd07ad3eee1d7803f0bba0f627dcc51d09d13ede0db85d103953ed63fe876c88bb140416c445788ba14f422b4fb39f1605aa3f2c7e50e8b1f143a24fb18a363ebe2b384e69f5b1d0c3cdc7f70f353eae358828c839306dc0e44fa9836e00fc2ee81cc8eb71fdc3ad4fa78c62029c1194fa58bb61ac4146800b03a13e8e39f80b28cb70a1c144800b0b32074232bc6570b2e196a7d0c1b5009207527cfc80f0e9d3e760de814f02a60a327cdc0470bc207527ccc1bd1f2f3e2c0b24c0782a219ae053854e8b0316cc33586548aff16042bf87110a9211d23d2c7f30f492fce29084b50b0d2fae5f58bf3053e301a5f5c2a305422faa20ac14d0311101e20a84070a113e5675886891d653e4e1988f918df61be42d94f8f9efa0644213c1570045108621384ff08413e360db85dd03a118a631586290a9d3e2e0a78151004517fe3e485fd900a1ee22c7c5ff0b1e17f27c4c8050f913e1e1f1842d092a11da7c2c3e308f51c5637b8714894f129c2b085849f071bdc38c8f8184d20cba7bfc6f70d660a32195c74f101e1d1a09fc2fd0a5604f209ac13f0a0204d2191c323014a08ca194c32b0a9a0ca27bec10d02aa06427bdc15903153de616f835504fe0b127bbc1931ee13dd61ac8f6e9ee715ac28685530aed3dc60a6818a9e030d5413f8f009edf040c0ba4f6d8a2a15ca7b5c1b10385) (ReplayFast.packedGroup 6 0x423a82ac4b3209b14842c2474f8e9e0cec82a47938f2a1e4a446c7cf067622323d9c7f30f65411e0cc8efaa07303e40905037855e048280fc56902d115ce28984930ae53ebe17683869ef717a430c4f778aa61afc8174efb82260de47b84aad894a11ea256c561095a1612555c3b71b8d2aa63c48791101e1f443a787cf203e05d2553d04701fe1f4c0ba87578f2a1d5a552c561095e161a551c7cb15431fec3a54a9f8a4628de2b1900893ab133428e8fae911f40440ba488da09a0e1a401c80510061c123eec7890f22203c3e8874f0f9e05d4298857689c7041c1b98f76874b0dcc7bd432b874a1f74550871f06c22a7c2718aa506561b9427f85010a561474291852713aa2aa45558aa30aa62a9c81b856b111a223c51b814701fe05d482f8f6c954f11fc2498487155a2a9c2168a9d8cde11d2447c353075122361b5818b0a9a1c4a195c7dd15420d8454f871f074a223416e830305ee275454e827f111e1b84280851d0a462aa455580f9065628dc1b587130a9a1bcc0c5828907360cf481c432b82020caa447c7dd15420d8417b8a9d0e3e3bec44750398d7e3bf2447c3a509c62a943ee8aa10606275436f903905ee2a7408082dd06c22a7c394888f155628dc195c35b065540e607c9078911f1f745508361153e1c7c1d2888d111e0dac8418aa9067a1afc81c509786d63dc277dca9f111a0e6c1ca81970e2628dc3798efaa0bf417c3a7432b8a2a15ac0a3832b02e9138e3ee8aa10e522aac2aa871f074a2234447836909c61c4c38b8aa30cf6149c84a860b0dc1425637a86f30b651ea626886f30d69138e3ee8aa10e3e0e941b487130e2e14fc2a2865d0ce219fc5568aa70c76123c2b6842b07be117c3d7880f0f5211141da83b7155214742714fb9899a3ee23aac755209a0e22849c37b05a941e64ac8aa89b8b1bdc1bb871892b313342b284e68fbb371483c871d1556155c38d8aad12b20e94849819503421f2c51b89d50ff6145407f874b0fba12442498aa51546149c84a47dd9b8a25640d089d520f21c7455587dd0a3a2aa47edc6bf20791f766e289590342275483c871d155614540ca8a3701fe0e942ab90930f961fec3a587c7101e1d3c81d8a9f0dee1c6c55687cf0fa20dd438c865d0fea1f2440287ab0f5e15ac84a8aa51fb618ec2158445088e1a2c231845f0b7600cc7f383e107be1d0c3ee85faa12b15a4176812301f22aa4804c4cd09cd371683c871d15561c6c4ac90091b8942061e284e29b8b42046e250938ad63dcc2bb8aa90a1642162668faea103421419d9080a12315a424d842d08a94216840835306f62a7483f880f0e9e4214847c103207541fe3c483889b8b2ab438c86eb0dee2a7c19d907f0aae15ac6e283890f161e4440287d110061f3c38286850af1421e2e58652a0130d0c83c871d15561c6c556867f154e122c804865d210d422e214845aa10f41e438e8aab0ad6155c2bc87cf0fa21fd43c8871b155a0e941c686910be61b9c29582ed13a941fe1ab8355146e2a74833c11320f5402683c871d155615ac2ab870f2012275428a85770f9e1f443c882dd20cd405e26684e2a0130bf454e834320fe402451b8359202e36e283fc34307022a7c1a883551b7141e61d2907f0dca0b7484387130e22422c83c8aab155a155c2b5835306ea19fc54f8aa70676122c1c390530af142363e887cea0f341fc4ac81a920f1422e825908792b241fc29f908915561bdc54f833b0a8a0e9437282dd0702421c54e8355070e1e443e887cf1ee6139c554508983521622843c3a50dc2223444783511e960dec35f8aa92107133438987170a7e1bd437985e509c6173c2d9432b8656048a83fc52b13aa2564280851d1552148c5558f730f8e203c3a7907f210642161bf8a36a10703fc81d908186ea2a7a83fc7130dee2a7c83d8a3720fb03fc81d507b832a3dc283cc3a50dc225642c4858d096a12bc29f855f09722a8c55286570e222aa4556863b076e179430c85cf1ead41de1bf90758ce21c5a04bc11107ce142204ac095000e025a839c6f706a1199630486649fbb17942e58fdca03f13c42bb501d84fa0bf41bd900c874b40744ea901f074941c613f8efea0df1b04361906d8cee19ec2d9501da03a2aac1d281a912b141ae0a9816aa03b155c28a856b0aee1f3c3e88791203a2a84834c2ed20cf0d0c1c6504b8ce21c4280ed03707493f6e33f8aa69df70af41ad8efa874b0e945558f6f8a46412a1d2c3a506a63dbc7ed8aa10e3e0e9a7edc3431ede362a1d2cf6f203a28dc1d28aa11fb60d0c6dc4fdb911a0df41bb8a9d153e09fc19b8fdaa0cb1bc419d8702874b3dbc446871f06c20dac54f8713074a1abc17b8a9d1df70a2419e827f1df5407680e8aa106c23dbc54f888d067a36e41b28a9d04fe3f6e7ed8d9ea03b0d0c83286f1153e3dbc6dc901d06e22a72832c6b70686155c831c703100620143c58388a0c314ac09c5033868640ca82fc80f0f8d417619e8702a0b701b4812c0791f15055e2959024817b055c05e8188a0571444263902aa0b33dcc82bc38720a71f3c826c7d10f21408629386110dd11ca62918728a0170dbc0898f7a8e5306ac3944f6f911a223c7b78aa920164084555815f035606948268350a0a314c4381504d8abe1b0428e86f70e3a1c44389902306e2179418386e8a04340844ea85152016)) (q (ReplayFast.packedGroup 6 0x11dc579480f807a1392402c1150fff014428447fd879e405a3fdc55f0b091fe62128421221e0f741da83c515e62bc42158483088a117c31a865d0d4d1fde08780228fe7108488783b5078a44223f5c56d21151fa636090228fc315b488845818c4216023eec557206515ae2b587dc8faf15ac55446658e3619923eac553205d1cae120872a8f8b0db47c14795856a43b20e1c5c90385027e0d9809e878717041e1457b83ee3e6a111c56b0af507560d981d4836b06d41114221836a08821dfc3ad077d0f061d683c088c315b423044dd898e137226cc4c709b1137e26384de8af315ac2bc41798ade05e20b9c56f02e505de2b7817688cf15b423344658ada119222fc56d08bd118e2b684628f0b1e543c240058fee0012396c7ff0e591e663ff87988eef1fcc3bb476b8ff61daa3bcc7fb0ef11cbe402872e8f5720143d54775900a1dd229cc80f0a711dfe407877e8f0f1e1c3f0479f8f0e1e7a39ec7c50e791b2e3f586ca8f871ff43f446cb8ff21b2a2c9c7d50b251f063eb85928a731f0429c472f8f8614e2002c72f000944362f081d78366075a2b9c56b0ae5441e08181758ade05d287fc5150aeb15ac2ba50fd80320a3287cc6b101da0b2c14550818a36159484050e7829a064c083818a9eeb15bc7ba50cd8a564332868c52921a1433e24f90cea12f065c84b415785fa055a802c4cd20091d3601b874c9fef06d47fb50cb85f63fca7d5c1bd1f553dfe0de8f7e87a70ebc1e943d9875e0f6235ac4d10d690c8e0dd832281e3134c07841cd836e07320f5c1b903d513ae26684ea89cb133427244e9899a13a221bc3b3086d0f561d783d487af0ebc1eb43ef87620fba119c1bb04650a360de828c851f06f4147428b837a0a2a143c1bd050d0a260de8288827f042c09f4fa783763e9a253c521094d039604381a101ca030488b854b1f160f2422a47d1a21a2be226dc4db0e9625aa3d1c03d08a91d2e29185630e3a422226dd0fd13ce136c4b5457782260de40c844db95ee14542b5832b09b62bbc03487a315f20bbc38d87d10e961fec3e585570aed1f466db8125032a03fc52547a380d214542b584930bea15ec3e587fb0f461d2c20084f705de049226dc52709b618443b0c71b0dd1136e2938af70656136c3e88af505de133457c876115e2195c31d8f2c8fa314541958f730f961fec3a582ef01f243e43e7d0e70245139e07f911c89b72be457b832b09b62bd4177911b0a2a15ac2ab85770f921f2c40287fb0f561d2c2ab8567099a149c28a812500be139c80287610d9a441a26dc32b09b6292c57b8af92196065487a8add05d236c42558af10f73195c31d8db289b72be457b84db08fe122c2488af315e20f8c216856908b211d422a85d50cea194a26dc0ff0656136c17790fe89b73dcc3e587fb0e962be428a911f09b60cac7b987cf0fa21fd457c84ab15e218ec87c81ff0d25136e1958f730f9e1f443fa87c9100a1ee42a984c70a2a43e408e81ff09b61a4c1da86350c76115c578511f865603fc56e82e9223b03e4091511b81fe040452590f515b944661f28508a22f15a40b251158c76359287ecaf70aae0b744f385150ad60cac2bb87cb0ff61d2c18390f915ea159c87e8aef00d2049407f8a4b029a25ac889c19502c943f657b89e70a2a155c2b585770f961fec3a587c9100a1eac87e911312d6159c26682dd0a2a139c3b090050da22bc41da83cd222a017c204812501fa142288ac6c1096e18442b388a3114e443c2128af307ce0f9421584831f16408c22286350d45444e57b896b15f2159c26685150aae15ac2bb87c9100a1eac2738761200a444c3688af10cae104c248863b1ebd444e2b384cd0aae139c3b090050daa441e57883b5221e1244883511182e614d42305105a21e2bcc212842309560ed48828af0a21f0f8c2508424a21b122c85e910b81922bca865c48b219642f2884caf1220f2bcc882c63b220710ac222510182023db628a856b024a2a8c7b650ff8a2a43ec7b950fd8a3a2bd44f382dd21f20c1a87dc7370fa543e628a8f7301f21f2c3fd874b024603fc52590f512d543de062815906e606540c650f586fa419a879c2b717e143c6255841ea1df159c0b250ed855e0adc70650eb881e1422874c4d71791439e0808adc8f5b202c3e887aca1cb1ebc40550e38e36438637b9028a1bf15ac2bb50dd8ade03fc0ba50db890e430a86cc40d0129435e3fd87a2a1ab145c09250d38e961fec3c68386a1a3041c0cd8087026d433e33990c6a19b0bf4374508b8d16117c31a908aa197031c57950c986fa1c4a3d0c1270f41431e06b8f84a18b131c26d50b5a16a0e32861c3df08014306172838aa17f1ba42f3c5e70a1142f6248849309162bc45778f8715e51cce00287c50e652a9e2b78aa6a17703fc09147bd8a0e04da3d7c7d10f79049e40787ae823f049c278811ea1731b843d48664a16f1df43c450b582462a843c65081899a4202859c4cd0ec142c63e990af8f260e32856c3c708ad1fc63f987f0a1571404372488f8ade223a854c35701fe429e1c3900f20754296820878aa1470d0c75550a1885a153a84fc0ff20554276085851f0271426e19d8386a1330dc4800508380f201b401150798de240d27d8c4cd1f611e064028780a0b7131c1db84d88efb203c3be47bfa0b604d227dc80f0f7e13ea3a7c3590e9e) (ReplayFast.packedGroup 6 0x22961dd87b90a462a923dcc1a9077516067cf87c721bd136e2ff84d88777136c0308af71146229c1dd858100de01ec0448aef091a2bc43a3c5691f2d1606030847f01d512e6044858087772bdc2ab806108fe136c1dd8af30e8e2be430984b915de1234578842d0f72036c33784788f732bdc2ab83bb15e6018423f80c901cd1d1e85e849301b62bbc2c0c5270c2e443a25cc0890a4e443a1ddc9e70a2a018423f84db090e120c5778af1011203cc1dd83b515ea12e486285fd0f92437a25cc4db0112018423f83bb0b010f5638884690a9d030e86285fd0f9215d2030c8a500c212e457c84af15e2030c32b863b19e6030c03088a5097212bc26d89e71146229c1ea87b9023a3db4037807b0ac63e5a1eac52313ce03e457a85631f1a422208dc10d0045018657b811b00c10f3e06280e280c3030c26d88a3114e0184037807b01123e2c5778165222e159c5788af507aa0edc67640618186018457a903302a62ba41a8833d19d501861e780c317d2279c28a88a509b6154c2ba87c90bfa137486286b71fe62bbc1db8af1222e05340308a4a879f279c28a84db15520bec1e78af515ba1d1c0808f9f17f640ca08dcaf70186136c45188a71f362bd428e811b00de01ec04490ec8237046c14a851d0ace402436089e7023a030c8198f9d17ed3db65788af90cae18ec5fe411b93ce155c08d911b1ed9046e4f385151f362bd42ab85750f8e3e7c06184db023640cc0a98bfb15d20d4456e833d05f636b2819c567018605925fdc14102a605345748a4b06b605d23dccaf10f722be2452c8a520652aae2f986e6914b136c06189e7114a04745fd808900f601bc5558af51146229c28e90ed8ace3e2c2729009222e422e2ec83d695572aac819c0c319dd2aae26a88a50186136c4f388a3114e04745fd806f00f602247c58aef222e2aaa817c42d08e940a605b83df08c92296061902911492aae57883d5155540a629185630b0d408e2ba85ff09b922964528af69f8704340784f8d8da24022554c9e70a2a154c07c857515460f3a452c9e709b6030c6d882fb15ba040428a85570aea1f2c550812301f22bd42b3851d20121b446e947338e661f02450c74902411fe632e87f383b209ea3f5c1d905b11f3e0ef8fc28e5b076410d46cb807e3e32356cf9f0fe5164e215845e8b033e6c57a44fb8dce0ed42f983fc879f136c4f382dd05f61f3a1dec5330e090eee1e280f28773076416942bf8896153a079c6170841030e4f381950352292c57b80ff0a2a030c07082bf15ea03cc2c042bf818603844f381a915ee065452580ff0ace147415f84e513ce2bc42aa90ff0f921eac3e381270a3a159c26d83b507722bbc7de83bb15f2184c252821d15e60f7c215845f088a402432e86350da21a921ddc55521fe1f2c55087c920821eac28a863b088a14cc37f8705056a0aa409143b98a3a136c25b8617080a441457c42bf8a3a159c06180e113ce06a457b85150956126c5778af307be088c3e590d709ca14742b389e70a2a136c45188a7076a0f441e783fd1f8217cc10c821d03ba076c7c5816b20120d443688f91205103ce4f3851515ea154c87f87c70f921f2c2fe8aa100c22bc41dc80f320662bba079c1271f3e131c4f380ff0ade136c0f688a511420fc425b84a10a4e185c2118af915e60f7421587e109f6117c02280b901e6431426e812307760ef435682be87732bd44f383b5205d01962e783d280c3279c2a990ff0f9a1fc43e58aa10f9217f43e381271f3e131c28a80ff0ade229445085690956126c2588aef15e62be4030806507be1f8427d80b91f36431426e8123076a0ee41fc86ad0fd60afe330865f0b261b2c3e082bf0e66050c86e40c389b6030c3fc85670a3a1cb480484e518321b0c01e808907ad1cb64f381a915ee147481185670a2a136c39680db01122aa427250398862008a811c51521ae1f2c1114aa9876a2bbc55483ff08b20f7c2168af28e5b06a457b81950e5a292a3fcc9e703522bdc28a8195149603fc57a85818aa643fc3e58aa120710fce00287428187279c0d48af7032a292c26d805f0186184c1f98af50ace14743968af10aaa43fc3e387c9024e1eac3fc84e515de14742b384db0c26279c07f88a3114e3ef4811821d15e640242ec86c10da21aac2c086a88ff314743fc472d8a3a159c27280e713ce145407f83c515de1cb43f9c7c704451cb6811910a87e7279c28a83f28187017c4f381a915ee14540ca8a4b15f21cb42b3851d0fe6088c3e487ab2082030c2728af10aaa2be41da8fbd0c76195c2228e2b0a661bfc1598704818706a457b89e70a2a2be411187c70fe62bbc0ca8a4b01fe030c811909115e5030e0d48af715f21fcc57789e7032a292c07f88a3114e1f1c8118af30ace10b422c83cf07a21334329862301ce114c0618f8aa047049c7cf83df20451fce28e84db13ce185c21083c515e2155487f87c90f561fca396c9e70a2a2bd41f9c55321fe1f1c3e48f9f024e17f43968aef07e62bc4819c3b7205f03e486243f393ce1cb4577805f01fe3e6c86283b507e6424457990238fc202dc0734f9b81f2279a396c05f13ce03fc26d81ed114a22841f885270c2e443c212842115e60f741da87e1218a02e405d80f3805203cc035872d0e753e0e1f1841c85d30ba48804aa995de0ed401e85d507fe0f5c1ee83df089a))) (q (q (ReplayFast.packedGroup 6 0x8de11b823d048637a211bcc7f046e31b2485c1f31bdd00d601a80390062313a482c90b241e24342488904a41f124c2468916921724a448584891235408e2869022a41b125c2c24de5848e3792905cea91d720a5469752098542359a903c2931aed01ce03f8073004548160fb8dde9def3bdc9018e09055e33f2901c2ad055634ea77bcef71a620adc6fe5201990208e46f551ff8bae072a8fec55f0a3216228fdc52d0ae9127e30a849ea3f315542ba40d38aaa12442ba40cd81a6033401151f7807e13928fac66f094a1aa28c5d18b0f9147ce0a98168a3e30a243598712a3df0f8c2368424a3db130c85984c0a3d73df48f581911f1e152c1f58476a3d7141c0888477086a008a8f4c47b08f2141c2a58190a167146c85951e78c4a10da8f2cbf507f2363a0b6c56702d9478e06080e2a3c3172c10c442783b609ca0c7d1bd031e06340888426a3bf0f8439951dd817e030401151db8ace47660a68164a3af05440a7807b00de008a0b1c1630a8205b28eac6f10e05474e25580eaa3a3145486f51cf86960e9a8e6c5990511472e0a69116a393031c074475f8f0e1d7a8e3c15903194716280850708451d662de8f6b0eb207528e1ca0f0922122c5038a09212224ca8cfd1c3233e0a7c14d8d6ea387339c6cf82b11ad540b619e902ca3831e7c1df51bf896e03aa7e1c1551f8546f60868f70a37705340b351b9848e34a23efc73d0fbd46de23684c0a36b10ac231502b81f240aa08dc111023546ce062818c8b1715842c551b18a7e46be1b58712a35b19c4352458b895e162a8d5c63b0de21c128b5c0f922d546a60a791a7886e153a8d2c14f050d468e1b48716a343053c0b3519f99d60a6466f502b8ab640aa81ad03509b94676119826923371bd438c5199992208e473551979ec23c241508e2e8eb71d6c3a151958a22156c35f8f8d0f76201c82e477b8c821c1215dc77b0575464e25b8420a32346448c98e5f048631da8c9c237047232128c8cdef18c208f46f1518f9d8e324411e8e6aa217176c7e0509f8aa6427a091d10b0245106e2ac84dc8817106c2058508a31b154c26e518b8f56111a8c4c27f1305461e24a8454a30b08dc7365183853235da8c0c101024543161db90c48e0f1eec4038706a2d7156c8b5517f8946162a844c563211145f6112832e8ef71ebc3bd42bb867a0aea8bdc2b71805127e1f1849f084945e61ac810322ef15ac1c350058956039a196c15306590f361e690048e6b1cd4321510b95421f2c7b94465a21611928bac5270c2210728b5c1010d7e45aa3fcc0b70ff145ce8208750a2e30bdc372516fa0821c0a8b6c0a1004518de31b87329fab189c7ea516b85c640aa8b4c0f922ab0b8c09151418766153a38ac6710e29408639390209f37154c2ba41ab80c206ac7cd914100c13e6e0308f9b22aa27ba89fc6bf20b93e6e03091431f3644fa8b3c3690cfe1c5a8b2c5e52129458e17b91618e261c5c8ac915f8dd21bd437985e50b9a16ca8aed0950e21456e0ec82168c1f020c01146078c0e183c2d951598e3e1b928abc56902d545562ad86bf1ee61f24820905d06c2279282ec6f120b91e763e0879d077d454e0049152865b1bdc19651538ad23eca8a8cfad077d453e30b86e8a29b08bc197514b8ad2153a8a4c365228f42543895145834e065c4a25143a28627bc28a8b04a287144428689f0a283069c4ba4f9b9f363dca3cfc79f0ebd44fe0d38972a27b19e433a85b2a2771b4409a513987de1422882c63b076e3d5a876c8010dfd018688280610ac643b289bc6f10a7113de27b8172a26b17641e94785862a1e1440651338e3a1b92898d08d21bd44be37b8718a25b0f8c23a512b821204da819c63b20661112894c80b211a15e2030c0610ace4414876511f80e604244b54af78342021c09a4af5885614e2578c52b0c260c1437440c38aa6143424683b701852bbe1ec85d508b1228e0c880d181960344011406180c22bbc57b8af50aa614344518af1091a0edc2ba87c90bfa447a893c3710e312ab63398aaca24b0c14891c0850269448604280e2a23f1afc26c511b85061ad2888c60d0b652be6216847c92d714ac182813a81cb17741ed406180c2039457c808712d5442e3d987cc89ef13dc23051098906164a57cd10515f212dc4b54af980c214a409b850715f1228e451910580c206844b54af98c221092453c35b028e441a451c56921d9039657a8af701ca25aa3ecc3e309811f461a9865d0e3103963e88af900c2021c0d085290aa6143445188a70aea1f243d580e5026e04d457886570a0e18ec88286d50db61afc7b440e5895615a407247c3809e085a331c7d90f86198a880c67b0be11e963d28752a1cb439437f50ed82ca05b40a98350a17b044c1bc818a8803435c20048a181f222847c650338a661bfa7cdc7c90bfa3e362ad80f91f193e5e27b81248797146c36183cb202d3e3635f84dc9edb185c30683d697f70dfc80043d582a61bdc1ea4749807a115a08fc749023d2bce21785b295d30de43f54add86f61c4a3fdc5190ff52aa63148471086d0186030896a954b040417181249497149c283841d0dce17641ed49e788621152452c3df08c11ee61bf81908b1b174c32943bb885e153a030c06108fe1ee445283bb0a461c942c648a5877601843dc88a515e22be42478aef0ac62fca3fbc1150fed) (ReplayFast.packedGroup 6 0x28dc845915ea623189c119530f836e06ec12a41e9837a0a040f4530d869e195a985c29b1df14c26755829b1d2d078e0f182daa60f054c37b832ea60b17543128650a6070d3c32b8dd8a603189c32852ff8b3e194297ec6f120694bee37e8f62a5f3140416a408d8096023297bc1db04354bd60ec92f385a60b64087828c9c0f381c6a28d07052634e2876c6f1226e43b2978cfab21094bbe2e985d509d54bb62cc85a70ca144de2b79136a3f3120c8fc52eb9f3e05e2974c5d71f814b9e0648f84a5cb0324074422b84560cba971c641068e1c02970c5db1f9d4b0e2b38fb125850fae1f5847c9e0747c478152df8ace153a7f1c3e31fc54b76112827481ab035401152db834e4b62047c08f04394b661a78162a5af3e2482e52d387ca17c23e1c6f125a5191632285b2811f1f0c04752d586d241d2969c33f0ef51c8e1b2872320e94b462418b728fb3108c3ec8420a59f1fac56c52cd809e024226dc48d076e136c2ba519b88f211f41f184c49e93174c79ad21b233619421cbcf49072e3cd2965c6f70cd644bc963c54f0c524b1a335c6f70cd60cba964c6410e014b1e33f8436a58b020c02052c39f7a13aa960c48d13514afe35b92bd8a3e4212396c2f30e594aee55191d0a573140418952b782a60d340b452b58fe21e3a799c385214a1c026dccdb90b063cca85bd0b705894ace19b90a89ebb0ce48544d5b9eba356c26b8f50a56318ec38052af86ea1bdc8be52ad83b21fdc1138272a2fb054c1a6917ca55708cc2cb8fc0a5530ec42678508a353006426991a8a54f18fc34752a5a4ce147c8459084a52f03040f19296a547324426b8c46a5433b3c1208e60a53f0414078529d8a7e15340b2443582a210d4054529b837a06e416b52999d7a3b1c26b8d208f7b13fc3de529787ce017294ac491090a26d2949c4c70ab21cba89bc147226d3a0693390851d02422a3f5c37b02160be43f5486d90d621b4011529186ae0d644bc5245821201d409b50c58ab243128d5c1a121dd3e567ca8eaea0571afc815519d8aba46aa050c0a12339228628888a0814714f405147dd8d7e1f72913c1b924892e4e90f8b9296ff122c5bf4c1383f6304a811c55320454846313922685870abc161520d89fe4842901c293240544ce2b0920c93cf15a44f34f8d8a4644ca0e1c5111f1906c60d881c2878700cc1e14bf38ac62fca8afc51922bd14960d2852482cf05340c98166a51f15cc24987cd0fe21a4a7f1c4cd1fc54a3624383df08bd4a2e7cf856f0de240ec0a384f50a712aa62a780a381462aa25f9c1a917e5409e0c990269e33133c1d8852b0a11363619d91aa870736341c18d889e2b3c6464f84431e2946ce0ca814d2365067e0a6819ea513032425d528788fa12ea942c5150a22248a941c3af24ce069c2d685a30b361b142958af722464a0c30c86e6a50714ac39386e4a503021430c527f8b52166c93d865324fb0ebc1d985690962115281ac6bf206922d693e863b0c8222d293ec9170c7a22a293dc56924e549e62b4845aa4cf159c933527786061c7c27c5275895649928acc3030a564562939c3af0766116a938c4ab08a949be77b8d490526342a936c3af076214a4211526b899e0ec436b8508a4d306fc6338245046d499e28f84e4a4cb0ebc1d880870a52107a54ec3b307622a72604cc09183637d40f88e46a2eb0ebc1d89174a4c71474930c56709c9497e28e84e4a4bb14ac26783b124b7042c28452598606418292bcce70542337a92ac71b0e21439690d86510c461c4226ec55b21ca13728afc55f09c90c4e0ec836d05b10c4618985370621444630291108e13148c38e91330e2e457c38947018e0214bc38452538c7a1a3a292c5630a4949462978537154d199e33686670b65493e2278fbca49b1f247cd457b87b21152198c1bd03760cc20d9c1b30af5492e0dd82330b52008a920d0b11ee543760a390dc839b1744109803b039908361069240a49301ac3aec73d0eb9491e2f681eaa48b168c0f38022a487013c02582768e57170439552418bd248fe02781eaa47b18740da46438c36190a91dc3f109751d6e3ad80aa8bc7011c2f14dfd8c3a37f291cc04703ad48de30f81b48bc7178c0ea52358d02486a919c6470b6548c62f081d4a45f15e4111852d09da11827cdc50d1f35417e82f8176a45b17e4915c7870ed11496292858889f314ac37442c3854e0aac71042c1858613e41604c1383fa304a049c5270a56024a914c033077e3eb405652278bae093c32c522580623daa910c4131f7937f604e81b49a63488469882b11bf9488614d829919fd067e1b3819f23654876388826d0e25350e9108d431c1e0a7c7794b93a43a2e042438b92a4470aac14a8deaa443488469a82ab1c05488614982951a09381e91082ab052a381a910ce11053e3bd290fc491243d2dfe242848916fd487e245849316f54876241848d170d486e3108650a43333dc6bb82ab1b6d485e6af8e2f05563ca290ac4190b9e00f41ec52138a4e1b9a908c507081e04da907c5cb0ba61b82902c513090e15d282bc51304453a0628f8079026d387e82b90de9bcb32146f782471d8532ae30686e698ff1fc43e64c0998fe07f40f98c0898f331e47644c7fa40a300263ccdfb0486324a636cec11916090c6fa4c6798da31fc63c823b18cd31fe1208de498db32ac70f82391d01)) (q (ReplayFast.packedGroup 6 0x1b0c36083d1282a27e41b89099224e1b440f4939105a550561a19018a803223c1c393ff8a6e45be8b7878a93f328044f189f926d2144c7c493a0a06f1bdc2b48153099a153c21690e32826069c1988557142a286c24585790f9241042b4934327f6506c03043318aae47443e9879320d20cc25b9c2ed07190cc62b4855723a21f242fe81c32826069c19890e30f962a8482087c7024e3e7c28a80ff16ee41ac1a693ff00c214dc299925126d205cc1a99037016e44bc02f865d16e640145b04b73a51a50045b747c18ce24952198d413034e155c8e887cb15421f2482087c7024e3e7c28a80ff0dee054c2b484cd0a9e10a42168331282a0cd41a690b327f6497c35b84490e061c0429b925102e60d4c05b912f0cba2dcc17687c102492dce030863d16e64a345b24331a826069c2ab91d10f9241042b481530dee450438d833120020d4c928542b8c261ba2a14c6b1284f176c362528f8bea4a3a9fec34727f950961da8fb8a8471afc9b4542195460482a0fc31905b150762e986c4a8371adc9b45419a2221b9aa0bc6ff05521c12a0ac15322ad40de81b8124a82715a40a9816f0ae206bc1a5816aa823134c268828aa81f0d141c4540d8cfe4f5aa05c7e927f542b625590aca7934f24a014f7ba7d644ba334c5d1040e3dea198c71b21321bdc92a86690a3a502435b87e90e060cd419854098e361b9437094078c260c1aa02d08d26ad500e28a82e722f14ee611680a89ca74ee47298b64a773124c9dc54018936039a9ffc153268605ac030833527fb18f438253fb8a3a25623e0c05f01cd0ba603482e88d77182c37346b98d721aec3e053f98aae15e29fbc0ff02ed4fd628a9356a7df022c9f753f3a0a6088a9f8c50705b14fbe29491c502754fb616e82d4a7d7197492953e9891628b29f3c48b13654f9621880a8a283133c8a053e3847a39b29f0c5570e094f769ee8994a7bf116c22b842d09854f76249899e86270be418953db8bb2116a9ecc48b16754f5e064849b27ab10b423c534382a64d0a9e9c6f127a3155c9ab93cf9f121c129e6cf8926d14f2e2a984d8a6bf10b49af847ca64f1bc431e9326a7930cd40b553c783ca09d227bc1271f3e14dc29984f681ab033c06a53c38ad24f0a9e2c65d0d1d4f0e2a5845aa78317e41df87db8f321f6a9dfc5690c9e09742ee845aa3f71e8c0b547b3885a125489640a1814209d23a9c7531f3e1ecc3e391fb08c14ef61b28716a63f4c7c22a509f81f2427a556c3e315594eee2a991d0a75b0a040784e5389264eb261dcc3b1c5207c472953b989162d7a9dbc54b02c94b4624892d0a76b2cf41ad8b1aa7670d4c38c51d38112474a9d8c1d904294ebe249849116b94eb62438b72a75717541ed53a982a60cc29d3cfc909d5077e0ef805ca74b091c6ca53a38fae0e229d0c49304454e7e272908b201144261ef90570f8e049c8845131a2621e429cec10306b205da9cdc1bd03720b6a9ccc0e301d602dc23f846083c704540f15397a102281a94bc071022a4a5a194c1bd03760ca25a9cb11269e2d4a9cac2cd0e252ab60648aaca7274da4030539184c60cca9c7c3df09020ffa9c6c27504f2015602a81eaa71717542e99016a71311649c3c5d50ca54e161ad8aa6973b167c3294b55973a124c2438b54973b2d142458b4a8f7f1efc249848717391efe5c5848b170515ee2b49117026a1efc2a580790b3a15ea9c1c15327051efe3df91168647189c19153838696407a3d1c5690a961e8c7c553819f92116a9bfcc83048239729bec50126c54da61a39368a64f0cfc3824ff58ab64c9a27ac4f502f1015e02b8ff4954f155c553537b885211629bcc52909561092819c55d20654dde25880ea95df2bbc22a53758962115a9b9c59b00454dc637b9354a6df10a4946536d885a126c22c532ba6561f229b5c6410c762b9a9b3c3d126cd4da631e8700a6cf203c8fb804082eb1d540ba44a3894619bc29f8710a6cb41b46e3536383b20dec16c5361878a499a895d1ab0a3e499c0a8814f07a2008c841912a8e6702e4399535f8a06153a9aec153222d4d6e04391d2a5d74bac400535986ea0cb2831c33b0de2418a9abc55721bd4d563388dc6a6a724dc244893aa6a303fc815534f8cfe371a9a6c793070d4d2e2ae87050a6611129a4c22504ad4d1e9578972a6634cc42a753458ace05aa24fc08b093d4d0e1a6816aa6830dc4897533f8baa0f4a922c52903420f349229339a4ce0ebc99c533d869a058a99dc36d22f94ce67c591aa8ef715741a2877aa66f15748325335852e0c5224ec521093a1612999d0a5070d4cc637b866b065e18c63188436a65f0d0c38047158e2a24ca996c05f04311c5639083750e293fae1d88feaa657410438052c986820e328bfc345259137362ea85cb0839371e1bd87188aff0dec83a40659b8e01946e644a38e4219bc251917f0afe1612994c3b508894c9e07c9034a64b0dec38b47c38aba1f0a39cc1b3008e1ce298cc53f26314c8e2ae83450c824c861c3888f10071e2c29b8802a63f152c0b544f38856049c29c84f30b254c7671c8d67053e3c4298dc0eb08da038a98cc54d02d53c6e78d82b11c2934c66988e0d1de20a7c69f47858f0a417298bd1c5026d4c5680181eaa5ff165497f531382160b628dfc087237d039601f80e4a2bf053c147408f811e01dc10e4a378a32) (q (ReplayFast.packedGroup 6 0xb7c4c790a7866e429aa3ac37f21cd406e1a1901a86df0dbc873546186f251829f9c2ed0a2a4fcc1c3501185be4044883539f901e4e7a2afc55f101e28da3cec3ad0f390e0e1c18d8a8ee31dc404f5473a8e633ac6df82af1b5951cea398ce9055233d2a39c2a7056a36d2a38c93d28df258c03489a48cab08d432a5457853e0a8c6ba4efda8ae35da69dc59f0c31319e2f4805898bf193422b405980b607ac02c85088ee7319c3b98c5f05660a6469d4c6798ce3bf471082a31bfd3bf614d82b51c11319e67e8d01053a342a62fc7731a660a846a84773856e0ac414f8efc846f319c11b8249047e317a321c6850c85012e046804b21ce03623aec02d0eba01aa0eac7690ee6075400181b4a8db044c38c946b8a9a06428f4c37f0cfe035c8f4546985ce426a8c0c2e723014bf62ad92fca8cf0374a32c1550311518e0ca8414a8c3044c06b945f829a064208fc0f9023e070a9ffc53127fd3a0628f9245034244ac740545d86f2439aa2dc2c7050d3be6a2d82ab053e3be2a2dcd4b052634f2a2cc1f11c99515e67b829f1b551f663ec84c4a31346244c85455a8aa515c686829b1c15515e15882991a7951567118d53053e3bfaa29c1a30269514661c83f91e79513e1f28422886710cc23e544d89161244544475d8eba06c2a25c55d231710ac241863b231615e2a1cd4391ad14dce0db93731f9d512677286871db9511e358828882f3051c081835b02f144ae0d0912aa88b0114013806aa87716ec0d983bf0f321d8a122c24528754cc637b93309f03056437b8f811b894fb63e387d30efe1e4c18a838704fa4fb284ec2ed20550bd60d182f52139458e1b2871f0a3a458aa21c5230ac61612a20c52b0dc950fe92f86c4a87b00ec0e74c69805e02aa01ac035287a310c01b8c68a87b00bc0198d0299ff33fc1518e149bcb05340c64245848a32341218de4848b09141238c84a87737dc63082491bc950e66c981fb1b1150de80191389f07199c3524495892a3e0a3fac7ed0fea049c8468579044614b4276845e95eb15b42aa8af49e63359c79882ab1c7150d626684d10d8950ce37b8710a863002c004831d049a08cc2d3828c9f47110c7d1542f87f20efa69fcd3f1a920acc67f542d860613e284dc355213541262919048a82f1c6c578541391764a6e085929aa8171adc82e50238d7e408a9f3c71f22cd4a6e17e929aa7970204261539b8aae2dbc4d9c9b31f354e4e84a9364a70f182c3019094a707433437285cd117d4c162ab93268ffb1b0c28e87fc8d5b1ab486e52d785da4aca051c54b01454636286918ca5ab14349e551df834e4e0a226c44d2609431628790c49f4700cc7d14d8d8aba3632893d38708a918ce38f92d4885f10bc319505f9ee6154c4d9c7c9208244fa4b6c55725ae4d5a45fc6b10d8920762ab85150f962a843e490410dfe1c14a0b82b52175206e3e485fd038507a637b88bf224e19fc4b686f7117e449c0f481a106e2042c17e82d90bda19749cd905f0aae14ac2b481532282098c1978335069a502c4fc87c70f9225fc09385fd208214344d989711036207424587dd1eee1afc27b85330dde1bb407a80fb27961c0405c80bb08be40e62e091de93f315e47b993e6936718f435f870092ff1f343f887d30f261f2482089b312e6122c4fc496d917e07a41b890e305fa4034140810b05b24e6c37b912720be19fc1a185ed0cba14ac2b48153228206844db940b027626ec027850d1ee61f7435f87c70f9214cc09385fd20824a349e5870113520ed431a80812072116a45fd05f03d2068487193e90dee0dd438c93930cba155c2b481530dee4504957867b12da15e47b9848b117e26ca4b6c7c70fa61f347cf81270f261fc44bf83591eea503c29a853712e24a344b693610fba25ca4bfc97f2836259a9c9c557136e26149578977068a4e4c1ac93eb8fa61e4c80d53939ee648144dd93611351417e0f481a10346438c37b81530ad2267c82f810b06e2449c17e82d927d64284266899b1ee61afc3e4904127124e4a9f5c5ed133e20a42ab856902a645044cc826309160cbc2bc834d0f92502c03090412846266a82fc1e90346438c0d0899f0aae15a40a9897b02064fac4cc867f0dee44bc1a9905ea7d7155c37b848b0af21f343f892af06ea01849f58718a0bf4284281935f205e02dc23f905ea7d319fc198505fa0be15e245fd2bd0d6e1fa4a0a88bea7233dcc3e38f9f1eea14dc3ee538982a60d348ab51438c060f9420e47538f8e1d4c09387e0a06f0b7c8bc4aab8a3a142233ac65d06630dd489741e98ad21bdc1989413034e438c0f48aab206e449c957865d272219d49c487c92082450a9c4cf7327d24fe233ac5690936424421686752711450e3e687f10686450c35f89ef145a506e2459252a2871f242fe87c7024e155c2b887030e024da42998635228627bc4f693cb251a0ed44f493cd8956115a9c8c343146614347b987dd0d7e1f1c3e48533024e17f482093cb0e020ed431a909108ae28bc255928d144940de95783430aae15c481b810306b20b7ca0a838722f2223c35f878b228614dc519904127f940de4fe8a0113c63dcc35f93cc9557285c50d8f730d7e1f248209343272507a6871833103d240da4fcc63d26d24b2434986b705ba2aaa0f4c6f70ad2054c266854f085e10c42ab9141268642cc9fd925f0d6e) (ReplayFast.packedGroup 6 0x169c34087e322161b140f6803f0076184c26a8d8f17ea364c2dd83f907821f6e3ed858ea923169c32c44e1a2161b14a1f84e123ed5236a468c58a91f0abc6c4548d9b2a09046c154678c7a3ccaa31c1a102c536e66dc8f369f1f03447c751cf8de21f728e4c6f10676453e2888ff48627042c18950358a4e0bec8a7479f8b920f043cf81b0966b00fc2754b3382361422595c147067605d258fc51f027510560838193018a105258ac5fd25a92b9e38e8bfa9573041c0cd80bd28ce420a531c0c528c528060ca91c8930b156c287903491932614464874b166923264648b1f1572280428a93570f9241042fe91cf162a0d0c0e18b330ace2b9c0ca8a6303d22cac9a1851d26d6421435b870095cf2ae4500851526ae1f242fe81c31666473c58a815321dd18ae315843695732b9c55c948b83424492573d1cf162a054c4648b1f130a2b9c50091ab1666522c59a8f730fa61e4c1a18ff2a91726148e78b1502a62b9c50081a10ac60592573c8c9163e0bc44c291cf162a4abc3a58ae7166a521e1a2942f8aae42c48e851cf91922c7c37891cf14c650bc59a87dd16661474a4388c9163e0b7417690271401521e4648b1f067650bc59a86f10fba2ccc28e8557239e298ca43905d29131adc842548791922c7c405880d211a1e4c9ab83870a2a0d4c8738a00a85f473c53191df8332158c8ec51cf91922c7c96b8a01239e3e1c59a51cf91922c7c96b8a010de2155c3ee8b33257a1adc592d05d1002202c7cf908d207613c49ab48c98e3e2322465c3471b792326a178a63164a28043948b350a2a26140d393570f8e1f247cf85fd03862ccc2b388c906a6494486e881d162a477c95b948691932c945008729166a14549ab87c90bfa070c5998567130a069c46491cf1629232628a93570f9217f40e18b332082155c46488cb20ba1adc38b867b0a3a405c37087130b9e4252a43d36b165552160a38aa6a903173c37054538b2a179436286e0a85f067c4c24b25930a50bca40830328a6159c59986bf16661434595855509b62bdc5925483820a4182a40c7291669514e0d181651192232c0a7815121060c0ca29542f9192232c2b48303285e053c0a8908328a550be0d18164a54b44ac92292a49f43149c2124de1837a06e416945918b7650ba04fcfcb1f6a3e842c8809e987752046f081f7187552060df81fd187551fe0c98414a8fb172c32846a3a8ee1a8aa3cc37f01ae1c642a4854d08fa141c0c8538385fa14ac9c140a59f4e189c0528232a8df130484084c28167187404e80b31f7e06d2a16c1bd03760ccaa0ac4d105190ff6222868307f925fe1ad897ea80b1c3c13b53ed8c763cca97dc35706b22aba963cfad016545861fc9228a26304243ff507186fe3dc2823c1eb025a400a807c443245134fe69f8d689e3709046f14b9d8b2a2e7269fcd83047231625b9c40d00a20fba4ddc70b258d26e62f38407134b14741ec499b867a41c23cad2fb1ecd08ae69f87951e35056e03a80810046056c1154981a85a17348ac497380da021c096913892a714ac182914e927b1f6c2fd4131826204ac284483585ee0b52419c6410c762c1a0ced405101505de0bb899b06c206744b9895302ee266c17b883510660d8c49e81d905b214044c0493d82ee266c1b182f7106a20cc49e898f8a4e260638f9160927b24f4a378095134a26ec0bb899b0e5226e42498c190e3e459c261497382ee18cc4cd4953931e25cc4a9902d130125ce4c78981029a05dc4cd819704fe20d4419909706d6140408682870e3e1c4c38b91b10de605a41a789730c6641b44dd920f0c7a3c3a4d6d131071105de82389bb201e26e42ab8b73131e05dc378833b06f626b43e9879313f2254c0898ff312c642a617d936293f31f1c7cf814706ae40ec07e93ec935b15e42b989f90922269433f87b313592dce80789b9033a24f428a93570fa61e4c9578973068a2dca823c67128f1403e823895328fa051c8548981282a403c7ba50a9a8fe258c85487eb127942a6a3e833b208e254c41a883321520b748a4547fa8fa0cec8238953033a24f417890a8a8fb263ca3dc71d21c10eee1dd85b2a8d3148c2c4c56303321622823d0470e3a2feca3454798e361c5c1bd871b286651a6a34898ea8ef19943799254a8d30cec4c081771f0e158c49e904905ce42a40cc8952a82b26049a3c2df213505de4c089b9264605dc49e53238aae14548989468a2930dec384419d833a05dc4cd4ff385d60e320cec835106649dc38f91590b9a06744c091490b421b120cec19d12a60d844c79159060620d44198ff313720da43844ff38aae0d6c0a386b712fd1e16378878492ff1bc413f833d0f091d561828ff28d77229c19d875482ef3e1c4dc947512a61aec4c0947702ee07a44d6835902060b7c99193468d770bf47c389b90a561aec1a98357201a263c1408f7f1b8e4abc9aa867f0aae26ec4bf89f88d770bf47c389b90a5620d44199415131e42649a083710e3640344dd855706860a0c1c4878b0f221f5c820908d0a6e1c0c2b989f90d6e269435d913ca82b051c19b82fd0216155c3eb838705d64d8c4b1417792a63e1c4dc834302ed3e1e38e852482ef0d6408182df070e223c8bc87890f2214c427785131f3e1df48468579134a05dc16280b7282a0a8c67b871b137627e42488f87135951de4a983590206))))) (q (q (q (ReplayFast.packedGroup 6 0x159492f48b58dee0ecc26781532295217628d84e887fb122c7cd87cb21ae1f243d585530a260f7c21583b707fa4422425c11328bd21062588c5e903f037413b45a386fa51b226dc37d2192044ca35428f8a1a136a0cfc841061216b4010819f0b460bdc147882304fe1c7c75445a39082067c425885d102a20c42d1881f10721454319883d1133122c11187c920824c122d1c71f069e0e8a0cfc84110ba212c0cf43a79c2a3bdc14b82a119fd067e42a871f034e0ebc00780210b46166c00b863306d2067c87283a707520d3c17b8301116a3f0408b94ab03d6024c935851d0a4e1b7c48284bb1812356c44c48558e3e069c1b4927f069e0e9a420c84b108220c447f882b121223bc243885524f618d443ac6f10aae415c3e49041067a1c1242ac84b108223fc4798555106210ac48488ef090e217442a856d075e1bc45958875028e43fc3e49041252623eca058fb89657242487a88f7108222f418480210b5a0a3c4798831109623fc47784870b52166c4818651097618ec13f8f04921321744208855109623fc28a88311212240c24585570aea1f248208af511e60cf48ce4af5875e0ecc574c56924e10e8e1b483a293f31c7c8d14237a4d208da42ed15910ba2104415491d891626a248dc08b0c2e49b2443c71f0e2d2176425884110624a0c42e48838e4e0ea2430c2ab1b39217647f83af10ba23cc93a88ef090e499c4d988fa90bb23fc1d7926711f6120c4d9484b90821ca43a5882a9083212c42e884106ae480c07e8b2a9097212c441886110ba21040a3835724ba231c081833705be223a42ec84b110621748ef810728fe031441c485da3be218242cc2e507092106425888711063e1c420484b9062216442e884a90af0bac82c47518fae1d441c384f126ae1f1c3e4877f10ad217678c80fd0762133c295925b0676003c010801d002e1d44436835527d6155c902857910f211fc93288188ea3155c19d86f106ae051c447903b0ea21e0442bd041062a0a5c832484b90b2220c4188841028e1bc419d855710ae1f1c42e8f9f1eea212a42bd20510ae15e242ec37b13f1216644188310aae0cec378890f29b6217448d87c920821c1431a885911ee219242cc3af0766363493c8858923748147cd885790ae11fc245917510c924662418af50f8e4fe2487c1071e3112b629187250959242625b917491570bec5744883a5ae22ac44188870a461c74844881891071bc41d785150aae4d5c3e4904120ca1adc7dc88c1110522ae41891c9115523de38d907691b70cdc82c48ab915651a445594db12464a14991935711861f1c08994d921920df409385270a9a1c5c48481910cba121c81448aba9b61c74491928506764c8c9ab88c30fa653643c986dd15d2226443fc2f10719216e828831490634b6c455871d0a464e4446d885b106223dc2c492d710fd230628883431fe922ae48d88ab25b6216c43f80ff1182236c37b883111ee054c8a08567213a2462455c91b1182236c37b926f17f60ddc6e2871b0cba247496d885b0a2a154486f87cd0fe245f42b488ab121e124492948c1a5b6216c41888f70a2a50f443f86f106764c8c46094d90a3a3fd448c543da5b6216c41892d711ed4e4684c8bfb29554b6e96d8f8712354b6e1d79267123220c447b84cf076214ac78c925b020e23049c8887ea4df05648a04e159dee49bc14a829f1c29480e29192a890635374460883124ba216a6a4c213287920c62cd85ad29b61b1448c86bf001e03e46a48d0b1f824b6c4184d49a9ba230417b94db12321afc2cd85ad0d8a03e46a48021054a480c6a8834b05195376a6d891922b245ac42d5159a9b616b42cd86c522b1048e07c810105c6048aa6dc3af24c5536608992a8a5070c0c94154d78a8a142286dc51321b553568fb81ce8c8b192c32254d39f8a421aa68c5b907f200daa67c5230e3a1b829c7c6b125e6511a955c24d063a4aaa8aac20f25c126ce2ab89b28f4304048aa446187be0edc215938f0f421182a66d08d27f147368e68fcea56b4ad434754cb884a10841e48feaa99307bc758542b85f650aaa63c61305f61ba2a62c56720d5407e0a981e9203d530e25580e8931f0d9417b898ea9830d9417b871f075152fe0ca901e8e430dfc8d944a38e42128aa5ec28305a952ee2b394a2a9731c6c2bf542b8a461c94a1550b789de42daa5bc72900c152d6083947e95d3044c57444e785da139aa59c37d0e2d50de8fb910a9f4b3e94a1b54b18342055a1b1c363075152be30086e8a95b17348b24591805a1642a55c0170042045c95442bb8d7e03e40e182e30575047e176811ea95312ac22c51658e2e459438954a7a8ee13e286ac06921a952961bd8369060d528e0c991d8a027404c453418d831a15348d753a793c6040c4e04aa38fc64e9a3efcaa323011a562e586950ca5163e02283f900d61f7c2c754a186320a22a4fc51f202d35d61578d74a45b07dc2f083f9005a1704a1d81b30c7e48b27f4c235039100de01b8fe8a93b08d436541d7808e17840fb81d6966b159459a549b8c6a5232a4cc235292f00ec0e454959f3a0592915c5a70ba60d44362856702a63f122fdd22b0bf5524e2ed82350a3a3f042b391f69b9337541fc8dc8805f52346c18c59046a08e46b485d719ca00bc32b8659292636642d38fc123fe002c15182af1b0e362417d828aa927) (ReplayFast.packedGroup 6 0x45fc6d68d6f055633aa8bfd17f1ada0ac4674517f854a0a9c66f4f138a9615049c04e19a8e63eac00592e09a9b3c4c70c82ab1a9945f60d6917b80f204d28bac56509d545c675881f91be944a62ab8d8d092244a28acc3d709d1443e294910ea2ab511ca2051538aae4ff2039c2ff00e604d28a5c107032604da8a3c6f70665399e6fb8e670472323289fcaa90321449e640829719213a7e74f8eaf052e3b6a7cbc14706ae1f5c1c3473b8a2e435c5508f9707fd02b6056873aa24316f40fe8f6a8e7307dc01387389b0b526c62e8d85047235ca88ec56521413a26293841e9c573a2465982391c55446e0b89146a2131bcc8368716918b4a6c46250c3826a3be46a490bb9c2e0a5470550a3a05a23220f0c1e105b140a628e90290d861b82841d3cf0ae941de17992f4a0b7051c9c24f899f121bfa7fac2f71fea45c2828c5011fea42aa200c4010f9540a62e785cd202d198e00580908c3716dc30d86630bed40362918f8d1feb17343744fd5852a354a7c0d083026d3d562d981e525e53d4683786d10e2d3d3e7e485db287d3c160ec82fb25e53bde2eb91e09cbf449c32b4e478efe1e22722c2fd2019390608980c50321385626994149bbf0bac8514d97810a08726adc543099a14ec0728fbb082211626a8c50504c6099c16c4d0b842e07d41954cff8c42163265fc033013a32de963874c98bf1344266942696ab08440e74b2b8bb61b9a57ac03d27552bbe2e5869d0c3106c61fc81b093f3151c29d816a936f13f42a747418ad21162056c7410159258e0cd80e8925b24b44b18c77047e32124b1c2490482397a496cc8d1cce08f47614929a6fe3aca26ec51109b924962e994349247133496f49198a1e416a48bc56915dd10f621e8cb11eaa11047ab461f8a0611bc2a7443d887a3d7c21f8cbe887b10f42218cb6858708ac30f82c31a020ab46a8476fa7be131230fc22b05860a941548d0a8bc7158490d41b58c3e178c3b781b4922b4a8c643490d844624262ab93ce9207320c6f682391cb923fe17d828887a70f4c89a948087830fe41e048fb83822b62475c3771f0106c6016943a807300e40d848d9849a19820c6c36b03191e7e01c879e8abf14642af428f8aaa0a3a43ec01d10f923561278fd4916b50c495546958c421a52454c2c7294100de2e2803683c70dec0f140a38a86028a318c03b22a90c8e1288322814f029c31847fd8aca1ff244dc1a126b5023e003808e912b0654074488ba6a62502335c15d0cd521f600d915290f3156c89f48718a264e82432c515217521860a3855706764e8a42ac1e505b11be637c911a8b93344c11c8c4687b715a42b383da836317248e081b081df0c7c0778faa90a3258c496916b12b520c614f82a31c7120462b293668f3b39146f981f31da907d6408879d1bda07d46fa48119bbe39040fd8e468f3b07cca64477b8a9e14140c547458c4e3ff2399d2091a191ae68bd8c288d27120c4db468b8b4e165c3624661839607242cb80090465197e6258c55052e31222b6cd971b2a1a0c6c944f388b2130c1e4845a899f0a7c43044cb853e0adc1558e97288e3ada264c23329350eae33f9478833f122c3fa941a82e305c40cf83ab0e3a148c8448826875751ec0b8c171033e239c1ba8171033e239c1b088ff10624004897871b0cba24a437b83b3099e054c45a917d0a9e24544598567090a248c95387ef20821afc8bf41718d261c843ce88d502e220c448b848b033e2364198865d0fea494c95788a882e31e7434988d50d16067c418885510e216a42cd86510c762044241855508560ebc1d5857923161f1c3e487ab20821114019817111a6219432e865f0cc2132429b81450ef61bfc05586b70e8a3ee435c88e28993120c21585550af21f243d5844520821f1c7cf881107563dd445c925d1b8e214437580ff12321bfc0b984c90996171405d873282e3049c2b683690e3e22543898f4f236a1bac0b884f290e31e7434988d510aa20c4198865d10cb18ec24188fa90ab20c4345819f11d60d8448184830aaa15e43e987930f9217f419890e10cba4424486885510ca133c00e81531376159c0e1892490ab149c26783b124b6246c464889b06b24302345c19f10e20cc4484888b106221f432e885509060ebc1d891090fea21e434585270be652ac04384229213222c418887d0906067c43893410cba215447dc7f50d1d23560cf867111f6235443848fb833e1a4c338863311aa23ea482c1fb180123ee4699255297214fc2a688b9279221440d0929c8d271e7434948d58e3650ca42ac63b10f91f8629384228d271a4c41e819f21c6209a349c831105e120c0cf88270ae20ebc2d4859b0d021304328863b1ea20d8437b869302ee373c3f0856724dd1f8693381ae8d270ebc1d88f9b076e1f3441687f10a4e10742f986928f3b22d43f043e187c21e723f0c7e1033e209a3f0c8550fc1225632e89f88fc322d40cf88d3112a22d40cf87e110a2145493e8af511aa2d5482b87cb154223ec07f90f510e123ee0cf83af05da447447788e2912b22d40cf87e110a214541d788b924fa2bd446a8b5520ae1f2c550918111de03e447147e1916a067c41887e12506234a3f0d27511aa121c1d7926711c63e6c3e987930f8e049c7cf81a107be497445c890f1e3221c407e83590fc2430405b9121112923ce2fa90c291df)) (q (ReplayFast.packedGroup 6 0x45cc83e50898a46422235ec6bd12693efe7df9236961351b4584863b15fd3fee2cc8ffaa8e7526c679546d8c7a19045cc520b863a482aa35d38b26fd51a6a4b8134a87b1664a4854378a3e1b2ca1b949e945718f43208a2aa87718f43208b6c9fab089c7ea82788d7b257c03489948c6f1af431b54338c76284aa18c7f71fc5505e35b86f88ff312241ef88a50ff2117a351c71b0d450f062dd83c086671bdc1995415832a476a890c02b224139061bc8e4099ff1a5c67f500d8e3a40323a2c2510e8921f6008887c82b70ca40ad457b834215ea4dcc5951371502e38d94a68d4749bc35150b98e3642e2270c5db09c14ff60c991caa7d70d4c13c53e3a00607e29e7c37b07714f261bf910882b3046c0ac4c3b987630629ded09913764d029dccfc301793e06a668790817b041c0cd80bd1f014eae84a8718a21344243895159a7f645622f1c71d0a46483c2f153a58a3a1b0c30486e0a55703fc955442f8aca10bc9199436a747081c139539786f6371c6f0906ca1a71b0436188a2a0c715e44388491272e2812451d06d06610dce38d90d282b305641b988a29fff418c35b86e08c533ffc31453a18f5241b27c8c66f24a9228ea1688a2877713343fe85651f220eea9c8c4cd27163f1a9c2c03f084111de23b81708f4f18ec3d35381837206ec13951438956450a9bfcfc50ca51186287848108c147760b891dc893f14a424f51938c22021c8c94f838c8a3e0a9b3c31b063a0b529adc2df05d62ada09ec10900da04f29a9ca67076e29a2579d233078f115c22c83c715e54b7e06b93d49fc31b947f086e8a467193c91952db8efe0c42940c5d50841466e0418218a3030dfc73ac3ab237a05c473a433386ee056419951398026041489c516785be27fa821d04326ad41b633f817120d9439604380e6a0230d6480850d3a19a4a6c92e837b295a2caa864d0c90a9a42f2841c487144941de29386e091e7077484a47ef891223ca3d3c4910d1d118e17390d323010ef634787ed0fde049c82083bd08c51cde47980690e6e1e9a7fad20f21c93e8e8cd84c09e3b12449fc43a38e3e0e8a723c5e50dd1354e3438ec09a9b3c746a98eff055e3eac7a54b958aae1bc419e9082971f069ca604b7d86aa0cdc13f8b4d969a0e125b4c33b1f5d2d36723831496570bf4a204b27807a116a57ec40d09852b461bd8d4c9517021c94041ef83de07d20aec43102ba02fc9dc4a279f6a3e8a4c7c5d11655260623e81709227533440549118c8e08a412c47bf8c9a1a92391cec90742362a1b5c3c9238906360d38176812706345458b8f16d2024c1b08b4c812706345458b8f16d2244c488871f0126289c93b898122ca0d948168b26812706345458b8f16d21c7c18492df172a244c488902d164e0d944c782f7277a1c4c5be86f325e617b484a8ff525f23dfc009800b0e4641dc8b38ad101261efc25d80691831063696d8b6906d61c7c38986f30a9a14fc44389131222425c0cb8501031a05a4a298269069e425457e920f29194c2647591c6a60b3b4c1fc8c22a5b72e3c545910f8e4205da5cbc087221d2e3e9828b2706b22e3c35d8b4c971f4b7c5ca92db172e2e3c1985305a5be2e5496d8b97260a2d349a08b8f8cba19fc5c7848b0fea506c9578afca60b4b7c5ca886186ae218296dd305144e505c56882eb25be2e542ab83431f2e4b6a982d2df172a14549828f9f0f8e4d5a982d07d25b54b7e3a58176a5b7438c5a652ab85da223a7d7c51526ae1f4c3c98fae91e7145c03488f29faf16ac2ce8fd693b7276c17682df13ad276e55882e313b54a9e1518e9692e7147c9cf4133826625ca891c2b71d4d3f56923827285ff06b417f91229dff3bfc1488fd49dff3bfc1538d3ca40335dc6d5944719ef377415b8cf6997b480472d4c99997a0a8c64c52a384823a8c1518ee8a5274824689528581b609ca941cc4717c20474641527f9d924f8c649458f805a163a054c53d0a8202a293ece65191608f476052759d7a321c11e8e60841b0fe439c41f98cce09d20f7cdfb03f2083475c81ef1c9949c66fd81f9984607e475c51859d9246146fd526f87620ecc23a8170a4db3aac64182491d6524662ac89189a17199c35246738bda342a333c67302e2199a935cbe118e207dc6454cc7998e026c6415269a4d649a468f526ba61249a693482a7052a3a62934cd2105223472932c5af00460a1435a41c9839200ec0714e7da93636ca73ac0d1031d39be6b493a518b1346e01d81cd22161b8a68bcd1d1a5a0a5c68f4d159a2a345c73e82a31cdd345668a8d1b052a39d268ac2af052e3452904cc47048234a285dd2e91251405e87e94311f8120d6a1b901685a720d48da82d30eda3c6a41ac6e30dd21db428088349e3742ac16c4e67a41237ea63bce6718ee091c78d4c7798c208ec63b4ef99df242ec686525b8116185c10e5223a446496c68f829f1d2d496e15582931a39488e6f6922319f5482673682391925481677591e1848e324a8c5ce15231547061cd839f1e633cc48e082ad055e34328e0cd4b056e385a87ec5970b3243f411940c381f2030a8dac2071f6d468e14482870b4e0064119518b81de153a8bfc22704ad3866775839f1b29367e0a9832e9b3b19ec1984d6f8de61c62675cd6f1c3236746cf8291052a33aa6cecdad1b3a0a6c6744d9f9b3a367c1538ce69adf) (q (ReplayFast.packedGroup 6 0x355a1eac71d211206d4a21811f07fe12fc2918ff50ac613348149261153e28dc1ea83af1f7a1b040068351227a1c4438b915d0a920fa42c5847c892f0ffc38e81b50a46047c7fa90890a4a0f4c24b893702ee25048828938893b19fc99244978e3a06d4291811f1fea1624844855f02ed0ffe2b1871d2886148c2c490890a4a12740b883ff105212b449a8b7d02ee0bbc7e6903512bd0ffe2b1871d093a05c4a2185232112149438a902924c22a7c20884050dd20ffc409849687ff1c740da85252112148c2c48563023e127438a9029153e510c9308411080a0cd423f83b50d6e0ffc3db81710a461ba4a3d8497107645cc41247b782e21edc49c43ff92ae253c4a8863b256215741ff47b78a461ba4a3d849725ae235a38ac5630e3a12740da8523023e3fd42c490890a4a411c0bb84c70abe2504495893b127251ec35f842b0c7643b4499455f9ffe52b44a780f9222912b68149261153e104420286e9092f41bc884871122ba529447985f0823f158c38e85230b12422429281b5094641540b8811f092e252c0bb893501fe12b208fc4a302e21c742b190550a46162429281b5023e125e2669261153e28dc2af86c1000e0034005866520ea1ba424b94a4823f1c742918589211214940da9047023e24ac45081772192128c38e90890a4a1afc48c87b7127610ac9458714a1931c742b190552112149449b48a1836a1c7429290891271047e38e90890a4616242b19055023e03fc84e8176823f25340bb811f23fa01a4a158942902f274c53891c915311af60cc90c88d23511c54f458b84ca095a2b0d2b5071914660a39030895b04647e688a128561af224bcfbd298e184c10c81171f4906d638e85250e3a162c39481b50e3a148c2c4894b0ac220ac4148497130e40b44bd87fb229240a416e8b7c892f1c740da90990dee3f3428c8176836b1c742539443095a125c0da893712760f7c38e85230b1224ac49d8941288611fc19a947b12660d5c8168931264a197434841b58e3a510c24b8171066a4e041a88235036a03fc17692d7213a20940bb87fd0a322a7c37586b70ff64a4495583870a6245ba0dac71d0a46510c24b81710b1211fc25684a7066a253440b894912ae254437888c102ee1ff493083b50ff606d44a353818e3a148c2c490990dee14640bb94ad23fb45ac4a34fffa95a255a3fdc37b2211146638e87fb23fa14640af892308924982348c3890f121e3c09387f108be1a4429685f31ffd411e2ad9046922f445c9c0854b000e245a9a3c793268d51ae31e8641151d4e0688b854b0f46003448b4435844e10d25d3cba704722eda17cc10b05f204e285dd0bb12053f569c08fd50045503e9258c76a69b515c6d482b71ad52df64a5817726a224d2401c4cd28d51eb64068355269905d631e940f02ea14c440143ff88561eb20dac35504fe145c1ef82ed16fa0e1429a814b0f121e343be877f024e435c160831108be1fbc0da83fea84b467404947ad8f5a11129a5c7ab20824d2a799c6bf1e654e6635f913ba59242949b447b5838605da3d8c6b728491d5e1508da7063a3612397d13b257913d6215939901c61ec43da80b70e5e1d5c27a524986ea451a890c23506a1411e2ae80928c871104321402b805607f41fd9249224130ce2488996986330c461945958b2a411a167c2cf0a111a4e34989bca08f167c32c404f809e14ac82343c1a9ca12342418b5e805b00b41e0426d8bda06e433f826ca43f13fc9074b9f85563c5a5c9c67f02e206eca6f4b8d97262e345cc8481173d3ce6076828698673cfc61983f91e712dfe90f8b7e811b02540468527007a1072a32c03b1f9d4c7e2b4931e88ef0434a3243b187620ecc23b544fa89e130aa74c00b050d47ee2b491faa9c7538c0b154e788ea0fa48ae54e596c612045b841f183e2390aa71c16b029a06ba6f7cdef182a07f4760536d86d244223edc3f90fb51ffe02687fea26300ec97046d38da643ac89841f183e237ba7e9c53f1fa548962b4936c9e77149c04a47e78ba21f9a61ac569214126062d683b320da2602618cc351e760fec6184dff813a0efa61ac3f507ee30d2680cd331bfe0a546804d3385260aac699475f8a560c1a2fbc5e10b7a17dc3af9224955713345554b15962a1f22a70c3e507d212f2a6dc5d129b5537e1339108a9bb20cc0495161813645820f8c1f11829536e33f81710376099c8b254cd8d82401aa64c6bf02ed530630b84c2a8a71684a2954ad81fe42727e6c97b22d624d205ac6b3051102c608d8190800302c400080b480a703640298fcca9572ddc8b58a1a8b1706a42c554a78a8a1c42a50c5f122b944c604880950a5644c2029c05301b151160c181ae93030ec44c0477187e20f5a39ac61d04821dc234ac2350d29075639a81d4815b009c04d80ad28891f6e3ed859084db09b488d549780561d6c89054918b82403a63fcc7f01a51a4e34989b0a903026c3f252c78d3246da8a8c033087e454405a43bf80664b1c1df52e9887e48a2960c23525d126864d0849125811f961fa94808c8702d43f28642a90310fc2dd9228a2c316dc2219160a8a308d432b49a19362124c4d052818ca251f4940516785da459a273c51109cd2e46a288f4696ff2dfc5c2848f172151fe24789aea8f32624034895ca6a72cfc8168b1ca46f4d4c536441b81f2144420d51739b1a) (ReplayFast.packedGroup 6 0x22ce37c92b9283122c6286855321be1f2c55084e68d7b14342a98f888d23206c9dd80c682df1a444e040c7818e1c740b74461a13a02820b7c0c71f0e158c08f8461116227940b789c10d7a06648a689e282df031c7c38461116227940b780610686047c1ab8f37205a0dec4f148b182de01840638f8708c20d0c08f909915ce278c4e0835906ea3cda230c16f00c2031c7b7819908c20284a3d82ed26a21a468ca8a4888c3031c0b78f6f0352066403085632052118417688b110d2125c524811f148e1a444cd48b182de0184959896888c351ec063416f8e52031e2308a55018e05bc030836115da1c7c4f888b111664654050856720524db2230c72112e9031e4ba81a114a605349fe90d1296a041c8d58aff15f602dc06380a11606118402f852b026d294e5298b07160a2b945758a5512ea054c1a591ab00c202841ac82df0d7e438c87083751612195c7a686d11e412c1e4ba8a5303424d72529c97515d606845294b05a96225d2529ca5306a12c067c7911495d7518c4ba46bb86ae1aea4bfc14712fd294e1818aed02ae41845728f3904fe49dc38f90c31a7905be4f8816f15d64b5c576416f870205bc5298ae495d7054c4f880ff116222cc9a0867b213a02842b3851d15c71fa48044a5393e2295407f806105ce0d64815834301420e1c447851d0f1614c429b904120290e362458f81071927be2b590c0915f155c19d8f968a5f14c42978314915b1d24a6540a181422c14a5b80a1160a047c2b188ad14a606648dd48ad81422c144578aeb1f0e27bc45692b305ba0b9c806871d092e2b8a457c0a128f62c12189c37726110286050910f14a506ae3c48791024e423491740a1814201840d58ae3171e05da0d5c0a100c20d84575871f057a09fc18981ab1b56196c9004313814201841b08aeb04fe0af438f8303034645546d540a181422b8c2ab8359020622bc456834305be45e41c3888f2642142c27787890f161e4429b86350efa410484682c50e064fe413e86b721722c1c419848b012605dc9128b00814302844308aea81430d0c2ab9371160e4d041b888af115a19fc33b8b0109164fe43e987931fe60cac17d831325720ee40ec89ef050602841769105222232ac2ed932c8ea70f7c243851301fe1d4c82b44098812105c2844ee7a8923bb2770c12f1b351a160c48ed51dbe1a14770418983121a243438ee68313062476b5083a10633a2730c23d1a26135c73051dd84923baa876c9a104f13bfe1208e6c814341b405041b590064e2c2a681b50ca520d636588349a9b508c464459f8a2a155c8769105054e0abc27d45658aca167a6a5c1c3012534ce36086f8934303248ee44018bea15cc24984008c1f26844d3947f13790a466988d33054e0a4467e46079a9a3bfc6a5408f8c0e0874047860ea3c3147c7e491f725c2527a8e6c919164547260e18a98a3630d746cf51a19fc6043c1e691a101aa10d28d0c3cd286145d636093fa9eab2e848ca8b5a89bb37847aa434f8d7e03e426e4349869e0d227c4c63b1f12034a8b9d4470dc945be3448ec0a23318143744d4ba616352a7c1d4cd0d863e0a1d1c52722310d261a483a291cf15542a98092872b465459843498c660d241a78197029a1c7c8d8816886934b641ca83a1034e1ca417b834f069245cc473916f12f1239e8b789930e2614fc8ba88e711ca45248149108a2eb1534375851526ae252440e863b22ae262a8b9c30305ee24c418182f723e2266c499516f867a3b228a6d143133545268b58b56a28746841434f5ba9d2473272bcc191cae07dc7ad44bf87ca0fa425f5139a822014a88ed41104f209cc2f68058a22b308ca2c8dfa86bf113c12e434986be0d24112930690cb4aec432511380fa01c43fb802305020b6a882c51501fe43ec8e850ed8a2a03fca1091d0930305c406489808cc73eac331813a9ad735ac14a8d6c95e721549c9459f878a42042cf84ab0d822bca864c51509f5198e00986629303166c4c05089a26204d2841c2ad19bd055625d80ea817b066c0aa80bc9f1f1b6c6044097a55203447c781910a8e025a76cd2071b5506263418ed882ab041c0aa8fc303120a2406385a11ffd4156266911ca08f185c1834a2f945e122c8414a2f945e124c50f49138922244a821c1dd04c64eaa2d1c26304c2168a050d341014117de0f985f68c37177c30d43b1876247aa5c6c30524b52dfe5bf8b8c9a670a9469941df804e3f9a08ac11503bd167e2939142885f167c21743c7a4e60f1a39bc5170e6d0b4e17b82d29ea30dec7a8457b95ee15ea7ffc4d32271186e341861a9c3324949154db9823e36e2314ce150c51355e2d6926481a3035c0b880d096fb1bec8a64a9f891a265251bc48716cd235e0a6911291431294972484b9bf6478470c483ba40a37ea3fdc50d02ed1fce4e48aad13991ede82c8b588e2b34a476784d71dd1162e0de81bb0666233a2afc4d120d913ee2ab9042833b155c0ce44ad8a3a1b8224bc7fb093a05c20cec19d23a911f628e84fb22e902a6054816487ff4af45ab43d586fa212a050c37b01410f4e95e8b748143076405087f2836b188438c411f8e521c7429281b5066a422408f83ff07aa125c4cb83d31436284450b943328f6411c35f8a0312321bc438343d3836a1c7484483d507fe148c24b899707a6047c7fa8995133e05dc1db863b01f2)))) (q (q (ReplayFast.packedGroup 6 0x22e41a68fc089ef243c40c85ad0b62166c27b902d1146234a27bc59b0b5a0ebc93385b1205a13dc45188e289ef0d0c16f8f1901fa156c35f832889330d0c82c4461873e212a0d2d25d034a0ebc93384610b3616b43628021051614ac00785b1003a005c78c812b0dca0e9c38d937312361314836926e88fb4abc03044618b3616b41d792670d8a05c492e802105160ecc2d4856924e6115424c865308c2094c78c812b074d11862d6925d00420a2c78c812b24d10dbe7758c931da6335404d949084b709140304259925a065e12c806082df37ac6fc82a319f5048e35f828e818f239c2bc40bb82e2126454e40a184b608dc030c16f00c202ec0d18303018e02842b394370e3e4862063c19702de018405d830302460d2c0d180c71eee418479c92770e3e430a0cbc16f00c202ec0d1815682df031c0cb80a11ee61f242fe86bf25aa0ed48208123066a1c041c0835102a605bc05d836f0342445c0ab8ae112324dac8c98ade86df05bc4b3812307020d4405d836f02ae065c050847d1289065e1c0812306a202ec1ba86f702a6499c1d792bd225e50b4837416f818e0b7c0cb84f10a1a028405d92bd0d6e0e040918335018e0d442ab8153065205bc0c990ee86530d64a00416f81764af493385d910d205ba0cbc2df02460cd406381972482028217ac1a10269065e0638123066a0b7c1c080bb24ce4af42ec86b706a24d5c27d81530fa61bac3c9838706a650b40b7c6c11145059e1aa827f070e1e243c8877f211a14bc86f40bb8176059c030816f13ca1c7c17a89e3205a09fc4e08197212e3ce46d542f5971e24ba0b7c0c70a2a4d5c3e485fd0386028409180c726ae1f1c7cf83350e3e05bc35b819d09f6227444f85370dd6458c38991af15b60d4c8838a4882df1c7c28e81230dca0e6c6cd41678176048c1c083508177059c05d89450176031c2b881230696059c0d7806102a624bc07f909d21de02820b3c0bb125e0ddc89790010dee031c28a93570f9217f40a9942d038602842b3851d228220d40b340bb8176048c063851526ae1f242fe81c3014214742b38835066a0d2c03087d30f260bb41c3835302a61bdc8009141285a44bc0b3c51d210a291c36886cd0ce502ee44381230696018419a80c70176159c050850d02de1afc81b816726e2278a0b7c123069652b403040bb817605bc84c81230696018419a80c705ea278c81b850b0a261b94370904713d105be05d82f502dd0c4e17d88b285eb048c07f834b00c242744ba416f8e36059c35f897482cf27cc09180c70aae0cd49f4833113da197424593f90f8e1f2409390410e064ac429984f713d64a3405b81e9298627a205dc15302ce4504870816f0e3627cc198865d0246211c42288430d6e0d2c0308335018e41bc9f480a113da3dcc3ea87dd09161f1c3e480fb01ea14cc37686ef09ee049c2fe9041017602e422f92d520721c020b7c15322821adc09180c7066a145427d925106a650b435b8123066a031c1a580610a2a13ec928835301fe44bc837846082cf048c1a59072824705bc05085670246059ca6282f506ca251217ac2f500c205bc0508123257a1adc0638313111a25a2189c16f01420d9409142f582de0284091856705ea068c8a183288247048c0b780a1125e266c4e080c70626278c9d3902d13ca4d641b0827d00c20d0c16f8359206e42dc1c3431382de02842b3851d106a048c497899b1382211442484cd018e458c030834306262794457835705ba2b42446c55716490c4e0638153203e0dc4965416f8246031c2868f730f9241040b7892f0d7e25b44f283131382407c4f5836100c20d0c81b92b113c64dc44f948878e4227020b7d46302de064c0d1894500c211f60638f730f92410428686bf12da0d0c4b4903703d2259c4b79371256225da0b7d463018e143435f896d12d2413c4a280c702ae0d844b3816f00c10d960d0816c865350dc8cf416f868640da091c0c70a2a048c2a8856721be206c0504123a0d6031c28a93570f9217f4529812302de01842b383650e3e147417b888727ce40a47238de1223505be194816f16d2031a195c88d26ad0ca6194816f018e03fc28a856b05da0e2a0b7c16f01fe048c063851526ae1f242fe847d0a02294c063851526ae1f4c3c987cb1542159c41a834305da3fcc092832b00be1a4617d93b088fb031c28a93570fa61e4c1a18ff321520caa0b7c35302461a4483381232972048c1948a57018e145408c9357067644a40ce87cb0fa6293c35b90d70f26503443f8a510656122c17d90cb149a0f7c23e816f01411a461948945024652e409180c728c225c41a9811328be02dc4bb848b035622ac195833710fd0ca60918a4921ea25a2091c123018e15c43488119065206bc0b14329818e14549ab87c90bfa27c41bf83291b3a05341d5817111d63714a2f850114a6291e2b38ae293e31a4403089f10246031c991896893e3259c091c691024627c456d8ae70e42291a573d2d700c10c4e0ca83128247031c28a81230142159c3488061018e05ac0a08153029a2b9c1ac8aa695cf1a4403080c726462922572c7cb1542295608091688d231a44050856714aa27c438f851d1b82450c41a91831b5529564f881a7228a259c0d380c720b625a2529c1c3014127c6063851526ae1f242fe81c3298a02824cdc195029a3fc24bac9d50141) (ReplayFast.packedGroup 6 0x449a039c7a106920184169949b001e0e4c1ce834b09921e841698017002a0d240308661202e0ee496188230b2e08c47e0800b00e6162a411c4c9002e4b0c1a4834b0cc20e7480b839307721e8403088230b17162c5154823802e0d241a5823300123f042e88661073a405c26486cb023e0bfc9f7860f098a3a7a0dec8231cd606f426b8d129047090448a48219042396c14a8d129043482412082951901132616980170f420d2c1a4910b0d96176c00484c8902b34bc08e8c2289930d24030877309911e86169930d1bb60d2c1a480170d964c34030839d0f42176c885876d00121dcc11989291d460a5433947738b4e498c36245af8b5e1dcc77a82a31e551e861ce82d3261a36cc169930d0f420abc67947a185a64c0a3b9c5af055e0a5478642d3802e4c34169839f07363cb41a4834b1aca0abc14a8f690eda3c3a349c34900c209049058e6c85a70e7c1cd8391002e0d24030834b034628ac75c82e305a616b2339d2091a3116be6b18d39052e35122c5c34900c216b42c582e31a3d16b631e88c88b4b46e4623459d9922091c774459b855a0adc6a24017a61a005a2c5c34900c228ac07c94dc8947190431e8b5088072eec2a74401873639ba148c693252a0a4424589ae85234a544d542379c323ff20ded2a118f5024600a8fc301a1006e8cc8df8802b08dc00d809110e6166c00a88530a2a06f407c88f90a3a421435b896d0b1506f628a93570f962a842d887a11175024600d8237002a214c2cd81bd01fe40ac47c851d210a1adc28a896d119e128c2d68353066a02420dec515036e06f416e82e305220e9c45d83350d6e37841a98091a4a213ea00ac015046e006c29594130b36100404888ce880310042ab897f204e21ca200c6b7080502464148153002a06842d781b70b3a06f41d390ef0d89005600d8237060a225c2cd85570b5e06dc0dc859d0ee62404580805f025a005436a86c515560f7404888ed0a261002048c08721661034619879c802b155c00a809108071afc95e88f881230c1444b81b7037219cc36d8c09010e20a200ac901060a225c29581b7001a06e42d2859d002a23b430c8513092617d42b98c090f3a1f2c02f809121ae456486d840311f223d41db849b11e11dce40a86110daa14ac00d823711da166c0db800d0b3a06f43b9915911f20f6435f882910420a3c4784821837606f4410884110e60ccc1a8482190820d4440cc1e926b9205611b801b037206dc182889718121c6c7704673836e06f498e425784ae01822d4c51505da387a251c1bb037a054c8a344158e3641d2195d2bd02ed007e2ab817509e226b200dc3430b36155c00d801f0ce6209419588b70946213c20a886f06b2040c82c8329257e237a251d4030e4221ba195c01b003e166c1a185572536213c28a90df0fa61e4c2518ff306a6224c17d8de0803f054c0dd81bd2491006e00d859b003e1c84a3a8812803f1454176832b0b6216a200dc59b036e06f400d88af05ba223435b83a68037166c1a1801b107e0bb428a932326ae0cac43587d306a637843c982fb1fe6219a00dc1b9037a006c1a9835510d6042c16d401b8686007c006801b037a005440a929b10da0b7c13f8e97002a006c00f800d253621b43688305257a219c4408859214a21e240ac01f001a006c0de8015253621b43eac27f1d511cce6bb8dab05423772251c4a30ce70bb4427929b05be22da251c387066a128a2d4c35306aa46cc410459b8b52166c33988850e4220da339c1bb037a19cc4728153249119ce96b885f205a23122d8c1b9037a0df61be811305b516a638e85a88b5b1bdc9d445a9823e06dc0de9454852306dc0de82908b3708dc41482370e9623f2148c2911a6114be35b89d489ef20c43994291836e06f41488d00894706ec0db930f2322018211bc23709460e4c1a481bb037213dc7eb827489ef0d2403081bb036e31da251c34900c206ec0db8e66846f0d2403085ab037606dc2ce82370ca61c9c1a48061037606dc8c24461801e06ec8b643b3a3fe09620d2c00f00da06921d7c00f0a5604f409a81a5a04a05920b8d20f20d9045e08183590a1a27ba05dc34d00c1008663f87a6801f003c2d88980802f0d2403084611cdd003e007801702e2128c41c400f802e008400781710b5a16c42cd871b1f22199c37b871706a620ac4139323290a208ca598818802f005c010c1a51029005e0d281710042005c05d856320921c749018199093a045a12dc7d305da0d0c85740bb817620f441c851504b60ebc41783b301a605dc3e490410c7613da1d9c515001e20ac7b987cb1542139c52a881929b2208a1d7c171075e0ecc2b4918684b720e441e882d10e21f242fe904104b649ec31a87b509ef003c41583af1f721adc997425b907220f4007882b105a21c43e490410bfa0ebc417825b02ee3ee435b83432561096e07c90c48177149c416883d107221c43e485fd0a3a1ed200ed461035d003e1a4800f004200742cd8017017613dc925834b1f82096a27bc34900c2003c2cd8fc118ed02ee1a485a90b36196405d8652834b166c27b8349001e06947e083af24ce0c0c2d686c50a5e42ac92c452f8692018400785a9004200742cd80170e4e194c12d834b281d13de7c3859b0b5a0ebc93381a50d8a4974010828b001e13dc46388bd11861f741a186bf1eee1bc46df8da928ae)) (q (ReplayFast.packedGroup 6 0x8d47d3476d846a1db20e8c23503a1191e323806084a7094c03041c5838a018232cc2351f8109461288060849f093c030424d849a0182114c22900c1089e1138060839708d40e5464d8c9a0182329c2350cb108ce11a823284bb0974030464f8c9e01820e3c1c700c1192e325806084ab095403042e5846a194a0d6c9bd05ca06b45c788c891fb0d2403083471d911f0e47e82e4835b26f41728927035a28d43e1834b002e2d6c15d8ba10ffa1c7c42dc36910a51f0e172834900c20d1c172871f1d91139e28880f908c50b96172806116f20d0c27388c905be1f0c9578b5b0de209fc4878a9b28ea28d47aa83870a3a1e243c590850efe410435b885a921f139c46482e500c24abc8168b5a91471b7484244e785ca018427389270612228c54d9475022628d47aa88fb8ace0dec28e925f210a176442786c1113d228e1bd86f116f20d0c1ab814725ae28d43f58e4515b209f41758b4c8f870b940308b7906aa139e9578b5a86a34cec03042e585ca2de41a888a305da0bac9678a3486a308d427382e506a2054c3e18a9a914708d427382e506a2054c8398dc70cf6249c4de88a3146a03fc8158ba10a3a003a451c2350fd60bf40d088fb28d235b2273c90f15360b9411a8b79124e245451a92d705da2d6c0a9836d16fa139c17d83130b1a49b2273c2e5121e2a6c5bc8341122a28d496b8b5b06da054c1768235124e2b6447d887f0f1a2a842738ba1099a159c5518e0d1c461b4437c88a30cd61ff49de4915937a52c4172490f85ca05343e1ce4113790b961728a9b0e4226f2172c8c9046a249c1728a350f860d440a9916b1742367428e800f06611f0e5bc8a3505ce1f0c7ae8b5a8f872de41ac8375068a3aea172c9bd046a06841728b990ad2058c0d0903e85cb23243e182e516b62e840a991aa85cb23245bc81a1224a2b64172843906b208d41a08b091e651f0e5bc8359068206848928ad910b21e2c82087c28caf23f400a852b133e068432b85671086203c397465791fa23e47c38b79133e06842ab8b770d7e195c0ab91171192054c4bf8b408caf23f45bb86bf11f23e1c5bc8557133e06845b6828f16ca021c09f88c912fe2d04295912515ee04dc99e8acf0da21b6c0308657238a50ec0e080e51c6523f60d1925902120c0c0d1813502c6005400b83670ad205942a58b270b6523e6a3a88f591e629f40d6895691e723cc0c981a112ad23cea3a88f3224a255a479d475148a3e1c0ab8a9b111223cc54c8567257a478442386d10d820cc4144829291e70d0c46482e50a1a23cc5388355266621e2479d3e902a62a5485891f9222e2a3a476cedb1a4a0adc6f9429b91da0a6c689823d188d23b6640823d1cb504764729283047a0472475cbe5196231d40d88cba823b397408e8d1291cb2f8411e8c0c91c7313c6228bdf0362314a469c8d32531231e8c788c72531234e38a82491229231e7308914918b133c7d5829291870e7c6c248bd8c5a08c245dc7f705b1003e0078a468627003c18948b9801e4682047c00f011d056600781588acb003c2b244dd801e137245bc00f1f05035600780d49167003c9dc40cd801e033244fc00f15e522760079392912f003c88940bd801e02f2449c00f2085221e0078916910b003c7ea4883801e5282440c00f29cd21ce00791fa90db003c479486b801e2cca058c00f016121a6007915c90cf003c9e4485f801e48ca1ddc00f0775214e0079108909f003c7a84645801e1912425c00f22c92126007940a908f003c8374845801e2ae208dc00f0235210e00792a49083003c85c415b801e056a41fc00f28ed20f60078e809073003c9c34837801e4d923a3c00f0e8d15ee007857a9063003c895482f801e475a3d1c00f0f4520b600792ac8fef003c3fb482b801e4442384c00f0e11063e007818e904f003c89e47e9801e1fa2332c00f0cc9209600790949047003c7cc4803801e3eca2d9c00f1f150bfe0078f928463003c2d94023801e008a0d6c303001e06b409a806d22fa0bfc1a48061002a51a43a38163002e1c9c441944104621d1441d47a19dbe3b041248c8a8b3b16746fc46cb8a0e14048784225844a0182170c9db05c20bac17789f68b570fc430c434d801e159c9c584cd06ce0054931844d0b561b2c1a69223288e3eac8c5810f0e1a4254801938e8d973864329465b9ca62d8c5b8848916f116ae77c86c11f3a159c00a8803069a511c7d5810f0dd24e4400784cd0bce48ca2c5c0151145133e2c584cf055635d2267cdb5056e35b2149c293099e35aa149cce719d20a4c66f458ba10633d2264c5d3117d128e6f68e5d1d5a3adc64185c71bfd10be9ee899c875338bc1568f6086c70d8c68b4393a37a402c145833286cf1c7c1b34391978643a45d64367801e0d247fd801700c200541b3858d283a147431086230c4e10bc73343679e620d2400b85d70ca6188c3128bcb0ad2153c0af8d9a86c70abc95342f3873a0c1a169c00f295e1912118c34900c246441c88d3e80e7003c5ce86530b5618848ae401785a601cc118801705e60d8a00bc34b09921e841a480170d964c340308661258606f4a6e42318f420d2403082d3293608c41a4834b002e0c043304231869201843d0834b094616b413f80170cb601cc26482d3261a0cd41d483530462087c18883670f06404ca354231869201844948e5b0482) (q (ReplayFast.packedGroup 6 0x19969fa87c920820cd429787008c7303ec2858381065204cc19a8a4711ce117c45883e523a22c4404983530f8e1f243e9863b024e41043c9881d0e0221fc29986eb0d6e2b0c5a990cb0ff22d1a22fc335140e282c1f0c63b149903ee285832902660cd421c881f13ea0cfc42685570cca282c2868f730fba29347bb86bf0f8e1f2429986eb0dde1bb431c80fb024e17f46e384d90cba19fc1da8a0923864a341f0845e8ccb207c09989f50a3a15a400a837b07fe19946e3481f8a160cd4176851507ca22c41c091210266155c9fa91050fa6017c3c9887f06a6005440f8b1102ee2b0c17d93632762043c0e289a11059207e00a833527f61adc27d86eb06a61efe42387188a170ca408f8335141a06b407f82ed213a2d5c28592ab070e14c429b878b2642410431d8ad70e05142e08f80ff213a2d5c2b381ad02662c4c00a83530a3a142c38c8665908e4022285c11f066a1bac37983ff169e157431d8705101a1e4c43f8f0515890ffe37a86f3002a1ff426e884f27f50ca61c0912129720ca21f2c3350a2a03fc176917686531c6c0998381023e2c4c4fa832911622c42194c01520961bcc332853f023e14748148761104a199c18381dd11061efc68583e507d21aa41288253103e12f2099c133066a0ffc16f810306b2005481b888f070e142c27785310f121df4162827d108104ce35d83ff026602ec16f810306b20cd4a019059111e14c419486b71282283c95e8b58928304cc35d83ff0176040c16f833506b2223c298940320b2050481b83870f120ca435b8791211a15e423f8f9f273a02dc289894115b2418c56d4ad9a35643945a34941865624ca1ffd02d07fe04cc05d82df02060af41c08015023e28348158b570a3a250456c81ad0e36502482593a50d8220943328667295e342c354830704a2094c0ee881f903e086256cc11f026602ec1ff8a0d05be040c8158b5706b20cd4955853126420ca431d8ad78d6e4fec5a74941823e04cc05d899087ff0b7c0818359214e04cc05d82df02060d6408f8335111e14c419486b70d7e0ffa0bad2bd0ace0ebc94e86d1108e1c42099c94102ea2b7c0a991ab034214ac56c82df02060d6415e833521c643841ba8d9d29164fa46d78bb502660164447838720b21b6c5fc8d7d0a621e446e1908d03ee15e456b848b15a505d6570894115b20b7c0818359057a0e0419a90370aae05d4194850b036a1adca044ae195b20cd4a014adf8702448256dd4031415210642083289283250456c8335202214dc298810305be0ca43ee8a2a92830e044b487c115b20d6419a810302ea0cd4a01894095b30e04890810306b2047c19a817521c606b2568c01b05460a8467d4ab98d7e0e04890811f066a438ca3381ac954725a43e04a9d8e361c4a54dc52b0275295e00a8251278e191252ac66f107e47d2356c5150d59294e11393e494a31dcc1194a4f921e116a424c67110912926412904a90831adc4204a33a7ea414c43f4a2ba57e05da2fcc5b70bc207dc2fc4a258bae0b9250dc281004521162ed86d10d9a086c01d8658879f066c42283ce93e7175c4f949d39cd63ba41208c908e2b396c7518241190106f60de8714912b031444a491b8b760fd42ef93c090c72ff46d98c5d0422080c6ea8dc90e7235fa1cbcd2f1d520a8c777435b8a3a4e420dac1b50e42274a19fc1b513a61c844a041b5867e286c0da834506760d6a0dac863072e283c0da8a330eaf1474869908486b711f450741b5872e283c23e835b035a06d41cb8a0f03d2246a0dac35b035a06d42b38a330eae11f482f8a0e8eaf1d5c0da8567146615a41ad81ad123728ac5264757867e0d0c50d41b5867e286c0da83450676246c50741b586b606b43ab81b51466417c9ae8a0e836b0cfc3ab8a1b06b606b48598a250a264d5c3e3877f036a246c507814706ae1bc44579335111906d619f8a1b0eae0d6c0d690b3144a144c81b88c90a3a20d41bd81b51cdd1d5e19f835b035a2924a288a2b1b7a44845268a330a3a20d46b9875706b606b419f8dbd149a28cc890886321a63762526cf730d7e4caa524c91b141e0e5e1ad81ad067e286c378888d0fba1adc4ea8a3286b71d2c4a0433f8e5206b42ab8361141e0cfc52488c912fe1adc35f871f200e28ca19fca4911920d2419f835b149a005ca288a2b072d29364a08569149223241ad8309034e1c7c13f914d071e3c0a524cb8f1281291e5a08b591162283a11ac235202d28d611a94dc93e708d47ec42d3846a50f2039c23500e501861698060876708d41d94237846a08da45cc8b900c110d621a806093e308d455145658aca01820dac235036920d611a8834916f22dc030435f86be01821a4c34900c1165611a859493df08d485d4885910a01824f6c2351ff51efe3df806093d74d24030485f90be01824f4c23526fd20ce11a88329223244403041c9846a07224f2c23521f9278e8bf806093b708d48da49c1846a346a4dec2352345029611a80a4935708d4843499b846a33fa4c0c2351cbd25de11a93108cc308d43304975846a534a322c64500c125c611a8fb689c308d4270496f846a3ff23f1c2350fc5056e0ad806092d308d48394967a5ba01824a2c2352215163611a858c925f4e24030492da6860182493d3bf00c1246e95b8060905b20b403041cd846a073248bc23523fd245611a8fa8921f) (ReplayFast.packedGroup 6 0x1c43d1845313ce008c2b286cd0d62107428380f08acb1ad46ab882301b644722b0c11f069202ec26f80fb0ab2122c0bb898d12a24654873893a8ab302ec08f834906da439c0bb8511927e142e8ca899089bf26742458998894b18d4252856909be1474360900889bf137c0bb44f58d82420226fc11f035a0cd452644a58c6a00541a480bb0e4207bc2b284a51682195c5bb86f1069e06d2252c0fb11e6205a1c2c34908fe047c32785d50ba60e145bf8291010e02ec390885d07a203ec40b83e5a89a0f7a1e8c11f04da0f441efc373090a0e021e8d2d109162d9a136c1ad25a22db204fc6710cfe047c04f864f0ba6172c83b8b7e813f19c433f8015023e0d2424b90e110ce027c13683d121462d021e8c11f26a6122c59d902d163109b653d8a77091629f204fc3490cfe19c400a886703de214c13890e1092e11fc08f80fb04da0f4453082df06da027c073808701120c1a1e8c47f0916254452e8a6b01ce021c99189cc84db11fc0d688c914e24c8c4ab90e5067d07be08f865b01f607bc0d68a87090e2a520f7c11f03de0e042448a8483df124c2458a80813f19c433f825104a6005408f8ca51cfe027404f85b50c9e17545bf8f2507e24ba204fce170062125c429826d03de09c47278cdb013e1cfc7f343858c9e4a045bf4381823e2a4c07d8b7086e7047c54680fb16d50db608f895501f6267216bc31d13790696a1d80fb28d504ce157947281f704cc07d814706ae0cd437885570ea104ce07d92d7023e069449f811f034a03ec0a38357066a0b5c51886bf0ab621e43c28801101a09f43c98f9f026603ec1ab833520760e1c07e82dd21250b5e1c080fb0612448408f82d7035a069409980150a3a0db40af83731452204447d810f0fee2684529437381f604cc00a8d8d10023e7c81d80fd11f50db607d811f034a0b5c0d6814706ae0db41b980eb01c6126c05b846b14522aac6c680fd25d50dce08f837306da147416b801501d643bc93085b3079a0f4425d4373a3c60db628e84cd026620142b3851d101e00542d9816486271c6c52a42d7a97204ce0d280fb0266047c96b89fe834b04cc08f82d71306047c1b681ad02660b5c0d292bd1662131c07d8357066a1bc4189855b10f2200440591370f5e10a41b9898509be2c8c1da8ae90eaa2ca49ad93ec86e704cc16b811f034a4af459880fb10f220343c9833506ae051c189855b0f0a0a541c2436d8342069495e836d09624ddc8df888686db04cc16b811f034a4af459886bf02660b5c08f81a5257a2cc4594855903420db43dd91bf23990db640380fb066a47520d2c2d701f604cc00a811f066a1adc1b683e503420dcc096808700da01e441e81a50e8e2c8c5988551165241e448c437385ae03ec0a38357026615bc08f81a106e603ac9bb86f1237e2ca459184a50aba2cbc1ef84f486e7047c0d6836d05ba03ec1ab833502660b5c08f83850f16410435b801527da21e4594883116610db616b8133023e0db4366837313060684a45908924e22ada1b9c36d0b9a14ac00a837307ca068409e8a8b00f2168499c86c487cb047c16b813313050dce1b686cd0b9a00543008a4886db0b5c099811f13060dcc08f836d035a0b5c0998087010a2c8c9ad8ab70bea3ac21b9c2d70266047c17a898286db14ac3b042d786f60b5a194c22910550c5617e810b15350b5e722827d01f6051c1ab833507121e243bf86f1062905d619a92fc82bb507c16b40fb82ba05d407d810b05fa14ac1b882d9297a4d0484c86f726ce02ec9cb93e9131e0ca47d2860b0dce266c63b4329977e2edc15585c88627047c35b86bf257a2cc20bac15d0dee04cc08f817502a602ec07d831306a62a743e189832356522c598935b27310c4e099811f02ea05740a980bb01f6260c099811f2356522c598935b157105d60ae81330dee0ca40ae86f7017603ec0998015066a18f400f8a4d06a61c6432e819f27d22cb442392bc82bb03ec18994b1002a04cc07d815d062605d40d0833516223dcc3e991250f263fcc55743298f8223220bac1a102e90c4e07d813306261fac4bc431392ba057407d8133066a0bac4bc810b06e6264c7f9838d0f2226348468f7310e205dc7f1898882bb047c07d81331626055c08f80fb0342264207dc0fb06520572140c2ed290d05760ae828105da521c05d4281850202ec0ae813313fa4d0484c871b0cba0cfc0cf93e914590a0605d815d02663dcc3e490410502438c6a6428182ba02ec7b987c9208222c4a119371067d05761f2811f0176054c2858a31268219dc32e82ed002a047c19a937127d206b45cd863d22764b242b086b70f161e3c24483130eea17f482087f117122b540e084851a9605dc1b6815d0956149c00a811f066a4d049b8865d035a18f49b4824b0d1a1adc10f85f30dce451c1648281112e532a285c11f0176142c35f83e5002a4dc49a09099035a197433b863d284644ec40482dd05d61fc44f0868d03b20c4c2f98845042d142e19a80ff05da03e428890b487cb04cc08f89ff295a2cc2194c0fb13aa1b0c360858a81f70cd4194850b01f618e41f2833f140e18ec24893f90f9241049a587b125610f961f285150266005419a93f50fa61e4c33286ed1192147493190850d6e176436084fb0dd620da376c3530266005419a887f0c762c3c55f88fb05f6147408792f10771)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x486c2e980bb1c2a05844dd83de885f02ec21782888097012c05d8287051205842d386b3075646a2025c0bb06f2044c42a8095013e18d400a811f066a38540a690e723660584a2f8fc528c2032c21b854f0d660a34118864500164d8c2ea85cb25de1304025842118322934a38441b84ea09cc0bd913e87bf38bc7b082b71abd0f3e7888e0b056e34f21e0cdf31db60ab47574395879e03144b14095a8ea0dfc1ef841b01760534062811f01ae032c31a80951c2a0f0485e81611f8a10dc2a786eb135e24fc1ca817687830a2437991f125da1a5c38c409588f20f041ef841b018a047c06b84bd013e0254a648dd0812b11e41e083df08360534062811f01ae12f499f809f04a2094c0b08d430122010404a820904ea028c201870b232d11ee15082b71a69100e2a78403179e0a845ed447987be5074217c8f725d9106e0a685770e42053405d83c1013e047c1a4837f0756064425e8f39133a2644780898287bf09441ef837f07cb053400a8279032209cc28085ed001d0f7e2668349029a159c7e280152946094408f80c501ae032c21b816525de248ca22817f0ca2147426690850d5e192c9f186448783027c1298349017623dca3a8527029a0f04976941d023e0f7c7209461098223b21efd2ed023e0a24390837f075613046a183071e6a165c6e692810a0e020c048945e8783159c28d9390872b157419a86bf0e0e106a0dacb13072a27fa0bcc11f167e286458e82bb16e9027e1e08179036a027c23f811f069226bc1b6864d035a4b7c08f834906da26d424489a721660dfc2ac4179878205e407d81b506920f7c1f282d9129e19344ab43e5878206d431a833507ca02ec4c586f127c2202c84693f528ea24e21f2c3df02f203ec0da847f0c6a0cd4217848b017615a40a684a30de24f84405908d27ea0f9449d442f836a193431a8335017615a40a689930de24f84405908d27ea0cfc1f2c19302c90f7e23f91e9078205e407d81b5013e0f7c2b087b3129d0f7e1e0817901f606d4326894e878305e407d81b5013e11fc31a833507820f7c24883e5225a431c2a489570176252437893e110162034846879327ea24ac24f894305d6426c9aa894687cb0f7c241817901f606d423f8635066a254405d84a30de24f84405908d27ea51d449d43df878210e40da809f08fe047c1a4836d218e0a440da834911ee0db21e0c1b502f2047c1e0834906da269c24083ab13690f0607d847f090612344d191e9129905e60da811f06920f040bc8a9f133905e61e08349023e027c0da8635133a0d2408f826d08fe120c2aa89991f0a44b405b84290692433c4a58015066a02ec4c386f127c220047cf913702f2131c4bd88b902ed0f061a4811f013e06d4136864d132d09b61c0826d085d0e064ce8491133d09b613683130f6630cc5b6431389be267a136c1ad16d61ecc26f41b5813e047c1a481b504da0c4c5b5864d27ae196c1a4811f017642cc44d8b3f16ea465450c4313836a09b404f847f023e0d2407d80bb112a2a34537864d27ae1bc40f790b311362a5c46089d084db06d404f847f023e0d2421c826d01f60c4c0d6848f112a11fc08f83df25ce2a12189c26d01f606d404f847f04a218d400a811f066a02ec44a8a6f0aba1bc41898705101a1e4c1c080e701d602fc0af81a113a20bb48ca838721362a5c1a98a61079a3ec48768a570fee1ac40784381802a225407d811f066a490c044807d010e290c2d989d105d6465454b90ef01b64fac1c3431388fe0d2404f81b504da03ec44a8439023e2a142408381019211e423d80e901ce14f427f811f017622540d08a6f13a24e7c8ca8a9684db06d408f834904da0f045b1848f035a0054189426d836a027c23f811f069209b40d6848525ce2dc2136c09f08fe15ba0dac09f08fe0d2444a81b504da1234248848308fe0f9407d8a8725ce2a521f2c48d092211fc96892e716c909b60da848d090611fc44a80bb013e18d408f834904da0f942b283c10adf184438d86a88acb032455680e901ce2cdc0d0805f0de2167c50843e594ee2ab4539426d912a0cd407d826d0a2a4f4c44a84a3155a299a136c26d03421fca136c0e901d603245408087139906d623f8895017618d419a81b50c9a09b453486f127c2202c84693f5139606848df80e914fe03242438a8884db06d432680bb0c6a0cd41a480fb16721bc42ab93e1101642348e88a13034246fc4508a3716b906d623f8895017618d419a834907ca09b407481a1036a14542b280fb27a62d022b2c33527a629c2136c0bb069203240f7826d14fa2a3c859889b102d09b61a480c903de047c19a80fb04da42cc5268b7687cb11fc44a80bb013e094431a83490926122c2b280c903de0f9407d83d1167642cc44d8b6f232a28521f2c48b08fe225405d834907ca128c859889b152246544e64565912a0cd4074827903420d4c2b2856f01f63ebc4e6456f9676285428a93d28acb4f547c28a1d14fe52145a14561929a124c4ab44a5826206ba251ca6b112a26321c2c4cd0a3a204443542d9823e137c07d836d09162542079c11f148603ec566409f869219fc338809f0e1e1c2c31083852436005483684a522ea158439081ef07e211fc44d843909a2094412983490aca039c075826f02be114c21086cb01e61b3436d82d905c2128a2b2c5690a4e134400a808900fa) (ReplayFast.packedGroup 6 0x14a02ac0550096014c3258251002a0d2432288a903f2295c0ee9411060e0a2c29580ed2005015602580530c96005402a80b5117e1ac4030851d0c8a199c34d81e7288e159c0f292d3273d079e029804b016a005432586b10cce191445f831912ce295c2f7828b01da2aaa05ac053013e094c05a869f078102d61298f3080ab012c029809f04a6015434e869b00c20ea479440618c96005445f86b10a3a018202ac04b00a6192c04f8253002a087402a869f0d2e02d449288bf0d621b3c32281e7288e3eac93181e500164b4c84541e780a60054322804b0632259c52b81e7051603b498a40b584a60f0202ac04b00aa014a048c671066215fc05a871080ab192c37486e30a3a22fa025c05304a6015434f8ef90416094c02980550d3e3bf4029869f0d32192c0258251002a047c1a483cf04f209dc04884768417082c02980550d3e1a64325804b04a6005408f834908ca24940d08711094a5384412420b80a6015434f82531df9026609780e1035d0246436871080ab094c04f8d4300a6015404886d10ce21aa2048c09f04a61a6c717869b013e024202ac253013e0f92029c09900aa014c04f825307ca1b4436b8ff4818f302423d409980aa014c04f82531a850156976805304a60b6c0638055013209441a482f504f209dc105847685eb015436a83490db6031c029804b04a6047c1e78732818f0154a3e85cb25da014c129811f018e131420882db0db61dcc23240c780aa172c97f8a8b05ea015497f80c7060a2bba063c05500a6094c00a92450db610da02ac253023e01540638305171a365c26240c78132014c025809f04a2094c1a480c708be120494e87108903159c266815f25de3f1a22fc34904a6094404f804b00a602640638437a5da507423240c7823e0cc406382790e320f3c94e4183830627420f1c55310c9031e31a835306f610dc36886dd210a078c07d8179018e117c23cd2511039117e07d8179067e27dc816845e83c7047c09681e3138a273c4d989d083c70cd49f98182825b078c4e3405581324bb4029825104a60d2402a827904ee04b416d8477859a0c1a21bd2ed05b504b604c825100aa09dc13c852b25fe047c1bd8059247e150c7d181a101c5015604c92ed00a6012c1298349086e0b6c17e834904a6014c976811f085e012c04c84370a520b6c97f809f04a2005402a827508f21b441ba92bd08f6302423b840d025a0204260850909a6035223dc0f308f603ec56589b3157511ee52089b3147511e608f842f0a523fd221bc11f25da0f3c21b830705b510de94e8dc6879f037c0d742db9df20e9c367834d2839078e532919514f1060e08f8a97232a29ba054ca41147646544df409980a6094408f8621243651f42ea85d3013209bc138842f258e037c06e8183238a0b6c83b92130fc21ef41794099a436174c2ea862128fa4bfc029825104a6047c054867f097613041f890770e1e09cc0f180e30fc2140c02d81ed02be05844dd809908f211ec6138bef1852300c26b879e83c7022491f40a9886e486c2e992ff00a609441298015023e0f3c1d380a903c613da1e7d21b0ba64bfc00a811f074e02a41e781e38e1e078c33f827309761b7426080e316e601f416784d3004502a60a880a8886f486c2e985d50c4251f4029804b04a6005408f8349086e06bc0af80e1008219fc25d91c50fc203c47f5809908f211ec35c8bee88f700d423d8cfd1892525c69b447b88f60adc64d94971e1511ee6318e091c0a38040558fad29a111e65f58479053e0a8c6fc447999f60a846b0949718a910de33f843688cb13dc1e74437823e0684260442fa5121312201c5e50bd209d2029c0bb080610bc05d804b013e09441298349253a2b749768f9d21de13241bd828d021e006494e92ff1c2a005444e871902ae172c32e867f099e23fc16486dd04e6142402980b707ba11dc079843708ca031a23bc79d01ba302221bc9dd15824654569442f81763854025809f04a2094c00a811f069210bc97692ff051a057c0b0801906f610dc44e8f491376172c13a827905923fe40d780df078110de1bd811f086e0b2417e827304ea06bc90d80df0ba60f7a21bcf310ba622fc28e834c885f02ec201d2ed0511060e13a8ef7243505ee67b8d768097012c0bd818325da02ec77d8288830705ec0258253023e0d24201869d0d3e02ec70a8efb288e0a1c79c8019237a11dc531826b01ae12f40c185290dc1060e0c183071e61100e025809f1ba61a6c340817b009602ec04f82531df6511c14391bd08ee09ac6b88403056e344462885f71ab10f961f28e2d1c060a8c682441b8da2350a201ccb51eb217dc72a43e588f63c1c14f8d5c82f7012c129809f02f6035c062811f06fe23dc2608f491ae2368c1508dd08307086400a811f097a466c293840d10d505ee025809586fe3792025c09504a2012c0ca837f0c6a0cd41f28a4d02ed032e71780919abe0a7c784404b81ae032c8f38253013e012c47b80c5023e13046a1817b030602541288349032605840488403124a153a048c091018a047c06b84c1019618d42a286eb1f8e17542e98041083609d44dd9196883709bc1048307264a0cd436e90851212031a025c251002a012c217837902260b2413a84370c96199c26886b302c2106a21bc11f085e0de4128804b059209d413980c5258e05ec065809f04a6)) (q (ReplayFast.packedGroup 6 0x192e32580788c2318446c5464b8c960e7432dc72706cd192e1a488c30141063e7b88507029a15a4216902f0e161dea066d1bd019a063a322c241193d0b9631382e48c7313fc280805c8c27175c32946119b0608f462c46019fd2072c0058fec8bef3b248ee8c928bdb0ecc03c45b98906440a2cfc5150fbe4fd20f0c1e122b6071c118458d814e479c050458b868a11f22bfc14d297d15be2b387e88acb3e442a4871b0cde1a8c23a921f1101157e38e87108ab31a1c48d45459bc222ea0d2c017034914a628e91588a33165c3b9439386ee0e4a04fc015013d109e06084268a2306ec24b44f7810e4de211bc237007110d61ef89c0882306ec2084235846a0932067c0cf0869122663b8256861b163401c419b92de00e203cd19104a901b60d0807900da16cc0b440bda1a2409c083819b1ee222cc1638163063202f212ec4890e6d0916122825c801b0024006800b11590c2e185830d1d35138648a891708ad137e0e2825c89bb31646c582431ad1120631384698b96194a22fc977049d100e4a287e3293a00ec2019493284e117c0f68d2909020b4c3408613087211a222fd493284e50a4201845f0fc6527414a84dd03da3a8c74e848105a61a0430984390fb63a8226ed4932852251401d8c1088d3349c5f687db1a450b8e46482e3067d100e201845f05ba251401d80090fc622d423484e10436137c26e44e184c60cc4234c4692241100e31a845f10421ac420144df8d9a0b743498c9d052a315a26ec9450fc600ec22f82dd043618d4a4e811f09ba04d40d0819302c2184c30b93df034913763668613102a18f419f445f8fc607b44a2803b004a527422f82110da213747728c2300d63b4a26ec45f0fc6080c3688e4c8993498ca13406b83661d9c39e804707f201aa263cc1d1d9e0836724820d1dbd12f66918d0f245a349a251cba30a9d127e5e2854e88bf117c75c839f1b1111a64a28009293a176c1a58a5088bf117c4948eb90bb6448418d87e3036e224c422445fa93a120422f816109c21abc3e0445fa93a176c234845e8903514423bc9ed11de5072234c5690ee6194a22fc1650fc6117c18081532241117e0af8d88886f0a546c344118bca22f2201c4e10ace509a1efc20f2931059e19b8166875f11a431543a9a26204ea1a6d4831fdd0c7e76c8db685b70b6c7598ea3052a34a216dc2db05ea0a5469586831a4d0bd675886831d690b6e75286831d410afe1828ff88543044c79c42858dc61d7c37041b5823e06d2141c177132a0edc4cb426b823e14420bac0f902e9094e19a851883f307e44a1416f82de094c68e82a11a59094e14f912284a31d6c7b5421d9bf634bc15b8eee84134d3492b8cf483f303ec4af41e7823e077650b8a0313662862082ceb7016a43cc60240b5a2e207f46f6409f83420eba04cc11f05da28bc8b340538f3a11ea025cae521fd01060198cb68073012c323864f013e094c02980390db61b341d383c10176385404c86f30e1a137414440398096193c3268053013e094c01c80bb00822494367834d283a22fc3578d430133026402740418ad20e9c1e086e71c2a112c28080410e1a0dec10e4041874e385402086b30a9e02660a7815f1189010600a889f051100e600a804b0c9e0d24029809f04a2094c36886dd27f601041bd803908a2112c05a82750abe026205ac2c903ca1ea442f409986f6005413a870b20da19ec33f93a10a9e0a0c1658509029a2dcc06340398692012c029804105f60dec36893fb0dba00543278439013e094412983e505920b2c05a82730f3a41b42688283050a142423d847301a20fc41e480388083012c02986d1002a193c04f825300821c2c83693a109a20314476804f88a20afa01cc03918d6379c7148e2d1c4a02742dc83be807300e40f38d548083012c1a4864d00a61b449fd86dd002a027c1288253023e0cc4020827504ee1c341bf80c7009e026408283e508d6037457e41058ad20314a2d90a102ca006406d91388133005402785f10a12217c79c86b4809f140c26885f110bd010602583490c9a014c19885690dba1b4400a809f04a6047c020850309a215142a38e1510be1c640b283e503ba0dfc1358477013206842278af9289d01060258053066215a436e86d1002a193c02085070bde016c42f882504121ad438c80c504d64d7c2a784531f4a112c2104041809615a402986dd0da2005404f82530a123ce43d483e510be113c0ee82f30262013c08281650082054491340559a86511c1e040538096193c129801500a6114422581f900aa13443598497043b153c062c31f23490156025805308a2113c327834904a6094404f864d00aa07e410584eb1e62005442f88a90bda09cc33e85e50bda005408f94530a56149c26180c5017e030406e82190082031c50d830684171ac4a1f41f9889611442278465124a50fc357854f02be3bf2063c219018d0156025805308a2113c327825300aa1194a1f86af0e21015602a86b30e210156025805308961144227864f04a2094c00a885f287e3cc405a88a90512100c18f8321136e1b82029c04b0c9e027c1288253002a485c7178d5f056e0a7c7b08f09117e43e43588aab10be22a42f585ef04e9012e04f8253002a014c325804b00aa1a5c33386990d620f7a0f3c2b71ea502d616482c704e9018615b8cee80ab012c02a86b30f82) (ReplayFast.packedGroup 6 0x4bc28381af01e201f47f54247a8a216242e989e8847738ac11d824706c10dae7488de91a32527474282af054639ec73983df181e0dac4b886011d1a0af416494d11c7a1e5c2f081f71f9648e21b5c03303da08441018e8d00d638f206bc015023e053406b818b1cea130c1b584c0847731ac659823b18f9178e07c8308805b0fe42dd893d005916565c987108b231b4438982670e2116262a19435124a4f6a2c2cba71779157e2958305223109765b7825d16c1156600a86c10d862aac1f6c3ed04610aa6001875c853b0a7415482971d310a7674b829d1d550aee3338c8883d301cc0f482bb1f9a05da15dc2bb130e20a43ab42bb92f607a4184899d057605dc19e85150a5e0672292d4af046107a64bd81e9130e0cac4ce855712fe51d44a541e98a4a058c195899d0326252c0f4899721c626744cf8f1d0f924104971847c8a4b0cac4ce80bb0a4a064c4a590e303d2267c4cb891326d1149605d832b21c6267c9b4880b211a054c4ce90ef02ee143411193e906250fce1f98fe687d73dcc40d830881ab03541f580228a4741540bb44fd80764e1225fc375260d129e71a82b31ed1112e17e828486d3159c4f843619bce090463542558ed21e1c3b1879907f2164431f85f8832f2cf48b58b0a82fb352431886e8814330540be8c8480e7158c039811f014209120b8ceed1dd6186c77240a18e3a148c2c2874b014200541b0811f0bb605c437481970abe21a42a686f31e9e080c4419157097d065e050871d0bb601cc08f8b9304b105f67618ec11992458475e41718142176c38e8073002a047c0b8860510d2536c12c41718142176c38e801500e6047c7a787e3032e1684a6d8868826351e4499407380e61c74291836122663fd2039c71d0a46047c039813104aa483c5c993190abd04c608f9319002a05c409887090a461c7490787290e9602842af884706fe125c292817706d20c241768fcc82e30d8429f85e30abd04c638e852306c216140988ff5089e23ba098d0490e3a148c2c280a105ba05c4907874b002a0d847fa941d094e112c2d086f30a9e446c0be849702620fbc0038fd1060a0da61b4830901fe04044a3413185ba1d2c2918509026203f41b444f5938e27dc8168a0286d305dc815830882e31c74a538523002a13440b840738e3a148c907836100e502867c694cf002a0d8438e8523023e0da427a82110c0a183417d884b10d20284415947b09a21ea4143866500260fbc133913309f902863168621014113f67fa80a089eb3e1c08f871d06c2533c1b484f5294a3e3227ac7171fba1f9c122436986c2533c3058603002a1c74425886904ce148c2538ff5023e09621b0c11f26321f02184c361126a0da418490e311ee1c6c499892b035e0cec07d8dc086130c24498833f06c224d41b4893f09ea24cc19d835520fe3e7c847892b075624ec24593f9268e1f4a27ac33f06d224fc1ba84f486130cfc1b4893f06f60c2449984f588fa44bc9f4865d033e24ea184c361126a0da449f833f225224e42b486f106120dec40987dd02ee0ffc3fe8719269e20dc32e8847127613d4a37848b126e4fe428987c7172a049c31a937b25190da61b089350e3a51ec29194431266162423f833b12560d5c816893106f636e21b0c4fd06c224cc1b4834910261c7c9f386330e26214c49d833f0a7e226481487fa89fb1ca449f44238a8e1ffc2d9432b8d6e1afc195425d85de0972161d06510f228aa11cc239099a0394161949d0a8614ec01c8d5b295209341a48fc9023e17740db854709a213f436286e721960c14101941102ca06bc13ad3a106fe09d2161c239099a03942a3915684730b0c01d8239128a0f7c1eb423987e21344269853b13f2317c01c824d177a24b414681d1053608e42e084431bfd0b0e27e850308460b0c30b897087af2efc5d682af17910b0e29d854702d613f428184230ba20fc426884cd09a624b401c824d051a1b145de81d10472170414d809d201d0a6e5d28bab05462ea211ccbb317ba0a8c5e841d197b22ebc1518bcc831b0634313834903a20d2c3a286530bae279411c839b041108e60c681d106960d24313865313ca175c3a283a683a307440c686270692194c2eb85d3058507460e8834918f20d240e883a109b907460c686270c260d220c6c34907ae063411c80792632074414d43d787ae08e403c818d263207440b18e831ce234841d082951ced0f5e1eb823900f206341a4931903a20a6c64241d186921db48d881d087af08e41a48079031a058c98c823d0e463b241cc8d9f0eda49a21c7c69f0d361a5c1c780331cc639942ac8e68871f00cc11e8ebf1d8a1564760418d84720d2403c92c301ca231c0c6816285a70d242f6830119060aa41578c4c84730d241a582d30472175c20189170cb2002c180828d06c70d8c68b8ea7052a3ada17bc3630cbe328a11cc34905ee006c11c838f056e344a1c7c34907ae33e211cc34904720b4c1a5801b0b2a32f41468cfb00160abc1c789ee8b2b2b441a443d7855e240c1c7c39b1a7d08e61a4823905ee172415b8c9085ef0d24169941d0ace066c31085d30b2a0d2c00b943f05ee0e6c9119021051a002c1eb42f78ace52549118301071e0bdc9c6465f86c6197c14a8c9a8cdf2ee42a746679d7e090c6f94559887e15622f8d3f10be1199636f850905963ce20ffc1ff1209))) (q (q (ReplayFast.packedGroup 6 0x41c1d4429b866e40c2048c091003b1b6c00e86cd06c508360d0917a83af06842b388430a3e203c09a41cf8d362352051c1d71b110076366801d06920e741a5820d014608d409cc59d077237b41578cfa81470074106839f291a0d2204fca1901f62742032c5cf1fbd007615680bb1c2a1b6c36c86cd014603b42f3801d00ca133c00a85d1104a371a032c01d055a02ec70a86d9014603b428485e700721c6c36d86cd023e17cc062828713aa004c2678235048e3d6c0b282070c2e15a413b83ef085e0324032401d855a02ec05180ed1c2a00e438d86db0db21b3404f8139003a0a24359871906fe057c0b080bb1c2a0a24359854f0b3214242f38039023e06bc0e7829b0912085413286190816039a14dc287002608d47ad82770c2e11bc1f741cf84be319c1038256803b1b3438d82ad0176385405180ed0072027c4ea86d90bce1b6c00a811f039e1bcc38686f510722094979882b0ba2173c7d284890b46007415580c908f601060ee8040839f028c6e3418b823e2cfc8ca8b7481db03b414d8f7f0e3104e636c89d5242a35240b080390db6047c875813901c20aac1e0409f9c2a1b6c36c86cd0316352404f418b862a3ce409d409f8db6058404f89d50db2047c90a812921d604e69ef84c506d5028e15680bb1c2a00e438d86db0db2047c2f2870f0e16028c09c816102be12240c5839104d2098c33f89bb039e06bc98982871e723ffc875813a839f1b6c0e792f30a8a166419280e10e910c9610a90050c31073e70a86d9050e3ce4009850907de43ac80241398db6028c36684ce815f04e40858f3881470ab4385870f007202ec38d86d90d9a275412380a3015e05562b493b708b502be36d8d490db21c6c15680bb00721c3c38586cd13aa091c0518235023e17cc0e78155098a0196307806518b637446d88033015d055698d8154839f1b6c6a486d90e360ab405d80390e1e1c2c36689d5048e028c09a818b046a185c0e78025064a11fc23d8d8903bb047c17782eb03b90c964ea8039023e03ac744832507c60a440578dd08147062c6a48e1502c2057c314854f07ae028c20381cf0fce00241d782d0880f08d49d143d782be058411a85d10bca385408f90a108ae0f5c30c84c3040e0a5a1ebce15023e185c20584ab1eb6042c0d74247848e3f220c5ce15029a0a84284818b28be05842398aa90816101c22b42ad8db6448418e8319225e1a540de8488855700d41eb8411055a0aac696441188223cac6518f2f0b86190a208c5c7056e166c6a3864318950f5e01a841107ae31947098e110b7e190a208cc6f1c6e38cc71385c10c850f5e01a82af1886340c6838d090b8a190a1dcc2b70b490e9e6f684cb1a3d0e46603825686d7183c1e040af855e31046718cf319da027422180af06c31d0c3cd8764864b53246da42d7813a289c91e42d188ae3a241f191a685370b4479c429781be09ca123c6171f7508b601380aa837b100c0de420d873a1a6c1b340419906331c75b8d1f1d5a3acc221804082b30dc49a086f908224c1a00dc567106249144b9872e802f006c00b8159041a448418e8c76841b056400b801b073e31dc1a582d7034b2794288415982b2005c00d92230da220ea0acc01700360564890836118ed056600b801b07360e9c63b8017063a47048904017803605640d2801683af075c15782951d4d075e69682971a3906961cd949d080606940dec92913a606c61579292834b0d2c0b08a4e82b35274201801b2242054c0b084eb00d60c6c18e8325034a0a6c897854f064a0c74a4e8403002a08b464893a104c619fc315843908ae1744a4e815911c606c41518c9682b3527400a811f01c20f7ca4c803b098605649f781ae8363238c64c82a3192a31cc9168be2834b448400d840302c25274275806b063a06f40d28ed11d4e34b422182951d6e0f7c61081d71c9606c40e88ee283af527476889db04c23b8c8b08cd2834b44840b0801b08065274275806b0636075c89081610036100ca4e84eb00d606f418e831b023e0cd40d2897104220ee4106946d146a50ec2d682df24810836890801b08060584a4e84eb00d60c6c18e897104220f5c1928153002a047c22b90a12982174406f93a104f50696890801b08060584a4e84eb00d6054c19281bd045a0c7400a811f041a0f7ca4c803b07ae05640d28457214203840d793ef098505667e18158841b083415184bd17d9083674e8e3f182248b475041bda242006c2018161293a13ac035831d0379075e131912e837b3ba469482a31d4501aea4e8403037e274c12392a100d619cc1b592a3055e3acc1ef802d183a0744106406ba93a4a8420189d3037a09041e18d130f2e0a8c1578fcb1cb624a41ef802d181a38ec03589710c02399415e81d680d70f7c606949d254200cc0f6821100d63992123c40313a652740de8c8d188e321c41982a3055e320449483df005a2f8463881b1191607461088970805b0b2410186008037091c890801b02a6058451289f32582100c48b949d0df6189401d81ed0b0a0d8c1088fc503a2127c5e384a30722177c0164585a2420c64897424787360d9a00dd451087244840a98161048e162400d858512ea27a42da85d502de0c8402788ed0b9231846fa8de31be202741fa92288b930adc2e44589a242054c0b0824706c30c740b740f1802a047c0f78421083a) (ReplayFast.packedGroup 6 0x1ac238846d1246018a035c015023e46048ed806301ae020c2614063a2420e4c4f6806b0475011e006818702fe141c28080050e42015438c806308fe005400e811f031e0334307804723dd018e0c2817f023e445c148405588fe047c2a4870b12d211d401c8fd30521011e041808c801f019c19f400d86fe0eac0a6811f001a003c023907b1ee2058402a91210072001400e831303ce018c38c94d70a4e130c3428067968246545bb4063823e053400691210072003c83d8f7102c2011c02a831300c60054385854f136e134c70a80670982130c279809680cf1c2c2a784d1179e11645d88067053e0a5436894270cdd018e08f85430a92142438c8aa90d9e1b7429393df09863eec1e04055816e047c00283dd0a06015438c854f0c3e1974214831303ce062c28a82230f8e049c233939b167501568908039023e001419a86eb0a921c2c13681e7031614548a7890d16ee18ec0498fd308d6018c261400f823e00348908039029a005400e84cd0ace1474555941506fe4214931800f0da21b0c38c8549104a0fa42f783a323da17c422c82911f7a0152007c51d0bd6003a023c0050172047c0d6800d017a011c0da90f501a709ac0bb404785da047c19a810122d62d5c490891f0de20d5413f909b0f121e2c3c6877d0efe410455082c1058a0a6c27786c70d9214c40a4814b154a118c38187050052011c31b40bda0e2065418440b9a0e200140ca8075861214549ab85ff0f69019e08f913f05222ec45e782a317b5018e260840524f1003605d80170749001600280fb003a0034a3a871b11f214ac07d86bf00ce018c03a80bd101602e205ed08d0f5e3e6c96a82d90ac20ed424a40b981f6508c43c80bb129101d635f80fb066a3dcc3e49041284621e495880bb14d1018e35f852b034201d405c80870f7a018c7d085fd08fe493205cc50d0ab61afc26a80b90f9217f482092d5284621e405d9236817315cc0698a7e80eb15a488b854b02a6448401c845902aa11fc1da8b151f35019e2ad86bf01f6047c00d880b101220343d787f10f26019c542850f123213641b983b512aa068488b815502a6448401c406781f6047c0338a6105fa2bdc4aa406781f6047c19a89550342449404380f3253a1ef442c84f71f420d4c546847f0e3218ec9e2401b823e508c43c80bb14dd0036a3a80fb0e3623e408f8015003a00340d0801b152e155c03a80670d6e1b4457b8a8320ae1f24820936920ca02ec5364067803a03ec00a81a10036047c54b80750aae07dc52f80bd0ae6088c54180b900cd02f607d87d30f9a1e4c3f8901b06a60d545368f7b017502e608f80fb152e155c19a84ed0172406c1a9835514da02ec897863d0cba1a3c1de87ed016e049c87285930956024a05cc4ef09e203ec3c4878f0efa1fc47bc8a6d017619d492940758926122c5418067972e2a42006c71b02ee03ec47c836d257a1adc07d8335001a44ec05d8949225206744a7851326c22532006c0fb05d60b7c0fc87eb128d001638d8137002a01d40d0801b0a5602f432b800d0d7e0014368813d041a16cc03380b915ee2cdc1479117167102e64d9847f0af62bdc9d740678ab61afc08f8a7b167e25fc12a40058cae00342ad86bf026e448400a852b00ea02f400e811f03ee0afc0028a7b167e25fc58e40058ab61afc00a80bd03420cd40028087172e018c2fe87bb0f92201c7cd91d527b1018e96a83b5262d00162ad86bf00720cd403187c9208247540028a6480c714342b98f9b01a62d7491281ee800b156c35f87030e024754299863b166e23444668abb1672124c2b985f5244a1f1c3e487cb19722cec09385fd21ae000486d88a5231a1d0c0338063017203d4002400d826e005403a81a1003614ac05e801d023e0cd45ba8a79167a155c378800d16c215cc3e387c90efe410438186b703ee2c6c9da8252801b04dc00a80750342006c59e86f1023e2dd42ab852b017a29e48908039003a0cd40438b97062a2dbc58d93b5091625fc12986b70efe0afc4008acb001a509209bc01500ea068400d852b017a007405d81530496155c38d86570c7a09f40d0852b224a445c565945103824a3c5b08087026e471448a8df684fb0684a11880b211a3e6c88b93af172e0f4212ac1571639092e12a8153017600542958075017a007408f83350e3606b431e9369100e20243bc8777061a3fe415f82dd01e6070415c824b04fa087c924430d823e06b431e801500ea068400d86d10d160834186894502ae0d347034255823e1adc35f83d280eb01d408f899c80eb0cac2ab80750e364f742bc87c90e36195c2ab833520824da48ea839080eb01d415e81e880eb09541b5880b211a3dcc03a8b1726c22c6a03ac557101642342bc8f73002a047c18a8075010216cc38d865704da0c4c619870b0a450dae12a8557003a0cd41b581f70d6e4754380871b0cae18f41c8c0bb130d0dae58b9361163621e4585871b0176508c32b425583d2007419a81f70d6e1c6c32b863b12261c02006c08709ee42b4255805b001a3f3c61d4241985a304c60241678a2a059a0fbc2fd1ff100b615e949d07be00b41b5839104824a8471d8e65181a07dc12a439198e249ac6458c8717c20956023825522190daea4e84c719190c964e9871505464a4a156cdd705463692155d22d1b9508d618e8234826704cc6ec41078a56)) (q (ReplayFast.packedGroup 6 0x1adc0358061002a0cd42ab85150b5225b427d835314da1bac3df406b81f60cd403589c50aae1bc40ce91d50fba144c40589cf1392423425c90b327f2273424189ca813303ec4ea808d00d627148e789ce811b03ec08f8061152e29b49918a5f05f64df43734061823e465435f903d14dd0106012802f816202ea016cb6101f22842012c025005e0104890840302a6028c11a802c80ab04cc73e4041805e0104a478ce480833664012801b253a02ec0e3802f00824f3c35893968083511c67284371b1100be3688025005e006c0e281c70072083c10182dd003a015403083f1008247946c94061803a364c012801b041e2fd42db80250036080c6bc801b03da06cc2f085fa80ab07140e38c5d1baa35fc5fe88630e720fc4020c52907b100be012801b041e080c00e9121293a100c0a9802d046a08bc020802f0bae445c3294041808233c46708be9245a33b2020c2ad00820a8c6c082ab17fd01065fb8d7b245a3682017cda719e60a8c6ec402d82ca15a40174025805a010494e801d0036009405d80551c2a00e408f86d10dba0bec47f89d51e7203142d0808d0a1205942b4871b0e3209a433f80bd05221304030408d801a001400e870f0e3615b40334055802a085c06684cf118a097c34586b1288e043c0f04041805a018a012c025052500b6016802501324482016c09f22410096368820880370034002801d023e0cd405c81bf1f9202a401691210072093438d926300ce03a432e870f0cfe009416e801b08fe07bc16c845708420f4402f8ff30f1a1dac10081d3250a023200dc01b01f601040f3808f01d9006e08f8335025a3fcc3c587912082423402a8f73003501569fc8a968083448401c80fb03ce062c28a808f02ee00849e68092804b3f249318067224200e402a802528521b9c293845d03de09bc02040ed81fe0972012c0672242093401c8fc9023e4be416a898f0dce3f3c8988025238a07bc0ee8f95097610e47598c830166397202ac24d00723f2408f82e11eb63e546c481af01be0384139924700b6001c3f092e1097616bc17b8d1500aa10e401380b281d315b434281af01be09e41bd94a51eb60b6a016c71b06ea02e4897802d13e600e2016c375225e19fc05c8fc9001a007401680e903de1084a4c80ba805b02ec08f8375225e19fc05c8fc9080600b400b826902aa072426040e98176005c6c840a981723f240068005023e02a405d86f706ea100c48b802d063a0d8c1798aa30e324d3c00b810504d2055431e81c909820a446e740a98e36448401c800d000a03cc05c8fc9020a498c054847b01f611fc24884571591035e06f827681731c6c05c40cd8526133c07790ee8173033405c803904ae089c4f5800d003a035ca1c8293099e23140829447001615b41bd82630a89035e08f80cd017200e412b822713d600340028015003a0cd40d7815f02c2035c07480e701da019c0d6833f020a275428a81f50d6e211c12f87190dd613ea076c005003a3e5434282e10e1e354413189bb0e921512074c26904c21a140fa810481af001408f800d035e033405c803904ae08a44f58015003a11fc07080d701d21b0c3608847046203d408282db288e03b447d4105948a03ec56740f583ea079417083a681d3047c0d7847f00ce031c23d826303ba0bd475940d793aa11ec0ee8104819b02e401c82570452089c4f5800d000a007408f86d105e61b74a5289d50e36019c06681af02c2035c3858685018e0b240b740d7802a1c649a7867b04c609a406380e700a607bc94b807d0046355c1e391a8818f11fc07080c6819b2754033929d041215b49a78e1505960b2433d82690a1202f416c847b0f3a436406340bd81c62dcc07440b9a242054c551801702ca39bc2b4945081631c6c00b409f8526026618e8d3e812f1afc520402d922e001400e81bd064a00b41794095942e417c501408f81f203ec0f1818a811b02ec368808d1b3235a415b8ce4811b00e46ca88d91f9231646c182d71b1d020e19a80fb1fe626fa035c11f013d019e19f806701f6205a030cdd100c235c2031c03904ad003638d800c80ab309461782a317e10036390800c808f44c4071400d801a047c0028015003a053402391210072018c0b083d500d611fc041850101fa1414283818100aa153c04690a108ae10c418980b1070a0f244458099205605da046c47f0522183c1d8841d007a4112041c00d029a1ee2035c06b001a0f540239121029a001400e837f28be0a84046808303d20bb4184408d86fe0eac01c8015023e1b44046825707ca089c26084c301620f24962408d802a071c101824d04e9020e280837f1efa0eac0f68039002a047c3738083038a093408d827904e64f9442382050982292c89a8c1919b23c9c7ca858f1e45020e12b8d43042e089c1148263098635bc047406b801a0f540318161008e4484002801d05e60dfca2f850102220a84373837f1efa0eac01c811f110a01ac38c8d6f0a923d3c27984c11a8501ae00a9247108e09cc12681f510a1018e0068094808f02ec1bb8017238d0036390800d008e05fc94e4047808e00340c38185021a044c0bf8501023e001400a801d0e32018c05d82a100d6472c8db406b9cea1c6405d826900d6106c1f2406b800a007427e81c50076306417082f302623bcc78f830f1cf1018e38c912104d20ccc7f786e7060e) (q (ReplayFast.packedGroup 6 0xb1c0298efc810300140408f30815f099c00293250e22153437982890ace0246006824d00a60592045c0911dc900ce01983c31f5a02aa018c03104a101d6002817b1f563bf200cd4b9002e0064006803906920014a0391ac8033003411480190c12022c006824d0161006600c8075001a093401c8015000a1a94355826904c619b423f81f5042e22dc006824d069211ec0a681910aee140405c4019801a093400c4075801a00e400282670d4a005441f400d801a01d2025c5530a1a012a03ac0752241003600680af064606342b4839b02c902be006818d002a00141b3864910b5022e00a8005299a1474292400d811602bc0068138815f0d2c1cd83010cc239ba045c4030802100c911834b000a0694a234075863600148004053802e0d240028ef900a60c1c23286d5015e0d2400b811f000a3be4232805300721b548d68075035e095c2c886af044e0c1c0f6815f0dae02ec36281710bb219fc13180c701e2032a03ac161002e02ec00a800511ae219c814807501a5014e0028ef90072095c02982cd04c61c5a029c349002e047c05d80051df2119436b815f011606bc17d803904ae1b5400a94b9109e127424b8227018e17640788052811700e4045837c817300148b98ef88167001437040b1800a3be445f8f30815f001428e86e103da00e400a884702e1024677586831dd9022e08982cd032209842444081858e119203fcebf1aa63b12032d4ab1191016e4698176808f174c1724019800a3cc200bc017000a011c9c1810b05fa433400c807f0a56005418a81d724ce106401e8663259a0572023c01900fe005ca2380bb1fde002c9708064802f006403f805b008e005c36a82fd060614ac97080070bb6072c8988fc9000a452c26494350b421abc0f5808102be05840fc904b0012001c01c8fc9000a047c04587d90ede42841f880d906dd022e002811f09fa115c3078e56810300146cd405b802e0c0c17e80810116064c097812b0072011c00c86d500fe14ac12b859100b6535a045c017060644840a98019011608dc2b48165002e0c0c03f80470032022c49286d505fa047c0c9812f094a016e02d8c0903f102060028efc808f00640238081017606840a9911723561a2c0cd808b800a20ea040c01900fe176c0e580ba808f005c181807f003206848908039253a0014389871104ce09c40238488802f006400b81a100fe083497080052431005e00b80151091005e040808b0692005c09a408b81020064002852b09f2173418a807f002a0cd4425835301163f2408383a912e2499c28380bb0d8a16847f0841f08fe11ec0f4836d10ae05da045c0051df1020600c807f0a560014045812909f21734a1a90bf0da602047f0408b803201fc8988005063d006600c834900fe001418186e312e23cc200cc005165601fc00c80bb011602bc0e88284811702c400c80bb00cb001418e8e6680330014595807f2242022c14491550d66385479c82870b3216842d380190896031401c807f0a560244284861900ca103c906840b02c20b42045c08b01630014232408b811602be002944081170014595807f1eb614ac00a86e10ba21ea4836871110d2529c94e812b0bcd01fe2958005060a01fc37190ab0276084c798407f800a157c182852b002a047c813807f12d604d418a84f920a2068c0d0815f02c22bc44a98017007221a4412921d0fd219fc10a84c303de091c9ef81e9087a3ca407d82df14b501fe002807f086a0c142958af1002e0be41a68ef880ff14ac002817d00fe0c1400286b11df101fe01c911f002a01fc2d9808b253e278c011408b817600e488f801500fe16cc04580050abe0c1429580af05120a340b090cd2706095c4b98fff105618bc82a40a9907241da052c7130a7e40a442584ac81470cf45a0409f84922f82035d16f1d7d01867638ee9047e39aa02ace63047a3222020c349000a18440028349005e13740c6856902d247cc0a8845e805f232c6c5824918b100966698ccb09ae330200ec349003606340128005293a245c0f6802f13da010400e915680830d24002918f05a60e3c93a402f80360d24960800b000a0a34145835d260e0d24960803b122e073c39640258d62509ca4e88ee8037192c1a4801b003a06342b4800502d500762a685470a820c9c052401b800a0912006c40306c608d40de4005800a0e7432d8005073a0e7c1a48e6f0806028c11a949b00a9001608f8005001a0094020801b138e29ec28a93570f9217f40e18a7913aa1adc4b6802f14c9006e012802f008200140068025023e06bc00d8015003a44840308b3f205a01ac58e40998d822752030d1210082001408f800d004a06bc00d8015003a018403584f5032e46549da948480d70bec0ec837b22b64d8c10d81c501b620b2030c71b224200e40208005002a007419a89d50d6e211c2ab8061101642349fc91d108fe1a1419f40618aae1c0c8ea85370dd6280c9d98aa68083003404f80fb023e0104537801d000a006c01280990d6e1b440d7806b05da018454b86c101521e2c820933706e60cd437887030a621c043c4877f0d864484058835305360dec53040b181f6047c53782ed066a02c46a08ca1062e03dc05940b181f6047c537801506aa29841ff8836815303ec08f8a6f066a426c1c38a6106a64bd204fc00d004a03ec02080050036047c0d7801d0132) (ReplayFast.packedGroup 6 0x1493a41e7800a12fa0f1c00509bd0786002858c80db001403641dd800a231a0ebc0051721075600288d283a700141d941d1800a538a0e7c00506c90726002822a8383001430341bf800a4c1a0dec00506bd06d60028dee8367001443941b1800a4cc20d3c00512210696002926883470014675419d800a377a0cdc0051e29056e002815a8323001498c418f800a455a0c6c005124d062e0028382830f00149a24185800a19aa0c1c00518d905b6002816c83030014401417f800a0bfa0bec0050f8905ee0028ca882f3001470e4175800a32b20b8c0051e8105be0028ca682d7001479e4169800a3af20b1c0051c4505860028bc082bf001475d415d800a3bc20aac0051a9d052e0028bd2829300145ea413d800a05aa09cc005065d04de0028f3e826700147604131800a3d12097c005186d04b60028e20825700146df4129800a390a08fc0051d7d046e0028e1a822300146c5410f800a3c5a086c0051b5904260028c84820f001460a4105800a337207dc00517ad03de0028cd681eb001475540f3800a327a078c005185503be0028cc881db001465740d9800a3d0a066c0051e8d01860028c3880b700147a54041800a370200ec005069200740a980610bee010406681a7000a054ca4e816b065a159ca14805a80c300148ab818c8073001493f401d81a600141a4801b293a00e41a38061031a007498f869f06c627b42644061800a0184054401b8072006c91140d3800a23f2030c0d301b219644a289e500c206c400286451ced027e04f8c1c81d3001475f82491911036e00287a081b3034c4a28005053a025a069c0050012002c12c82330b4e0a3493440cd87320102065c0051b3d031e0028dba80f3001403c40c5800a3b2205ec00502c502ee00280bb1c1e0a9c70d40bb800a0ac45cf40b9800a4f0c8ab40b5800a46143138469000a31e432640b3800a242c76040b1800a07c2057c2fd262502ae00282588153001476140a5800a15fa04bc0051d8d025600283430d7e3d02048c005048a1a6c63c408f9802090c5f0408d800a31e2041c0050575019e00a823080cb076c31c406382121ffc09d403987420102019c0050489009e11980090cb1007e002887c80330d1400f4017800a17da007c5e302ed003605a8240800b00cc0068349001e00341a48403000a3bbc00280190105003e0078301122d00360328063002e0014611800d000a009c736809d015600140068e6d00721cfc7da806680eb3efc03a4083800a34ba03ac09d0459019e6498dfd1dd5019689080bb00ca100c0194065800a019419083190e2501960028396802f005c031c005192500ce00680051cce018a00bc017001a00147338017001a018a00bc00500763524041803900ca4b847e48067013a005c019809d1ec63d5c3f28f5f01c2366a019c0051dde3b4c35f8032802f019401d92e11a92005c79d80b280cf00ec0328fc925c2020c01c800d000a3a4c0338e951d0e0d840004065801a00140328e6c80cf0034002803b010600e474984390882110c74592211d0d019610281ed0076020c01c8d49000a01d47728e4d1dd6178430e80650b6e019c0ea4083a582003a03ac681040a00147268d491dca178404e81ed023e00e4775808b0b6e1cd43448cd51dba037423691b7098610e41f88413077e3b4a033c4390882488476e4065800a1cac7694053841e519200cc2af1d71003e00680051dd63bfc649400d801a0894032801900ce511c0078083021a014c006824d00e9014e006824d00a5020e006824d00a63dc2033c00500ca003c089945f04d21c5a00cc005001a093410e400f8122019400287130de61c5c316808f00ce003c07d8019066a020c35f809527ea1f4c3c9887f01f61afc04a8015000a029404b882b0119025600a8005002e02944e7408f80ce0244007806500321adc041c0050e26005c2ab80fb000a0cd4375870310162034846879327ea0cfc2b989c9206a020a033c00f01f6019400a8005023e29bc047801713a246540338a96811f003c07d8065002a001408f8017014a060a040c09b0061003e04a80b100ca00640068349002a001419a8017015e020400787130e2e1bac13484db025a02e407f90c9093a1adc05482631e3607bc16e82fb08f6023c12e40b9800a019438986eb001a0d2400c8017015e003c04a8039142e079c35f86bd08fe3f4c509409580ca00341a48015000a047c00b8a19012a062a058c2bd01230194002871323e214fc2a68090815f019400a8005012b0294033c8470e2d01960068349015e005c033806502f202540068349015e005c033806502f20d4c0588b3d290a0dfc09640b1815e005c006834900ce01948b5808182f22c6c58589f70a1a05d2032c00d069200641a980af002e019c03280fb016206d404089c313ea27f44d9847f09160c2450089fa816303ec057811f016202e41bf8a968173087c1a980af002e02c405c833509cd02e608f8335141a28c443c827f25b62002058c2df06a60cd482c8353015e020407d800d0692006400b806700ca087c19a8a0b139e09fc2ab83110f061e043bf8309211a1e2c40081950ae621648ce8a2113be474c0494081866a3eba032c11f066a06b4464833f05c601940b387b680cf005c0578019001a093401c8349000a020405c80b10b9a099c1bc808b00cd02e6006824d000a))))) (q (q (q (ReplayFast.packedGroup 6 0x94e00d8b7484a3006c567424d8036284a125c01b1431091e00d8aba848b006c585424180362ce211fc01b140508f600d8b3e8477006c4674237803629ea11ac01b14f908be00d8a78845b006c532422b80362dda0e8c01b168106fe47283f903d506aea4e807883171c6ca4e808c82cf5274019412b8a4e269205ac69b0169045e26682391f7503ce1a186bf0255021e0438018818f0d1405440af88420062056d12d003102960eb869f03e900b605580790bae194200cc20f003200b40568a87014a2d2c0578355119243d44d440af805a01cc0638019014a2d2c05788c905be03cc0b3833e81e700b400c80ad150e01cc06380af11920b7c0528b4b2976236c5c540af805a01cc06380ad00322a1c0528b4b28ba2da419f40ad814a0064016820f16960d5c03980c7115e521416e833f015a23241bd818b034226a2056c20f003200b403980c7014a2d2c16f88ae814b083c056847d00322e04016806da8a20d140df401980da11f4079801914ce1c84079898880db02bc052801901e6299c01693e900d902960798681005a439c1bb863d068a02a4a2880a5131102be01680af05be045c07981ab140a43dc18441ab805a01cc0638341285e00b208bc02d00e6031c057801913920b9c9fa822b216103ce08b80f323be031a079c02d022e03cc057932328ea24da08bc0f300322532079c1ab00321c84057802d264608244e440af81e6006452c872101e625f200cc1ab01e600640168861161a02bc1984019805a06ac1ac8117003211f208bc02d045a07440e7948b0d7606ac0168abd022e2d1a0e8c1d1005a1aec502422d805a06ac1ac80190d7611f44c441d18356068c01641ab80e6031a0d1c3432805065689d847c81e700b40d1807301e601b40e88195034601cc079802d00da031c8948a7f222e15349a74195834601cc07981ab032a27220d5c01b034600b403980f300da031c08c8515035e06ac0e8d3e914cd06ae016806d067644a49e98a7f0c6a48920d1c073005a031c43081a3268202be32e847d27d2067c05741a38356281417e87eb131206840d141ab83560d4c063802d27ea1f4c3c987c90bfa0d0c0e18ff3168e2af404c8f04835700b406383430aae00b44c489ad0a2a143450281cf168d04fe1ab86ac81e70f5405b8efb28ba43d415e802d018e1a041d580f3015e06ac49b81d110fe04fa0e8c3d5029a05f487a8989066e00b20cac1a1129904fe00d81af12c222ac4be410f84b64fd2079c0c7123a5184057402d803601cc06380f30ace2d847b987c90bfa00b40e19475142103ce00d8073005a03cc0c9819503a103ce8ec802d803600b44ca40f183224d3a016c01b14e601cc063820f16ca155c01684cd0ace073c508851523a21f2482080f1154e0d4c0798b370a5e25b207bc0ab0066098c1138fcf05f61512079c15310324fa40d840f1803601cc0638537028e454c23e8b36805b006c03980c716c23ddc104802c818f006c5b180c71692054c37b847d03ce1f041988269035a0d1431e816101de02a4a2888d5009e114c34a8083021205a4a408182818f269c00d8b630676031c542814706ae4b5c51181cf1712156c35f897f0f0a407459140c78e42269a056c153031d01b60368073150901b61168a59068601b417e82fb139228cc51e406d803608b452c820f068625340578a87091615c443b80c7097610e42b4806d13924fd417687d3021a03cc3c983cf01c23fcc07b80ad01e101b60d0806d027d031e08782ed018e06844e4422d929a02bc05e81a10352272454293f505ce4c8c3e987cd14ce1e4c3f886f704560e1c1a98719153a1974543941b08f908ae991858b14cd06fe32080a8815f02bc5c281bf23be2a020dfc0af170a3e1c50f8563037e2d140a9813c815f08ac5a280af150243dc4d1422b815e2a0448389a3282a2e0c8ca8395143d02be0578b45045a08ac4d141bf80364b5c5af40af845e287c057801b16be079c1128375068a057a057c01b0dee2d7c1a98359037e1c645908263015d08be00d86f716be08bc1ac8b2105020d42117c01b01fe14545af856b05da4b2423e422d80362dec5af9129041e2e1a115c01b10322d140a38b5f06ae2a9c1048a1e80c31a6c34e80608447047c08383f702d104a61fc817a816702cc094421782a6457a0b1c21702c5087e72c83f91ca10366113807880c305ac03083f701b108767e480b8842f0acc1588d6682c738e40b182b51a19084e00d81d0841f19c40c89254841b1a64055417f82a605fa104c1a10179081600d82e08407080c0398ab68407080c00d8ab113ae0bb41a18307021a081451c819512b5081600d8ab127ea1f242fe81c3156a155c1a185a911221d5c97d420380362ac410188c90e360d0c4ad81a10081080e00d8ab104062abc378895b039e1f7455a420380362ac40a9895b0342073c88b8ab515660d0c1f0420186863eba0fcc01b060d07de1248033096e3ef406286a1005e03a607080df0141034e0748ed6808f0d0c0624009808e176c00481ca808f01e4023803280135274477949d01a6251400488d50d16005c119884504c60cc2069c4770155004600a80110012060200ec54b0279006e00e801b01a501fe2cb8d3a800b001403f41f5800a30c20f8c005263d01ae002806a82b300140ac402f800a00ba050c005014107be002927c83d7) (ReplayFast.packedGroup 6 0x1760d6833f148a094409f8ac6809f151c09e400980fe12c40278009007600bc05e81a1095600642b4949d01724b0459a813d02a6235447281eb03ba0fe40f78211023a095419c8a0a809f01fc05e80df000e12ac01d81b70ad2071c0e2813d003e24bc0c0814f03b6069c00d8287009e093c01c8110809f5014213404384be224a01cc1db0072141c02186052201010e11888250d821ad201cc55900ba1ea41f6401b8fee42a2003c07f095612c4003801b0072093c3348043017a1f9c06b40438ad201fc25584b1000e006c01c8647036e17441278669007607143028211105602f406f80430dca18e40c0404389a21ac4357817f009e053c0e0401b80fe12ac0038039036e15a405581110a3a47dca6a8b55299a0ca2003c07f012201fc2588039000e113c05580c50036022c0c882670e25006e49783430035001e05c8439007200ec03f80e309560684003801911d600043a187310bae15a409e892f029e010c0e281290076038c0d085d7036e125c0fc404381d206dc0c08fd1008607b49188ee4800f056c00381db1fa1056e2eb81b70ad204f40c88181125e053c0e28129272a07e2094c6e304160702074c21f181500e603f84b1002e235401c407f80fe07c2046cecb07f23b5203fc03b01ce00fc0db85690182060201dc1b70076063c4178fd1036e063c4178f1280c701e4019890f0c4e2602030c019096a003a017c00f00c202a4083807f005e00640318017011a4dd40fb86a1025205ba046c061006602342b3851d10690236031800f00c201fc00b80b9015202f404686cd01d1018e017801900fe088a017c061006601fc01780630ba2056c30a81ca82b70184017807f00c602a422b815a805f01fc03080a9001e12ac25b802f01d2056e30b80330fc60da4046c1d5146901fe0b3806180c201e4046815b249e056c00c807f0149056e046800f095612dca28407f80fe018403c861703a501fe046869d00c201e40078695135601fc10382770123037c05e408d80c201e4a4e81f1011a0184a28869b0071023603181ab00c30244030808d00c6175417240278bae189c013408d811a05840ad86f702a6013a0adc08d0c4e11440088232811b5144030c091001e05740b284b702b600640468fbd00c1059607382690d510576048869f0316018a048c6271356057400c800f0c4e059424080910c2a13820b2c5cb0d3a12ac32a415d82ba189c0c589aa82bb189c03089aa82b7113c34e869f0952075c00c40a5820e02940994157807e177400a83db0301044605c8fbb0065043601985d302750326064800e81c7038c007410b8bc207cc3ac40a587f205a2030c0610149018e21081f50031010625b8018801f01cc0868063001e04642c5810a801f01040078111128e0434031897920fa3e7c3e393f500e6260a088c1570222043403182e700e64acc0d18990822304440abc15302ae05dc2b38073021a0464007816482af45ac0864111821a018c0078949264601cc4aa410d86120104031800f021a155c088834302ae251c4a4832b05be1eb482e415780c6043408883430656155c0208063111a40644bc4111821a055c1078819022211f20abc00f0656018c020894705be083c0ca8956827700cc980807882270cec9e9411180c60d14a28806d015218f44d8410d801e3e1c4aa80411306040c031835906860b7c19582a680ef01dc00c410b801e06bc08840f3828204f2020c073001e01040d787eb001e01040d782fd00c603cc0ce896481e7018c2ab800f008206bc17e810b01e64d5c3e487d320821e4c1bd931303ce0d0c1618ff312b903ce286851302ee0064266926708122c7a020c1570612018c1a182ed0082043436880f313aa05da078c6d113a9018e089800f04da01cc1388063103209d2031c15b00e603c414a82710226003c136828f017a06bc9fc852b0f8e063c7cf8547114e09e408582fd0276018c2d993cb036503c607881e882b752e40f44113851e09bc089847f00e609c414d84830aca096a089c073001e044c0d780bc822709bc107826b0c7601cc089827904e21574085832b0a560bf409d93f90f921eac820903320ba4da437f83b504ea1bac9338153275a0dc40ad828282270af40f4400f801e0af40f4800f02fa044c8ef899106760af48c482df28ea0c24285817713aa511c3ea86d102b9044e00784e302260c220bec17d06ee0534897819902ee13342b3818517f6064c4dd4199a8ea0faa0c9c14d031d05f6a3a8309001e1454991814d11ee264c1bf81910e3219740c780211315044e8b581770ace477c109400f801e477c08994750611044e13c810f1305003e77d8199029a15dc0be85b10326044c18488fb02ee142c0078f7683cf4d0413181e6855b0f8c00c42ab83161932063c63d018d05960d78164854f223c9ff83868547148400c42a1a09a006214dc29b04dd0a7e47c80c4814714d429685811ee9006e00d80a2832f006c0cb41e9803607a2141c01b05050a7600d83ce8537006c1c0429580360c4a149c01b12010a4600d8acc851f006c41441af803606ba146c01b15910a2600d8b66850b006c53a428180362c5a13fc01b16d509f600d88f084f3006c4bd42758036261a138c01b133909be00d899684db006c4a5426b8036267a12ec01b1675096e00d899884b3006c5b8425780362cf212ac01b142d)) (q (ReplayFast.packedGroup 6 0x175407b8197154a1474408816700d2091c0c080c101e903de01e812b01e7108c09e40f1812201cc02e80290aae08ec000825d091603c4120856901e60ba43a98247016e03d403d806f030103d62b4823b057a024404281a7032e14743fe8811027a02640c08217007103ce2b48091057a01b40cb816709c903c6039805d000200a412e848b0122145415e93570f921eac2ab863b085611141da80f100da49840cb40f1812201cc02e851500524d5c3e487ab0aae000412e848b085618ec22283b507fa498c12b40e981d20a8206acfc924c103260a7816500461fdc06440cf82220bec0ec80890435012e151804a8123039c11f8073005227d40488073047e017407380cf06a60d0c2b8802913ea064438c934f0cba28240cf848b0fea0e3434787a705d6047c31a8a0713b2078c07b818f278611240c640cf8686039c0be89c50aae0e244d687d70a1a05040c38a0a819303f42844085868e00ba027c53b009d00a61a1817d010a04a402e80c9138a083c01440c980ba0214a01835902060b7c44783870a621e44107908d000204e483140a3841e0002042c2df01ce05f402e80850a1a41648bc8353138a1054014408580ba282ca018a6c80bb01740424091a9720002042c0e7141a05f453780ff158a08f41a1909d033a03140788b5680bb08f402e8b13041e011c50680e3060a021409a405d8fd6283411e82fb06860bb407a404780e6011a025c0610b0d011e01480472292159c1ac834301e64aaa023c02902fa01cc537402980024c8c0be80470052017c2b48191012221bc09f8a6b0916012c1008a6d06a61efc4ea402982fa4c8c01481a314d100a6000805d002a18ec248804700be05f49918143028a0324067867f011e056c03480290ace024409e8a3b0a96053c4ea80d5038a0432014d3f50f9200a41db8343269500a69fa87c90f56155c28a88e114da00a40518446828b4fd40be8a6b06b211e20a1c0010c76124402e93f50f921eac0be9323289605dc1d683b524c6012c014d3f50f8e3e7c023859f005223745368359154e4fdc0a18145008a0fca09fc1930192023a075c06d055a006202ec13f00be011a000c17d01ce01cc0d6805d0aae0cfc8e887c90bfa00040e1822a800301cc00081ad00ba0cfc149851d0ace03ac464905b03a2434c80440eb8a3a01cc0d6805d067e145414980eb03a252244b640eb86f6159c26693e91b3a054c69983bb0361003e075800e82bb0574007415b82b6003a03ec07d001d0106020800e81130224007407180e2003a043c087001d0666258800e832b12bc00741938936003a06fc0df001d037606e800e81c30384007407b80f6003a0c2c1a9001d01be037800e8183030400740bf817e003a0bec721001d001e2a18006804f009c12741778aaa16e20b7c3f107b10066212801882cf0f1400c4165879200620aec4ab0031056e250801880fb01f400c4151881a0062093c405003102260448018823b182c00c4113882e0062038c0710031040628d801881fb0f9c00c406d8a4e0062021c1b90085017603981ad0002039c19f88b1035a155c000805d023a017c09f847c80bb00049fa87c71f3e41f402e88c911d22d6428e8191210a211c6e3405d80e606b402e82e701ce0cfa02ec00f000201741a2813f22f2500c2898087067d0176000874f001e017403685670122073c19f409186b203cc553406d88fa2d6202ec3590931000600080730359000611a8001068a0172000c15b0002232411a93f526461f240238a710bfa017c09f892d0ace472202ec33b08fa29c2023d3f50a2a040417390fa8003003c0008bf3035a08d40a8829f067e4fd43e485fd111208040e183531532159c1e683cb216604ec7e782fb0f9e0602000c01900e606b400085570a26011c08984cd11f215d454c881b067d000600c823500022a3c036847d046a2a3c00c81130a26011c9ab87cb154223e419f857102a222240488635024e291402e82f121aa1cec07e83b711f62a62093c2fb00660bb47de819a8003144c11a93570f8e049c007800102ba024431a803282bb15a437b8153268230d42a7865d26de2a52089c513046a4d5c3e49041001e0544444848d090e2a3c54a9225212218d42ea80910e02505c089415b867e23d40624151868608d209fc345005d04e635b82a68253073c007411d85da4412023c0470469029e2a4854b014e04e2089c8272681044630b801881d312cc00c4085810a003a073c209001d038e0d0800e80d701ac054408f81ce003a02ac055023d02362108019011e038c0468c1881c70fd41fd8c16811f10840718018801b00341fc808e801b05a40068c8681c73b5460d83f71d99027e04f802e81af122c242827e811705a464382491d9d01fe11480788077083413b400d848637c2004c00d03fe45c460d40078a0608e494340018012087403f844f017a037c00384b1095600ec0c7815102a6117c04586690032029400080d703d60fe40f740d78cd2006405280010ad210e406b80e31a460ad476840e387f23b8c7328c8b197e349a06bd25f28521b440d240018ad210e460b8be1181a2f9c5f688e5013600043a1873f0f363ed492f874d1fee308460f94290e1e0c2c1104091822629c2045c18f02a6054422f80bd00fe037c00394050115017619f806900b9022e0c7815302a2117c05e829700fd) (q (ReplayFast.packedGroup 6 0x9c08180ac800300043b840778146000403b406b80d6028a004c001001101be051800100dd0196051800100c900b6000802d0145001e00080070145035e00080d70145001600280a2823300046a541179e3a028a08ac00103c1015e051800100ad0136000804d0145044e0c480a28223000457a40478146000402340e580020392020c0010082028a087d327014500ee0518001007500be0518001005d009e01380a28043000401080a2821b363405141038146000491a40438086028a080d19d014503f631e80a281ef18ec05140f580023f9405140f380020a32078c001145103a6000828881b7000452d40938002024a06cc001050903560008a8c81a7000443d40d180020a02065c00104fd0326000827c818f121405140c3891e028a060c689014502fe34380a28173124405140b58bea028a058c4930145029e0008a3e813f000412640998002272a048c3470151022e00080a3009a031a041c0e3049501fe0c2823680ab000402a80832422034a03dceef018a1bf477540778d0248ea004c0a7001101be340810c80cb1a0409d402d8d0200b2003c681000d018e0ac800880af1a041ad405181960022026c68128a1011e3408fc680871a0446a40418d0251f201ec92d001100ee34092fe805f1a0479a40278d021132010c68125d9007e37b8008803b054c00440198f2a0332006cbe719960fe46674001817a007400c80e100020574017801f0066060c227800c803f00640cc80e1005e00040ae801f0042113c46a81be8043007c04f83f9293a022a00fc1ef11aa036a00ec01900720384000815d08fa002419e80a48003006400e80390002007c10380bd01be00841a9803a8043007423e8021004e057a01dc03b04e5009e00c80df0002007c103801d007203143878277004e02e200fc0010ba2007400c80390332057405e85ab003e037c2f482770077093c05c400182fa007400a8019033206540c9815d08fe00cc03c86350b960894004803d007602f402380e301c2037c13d887506a616ac2d0800900020104148823704b2092c86e87a50fdd0106004833b018a02c438688370406290c102874e807700cc00c80790c0a172c00a803d10d2010c01d403d8066172c00c8079033205745c98263003e00ee36d82150047038405e401d803a0734042401d8066172c05a82e500f100660f8803b00320074011864f002a003c03c8269011e06cc01e805100e20134555816e803b0074011c02308ad00762b48621003a260201dc569007604f40f8815303165274031403b802207c2011c033293a003a00cc19903e20aac0c5802880271aa400c40118022064438c4011802600ec0078079037600e4008803d07b605bc08980f2802700ec01e8567001e036401c8011002a01e4009822500460024020877100e1010600780330c9a0004026803d007201bc020833d000901060b384cd007200444dc85aa807700e4007807904ca023a008c5d50b9e004201cc00f037a00cc2ea820f027500a6007803280333b9c000400f807e01947e48f6d00ae00e40329211036e00fc2ee83db01ca1dc40078fc9022e00ec009804102da034414e80190051010690d827703b616cc7e3403b80ae00e40329211036e00fc2ee83db01ca004c3b8800f1f9205b401d8023017e0104044808e8077076c00c803b01a20a7202bc039007e17741ed806501ca1dc40808fc9022e015c03285dd007e0f6c3b8872501d1006607e807703b6006202bd211036e486c7e385b303b6015c13b4039815606dc01f85dd07b6004c03d8fc9015601fc0db803f0bba0f6c03280e500261dc404781270452089c1128023022a0a1c01c40138026060203fc0650bba00fc3b883db1f9206dc03b818080cb3f240ab806f031e152c0ab85dd007e3f2403f80910e8205740b7809900ca256204cc0990d9a1b4497b4099815606442ca4091889e023a03fc0c102ad003e01f85dd0252038c072816f001d01ee060846080d30dc4004406782fe002202ec269011d013e23e8008808f1a742f485aa801f021c0074029817e008a007c15d001d008619e80088033006405782190202039200fc5e50b55006e9a0800880231a143538000801302f40c2805d00123dcc3e485fd03860242004c01b012202f40c2805d0a2a002412b801111ce024c86f87d30f260644107800100421f441c54011801200a458888df002202442b4804700d201b40ae804f027a007c06481f0808f02440be800914da006c05e818500ba155c882401b80220bbc0484009802207b428e80d50ace024408c801b010a01fc019938b001207e458081e50132019a004c01103da147406a801b0ace49c400486cd2011006e28e8567101e00540794011808e0044037807b002a030c0c0401180360044061c04700e6017404880f50a2e154486f87d30f26159c2b49069008e01cc02e80f50122090406182568037011c04280f7038a005400d807300ba00a4078809081ef011c039805d0052024434880f081eb03d402e804b8ac6061402540f58052024406780f1821e0912023c04700e60172023c091021e091a00ec53d003900a61078091008e00a40be822c805301cc02e8029000203c407a82410c7612440488515057a4d5c3e487ab0aae065c40e85670a3a1394299932881eb024428a82bd26ae1f2c550823b0ad210b40c984550e82) (ReplayFast.packedGroup 5 0x2e6a012c0e5023605c415b8154803305f400580730db6004c16e80310032032c06c89d501261afc84f809f010e021401a803902fa036406586bf213e009404f9023010e035c07580e8806b05f406c8fb901261afc84f8025013e408c043847f015d006605e80f702fa01cc16e80e3003200d405c8a4d13660d1c027401980e6006412980e302fa0b7400c80b90aba03dc11782550a2a00fa018c17d00e60b7405e80e3006203dc2ae80c3006e0064117825304aa144c01fd105172a017c042804e806f048c01ac23726a2092a018c0cb00623f6c04f40318026275404940198026275200ac04d01fa0242005c01500160134048400b80320054009800b094e02a2005c0190016004c03c80031ece03341598e308033002c00980310032175c021810300a632ec7478f65187a027403a40318026003c03d85d70086014c98280311ddd005600980148017004c00580158c6a01ea005c013002a3da402d803b004201042e586270c46002a00ac013006a00ec01080410b96189c31180c50017005419e806700a20b1c1458163001608447e7403581520ad46b24031992639b46978ed3013a00dc7d68c68802f18840164013802e013436886d50ba6040c00980390ba600ae28c80f4802f00cc3688017001e132435785910155009607c800d817a038c04f4003808600040018df3001a00c402680391be230040378df918c233140ef87430f36534467d400d8006010c0008df301c235a2001c003000232240068be101c23162006c04d000600046448039190e0fe40fe875d008a30fc06f8c58800701342f980250006023402e8010800700942de8043009a17cc01c802b0006525c1588bec800701340128039013600340018ccb01be363a006c0430be607f4604826117cd000e04d80030be601340128039006a0fe400680df17e900d6026875d17ce00c606f80bc805706d408380a502d20aa40184025808601bc2de8043009a00042f98025013600c40f680b503e607ec04381c903f201b401582b30532392c1648ea68057058408f80b302a20b3a012c001004a03bc06e811e804b00040128ccd01c2330a012c0dd05663b6a000c0250002189c02180a31da637c40b482b3054a3b443688eac8053525c001802a800300940608ecf00520094060847f02263b3c13480330bba00fc48a808f00020222012c0c108fe0094089826919a25204646402587ea16ec05f804d22a2323c0268043037609a411382630cfe02b4037804d0be60ed423f83f5015e0454038807d0b661c2c4918035004a31c46308c3f0092042a012c3b5087e52040128092815b324ca408cd48147175407a40278baa)))) (q (q (ReplayFast.packedGroup 4 0xbec0f180cf015602c49f9822706a622ea006c00b02fa0262005c0bd01c600340048861001500360a3800906ae0cec955400b80e603c2004c015001203440be80d9017a0614071809f0196416c0274009801a01cc00480cb0aae47443e485fd002a046401c92628013032c2ab91d10f962a843e485fd0012002c02f8013002a04642b3803c801705f428b80d901fe049409082dd019602c402a81190176003c931400982fa036407f804b0196155c28a91d10f962a84004805f0112049417780f28013012c065855723a21f242fe800b00260074064801b001219e407581190ade047403140138196155c0be80d923a21f1c7cf80ff028e05cc05b808e8017012c065806d0aae47443e490410bfa056c004810f0072032c2ab91d10f9241042fe905d02321adc2744009803a007c034800912460462002c0130016228c05e80190686022c005801305ba1b6c012800501be038400180a10bae00bc1a98097070e1afc3c58093208204040274003836a019403c80330b6a000c0bd8105010205e2002c0190686002c36d80270026025409b809301ee02a400180170009009e23f806b00030014310802d000204ca012c0190686022c00980e50072061401280270d7e04c40968175018200a40548111025d009e04980f70172030c06380a9004e) (ReplayFast.packedGroup 3 0x13fc036843300ed003e004800b011600e407b8015015200ac001c00901ee005405485cb0bae002c0458023017a037c001400b801200340058009017a003437880f7001e01cc19e80a90026094c1a780828027159c02b400b8de2157407b833d0e0a002c405400f817a0024002800d0de2157400980211f3a18d40a6807301c60054382880110163e7c8468117049601fc86e922306a6003a00ac33d0019004e006833d001203dc054400f8bae00ba006c015009d002e846811680130024005808b009d002e005800906761bc405e808b01ce00340be818501aa034c28a93f526464f443e980db0c6a1e4c43f80a703b2)) (q (ReplayFast.packedGroup 2 0x10ec2e585390282011a000c009000a000c07b80150152000408f40058016002404580f7002a02a42e581030022000c08f8169087e0422001c0bd0012001407b80150152000c07a86270c46040c01d80df00f2031400386d91b8e09dc1038058800b002407b80150152000c07a8103017a037c002800f0dce) (q (ReplayFast.packedGroup 1 0x3dc1a180a88007002c1a1811f00020184004800b001a0cec08686f1100202f40058009011600e4000855d0b0603842be814b01f605ac076814903ae) (ReplayFast.packedGroup 0 0x12000400180c30095000e004800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31240 : (runProg 6 (evenMask 217) (s31240,get4 s31240 0) p31240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h62 h64 h70 h74 h78 h87 h88 h90 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u127 (R u124 (R u107 Z3031 107) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s31240 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1010 u24 24),Z4998,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1862,(R (R Z6781 u24 24) u88 88),Z1862,Z1862⟩,⟨(R u124 Z2659 124),Z7437,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z182,Z4230,Z182,Z182⟩,⟨Z1292,Z5278,Z1292,Z1292⟩,⟨Z2050,(R (R (R Z6971 u24 24) u70 70) u88 88),Z2050,Z2050⟩,⟨Z2840,Z7601,Z2840,Z2840⟩⟩,⟨⟨(R u43 Z522 43),Z4574,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u124 Z1457 124),Z5488,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2230 107),(R Z7193 u74 74),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u62 Z3180 62) u64 64),Z7706,(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨Z756,(R Z4843 u8 8),Z756,Z756⟩,⟨Z1625,Z5792,Z1625,Z1625⟩,⟨Z2480,(R Z7318 u16 16),Z2480,Z2480⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4002 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1063 u23 23),Z5023,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1886,(R (R Z6827 u24 24) u88 88),Z1886,Z1886⟩,⟨(R u113 Z2708 113),Z7459,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4329,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1316 26),Z5317,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2082,(R Z6993 u70 70),Z2082,Z2082⟩,⟨Z2883,(R (R Z7638 u24 24) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R Z587 u16 16),Z4675,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1499,Z5673,Z1499,Z1499⟩,⟨(R u107 Z2273 107),(R (R (R Z7229 u24 24) u74 74) u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u127 Z3298 127),Z7744,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u78 Z814 78),(R Z4868 u8 8),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1670,Z5853,Z1670,Z1670⟩,⟨(R u113 Z2512 113),(R Z7346 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3652⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),Z4056,(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,⟨Z1105,Z5202,Z1105,Z1105⟩,⟨Z1959,(R (R (R Z6901 u16 16) u70 70) u74 74),Z1959,Z1959⟩,⟨(R u62 Z2754 62),(R (R Z7502 u24 24) u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u87 Z332 87),Z4488,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1381,Z5366,Z1381,Z1381⟩,⟨Z2099,(R (R (R Z7041 u24 24) u74 74) u88 88),Z2099,Z2099⟩,⟨(R u124 Z2975 124),(R (R Z7655 u24 24) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z618,(R Z4747 u8 8),Z618,Z618⟩,⟨(R u26 Z1530 26),Z5713,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2317 109),(R Z7249 u74 74),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3373,Z7785,Z3373,Z3373⟩⟩,⟨⟨(R u26 Z894 26),Z4922,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1755,(R (R Z6458 u24 24) u88 88),Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R (R Z7369 u16 16) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3733⟩⟩,⟨⟨⟨Z150,Z4104,Z150,Z150⟩,⟨(R u87 Z1186 87),Z5253,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2018,(R (R (R Z6934 u24 24) u70 70) u88 88),Z2018,Z2018⟩,⟨Z2793,(R (R Z7571 u24 24) u88 88),Z2793,Z2793⟩⟩,⟨⟨Z397,Z4531,Z397,Z397⟩,⟨(R u26 Z1415 26),Z5446,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2195,(R (R Z7174 u16 16) u74 74),Z2195,Z2195⟩,⟨(R u124 (R Z3099 u123 123) 124),(R (R Z7679 u24 24) u88 88),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨(R u78 Z713 78),(R Z4790 u8 8),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u127 Z1602 127),Z5755,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u109 Z2357 109),(R Z7285 u74 74),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3498,(R Z7842 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z971,Z4947,Z971,Z971⟩,⟨(R u43 Z1801 43),(R (R (R Z6719 u24 24) u70 70) u88 88),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2579 49),Z7405,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z5005,Z1023,Z1023⟩,⟨Z1867,(R (R Z6794 u24 24) u88 88),Z1867,Z1867⟩,⟨(R u124 Z2665 124),Z7442,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z186,Z4238,Z186,Z186⟩,⟨(R Z1302 u90 90),Z5285,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2055,(R (R (R Z6976 u24 24) u70 70) u88 88),Z2055,Z2055⟩,⟨Z2852,Z7619,Z2852,Z2852⟩⟩,⟨⟨(R u107 Z547 107),Z4600,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1466,Z5499,Z1466,Z1466⟩,⟨(R (R (R u107 Z2241 107) u111 111) u123 123),(R Z7199 u74 74),(R (R (R u107 Z2241 107) u111 111) u123 123),(R (R (R u107 Z2241 107) u111 111) u123 123)⟩,⟨(R (R u62 Z3184 62) u64 64),(R Z7722 u64 64),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨(R Z772 u111 111),(R Z4850 u8 8),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5802,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R Z2484 u111 111),(R (R (R Z7333 u16 16) u24 24) u88 88),(R Z2484 u111 111),(R Z2484 u111 111)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4010 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1072 87),Z5031,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1890,Z6837,Z1890,Z1890⟩,⟨(R u113 Z2718 113),Z7474,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z244 u70 70),Z4340,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u26 Z1320 26),Z5321,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2087,(R Z7004 u70 70),Z2087,Z2087⟩,⟨(R Z2891 u88 88),(R (R (R Z7642 u24 24) u64 64) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z596,Z4696,Z596,Z596⟩,⟨Z1513,Z5682,Z1513,Z1513⟩,⟨(R u107 Z2277 107),(R (R (R Z7234 u24 24) u74 74) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z3309 124),(R Z7758 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u78 Z818 78),(R Z4872 u8 8),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R Z1676 u88 88),(R Z6058 u70 70),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u113 Z2516 113),(R Z7351 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4064,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1115,Z5211,Z1115,Z1115⟩,⟨Z1970,(R (R Z6906 u70 70) u74 74),Z1970,Z1970⟩,⟨Z2772,(R (R Z7508 u24 24) u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u87 Z336 87),Z4498,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1388,Z5374,Z1388,Z1388⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7109 u24 24) u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u43 Z3019 43),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4773 u8 8),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1547,Z5720,Z1547,Z1547⟩,⟨(R u109 Z2325 109),(R Z7255 u74 74),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3433,(R Z7793 u64 64),Z3433,Z3433⟩⟩,⟨⟨(R Z930 u90 90),Z4928,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1770,(R (R Z6486 u24 24) u88 88),Z1770,Z1770⟩,⟨(R u49 Z2532 49),(R Z7379 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3759⟩⟩,⟨⟨⟨Z161,Z4194,Z161,Z161⟩,⟨(R u87 Z1190 87),Z5260,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2025,(R Z6939 u70 70),Z2025,Z2025⟩,⟨(R u127 Z2818 127),(R (R Z7575 u24 24) u88 88),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4538,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1421,Z5454,Z1421,Z1421⟩,⟨(R Z2205 u74 74),(R (R Z7178 u16 16) u74 74),(R Z2205 u74 74),(R Z2205 u74 74)⟩,⟨(R u124 (R Z3103 u123 123) 124),(R (R Z7683 u24 24) u88 88),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R Z4802 u8 8),(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨(R u127 (R u87 Z1607 87) 127),Z5762,(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R (R Z7295 u16 16) u24 24) u88 88),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3506,(R Z7851 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z982,Z4957,Z982,Z982⟩,⟨(R u107 Z1827 107),(R (R Z6748 u16 16) u74 74),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2605 113),Z7419,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3930,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1030,Z5012,Z1030,Z1030⟩,⟨Z1875,(R (R Z6818 u24 24) u88 88),Z1875,Z1875⟩,⟨(R u124 Z2671 124),Z7449,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z190,Z4266,Z190,Z190⟩,⟨(R u26 Z1308 26),Z5292,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2063,(R (R (R Z6980 u24 24) u70 70) u88 88),Z2063,Z2063⟩,⟨(R (R Z2865 u24 24) u64 64),Z7628,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4626,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1487,Z5657,Z1487,Z1487⟩,⟨(R u43 Z2246 43),(R Z7209 u74 74),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u127 (R (R Z3258 u111 111) u123 123) 127),(R Z7732 u64 64),(R u127 (R (R Z3258 u111 111) u123 123) 127),(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩⟩,⟨⟨(R Z776 u111 111),(R Z4854 u8 8),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1654,Z5818,Z1654,Z1654⟩,⟨(R u49 Z2495 49),(R (R (R Z7337 u16 16) u24 24) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4024 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1084 87),Z5042,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u109 Z1925 109),Z6849,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2726 113),(R Z7482 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z4350,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u26 Z1324 26),Z5353,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2091,(R (R Z7021 u64 64) u70 70),Z2091,Z2091⟩,⟨(R u113 Z2928 113),(R (R Z7647 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z610,(R Z4739 u8 8),Z610,Z610⟩,⟨Z1517,Z5693,Z1517,Z1517⟩,⟨(R u45 Z2301 45),(R Z7238 u74 74),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3322,(R Z7768 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4879 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6210 u74 74),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2520 113),(R Z7356 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4080,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1130,Z5215,Z1130,Z1130⟩,⟨Z1983,(R (R Z6911 u70 70) u74 74),Z1983,Z1983⟩,⟨(R Z2781 u126 126),(R Z7551 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u87 Z343 87),Z4515,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1398,Z5391,Z1398,Z1398⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7114 u24 24) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z3091 124),(R (R Z7671 u24 24) u88 88),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4777 u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5728,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨Z2329,(R Z7263 u74 74),Z2329,Z2329⟩,⟨Z3462,Z7819,Z3462,Z3462⟩⟩,⟨⟨(R Z934 u90 90),Z4932,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1775,Z6518,Z1775,Z1775⟩,⟨(R u113 Z2552 113),(R Z7386 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3763⟩⟩,⟨⟨⟨Z174,Z4212,Z174,Z174⟩,⟨(R u87 Z1194 87),Z5264,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2038,(R (R (R Z6947 u24 24) u70 70) u88 88),Z2038,Z2038⟩,⟨(R u127 (R u87 Z2822 87) 127),Z7579,(R u127 (R u87 Z2822 87) 127),(R u127 (R u87 Z2822 87) 127)⟩⟩,⟨⟨(R Z455 u74 74),Z4558,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1430,Z5465,Z1430,Z1430⟩,⟨(R u43 Z2214 43),(R (R Z7183 u16 16) u74 74),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7688,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z738,(R Z4806 u8 8),Z738,Z738⟩,⟨(R u127 Z1611 127),Z5769,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨Z2435,(R Z7301 u16 16),Z2435,Z2435⟩,Z3521⟩,⟨⟨Z992,Z4961,Z992,Z992⟩,⟨Z1837,(R Z6754 u74 74),Z1837,Z1837⟩,⟨(R Z2626 u123 123),(R (R Z7427 u24 24) u88 88),(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3984 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1038 u88 88),Z5016,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1879,(R (R Z6823 u24 24) u88 88),Z1879,Z1879⟩,⟨Z2677,Z7453,Z2677,Z2677⟩⟩,⟨⟨Z194,Z4292,Z194,Z194⟩,⟨(R u26 Z1312 26),Z5299,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2078,(R Z6988 u70 70),Z2078,Z2078⟩,⟨Z2869,(R (R Z7634 u24 24) u88 88),Z2869,Z2869⟩⟩,⟨⟨Z565,Z4652,Z565,Z565⟩,⟨Z1493,Z5665,Z1493,Z1493⟩,⟨(R u107 Z2269 107),(R Z7223 u74 74),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u127 (R (R Z3263 u111 111) u123 123) 127),Z7737,(R u127 (R (R Z3263 u111 111) u123 123) 127),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4861 u8 8),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1661,Z5828,Z1661,Z1661⟩,⟨(R u113 Z2508 113),(R (R (R Z7341 u16 16) u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4032 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1101,Z5196,Z1101,Z1101⟩,⟨Z1943,(R Z6855 u64 64),Z1943,Z1943⟩,⟨(R u62 Z2745 62),(R Z7488 u64 64),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z315,Z4472,Z315,Z315⟩,⟨(R u26 Z1329 26),Z5359,(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2095,(R Z7029 u70 70),Z2095,Z2095⟩,⟨(R u62 Z2952 62),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z614 u74 74),(R Z4743 u8 8),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1521,Z5709,Z1521,Z1521⟩,⟨(R u45 Z2312 45),(R Z7244 u74 74),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3351,Z7776,Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4889 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1745,Z6310,Z1745,Z1745⟩,⟨(R u49 Z2524 49),(R Z7362 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4092,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1145 u70 70) u88 88),Z5249,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R Z1993 u70 70),(R (R (R (R Z6920 u16 16) u24 24) u70 70) u88 88),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2785 u126 126),(R Z7560 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z348,Z4524,Z348,Z348⟩,⟨(R Z1411 u123 123),Z5408,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2176,Z7131,Z2176,Z2176⟩,⟨(R u124 Z3095 124),(R (R Z7675 u24 24) u88 88),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4784 u8 8),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1578,Z5739,Z1578,Z1578⟩,⟨(R u45 Z2334 45),(R Z7278 u74 74),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3488,Z7835,Z3488,Z3488⟩⟩,⟨⟨(R u87 Z967 87),Z4941,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1781,Z6646,Z1781,Z1781⟩,⟨(R u113 Z2556 113),(R Z7393 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3793⟩⟩,⟨⟨⟨Z178,Z4220,Z178,Z178⟩,⟨(R (R u87 Z1198 87) u88 88),Z5271,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R Z2046 u111 111),(R Z6962 u70 70),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u127 Z2830 127),Z7591,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4566,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1447,Z5469,Z1447,Z1447⟩,⟨(R u43 Z2224 43),(R Z7189 u74 74),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3150 109),(R Z7696 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z750,(R Z4838 u8 8),Z750,Z750⟩,⟨(R u87 Z1615 87),Z5779,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7308 u16 16) u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3566⟩,⟨⟨Z1003,Z4993,Z1003,Z1003⟩,⟨Z1853,(R Z6771 u16 16),Z1853,Z1853⟩,⟨Z2651,(R (R Z7432 u24 24) u88 88),Z2651,Z2651⟩,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1017,Z5002,Z1017,Z1017⟩,⟨Z1863,Z6782,Z1863,Z1863⟩,⟨(R u124 Z2662 124),Z7438,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z183,Z4232,Z183,Z183⟩,⟨Z1293,Z5279,Z1293,Z1293⟩,⟨Z2051,(R (R (R Z6972 u24 24) u70 70) u88 88),Z2051,Z2051⟩,⟨Z2841,(R Z7604 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u43 Z531 43),Z4576,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u124 Z1458 124),Z5489,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2232 107),(R Z7195 u74 74),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u62 Z3181 62) u64 64),(R Z7711 u64 64),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨Z758,(R Z4844 u8 8),Z758,Z758⟩,⟨Z1626,Z5796,Z1626,Z1626⟩,⟨Z2481,(R (R (R Z7320 u16 16) u24 24) u88 88),Z2481,Z2481⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4004 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1065 u23 23),Z5024,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1887,(R (R (R Z6828 u24 24) u64 64) u88 88),Z1887,Z1887⟩,⟨(R u113 Z2712 113),(R Z7460 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4330,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1317 26),Z5318,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2083,(R Z6999 u70 70),Z2083,Z2083⟩,⟨Z2887,(R (R Z7639 u24 24) u88 88),Z2887,Z2887⟩⟩,⟨⟨(R Z588 u16 16),Z4676,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1500,Z5675,Z1500,Z1500⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R (R Z7231 u24 24) u74 74) u88 88),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u127 Z3299 127),Z7748,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u78 Z815 78),(R Z4869 u8 8),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R Z1673 u88 88),(R (R Z5982 u24 24) u88 88),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u113 Z2513 113),(R Z7347 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3654⟩⟩,⟨⟨⟨Z88,Z4061,Z88,Z88⟩,⟨Z1112,Z5203,Z1112,Z1112⟩,⟨Z1962,(R (R Z6902 u70 70) u74 74),Z1962,Z1962⟩,⟨Z2757,(R (R Z7503 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨Z333,Z4492,Z333,Z333⟩,⟨Z1382,Z5367,Z1382,Z1382⟩,⟨Z2100,(R (R (R Z7056 u16 16) u24 24) u88 88),Z2100,Z2100⟩,⟨(R u124 Z2986 124),(R (R Z7656 u24 24) u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4768 u8 8),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u62 (R u26 Z1532 26) 62),Z5717,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u109 Z2322 109),(R Z7251 u74 74),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3375,(R Z7786 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z906,Z4925,Z906,Z906⟩,⟨Z1756,(R (R Z6466 u24 24) u88 88),Z1756,Z1756⟩,⟨(R u49 Z2529 49),(R Z7372 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3735⟩⟩,⟨⟨⟨Z151,Z4106,Z151,Z151⟩,⟨(R u87 Z1187 87),Z5254,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2020,(R Z6935 u70 70),Z2020,Z2020⟩,⟨(R (R Z2809 u23 23) u63 63),(R (R Z7572 u24 24) u88 88),(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4532,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u26 Z1416 26),Z5448,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2202,(R (R Z7175 u16 16) u74 74),Z2202,Z2202⟩,⟨(R u124 (R Z3100 u123 123) 124),(R (R Z7680 u24 24) u88 88),(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨(R u78 (R (R Z718 u70 70) u74 74) 78),(R Z4793 u8 8),(R u78 (R (R Z718 u70 70) u74 74) 78),(R u78 (R (R Z718 u70 70) u74 74) 78)⟩,⟨(R u87 Z1603 87),Z5756,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7288 u74 74),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3500,(R Z7845 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u87 Z979 87),Z4954,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u107 Z1815 107),(R Z6720 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2588 49),(R (R Z7411 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1024,Z5006,Z1024,Z1024⟩,⟨Z1869,(R Z6805 u64 64),Z1869,Z1869⟩,⟨(R u124 Z2668 124),(R Z7443 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z187,Z4240,Z187,Z187⟩,⟨(R Z1304 u90 90),Z5286,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2057,(R (R (R Z6977 u24 24) u70 70) u88 88),Z2057,Z2057⟩,⟨(R Z2861 u64 64),(R Z7622 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4604,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1468,Z5653,Z1468,Z1468⟩,⟨Z2242,(R Z7200 u74 74),Z2242,Z2242⟩,⟨(R u127 Z3239 127),Z7725,(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩,⟨⟨(R Z773 u111 111),(R Z4851 u8 8),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5803,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R Z2485 u111 111),(R (R (R Z7334 u16 16) u24 24) u88 88),(R Z2485 u111 111),(R Z2485 u111 111)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4012 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,Z5032,Z1076,Z1076⟩,⟨(R u45 Z1892 45),Z6839,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),Z7475,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4344,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u26 Z1321 26),Z5322,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2088,(R Z7005 u70 70),Z2088,Z2088⟩,⟨(R Z2892 u88 88),(R (R Z7643 u24 24) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z597,(R Z4734 u8 8),Z597,Z597⟩,⟨Z1514,Z5683,Z1514,Z1514⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R (R Z7235 u24 24) u74 74) u88 88),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3318,Z7764,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z819 78),(R Z4876 u8 8),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1678,(R Z6094 u70 70),Z1678,Z1678⟩,⟨(R u113 Z2517 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4076,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1117 u24 24),Z5212,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1972,(R (R Z6907 u70 70) u74 74),Z1972,Z1972⟩,⟨Z2773,(R (R Z7510 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u87 Z340 87),Z4500,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1389,Z5376,Z1389,Z1389⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7111 u24 24) u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z3021 u60 60) u63 63),(R (R Z7667 u24 24) u88 88),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4774 u8 8),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u78 Z1548 78),Z5721,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2326 109),(R (R Z7256 u64 64) u74 74),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3434,(R Z7796 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R Z931 u90 90),Z4929,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1771,(R (R (R Z6490 u24 24) u64 64) u88 88),Z1771,Z1771⟩,⟨(R u113 Z2549 113),(R Z7381 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3760⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4206,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1191 87),Z5261,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2029,(R Z6940 u70 70),Z2029,Z2029⟩,⟨Z2819,(R (R Z7576 u24 24) u88 88),Z2819,Z2819⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4540,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u26 Z1424 26),Z5458,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R Z2206 u74 74),(R (R Z7179 u16 16) u74 74),(R Z2206 u74 74),(R Z2206 u74 74)⟩,⟨Z3105,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u74 74) 78),(R Z4803 u8 8),(R u78 (R (R Z722 u70 70) u74 74) 78),(R u78 (R (R Z722 u70 70) u74 74) 78)⟩,⟨(R u127 Z1608 127),Z5763,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7296 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3510⟩,⟨⟨Z986,Z4958,Z986,Z986⟩,⟨(R u107 Z1828 107),(R Z6749 u74 74),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2613 113),(R (R Z7423 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3974 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1031,Z5013,Z1031,Z1031⟩,⟨Z1876,(R (R Z6819 u24 24) u88 88),Z1876,Z1876⟩,⟨(R u124 Z2672 124),Z7450,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z191,Z4270,Z191,Z191⟩,⟨(R u26 Z1309 26),Z5293,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2066,(R (R (R (R Z6981 u24 24) u64 64) u70 70) u88 88),Z2066,Z2066⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7629 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4628,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1488,Z5658,Z1488,Z1488⟩,⟨(R u43 Z2247 43),(R (R (R Z7215 u24 24) u74 74) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u127 (R (R Z3260 u111 111) u123 123) 127),Z7733,(R u127 (R (R Z3260 u111 111) u123 123) 127),(R u127 (R (R Z3260 u111 111) u123 123) 127)⟩⟩,⟨⟨(R u78 Z804 78),(R Z4855 u8 8),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1655,Z5819,Z1655,Z1655⟩,⟨(R u49 Z2505 49),(R (R (R Z7338 u16 16) u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4026 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1093,Z5043,Z1093,Z1093⟩,⟨(R u109 Z1930 109),Z6850,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2731,Z7484,Z2731,Z2731⟩⟩,⟨⟨(R Z272 u14 14),Z4352,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1325 26),Z5355,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2092,(R Z7023 u70 70),Z2092,Z2092⟩,⟨(R u113 Z2937 113),(R (R Z7648 u24 24) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z611,(R Z4740 u8 8),Z611,Z611⟩,⟨Z1518,Z5694,Z1518,Z1518⟩,⟨(R u45 Z2309 45),(R Z7239 u74 74),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3325,Z7770,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4883 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6218 u74 74),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2521 113),(R Z7358 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4082,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1139,Z5216,Z1139,Z1139⟩,⟨Z1986,(R (R Z6912 u70 70) u74 74),Z1986,Z1986⟩,⟨(R Z2782 u126 126),Z7552,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z344,Z4516,Z344,Z344⟩,⟨(R Z1408 u123 123),Z5397,(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7116 u24 24) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z3092 124),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4778 u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1572,Z5732,Z1572,Z1572⟩,⟨(R u45 Z2330 45),(R (R Z7264 u64 64) u74 74),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3464,Z7821,Z3464,Z3464⟩⟩,⟨⟨Z936,Z4933,Z936,Z936⟩,⟨Z1778,(R Z6597 u64 64),Z1778,Z1778⟩,⟨(R u113 Z2553 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3764⟩⟩,⟨⟨⟨Z175,Z4214,Z175,Z175⟩,⟨(R (R u87 Z1195 87) u88 88),Z5268,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2041,(R Z6948 u70 70),Z2041,Z2041⟩,⟨(R u87 Z2823 87),Z7584,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z463,Z4560,Z463,Z463⟩,⟨Z1444,Z5466,Z1444,Z1444⟩,⟨(R u43 Z2216 43),(R (R Z7184 u16 16) u74 74),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7691,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4807 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1612 87),Z5770,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R Z2456 u64 64),(R Z7303 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3525⟩,⟨⟨Z993,Z4962,Z993,Z993⟩,⟨Z1841,(R Z6762 u74 74),Z1841,Z1841⟩,⟨Z2628,(R (R Z7428 u24 24) u88 88),Z2628,Z2628⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3989 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1040 u88 88),Z5017,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1880,(R (R Z6824 u24 24) u88 88),Z1880,Z1880⟩,⟨(R u49 Z2682 49),Z7455,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4300,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1313 26),Z5303,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2079,(R Z6990 u70 70),Z2079,Z2079⟩,⟨Z2877,(R (R Z7635 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨Z567,Z4656,Z567,Z567⟩,⟨Z1494,Z5666,Z1494,Z1494⟩,⟨(R u107 Z2270 107),(R Z7225 u74 74),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7739,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z808,(R Z4862 u8 8),Z808,Z808⟩,⟨Z1663,Z5838,Z1663,Z1663⟩,⟨(R u113 Z2509 113),(R (R (R (R Z7342 u16 16) u24 24) u64 64) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4034 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1102,Z5197,Z1102,Z1102⟩,⟨Z1950,Z6869,Z1950,Z1950⟩,⟨(R u62 Z2748 62),(R (R Z7489 u24 24) u88 88),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z318,Z4474,Z318,Z318⟩,⟨(R u26 Z1330 26),Z5363,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2096,(R (R Z7030 u64 64) u70 70),Z2096,Z2096⟩,⟨(R u62 Z2963 62),(R (R Z7652 u24 24) u88 88),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R Z615 u74 74),(R Z4744 u8 8),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R u62 Z1523 62),Z5710,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u109 Z2314 109),(R Z7246 u74 74),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3352,Z7777,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4890 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1748,Z6326,Z1748,Z1748⟩,⟨(R u49 Z2525 49),(R Z7364 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4096,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1146 u70 70),Z5250,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1994 u70 70),(R (R Z6926 u16 16) u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2786 u126 126),(R (R Z7567 u24 24) u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z384,Z4528,Z384,Z384⟩,⟨(R Z1412 u123 123),Z5443,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨Z2177,(R Z7136 u64 64),Z2177,Z2177⟩,⟨(R u124 Z3096 124),(R (R Z7676 u24 24) u88 88),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4787 u8 8),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1584,Z5743,Z1584,Z1584⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7279 u74 74),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3491,(R Z7836 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u87 Z968 87),Z4942,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1782,Z6666,Z1782,Z1782⟩,⟨(R u113 Z2557 113),(R (R Z7394 u16 16) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3794⟩⟩,⟨⟨⟨Z179,Z4222,Z179,Z179⟩,⟨(R (R u87 Z1199 87) u88 88),Z5272,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R Z2047 u111 111),(R Z6964 u70 70),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u127 (R u87 Z2831 87) 127),Z7593,(R u127 (R u87 Z2831 87) 127),(R u127 (R u87 Z2831 87) 127)⟩⟩,⟨⟨(R u26 Z479 26),Z4568,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u124 Z1448 124),Z5476,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u43 Z2225 43),(R (R (R Z7190 u24 24) u74 74) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3151 109),Z7697,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z752,(R Z4839 u8 8),Z752,Z752⟩,⟨(R u127 (R u87 Z1616 87) 127),Z5789,(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7309 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3569⟩,⟨⟨Z1004,Z4995,Z1004,Z1004⟩,⟨Z1856,(R Z6773 u16 16),Z1856,Z1856⟩,⟨(R Z2652 u60 60),(R (R (R Z7433 u24 24) u64 64) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1018,Z5003,Z1018,Z1018⟩,⟨Z1864,Z6783,Z1864,Z1864⟩,⟨(R u124 Z2663 124),Z7439,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z184,Z4234,Z184,Z184⟩,⟨Z1296,Z5280,Z1296,Z1296⟩,⟨Z2052,(R (R (R Z6973 u24 24) u70 70) u88 88),Z2052,Z2052⟩,⟨Z2843,Z7614,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z542 107),Z4592,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u124 Z1459 124),Z5494,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u107 Z2234 107),(R Z7196 u74 74),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u62 Z3182 62) u64 64),Z7719,(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨Z761,(R Z4845 u8 8),Z761,Z761⟩,⟨(R (R Z1647 u24 24) u64 64),Z5797,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R Z2482 u111 111),(R Z7328 u16 16),(R Z2482 u111 111),(R Z2482 u111 111)⟩,Z3596⟩⟩,⟨⟨⟨Z35,(R Z4006 u8 8),Z35,Z35⟩,⟨(R u87 Z1070 87),Z5025,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1888,Z6829,Z1888,Z1888⟩,⟨(R u113 Z2713 113),Z7468,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4331,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1318 26),Z5319,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2085,(R (R Z7000 u64 64) u70 70),Z2085,Z2085⟩,⟨(R Z2888 u88 88),(R (R Z7640 u24 24) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z590 u16 16),Z4680,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1501,Z5676,Z1501,Z1501⟩,⟨(R u107 Z2275 107),(R (R (R Z7232 u24 24) u74 74) u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 Z3307 124),(R Z7753 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u78 Z816 78),(R Z4870 u8 8),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1674,(R (R Z6034 u70 70) u74 74),Z1674,Z1674⟩,⟨(R u113 Z2514 113),(R Z7348 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4062,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1113,Z5204,Z1113,Z1113⟩,⟨Z1964,(R (R Z6903 u70 70) u74 74),Z1964,Z1964⟩,⟨Z2764,(R (R Z7506 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u87 Z334 87),Z4494,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1383,Z5368,Z1383,Z1383⟩,⟨Z2101,(R (R Z7070 u24 24) u88 88),Z2101,Z2101⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7657 u24 24) u88 88),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4769 u8 8),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u62 Z1534 62),Z5718,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u109 Z2323 109),(R Z7253 u74 74),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3378,Z7789,Z3378,Z3378⟩⟩,⟨⟨Z921,Z4926,Z921,Z921⟩,⟨Z1768,(R (R Z6474 u24 24) u88 88),Z1768,Z1768⟩,⟨(R u49 Z2530 49),(R Z7374 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3756⟩⟩,⟨⟨⟨Z156,Z4108,Z156,Z156⟩,⟨(R u87 Z1188 87),Z5258,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2021,(R Z6936 u70 70),Z2021,Z2021⟩,⟨(R u127 Z2815 127),(R (R Z7573 u24 24) u88 88),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z401 u70 70),Z4534,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1418,Z5449,Z1418,Z1418⟩,⟨(R Z2203 u74 74),(R (R (R (R Z7176 u16 16) u24 24) u74 74) u88 88),(R Z2203 u74 74),(R Z2203 u74 74)⟩,⟨(R u124 (R Z3101 u123 123) 124),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨(R u78 (R (R Z719 u70 70) u74 74) 78),(R Z4794 u8 8),(R u78 (R (R Z719 u70 70) u74 74) 78),(R u78 (R (R Z719 u70 70) u74 74) 78)⟩,⟨(R u127 Z1605 127),Z5757,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 Z2360 109),(R (R Z7289 u64 64) u74 74),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3501,(R Z7847 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u87 Z980 87),Z4955,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u107 Z1818 107),(R (R Z6730 u64 64) u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2602 113),Z7414,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1025,Z5007,Z1025,Z1025⟩,⟨Z1870,(R (R Z6806 u24 24) u88 88),Z1870,Z1870⟩,⟨(R u124 Z2669 124),Z7444,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z188,Z4254,Z188,Z188⟩,⟨(R Z1305 u90 90),Z5287,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2060,(R (R (R Z6978 u24 24) u70 70) u88 88),Z2060,Z2060⟩,⟨(R (R Z2862 u24 24) u64 64),Z7623,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4608,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1471,Z5654,Z1471,Z1471⟩,⟨(R u43 Z2243 43),(R (R Z7201 u64 64) u74 74),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u127 Z3241 127),Z7728,(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩,⟨⟨(R Z774 u111 111),(R Z4852 u8 8),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5807,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R Z2486 u111 111),(R (R (R Z7335 u16 16) u24 24) u88 88),(R Z2486 u111 111),(R Z2486 u111 111)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4016 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1082 87),Z5036,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 Z1918 109),Z6843,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2720 113),Z7477,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4346,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u26 Z1322 26),Z5323,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2089,(R Z7007 u70 70),Z2089,Z2089⟩,⟨(R u49 Z2895 49),(R (R Z7645 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z599,(R Z4735 u8 8),Z599,Z599⟩,⟨Z1515,Z5687,Z1515,Z1515⟩,⟨(R u45 Z2299 45),(R (R (R Z7236 u24 24) u74 74) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3319,(R Z7765 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z820,(R Z4877 u8 8),Z820,Z820⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z6186 u24 24) u74 74) u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),(R Z7353 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4077,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1126,Z5213,Z1126,Z1126⟩,⟨Z1975,(R (R Z6908 u70 70) u74 74),Z1975,Z1975⟩,⟨Z2776,(R (R (R Z7511 u24 24) u64 64) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z341,Z4513,Z341,Z341⟩,⟨Z1391,Z5377,Z1391,Z1391⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7112 u24 24) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z3089 124),(R (R Z7668 u24 24) u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4775 u8 8),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u78 Z1553 78),Z5726,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2327 109),(R Z7257 u74 74),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3439,Z7813,Z3439,Z3439⟩⟩,⟨⟨Z932,Z4930,Z932,Z932⟩,⟨Z1772,Z6506,Z1772,Z1772⟩,⟨(R u113 Z2550 113),(R Z7383 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3761⟩⟩,⟨⟨⟨Z172,Z4208,Z172,Z172⟩,⟨(R u87 Z1192 87),Z5262,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2032,(R Z6942 u70 70),Z2032,Z2032⟩,⟨(R u87 Z2820 87),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u65 Z446 65),Z4554,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1425 26),Z5459,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2212 43),(R (R Z7181 u16 16) u74 74),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R u78 (R (R Z723 u70 70) u74 74) 78),(R Z4804 u8 8),(R u78 (R (R Z723 u70 70) u74 74) 78),(R u78 (R (R Z723 u70 70) u74 74) 78)⟩,⟨(R u87 Z1609 87),Z5764,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7297 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3517⟩,⟨⟨Z989,Z4959,Z989,Z989⟩,⟨(R u107 Z1830 107),(R (R (R Z6752 u24 24) u74 74) u88 88),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2614 113),(R (R Z7424 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3976 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1036 u88 88),Z5014,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1877,(R (R Z6820 u24 24) u88 88),Z1877,Z1877⟩,⟨Z2673,Z7451,Z2673,Z2673⟩⟩,⟨⟨Z192,Z4272,Z192,Z192⟩,⟨(R u26 Z1310 26),Z5294,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2076,(R Z6985 u70 70),Z2076,Z2076⟩,⟨Z2867,(R Z7632 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z558 107),Z4632,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1489,Z5659,Z1489,Z1489⟩,⟨(R u43 Z2249 43),(R Z7216 u74 74),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u127 (R Z3261 u111 111) 127),Z7734,(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩,⟨⟨(R u78 Z805 78),(R Z4859 u8 8),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1657,Z5823,Z1657,Z1657⟩,⟨(R u113 Z2506 113),(R (R (R Z7339 u16 16) u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4028 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,Z5047,Z1095,Z1095⟩,⟨(R u109 Z1931 109),Z6851,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2734,(R Z7485 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4356,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u26 Z1326 26),Z5357,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2093,(R Z7025 u70 70),Z2093,Z2093⟩,⟨(R Z2942 u123 123),(R (R Z7649 u24 24) u88 88),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R Z612 u74 74),(R Z4741 u8 8),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1519,Z5698,Z1519,Z1519⟩,⟨(R u45 Z2310 45),(R Z7242 u74 74),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3328,Z7772,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4884 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1731,(R Z6262 u16 16),Z1731,Z1731⟩,⟨Z2522,(R Z7360 u16 16),Z2522,Z2522⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4084,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1142 u70 70) u88 88),Z5217,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R Z1991 u70 70),(R (R Z6915 u70 70) u74 74),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2783,Z7555,Z2783,Z2783⟩⟩,⟨⟨(R u87 Z345 87),Z4520,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1409 u123 123),Z5403,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨Z2155,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2155,Z2155⟩,⟨(R u124 Z3093 124),(R (R Z7673 u24 24) u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4779 u8 8),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1573,Z5734,Z1573,Z1573⟩,⟨(R u45 Z2331 45),(R Z7272 u74 74),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3465,(R Z7822 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R Z959 u23 23),Z4937,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1779,(R Z6598 u64 64),Z1779,Z1779⟩,⟨(R u113 Z2554 113),(R Z7388 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3771⟩⟩,⟨⟨⟨Z176,Z4216,Z176,Z176⟩,⟨(R (R u87 Z1196 87) u88 88),Z5269,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R Z2043 u111 111),(R (R Z6958 u64 64) u70 70),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u127 Z2827 127),Z7586,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u26 Z469 26),Z4562,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1445,Z5467,Z1445,Z1445⟩,⟨(R u43 Z2218 43),(R (R Z7186 u16 16) u74 74),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7693,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4808 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u127 (R u87 Z1613 87) 127),Z5774,(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,⟨(R Z2457 u16 16),(R Z7305 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3528⟩,⟨⟨Z998,Z4991,Z998,Z998⟩,⟨Z1849,(R (R (R Z6767 u16 16) u24 24) u88 88),Z1849,Z1849⟩,⟨Z2647,(R (R Z7429 u24 24) u88 88),Z2647,Z2647⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3991 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1041 u88 88),Z5021,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1884,(R (R Z6825 u24 24) u88 88),Z1884,Z1884⟩,⟨(R u49 Z2688 49),Z7456,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4326,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1314 26),Z5315,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2080,(R (R Z6991 u64 64) u70 70),Z2080,Z2080⟩,⟨Z2878,(R (R Z7636 u24 24) u88 88),Z2878,Z2878⟩⟩,⟨⟨Z579,Z4660,Z579,Z579⟩,⟨Z1497,Z5667,Z1497,Z1497⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R (R Z7227 u24 24) u74 74) u88 88),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7740 u64 64),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨Z809,(R Z4863 u8 8),Z809,Z809⟩,⟨Z1664,Z5839,Z1664,Z1664⟩,⟨(R u113 Z2510 113),(R Z7343 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4036 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,Z5199,Z1103,Z1103⟩,⟨Z1955,(R Z6877 u64 64),Z1955,Z1955⟩,⟨(R u62 Z2749 62),Z7497,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z328,Z4476,Z328,Z328⟩,⟨Z1360,Z5364,Z1360,Z1360⟩,⟨Z2097,(R Z7032 u70 70),Z2097,Z2097⟩,⟨(R u62 (R u26 Z2964 26) 62),(R (R Z7653 u24 24) u88 88),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨Z616,(R Z4745 u8 8),Z616,Z616⟩,⟨(R u62 (R u26 Z1526 26) 62),Z5711,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u109 Z2315 109),(R (R Z7247 u64 64) u74 74),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,(R Z7781 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4894 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1749,(R (R Z6402 u24 24) u88 88),Z1749,Z1749⟩,⟨(R u49 Z2526 49),(R Z7366 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3713⟩⟩,⟨⟨⟨Z139,Z4100,Z139,Z139⟩,⟨(R (R Z1147 u70 70) u88 88),Z5251,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R Z1995 u70 70),(R (R Z6928 u16 16) u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2787,(R (R Z7568 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z386,Z4529,Z386,Z386⟩,⟨Z1413,Z5444,Z1413,Z1413⟩,⟨Z2178,Z7140,Z2178,Z2178⟩,⟨(R u124 Z3097 124),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4788 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1599,Z5753,Z1599,Z1599⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7281 u74 74),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3495,Z7838,Z3495,Z3495⟩⟩,⟨⟨(R u87 Z969 87),Z4945,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1784,Z6694,Z1784,Z1784⟩,⟨(R u113 Z2558 113),(R (R Z7397 u16 16) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3795⟩⟩,⟨⟨⟨Z180,Z4224,Z180,Z180⟩,⟨Z1254,Z5273,Z1254,Z1254⟩,⟨(R Z2048 u111 111),(R Z6965 u70 70),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u87 Z2832 87),Z7595,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z512,Z4570,Z512,Z512⟩,⟨(R u124 Z1449 124),Z5482,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2226 107),(R Z7191 u74 74),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z3176 62),Z7703,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z753,(R Z4840 u8 8),Z753,Z753⟩,⟨(R u127 Z1617 127),Z5790,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨Z2476,(R Z7312 u16 16),Z2476,Z2476⟩,Z3572⟩,⟨⟨Z1005,Z4996,Z1005,Z1005⟩,⟨Z1858,(R Z6775 u16 16),Z1858,Z1858⟩,⟨(R Z2653 u60 60),Z7434,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1019,Z5004,Z1019,Z1019⟩,⟨Z1866,Z6791,Z1866,Z1866⟩,⟨Z2664,Z7440,Z2664,Z2664⟩⟩,⟨⟨Z185,Z4236,Z185,Z185⟩,⟨(R Z1301 u90 90),Z5281,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2054,(R (R (R Z6975 u24 24) u70 70) u88 88),Z2054,Z2054⟩,⟨Z2846,(R Z7617 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z545 107),Z4594,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1460 u90 90),Z5495,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2239 107),(R Z7198 u74 74),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u62 Z3183 62),Z7721,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z767,(R Z4849 u8 8),Z767,Z767⟩,⟨(R (R Z1648 u16 16) u64 64),Z5798,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R Z2483 u111 111),(R (R (R Z7332 u16 16) u24 24) u88 88),(R Z2483 u111 111),(R Z2483 u111 111)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4008 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1071 87),Z5030,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1889,Z6832,Z1889,Z1889⟩,⟨(R u113 Z2714 113),Z7472,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4332,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1319 26),Z5320,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2086,(R Z7002 u70 70),Z2086,Z2086⟩,⟨(R Z2889 u88 88),(R (R Z7641 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z591 u16 16),Z4694,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1509,Z5681,Z1509,Z1509⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R (R Z7233 u24 24) u74 74) u88 88),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3308 124),Z7754,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R u78 Z817 78),(R Z4871 u8 8),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R Z1675 u88 88),(R (R (R Z6054 u24 24) u70 70) u88 88),(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨(R u113 Z2515 113),(R Z7349 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4063,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,Z5210,Z1114,Z1114⟩,⟨Z1967,(R (R (R (R Z6905 u24 24) u70 70) u74 74) u88 88),Z1967,Z1967⟩,⟨Z2770,(R (R Z7507 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z335,Z4496,Z335,Z335⟩,⟨Z1387,Z5369,Z1387,Z1387⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7108 u24 24) u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3015 43),(R (R Z7658 u24 24) u88 88),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4772 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u62 (R u26 Z1537 26) 62),Z5719,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u109 Z2324 109),(R Z7254 u74 74),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3432,(R Z7790 u64 64),Z3432,Z3432⟩⟩,⟨⟨Z922,Z4927,Z922,Z922⟩,⟨Z1769,(R (R Z6482 u24 24) u88 88),Z1769,Z1769⟩,⟨(R u49 Z2531 49),(R Z7377 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3758⟩⟩,⟨⟨⟨Z157,Z4190,Z157,Z157⟩,⟨(R u87 Z1189 87),Z5259,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2022,(R Z6937 u70 70),Z2022,Z2022⟩,⟨(R u87 Z2817 87),(R (R Z7574 u24 24) u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4536,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1419,Z5450,Z1419,Z1419⟩,⟨(R Z2204 u74 74),(R (R Z7177 u16 16) u74 74),(R Z2204 u74 74),(R Z2204 u74 74)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R (R Z7682 u24 24) u88 88),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u78 (R Z720 u74 74) 78),(R Z4801 u8 8),(R u78 (R Z720 u74 74) 78),(R u78 (R Z720 u74 74) 78)⟩,⟨(R u87 Z1606 87),Z5761,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7292 u64 64) u74 74),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3505,(R Z7848 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u87 Z981 87),Z4956,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u107 Z1819 107),(R (R Z6736 u24 24) u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2604 113),Z7417,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1029,Z5008,Z1029,Z1029⟩,⟨Z1873,Z6814,Z1873,Z1873⟩,⟨Z2670,Z7447,Z2670,Z2670⟩⟩,⟨⟨Z189,Z4256,Z189,Z189⟩,⟨Z1306,Z5288,Z1306,Z1306⟩,⟨Z2061,(R (R (R Z6979 u24 24) u70 70) u88 88),Z2061,Z2061⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7626 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4624,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1477,Z5655,Z1477,Z1477⟩,⟨(R u43 Z2244 43),(R (R (R Z7203 u24 24) u74 74) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u127 Z3246 127),(R Z7729 u64 64),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R Z775 u111 111),(R Z4853 u8 8),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1652,Z5817,Z1652,Z1652⟩,⟨(R u49 Z2490 49),(R (R (R Z7336 u16 16) u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4020 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1083 87),Z5038,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 Z1924 109),Z6846,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2725 113),(R Z7478 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4348,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u26 Z1323 26),Z5352,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2090,(R (R Z7008 u64 64) u70 70),Z2090,Z2090⟩,⟨(R u113 Z2924 113),(R (R Z7646 u24 24) u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z608,(R Z4736 u8 8),Z608,Z608⟩,⟨Z1516,Z5688,Z1516,Z1516⟩,⟨(R u45 Z2300 45),(R (R (R (R Z7237 u24 24) u64 64) u74 74) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3321,Z7766,Z3321,Z3321⟩⟩,⟨⟨Z828,(R Z4878 u8 8),Z828,Z828⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6206 u74 74),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2519 113),(R Z7354 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4078,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,Z5214,Z1128,Z1128⟩,⟨Z1981,(R (R Z6910 u70 70) u74 74),Z1981,Z1981⟩,⟨Z2779,(R Z7530 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u87 Z342 87),Z4514,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1394,Z5378,Z1394,Z1394⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7113 u24 24) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z3090 124),(R (R Z7669 u24 24) u88 88),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4776 u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u78 Z1559 78),Z5727,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7259 u74 74),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3460,(R Z7814 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R Z933 u90 90),Z4931,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1774,Z6510,Z1774,Z1774⟩,⟨(R u113 Z2551 113),(R Z7384 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3762⟩⟩,⟨⟨⟨Z173,Z4210,Z173,Z173⟩,⟨(R u87 Z1193 87),Z5263,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2035,(R Z6944 u70 70),Z2035,Z2035⟩,⟨(R u127 Z2821 127),Z7578,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4556,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1427 26),Z5464,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2213 43),(R (R Z7182 u16 16) u74 74),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨Z724,(R Z4805 u8 8),Z724,Z724⟩,⟨Z1610,Z5768,Z1610,Z1610⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7298 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3519⟩,⟨⟨Z991,Z4960,Z991,Z991⟩,⟨Z1833,(R Z6753 u74 74),Z1833,Z1833⟩,⟨(R u113 Z2617 113),(R (R Z7425 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3982 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1037 u88 88),Z5015,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1878,(R (R Z6822 u24 24) u88 88),Z1878,Z1878⟩,⟨(R u124 Z2674 124),(R Z7452 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z193,Z4274,Z193,Z193⟩,⟨(R u26 Z1311 26),Z5298,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2077,(R Z6987 u70 70),Z2077,Z2077⟩,⟨Z2868,(R (R Z7633 u24 24) u88 88),Z2868,Z2868⟩⟩,⟨⟨Z559,Z4636,Z559,Z559⟩,⟨Z1490,Z5664,Z1490,Z1490⟩,⟨(R u43 Z2251 43),(R Z7217 u74 74),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u127 (R (R Z3262 u111 111) u123 123) 127),Z7735,(R u127 (R (R Z3262 u111 111) u123 123) 127),(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4860 u8 8),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1658,Z5824,Z1658,Z1658⟩,⟨(R u113 Z2507 113),(R (R (R Z7340 u16 16) u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4030 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1100,Z5193,Z1100,Z1100⟩,⟨Z1939,Z6854,Z1939,Z1939⟩,⟨(R u62 Z2736 62),Z7486,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z300,Z4470,Z300,Z300⟩,⟨(R u26 Z1327 26),Z5358,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2094,(R (R Z7026 u64 64) u70 70),Z2094,Z2094⟩,⟨Z2946,(R (R Z7650 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R Z613 u74 74),(R Z4742 u8 8),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u26 Z1520 26),Z5708,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2311 45),(R Z7243 u74 74),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3339,(R Z7775 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4885 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1742,(R (R Z6302 u24 24) u88 88),Z1742,Z1742⟩,⟨(R u49 Z2523 49),(R (R Z7361 u16 16) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4088,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1144 u70 70) u88 88),Z5218,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R Z1992 u70 70),(R (R (R Z6916 u64 64) u70 70) u74 74),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2784 u126 126),(R Z7556 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u87 Z346 87),Z4522,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1410 u123 123),Z5404,(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨Z2175,Z7128,Z2175,Z2175⟩,⟨(R u124 Z3094 124),(R (R Z7674 u24 24) u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4780 u8 8),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1575,Z5738,Z1575,Z1575⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7274 u74 74),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3467,(R Z7829 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z960,Z4940,Z960,Z960⟩,⟨Z1780,(R Z6599 u64 64),Z1780,Z1780⟩,⟨(R u113 Z2555 113),(R Z7390 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3773⟩⟩,⟨⟨⟨Z177,Z4218,Z177,Z177⟩,⟨(R (R u87 Z1197 87) u88 88),Z5270,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R Z2044 u111 111),(R (R (R Z6959 u24 24) u70 70) u88 88),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u127 (R u87 Z2828 87) 127),Z7588,(R u127 (R u87 Z2828 87) 127),(R u127 (R u87 Z2828 87) 127)⟩⟩,⟨⟨(R u26 Z473 26),Z4564,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u124 Z1446 124),Z5468,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u43 Z2223 43),(R (R (R Z7187 u16 16) u64 64) u74 74),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7695,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4809 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u127 Z1614 127),Z5775,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7306 u16 16) u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3531⟩,⟨⟨Z999,Z4992,Z999,Z999⟩,⟨Z1850,(R Z6768 u16 16),Z1850,Z1850⟩,⟨(R Z2650 u60 60),(R (R Z7430 u24 24) u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3992 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,Z5022,Z1042,Z1042⟩,⟨Z1885,(R (R Z6826 u24 24) u88 88),Z1885,Z1885⟩,⟨(R u49 Z2694 49),Z7457,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4328,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1315 26),Z5316,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2081,(R Z6992 u70 70),Z2081,Z2081⟩,⟨Z2880,(R (R Z7637 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R Z586 u16 16),Z4673,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1498,Z5668,Z1498,Z1498⟩,⟨(R u107 Z2272 107),(R (R (R Z7228 u24 24) u74 74) u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7742,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z811,(R Z4864 u8 8),Z811,Z811⟩,⟨Z1667,Z5843,Z1667,Z1667⟩,⟨(R u113 Z2511 113),(R Z7344 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4054,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1104,Z5200,Z1104,Z1104⟩,⟨Z1956,(R (R (R Z6889 u24 24) u70 70) u88 88),Z1956,Z1956⟩,⟨Z2750,(R (R Z7501 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u87 Z329 87),Z4486,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1367,Z5365,Z1367,Z1367⟩,⟨Z2098,(R (R Z7033 u64 64) u70 70),Z2098,Z2098⟩,⟨(R u62 (R u26 Z2965 26) 62),(R (R Z7654 u24 24) u88 88),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R Z617 u74 74),(R Z4746 u8 8),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u62 Z1528 62),Z5712,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u109 Z2316 109),(R Z7248 u74 74),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3372,Z7782,Z3372,Z3372⟩⟩,⟨⟨Z883,Z4921,Z883,Z883⟩,⟨Z1754,(R (R Z6454 u24 24) u88 88),Z1754,Z1754⟩,⟨(R u49 Z2527 49),(R Z7368 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3716⟩⟩,⟨⟨⟨Z141,Z4102,Z141,Z141⟩,⟨(R u87 Z1185 87),Z5252,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2017,(R Z6933 u70 70),Z2017,Z2017⟩,⟨Z2790,(R (R Z7569 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨Z388,Z4530,Z388,Z388⟩,⟨(R u26 Z1414 26),Z5445,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2180,(R (R Z7173 u16 16) u74 74),Z2180,Z2180⟩,⟨(R u124 Z3098 124),(R (R Z7678 u24 24) u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4789 u8 8),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u87 Z1600 87),Z5754,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2356 109),(R (R Z7282 u64 64) u74 74),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3496,(R Z7839 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z970,Z4946,Z970,Z970⟩,⟨(R u43 Z1789 43),(R (R Z6714 u70 70) u74 74),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),(R (R Z7399 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3799⟩⟩,⟨⟨⟨Z181,Z4228,Z181,Z181⟩,⟨(R u26 Z1255 26),Z5277,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2049,(R Z6967 u70 70),Z2049,Z2049⟩,⟨(R u127 (R u87 Z2833 87) 127),(R Z7596 u64 64),(R u127 (R u87 Z2833 87) 127),(R u127 (R u87 Z2833 87) 127)⟩⟩,⟨⟨(R u43 Z519 43),Z4572,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1456,Z5483,Z1456,Z1456⟩,⟨(R u107 Z2228 107),(R Z7192 u74 74),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7704 u64 64),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨Z755,(R Z4842 u8 8),Z755,Z755⟩,⟨(R u127 (R u87 Z1618 87) 127),Z5791,(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨Z2479,(R Z7316 u16 16),Z2479,Z2479⟩,Z3589⟩,⟨⟨Z1009,Z4997,Z1009,Z1009⟩,⟨Z1859,(R Z6777 u16 16),Z1859,Z1859⟩,⟨(R Z2654 u60 60),Z7435,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31240 ok31240)
