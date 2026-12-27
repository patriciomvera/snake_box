import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s25253 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 139648916504606) (lf 548869) (lf 548869)) (node (lf 130304812884109) (lf 1144008871808335916) (lf 130304812884109) (lf 130304812884109)) (node (lf 132505178595529) (lf 130856045215854) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507191877809) (lf 9002839868166017318962) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9597722763) (lf 109964249595968) (lf 9597722763) (lf 9597722763)) (node (lf 9076653869361651826838) (lf 139646433230894) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608356753915930) (lf 846770197829599244) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1121531563521802424)) (node (node (lf 12416360585) (lf 1116985074618007582) (lf 12416360585) (lf 12416360585)) (node (lf 140200551866551) (lf 9371873833230728282170) (lf 140200551866551) (lf 140200551866551)) (node (lf 15906709733) (lf 846774596413046804) (lf 15906709733) (lf 15906709733)) (lf 3227941)) (node (node (lf 31338833174565) (lf 7379472340983537303592) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906121) (lf 1117004865827766348) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846266603) (lf 8560090982201348735014) (lf 16846266603) (lf 16846266603)) (lf 3162467))) (node (node (node (lf 1597587) (lf 107213927448620) (lf 1597587) (lf 1597587)) (node (lf 11879678120) (lf 1144008871808598060) (lf 11879678120) (lf 11879678120)) (node (lf 134704470204565) (lf 16376389748) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 12617973816) (lf 2007157) (lf 2007157))) (node (node (lf 13758734477) (lf 139651063988288) (lf 13758734477) (lf 13758734477)) (node (lf 16711622825) (lf 100063880151094) (lf 16711622825) (lf 16711622825)) (node (lf 6510321741) (lf 8707691942095406694412) (lf 6510321741) (lf 6510321741)) (lf 1144052310303654074)) (node (node (lf 1269901) (lf 6442827806) (lf 1269901) (lf 1269901)) (node (lf 1613893) (lf 109959484866624) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 129752305074196) (lf 15638257863) (lf 15638257863)) (lf 3391797)) (node (node (lf 128105521160359) (lf 1080956277062369320) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551710789) (lf 116556554829908) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792429645) (lf 1044931881982558250) (lf 68726792429645) (lf 68726792429645)) (lf 3482023))) (node (node (node (lf 11074117765) (lf 13087244334) (lf 11074117765) (lf 11074117765)) (node (lf 7852204083) (lf 927843783054671918) (lf 7852204083) (lf 7852204083)) (node (lf 1777863) (lf 801737499822407688) (lf 1777863) (lf 1777863)) (node (lf 2023543) (lf 15839232108) (lf 2023543) (lf 2023543))) (node (node (lf 18253709320) (lf 1144027568137027662) (lf 18253709320) (lf 18253709320)) (node (lf 138001528610995) (lf 8855392018564662329398) (lf 138001528610995) (lf 138001528610995)) (node (lf 193520556818524) (lf 97866064740366) (lf 193520556818524) (lf 193520556818524)) (lf 1148555360443547838)) (node (node (lf 86441664369572064459407374) (lf 109955995140126) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670170696942895236) (lf 1117009263874179136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205487820872) (lf 1062946280089419812) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3178821)) (node (node (lf 32438747504683) (lf 1144006672785571880) (lf 32438747504683) (lf 32438747504683)) (node (lf 130306155323533) (lf 116011094343692) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080994218401956012) (lf 8707908131370195288106) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3441021))) (node (node (node (lf 13355835527) (lf 100066497888310) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407757334) (lf 954875276826345518) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901717) (lf 129751499767816) (lf 8120901717) (lf 8120901717)) (lf 2039929)) (node (node (lf 14295408773) (lf 1117024662070427760) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956091) (lf 102261024358458) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892515) (lf 91269397528596) (lf 1892515) (lf 1892515)) (lf 3293453)) (node (node (lf 8412490009117514285188) (lf 113256140750878) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12101532535098123517960) (lf 927851482723237960) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 136904835899561) (lf 1098981674178215972) (lf 136904835899561) (lf 136904835899561)) (lf 3424597)) (node (node (lf 103915728511147) (lf 8855256905078282829868) (lf 103915728511147) (lf 103915728511147)) (node (lf 131405666967755) (lf 116011094556710) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735759) (lf 13960183984) (lf 140203907735759) (lf 140203907735759)) (lf 10939269150)))) (node (node (node (node (lf 1138821) (lf 107213658521640) (lf 1138821) (lf 1138821)) (node (lf 25841409253391) (lf 918828888426643500) (lf 25841409253391) (lf 25841409253391)) (node (lf 131955422773448) (lf 1540191) (lf 131955422773448) (lf 131955422773448)) (node (lf 132506789224625) (lf 1071960077353467954) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403045515) (lf 116561319460928) (lf 10403045515) (lf 10403045515)) (node (lf 3825655849) (lf 139646433460270) (lf 3825655849) (lf 3825655849)) (node (lf 2056413) (lf 828759097855115276) (lf 2056413) (lf 2056413)) (lf 2056315)) (node (node (lf 14564139145) (lf 837764092583575582) (lf 14564139145) (lf 14564139145)) (node (lf 17047216314) (lf 9371900854828492554298) (lf 17047216314) (lf 17047216314)) (node (lf 16443613413) (lf 97866467393556) (lf 16443613413) (lf 16443613413)) (lf 3211559)) (node (node (lf 57727112241161) (lf 9150359772062875484200) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 9372062994310682837068) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 1062952877293404198) (lf 16040943819) (lf 16040943819)) (lf 3178857))) (node (node (node (lf 2483101701) (lf 10939269166) (lf 2483101701) (lf 2483101701)) (node (lf 16107577512) (lf 837769590141796398) (lf 16107577512) (lf 16107577512)) (node (lf 9003002017000365523092) (lf 6124985639985762959368) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867093) (lf 13960151096) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301854223) (lf 1117002671837872200) (lf 5301854223) (lf 5301854223)) (node (lf 11585104751532957909018) (lf 9371846809433940754486) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8389369933) (lf 1098981672567603212) (lf 8389369933) (lf 8389369933)) (lf 1711436586065756252)) (node (node (lf 1220749) (lf 837769590141796382) (lf 1220749) (lf 1220749)) (node (lf 97926681079912863791333380) (lf 1080976068271767616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 91270471270436) (lf 16577781927) (lf 16577781927)) (lf 3424567)) (node (node (lf 128104984289445) (lf 9150485872852442087464) (lf 128104984289445) (lf 128104984289445)) (node (lf 12249052438445024641036) (lf 9372062998708729348180) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 110016382146554406048989228) (lf 8707664936990316838954) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3375481))) (node (node (node (lf 13221798021) (lf 100059853537315) (lf 13221798021) (lf 13221798021)) (node (lf 3825508373) (lf 1116994970222805038) (lf 3825508373) (lf 3825508373)) (node (lf 2023635) (lf 11812274184) (lf 2023635) (lf 2023635)) (node (lf 8121147447) (lf 134153170223166) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 1117009268907638868) (lf 12013707411) (lf 12013707411)) (node (lf 7010609527555859234970) (lf 1116992771199860790) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876647) (lf 13959806990) (lf 876647) (lf 876647)) (lf 3162371)) (node (node (lf 417827) (lf 131948912050206) (lf 417827) (lf 417827)) (node (lf 13893181639) (lf 136347495694400) (lf 13893181639) (lf 13893181639)) (node (lf 108807751488355205487591464) (lf 846774597486788644) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3342661)) (node (node (lf 102815948431499) (lf 918828887084220460) (lf 102815948431499) (lf 102815948431499)) (node (lf 8707854109071898132676) (lf 116010289053710) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856929839) (lf 134151828045866) (lf 62129856929839) (lf 62129856929839)) (lf 3408255))) (node (node (node (lf 1122313) (lf 918841538850160698) (lf 1122313) (lf 1122313)) (node (lf 105015777091735) (lf 954876376337989678) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564368585) (lf 81373255860236) (lf 14564368585) (lf 14564368585)) (lf 13872496543863466164280)) (node (node (lf 1237139) (lf 136350381604984) (lf 1237139) (lf 1237139)) (node (lf 35738356146207) (lf 1144016568389730362) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990851) (lf 93468420816916) (lf 1990851) (lf 1990851)) (lf 3490065)) (node (node (lf 30239724216359) (lf 131948912312350) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035271) (lf 954873080487510088) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789159081) (lf 13959987236) (lf 132506789159081) (lf 132506789159081)) (lf 3408215)) (node (node (lf 130303739125925) (lf 837764092986343468) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405666967695) (lf 14966669354) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080995317913796814) (lf 1062957276011003972) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 112163272884254)))) (node (node (node (node (lf 1138823) (lf 107213659013160) (lf 1138823) (lf 1138823)) (node (lf 61026049810447) (lf 927836089560449068) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728707) (lf 14161576004) (lf 1728707) (lf 1728707)) (node (lf 1990771) (lf 936856486578520114) (lf 1990771) (lf 1990771))) (node (node (lf 13624500363) (lf 131954482479168) (lf 13624500363) (lf 13624500363)) (node (lf 66524279136297) (lf 9371783759039157452854) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728715) (lf 1044931879969292300) (lf 1728715) (lf 1728715)) (lf 8389615675)) (node (node (lf 2080595979) (lf 954857684640038942) (lf 2080595979) (lf 2080595979)) (node (lf 175926223028280) (lf 1144016568389992506) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443547813) (lf 101165002326036) (lf 16443547813) (lf 16443547813)) (lf 3195179)) (node (node (lf 57728185999369) (lf 927833887449923624) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302231115) (lf 954876379022393422) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 13960003622) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178861))) (node (node (node (lf 2483200005) (lf 116561319460910) (lf 2483200005) (lf 2483200005)) (node (lf 92487031319406406267060242) (lf 954863182198259758) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 729111) (lf 792724803009429512) (lf 729111) (lf 729111)) (node (lf 8389566549) (lf 134152767569976) (lf 8389566549) (lf 8389566549))) (node (node (lf 113259295359110) (lf 112163273048140) (lf 113259295359110) (lf 113259295359110)) (node (lf 105016045559963) (lf 918834387863830582) (lf 105016045559963) (lf 105016045559963)) (node (lf 794719) (lf 129751768203276) (lf 794719) (lf 794719)) (lf 14093884496544902398014)) (node (node (lf 1810573) (lf 1080963973643681822) (lf 1810573) (lf 1810573)) (node (lf 125907840344261) (lf 954876376337989696) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642343) (lf 8707628904894762926116) (lf 66528037642343) (lf 66528037642343)) (lf 3350935)) (node (node (lf 101716705222793) (lf 927833890537193512) (lf 101716705222793) (lf 101716705222793)) (node (lf 130306155323595) (lf 136347764326496) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900154029) (lf 101166478721066) (lf 130307900154029) (lf 130307900154029)) (lf 3473785))) (node (node (node (lf 2617319431) (lf 900827140072210486) (lf 2617319431) (lf 2617319431)) (node (lf 1387172460663029796) (lf 113254932676654) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 1826967) (lf 114361826869256) (lf 1826967) (lf 1826967)) (node (lf 17114800375) (lf 1099005866386817128) (lf 17114800375) (lf 17114800375))) (node (node (lf 1220629) (lf 1144030866671910996) (lf 1220629) (lf 1220629)) (node (lf 9224218816401005428890) (lf 9372026953419035902006) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892581) (lf 6789140490831622602772) (lf 1892581) (lf 1892581)) (lf 3285391)) (node (node (lf 1466531) (lf 109957605818398) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 131949717749824) (lf 13893165191) (lf 13893165191)) (node (lf 132506789404841) (lf 9002812838871671652388) (lf 132506789404841) (lf 132506789404841)) (lf 3391821)) (node (node (lf 1053936882281627786) (lf 1116987273641312300) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8707854107422429315212) (lf 1098994317085540366) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856700463) (lf 1062947380406353970) (lf 62129856700463) (lf 62129856700463)) (lf 92369915805726))) (node (node (node (lf 11342520453) (lf 107214866743354) (lf 11342520453) (lf 11342520453)) (node (lf 105015642841255) (lf 113258019799086) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777865) (lf 8707601870102859120652) (lf 1777865) (lf 1777865)) (lf 136905775554793)) (node (node (lf 12282159239) (lf 139648916504700) (lf 12282159239) (lf 12282159239)) (node (lf 34638576148511) (lf 900822188377571386) (lf 34638576148511) (lf 34638576148511)) (node (lf 7852597349) (lf 855780696156258324) (lf 7852597349) (lf 7852597349)) (lf 3359007)) (node (node (lf 88859811120682653817520134) (lf 1117024657037197342) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035269) (lf 1144024264971386952) (lf 128107132035269) (lf 128107132035269)) (node (lf 8855486620552901755048) (lf 792727004045983782) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3318163)) (node (node (lf 103915728511141) (lf 900814488306450476) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405532684431) (lf 1826992) (lf 131405532684431) (lf 131405532684431)) (node (lf 202317723713644) (lf 1062977067220303976) (lf 202317723713644) (lf 202317723713644)) (lf 10939531294)))) (node (node (node (node (lf 1204363) (lf 94568939257900) (lf 1204363) (lf 1204363)) (node (lf 11142328842320922066958) (lf 954857687324721196) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 64327135043605) (lf 15839420524) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 114361827262520) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887797121270128132100) (lf 13087244352) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 66524816023593) (lf 954863182198341686) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056347) (lf 846774595876175884) (lf 2056347) (lf 2056347)) (lf 17114816747)) (node (node (lf 1269899) (lf 1144008871808172062) (lf 1269899) (lf 1269899)) (node (lf 565315) (lf 954873077803057216) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 104463537258516) (lf 7047274535) (lf 7047274535)) (lf 3457327)) (node (node (lf 128104447402149) (lf 918826688061112360) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772278987) (lf 1117005965608026190) (lf 15772278987) (lf 15772278987)) (node (lf 68726792478765) (lf 801737502104109098) (lf 68726792478765) (lf 68726792478765)) (lf 3162479))) (node (node (node (lf 10000343173) (lf 131954482479150) (lf 10000343173) (lf 10000343173)) (node (lf 1089971177395601554) (lf 100063880069166) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974871) (lf 792727002032717832) (lf 974871) (lf 974871)) (node (lf 136355885498596) (lf 130855843889262) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1006739465) (lf 954876383787122766) (lf 1006739465) (lf 1006739465)) (node (lf 138001394393267) (lf 9150512902146787754038) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827023) (lf 91268994875406) (lf 1827023) (lf 1827023)) (lf 140204578889919)) (node (node (lf 10551960965571011592206) (lf 102261024309278) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111747289221) (lf 113258019799104) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642313) (lf 103365905514532) (lf 66528037642313) (lf 66528037642313)) (lf 3473729)) (node (node (lf 8560081976655523119240) (lf 92367299018792) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130306155323589) (lf 116011094310920) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 1071960076816597034) (lf 130307497500845) (lf 130307497500845)) (lf 3219847))) (node (node (node (lf 11208302727) (lf 954870335600754742) (lf 11208302727) (lf 11208302727)) (node (lf 31339772796967) (lf 136347495432238) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002143725928598) (lf 104462731952136) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577880247) (lf 134155988795496) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295408787) (lf 10939760736) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 900822184887844922) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 9002749779680795328532) (lf 1876131) (lf 1876131)) (lf 3211529)) (node (node (lf 95119098552453) (lf 1080976068271767582) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259970569) (lf 139646433460288) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803301) (lf 8707691955289546227748) (lf 136905372803301) (lf 136905372803301)) (lf 3457359)) (node (node (lf 59926403964965) (lf 819749694476828716) (lf 59926403964965) (lf 59926403964965)) (node (lf 12322848423038629232654) (lf 116010289233956) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 140203907735787) (lf 855785096081817656) (lf 140203907735787) (lf 140203907735787)) (lf 100066497314846))) (node (node (node (lf 1006739467) (lf 102265521143866) (lf 1006739467) (lf 1006739467)) (node (lf 7010591510958326464662) (lf 116556554731566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761883) (lf 91268860657676) (lf 761883) (lf 761883)) (lf 136905641238713)) (node (node (lf 12416376969) (lf 837761893560287262) (lf 12416376969) (lf 12416376969)) (node (lf 69823216705567) (lf 7822347331036307374138) (lf 69823216705567) (lf 69823216705567)) (node (lf 7315693605) (lf 1062946279015677972) (lf 7315693605) (lf 7315693605)) (lf 3490079)) (node (node (lf 1035920284480454790) (lf 774711497971826728) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128106595131529) (lf 954875277631717452) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 828759099599945766) (lf 7449976939) (lf 7449976939)) (lf 3473761)) (node (node (lf 130304812916909) (lf 94564442964012) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781650092566125265038) (lf 116011094704184) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192107217) (lf 15973351534) (lf 132507192107217) (lf 132507192107217)) (lf 136350381572126))))) (node (node (node (node (node (lf 90119) (lf 139651063988254) (lf 90119) (lf 90119)) (node (lf 8707655931444491223180) (lf 900814489917128748) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132505178579145) (lf 134154580099188) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 101167015591986) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10403029131) (lf 112163272884288) (lf 10403029131) (lf 10403029131)) (node (lf 9076653868811560468630) (lf 131949717749806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 7231889365801174908940) (lf 1827037) (lf 1827037)) (lf 9187586568371679461560)) (node (node (lf 1515657) (lf 92367298560030) (lf 1515657) (lf 1515657)) (node (lf 12819316918) (lf 954865382027067450) (lf 12819316918) (lf 12819316918)) (node (lf 16443580645) (lf 7010564470111323176980) (lf 16443580645) (lf 16443580645)) (lf 3309861)) (node (node (lf 22542605918217) (lf 7822194198753371848744) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769540) (lf 112158508318796) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726091) (lf 97867675353126) (lf 15906726091) (lf 15906726091)) (lf 3228003))) (node (node (node (lf 7158066364012550996100) (lf 107214597963822) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131953275011240) (lf 1116987273910353964) (lf 131953275011240) (lf 131953275011240)) (node (lf 9003002018649834406084) (lf 792710509358055432) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727597867123) (lf 104465953177656) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 918828891447050372) (lf 918844280247222307) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 136351858475176) (lf 1144014369366474806) (lf 136351858475176) (lf 136351858475176)) (node (lf 8389402717) (lf 101164465455116) (lf 8389402717) (lf 8389402717)) (lf 68727732084845)) (node (node (lf 1548443) (lf 136347495284766) (lf 1548443) (lf 1548443)) (node (lf 46734412161093) (lf 1144024264971190336) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 134150351650836) (lf 15638257831) (lf 15638257831)) (lf 3424565)) (node (node (lf 128104447402121) (lf 92367298756648) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710733) (lf 1144030862041153620) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 1062946280492073002) (lf 68726792233005) (lf 68726792233005)) (lf 3506545))) (node (node (node (lf 13221601413) (lf 139648916504622) (lf 13221601413) (lf 13221601413)) (node (lf 3422855189) (lf 954865381221548078) (lf 3422855189) (lf 3422855189)) (node (lf 2023641) (lf 114361021562888) (lf 2023641) (lf 2023641)) (node (lf 8121147507) (lf 15973449838) (lf 8121147507) (lf 8121147507))) (node (node (lf 1204243) (lf 116561319559252) (lf 1204243) (lf 1204243)) (node (lf 105015911211163) (lf 954863184882860086) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556818520) (lf 101164599672846) (lf 193520556818520) (lf 193520556818520)) (lf 1148555359906676926)) (node (node (lf 303139) (lf 112155286831134) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 116556554731584) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807751488355205487820840) (lf 1098975077108449316) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3195205)) (node (node (lf 90068884532267570048622626) (lf 819749693805674540) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 130306960629957) (lf 14161117196) (lf 130306960629957) (lf 130306960629957)) (node (lf 1067481769849749676) (lf 127554758180906) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3506557))) (node (node (node (lf 11208417415) (lf 1144014371850010678) (lf 11208417415) (lf 11208417415)) (node (lf 105015777091763) (lf 112156629106734) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288969) (lf 134149546344456) (lf 6510288969) (lf 6510288969)) (lf 66528440393833)) (node (node (lf 1237015) (lf 131952335093872) (lf 1237015) (lf 1237015)) (node (lf 35738356211759) (lf 1080966172667019322) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990891) (lf 792727002838024212) (lf 1990891) (lf 1990891)) (lf 3326221)) (node (node (lf 1026913085091496068) (lf 116554675683358) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114912455614661) (lf 9371873840927309676616) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108474212521) (lf 12617809956) (lf 128108474212521) (lf 128108474212521)) (lf 3473749)) (node (node (lf 97318390292621) (lf 9150404810258172526636) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858300559) (lf 122607359049770) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773485263) (lf 1540272) (lf 140203773485263) (lf 140203773485263)) (lf 13086752798)))) (node (node (node (node (lf 1204357) (lf 900827139132686376) (lf 1204357) (lf 1204357)) (node (lf 61026049810471) (lf 9150503889449974857772) (lf 61026049810471) (lf 61026049810471)) (node (lf 131955422757064) (lf 1827004) (lf 131955422757064) (lf 131955422757064)) (node (lf 1085498367919587536) (lf 1098981675117740082) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11476787339) (lf 10939531328) (lf 11476787339) (lf 11476787339)) (node (lf 8120639543) (lf 837769590544482358) (lf 8120639543) (lf 8120639543)) (node (lf 1810587) (lf 855780695619387404) (lf 1810587) (lf 1810587)) (lf 8523849851)) (node (node (lf 972878684649324680) (lf 94562295316510) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 17047216310) (lf 1080966172667281466) (lf 17047216310) (lf 17047216310)) (node (lf 15906676933) (lf 846777894947979284) (lf 15906676933) (lf 15906676933)) (lf 3227943)) (node (node (lf 31338833158153) (lf 774711503206318120) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443769480) (lf 1144026463994871884) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943787) (lf 1071960076548161574) (lf 16040943787) (lf 16040943787)) (lf 3211625))) (node (node (node (lf 4630585349) (lf 13086752814) (lf 4630585349) (lf 4630585349)) (node (lf 131953275011240) (lf 100059853537326) (lf 131953275011240) (lf 131953275011240)) (node (lf 729171) (lf 792714907404632072) (lf 729171) (lf 729171)) (node (lf 8389599349) (lf 127555697705016) (lf 8389599349) (lf 8389599349))) (node (node (lf 5301985295) (lf 109962102538312) (lf 5301985295) (lf 5301985295)) (node (lf 11585104751532957843482) (lf 918834385984782390) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832804045) (lf 12617613324) (lf 14832804045) (lf 14832804045)) (lf 1711436586065690716)) (node (node (lf 1548437) (lf 100059853537310) (lf 1548437) (lf 1548437)) (node (lf 97926681115941660810297348) (lf 1117004865827602496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 792727003911766052) (lf 15503777959) (lf 15503777959)) (lf 3506487)) (node (node (lf 101716168319113) (lf 9150503887250951602216) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249124504285601153036) (lf 1144030862041382996) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 110016824868412175078228012) (lf 97867943788586) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3408249))) (node (node (node (lf 1105927) (lf 100066497396790) (lf 1105927) (lf 1105927)) (node (lf 7852204069) (lf 102262903357486) (lf 7852204069) (lf 7852204069)) (node (lf 1728663) (lf 8560090965708674318344) (lf 1728663) (lf 1728663)) (node (lf 8523800691) (lf 1062963874422947908) (lf 8523800691) (lf 8523800691))) (node (node (lf 12013723795) (lf 116559172304980) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029098) (lf 100063880413238) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843843) (lf 134149948997646) (lf 843843) (lf 843843)) (lf 3195139)) (node (node (lf 1351843) (lf 136347495432222) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 8322285632) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205353373736) (lf 7010564478907416199204) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3408201)) (node (node (lf 129204227498123) (lf 927836086473179180) (lf 129204227498123) (lf 129204227498123)) (node (lf 8117504253868195217548) (lf 950360685974847502) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856897071) (lf 828760199782662194) (lf 62129856897071) (lf 62129856897071)) (lf 3441023))) (node (node (node (lf 4899282953) (lf 954865386523361338) (lf 4899282953) (lf 4899282953)) (node (lf 135802505339063) (lf 113256140750894) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711885013) (lf 792723703766220812) (lf 16711885013) (lf 16711885013)) (lf 13872496543863466033208)) (node (node (lf 1237127) (lf 136352529088632) (lf 1237127) (lf 1237127)) (node (lf 69823350956079) (lf 7600959380553625829434) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990819) (lf 801737500627714068) (lf 1990819) (lf 1990819)) (lf 3522833)) (node (node (lf 88858040197222780681601030) (lf 136347495694366) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455614601) (lf 9371900862525073948744) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835670185) (lf 127554355527716) (lf 136904835670185) (lf 136904835670185)) (lf 3424599)) (node (node (lf 103915460059277) (lf 9150422824656682041388) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405532717255) (lf 14161510576) (lf 131405532717255) (lf 131405532717255)) (node (lf 1144045712696983758) (lf 13154779204) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 113262784528414)))) (node (node (node (node (lf 1204359) (lf 1144021519011135528) (lf 1204359) (lf 1204359)) (node (lf 61027123585063) (lf 9371873825534146887724) (lf 61027123585063) (lf 61027123585063)) (node (lf 1990867) (lf 127557510496360) (lf 1990867) (lf 1990867)) (node (lf 111830139851395719213236274) (lf 129754318340146) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1155085) (lf 136350381572160) (lf 1155085) (lf 1155085)) (node (lf 4362543145) (lf 900819985864589366) (lf 4362543145) (lf 4362543145)) (node (lf 2056403) (lf 1062946278478807052) (lf 2056403) (lf 2056403)) (lf 8523833459)) (node (node (lf 3959676955) (lf 94564442800158) (lf 3959676955) (lf 3959676955)) (node (lf 21475369022) (lf 1144016568390221882) (lf 21475369022) (lf 21475369022)) (node (lf 15369543845) (lf 1071960075340202004) (lf 15369543845) (lf 15369543845)) (lf 3244331)) (node (node (lf 97318121824421) (lf 92365419561000) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893214411) (lf 9371900865823608832078) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 127554489745446) (lf 1941613) (lf 1941613)) (lf 3244397))) (node (node (node (lf 4630683653) (lf 10939531310) (lf 4630683653) (lf 4630683653)) (node (lf 133603213631667) (lf 100062001020974) (lf 133603213631667) (lf 133603213631667)) (node (lf 778263) (lf 6567788562548890320904) (lf 778263) (lf 778263)) (node (lf 136905641320661) (lf 12752224318) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 113259295359110) (lf 1117004870861127756) (lf 113259295359110) (lf 113259295359110)) (node (lf 138001528627387) (lf 9371864823832450269238) (lf 138001528627387) (lf 138001528627387)) (node (lf 778319) (lf 134149814779916) (lf 778319) (lf 778319)) (lf 14093884496544365527102)) (node (node (lf 1810621) (lf 1116992771199516702) (lf 1810621) (lf 1810621)) (node (lf 125908377215173) (lf 113256140750912) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755017) (lf 93469494558756) (lf 66527500755017) (lf 66527500755017)) (lf 3375425)) (node (node (lf 128105521225897) (lf 954855486422417448) (lf 128105521225897) (lf 128105521225897)) (node (lf 130305886871749) (lf 1144050653250650208) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823949) (lf 882808892466692138) (lf 132507057823949) (lf 132507057823949)) (lf 3506553))) (node (node (node (lf 4764803079) (lf 918841538581725238) (lf 4764803079) (lf 4764803079)) (node (lf 1387172460663029780) (lf 116553870213166) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 2023623) (lf 1062952875280138248) (lf 2023623) (lf 2023623)) (node (lf 16712130791) (lf 15570960488) (lf 16712130791) (lf 16712130791))) (node (node (lf 5704425491) (lf 131954482479200) (lf 5704425491) (lf 5704425491)) (node (lf 9224227823600260169882) (lf 1116992771468492854) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 846766899831537684) (lf 1925349) (lf 1925349)) (lf 3293443)) (node (node (lf 1351717) (lf 1117002666804314142) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 1144046255204073536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 97867541135396) (lf 136904835915977) (lf 136904835915977)) (lf 3359055)) (node (node (lf 1053944578863022218) (lf 94566321864748) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8707854109071898083468) (lf 116011094409236) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438094895) (lf 1098976177425383474) (lf 69826438094895) (lf 69826438094895)) (lf 107213658325022))) (node (node (node (lf 13490266249) (lf 1080971125435793466) (lf 13490266249) (lf 13490266249)) (node (lf 105015642841239) (lf 1144027563506122798) (lf 105015642841239) (lf 105015642841239)) (node (lf 2040025) (lf 90169349013516) (lf 2040025) (lf 2040025)) (lf 136905775554745)) (node (node (lf 1237141) (lf 139651063988348) (lf 1237141) (lf 1237141)) (node (lf 69823216705591) (lf 918836585008037946) (lf 69823216705591) (lf 69823216705591)) (node (lf 7047258181) (lf 882802293920530452) (lf 7047258181) (lf 7047258181)) (lf 3408159)) (node (node (lf 127005875314855) (lf 131949717749790) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455598217) (lf 1117002667073142856) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150634525732254580904) (lf 6567806593440074252326) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375457)) (node (node (lf 97318390243469) (lf 918828887084367916) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125297862) (lf 116011094655026) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 202317723713640) (lf 15570698344) (lf 202317723713640) (lf 202317723713640)) (lf 13087014942)))) (node (node (node (node (lf 1335435) (lf 94562496806956) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594852366) (lf 1080958476085887020) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102762974726248130400632900) (lf 15839518828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 1062952878501363768) (lf 16577880243) (lf 16577880243))) (node (node (lf 11610988683) (lf 139646432968739) (lf 11610988683) (lf 11610988683)) (node (lf 12416639145) (lf 100062001102902) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956932425629850) (lf 8707664920497642422284) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17114816699)) (node (node (lf 1532059) (lf 100059182383134) (lf 1532059) (lf 1532059)) (node (lf 1614019) (lf 109957605818432) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 107762072190996) (lf 7449927719) (lf 7449927719)) (lf 3522863)) (node (node (lf 101716705222823) (lf 927833887450071080) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893197963) (lf 9372062995410194464846) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930637) (lf 828759099868381226) (lf 68727060930637) (lf 68727060930637)) (lf 3244399))) (node (node (node (lf 11074084997) (lf 136350381572142) (lf 11074084997) (lf 11074084997)) (node (lf 1089973376418857106) (lf 1144014369366392878) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 103367511432038938879508502) (lf 846770197561163784) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136355885498580) (lf 1704124) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 149534520999944) (lf 113262784675918) (lf 149534520999944) (lf 149534520999944)) (node (lf 103916399583387) (lf 927841587118587958) (lf 103916399583387) (lf 103916399583387)) (node (lf 2089183) (lf 103365905334286) (lf 2089183) (lf 2089183)) (lf 140204578824383)) (node (node (lf 10551960982613777399830) (lf 1116994970222805022) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172896167502018) (lf 1144027563506122816) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642281) (lf 855780697230000164) (lf 66528037642281) (lf 66528037642281)) (lf 3506497)) (node (node (lf 8560118005452542083208) (lf 1144006672785342504) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912724033677) (lf 14161084424) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080994218402152652) (lf 1098981674580869162) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3375485))) (node (node (node (lf 13355786375) (lf 100066497658934) (lf 13355786375) (lf 13355786375)) (node (lf 34638441930791) (lf 8322023470) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 107761266884616) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 130857722298476) (lf 17114783975) (lf 17114783975))) (node (node (lf 1220741) (lf 13087244384) (lf 1220741) (lf 1220741)) (node (lf 35738356244535) (lf 918836583665762362) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925351) (lf 90169885884436) (lf 1925351) (lf 1925351)) (lf 3293449)) (node (node (lf 125905692598437) (lf 1117004865827602462) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101532535098123534404) (lf 9150503904843137646664) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 132506789388489) (lf 9002839860469435924516) (lf 132506789388489) (lf 132506789388489)) (lf 3539279)) (node (node (lf 59926403964941) (lf 7379517379178834346028) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322920488879339945998) (lf 122607359000612) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507192090831) (lf 1044936280431722552) (lf 132507192090831) (lf 132507192090831)) (lf 107214597963806))) (node (node (node (lf 1812045835) (lf 107214866972730) (lf 1812045835) (lf 1812045835)) (node (lf 9076653869361651925158) (lf 131948912312366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007691) (lf 792727002301153292) (lf 1007691) (lf 1007691)) (lf 136904835801273)) (node (node (lf 1220745) (lf 927833887449874462) (lf 1220745) (lf 1220745)) (node (lf 34638307647519) (lf 927843784262795322) (lf 34638307647519) (lf 34638307647519)) (node (lf 7852564549) (lf 1098975076034707476) (lf 7852564549) (lf 7852564549)) (lf 3522847)) (node (node (lf 8486322021408760414342) (lf 6715389554328785485864) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668971721) (lf 9150539935839179931724) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315742763) (lf 1044931881714122790) (lf 7315742763) (lf 7315742763)) (lf 3490145)) (node (node (lf 130304007577741) (lf 1080958476085624876) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092016033906830) (lf 1004407182856798264) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107185) (lf 16376004724) (lf 132507192107185) (lf 132507192107185)) (lf 136352529055774))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 774711505823563816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709974640019669132) (lf 900814491796176940) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912791199944) (lf 1540179) (lf 114912791199944) (lf 114912791199944)) (node (lf 132507057856689) (lf 114361827213362) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11476770955) (lf 113262784528448) (lf 11476770955) (lf 11476770955)) (node (lf 1515577) (lf 136347764326446) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 93467883945996) (lf 1810643) (lf 1810643)) (lf 1121531562716496056)) (node (node (lf 1777801) (lf 94561087356958) (lf 1777801) (lf 1777801)) (node (lf 139650796044470) (lf 9150539925943575281722) (lf 139650796044470) (lf 139650796044470)) (node (lf 15638241477) (lf 936846588960456724) (lf 15638241477) (lf 15638241477)) (lf 3326245)) (node (node (lf 57727112241189) (lf 774711501327269928) (lf 57727112241189) (lf 57727112241189)) (node (lf 7969930299079227113608) (lf 1144026463994642508) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726059) (lf 846777896155938854) (lf 15906726059) (lf 15906726059)) (lf 3260771))) (node (node (node (lf 1089541) (lf 102265520603182) (lf 1089541) (lf 1089541)) (node (lf 131953275011240) (lf 9372062976718496792620) (lf 131953275011240) (lf 131953275011240)) (node (lf 8117540287063797563540) (lf 846753704886501384) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329415253) (lf 107764488110136) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1171471) (lf 109964249792584) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 8855337975369133785142) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 882808890453426188) (lf 6241820749) (lf 6241820749)) (lf 14020088513050675347548)) (node (node (lf 12684845205) (lf 8321875998) (lf 12684845205) (lf 12684845205)) (node (lf 55531042054213) (lf 954875276826345536) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577847527) (lf 6272640672762163413028) (lf 16577847527) (lf 16577847527)) (lf 3359031)) (node (node (lf 101716705222821) (lf 1144006672785080360) (lf 101716705222821) (lf 101716705222821)) (node (lf 59928551661581) (lf 1080980467123880020) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623630630988) (lf 1098975077511102506) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3391859))) (node (node (node (lf 11074183301) (lf 139651063988270) (lf 11074183301) (lf 11074183301)) (node (lf 7852154917) (lf 102261024309294) (lf 7852154917) (lf 7852154917)) (node (lf 1777815) (lf 1044931879700856840) (lf 1777815) (lf 1777815)) (node (lf 8523817079) (lf 16376103028) (lf 8523817079) (lf 8523817079))) (node (node (lf 3422724115) (lf 1080980471888609364) (lf 3422724115) (lf 3422724115)) (node (lf 138001528610987) (lf 9371900852629469298742) (lf 138001528610987) (lf 138001528610987)) (node (lf 843877) (lf 12617629710) (lf 843877) (lf 843877)) (lf 1148553160883421374)) (node (node (lf 319523) (lf 116553870213150) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 1144030862041055296) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 11812503588) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3227973)) (node (node (lf 90068884478223274941366282) (lf 837764092583591980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793800333) (lf 14966423564) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994217999302828) (lf 9003074050948594499626) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3359103))) (node (node (node (lf 13356032135) (lf 107214866481210) (lf 13356032135) (lf 13356032135)) (node (lf 101717107957927) (lf 1117004865827602478) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967257) (lf 792714907673067532) (lf 8120967257) (lf 8120967257)) (lf 66528306077753)) (node (node (lf 2080563207) (lf 131954482577520) (lf 2080563207) (lf 2080563207)) (node (lf 35738356211743) (lf 1116994970222854202) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925315) (lf 846770198366470164) (lf 1925315) (lf 1925315)) (lf 3375377)) (node (node (lf 1026915284114751620) (lf 1117009263874179102) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147973) (lf 954873078608461896) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803273) (lf 104464611000356) (lf 136905372803273) (lf 136905372803273)) (lf 3490133)) (node (node (lf 130304007577771) (lf 819749698503360556) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405666967751) (lf 116011094589482) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773452495) (lf 1062953977476120638) (lf 140203773452495) (lf 140203773452495)) (lf 109962102112286)))) (node (node (node (node (lf 1335429) (lf 107213658783784) (lf 1335429) (lf 1335429)) (node (lf 34637770743823) (lf 918828890305691692) (lf 34637770743823) (lf 34637770743823)) (node (lf 696403) (lf 14966833214) (lf 696403) (lf 696403)) (node (lf 1085498367919587504) (lf 12617924658) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 13624270987) (lf 13087014976) (lf 13624270987) (lf 13624270987)) (node (lf 35737953558569) (lf 837769592691966006) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827019) (lf 882802293383659532) (lf 1827019) (lf 1827019)) (lf 8389615731)) (node (node (lf 1269787) (lf 900814488306286622) (lf 1269787) (lf 1269787)) (node (lf 175926223028280) (lf 1116994970223116346) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906676901) (lf 7010591491709087449108) (lf 15906676901) (lf 15906676901)) (lf 3326247)) (node (node (lf 57728185999397) (lf 9371720700947792756776) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443753096) (lf 8855392031758801862734) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846250155) (lf 12617826342) (lf 16846250155) (lf 16846250155)) (lf 3309929))) (node (node (node (lf 2483134469) (lf 109964249595950) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 918834384642424878) (lf 1466419) (lf 1466419)) (node (lf 729159) (lf 792723703497785352) (lf 729159) (lf 729159)) (node (lf 8121131093) (lf 129754720993336) (lf 8121131093) (lf 8121131093))) (node (node (lf 43433863667727) (lf 109964250021960) (lf 43433863667727) (lf 43433863667727)) (node (lf 105016045559987) (lf 8855355989767643299894) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810645) (lf 936856484028383244) (lf 1810645) (lf 1810645)) (lf 1711436585663037532)) (node (node (lf 1810581) (lf 918834384642424862) (lf 1810581) (lf 1810581)) (node (lf 97926681115943859833552900) (lf 112158508154944) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266164902) (lf 6567806592340562624548) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359035)) (node (node (lf 128105521160357) (lf 918826691282436136) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249124504285601103884) (lf 131949717749856) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 132507057873101) (lf 846777896424374314) (lf 132507057873101) (lf 132507057873101)) (lf 3424633))) (node (node (node (lf 1006706695) (lf 100060054945846) (lf 1006706695) (lf 1006706695)) (node (lf 7852204053) (lf 1144016568389681198) (lf 7852204053) (lf 7852204053)) (node (lf 1827015) (lf 101164197019656) (lf 1827015) (lf 1827015)) (node (lf 8523800631) (lf 13960249412) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013756563) (lf 116561319788628) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029082) (lf 1144014369366736950) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876611) (lf 792723704303091732) (lf 876611) (lf 876611)) (lf 3227907)) (node (node (lf 1368227) (lf 8322023454) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 139646433230912) (lf 13490512007) (lf 13490512007)) (node (lf 136905372803303) (lf 936846590034198564) (lf 136905372803303) (lf 136905372803303)) (lf 3424585)) (node (node (lf 837764100167843978) (lf 954857684640055340) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707800064226900869260) (lf 950363984509779982) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826572574799) (lf 882803395311206450) (lf 69826572574799) (lf 69826572574799)) (lf 3473791))) (node (node (node (lf 9740205152082650513412) (lf 954870335869190202) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101717107859607) (lf 1080977167783411758) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777877) (lf 6567779557548658819084) (lf 1777877) (lf 1777877)) (lf 13872496543862660726840)) (node (node (lf 1499287) (lf 1144050655733727352) (lf 1499287) (lf 1499287)) (node (lf 69823350956063) (lf 900822186498523194) (lf 69823350956063) (lf 69823350956063)) (node (lf 8929278100447367282850) (lf 828759098391986196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178773)) (node (node (lf 88859811120685952419553314) (lf 8322285598) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128106595147913) (lf 1117002666804510792) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063176) (lf 129753378816036) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359067)) (node (node (lf 130304812884139) (lf 837764097012875308) (lf 130304812884139) (lf 130304812884139)) (node (lf 113813078204559) (lf 134154580000884) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 134154378674292) (lf 1974385) (lf 1974385)) (lf 116559171977246)))) (node (node (node (node (lf 1335431) (lf 819749701120606252) (lf 1335431) (lf 1335431)) (node (lf 61026049777679) (lf 954857685445673004) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728659) (lf 1728720) (lf 1728659) (lf 1728659)) (node (lf 16577896691) (lf 134152364916786) (lf 16577896691) (lf 16577896691))) (node (node (lf 5167489029) (lf 136352529055808) (lf 5167489029) (lf 5167489029)) (node (lf 8120705081) (lf 918834384642506806) (lf 8120705081) (lf 8120705081)) (node (lf 2056395) (lf 1098975075497836556) (lf 2056395) (lf 2056395)) (lf 8523833403)) (node (node (lf 10404224882845061103626) (lf 1116987273641295902) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 175926223028280) (lf 918844280247222336) (lf 175926223028280) (lf 175926223028280)) (node (lf 9003074085041038983332) (lf 1098981673104474132) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3326251)) (node (node (lf 101716168335525) (lf 837761893963087912) (lf 101716168335525) (lf 101716168335525)) (node (lf 15772262603) (lf 1117005965339394126) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930667) (lf 129753513033766) (lf 68727060930667) (lf 68727060930667)) (lf 3309933))) (node (node (node (lf 4630814725) (lf 13087014958) (lf 4630814725) (lf 4630814725)) (node (lf 837769598262853778) (lf 1080963973643681838) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 974919) (lf 846767998537875464) (lf 974919) (lf 974919)) (node (lf 136905641205973) (lf 1062957276816310340) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 13825597578) (lf 112163273277516) (lf 13825597578) (lf 13825597578)) (node (lf 103916399648939) (lf 7822347328837284118582) (lf 103916399648939) (lf 103916399648939)) (node (lf 1040479) (lf 81373390077966) (lf 1040479) (lf 1040479)) (lf 14093884494345342271550)) (node (node (lf 14832607373) (lf 1144014369366392862) (lf 14832607373) (lf 14832607373)) (node (lf 117111478853765) (lf 1080977167783411776) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500754985) (lf 801737501701455908) (lf 66527500754985) (lf 66527500754985)) (lf 3408193)) (node (node (lf 128104984289417) (lf 9150539916047970631720) (lf 128104984289417) (lf 128104984289417)) (node (lf 112713566560397) (lf 139646433460320) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823917) (lf 114361827147818) (lf 132507057823917) (lf 132507057823917)) (lf 3539321))) (node (node (node (lf 2617368583) (lf 927841589735833654) (lf 2617368583) (lf 2617368583)) (node (lf 1387172460662915092) (lf 6442975278) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 1630359) (lf 1071960074534895624) (lf 1630359) (lf 1630359)) (node (lf 16712130743) (lf 15839395948) (lf 16712130743) (lf 16712130743))) (node (node (lf 1243039678052057092) (lf 136350381572192) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12685107373) (lf 9372062982216054931510) (lf 12685107373) (lf 12685107373)) (node (lf 1990885) (lf 7010501419716539875348) (lf 1990885) (lf 1990885)) (lf 3350935)) (node (node (lf 3020234789) (lf 954875276826345502) (lf 3020234789) (lf 3020234789)) (node (lf 1646665) (lf 136347764326464) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 846777896021721124) (lf 136904835915945) (lf 136904835915945)) (lf 3408207)) (node (node (lf 1417261) (lf 1144008871808188460) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 14161182740) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567834702) (lf 11946819634) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 10939121694))) (node (node (node (lf 900812293645844612) (lf 1116994973108994106) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105015642742935) (lf 116554675683374) (lf 105015642742935) (lf 105015642742935)) (node (lf 761931) (lf 792724803277864972) (lf 761931) (lf 761931)) (lf 136905775456441)) (node (node (lf 1237129) (lf 774711497837576222) (lf 1237129) (lf 1237129)) (node (lf 34638576082975) (lf 9150503897146556252218) (lf 34638576082975) (lf 34638576082975)) (node (lf 7047258149) (lf 114361021661204) (lf 7047258149) (lf 7047258149)) (lf 3440927)) (node (node (lf 819747502366670982) (lf 136347764326430) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128107668906181) (lf 9372062992111659581512) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579047833768) (lf 8707628905994274553894) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3408225)) (node (node (lf 130304007577765) (lf 927836086473326636) (lf 130304007577765) (lf 130304007577765)) (node (lf 8191291231262545068174) (lf 14161428530) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 202317723697256) (lf 1099008063262589036) (lf 202317723697256) (lf 202317723697256)) (lf 131952334995486)))) (node (node (node (node (lf 1597579) (lf 107213926957100) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594819598) (lf 1116987273641721900) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102762089264516544363790356) (lf 15973638254) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846315699) (lf 1071960077756121144) (lf 16846315699) (lf 16846315699))) (node (node (lf 13758472331) (lf 139648916504640) (lf 13758472331) (lf 13758472331)) (node (lf 136901614297257) (lf 1080963973643763766) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810525) (lf 97865930522636) (lf 1810525) (lf 1810525)) (lf 16846315707)) (node (node (lf 12550627467) (lf 102258474074142) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 1080973869248479296) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 13959856148) (lf 16040927463) (lf 16040927463)) (lf 3162419)) (node (node (lf 97318121824393) (lf 954855485616947240) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634004080183119200394) (lf 1144027563506499662) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930605) (lf 855780697632653354) (lf 68727060930605) (lf 68727060930605)) (lf 3375473))) (node (node (node (lf 13221568645) (lf 136352529055790) (lf 13221568645) (lf 13221568645)) (node (lf 3825623077) (lf 102258876825646) (lf 3825623077) (lf 3825623077)) (node (lf 1777875) (lf 8707628889501600137224) (lf 1777875) (lf 1777875)) (node (lf 134706416615636) (lf 15570796648) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 18253725708) (lf 1117005970372755534) (lf 18253725708) (lf 18253725708)) (node (lf 138001394393259) (lf 9371873831031705026614) (lf 138001394393259) (lf 138001394393259)) (node (lf 1585320401457348696) (lf 114361021612046) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 140204310388927)) (node (node (lf 10551960982613777399822) (lf 102262903357470) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7822338331541218279556) (lf 116554675683392) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129453998121) (lf 114361021792292) (lf 62129453998121) (lf 62129453998121)) (lf 3522881)) (node (node (lf 8560118009301034107016) (lf 1116985074887098408) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 130306960662733) (lf 116010289037324) (lf 130306960662733) (lf 130306960662733)) (node (lf 1080994218402152620) (lf 12617859114) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3391869))) (node (node (node (lf 10134610055) (lf 107214598307894) (lf 10134610055) (lf 10134610055)) (node (lf 34638307680295) (lf 139646432968750) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288981) (lf 13959757832) (lf 6510288981) (lf 6510288981)) (node (lf 17114783927) (lf 134156257230956) (lf 17114783927) (lf 17114783927))) (node (node (lf 1745045) (lf 139648916504672) (lf 1745045) (lf 1745045)) (node (lf 35738356244527) (lf 927843783054721082) (lf 35738356244527) (lf 35738356244527)) (node (lf 1990887) (lf 846767999343181844) (lf 1990887) (lf 1990887)) (lf 3178765)) (node (node (lf 774711505958748292) (lf 112158508154910) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12101460469257547055112) (lf 918844283468480584) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 132506789388457) (lf 101166076067876) (lf 132506789388457) (lf 132506789388457)) (lf 3375445)) (node (node (lf 59926403915789) (lf 7527091331768779194412) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322920488879339913230) (lf 14161313828) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 140203907735783) (lf 1062950678941237304) (lf 140203907735783) (lf 140203907735783)) (lf 102265520603166))) (node (node (node (lf 2885787659) (lf 1144016570873266234) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651925142) (lf 136347495694382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 614427) (lf 6567806579146423091212) (lf 614427) (lf 614427)) (lf 1121531563521933528)) (node (node (lf 1515669) (lf 954855485616750622) (lf 1515669) (lf 1515669)) (node (lf 69823216672799) (lf 9150512904345811009594) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852564517) (lf 11812372500) (lf 7852564517) (lf 7852564517)) (lf 3178789)) (node (node (lf 1035927981061849222) (lf 6862963506918730334248) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311039013001) (lf 954875279510765644) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449960491) (lf 1062946280223637542) (lf 7449960491) (lf 7449960491)) (lf 3514795)) (node (node (lf 103915460010125) (lf 1116987273641459756) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858317001) (lf 122609506648120) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192074449) (lf 846777896961245234) (lf 132507192074449) (lf 132507192074449)) (lf 10939760670))))) (node (node (node (node (node (lf 1106053) (lf 878296496611885096) (lf 1106053) (lf 1106053)) (node (lf 34637770743847) (lf 9371846803936382615596) (lf 34637770743847) (lf 34637770743847)) (node (lf 131955422773452) (lf 1728700) (lf 131955422773452) (lf 131955422773452)) (node (lf 132507057660081) (lf 1062952878098710578) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13624254603) (lf 116559171977280) (lf 13624254603) (lf 13624254603)) (node (lf 4362543159) (lf 1144050653250650158) (lf 4362543159) (lf 4362543159)) (node (lf 1810635) (lf 801737500090843148) (lf 1810635) (lf 1810635)) (lf 1121530463204868280)) (node (node (lf 1777849) (lf 819749693805658142) (lf 1777849) (lf 1777849)) (node (lf 139650796044470) (lf 954865383906115642) (lf 139650796044470) (lf 139650796044470)) (node (lf 15638241445) (lf 9002812830075578630164) (lf 15638241445) (lf 15638241445)) (lf 3162407)) (node (node (lf 57728185999399) (lf 8855211866882985787432) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560226109437932765320) (lf 1117004866096398412) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846282987) (lf 114361827115046) (lf 16846282987) (lf 16846282987)) (lf 3309923))) (node (node (node (lf 872488965) (lf 107214866432046) (lf 872488965) (lf 872488965)) (node (lf 16107577516) (lf 1144008871808827436) (lf 16107577516) (lf 16107577516)) (node (lf 9003002018649834406036) (lf 76974940848136) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852679253) (lf 1044949475108126776) (lf 7852679253) (lf 7852679253))) (node (node (lf 3154370575) (lf 1080973874818842696) (lf 3154370575) (lf 3154370575)) (node (lf 34638576115755) (lf 900819989354315830) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369941) (lf 1071960074803331084) (lf 8389369941) (lf 8389369941)) (lf 1711436586065756268)) (node (node (lf 12684845197) (lf 139646432821278) (lf 12684845197) (lf 12684845197)) (node (lf 46734143692805) (lf 112156629106752) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040911015) (lf 792724804888477732) (lf 16040911015) (lf 16040911015)) (lf 3408183)) (node (node (lf 97318121808009) (lf 900812290893873192) (lf 97318121808009) (lf 97318121808009)) (node (lf 12249124504285601153092) (lf 1117009264142909524) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 110016824881924623630630956) (lf 11812552746) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3252619))) (node (node (node (lf 13221666949) (lf 837769597188259894) (lf 13221666949) (lf 13221666949)) (node (lf 7852154901) (lf 1080966172666970158) (lf 7852154901) (lf 7852154901)) (node (lf 1728711) (lf 1062946278210371592) (lf 1728711) (lf 1728711)) (node (lf 8121147495) (lf 129755123646526) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 1117009266760155220) (lf 1812127763) (lf 1812127763)) (node (lf 138001260109995) (lf 1080963973644025910) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 936853185627668494) (lf 876645) (lf 876645)) (lf 9408965512754617893054)) (node (node (lf 352291) (lf 6442975262) (lf 352291) (lf 352291)) (node (lf 5302198343) (lf 131948912312384) (lf 5302198343) (lf 5302198343)) (node (lf 108807751456828358694338600) (lf 6789203550022498926628) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3293509)) (node (node (lf 90068884532266470469812234) (lf 94562295332908) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130305886822541) (lf 950349690858405902) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 129753781469226) (lf 1957999) (lf 1957999)) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 900827140340645946) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015777091751) (lf 112158508154926) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901705) (lf 8707529812508821061644) (lf 8120901705) (lf 8120901705)) (lf 13872496543863466164312)) (node (node (lf 3691241495) (lf 1144046257687216240) (lf 3691241495) (lf 3691241495)) (node (lf 69823350956087) (lf 102262903406650) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925283) (lf 8707628896098669903892) (lf 1925283) (lf 1925283)) (lf 3457297)) (node (node (lf 1368103) (lf 116556554731550) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 9150539933640156676168) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803241) (lf 107763145932836) (lf 136905372803241) (lf 136905372803241)) (lf 3539285)) (node (node (lf 103915460059301) (lf 9371765739143089799212) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858267791) (lf 14161362986) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144046262788374758) (lf 12752126014) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 109964249595934)))) (node (node (node (node (lf 1597573) (lf 1080971124227833896) (lf 1597573) (lf 1597573)) (node (lf 61027123585067) (lf 9371864818334892130348) (lf 61027123585067) (lf 61027123585067)) (node (lf 1745107) (lf 116012436979780) (lf 1745107) (lf 1745107)) (node (lf 1085497268139327664) (lf 104465550524466) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11476885643) (lf 131952334995520) (lf 11476885643) (lf 11476885643)) (node (lf 66524816023607) (lf 9150422830154240180278) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056415) (lf 114361021595660) (lf 2056415) (lf 2056415)) (lf 8389615723)) (node (node (lf 2080595987) (lf 918828887084204062) (lf 2080595987) (lf 2080595987)) (node (lf 175926223028280) (lf 102262903668794) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443547845) (lf 9002839851673342902292) (lf 16443547845) (lf 16443547845)) (lf 3162411)) (node (node (lf 57727112224777) (lf 837761893560336424) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 9150539936938691559502) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 107763280150566) (lf 15772246187) (lf 15772246187)) (lf 3342697))) (node (node (node (lf 4630618117) (lf 112163272884270) (lf 4630618117) (lf 4630618117)) (node (lf 3959873587) (lf 927841584031383598) (lf 3959873587) (lf 3959873587)) (node (lf 974937) (lf 90169080578056) (lf 974937) (lf 974937)) (node (lf 68727329300565) (lf 130854232637496) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 9597698182) (lf 1144024269602144328) (lf 9597698182) (lf 9597698182)) (node (lf 105016045559979) (lf 9150503894947532996662) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810637) (lf 127552744914956) (lf 1810637) (lf 1810637)) (lf 14093884496544902529118)) (node (node (lf 1548429) (lf 100062001020958) (lf 1548429) (lf 1548429)) (node (lf 117111747322053) (lf 1144026463994478656) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 6789167521225479897124) (lf 1908841) (lf 1908841)) (lf 3391803)) (node (node (lf 128104447385737) (lf 9371864816135868874792) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082885) (lf 1144046255204073568) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057873069) (lf 8707691958588081111082) (lf 132507057873069) (lf 132507057873069)) (lf 3449251))) (node (node (node (lf 1543577607) (lf 107214598045750) (lf 1543577607) (lf 1543577607)) (node (lf 7852040213) (lf 112155286831150) (lf 7852040213) (lf 7852040213)) (node (lf 2023647) (lf 882808890184990728) (lf 2023647) (lf 2023647)) (node (lf 16712130803) (lf 134153572876356) (lf 16712130803) (lf 16712130803))) (node (node (lf 7748434236364146507923) (lf 1144030864524427348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150619963546) (lf 1080963974449463350) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106994141370981130044981282) (lf 6567779561946705330196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3252619)) (node (node (lf 1400995) (lf 139646432968734) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 1117024657037197376) (lf 15503843527) (lf 15503843527)) (node (lf 132506789404873) (lf 8707664933691781955620) (lf 132506789404873) (lf 132506789404873)) (lf 3457353)) (node (node (lf 1053944578930204834) (lf 94564442816556) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8707854109071898132620) (lf 1004407180038225934) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826572574767) (lf 1044932981896839218) (lf 69826572574767) (lf 69826572574767)) (lf 3506559))) (node (node (node (lf 11342520455) (lf 102265520914490) (lf 11342520455) (lf 11342520455)) (node (lf 135802102669479) (lf 1117005965339246638) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885001) (lf 6789140486433576091660) (lf 16711885001) (lf 16711885001)) (lf 13872496542763149099064)) (node (node (lf 12282159251) (lf 1144050657881211000) (lf 12282159251) (lf 12282159251)) (node (lf 34638576148527) (lf 9150485882748046737466) (lf 34638576148527) (lf 34638576148527)) (node (lf 7315726437) (lf 103365905383444) (lf 7315726437) (lf 7315726437)) (lf 3293467)) (node (node (lf 88859811084653856798556166) (lf 139646433230878) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119311039013061) (lf 109959485063240) (lf 119311039013061) (lf 119311039013061)) (node (lf 9150666052579048063144) (lf 134151425392676) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3391835)) (node (node (lf 130303739125901) (lf 9371783753541599313964) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405532717199) (lf 1728688) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946281) (lf 1704112) (lf 62129856946281) (lf 62129856946281)) (lf 116561319460894)))) (node (node (node (node (lf 1597575) (lf 94562295316515) (lf 1597575) (lf 1597575)) (node (lf 11142112669538808283150) (lf 8855392013067104190508) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1744981) (lf 1827024) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 882808893406216248) (lf 16846332147) (lf 16846332147))) (node (node (lf 5167751181) (lf 10939760704) (lf 5167751181) (lf 5167751181)) (node (lf 8120639529) (lf 927841584031465526) (lf 8120639529) (lf 8120639529)) (node (lf 1663131) (lf 11812306956) (lf 1663131) (lf 1663131)) (lf 17114816755)) (node (node (lf 1269907) (lf 94566321848350) (lf 1269907) (lf 1269907)) (node (lf 21475369016) (lf 927851479636181056) (lf 21475369016) (lf 21475369016)) (node (lf 7449944167) (lf 12617678868) (lf 7449944167) (lf 7449944167)) (lf 3359023)) (node (node (lf 92919941079177) (lf 837761896110571560) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980235) (lf 1080977168588996686) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 134151559610406) (lf 68726792478797) (lf 68726792478797)) (lf 3342701))) (node (node (node (lf 9463472261) (lf 131952334995502) (lf 9463472261) (lf 9463472261)) (node (lf 1089973376620322978) (lf 1116992771199516718) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 581655) (lf 91268592222216) (lf 581655) (lf 581655)) (node (lf 1117027414004498644) (lf 13154877508) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 13825597574) (lf 1144026468625399884) (lf 13825597574) (lf 13825597574)) (node (lf 103916399648923) (lf 927841585239539766) (lf 103916399648923) (lf 103916399648923)) (node (lf 778271) (lf 90169483231246) (lf 778271) (lf 778271)) (lf 115457101795695841518534718)) (node (node (lf 990895282450497676) (lf 102258876825630) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 125908377247941) (lf 1117005965339246656) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500738601) (lf 828759099465728036) (lf 66527500738601) (lf 66527500738601)) (lf 3440961)) (node (node (lf 8560118009301034123428) (lf 1116985074618466344) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121510062301381) (lf 1144050653250683000) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057627309) (lf 1062952877561839658) (lf 132507057627309) (lf 132507057627309)) (lf 3187075))) (node (node (node (lf 9597689991) (lf 927848737836482614) (lf 9597689991) (lf 9597689991)) (node (lf 1499191) (lf 131948912050222) (lf 1499191) (lf 1499191)) (node (lf 2023575) (lf 12617580552) (lf 2023575) (lf 2023575)) (node (lf 17114783987) (lf 16376266868) (lf 17114783987) (lf 17114783987))) (node (node (lf 1220755) (lf 136352529055840) (lf 1220755) (lf 1220755)) (node (lf 12685099180) (lf 1144014369366966326) (lf 12685099180) (lf 12685099180)) (node (lf 1876163) (lf 936838892378947604) (lf 1876163) (lf 1876163)) (lf 3178761)) (node (node (lf 88255274378863047984037892) (lf 112156629106718) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259986953) (lf 1144050653250650176) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608430249) (lf 7010591500505180471332) (lf 128108608430249) (lf 128108608430249)) (lf 3440975)) (node (node (lf 24741897609229) (lf 6863008545114027376684) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322920488879339946054) (lf 14966489108) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 110620845065368920025317422) (lf 103366442483768) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 13086605342))) (node (node (node (lf 1138699) (lf 1116999922454822970) (lf 1138699) (lf 1138699)) (node (lf 135802505322663) (lf 1080980466318344238) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007709) (lf 846767998806310924) (lf 1007709) (lf 1007709)) (lf 136905641238745)) (node (node (lf 1515671) (lf 92362064068638) (lf 1515671) (lf 1515671)) (node (lf 69823216705583) (lf 918836586887086138) (lf 69823216705583) (lf 69823216705583)) (node (lf 7315693637) (lf 1044931880506163220) (lf 7315693637) (lf 7315693637)) (lf 3473695)) (node (node (lf 1035927981128999074) (lf 1144050653250650142) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 119310502109321) (lf 1144024264971616328) (lf 119310502109321) (lf 119310502109321)) (node (lf 9150666052578913616040) (lf 93469628776486) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3440993)) (node (node (lf 103915728511117) (lf 954857684640202796) (lf 103915728511117) (lf 103915728511117)) (node (lf 8781650092566125297806) (lf 14966734898) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107241) (lf 15839133804) (lf 132507192107241) (lf 132507192107241)) (lf 131954482479134)))) (node (node (node (node (lf 1335443) (lf 94568939749420) (lf 1335443) (lf 1335443)) (node (lf 132503030833321) (lf 94566322274348) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762974726248130400632852) (lf 16376291444) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 1098981675520393272) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11610988677) (lf 139646432993344) (lf 11610988677) (lf 11610988677)) (node (lf 16711622839) (lf 1116992771199598646) (lf 16711622839) (lf 16711622839)) (node (lf 6510321749) (lf 846777894411108364) (lf 6510321749) (lf 6510321749)) (lf 16846250171)) (node (node (lf 1269909) (lf 4295344158) (lf 1269909) (lf 1269909)) (node (lf 1663171) (lf 1117002666804314176) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 127553281785876) (lf 16577798375) (lf 16577798375)) (lf 3277107)) (node (node (lf 128104984289447) (lf 92365419708456) (lf 128104984289447) (lf 128104984289447)) (node (lf 1679437) (lf 1117009263874277460) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 882802295396925482) (lf 62129722466349) (lf 62129722466349)) (lf 3457393))) (node (node (node (lf 10000375941) (lf 10939760686) (lf 10000375941) (lf 10000375941)) (node (lf 3825623061) (lf 918836583665713198) (lf 3825623061) (lf 3825623061)) (node (lf 1827033) (lf 93467615510536) (lf 1827033) (lf 1827033)) (node (lf 136355885383892) (lf 1071986466303623276) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 18253725704) (lf 113262784905294) (lf 18253725704) (lf 18253725704)) (node (lf 105015911276715) (lf 954863183003811894) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401457348696) (lf 11812323342) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1148555360443678942)) (node (node (lf 10551960982613777367054) (lf 1144016568389681182) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412634141899923931268) (lf 1080980466318344256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500509225) (lf 1044931881579905060) (lf 66527500509225) (lf 66527500509225)) (lf 3547567)) (node (node (lf 1400875) (lf 9372062974519473537064) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 122607358803980) (lf 121510062301325) (lf 121510062301325)) (node (lf 8855504637150434525356) (lf 8707746001783609655338) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3416479))) (node (node (node (lf 11208351879) (lf 1116999922186387510) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407855638) (lf 1117002666804314158) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 127552476479496) (lf 5973385289) (lf 5973385289)) (node (lf 16577781943) (lf 134156391448686) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408773) (lf 139651063988320) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244511) (lf 954865381221597242) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892547) (lf 8560036929110215540756) (lf 1892547) (lf 1892547)) (lf 3244301)) (node (node (lf 1026915284316102818) (lf 1144026463994478622) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12101532535098123534344) (lf 7822347338732888768584) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 136904835899593) (lf 1071960076413943844) (lf 136904835899593) (lf 136904835899593)) (lf 3391829)) (node (node (lf 97318390292645) (lf 7600878308063751618604) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644899552838074382) (lf 14966620196) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192058063) (lf 12349472824) (lf 132507192058063) (lf 132507192058063)) (lf 107214866432030))) (node (node (node (lf 2885804043) (lf 1144021520219095098) (lf 2885804043) (lf 2885804043)) (node (lf 9076626847213796245654) (lf 8322285614) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007643) (lf 6789167508031340363788) (lf 1007643) (lf 1007643)) (lf 1121531563521933496)) (node (node (lf 1777813) (lf 92365419511838) (lf 1777813) (lf 1777813)) (node (lf 69823216607263) (lf 927843786141843514) (lf 69823216607263) (lf 69823216607263)) (node (lf 6778560549) (lf 6789203541226405904404) (lf 6778560549) (lf 6778560549)) (lf 3195173)) (node (node (lf 1384489) (lf 774711499179786280) (lf 1384489) (lf 1384489)) (node (lf 128107132035209) (lf 1080976068271931468) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 11812519974) (lf 16040960235) (lf 16040960235)) (lf 3539297)) (node (node (lf 130304812884133) (lf 94566322012204) (lf 130304812884133) (lf 130304812884133)) (node (lf 132505178595533) (lf 14966784056) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192074417) (lf 7010591508201761865778) (lf 132507192074417) (lf 132507192074417)) (lf 13087244318))))))
set_option maxRecDepth 524288 in
private def p25253 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x103c21349838962399425f898308b63dee20784ad1ef53e1e39983129f0b1cec796813c9f0714042de4f81871e0f42211c40f08453dfe3be877a9ef703742134ee5819208d2402c80511e932ee1a68458930f1a6c16b49818ab226024bec51d0a023b92402c805131525e67bd813e900b11cc25b8805130e261425184c10ef61df439d87a30ca212ec4bd8313062e0b6416f828512fa1a0c34d852f0d8e201e2e385f2900b11cc32884bb12f62014403867d0d02156414f898108261a5c30f86c10d7e17842ff8979060602d405382ad19753df621884be9ef7029c4bc4f798d121aa27bbc6910d513dd62ec85dd09d93dce3e387729e7f12d437887c51e7d3d4e25a8f529ee339947b7c3111edb1dec7b5c77d0e753da623785650d093d9e3458e651ebe3d963b98f638f8e1f127b0c4b50c9a0b9c3584f5f896a193417e86b09ebb11e43544f5b8d623d663e28f578f8e1ccc1884f5585da12dc7a9c4a31e3e3d043de842f0f7e1dd425f4f5182261a4425b80e7045e0bc4154872f0f7e1bcc09d40d781b6035c0114f4f86920e2a7a6ce850d513d2e3df87bc92f726144bd898a9e9312dc16f811302751d963b2877d0f861aa23a5c3610ebe1efc3a54f478d523d167428e648ec31ebc3b04f43881a117420f8e871cc93d0625a868b1e3e1ac43de87bf0f913cfe09d84390d613cee3af87bf0de53ce635484bf1d0b3a143de49818ca212ec2a684ed0d32176435f497b894623d4310897f1e7225ec07686551e7626043df87bd1e3e1aa44c686890d2212ec4be83010d813cf605480be9e63103c31a858709d926064bf8f31096e11cc37987751cca12fc4c1843108c6103c09d898105da03744c6810b1e3212ec1b384589e77128c25b847f0d521ef43df877509813ce625186211e6b0b9479a8f37850e0c4279ac4b70e661cd43e387bf0de21ef47338f3388fe1aa2798c4b708e60a1414f897b05ca0c4439987350e761f1c3df877d0de21ef43bd8e671cca11e423f8983081e0374256842713163cbe31086a89e5b1df437c4f2b80d202fa794c77b0efa1eca793c3111e4b1bc4791c7c70e653c86076865d04f93c7e34586a89e3b11ac3404f1b868e0d720abc03502ad3c6623484ad08493c5e255832f084914ae0428ea88a5314ac29484589e2b162c2f34f018d3619743604e8f829a14ac7474687829a1a1c13784590a563c02343c14d02ee0a8c3298686819b138c27380cd04753c4e27384db00b205e2788c5010add07b60f682d682db096c28d816c9e1f14242e14f0d88de1162785c585039d3c2627185bc8f2f05443cb4f078afa084403f81c49e0b148c0cf8ed49e0701fc10481c49e0301940bc416d82860604109816c9dff022c0e84efd836608a277dc319074a0cb277cc70f0df93bde0a8861904711d1e3b887469deb1c1c37e4ef382a2135411c4ef1876a126a2d5c57b0b553bbe1a680229ddb01f404c4eeb863210641954ee988d21162773c3750ae13b962fb85709d1f01940bd46878a561162023c0471d1d19fe33f84430d0d3b8e2bf85bc9dc31aec2f34edf8e261b3c75346c98d920012365c6cb00093b762c6849a9db70c6427d841906590f0e1e183b309351c763db871c82c7052c28381629db3052c0b1434386360d0a76bc06508b105760a5804103fa057276ac05f02f13b4e288815f8296057a75ec02f00fa0e9475e85a88f2f032475a46d58daa1e5a383c7b70e0d171603e83a50b8a071a768c14b0092144c0b1470b8f2216a2367c6cf0e153b3e2bd81c29d9b16ec765c5810b06126a0e4c019039208ea764c6190c713b1e38487118f721c421e9c19302963b1c0b084d109a60f4a763c007001205e426d81d08e3f16140e846d18da21c7a0b2c14b02c93b1638786dc9d870c6c0248513067d3b060a5850702bd1c3e3db870e87a705e400881d0879b0f4c24383cc9d7f3a2409b4ebd81321e54370c7710dc13aee25684269d731b7c3a2c7a70e893ade0098019015d3ad630c823a9d6701f40ed80989d63052c0ae4eaf8296012428981609d5b1e4c380c7a70e013aae36e80988f071b3c3c184ce9d53162c0e845c58b521c3c3db87908b83170426985c49d4f051c02a820902dd02de3e386f0816b02d400880b69d4b054408b811b0475199633283591c9d3a8e028851902dd3a862b681a90a02081274fc1191d3b024424d4665989a19946314e9b887e10f4044808d09353a66322866d1d2f0c543d687af0e6d1d3e3d0874e8aef005c003850f068115d62bb84d10ae90fe625c83f89a4b05140a181471a490dd61ba836508b13a562c585e89d2716340e84e9185a20e3634f869d09d90e1e1c68441070d3a3e18d84210a1e0d0a2c4c14b0a2605922c3c5890b0e126a746c3990936161c1fd4e8b88e2042a744c1170232008a743c7750a971efc3af45498a9613142a44e858f7e1dd2219c43908661ac2741c4b906920e4c1fe83f487f30d241fc4e818d361b0a73fc393079139f634d861d047539ee2c581d29cf319741844e778d621be43be87ce9ceb07340e8811b0b1a0b2e2c7849a85930b2c24c82c89ce715ec2d34e718a2e15f42eb4e6f8a0615b2736c295062139ae117825e9cd301cc1c44e6785ca0ea2732c4b108ba127c25f43a981ce04ea043c4a10751020e04180870935398e27384d3008a0592730c14302ad) (q (ReplayFast.packedGroup 6 0x106a7c9c49f1f25403620e854b0eea12fa805c64520131a2c25a50078b3617c2802c10d023627a448582f10275400e287833e9f673ecc20d463f87260fca31dc63f09aa18ea800c39107b13fde23e83d89f2712fc3ba854b1d453df632e86c09e8f141419f4f319e62199a2c4c0490b113d0e79484c29e6310d41ad4efb895a103c7de866b13d2190421a86450236280425d8efa9e1702dc781c77309853bee34d830109361b1c1c785c70bc20f5c4fa4ecf87220f5a751c62d083d0ec61d8849a9d43001436f4e8d8caa1a0a73ac349070500e601c803d08491f1e02d84588f7f0cdc21147b981de008a3dbc6331e611ebe75085748f5b12cc7fb45c589ee17123d3c4a31e8d12c62588f928f4b12c47be47a1829e39d23ccc49f1e851e3e25c8e8c8f0f01042c4473f88021cfa0abc4ff02ad1e160a78f0a8f030514781477d89ee3bea0e4c01b03911dc60c48ea28d63051c767413d896e04f20b5c14502d5130e25884c284630524118416f828a05ba0e2c1470389071e0a381c68387051c0e1432986320ca2195c31906550cb618c832c87b312cc1ec441f881a107a20dc40d0835130625884c0896b12d43584141896e050209cc4b7027104fe25b813e8d6712d435946af896a1aba35bc4b50d6d0f7e25983de87bb12cc1ee43d789660f5a1edc4b307b51ba63be86e8800b1e9c00246cb8f721b2a3a1c7b90e851bfe3dc86fe8dcf1e84373443b8f5e10ea3b7c7af0f591c8e3d787228c271efc30946ef8f7e1bba3a8c7bf0ea11c863df872089031f1c240472d8f8e1cb238bc7c70e2d1cc6398878e8e931cc43a441158ee2045236dc7710db51dae3db876a8d931edc364476d8f6e1e62309c7a50c25133e3c284ce8ed71e0426747698f0e133a240c76d09011bbe3b7848088771dac21d46cd8ed210ea08ac6ef0229001636680049f871a540898fc29fff14640b8c14502e112f625884bc9ffb039c09dc4b702751ad625a86b49ccf12dc7334fe788e63f9a772c1511dc93c662078f189db700cc76d4f07828e3c1a77fc14f1dfd3b560a68ed48a57053c2954eb582a23ad27fdc5271d293a4e0a78e929d0312ec7404e7d82a239f273dc14f1cf50cee18d833a86830c6c1a0461f8826187a067c415019d05860a5816082f705340bd417d829a05f20e6c14f039905e60a6817882ef05340bb4175829a05d2214c40f085110962078424873b0c7c1ce433d86360cf219fc31b067d0fd625c83f486a70c741a941d3829e074a0e7c14f039d07460a781d087ef12e41fb43f389720fca1fdc4b907f51b1e25d86c68d7f12ec35f46c389761b0a11dc151047508e60a88238846b054411a423782a208da360c4bb0d811b1625d86c49e0b053478243d383be0f4a7eac5930642024c1d28fd513e53fe61a584589fef04e423e83d88ebf1dd43df875f081a106c310867c9f5b3eb43354ff589720d2422c4ff3849a093c6aa4f5786da11621d4c4b71fba0ea450082d91ead3fc619189f29fdf141c2b844bf896212fa148c2910c9219aa3a6c7af0e991f163e384b50f8a1ac27f6c2850d013fae34a84b505e619343584fe9886210bc73b4fe78caa0a7c34249c78ba2271a7c0c5931f011076206841c8e331bdc0b480a70f421c6410e4fe5815227d27f1ce8313e91b4e00287710da53aa60a78ea89fc30ba44e14fdf85d227527eec4b705fa0ea2780c4bb1e013f6e0c88c2e9fb3029c4e34fd78c82192422c8f8f81da276239fc3491f1d1bae39f86ea8ea71f1c3a9471f829e1c7a7b5c67d1ed626027eac40307993c5e2078f169fa714fc233806b068e0d7a7e8c73d062d1e7e3d0879e9f9f111422b86809f9b194c2a6867c9f97116433e856506a53d5e32886c08e4b09847ab87248e371cfc38d4fc98e7a0c527ccc40107f11ef625b8f9884f719ac13d87bc9f8f0c447928f489f0b12dc0538f8506253f167a587349f870be473bc4b51ced3f067d9866a9eb712d47ad4fbf852a0c5a4c5c39309352616345898493131a444c2c62b1e7125fe04980ba8de31bc44c4898512fe119425882951316128c25f877b8ef61df439d83168f6711943d9497b8962128c345897a84f71efc3d5427984f2115c13d4fbd8d223eee31586a89f433e843334e779cee04ea245c48909160b327dcc40d0c52107a780c3011e013ede1f480b49f6b3c8c1894fb38a961eaa79cc4b108ca128c79c472785521c9c397c7bf0e5d3ec6206832308353ebe3e387249f5b3d8c3d44fab8cae196c2764ebb881e3aea7d4c47f1ebd3e9e24f862d1e851cf639f873c8f6739943bd877d0f6639ae316866a931b1f343acc7a10eb1260e324828b1cd525ee3588f65097d25e623385390cd91bc6378898491eb104c24d48058a4615c2378c97f100a26344bd88f505da12d44c5868b0946260c3b987c70de21f1421989789f4b19547d1c4730d013e8621a835e9f3f1a2c7af44bd88c612f27bec7330e761f1c3be86f10ef63df409d46fb8e7e1bea394c7af0e513e762cd8e5c9f37194c32784ec9e7f1f1c79f4f999e4e04ea7cbc7bf0f7a1aaa7cac22d05993e4e399873b0f8e1df4378877b027611e425f4f9185ce3d647b04f239e461f12402c80512fd3e3e2f083f29ee73dcc3784f8d8d321a5c2764f6b88261a5c30f46f98df23dac1894427881e109a7c5c34508b1109e25584269f13) (ReplayFast.packedGroup 6 0xa261ff8e7e817727e44fb845d017627c473283ad13fe0a244fe8629201e0c9481287751e9617b424f881b102e242c5dd85331e721ab4346868f0ed61c2a621c3010d8d2eee3bb876f0ee602dc33384391e7211fc824435f80d614fc7d0428993f202ec4f883ad13ee0d7c144497f8ca21a121afc56712fe11cc22e890b20461a12144c9f913ee02ec4f883ad12fe39943bb874d0eea152c24f845d0de201ac4859023051203d4318841b1fe227c4378806b08e62eec1af8345068e27d425c83ff182a11625ddc4730a5e1a124e3cf1f14010a26239810b01da27641448c4c92ff11cc73287750a961dcc3a980b7093e1174150810301ee0a7c37889d900d618c4485841b2046039c7b38323140227cc25d8c5d17760ffc22c89f5068a4112403c6510d7d187e119861e8ebf110422a810a875b27e44fb845d093e12fc3ba854b075a412c4ff45618ac213b22afc0a5100e0fea29ec64913b10eb648589f9017627c44fd89f708ba127c25f87790f3e1dfc37587770e9a27fc1d68069020a03d4081853d0de201c43af89fd0abe27cc2e0840b067a166c1918e4a8ebf1d343b7901a8abf0eb44fb89f908ba02ec4f889fb093e12fc3bb874d0efe1bac3bc879f13fe01a429e86f100de01c43ba90230ebe10241c984b9095e206440e8e8913f227fc7a5854b093e11742af841b064225fc22c84150046027480f83d092ff12e42238f7909351d7e4fc89f708ba12bc05d89f113f6127c25f87770e9a1dfc37587790f3e14f437889f908ba27fc811849f097e1dfc37587750a96157c20d83211fb225fc80c453d8a7a0d841af80bf0be60c8c1a28347014a171c4f989f507260fea1d6c9f913f627fc05d89f113ee117424f84bf0eea1d443b980b70ebe271c4f9840b204a166c1918c4313fa0eb41d38fd5017211f40718138938f27dc4fc845d017627c44fd849f097e1ddc4ff875f0ede1dd47a589c71faa27f429c86290cce19143248a0113b23c048264fd588e60a8408549c7895e27e405d89f113f627dc22e849f097e1dcc3a980b701c6112c22880ed1f2627644f48f67200a280434d849b072627d47ec8347138d1d7e378822b00d631222a9c513068502ee4fc85530ebe27dc7f189f313fe01cc0348471093e117408184bf12161dcc3ba87770efe02dc3a98f4b0ede1bac7f2906313fa18a4807832120ce0e0c20089f5072202a41ec80bb086e3f54819506793fe27dc4fe86290de214bc832c2970cdd418e22e90231ed1418625d8a009fc7242c7f18069093e117425f905d8efe1bac05f50238caa194481189d905fa2802800c7590ef13ff621b83d88ebf27dc4ff8471093e11744858ffd13e612fc3b987770ea61dbc3af89fd0c52403c1908fe5070a0e24200852f13ea199c0548391086a0f627f2c3491fca40023afc7750a961dcc3a984710aca1d7c20089f5015218c4800841b06420e227fec90b1fc6100c238849f08ba12fc3b987750eee02dc3a9854b0ede412c3af89fd0c52403c1908385069241744fa475f88e215941c5838708a60c843af4f9381da27644858cc985e2044c7fe455393f227dc4fd855313fa3e4c22e849f097e1dfc37587770ede1dcc3a980b713fe18a48078321199227cc2e0859b0c763972664c90b1fc63cac4858fe308e233241fe89f520ba0e242978667087210d43d6505d88aa0d1474587ad050a40f2664c4af20ba332282fc3dd07b610dc7c5c47d0271154e4fc89fb08ba127c25f87751e9627fc2a989f30b36157c3564bed8692101a2afc63113fd154e4fc845d093e12fc3bf86eb12163f8c79589f912163f8c22e849f097e1dd42a589ff2096154c4fa83fd20bd154e4fc89fb13fe117424f84bf0eea152c3b98753016e11c440c881d0c62106c1908f8b140219445f690611d161a14071855f0aa604fc7c682d90d814186238829f0cf227641c480e7068a1eb27c5cf630ea61a2c2e686af086a0f725f6c65113f227ec4ff845d093e12fc3bc879f0ee61d4c05b8471103220745f6867f1d1614bc2af855301c63e3409f85f305b2171c3634bed8ca212ec150829f01ee08ac4ec80e70c622fb47c587aca0bf27e44858fe3095e117424f84bf0eea152c4ff8471199218c420d832120bb0e14810834d069202c24c1c2f113053e4e22e80d11f25412e068904a938f271c1ee474b864612943a5841ca0b73f0420f505987ae26343575057844e06f2813c401204d41563a6835ca0a711ec352505182e6197c296504f8caa1a12826cfbd13d1412e318841ea0933f6409c50478ad6158419f504581521eb2821c69b0d81410636086bf05b2171c09f83db207f1d6437b4cbb80ba32ea81ec4390cd50e561ca84eca07711fc25a50398106028a7eec0b71ec63ea67d48fdc9fc702940548fe2a06f0e642ed83f2a06b1a2c32286aea06704e423f86a4a0430274810501581163aa23abc6f50eae1eb27afc2fd202a3d7a818c5930be140be34a902d8c8a12d2815c58707de0e72814c2850501409e1a483f4a04b0c8c80750238c8219448115001868a0d24800502392f62802810c3970795407e2c986aca03b19144bd5001a00227d280dc6290a723e8280cc3cb079a0e542de85610a121a0a621c2271885405e28485bc8f730e5424d40f181e21ee280ac7cf20273cb409f5011816e1dcc25f500f893e18a4743ce651d0e))) (q (ReplayFast.packedGroup 6 0x2a44c850cb8a8a1cc438650c988e61a12863c2491ac143160148e60a18716140f28efea18313e485f8ead0b51424628b84f5212242fe0168e60a17b0dcc7614f0b81523c2c09e4d4d8ba61aca682c249047e34d266bccd71a0a09246a64cd7847a08fc66b4273819609cc11c50bb8afe16ea6b4c40b07e5347668e8d69049238a22efc5df069e0fca85cc4ab07260ffc2d98337079142a61bc8505007a0d02788c5010a1219f2700c463214d360623184c2993712bc05081368f9b1f343e787591efe0f5c21684be989703742124c3188ca130c8548778985b30b40c78185186130b664d8c2c9867312c0c781851865312e6c08183189535462fb8f10811302240574d4f91ae14e44524d47802a005c7d54d2d8dd61dfa683cdd51bbe090411f823d1bf633f483e8d4499ff09146914c9b8312349a63ec1a71d6131b663e8c6d03b2075c64d4c6d9a9e076c6364c7d9b5234b40ee8c7c999f33fc6838d51049a333a683c24b0492341a67fce0119fe093c6a350b78a1a057a1d6c527075942d61ed90b388ea12fa858c6c30d8a196c7c650af894212fa856c04500921092740c2d90b8e3a02855d023097d42a63cf85f0a14f128c25f436186420d82852c6192147142431c50a1846e187430d86c0a13f18e42878424a13b14a40be509b8812101c78bc4691e2d426601f80430849425e7d586c48167020405950958d4a025c1d4509389aa08da848c5450e621c12847c6310f3142364ff83288e4f044c3488726a1170fa4203498387220f6a395c9830e563322393c22f05e21c9c4c150898c523f02843c59b0d5542162cd86910d553f067e0841a9307039c4c15083873a126a796c11704691cae796872aa09341240a05061894641823b2c765083d420638086dea0ff168c35550618c56418283ec04520f714440b250798c5a2e8a83bc62d157d41d623b84bea0e73d9425f5071894a107a1b4c37b06d2116228fc5210a3e1162837c49f083d41b61fe83caa0d7391470682451ac5417682e84bea0d3127c82d50679586259c17e8baaa0cb0c8c20e4fad8c561a2c7d684b49d2719ac79484be85930b3474982c8a0c700240e841ef83de1c7a830c27b1f790e2e1a4840107153c6617280e709620c4219ac33501c23c6282ec7c50ee5415e23785650705414e119863ca09b3d2c354504b8b9e17ca824d03f07b940ce04281d0a0473f743b9501f87fe0fda80dc31f0935406603580bea00b029c82e4f9385fe3e4a7fec5e107e53fc605b877309793f9605380be9fc718c47bb4fd98a3a3e327ebc51d0a0613b27d0c2fb1f27029c09f4f8f9f1a1afa7c5c58f012207427bcc1131df70bd409e4eab808205922b1c5570ac613b273fc7690e8e0ca2725c68b0c8a1a9433385ef0d5d1b263648eaa995b02a47c583da8ad715ac3424a01895e126a4ffc7490e0927f62f285e309d927ee285833e93e71afc36085c705b227cc1ee49f986a611624fac691090127ce3ad86fb027927c619083d093b33ff409c49c7864632b2485c62b1c8920762818e6f1033137431c453d814e32fa292cf7f097d0d7630b863886b71dbc33542918d361b1a05dc9ff13b227f44fc84a3138e27c423184bf0eee1d343b78291017611b4207862b0a7a0d6c228845512150d6e05d80dd08da12b47c484250a1e0c844fc89f108c60d6c2078819103a042c034807100de0d74744833f068a0d1c4fa84b907fe0e4c22c83f3093618542f085870a4a0e3435049d986b60a442b382a1017611b44bf8a010d1627e425189c713e2118c25f87751e9603742568f2f1f11271e14889f90946271c4fe8465097e1ddc3b789f908ca01cc05d846d081e0374315853d0ebe042c228890b81da3f5c4ec835f851619aa148c9f9094602ec236840f0de2037425684251f12242c1908621052227c423184bd00d61dcc3bb8f630ede1d341af835d06c227f41a283470a5e27ec81189f512fe12e450084591f3e3e3a148c0bb095a11b406e8f890c421bc44fc84a306b613043b987750eee1d4c7a5876f138e27f4232829113b20a5c77d49c7817611b406e8f1713e6242c4fc84a309821dcc3a98fe50eea3d2c7b184ad1f1218841ad856513f625fc4e349fb921612b423680dd1f12103c07b829f0ce6276422c8f9f20c114f6142829b0a7a19aa4f4c34907e5206e29d906486b702ec06e835a875712ac21384250c420c8479843a988f60eaa1adc9f913f627fc25180bb08da12b42128f89064218841ad89fd08ca0ea44f98f1713e212f429c87770abf1dbc3a68f308753128c25f87750ea23d2c1d3c59b20a60e9a1adc0bb08da12b47c486330c421094287832113f227ec4ff84a31032207448584c10ee61dd43bb8779016e3d2c3a6879f07520a8440d89f108c6408c342852f0aaa0d6c1b084ed068a10dc1a3806913ea3f541cc855f01da3e4c09f89d913d20b6417e838d0d82280240dc2a10ad6206a1d4ceaf04562fc467e8d450492377c354829f08fe1a241d489d897773dfc26049f780de03ac7ea481b817611b42568f89084a143c4ff89fb1e2e0cd44f985c102ca166c40d807320ad206e1158d4119f209246ee4817815204f2299c4730ace0a8434240bb93f202ec29989fe8e17127c22e832320191a3e2b382a10cfd1a361a0850b079d14ce4fb8e650eea152c4fb849f08ba412a1d6c05f02f9) (q (ReplayFast.packedGroup 6 0x2440e9434d869a3ba28d3c5391ca53d1e1b88f46a34b11847dc51a382361a6c16751a1814e02f22c1c50b0b0616ea26dc4db0b75467e26984e30c71467605483d8a337463485151998c2e1a84269835ca32f07d42e0519589ba05e28b0c1b722c206f28c4c1e32311464e0fd85c0887f10fc24d51918c3245a28c7c5090a1610a28c6c4d509c616ea4fac4b713e92d96230846716c9462e2868164a31302140515187886e0f7a8c2c5a30d4d460e2888ed8a2e345c417c82ff148945c68b88b109f5b19147d65181895a126a8bfcc7d1ac545f6576853f132d45ee25c83491dd145e6256909fa13e3aea8bbc0a715013ece29f84a506463eca8b9c38f07221cfc55b517185ea2a02447c4650942223a8b7ce851eed459e31591671eed45968b287ba97db0bdc82e4b358b5e13b258ec2f9205d27ce24a86be810f04dc0498086911f18b474343a187422d422afc38917da0e1a1d0cb4708ca12844a4839f22e645c454e80ed07422c7474384bf167e1ddc62584ad08da03748a783210072157c085853f053626821d0c3a116a61914232916f12f50e8623880ed1122223c25d865d1e022b8c08983a1081e312c7bd8ee91fea143c1a2834b166a3e3405489f287433c0457183a1167d45c68b891738c5245cc2368b3ea2eb1dbc1af51738c4218a47bd8b3ea2e319245a3846509420a2c749516f85fe295a8b6c1bf059d0d7e324835ea2d7016403a4e8786463a1a8b4c5110c71459e3dd82f922cb3d8c80543a18952119425f840d201e18a43ba8f4b0ee612dc25481130d2212041d086a4a2c70e3c043516180b205f284acf4b0ea212a42d19094859b0d7431c82330599438e3108a9188da3dea0e0c1c1055525e623f813c8e731e7c39c493585ca0b7c54846d7a1c624d449f4531822616fa10bc3110f7a1cd423f8f4b1f75025605382e922b20c54218843901ce039439987370e7202dc38b876f0dce04f43368979017a02fc088853b0a62025c04a806d0dae1c1c38790d5043a085c2e481c6a2bf0c3c7e286a699770e6c65d80aea2bb3f14189515b800e00240575159814e0ba4793813e87533f1418b40e188ee0ea206cc0d901c2008a3e2c2ed062a1ef4399847f0f893d661708f59227d40b605b8f63027a11fc81651578aa215747c651558c92191455151538c5618b45a15151863a104422c4fb388c23eca8a7cc4b08da400c7bd514d992a10646324d9f9bd2076c6cf40cf81d2033a033c0eb00cd452e0a8814d04fd45262248413228f08ec13f493585be24d28a2c057006e01d2735c4611cd519a6334842f0cdd450e32284a90c563d027d9cfb30cdd27d608989f48fb71f643ed8022a1ef1ff43ff80229f83119c25283230c5a3f02860c65d0cae08e2844c4a906464222832c4a520c924d616d82e1126942160ee90c0a05712a4842502588c640927c2c48720553d7e0738f5e8e97117c3a547a78c621e9a2dfc2e91f090bce2c285be85cf0b9c17950ed85fe43b2870d0f721c1431e12690c69f43039c7d0500f88ba403a89ac4bb22693d863458f609aa314746a84c7d807631f28a0c08b0399408625790208e7f12ec39f41578286055a3bec02f0ef9403622e849f201944fe34a82e1205944f637c813ca27712f42fac7790f3e17d289cc65b0cae3e347ba86c29dd3103c7745137893640ae046902a84f7191413d8f1e86a7016c1b38352a2530c6c27484d7095a44a289ac411063a11cc3288458a26744cc41582ef109d44ce16e82db104544c6221827ea25f18b431588cc8ecb18c43b24c4b895a312a896cf4b1e3d44ae18d84e909ae11b4894c6390845449e70087751e963ef2687c073224133666678d0f047a3362892c5e707f5448e0d381609a9f353c469512186360c742388388a23f0be488ec4b51cd310e409d42c38586126a2b4c47106360c742b48e68a23712ec208831d1c131974704481785f2205a7fec47507b5312e2368c4a988b0c7c18e8ffc985b30b46228d3f030635ea82bc31b063a415a884c1a9221144662359117895a109288ac46b0849444e2398411063a1954704c0ed08b116fe0f285be9abf382470e823d1abd39d645b88af064623422c0d0bb0b76160435f46ad880239d22b0c5550ac11a9e35384770d5944462ce85f0939702a405389ca818301a4060483f907e2104276510f815229aa886c151029e0b420f7c08503dd1dc60a28770a21702140e651098a0e01040b051078ef639925f4cbe903ae2f12882c52302ed440e291826702ed44060ee8c1aa1ff141c0d7803b02c143f61bf807490cb12ec43288a105f21f8a86dd0db129d43ee17c8a8aa1f315ec0e250f7a1ae43dc17f82f7126d43de25d894f05ea2ba287ac6d50b4d43ce2938176a1d7017c0ba50d7a1ae43aa878c2ff15d143be2bc85a8a1db0bb417e8a2aa1d712ec8758a4d05da2472875c4bb05be0b8449350e980b205e2873c05902e9439602c88fb8a4605e247bc8f7097202ac05388faa1c70bb417382e1125142ae23190aa85e70bf41798936a1c312ec51e891f05f2297286fc30904f9437602890d0a1b70bc457450d9833a01642938178841b083403f81c4a1af12ec17582e905ba24fa86ac05102e1434e28b8544842b015410a90d08d9b082c86846138c261b32868c51b02dd433e2d884eca19b022c73d49919ee604fa47bc4b911ee) (ReplayFast.packedGroup 6 0x45644c98a7500e6103c19a84ad01ba126c0739159106a20cc18a92010e6610b405b8faf0f5204fc130825f14d602940b3822d06920e6c03380cf00450d6e1a591d706b6476a1c5c333028211848eb9201069710e432491da812b0ccc0a08095238e0c5439980b70696029c7d0920715190d2e5198cc9148902560a0833308e209ec152834b014e0ba48ac8095062a10c421b843901ce2b1c399873722e61d4c3b783d90cda2adc29785e10e7e0e6c200838b236a0fe21a6c0eb06990d2e0a0817f0666475c51980e723a21c92199c141052a1d740a083330c422a443168b03022616fc53a43338eba05041d48333241a265c58180dd242d0cce0a091f902820ea43ae827b0cba11c488d80ed097621bc581840f18963ba47fa8333068a0d2c57d8f8d01520e441ec875b0e7a0c5416c87ab0d8d0ea63ae827b075205023e2c2e918da45621d4c4a508c248341d48997242e03445888a448753483425284170cba1eac1d486c705b229145108c6687531a2458783a90d511eae8e083150f8a1cdc218842d0f552c4682d8a21887245623e2c31524021cdc21c84350f571dbc8ac87a90cd214ec166475d9e0209ea166ca7b0bc229aa13dc27b0f562c440a0920f059a1eac5b8827b162245c45d184a5064618b4089846708361d7405b917702791eae0a0829504f605043d58621152231c23d5c27b22e21f140a0427b966605043d5829504f51eae3108a9120f109ee1668b3316e2046c0a0839f04f62e8c7358bb505aa473c510427b88ce1294191841b0a961eac335843904f53bbe3108a91242139ae625914f095a03748d747cb992e312405c8cbe859b11c43e586211ef641e4166829502810b3623887cb0c423dec166814118e318b47ac8b028f970b340a087cb241a2c42636c43924011f2e0a082cd052a48143e58a4498cf2c0c3e0c46124010b360a082cd23ba0a543e091d501ce2b323e0c141052a1f02166c471059a18847bd9210859b03b4330811b08e2050414a8b33176a473c51082d51c8a302c7108c070c760a6c07e8103066a312c4dd8d1718ae460c1998d63059a090c0c1868704c6360a599c141052a0bb43e0d205228629fa3d8c65f1ff11ea605483911e6109ee8ac8a80837b029c17f902c828309ec54d80e70c9206f45a584a9111a222c330862b05161c9c57087b10f822cf473587a90f5602dc7a58a55014e0bec79981408f831a6c25d811b08e2103c62584ad01ba3dec19a850f233e18e47d58619019e1f0416a813701363bbc01180eb1dd11f061cf80bb02ca40e42e18e9d012e168c6368c67048631c23d8c27b15362d2c31584a9169a46cc7cf427b81da06f423887b115c23c0413d8b3d08c206f45a584a9169a1f044cf829723963eb23e0c68b08c2485c068876484f706f423880ed0f622b845a58661081e312c06e8f7b0a1e485c31c899f0c32185414b8ff5166609ec5a684bb06023c84343828284f70e4425486450d1609ec21690590ba6295213dc62b04f51ec65a5862b095219848b38f77169a1eec25d865d0ea61ec459e863b081a27d41c88b33183e3fd23d8c40f1dd23fd41a2920b16651d8e256846d229e1d3e01c810a837b2c6c2338b4b073e18ac3a7899f037a2a6c324828b0e4e19ac8448ae10f562cf408d9095095a11b406e914f017642643b0c2d5026d1d3e233829700d614fc7d9866f167a0d863d88c4b0e9e0d820decb4b0c562c6c23384a9073e198414d9221167a18ec191841b0ec61d8429c87c1168e461405d821f037a393a911c65d06020a42910c4ad08da03748a78039243d1d8e2338762a43f03b414d810aa43b14ac167521b86061b0290cc2ed0f8b19143e2835b862210c41ad8736a42f03b4039829b1d1541fe254907ea42b12a47bb52139c1e34641218d64a42318ac3168ba0a41f11b47bd8621241b0a548fcc11305be47e421887bca4170e448ce51f985be044c14a8e6d0f7a47e439b52098e7a39b2903c11305be3c9e793813c9f87044c16f913c8f97191489f8fc30f9610c41ad520585da029c18a902d0e653cc609f903f07b11d8e20d87630a961d3c3d58f30a40714ec33452019d2e19aa7e2cf771f8a0c428ffc38d093547f614791fb81ce45628fcc76f20793cae0528f2a9ddf0c7477751f79e961a9a8fac2e906293e5634482d91f2947ce2c986a6a3e31b9405f51ef85f629728f6caa323d73e8452e43838a1614041c151e985da0ba452651e78cba1afa8f2c2f514b9478e345869115d13a7674e87a0a3c31924147866aa3bf14042b651dd85da0b9456651c785be471a8edd15914651c965658a7f137219240b48724a3b312a42d183110f7a3e5e39a847f1f2d474e17691d2a3af0ba41728a32a3ab2ed456682e523a1474e1748a80a3a312a410b51cf875246128e6cb4d23970bfc52a51c98a7217ca08cce7b0122046424d51c785ca2a328e2c4d909d618e28e0d1c123870ba416f8a44a3832b8417a8a54a37f134c2da81d3040520662688818a37b14a40bd44db89a2136a892c4df063a139418f9124a37702048da51b983ca17028dbc1f318f946d602b80aea36744b43e44bf7850209e432c823a8aa72f7c5eb824317ed0cee0248552837b0cf419d8ec3007a14140de45f98bf21afa8d8c37f0ae946be0218136a35b032411d51ab82ea05dc0318528a353167c04b8c928123)))) (q (q (ReplayFast.packedGroup 6 0x47ac8a98f3116422d0c238849f1e2e107c19080d1242e268c14b83330f661c943348b51086a14bc356904516713cc60a087751e9647ac8a986610c761ddc3b7854b095e11942518f31184247dc7808c031e7246944fa80d115b22b8c90b881b9036265279ccf7715bd3cc625181410eea3d2c8f591530cc218ec8fb84bb1e023cc4601c773095e04840978f3918061a24348849b0726276456e51f9823604bc050921ca3ef05043ba8f4b23d6454c8fb91e31e713cc67bb8ad91e622b7a8fbc1410eea3d2c8f59153023647dc3448f38a3ef19840a087730eea3d2c8f5863b22a6307c61084af09360e4c8f9c4a31e3e3ce44ec8b3aa3d72a446258621065e2c842518f7715b23c7c7808b2287571d343b7846d0755474677d8a5ca1a306f451e50899df6296a7c0cefb14a527d634884a30eea3d2c3b9840d0c52403c4fa86a506423e027a1c1bd14a53cc62018f4b0c52403c19091f3079905060a0835b08ca130c0a084650eee1dbc8684ea38c5a0d7a3b0c49f1d451d5e08d87608283050423291db09850ed6257840f18962a4419b83bb076a0d7460b849a828305047a18465153a130c3ba8f4b095e2a843ab84a30c563cc45d1811b0ec202ea7a1c0d101ba422278bc49f083531b616f8c6c98630e4c54683fa9527089c6fd47c98f92126a3abc09301421d5a3e4c22717dd1d5e2328aa1153a02ec25190a70b3a1dfc3e48c310dd62a4c2e380bd22e602a454b472b9cca1dcc05b91ea828347440a0835b02820a54395843922b228e2395c4650f662b0c54886211e8619aa0a0c4af08ca2a8444b81410e56226407386490f66046c5a18a9101ba3c5c806862116422ce41af80a9068e1dbc3ab51d188ca429c8e891db8efe1cf47df51d188ca429c3bb876f0eea3d2c25191d11ef73dec79851d188ca429c3bb876f02364744868d1d521a22a428ead15306bd4746257862b23a2119485387751e961dcc79c86a713b2164c54b839307fe0f3a8e8c62b08ca429c3ba8f4b0ee6128c2578661025e3c7c79c8aa30d12276425d91cf152e18ec1c98c030935473e257840f1de2312a8e5cefb1455471e7d08a52a06f01a4085472b95421cac573501f814a0e4c80f500d881e12e41c983ff0bbe40da4c5c4b9131527660548753016e11fc23d89d88b5b12e41c983ff0bbe0a242d985ad11e92a267d08a8893e312bc068812913e240328e0c7430f1546be054905e9f5b11948538fad0eed45f61c983fd22e60f3c2e39030a2ef10dc1ee517589463ef277dc1131df545ce1c983fd13d142ce1c985e511e90f6637b80b70eb21dcc85983d8a2cf12e42ef88f4a2872d8c78b8b92a2771afc36085c705b242d409e847908fa12fc89cd00107b544367d08a3ca173128425f8773016e1d4c8865037a17247fa740c3ff0726177c25c8349206e23d42d98331051123d6276838d11e932b605480b70ea604fc7408caca21b0e4405489d8a16b1bdc05b87590ee642d277dc0a71df53e9e7d38b3e8f9314e489d42ab85561f2287dc34f08b14346310835ea13305546ae50899f4e2a62785cf0b153141fe89c86c085571cbc15550798a160d0a1d0c3a1165141de08d910ca0b70ba451a4c438cba310a82cc7731b0141560768306884b10948018f88a07b0d4c22c45258a4a1cea816c0451d613fe617482ed14753f4607382e5027d0fae1f5849a9f9305440a6828298db0b94636493585da24d2510c53b14410e2e3bf873d07153ece29d85f29f5f01148c14fad8c5645d2333c6690cce19141304f9f8a1614242114f7b8c560d7a3adc75b0df604e27acc34715b93cce2f086c6934314e429f89a096230a5c5884f319f7a2a2a6cdc4a70ec9322664481db1b353c2e17d8a52874f12a41d3468d8d1a0f2a777c2e501ce1ef274bc0a714713a4e2538e6d8c523dda638c4d7004531b61748a2898cf47dc3ba4bb58e7a0c4a4f0c5a30b36278240bc113102d2e8e2ce86a680bf017c05746f98df204ea599c465214d2c4629f866895f70cbc6254aed88ce3eb2546c447093529d636790d094433a5c3344a038f4a0c4a4cbc69122ba1aa23e2cf6d214d1f0682a87768f6b11e425f47ab88ca3a4a3d4c2e905ca28e23b3c49b0b0e0e723aec29506663f443da42178c560a5418887370ede1c9410b84790f791c96218903c8cdf12ec32e80ed052219b61f2845881c3168c04b80e120fd0fe61748a8887530a547de831105d2290a1c5c2df1cd90d8608982df1e150d6e232828f1e310d2e2f0922286670a5c901427b85fa43ea130c29713490256191809482830a2c55040679dde019c0a082610c920a3c17280e722b209ec199834b241a2bb2199c39f02360ccc16a8e6b14e90cce199834b88ce4802199cb6f239e280a13dc2e5051e09ea130c26102820a541ad426182820a543ae806702820e7c19982610eba019c0a091f915da0c8c04a91c11f921d9a199c067028205fc8fc8aed22fa119c7d9806b0cde0d84581426184c248845b287c514e909864d3899308ce1f12033c141052a019a04ac461094a106a033c3330282019c130809501ce45643958a4484c305041998067238e09840738141241a4744587427b8c921f02130d20d1519019e199814100ce1884548809501ce45643168a74812b1884548907680cf09ec34d811b012a0ccc25d81410716475c1a5835b01ce) (q (ReplayFast.packedGroup 6 0x206e18f831b07a1109e21386211e3e1e6e44e900d16751da64498b41201a2cda3b1ca691f262e4a335c2ff0cd51d863108f1e8d931edc21346ab89761a6c20683cf0796142c47a452b815a14aa335c68b1a9a19ac3e784311efe429a335c66b1a991a9621386211ea9036681080d88cd71f3c05690128c5f128c24f8ba68c4b1674355442788d6109a2e5ca9f16ae2d547b38b408b93167488886a50b961724312862f0ed1191e25c839307fe177c2cb83a911ea15642d9867f0c87143c1e445db81523d7a2d0ce81201a2d9a2cbc69f0bb609821d4c017003a0c7405783f4872f1d4c05b80a9071704fc09e84371fed0d6e7b180b71f523e84543426189720e4c1ff8a8d0c7d094e7b684c28283468451541398282119409c80d104a60d6c13080dd0b2e1dd42a5838b0ec22c1a130c253027203440a0826086b7094c09c8141072e037407e835b1e0211942cb83a905b2199a2cbc4bf1cca12845be43a98cc218ec14a8e311c4618b41768baa872f0344130c465134a2cb43ba854b01ba09848388b4284a704e406884650946429c3ba877f0a963d2c39e8fb904a60e5c06e83a8872f094c25184650272034485387750a963ee47a580dd04c20e5a129c4a308ca04e406890a70eea3d2c390811f0256165c10b8fbb1f2a0a5431582528b2f04e4251846501a2429c3ba854b1f721ddc3b780dd23aa2a64780813901ba119485387750a963d0c3b9452b85d204fa1d3c2f5151506f634d811b09760b3c74e852b08920a4209cc141027211941d3835b0b420ba405381bd1e02165c7e18af6837b0ba423285970379168609c83a708ca299c25082950ef612fa0dec465171606f4781435b8f5211941ad91fd1562165e25082951ede12fa1adc35b14710e9e09c846523b6429a1afc0bd017e009c364413988ca26943b98777016e1dbc130813914b60d7c0de8efb15422d647808ae687430bfc80541398946098423289a50eee1dbc3ba8f4b0ea21dcc3a980b702723dec6018b1d0b2e3bec05383a11f02403c447832115b211c490b899510360a5c33587250cd210d4822852f0d5a2b721d0c65d097603b41308661081e11b462584b708b20c8434b8345074e0e842d08725027e411416c8f3315b916860768285052e1d8c90b89948b2f3ef451e413984c227d4780813884c318845489152827311944d28773149e1984076811b09461ddc3b787751e961d4c05b909501760b5472581bd014e227c44d82610cd61c9432084350c8e190c09c904508fe2cec352859b0b2e16843c1879b0baa2c8c31d8e5719960fa472f4b23881e11b47fa8e6a84c303b41428261242e2c8c3b1888f1689392e2518f1f14b9293e59781bd149d27d623289a50ee602dc72589f50eea3d2c3a886610c56461405d82d51e7218ec4854f398d3612ec08d840f095a312c79c875699933e9c66491ca9f4f44345454f59a38e2a6279cc49b0642024c8b14e4b949e3e8454a4b1d9ec602dc7258b1d23a1392e8688ae89807293c77d8ada93eb11948aa91ed21da25ea4d2d0a7097e128459649a185d2085a333d2090efd199632e83010d3647e414844b788da45e2206c41120350ed677d89d282831194261877f0e7a3efc0a043ab81a21d5a0a0c4650282130a1c7cc4b065e2c82199c43d082a01bc011432787a20f341c98408864b34cc6b681db18e505061d583330eee1dbc3ba8f4b0ee61d4c05b8141095e19841da8325064e18ec8a983971c8a11943ba854b1e2e0c8483783550eee1dbc16b838f1342395c12484091ade0e4c0ff83d0871f16dc1c743979686128c79c438f8eea152c3b9875308ca3c5c190828907a20e3c1cb8f5923490e5e24f840d0ee612dc08989f50902276459c43278cba12ec07684af0cc2103c548846d1896037489583370672188440c917908b20d742758619072e04347448065064e09fa1cbc3450cba12ec076849b019e0e3c1cb8393004646941a9806502261d7c193c283050a0b64392813a864b0ed41d5833306aa1ddc3b787751e96152c3b98f63028212bc23286610cca18ec8a991eb1e2e41bc1908325064e26841248d6f1c8a199c16b49a18cd238c41ac810318c5199e0ea8cb3073e079c0ff8dc91cba0f441e6807d0af60e4c04c840923e61b8c2f690f48ccb1984548846d01ba18848bc8b110cb218643328995163a2692332c0ed0536437a1dac3ab0ee602dc3308121076a12ec332863b22a6300c8448ae68ccb2a44625833706ba473a1dac12f02420eac33091f71522466460591ce80df01bc90f43ab82823c0419987770ede1dd47a5854b0ee63d8c0a084650cc247fc1da83ab0c76454c333866501a241bc7d38b43168a128c72546679342199a1d5c465152203741d586210a722d449018b52a3ff198419987770ede1dd47a5854b0ee605041da91ff0c76454c7a18b110cca268c90189a48ccb0a6c3324f43a2a61194068906f1e862d12332ce311966307c610811b095e04dc3ab8d23017608fc1248e151ade0ad415c8dc903b637ec72e81a703520f0c3328e58a407128c78f51ff823612bc3308a9108da0374895862122f213ac80691f316b206f452d43b58cc204bc1da91f78c76454c72243b582360ed27c0cf8115bd206e40d8ae2a3d72d1458e8adea34b467456e4f318a1e0f42199c7770ede1dd47a5854b0ee61d4c05b814108ca) (ReplayFast.packedGroup 6 0x1a2c23987731ec612d4217897a8c4b189434584a30c5e39947b38f6c8c5f3e5453346258d16128c06e8cc7017613043b987751fba3d2c3128a9c87f30fe45aa82ed176a177e7328d81174e2bec5b943f986b63fdc1fc45ad8946165e5da84c087f3128c59b84c10eea3d2c463811b095e103c5488c4b13160cdc1ae435b87aa0d6c23983f90b2e03b432a829f1fce1a0428185ad20a609fc05a85b3015232fa2d9c19f045116b61ea80dd2136331c1138dee8b2f406c546877315f62c841768f5e87f30fe47f3829f08e61954340850301da128c3358fe7053e11cc32a86810a060f5462580dd0672426c66381651a390fe62518fa70f350d6e1ad85de85fb04e417e859711e223cc5db85ad07f22e721ecc34707b10fe65db847316b222ac14f83f88b2f190c31782fd023612bc09c88eb11d22e641c983ff0b2e459c2d983cf025e38ea321c2fd0272177c317c47305fa046c25788ab16c203b432a829f1fce14cc340914b1ed215342ac905304fe05e4008801700b201942bb838d021604a409582d10c7a104c271845903a212342db83d08bbf2d5417685db9f720e5c317877315f636045b945ad823612bc1c983ff0b2e16b48b385590b66143c1e7860f0cfe0284150822085fb046c257813905fa03b42ed872b0bbe11cc32a829f1f023da48a586431cca1dfc39e86471f7e2daa2efc11b095e23bc4768b9b09720e4c1ff85970bbe40342d688f51752143c3188e568e5703b4251872b09462d5c7dc876385d22a1a2edc2fd01da046c2578139110e176c2398655053e3f9c7c085331ed2452c340854d0ab21884829827f02f2191c02c8b5f16d6042c853876301a21e622edc13905fa221c345811b095e176c2d087751e961f0425188c79f7a2d02443c0ed09460d6c395c4730caa0a7c7f38f810d021564335d05304fa0b647dc435b89460d6c7d384a31682109e26087751e963ef21adc4a3152218844d284c085fb046c257813905fa19ac1ad84270e56221c73290a7158a10c41728b18910f1dfc39e8a3b06251cae59d83ff0e561a2460a898a86b723bc4768ad5173640342d0835b0ee519ae1ea879b0b9602d433545cb952218847bd42fd823612bc09c82fd0b9611cc213888705da1a2c7f6876308ba25ea443c68b110d172e17e868b023612bc2ed85cb0b421f063d387628b43399485388c9118e2e3c23185a08bb7046c2578417152244ac3108f550ed10bf617e84270bb50bf625187c105fa3ee23e0cfa7153d0fe607687c11756127c1fc8fb88f83312c06e8afb0642042c5bb806908c60d1c3e08d809d2f454425c88be9d0342a401e83410a1e1a0a5b0c29f0caa03b48a58473023612bc62580dd15f60c6c190810b201a01a47408b611672118c1768f029d033a0459082ed1f7211e423b8e970dca3cf274bc2ed1e7d2c866c08b209d031dcc3bb874d201e2c842318f1a9157046c25788ab1d022eac56b8a899cca1dcc05b8a889d032a3474b87731cca232c4668b911d02407e6c08b689d2f02dc7b18fdd15423a5c1768433827a04fc23f8432951b406c3b98e651586419c546501b9fba2a84807c2ed072d22ae08d84af18962bec18d901b201e407c7ee87732042360445550219b022d8280fc861201a2aea80dcb5916ee2b5c809c28708c63c62807d00f05da0e5c3b98f5f9f7211dc0548f5f154f3604553500f95422c847ee90589f7f0a7c32a80ed229611cc08d84af200a0e4c1ff859707523efa802ca7305d20c4a321c8d10c862e4a7dfd1670ab216cc341850f05111d8e176868b0ee602dc7b184330d663efc3b14ff785da1a2c7e18feda14e10bc7da84b49f870bb45dacbb50efd3efe09f85c7203d3ef63188f1e8c8712e41c983ff0b2e177c47a85590b66190c3414fbb85260c5a7d3c2ed1f713e0614f865501da452c2518473023612bc20b8a911896037457d86210636042c80680691ef62dac7aa914314e6401425e4b6b89462c5c59d8a51097a1a2c59187729633046c25788cf11a22e4c7408b6b08c612c4189472b910e2a8c3958b44910f128c7c08fa71ece221c4448e8116313e9e54c8e651edb1dcc5918a2a998f046c16a8c9a8f37128c7d344278946046c2578a9118960374310831b1ef6109c7aa8f3510c6403455e4427823612bc663879b0946046c2578fdd0f76109a663c84b201a2a5a335c30b0946176c3358e650ee60e5c51dc2e505d228ea335cac51eda02a41728403198d176e34590ed0cd6176c7d48e648bb7176c5184f819f022cc27d3cfa71f7313047d4c3970ee53e9e87691ef15453dce7d38e650c623dca7d3cac505ca0c4c1cb87329f2b2d147ee8a989f272af47c8c2e506252d7e231845d16bd3db65628f6d16d53e067b38a9696332a648558b189ef7128c2608f7389461dcc3ba8f4b13b21aa2455c8ab115a40327b6c0e70f5b02a423184bd068e1dcc1ec87530f592aa625e8aa89e870a1c78c4f398f7a0c44799c47f209a1cd235ac0b71ec61acc35a847f1cd125ee7aa862105da25ec72586411fda0c42781ce4b0625397e288863c9c970bb4399873b09623d8c7bf90750865300e34582871f212c8e7b180b705fe10cc7c94b1d8ca61a1256cc63117452a360548f5f072e11dc533c7730981293e7d089f59ee613024d2d12d0ee9227e1a083cc913b0ab4140489b8a1218f2447c0b91955))) (q (q (ReplayFast.packedGroup 6 0x310c55080e702810866328869b015208642e384b10c4a11d489c42198ca20a4416c8fa90c49050634d84bb05220b641af40e589460bf409c80db06b6194423984af023612ec34d840d01ca0504076830118860a7c7e485c71e420a0411981670a4e08641c9898b0bc627f420786650d560ff426087730eea1de438b854b1e961e7c10e821b0a7b17cc2f8852f0b263cc4341421d85d2029c10e421b894629dc22e863108361a9c1908593064d086617e869b0282310c09c80db06b6194418080ed053e0a0429385c71f92128c07284b108e612bc08d84bb081a3fec167812b05aa1b24085806904322e3453687a708fe16fa10cc4a309821dfc3bc86eb0f3e02fc88889ca828303942518141095e046c17e869b0432262c207839301ca128c09c80db06b61944152853d0b8e16b426087730efe1de438b873d0dd61e7c88885f30be2164c2ca85b305d2029c8fa91a1043a086c05f8051030e3ffc03e8ec7038d16ce51889c313e2331a2d6ca3515820ba42d0cbb51cc914f6251829105b2165a10cc2fd0d3604e406d835b0ca2128c07284b1043205061728140843316b41748a2e82831304088c77f0e7a3cda087c28722b1039625182fd0272036c1ad8651095e046c25d869b081a12c407280ed0602310c14f8fc90b8e3c84140823302ce149c08783931316178c4fe86650d560fa426087730ef21c5c3cf8111014e2f2c0a091110176086416a916c8283103c59f908f0c6209245e88511178d0446257811b0d36262c2078a530a7a295a087c5270d3612ec08d8a511ff6029c16780b50bd20b542c382271791039625189f505fa036c09c835b0ca203940a084af023612ec34d84a301ce04441af898b081e3e840878f5886bf30c405289910981050634d84a3096213043b980b71f422942088c0e505fa1a6c09c80db06b6194425184b1023612bc16c82fb0d8e29444c5840f1e16043e52b88290a79039617e869b0272036c1ad8651094612c425d811b095e0e7c54b8a9d10962134424898b081e130454c87730eea1dfc3bc80b71e961bac3cf853d052230c416c80a5027a0504515813f08fe044408780e5017e0d7c01386d30b9114f625184c10ef21e7c257811b0d36262c2098393097610342e389fd222202ec66385b913e112c60548fb909820b643b986c7016e1d4c213c5c720bd0d6e780835b15a6177c3b980b71f422a121adc4a306b6109c25882e50b5912c6780869b0976046c2578ab90726262c3e482d5180d109e7808a9f084e13021adc4a30d3602a47dc84c105b21dcc3618753195a171c8bb40db85fa1a6c08d84af0272098406d853d0ca2201c2998f010b8e1b0416c835b157629c425889b08a7b12bc08d869b04c22e645aa85db05d22a12258c7191f410d6e36082d9015244ec218842d208211f482440db89460bf41ad853d095e046c25d869b081a194436082d9100e1774780853308e6128c1308fb90b4216cc07384b1014216dc66380db01fa25fc7b485590bfa227a258c4a31f7202d41108313197e12c4053845d14d116ce2518fb9145e2ad405387a708fe44f22d0ca910c421edc79a88548a7b128c1ad82fd02723c0425184af02361a6c130853d0b662ae42d08773016e3e8453742618bc209822d9c69b023612bc2078a911316188479a8ab88a7b3ee417282e9146d0d6e17e869b06b6194440390430a663c042ee85e102ee02d416c8fb914a2266c54b80a702d232e21adc2fd02720d6c7808a9e86b704e4257811b05fa12ec34d840d01ce0d6c5a08e65084f1dcc05b8fa114b10d6e08d84af082e2bec3b487ad163d0bf608d84af02720bf41ad842708e614f44798b590b662b5c0768655053e3f9c34085030c9a2eac829863d1cca09f4209869d0ee60b644c58397173916ce2d98a89175516ce57d901316ed14f6251813905fa109c239835b023612bc31785cb01da195414f8fe70d02140c310864320a618f413e827f08261a7416c898b0b6602d47dc853d14e5190e2518f7b0982103c08d84af0eea1dfc7a5873d07f2190c802466b9cca1dcc05b8e6708fe1e9a2e5c62f0b9619ac25184c10eea1dfc7a5873d0e56331c0688f91211e2b12395cf9115a22b1456c89e68cd7128c08d84af081e2a4457d86210cd63cd4554466b8eea1dfc7a5873d0d523e4c321c6891315172e2e58f728c5f128c2398b5309821dd47a5862f0caa0a7c3408621174602ec66380d101ba423c5a2462f894613043b980b723d9109e1ad8bb716ae128c260877f0e7a1d8c18943f99e5e2a421adc11b095e0d6c1fc8473084e18bc32180ed0caa0a7c7f38e970d02140c32690530c7a09fc26e841309c61a742d985e7131637e45cb85cf14e11936076914b023612bc2078c4b01ba331c085822717e2116428f8353071a262a321c64305da19347ee87331e6d19361768ac308ba3c0a321c11b095e103c57d864313161a241768fc3154e039c3268e770c8f11e426046439576408c810462f96a218943b987791fba1e7c5508fe70a5e412c52d46259cca2c8457d8b42884f11cc3128655053e1a043108f5508e6189432a829f0d023f9c28180ed0c5e414c13f85230b6611cc32a829f0d023f9c28180ed2296128c08d84af084e2cc4444838d17de262a317c0ed2296046c257840f18962bec18d8b6b0972262c28f838c8c4b189425184c105da) (ReplayFast.packedGroup 6 0xa486a8ef51cc1294608d82bd1d3929060f88c7c8d0f1a1c8d54a3b89f2077485f44358ea63d8c76784350d5d285e2d1859b142d28d6076827c8d071344291863d0d0527d674290ae83831a440e049f188ca4072292c5250625272e17282168f731ee427649c380ca05e2443c2e3061a3c9444349b193021a5c40344338c9210ca4d2c2dd0625266e3998e4b0f4a3d8c217903a8ccb1994167877293230bb435a8f86931b45748154039807210924bdc5010cfd25e618c8e7e926b3b7c3c048c78ca21b121a0c505068108362bd820c913f1114136889e8d0f09b434348ab80fa15ec0e3489f9d1e05ec03184588cf715d46698d61048e35222bac5751a02091468a4575849e090c705437b8cf60dec2ba400382de000c0e24887815a039c09f48558bc23eac7c745ab83b216aa426c2630469212e42582490486380a425cd11047a34222afc55f081521266b18d170486383240bcc5706b238da3e4c46f08151f0628186710c711efe1d290848f6b025c21687ad9a5a02f23d1cf7f1cc91e760a58c711db11e6e30c82368ef713cc3b883290e861c223b4ce0b1ac208f470f476387ee3d9489f43f788ca130a1a8c3f307ee0d44057475b9d5200440bc47598076058a395ccd1048e356a23ac52913f108ce74180a5046510b625084c087af1e743d187531efe13042618475085a0f5a35bcd231c6209246b74647881e104c31e443985c60c5221bd0111f410f7e780865d03a6163435f413b8c5e1dcc323813a827b04fc09e8437087211f423f83df131a1ada38cc3970bbe1dcc32147178d361afa2b9c6790a0620642b946d7804e13bc1d286c986b20ca2361c2bf1cf50eb613883ac83d307a48c546ab846a08dc00984dd02f91a9632885328c9b1dec26046258eca10bc7a0443388ca41821ecc28b07b10b2602c819d02f1027608d809d01420b2219cc2ed0865086e19c8773016e086c77d87751e96296c2518f770c422a447f18a52871f212c1afc0ed0caa193210dc0db15ce036c10d84730efe1bac1af838f01da0a7c08580691fca28f21c7c773016e036c664435f81a203748478ade84371dcc05b80db02722b9477d8a58843308641af85db1cca086a1afc35f0c4a0e3a326c29f2295189616f8bb4871f0d7c10c838f0ee63994326438f816e3bec528435f81b60e3c1af80db04322ed456e435f81b6086456e82e9148108661af82190c3f0b7c2e5421981b608641c7ce65098236042518af115f62c1a1afc219067339942608d8109460e3c5a1421986be086432884270ee5086606d82190672187c73286250cca2e4c57d8b9d1c022d8a332c1130d2a3fa4261464d96622bec59c8e01162d189657c8afb1b022baa30fc0db04320ce43b9877f0e7a187c18982cf1675187e06d82191602187c57f44339ec602dc219461f81b62b741af868b0c3e1e9c57c461f81ba1a9219cc33905f20b7c59d433995ba0bb4580421986be036c3128e650c3e086417c82df05e22d1419c8aa28c3f1894732835f01b6187c10c833916120bb456f461f81b6187c10c4643827e04f421887b48c4b1dcc05b83970c4a3bec40b82df14b9189606d87730c4a0e5a317c753016e46ba312d1e915d2039451e4339853e195416c80ed050209f4239840f18962a4457d80dd067218cc11d810b002601d40b9853d2079187e49a827b15d1177e37b90b50eb210b41ee413b8982130c23a813a8bb7128c2604427815202dc3a9839705b2109c362435f86be04e42ed8b370a6229ba2edc5cb06be04e416f82f514b10d7e06d813915ca2bf405485db072e1dcc7328b0515f62bbc25e835f08f204f22edc2e91491172e1cb87730431172631a846b0f7d171649a86d68b67125c7c245ad88ba3c5a2cac6590c3d160e2328b6487670ecc2c1458f88be419229ed0d721c102462c7809087b73f347e543d988c241a21c1c1470b890d7e23180a907b10d6e251916f214d0bf630c863c81cb0bfc07242cf82263d8c05b8695223d0a4625d90b2846702f4049917c81cb02dc0728b22843302a47dc84c308f211d4216813d207e46720a0c08b00bd04ee218835e81cb029c4bc40db8282039406d813b05fa04e41ad82190bca178c2e384af02361a6c4c58413081e112c1c9865108e612ec206823306020a7c3328fc90d5627f41f48291150629e473287790f3e14f2148c2e9014e2f32119c4af02361a6c4c58413081e111c1c98473097610341198e651b02232c5b489fd07fa0cc41c183c884671ea45da4219895e046c34d898b081e1944148917305b22ed4732901e82770bf406d813906b603940a0813b0b8e1944257811b09761a6c206821901da0c0414f8fc90502059c2938ffb059e04ac36482330982130c732847908ea10c41af8b9084671dcc38b8753043a08cc53842198276171c34d82190982130c732847908ea10c410d835f81521d6c1ed42198b8e19443b9875304662aec1728218846702a47fe84b08277194434d8c4305220b6410c87730982130c732847908ea10c4216813b0dee1d648ce821ba0422bec5c84219816e0e5c55d8fa114e1043e073810e8283039409c82fd01b60d6c239869b023612bc5a8821916720e4c4c5844b081e2d0c73287730efe1de405b86eb0f3e05042e38a5b1f42029c55080bf053e01a408585f10b2627c20a0c69b1316103c5a1849f0ca2)) (q (ReplayFast.packedGroup 6 0x14fc40744c3914e14ec405448391a218a4479446981561f5a071c5d101c6120c335800f0042007400b846508d2130c3b9877f0e7a199c30f87db051e0c52333c2df072d199623286670985187e0078021003a005c16d87da88d3038c33284830cd611c488d87630c3e200a1b0c4710f8d038e07184830cd6199423488c911ae11741b087fa8ddf35b465881d71b8d199633288a501c622a44c488ac8ccb1744231848309861dfc39e89a506260b7c3eb45d1890620d429887f28ad3104418e846d0f8d120e241880901c6225433587e3111a104418e85cb0ad20be417887771142213c3a687c71fa611c4440446988d244a22b4c31b1cca312c444448389062244071866b0ad2174441545699122225444684b3111239943bc879f2392220403991210a5e17ca259c31b1895120e44680e3090615a44408899224e2252241c4a3113110ae22e8e86871728446678241048a1caa071c38b01c619ac3f1888d05e2172a1c5c0e3054a19ac446884f01da444c54b88650fc61a541c5821b11050e2e25083910966044c054838b217210ac3774111801e008400e801721ed038e071811305be19ac054913c81c71fcc08887ff0222120c479913501c63d2405b87731cca0c6c62588cc89070b7c33241118d22128c08882df02261e9437983110862429c3b987750e5a2212088c1110d2211cc18d800f0042007400b85db10061dcc1708f531ec618847f587db2226120c21187a70fdd044689a80e3063a104423987c7001e008400e80170de61f6c16d81110bb51bce251869105be044c3de8f490de61cbc442cf4b055209047bb48578172315a3f5c31b063e0f2625783c88cd722ec33588bd02721faa335c31b189622e44428411063a11cc45f8a1f11821f1c42b866b0fd5287e45f831b189622e450cc68b0f4d28466678cd9047e090c6ad4759835e1d62506c493091e11622d3c57909f2169c75690c4940b31bc63f81d9194127b60f88ed289e316d459a403389e20d6401949e58a220bf24e9c1df15b9245e0d591829043128c7a28fe2903f39943bb876f1d451c6e0fa8a5a88c3118475146fb9efe176a1dad0a7085e40221a2d0931db106060c08dda843b0c8c6f5410d922e043450f8e650ee602dc5af834513da043450f8e650efe1dcc37d821d13a50d160868a1f1cca0ed43b9410d943e2864207846d122e1c6c506842d0ee602dc3a9810d14220e5c0548391233a0d1405d8fd105da27943e38a26821b287c48b871b141a10b43b98a19021a2814236840f103e289c7ee89e501da3fd432a865908da03748bc481f922e287c38d8a0d085a1dcc05b8a1908da04345028349081e1f1c5af471b9432043457d8a04876b02dc1da410d943e360448b871b144611b43bf873d06aa245c05d8a1f01ba1dcc05b84630c9227dc0868b6105ae207c7a189e4903f036c910410d9042207c0868e891cce01c490f89e496c303743bf8917095a1bac09b80932342274a324cfbb0de10f66316864907b12d7e5af89e48e3704e450f46fb944e03944e9421d8e361cf437d80bb0cba0c0491185c7122e029c174821d027e0c540b380e320512d7e7d089d296b33bd48624b53a15a41ea443c287110d11d676b8474968b0dfc20542cb85960b4a59fc08106a12cee04691b4883f129c20f4b398ca615343424b3788d6413a598c4dd0cbe08ec13e4b239fe23bea21bc4a1086d1b2601586c8883f117c20f48c78ca2231c7ec86c0964319444d890c89633044c79346e98dd20c3258bc4ab20192c2620089e8960f0ab411b4b0587763d1a580c45904de46f257fc5170a8a1e24383820b0ee12bf60218ef120712be60c4851906b200ac27b877b0ee2167c8654af183aa3ac2019c0331dd52bbe0ea858882e3014428c818902e12bae0ea803b1d612ba60ea8c7c900b067c4024ae78f1a1b6c0364add8076448a4fdc03d13f52b66271850905ae18f4256811b1d95059628881d508d6059425690ac8a9347042a44ad589c6170a568c61d0475257e5c2813912bd1ad617686b48eab453c19e438b8eaa1bcc1c549ff89fe0cac4ff8156859f0bb41678f8687bb0374236810a868f0d1c1ee4acf8ca23daa563cd2d20311f163e283129583194482147ad8f5a1302556c285206d2a9611481df03752a7616c831292632b3c54e8ac7154a1dfc39e893106251d96253845f0ec924c654e905b12612a962518e65085a12f45608aad15f62a92374c6e90e752b0e7bb87bb0f8602dc7bf8f49157710c4853427982a2053413c46c989e61b22001c51b0afa082c00144558e0e1c3c75384c90f01111e226844108aa111c28f81b506da15c255cc13900cd2aa628085ba8beb17d42604aa79c8636f41058d8c9543195414f84731fce1a0428182fc952f44d44504a8f85ca0b7c5474a8d8af601f404c8ec503892a26209823a950f18c45bd4a71a25e29c24b3c96712ea18c44b249678c5618b44b3491b98da2a1c49482dd12352a1e16d82e312392a0e12c8a5294f33ae404c47c789763822075c0eb0f8d29de0ed8d2a94e7454c5aa8631168129c6464863111d528ae51e891f05e228aa537c0ed060515be2b8856f0caa3c32536ce211ac606046c64a698bfe26c252eca5d1a15299e533824104963522533cd55048a37f252ecff31c3d296e0d48ec08ad711cc150856a94af041c07b845894a7) (ReplayFast.packedGroup 6 0x1f5c61a8c3b0386082c53a87128faf13e486286fd0e0e1c3c3eb80031b691f5e6c2824919b91b3618191e706110b1611481b3036a05fc11381d5058a0a94181830904ae197422c83dd01fe3a2c1a0813703f636246298e3f1c6a146c27f8a52858b075416281fb1b6e36246298e3f0d8715f410581c31d8e4372162c1d5058a38e43618c350d9a30ea361c6c318ee320410590dc8d8736d403e86ab1b0d0ff637f8711218a131c0e342c58e1238e438882c5186a30ec2be81c2858b1bfc0ab8711218a131c27e82c5038e070c03e8c76858b36ec6d980471b5a092467241c38416070a12cc763045206cc0da817f044e075478280b503ca078c3ef82c507fa02441f782bf04b2386c11e8e0684b313e412c8c77184a329c64f8c990a362a0a12cca3b0dfa1c1c71c8d871c323144702851b04b243521fec08b06a21b0c3eb8bf3047a2fe2162c7df011602bc02e804b044e078c8ad81e50ec608a40d981b502fe075405a83e30fc60ff416283d08fc73d1c3f147e79cf20c0a3f1c40b06aa1f8c014806d0db21bfc0ab84351c691f8e6278c53184a0e9423447df811602bc02e8229036606d405a84870fbe0d44257812d1d16102a3efc485011602bc02e80610ec602d425c851d0d863c5435e8459025a11cc2388e6f0ae91f5e25c83ef05864332358c16b1d8e1ac23b1c2290352358a2c3c4b906a2147424d85871dc11aae2be820b0d551ad632a865106151aae86e8ec703890b161ee834085870b1416145f584e21aaa2f1d14d19190fde07280a723e108ce119883d07ee20d2119c23301820c7c18e801d002e178c42285e1015e0fea2f1c841105620d411980c10bc61004416846307fe20bc85787731ec612e47b091131045178e27284e909be135c41f82330bc6211441a882b01820c7418f83f30b8e0fd40528569107a415c4168e010ee60ce43eb4569894611948399034812b18a404a440d802e007405786b4846720d4119883d07ef04e43eb423384660fdc413801d002e02bc060831f063a0fd435a85d1081508ce41a883908de10344188e65093e1dfc3bc86eb0f3e20d406088410ad220bc25782328ad3030418d831f063a166c80385f50b8e14bc1fd8f2b071110361fb8827106a20e406084b91082128c2ed87750efe1de47a586eb0f3e12b408d8233081a20bc344908687ef20d418d83f70ad2399462588308ad3007400b80af0eea3d2c41c80c109ca13a426f84d71d0620bc815883e87ef0fdc41e8835105a36043bf873d1056030425c8313222644ca1fbc3f70ad220c21fbc4df09ae1394274883507ee1dd47a5849f1cda20fa2b4c82b106a1d8c42283f70efe1cf4189856922651f36300908a8f830bb44cd47b388ae227a3bdc91b145500ae015877a8e9b04e44e74469806a11a2397c08b23691cae01a89fe88670a2c21945ab89f216aa215c4a10855199e20a86668707076c1c1432d89fe0cb238cc263160d06860d091028de718543e043a9863e0ea235ad125018116ce24885b28d5f00ec48b466f83e644222e4c4ab0b91178e62280c087b703041ed42918bc60a4208cc58b02310cce208833285330a64510466b860219ba333c44b22910e0e2bd838287530ea4060427b85da09ea196c0350659190e17686431e464022321c2ed062518be0db8103037117c632985232191177e37286e7016e1de432144bd958e12f2129c6f9062610c412945d38226128c50145cd9dde0c5423c8bbb0e75165634e85948a7f12bc256834288d313fc8468156886b13e473041878486091c6b74181886a060469b81871a7d10d66938d79031a35ea0c0c18503010f5e67f8cda872f18ac54343919a42090c709434789f2431217fc96312da18a44b5413d929a2514314894a82770f5c88840e38a7e236a060c13d111a04f4071813b0182236c03388b10ba2237c176821681c7038c438813d818204e409dc0c10042003c00b801d02761f6c3f984650636312c40f87ee82771fcc06087e30276038c78087de8277200c322831b18960a543d987ee818303041cb80e30cd621c409d88df027a0c0441a87f310ba039c056869b0ca217444588391208104f606080e310e20e5c09d8ac111bd04ee060888d01821fcc33588db05da0c6c09d8c4b118504ee34584a70c623c7c3dd8f631a9a20d2088cd810d6a1dca060c0c1072e038c33584690222171c09e813b0fbd04f62e3866b027a194482182d90e321fa43ff89832002176a09ec5c70cd604ec3f487ff10061a2c09e411189ca13a426f84d705fe1ffc43d842711e6044441f42ff85fe0d1c3ef842710050d1e1a38427108a228417485ca884f194438b434790fe194421387730ccd0bfe17f85cb02220bb441542ff8d161fa409e85d30fad04f625083910f9a10d43578773085e12fa088c0ad0ba60bfc2ef813c81830e5c37980db0de61744335880302221fdc2e6866b0fee0f5c18d831f095e312c2f985f10fde14bc2c98e650fd60f443bf840901261bac0609120822318bc3f3846308d21f5c2e983470ea61dcc853811088d302a423446f381c608643ef46678bb621ea317c40320ad187e25591148ba31a6c25d831f0822046c500439781c621dc335831b0ff6235c62588c91cca1dcc31783970ba2217c17d883c8ba3171c91188ef0ba620f229fc629118514ee32284650d2a2fb2261c4c30a72))))) (q (q (q (ReplayFast.packedGroup 6 0xccc24d43ad80c202d41f885e506061784114829b0592089c0258e5503ea06ec1d68c150f8e03fc66b42c9820a0b2433387c6872f114c35e83f287070a8435a86848683456c16082b304fe017402f41c787062f9a030c30900c20ab471d40618612046c18580ed00c2012c05a84b9038e09cc1a08397236a46ec07d808d0eae126c1108449033a09fa1cbc11b01da12e4085812b05a2022c861805f04fe11244c591370f42182c552434186120acc71d42bf92be2e22148d15b021601748da4273838e03b48ad844301fe09fc02f8e9b056601720e3c11b01da1224099812d05a2022c397805f2262042a030c30b061202d425c826304d209ac08d8107053603f411082d5038612142448a5705a2018404580ae83870b54663811b22b61d5c02e9189015e0b440308a0c81e718ec33d404b816a012c2ff86090c0a03cc1c98351010212bc1e740f3816a012c30286090bfe09cc14881c30ab2153435a80f306060a7c7d141c3816a012c30485ff0c0a09cc14881c30442456c0b181c70a5e3adc16c80a507fa0d0c15f82d506060c248f384951cfa2c241a042bf816a012c30485ff0c0a09cc14881c30442456c0b183970252081407e808b058a0d4415f8090872f19ec1cb826305450ff611086050c1214bc16c84d50ab614141a0823b04720b5415f8263040a04a41cbca5d218e334c1258d1486830d0472b437596de0c8c5d0434194e6259c55c83410c6226d45b3806b05261ba405f434196e62e9c4de832300d63844123874a8523012c30483a90a0618ec31e84eb14d20c24148830a84e7456c25c840f229e2a442388b090de632ea0e3c1c7016a012c30286090bfe09cc2b2854f0ab618ec0794273816a012c30286090bfe070c110915b02c6071c75b82d504e6109c18087170c760a8c86082c594ce1da2139c1c7016a012c30286090bfe070c11082d50a5e0b6413941c7816a012c30483a90bfe3c1475b82d9014a0c0c18487e723ce125434b8e7d06a203b400d827f13020a140e3894312b619944ab427386160a441398b2f165626645968b15052e2bb2148c04b0bfe18243028f05016a15642a686b501e6414c33c80ed04fd09ce31d8273135a2e1c5c58b5d0526119c74c4273872e391212cc42706022ac454a8aaf125a268451641c7838e2b6c57a821715ed071e58c8b2b164e262459641c38752159c2a8855d0c7603cc181830923ce12548ab801b06a103ce1d4811f015e0d4400a839901e5047e00d808b011a0e342c880f390aa13b42ca830a8097089c02582d5044e012c0fb81f9045206cc0da8f0522b602d40798309060612e4091812b02661d7c537921707ba199c1a0849b07a21aec6b440f386120c0c05a849507de479a04fca63164e255c5c091fd15550176008801b003a020475f404b84e6012c05a805d013e2cfc079409f813e09cc0e182a50612012c05a84b90a3a1aec08f849a813f027c1398259045206a41138131095e081485d80f2823f08a40d981c3054a0c0c18480ed04e609640d481b5044e0224090811f00c208141ba8e8b23bd017613981c3054a089c05a84b91f6e03cc04080a1015e01740e3409f84e6070c15283030096096411481a9044e02d425c84d709b214041028081013e028409081310b0e03c40e3427383860a94181822903663c1433341c384b208a40da817f044e075478281c304e62f845f286c3177109ce0e185c7052203ce12c82290352089c1028501009606cc0da80b509720b1407983fd07e609cc0968ecc84e714042058aa9231a136c238810b09ce139453782731d210ff625c85571d9903ce0258259045206a41138205058a140405a84b9095e16c464d898b01e60c741a78061015e006c47a8f8d061103ce8b98227097203fc07984590a3e1ad43d742c58932046c36642918386171c02587630452089c05a84b9010202bc1a88015002e017405081210262126c09481c705821a7434f85610ac620742ba41c786060c2432e83690815070e0e182910606095c18482590ec608a40d481b502fe089c0ea8f05016a081428082c507e214740e38bb906ea0d842b6437588e61f1a0e3cdbd1f6e095c0e384c70992294c6c341c79f6e197412b81c7098a13fc27e837507fa1c2486a8d8686eb3edc1d4851d097201dc03e80af17823294654801500ba0dd42bb8e6f0c6627f20e3d0c50dfa1c3c0e3807d19550b166dc8c551b16329c03e83fd0e12435426284c9218a3be40e34291845206d41488bb918aa3edc1d4804b04b208a40d48227016a12e408d82c5040a02040988586858b046c28e85010afe179c34d9077093613b4257918c8523012c12c8229035206cc11380b50972070c10285010236148436c84af0b620b142f385d10d3641dc14846d9844e09640e182290352081405a81d502fe1d8c02580291e0a1f5c1aa87df1b72362c653807d00a20ff436c806c8fbf140485d47d78452089c0d981a9040a14040da840b2176046c25c82c507e6155e096875e8a4312e428e85210aae0b141f983bd08150b16600849b0582357a0e1c1290ec608a40408131009606cc05a81210fae3edc2c38bf904922f4a025c2590ec608a40d481b3036a05fc11381d51e0a02d425c84870922125424b839307c60e6c1f683ef015e001c025805d058a164c10281290d9a0a940e187d79c3a092468941c38af2) (q (ReplayFast.packedGroup 6 0x2fe05f814194fa14c4586411f929625ac05fcbb502b501ae02380b500c20f8c1f38fb709720b64052844308ae112432086b50fce197435c811b093604cc257812d095a047c168822d017e24cc4a5896b12b601ac142828d0f6a042c480891500e6087c6b440bf8282071c5648fd101ce1bd437b87290dce097c55680be838f177c0ad877f0e7a02fc556831482b7176c7328ba6823f0b64052872f02160a14035811f02832cac5a08a591692050454f411f80d6127408f414188ba10da094c45f1f61047e18a87330e7602dc7bf8fd109822b22035c94b12d625d47b785da808f0b64023806b0c821ad44bb89750d1612d43e78f7f0bb625aa035c06b008e0c2c18480b500c20f8c1f38fb7009612e47f380ed12d625dc491811f08b212142078c1d12ca173c73289710eea0ffc200806f0a96256c4a980d10b1d047e4b5811b016a12e421e847108da126c4a98965095e256c4b3842a80d70c2c18480b500c20f9c25c8493058203b452b82731419011e184811b061602d403083e307ce12e4023840f095a126c159806a812b09a41358a0c80d712b407680dd08da28341358290808f0c2c030804b016a0294023849d026612bc7f3806b012a102a035c11f080201aa08fcb4114b22d5c12c8b4880d7047c0358b7516ce297c12c8b6c80d701ac5d987b5097a289410f89be80d701ac5428a7d0bb60ce43b9406b87ee039403586e50ee602f46c08097136e087c50e411f857e2d6c5c08a6502b63602023c30b016a01841f38fb70096456c023814107fe1004303833d1fce03b403780d1025604a407e80fb01fe18ec655811f038e0afc5ad8a65135601ac1fb41c7838e0a4c71683a51c49071e4da89b70e1626a208fc5ed06120a9418584b9043e414408f8e631dfe071c22c8641043639041d28e3684370afc3218b86838f30445e181c71831047e0dd851500be007408f406f861602d403080ed00963f9c184860722b610041ff833d07c60f9c7db84b903860884828829b043601bc90f80af034e007431d8515023d086e08d821a83870c2c0768309023602d425c821f0eae45140e1810b043710f422183410935070e18580ed0612098c135810703850506184822705aa0c2c030804b1fce025420580db198e2ecc5cf8b6d1762034422f868b1b350256114829b044e02d41f38fb70096456c8b98073242e11c41c48129067641e410281410759011e18580b500c20f9c7db804b012a10048b982291fce11c4039921714b22d5c5a48389008e0a2a04ac30b00c2012c05a80951fce102c10d8b48812b0ffc7f38b41163e2cac539842b1691018605282d9016a456c0258061012a0c241858fe7058a0ccc4a7894713e22532199c0a505b202d48ad804b00c20254184830b1fce0b1409c8b4d06662a445398b4b167a129c8d9900a8667025403080a505b202d48ad804b06120c2c7f382c50c7604e4445811b0752037455c8b27162e331c11342c596ae252c52c8b4901b6177c05f806904b22d048a7846d1e9d0a2e5488b4104b339940adc0e50ee50256030804b22b602d425c80a5012a0fbc2f083f10d7a08a4262825907060b14199815b168e14e460987c714ae2a6c1458e2686670b1416c8b49129629642ef80bd01260ccc207914f0f8e036c181433388c62d04199875516560c8c21b8c0f0f8e2a7a12cc47308da09645a4894b14b22d047328773016e3de47d08ae506022a7a12cc2c502b62cf45a385390c5a18ec728415b8272469c4a44095816a0254220844313e60fca04ac04b098e01841d4915b016a0964162815b072e0fcc1a886bf0e2e0d3c00d808109123e341648337229e025409c8943128a40944a6409595c2251c52a8b4b1df63cec04a433787960cdc1994095a29e2c9c04a8b3c85932d244a58a5916aa2b942518b2282b7018402584c7016a096416283a91d6e456c25c84870922125424b839307360e641f687c70d9a1afc8a78755236a017c0578d470c82196c32b80150c76056c30584f10a1a088405d903903760a14164837508c62cac4a58a59086e2a7a1bac13912863f044a242c9964e2cf404b89c6858b2c6c58f81391281096612c89e880c3012c05a82c900c227a423882599e9e0e6c8da40618096018416484c71d6e456c05a82c508a61f9c32e86b9072e18fc08d839b0732453c3aa80af1a8e18ec12c815b844e08a416a815b08ce145212cc0b500c20b141cb839b015e00543f3804b0592456c229863f229e0e646a3805f236a1d5432b865d0cb60ea4052860b09e2143411081bb050a0b641868733016e182c2c984c704b20dd4726425985b2096404f8fd11ee225521bac30d0e763dfc216837522be18ac3188b9e858b012c03082c9098e0ea475b80b50d7e1c5c24a86971cfa0c0c53783f306a20d3c00d8f8d0992182c278850d0a12088416b829b0589132611382290536056c13f819d07ba1d7c31d812b0589131e35a87171fce0c0a262c47100e63d3a164c061059202d42f0822705aa38ea233d0c3231a0ff611c82d0875b08a4113804b040a1cbc0dd42c9816a01842f0822906060a6c1648e28866712bc34642c9816a12e48ad83ef00c21aec2f0822906060a6c53786bd22960ccc1f885e50592433411383ad0b260ff421e86670216064c095820487fb0ff424d81331c750ff60918e3a8667020409481210262) (ReplayFast.packedGroup 6 0x298a02ec1411691012e02583e312da18b4720844104be25aa025c3e30096019c02e85810cca39042208bb1161a0b7c4c6444188e61102332c59b161e044c32fc5bf14fd16065a585811691114e2e084531c8116062cd8e410ca2160478887c91c75196e0488edc8cb338846b18a6d0316436462b462d92d2166c4ab44538c5a2eb42298b828c5b18b450d859b14110f8e18483e28c87135478446418b1a1a8231fc1d5044d18b62ce85a316fd182e7cf84c6852f135456a425582aa0a5c12a45df88da0eb62c483ac8bb7176c2ce859f1659176e5a885a31651156e5fb8b3102f10ac6236855b1f1109f615882b704f90f8e1f18e328ba711b407681631f12196430c827c8ba31d6462b45cf969e166c59541738cbe05ca260d1d3098225ba2e4cdd5048635122dcc96d05fe265a166c0a701520b322d9c3031c6516c679983128b230b7c2e9458f8306294a18ac4ef0629047e0ec811e8b0f112c3d942c980520b22168c3a505a1071e22b81c68b07010c582448d891a16ca2bbc5dd0bb2178406084ec8aeb1374341456580622b9a2b1c18915fd157616a8a508ab718640b145579fbe24622a8c0a71e4d153e25c865f21f5108e18e831f0845070e0e189248a5b0b942e64445888a285c08645218e461cda28ac6011c7513f62f0880689b73dbc21644cd8df61cea255c40f0b9212ac1c6c38d0f7113262078f9f1d990fd61fa80c0898f3b2c2de44c5855e0ad413e44c185d60bb449044bd85d60c4a25ac5650d59129632a8a34872b127413f4331879a0f3c1988394893b116429489c2892714142b844898c622ec2242c5e11f3111be2dc90ce81d3004c07489f884b30c7c12c44679e9a429a21cc4dd0871117e310843e8873138c2f4428f851e10e2229c59f0219111650b859f174911063288f110b0109ce139907e887f0a7c7d2443d91a2233c01144379e524782211c3fb01811046592841112a9104e2e7899088232df45bc84a314c20ff6174859687ef315c6b1818f1c790fce6868d57048637fa19cc3391b5e28140eb8d58839f073c7018d53049638521f8c24f1ba5073e0e78d5d048a38c21f7c1db1ba2091c6fa43ed863a0c7c1f980c087cf418c0b04129894a04a21f1c3e322e2248417b896e87c745c449c43dd807643fc83d867e879700ec0cb8eb0876b31940ed8cf8875b2d4c2114399873235121a8c351075a077453b43ad98d6076463d411f80fa047c51d426b909609ac66d43a7874e0eb467682431b950eb6124823d19d50e9e69b8d0519990e666d381d7192d0e5e6fb81dd192d0e4e35b83930496093466d43939a22093c6ae4389845e383a1c2c5111d55088e1c282231a050e1611e823f19a906660cc8ec0870719443604375892a1aec1fd43618d360b4a1a8cd411b46075c649434f86261ccc39d83419ec63dfc1da433d85d60bee7da900a84832a3c49982db1275073e11e82411add04760e88f8b039e047424d42ef92361dec19e82ef05f624da19ec3a712550ce650281db03ba34ba19bc11305be1e94188430d85260c32199c6190e310c562f790ee85a313dc0178328859313d40c78e60858b15f410581c4858301f40c181d70d550ace255898a852311ac22c428d8a0e06a42b8428b88de0e1213bc519126909ce34b86991eea425a138c35f10b509ae6ae823f1aa509a64fa902a82e705cc140425fa336242a11cc46b0471096618e80c102b617841fd4239847218d433e41c7888a071c7e742398a0a140c211422b86be2182111c2491a95086e0058074838f140c342416388da427a022c04502c5070e17482dd127906ee20a8a88827b39a4804412d882610447eb411f9df243e207fc19721d103ce26681c4817f181c115406d809a01b204fc17f044500ae1ac802a812b06748724089887a10fa037cc891bb901ae284864680c3134426985e680bb29ec5858531168d012e53180bf164d011e75b80b5097201847db83e300960c2c181869b0e2e112432b8047011202bc24d808b02660ff2023c04b061601847db83030e2e195c320844908ae110c34d8047016a0f8c25c82d900ae046c02f849b093a04cc257812d02160a1402e84010b061984035806f027212fc7b7813c80df198404f8ab905fd01ae2c186610f56480404f8ab9128d01763308eb70452069411c80f2809701847db804b0d9a02d41f184b90236017402fc40f23010176023809500ba011c330863b1c8901760308fb700961b348f382d5025604cc03782268097011c05a806107c61224035822104521004076804b06020acc0e180fd01f6047a025c0b500c201ac11480ed07fe456c200914f0442124c24480470cc20f9c7db815b009612e418487e70f8e1a6434b8a5701fe452c0dd88550c6e14b402f827100ba07c41c541bb81da3adc2688ed5228d01ae75b806b034a064c0dd8443088a09fc1608ad08377018405a83e7092606ec3e38308837701ac0d281a7008e0acc076811e82b7005c00e80ae823f19841ee863b1c8a025633092110272259a035c0b500c20f9c025806b023e02540dd827504ee283208fc06b0096011c330829b08da03fc0dd82710c760e2a05fc9570a622bca035c105016a018407d80ed0206124c24483e70f8e0c241598290808f02d403083e71f6e012c16c804700d61afc38b830309263f9c3e3836108da047c05f82c9163d))) (q (q (ReplayFast.packedGroup 6 0xfc0208de303e6010c025c17f1d61010e62b8e410cde38f40f980412312028c6de80810af63314021804b1b1a082457c87871c6d012e0f98041014600440c9816109a205e2021c6f1032609dc6c6403f8092012c6f18d6318ae39046038c0b00b607540ec8dbd010a00fc0bf83f70306062c6c68e210a46068488587a102ee0994245403f9c82358c02d81d91b7a02140ea8ea91c8613e462b8029009e0d5471d9189007e010c68b8e3700a638f405e878b0aca1d0c02687b50651014e3048226809f39040428ea91c8615e427c8029028630146048e3b2312102c202803f008617b430483d51a2e38dc71e831902520d6428b87890f1615943b5876d0e86013c02985d5049e0cac325869304861174309405b9ac613e462b8c07181638ec02d834700da1bf4382858300861c3c3b686d50e6238f48c48dbd02d20d541b180bd1c8618043e68407198a0f8422a820d1b1a38cc293813102421e3c24d83750bcd05a62bd8e3b2006102c2028e450bda18041ea8e731c86128c3518517017a39c42a185d508c6083c331905c80b7358c62b8c07181605fc1fb8183031618246c68e21080e102c291837b0b0e0d2402d8458817b17bc869406d9c6e38ec62b84f902ae1c14398812908160d5439587030db600a471d8e650efe1bac2058355012601b405e41298bda18243008e3d1c860d64869405b84de46aa024c1691c6e01240ba805a8093378c0b48e37025201240fa8588825301246f18d631956315c17981291c750bce6b18c5703ae36f4861827581723312024c1691c6e016c024817586e638ea024ce411bc605a471b8cab00b605d428980490a7e315c1aa8c07181638ec1b88e3d09de223c66287cd1c8617bc0458dbd0ac636340c98ed08117077c04587a082eb378c6b181dd18ae0d5471d83711c7a0fdc05c8cc50f9a390c2f7909082d3378c0ba82f302d23904136c50d03ea2b720b4c17505e6016c1aa8cab02d238ec1bf8e3d15d20b443a3879509ee0c2c18a80791c861f3466241759bc632ac02d82f305fe39046b1817503ae36f471d8607237105d6655805b05e60bfc720805d1ac60d540258e3b0c0e0dac1bf837d080e38f48dc8dbd067a390c28b8357180e302c02b827502fe06340c28e211b1a3b540ba826d0a5109d62be8c071816055c37e87070e1e000c0e28d8d041e067476a90eb1c6609d429443579c8615f427f8143195600bc18c8cc507f63c1c24384970e2604dc3a2878301a20cac3138798867b1f3486c8cc51b1a061422a86fd02ad0c2e0178a7906510bfe6b1802f06aa05a416881dd0e921b8c04c807700f246d466242f39bc6016c17982ff0616181c8cb430b83ea0c2a17fc2f318ae32ac017805b06aa390427b83a505a21d1c3a4878d0dc60bfc0ea81db1b7a0f4c6c6830b067a38f40c485190172151466285ef202a390a19ec60903520892185c32114b60e1a17fc0b90132331403e8e3b1b7a1f3402383d303be390c7198d8d04262722179cc571956016c1aa8d6305fe390471d8607059a04a602e81291c7a0b2437e870f017233143e690c31c8636f4023857d1c66083c0e241298c0e14041798dbd0172101c66283e91e0a04a217fcd6318ae0e940ee846907ee060c6c6821181723c14662419183aa462a03dc51d00f5031e318810c80f706bc7f7405b9bc6084406382110bda01ec7208e3b0c1218042028e3d1c8615e402d8d63032238dc01e875480b7069c01d807500b6015c1fd8487092e03ec09b419199561efc08ac18d0206388203dccab042201ec72080c78c0e38ea03dc5ed1c7618243008e4300f60f54202407b8af238f428b84ef18ae012c6028c09032238dc7618d6307ee07741a390850b4e424437e87030e0a12841d18e0108c60d5c3b687310ee61ddc2ea85d70a863d8c322868b0a760e8421d8481018e01ec08a41918af2145c2778027074a0d6436b88a30e821d1c4bc876d0f2a1e342ea85a50a8a150432284a30322188c3d542cd83aa170202ec07d00f201746de4211881638ea0b4c3a51c760dcc71b41299c860b046c640ab98ae358c1fb81830a0220146c640a98102331202ed0c31989012e025805d1bc608440238cc50252029c0948211008e02ac0768f01198a046c6038c0b14c6295454080670152264453e8a6b0b8e1ad414f84731fce10fc7cc8533072a156473590528253084402380ab1e020b644ab8921128e25bc18987351e9625b4254833d1e3e117c4b540ab998a084418580ab014e17b45318067059a109c53e40ab84220c2c16c811b12ae02ac4a38169090a0c4c3528e6b12a21cd44b182ff0a9604a20b4c8ff1242301c605830b125e05a46c690f32356110c38b405d8096378c108804700ba3312108ce3304220f8c78084c123990f8e8eb90ed092a2b045a642119242251c26082e31e0224ba02ec22900ba029c531806714fa38ec35a856b0815017622989691242251c02e8e410c5a25b205ac295052626da02ec44103ca02d2025c05d0095050631082851f89017602e83e3181605041af91131fce29a46f1405d87c601741084495964e019c5a44211928e24e44ab8141124202ac16e85e11c66378c8f3896d008e125424c84a9204e39ac2dc40b5842236f2055c92112c202d40558cc488830b6418987392061097e86c8d8c82830bbc2d9405d80ba2ae45938af30a62) (ReplayFast.packedGroup 6 0x36f40258c5700920de41e6404b806e0e7c013804b0dbe3aca026c1df0b160f9a025c3550e8a0b4471b83711c75010e01b8de3006200fc6c68005195614742ff8e41073e07740168a3b0e061b8403d80991b7a01e474a8cc5006b0fa471d40058a3a17fc720839f0cde358c0208dbd0af60764021817f0cb2060c62b91bb198a015403f87810e2600140258e36800b00d400240438cde358c0208dbd03b213e428e85ff0086331422a86fd068e055c62b8e37036a012e1bc8492808701046de866f1ac617fc77e8e21008646ec62b4043a18a1bf43838051008e38cc103825b02d501062c58042807f00c428e8de30bfe00dc6038c0b033e43cc0bc801100ca018c2b7850700c23c0473d822501420812018cde3006e0e7c018803f04da315c0208e3d0096363403b8cab017233148618aa7005638dc1dc8e3a8097378c018803f03ea064c02740419bc600c438d803f8062378c01b8d63009600fc66290c3009900fe6b180411c7a00fc6c68185028600c47218de3006e0e7c02a82150e121d0c03b8cab00ba00b442b8e3b077238dc18c832d0d96034c07d8d16807f358c0258031006e01346b1803f0062378c8618cc503de32ac42b819d009f02fc71d40418096358c0188037008201366de81d700ee32aa025cd63006200dc1cf804b1c7a13d40268dbd009e36340c280771956020603d9081217d01de1e08e3a809f00c40278c57007e378c0ce81150de1013e01b839f05921c0c370874700f61b24027404d9ac6012c01f804d0061013e71b83c7195501366b18e3d09ea00dc1cf81ef0e3e32ac03b802d01321b7c3808e61022a0fda025cd63007e00c46f180370c0a010404f8dbd1c861bc40da819f18ae363455382c121ba32ac38483c70dfe055c71b40419bc600c43028d63007e16147c140058e8a050c18c832d000a034c0808d16807f00c47218de3006e0e7c0ea81fb03ca16dc6558dbd00ba15f403d86df0dba1c0438781c51e0e2a9c6628f051c7a13d485f817f045100c66f180371c8200c40ea803f008236f40ec917e8083075463e81d51c82301c6058d6303ba0274655403f806207547218e411bc600dc1cf804f007e36f40ed8cab008219bc71e84ef00b6012c026405b877638ea01fcc571c82378c01b839f07a6363402d8e3d09de0624026803f195602140408274810b0edc71d40819bc6301c605808a807f301c605803e80b7296c6f1404f9ac6390401881d91b7a077465581d5006e302c603803f1f16013c1e4403f810a00fa027c085077e1e82026cc57009e38da01fc3c50f4100c67218e410af2378c01b839f007e38f428b85ef062a1e443c9870f0eda1d14018804d18ae016c6c680811b7a2a9c78382c50bae331403e83d500ae02cc6554081834e274c0ef85110a26391471b8edb205a345a02dc03b034e301c60583d300b236f47838cc51daa01d487380ed08e214a2026c0311c8600dc1cf83150f2a1b843c987450f221c1c6f18c0718161b2471b804d1b1a06243b882151c762a9c1098cc5075e0edc0ef805b1c6501366f18037073e064c1e98eaf1b7a07cc655807d004e0262018ce43006e0e7c18a87950dc21e4c38087910e1e1c1c6f18d630592315c0188dbd1e0e331403d8cab009a36340c2800280f700b4776404d833a015c0599173228900c601b839f062a1e4c3808d630592315c3c887070bde15e40a7804d1b1a061451d8435042a055c6558031198a38dc0428d1700ae0c6c06b404d9ac60b2462b8de3006e0e7c0ce8f1321ce010c6559085031a0134710404383c640ca01fce41007e17446f1866f1956390c01b839f004e01ec0d481df1d8100fe7208e431bc600dc1cf8d630102315c0218cab005a00fc03dcdbd00fa026436e870f1e0e43e46628f05154d00fe6b180371bc6390c720808118ae010c655802d036a0e7c04a872f198a01e404c8e3b0dbe18248d88701147629b433c8101007e3912021c1b51ac613e42bc839f180e302c0518dbd00f6363428d80a9198a3c1c49a871514da1b5408485a91c7617b402191b10cea03aa054c057008638ea03dc07b1c75028e6038c0b03c6027604284af0f4102066b184f91c86020465580a3013a3632051cde30306431437e870721ba08541098cc5008e38ca04ec2111bc5020627c8e431bc600dc0408dbd013a363455380510306146c5ac816e813b00a427c839f1e0a067c6628f070e261c5438087450daa0d1c2d5818b1c7638841dd8e37065a0ca431883550ae63912040c4f91bc600dc6038c0b03c602046c68183218a1bc437e81b30e0e388410a816d198a38ec7198f8b22820efc1614081810a378c0f18037033e1bc40e69105031638841338265013901261bf804880f701640d1804280db3a0c2f4405b85864502027c8170d92470405e40498bfa01ea01bc049009e00da029c67501f21162027ce3b1bc6181c8c9403f849e345a01bc049007e378c8db8d6300b6358c71d817f006e301c60580531c7a06340c28e211b1a03e402c804e80b7390471d8037231236f40ec84f90af6014c71e805b06aa0dcc71b833d02ae390c38287310179016e0298e3d006e46246de840b0c02390c28b805b228a01d46628059126a363202dc037231236f40ce821f1b1a028c49a80a880a718245a2404f80ea0dac1be8b00809b09940808848808700dc87e403f8092)) (q (ReplayFast.packedGroup 6 0xa1c08690a70efe1cf418882e31209031e23284371665021e09b80871e02089c0638225041a278c09b80db141610b43b980b70379089e106813904490836063891504da241a0decfa1041904de0638225026e242413d8914826f031c112828d021a02ec2c88224818f02ec0638087044a04dc483828704b6441c10841378176031c0438225044e096c108845d026e3d0c4eb4137844a021c06380bb04b6084473287751e96117424f86510d3612c409b84af021a18c47a186a713be277427e89e0826f021c11280c704b6084412f80870236089406380bb04b6084422e849f026e06f4155c2d90a49096e25d840f095a312c06e82ab02361a6c12d42ab81ba2a4423984ad075a1e6c4244227844a089c1088a91021a188414ec4a31585089e16f85a10449031e05d8087018e0844256846b075a0434155829d01ba1a941138dd71a72092467742ab844a1bc4149821e818f0894732877f0e7a031c324829f01da11cc1128e650efe1cf404386a5120a089c2d089a517d60b646f0890902e619ac9118e952345031e1128e650efe1cf404380c7050a0a4c37886a508e603b4113831317d60b6416f82e90f8e05cc4e2922323463a541f28de0818f441c11240878242089448c82ab0eea1dfc3a8854b1e961cf41598a0f094204e451280bb010e084422e82c105860c8c50380c70f3203447a189e7242e1922161c22508ba048420e841b049a3c6470b829f13cd0b06112821108ba048450784a106420cec20e841b1fe6093414f8f1913cd021e11284a1024212b46258a9101ba0c84310810d242a27bc354811b08f6021a159c2ab0ee602dc148c121044a036c14842ab82420894732842d1b0208445078afb140d0a464f78efb13a90a3609c89ea84eb12b43db8eba84df3f84483426d844a3eb40864121824209b4108822515221884086868b04ea03e43e184631efe24342168afb121d048608680bb044a128c136821105da0484137427b9312043213bc109062109d611284a304da0844137c761152109b61128a190219099e48384611229097e06880c70f31096e57e813684b30a1c7e342298b6216fa112c0bb122608944e7810d0b7e0c4c23c847f0e6a3d2c35486210c622a441084225922602ec17489ce813f0be404f902e843f133418b421b89460cda108ca150422244210ac0db085a1042108c2110175084e143852c8423043425183fd139908363a689d0840b0d9c1bb845883eb07ac81941f397d22f7a0f7d1011789037e23680de83c73edc3e541dd83b6369a06fc0df0e9d07463198594839b029c887415b82b6108a0c9c19318b907169088489173d050e0db814322c1070632d81d2836308dc3cd861b0d0106a62aa8b1c834f45948ba418b9ad638ac0c58c5e8343185422c406380c60d120c9cd910312394a0bbc7971d6a042c009821a82eb110c32b909e82df103c159403988da00e2029c18300a501b6327806c82db0a7c252403f8c9e00fa0b4c81b066103a620a80e882c31a7c165415780d62b620a1c6530ae904c622b8a6f0d810456176811482130bb40844129872e3512090c7bb06821f0a03dc2e100f5046664281dd1a65045618981098e661f0405b8f6308f211dc88e4105923204e4512410199f237a420c8df481f704bc1a840f98946119a07ac40f08d6127206bc11301ad03862168e85085a1dd43a880e081cb2a4458140d785ea0702069ccb51982090c65b40cb83621a1205ecc97017a37da05fcc5b184e0e9463040bd874a37aa01cc0fb007102ce7928f36812b171404a40ab8b3a168c4ac40a9977a075c5ec40a38d120b4a021c3530085027e34a82aa812b025486d8aa280f70be403d409d881e182a04ac27b05ce24aa045c59d06261be4042c4791f2d01fe0ea82d680f70bdc48f407981ca1ccc25e403789761aec01b4077819608d2036c46b0c6619f2034c31d063e0fd2031c00b0469018612c89b080bb14244bd405b8a4e1d6a02bc1d503a1014e0ec805280ab0d642a486c880a7115437e8346809f00ec8c140318ce219dc7ab8030809b057c75884d320c5012e13183048093103c1484043820a03d422c403f8c663c7201bc2c3023100d614e904e806301d423980ea80071c3c00140059bc600c4002803503ea17ec2868ee2806b00c46f180050bf600dc6038c0b1ac600d40bf8659007e315c86c8d8d030a38f4280844712fa35441c08052807f358c2bf85fb00d2060c1fb80ab1b1a1474782806c806b358c71d80050062378c01b839f180e302c1dc83c1077a38dc65580351b7a075c03d908102ad00d62bf85fb03ca1e1408e869b00c216f2002c03f1bc600c40028c571c76069c01a40418af6076c49a40358c0208a2002ce3b000a38f401b8de30062390401a8cab04ea3edc018403f800a38f40188de31ac600fc1fb818504bd00fe01b8de3006239040028e3d006a32ac01681dd073e28ec38186e1013201e46628fb71c7500d601a8d6303e600fc63e8c56807f00d46b181f3007e363471d80411b7a0e7c1dd8e37005608247db8cc4807f064c28a8224806b01046de81d9007e315c86c8d8d030a43646c68519008236f40ec857b126a331402b8035016500fe1cf82c90e061d1c364805b1c6d00160028de3006205fc2ff8228800b00dc6f18031007e36340028cab0a3a17fc72080431ac6141c0d4828d009a) (ReplayFast.packedGroup 6 0x1492010c1370236053c0a8883700420d84180810f1261008641b82e900d2239c0108276826f1fd403481210faa139c0a7814d09c2136409b85e7154e0b5404385bd0b3a371c6ca820b1cb504de08d84a3029e007c006801b02a20054060836105aa0b6418080870a4a1f6c2ce845d050e04dc8af413f8946007c006801b002a0c447b887350f4a10f47a5847f07f104de87187ec804313ac0a584d902a20a140104121820a01a443c87fd11c613ac27384e109b220fc08d814f02a2104c47883610602084c430411186be20ea082c0690296054408280e3021b086c142829d0c42299c095838a81c70b7c034813911d2038c1154105820a05340a8810d05b20b6c3ec865d01da0a0a086c7f500d21ff40a58151021a47143fc81cf086618ac14c87d905361f42086c2a5003e003400d8151002a0d7c3ed822f0606383a082c2a500d2007c006801b02a20054082810d0ffa20040d387f906be1f6c1838388821b01a40898252820b0b7c170880081f30a5443a835f050e211a071c0e704b102961af886280d3029444587f100d2053c0a880e310de046c34d82d3060220cc8fd885a81c7236416f821711aa3d4413840c18d3641da052c88b11ba02941758832814b222c46e80a511b20bec13888d4814b300c46c4069850e01a442d4075830e0f5a034c29506be2352010c1cf04d6037431e401d8e661cec05b8f7f157604fa00bc2d5010d003e259807501820c7c0718105001e226444a8889110618a42158881002e1cfc58485c702b5005e007889900ea22544448629020a220c27484d70c6e13942dd8f9d1121003e119810501820c6c18f831d0222003c46688b5002e0fec03490270c020874456401780ea038c00788cd022239943ba854b020a22d409080a50f5a29c407180f90b5a0e9409b400f8222043408280e3001e104431484650182429c06387730eea214c7b18f4b037a3a4c45b834b10d1003e08880e3021a1194090807501820c7c0be8b09097e1dcc7b181bd001e29c4071812108ca12fc3bb876f0eea3d2c90a91e1002e10ac436922310b1005e433922310a1003e071800f0042007400b843d090610ac45741bd85d6402a0bec111021a038c06085c70bc2056c2b4848282b70414071807509d2135c31b80c10636393c72b8569080239d2088c11109ca137c0ad85e70b8e0414071810d02721fdc23290a70efe1de439e879f134a0a3c80388691e02214a088c15b0b8e038c0868465020a239445a90af0ef21e7c7d985f3239220442978d0f1159043608280e300ea232447588b308ba043447090af0ef21e7c80385c702b5043607180751192117408288b311d6030418f90a70ee63d8c0868b09115229c4215410d80ea03042e385e111de1a2c17586b2820b030408283ff0fd601d453880f8820b139426b81050b7a164c1cf80e300ea12bc050810d022205f446488eb0f461f0c353417d89d201d426b863709be15b472c8cb301c6048423284c3097e05fc3ba854b1e9605f447288c5114e3a4c20f83ab10e505f618d8e4f09e6075429c830b08d201f46b78dfb03be3722090c49f09462332082c07514e201d427484d70c6e041454940e380ea13a426b863711ae236c071812102fa234c0de81051cba167404341bd80ea05f446b80e309d2135c31b8dfb0242139426f85bd03f607940fc810d0f5e353c72c417d824212bc03a88d701c6030418d80f90511048603a88c311ae038c27484d70c6e22c409080c10636393c1918e570802229207cc07509d2135c31b80f91bf504de03a84e909ae18dc72e4121916201d446b80e311b613a426b863709ca234c2dd8f9c822301d4538410581420412086c0c106360c7c25780a120d90416257881a81f3181c2fd83ec80eb0c6c62584d709d218f407c8473018212e4889831b001e008400e84df002e05f41d4840d096a1a3c03a40f989ae13a418d8c4b0c7a44d407b8fce815f34d46a18247199901d63ce8017001e01d4060831f063a007405783fb0b8e18042fe8c2d101220343e988130222202a05dc0bb123a29341768a3c817702ec17490f0817724fc1758936810f02ec112813701f2084473287770ede04340de810d0242089408280871e020b5a0dec22513c604e4133410d844a03e4108849f040a04dc086822504de1492086c473044a03e4108810d0f4e1a2484780d1010e0b5c08d8e650efe1cf424f8205024203b432a829f0266042c0de82810796089c18b829304921bc490b819d0aae2f6c5ec922308b20fac23a4227844a03e4108849f040a14920dec2ab044903e6548862101ba12b42078205026e021c0908225021a0b5c85380f902361dcc3bf86890e7a089c15881bd052a04e418882d905a6246425d855c844f089c54e8ac0844f02dc62584ad0242279c076829f0caa037c48c89d90522284c8bd8754840b04dc0438121044a116c22e846508c6084420780dd1896043416b84a3037a089c4f38a0701da0a7c32a921702161bc4102837305262ff2113c11b18960c6c04380dd044a12ec34d865100be2b0418082ad102a276c48380cf069a0cd4011839b0962277a0dec08705ae046c06e84ad081e04841588a2513c612ec180855d06c104de1128287026e10c422e846304222a443108225021a128c0de820d85ca3ce20dec225121a2bec487890505c6136a09bc2251e86)))) (q (q (ReplayFast.packedGroup 6 0x2b2c56489a11465029e04580a702722b4a053c139014e28da010c02101ca292c17480b3816616fa09ec0dd02c500860728139027a022c00680a7039a037451480211491073607280a7039a04e403f813d011628a4076865d0536292452184730d4a09d48478a470b26166c0688a3f0216485c05084af1d020c9a0e6c1cd01ca029c4c741cd8526087c072413d81ca04f458980a7149904f608a80e4821f1ccc39a80b71ec63d2c7ae813c81cb2c3c8e18a4501ca11e42df40e581ca08a2073cecb0a1607ca045c213050e039c1728fc70116005c14380e705ca2c3c3de8479041a0396310863101c9022e109808a816711e42cb408b821e0894130829101ce0b94045807909fa02cc0e68fd0821f0a44601810f1501048623581211d75098614889cb04c2300c5d942618522272c14380e705ca09848ec8b8084c30b940738291011601e4112807f0236272c2578261172a221c53e4291821e29fa147c473051b04ac085412d825a0c22144caef07a105a62018168829f18845488966825b197425d80ed001a1a94239829f029e25fc2ec843f1ed204b40bb839480b703b479082830536016a13dccbd0172323a06bc50d01ad05866f28d7d040e368a08ec161023904066d28df503b6325200dc01b020109de67e8dd5048e37ea13ace650c62319a053c2e9014e007418941d59dca1e5c21f40a583aa0a5a043c0a5010d016e0ea805a809b0754026427383aa190a138c1d50bbd09be0ea84c684db075438f426783aa111212fc1d5070904760ea811c833307540cc425b83aa0f720adc15b010d09660ea8ec082af07540ab423383aa3c3a115c1d515f9089e0ea8ed2844b07544c3422183aa3e2a10ec1d520f5086e0ea9016843346fc043421583aa341a108c1d5216d082e0ea907c8393072404341ff83fe021a0acc159010d07e60fc808683e307c404342018402021a0fec1fd010d07ae0f5808683ef07dc04340a18142021a0f3c1e7010d07860f080868397072c043409b8136021a0afc1d502bd08160ea8220840716bc04341fb8b6e021a0f9c1d50b850796101808681d716d404340d783aa16f203ccb4700f224c4143896901ce456453d407981ae2c2c03c8f01175d035e5a38a7b0a6225a203cc005168e01e404382d516160b3c4b44079968e29ec06b8baf00f225a206bcb4701ae29ec7808931021e25a206bcb0b168e29ec4d28b0b175a29ec399872d01ae25a2010c473053e03b408586510976103c2568a9101be00840758635043204342a7811102dd077e253863105da1a2c31241bd9bda33d41278d3c80071c1c001409f8226027a078c65501e20a02007c00f04e9069e00790b0831b003c1c6418b801e12aa0c3c00f1f3505f6007827282b7003c2784151801e231a0a7c00f1641052e0078ace8283003c58b40f1801e03c209fc00f0ac104de00789fc8243003c3db4119801e3eaa088c00f1f1904360078e888213003c2764023801e008a06cc00f001a18ec21080d8820b1bbc19281d9023103be0c580ef031a063c62640ef9fb63572055c07b23ca253a04ec26b0c663a9488c83b3095a003404e82d50f363ad432a80ef0d0a02ac08284c88157003c207846f0a3e123c055409d810e17041e3809c820b2ffc5ef824917ad03e65ff8bdf04963082071cd451bbe092c6fd40c182560e4a04ecf9f013a16f42c281f28157017c64d81f917e102960078b3909e1007e055801e803702946d2801b0832338a052c1db0bc5028e0518d99047e338a051c3b503b608fc643406989c6467c88c863c80930ed4673402188d6446421283670091007e4b9859f12b9006e6cf8c82802b35f46f4802b1be1003600687e1001a01a400a8893112e0e3c2518a4f1051005600687e1027201a2006c105018201a400f800d003600540518021014a2004601898505d604443ed40a580d203040a581510f8a10bc052868b1ea604847ad40a58042028c4004021814601a406084a3014a008434889890f4e052c0a887f90fda11ac75d814104d5008603480210182028c05284bb0946139c00f800d003600543ee811b0d3603e418087db050e3eb42928f710ff2118c3f684fd0fca017c57d839c814b0b6407c87dd05ba1f52051c0c100d213ac0a584d902a20434071863d07160a1405180a505b20ba441280f9829e054408d8360814b3dc4188886b0e763dfc10a40a38296054405181090149028e0a7815105b20bb4467887d0f4e046c05140e380d203e416c82ed05d20b94071886302720d7c47640e382a2052c03480c1021a038c560882481c705440a580690182043409c80e310e903e60a8814b00d2030408684a3042e042405280e301f221d4188846b0e6a1e9475d8f4b08fe3cba084c1091eaa0c44090c621050a0e2a052c217027e23b414380a481c712ec08d869b00be12b4010806909d6139c00d816309fa036c1ce40c180d213ac0718879020a1ff409080c1095a058c11582870b99048608d814f02a20b64176836111e1038e07187fc818301a4275814b09b2054431e88cb01820e2a082c12b09d6052c26c8151020a037431e906a820b052c0a8884881830a147b8402180d20484082802101f2087a010c069024204dc01080c102b60ba4176884282b7053404382d500090536251814c8183046c251814f02a203041b082d505b2021c0a6c08b0862) (q (ReplayFast.packedGroup 6 0x47a025ce0f1a3208fc7114013802e07e402e801301d600340be80aa808711cc33e4013808601740758203001a0ab40dd806109760464043871904c6213430c861d00ee004c02582a309fa11cc1ed404b808607fc15685f5009607e4317408780860ab42fa808700860ab402581ff03f202d2043c05d0086021c548406180860ab4184404b8086018404680df055a012a06fc1f900c2379c00b807a815701ec6f3408d83fe0174021800d011a056c30c80c0811b018402e804301d607fc26e854d0c72005c8d682370726098c03d808480c301742fb804301d6080c0ff800d023201840be808d0d7e429430e91ad0e320e4a046c1190e2d019600b8302808704ac0fc81ff015601ac02e80430c06023431d855321461854075835d0bf209ac032846d01ee0a6c3438283002e0c22032c2a308da295c07b862f00ca4272046c05d03fe005c046404380ba07fc00b8043011b023405dc30305de484a046c12d02d9010e0ff805d0aa602ac31d80eb06ba048c02f90a30c2a2064035820103f2003462580cf01be0cd41a68023011a0e6c02180ba81bf0174055863b189607ec10081f9229e27ec8ad80bb84f63172055c1ff03f202ba03dc0bb015601ec16e8001124d02be05780df19d6091467d40df84860fc202ec12b03fe01740fc809c80bb04ac0ff81f900ba429406f405d83fe01740958017053e0382071c53d181903860dd80a70f3608dc30e918d095e262c21c8807060a0bbc04240df9a8a33f41278dfa81ab06ec5fa8bdd048a307a05bc53d0612303205ac1b70302016202ec0b503fe04ac02e826a816b07fc05a81ff03f218ec07140b5895a04ac1c9826b231e3b22017c02f14f23b6a059c4b90cd902b61de83b0814f0adc796408781d6003417e86191d9211ac043409d8b9233f203ac12b00b5016602c80750002268c4ce8821132901d648188fd104223e202dc0751aa6016c70a408b812a0c1c7248d65048a383a02ec39300ba0bf4235809c810b39246b2824f1a31016e1278d0880b323fc000899e8063255c0008b26803f36ac1218ce8801f176c00f80018002003c08982df04a500761818150801f003c000808b0a6228ca007c01d001e008414f80ed0caa11cc00082a5061212ec018827f00b2016c47d839502f23a34268864680b700840768655053e09fc0d190c880630004116811305be0c4c399872d05521a4432f401d801e008414f80ed0caa11cc00082df054a05b414081bb00b2007424e855b17f63adc14988f7179d0076076800f053e1954140802100020a940b6847305be05cc00e4021853e03b4147401d81fe06740d18d3b1bb23a34124879719e1003e00082df001e085c14a81130aa229fa007ca7d0a62000600e8031014e02d400e8031004201e4053811b002e003c00089b702aa02145d9830100b629f411682e9061a14841284085806200740008bb100f20bb4345810f061d01e63108a9103890006053801d000226e44d089928003008400b8155003a00c418b87370ede1cd47a58721025604cc0458079082e2a440b186210c22094433482550e4a052406285370a6a45641188a7f0e3a1b4435386ed0b32035400084ce80f3008400b8155003a00c400783170e6e1dbc39a8f4b0e4204bc0998067023603b4006863b038a1654128875d24321c94588822d00f2456453f82170d4e0b642c9805b010a2e145b88c21183e041c3d8816880b7488c32e805b06c1029e010800f05363c04042c021002e00c400e80a70c760714042829517622ecc5cf82ed03be392411f82ad1c29029e099812b04e20ac413540858c76071471840318042003c7808021002e003c076829f0caa036c2628473087e3f9c28181990c8e021405380d10492042c1358bdf0266068c55080df0061029e007829f0042007400b80ed0caa036c7f380a7033e474c10a82ad1bcd029e00e8021001e0a7c00b80ed0caa036c7f381990166029c03c843f08e626ec4dc859d03be26cc06e809d1a41029e21f8fe70a06191c14f80ed0caa036c2f8827d001a14cc7b489bb1372269c34587651366037462584ad03a2037c5eb818d2005021614f8d5d1b6207646ef8e2d016e18fa00ec021002e003c0768115014e11cc32a829f010a1314780801d016e04ac097810b14820ce406d8293033a02b44e040db913a09fa05bc6051fcd02b600b80db015a02ce1499098815b03844d7401d8042029c00e800e814f00840078115002e3c0406d8139057e03845db4085802e18fc00ecfe7053e195400b80ed042a2fc41568aa101b604cc1408c4b01ea037c823400f8116003c565801d159a4774345808b010a043c18940858c4218c45488abe803b0084045800f1596005c053869b003a13f451991d700f2167418980850b7d007600791d70042029c213808b001e2adc51985c7015a0c4c89e873308fa02dc3a991870a55003e010811b002e029c239808b001a039425d869b0166048449884270d4a13f41c185dd05b20ab40a582270256003c135828506223dc400e8a31015a2ad2090c0b3014e039432880210d36005c045800d0b3a053413a82d905d21b1c2e3813b145e12ec08d85e51462037425681208167022c51c87a90165039604580e5022a2b5a072c08b1ff2128c010808b0236005c006814d12620d3c07085cb0a4a2acc55e845d02822b12053c08b014e) (ReplayFast.packedGroup 6 0x36a004c01b002a001c3cd8017040a3bdc0059183056a04bc1cc400780360114288801502be005c00d8015008a008c33c8673053e11cc8c180070a22057c009804f1f5e27b476880691896038432384dd0c2e05ec07b812302660164004860d0c1e486c05985ea8013057400480071da2064c2af898b01621f2a022c045002e008c07e829f0175010e0a38c330086090c0c28d1e808b008c07e8015040a0272021cc330486337c0c78c288073005c04a83071bcd008e0118473029200848648039003a005412c8045002e0c1c02540398046006c23981492192140c0108015001a054400e825900c9008e00d8015009e0076095826a8037005400e80170046057401c8211011a02bc00d820501fe078c30740238256016c00e8017002a0ad409782050731007621f807f003a018411b861d037601dc26a84dd09c6193c11a80190086008c0538013002a11cc25d80cd0d7e11642b880a906920db41b480a102660122030c12b00b6007601c80fd003900e62398fa30cfe1d640a4401d887e00540318473001a018433e8507003a00e2030c43f002a018c3288039812a0c1c7248e0f048e3462011c43f060e025404581d50109005623982a10256005433f8fcf021606bc1c94015825605341508473001a00547ea8149038e14cc0078017004604440984023854204ac00a8473029214cc007801700423f5482a8126802b01cc00a844f097214cc2048c16802b008c075812b13ee0034038810d00e611cc0a680150196193c2248133025e003403f80390aba226c082401580460054299800e802b04ac150864f004603ac4fb800d00e20434039814d00fe00e444d8015074d00e60c5914e804711cc00b80230eb204ec7f38651060e049a011c073054204ac01c80610046113c25c853308123472030c2a1025618641354039802e0a84239812b036a032c7f386510f360182011c013025627dc0068071021a053415084730072033c011809b03ca072c084813f0c6a3f9c0a14039802e004c09589f7001a01c40868073029a11cc11b823b025e04cc32a8fe71542079401c80e9027e16340b74127854204ac025c47303620bbc02540a38376028a08eced11f5e460c070800723290456104811e822700040e14101889611442ae40e78786039a06fc4a3000224ec1ad8f7708ba118c3e180df12a63dfc57d842d12b5031e232835b018e24a2056c621152202b207dcb4115be10cc54c40df92ca00045a040d78256035a050c127026a026c05040cd802e004c11b823509c6187430d80190d7e074c2ff80cc81af0e4c13585031d91018604a830700c102860508766819b04bc0f240ad829e000453940a98a0a3b9a04bc4e30032074a041c0cd03a501be0418e9f03c901261e6828b089a0d248414033895e04b2007c00f015218fc015c12f0251006e00780a90c7e01fc0ad80fa802b03ec15a807e801f18fc054812f025601540998aef0852005400d8115001d006e03f863f015204bc095805502662bbc2148015056a37d467c82471ba1005603f8aef00aa054c080802b0036012401983ef049a0ab46ee808d015a311c0b080af0029006e5778d9f00aa01fc080801b03b61df46718741048e09343838d9900de0ab404680ad1b3a30e46b8809704b2044c6d0825702e1025e0468c3915de367c27d817f035a368406f8171012e0b8c8a9402b80aa0404577801b192631ec6328c8d04ce091c1268c8700de0ab404680ad1916308c63a820700563244057c1ad04b102b61328195022502a631f807f0152046c09980d717e22fbc76540a9859a18fc03f811b025e04ac0998155023a059405480af057202b40de41658c7e01fc08d812f026605540adc12b056a02ba08ec07f023a0ad42a94155859a055428480ab04de161408e415781ca02aa04bc3590a32025c2a340339a6236dc6e280330256339a019caef1b7e09341238daf1b52023461e815704b2044c6e0825704ca00cc6ba87410a32062438390d482af06946d141558922191c0358f30815302a45f34087855e0ad4043414d88e60a840d440a38146126a0a5cb39021104e64a68b5502722d2a0a4c4570519051e6b58d29031230ba021c00d030e010a04bc78b0e86025c3644141828209044a582f1153d051626a91788283090457240cb836a032a09dc7590d5e1a12096c0a107a104860a28147029235ca08ecbe317b6075c5df411997ba2f7c24d41158442043c144411395e2057c0058ef2821f09b400481e881ff0964108860c8103075c04040f184f203c2034c4d300d103d6328817481d7023412d40e582ae004a051c61d014502d61a881e48157086c00940a58466004a051c2c70c810156105821d044e2bbc01d80a301ca03d472f80550cc205fc67c80ab014a17b42b3839f01d50156105822715de028c07280f513ca397c05a823f01fe19840bf8dd11b9a02ac05285ed0ace0e7c02a8dce81ff03d44f2821d0076310207ac16501c903ae67b8c2b00aa33ca072caef189618ea051c0a300af087400480568147164c05a825f0416028c105861915de038672f911922d1037e3b8870d0e6214642798359005646a42a24015812e005202bcaef041614440348056816b377c577822704160a8408391170c7502ae05582cd04e6187c44d40aba33e086a046c1ab15d5021e15d811c80c3088c1f9405d840e))) (q (q (ReplayFast.packedGroup 6 0x5c00481f7000e0114009816700220064909804701a6007c00781150721007e00180b9185d00660098003000200646998c2f1ada354c1038051054e09743584019801e01741c84011800e154c005800302fe0044021400f8002007a003c017001207dc009800b001e000c00083330f36099400c8d3318e630bc6b68d651a52009c00382070a1e2a341d28d668033002c007879b04ca0ccc00b800903ee004c0018001003230fc6138c6118b230dc003802d040e143c05f8a8c80330004005800f0f3609946928eb50186095c1998017001207dc00980191aee365463c84f9000e140c2878d931b1e063c1d28080803300a400b81f70026000402881830032371c6588e4700fa081c0b587090e2203cc365401983060144014801703ee002c00784f9068e163c38184cb0a321b4c07180190366004200cc0011b8601f46574009825e0022005c00f00fe002c13583930c3200aa005c00b03e2006400a800b004600bc2838007800e3b22017c1f11bf5008e0f88dfb001e008c4f29191166e1e6a011c1f1003333f411f8dd4801700547188017001607c46ef400b825e328c0098e2d000631340008db1001e09ac6ae879b1d6a13e400c800b001202e468e8cc3008e388c01180ef0102047c1cf820f0f9a38ba011c0d71e0a03c200ecc971bee379c03e820721f1006e0b88df2801b066c132800c802f01fc007c12b002e046c0008007001e18ec20784ad189604f413882b10c2e154c11580e70209003e00380ad002e00046e4812f001e32cc0ed8dfb1cba181c72b4003825e000c00d8a41192d006e001810319462f140008c730496092411e8cb318d232740648eb50036041400b401b81ca142400d8156801300041cc80088007040c001801d00461864095802b8266001c0b1863a8047040c00180c08037429401f82fc801b001c151400980260792001c01b00fa000c768803b2306024c52080090256008c0818ddf001a0e946fd802f19f9008e0498a410076002409580032306004c72e8d21049a040c6ef401b800200ec00191831b922904095810319d209346ef4003948200046d38a410126065c0bf803b0012004c3ac80231be635fc6fb85190af6006c2778041005632fc2d48791000600c46fc400983220022011c5ed032e29046bf87591be6146403e817f002637dc01184ef008232fc6f783e9211610241cf835506e60c2c6f5403180262cec7db813300e60f3c3aa402b873e42f46f7401b9bd6076c2bd84f71d790036727824d1a3500260008df703ba325a000c009002e00040068015800e02b2006c00903c237ea000c00d002a000400d802b000e18ec25684a301ba174c142864c80030034000801b0012078449c892105ba379a015c00d0002006c015892f12720b6c1178e0f21421e6c00481e7010a3b94045402b802a00340008007015a031c00380de802b003400d800903c2044c6f3400d800e04e4003802b002a006c251800d15ca2a2c232862b08ce1a247be91e2801b00dc01884ad081e001c0158015001a002400981e1007a2a7c6f780331656173c1348c1b08b6118c58f8a91189604f40768363034100ce00480130092024401940498d22128c1978b1f1c021dd47a583f8807b26240154037800e00ac0068b4f16a226245714031800e00240f0863b14e637ea015c009002a2a6c570801b03c206fc00380791692251c033809f00622d34257865d0d821a5c09e863b1bf5005600a8b4b15c2001c5a48727128d005612b80150012079c003803d01f62d0a00ac257003600240f38417000e18ec5398e49002a050485083d901a2016a00dc0070012079c015863b006e04ac00d8392806f00ac31d800903ce0124095805b046a025c38c402b861204ac0154023804637ca015c007081e12b404880370d9a1a5c0b1400d80560024009804b081e078425d84ad03ce001c006806f0d2e04ac25b402b809a045c092802a809b00240f38309000e012c20784ad016e01ec6b2809100be01548cc8e0f048a3922006c00903ce07ac0f0800d1cf608641ef8303034d012e003863b009e04cc026800903ce035402580f900a901360478082809700240f380d50122013402a848f0095015604880a30382126c34b81c8809b3b948d682630c3a0132027c00903ce001c31d8074809b038c24d402b8012079c184807b010a3ad49094015860e025472440118cf218ec37985730546312c07683651dd1002601580090b0a01fc15a82bd002a029403580ab095e181c043826d021e004400380d90aa5012e6108119049e2f5a004c07f002a015c003807f05760af4110919f0c7607d4256805f03de0022015c04b17e200ac2c281ed014a01ac15e84af010d00ae02580550055012e00a807e807f003401f846b02950056095804b056a079c13b80151482088415e82bb02660404044810a80970ad403a4049839e0e4c15a8ee4808b3274639824318d100f625680dd056202ea01cc017095a00e401e80dd08da2a4407a814506ba486a01ec039002e0114181803c808b12b4328823900da004c00680b5037201142bb81371ff50116328801706061b1201ec1f1002e0bbc6f340239bee17bc6fc402197ea2f741218bd48037098c02d4015834a0132004c01717be2f742ae8104800f001c0048aa101da0a7c7f3865500360054239802118960de401e817722d6) (ReplayFast.packedGroup 3 0xc0138da7017a35fc0078eb28007000c624401183e2000c6248159005e144429f81ad02fe191c0f881fd000600040138bf11b4e37cc6bf807d0a321aac0208df9197e003c04c839f1bde0cfc1a1848d02460dbc01c849b006a0d72007c0011b4e004c36f86dd0d9e1c3c00d801d115608bc1998dd4801b005c00381f103fa325a004c0150016005c003802f032a0472003c0170026002c00a8003000200240fb80071b92318c6b78cb300b639740068d9700a6060c02e8ccb008e0212003c0090016001c0108553001e004400c8d288023003c00480070aa6008400580110033066c08386868023360c1218ce0801f)) (q (ReplayFast.packedGroup 1 0x7c40fe8013001e3b448c180e10006009430c80010242369c67e80bd1bd635fc6ea807d1d660c6402880c51d41003e01781f103fa004c00081ad0022) (ReplayFast.packedGroup 0 0x50256005c009800703e237dc0068009002a002c00b8007005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25253 : (runProg 6 (evenMask 217) (s25253,get4 s25253 0) p25253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h30 h40 h64 h76 h78 h80 h87 h90 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25253 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4250 u79 79),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1141,(R Z5472 u96 96),Z1141,Z1141⟩,⟨Z2081,(R Z6590 u30 30),Z2081,Z2081⟩,⟨Z2876,Z7695,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z221 65),(R Z4556 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1411,(R (R Z5580 u87 87) u112 112),Z1411,Z1411⟩,⟨(R u45 Z2312 45),(R Z6962 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u76 Z605 76),(R Z5205 u79 79),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1611,Z5737,Z1611,Z1611⟩,⟨(R u113 Z2549 113),(R Z7239 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3491⟩,⟨⟨Z991,Z5318,Z991,Z991⟩,⟨Z1883,(R Z5829 u112 112),Z1883,Z1883⟩,⟨(R u113 Z2712 113),Z7517,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4364 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1248 u72 72) u87 87) u96 96),(R Z5502 u112 112),(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R Z1248 u72 72) u87 87) u96 96)⟩,⟨Z2201,(R (R Z6712 u64 64) u128 128),Z2201,Z2201⟩,⟨Z2946,(R (R (R Z7740 u30 30) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z293 78),(R Z4588 u96 96),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u76 Z1459 76),(R (R Z5670 u96 96) u126 126),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u45 Z2331 45),Z6997,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R (R (R Z5230 u79 79) u87 87) u112 112),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1731,(R (R Z5759 u96 96) u126 126),Z1731,Z1731⟩,⟨(R u113 Z2604 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3564⟩,⟨⟨Z1024,(R Z5378 u96 96),Z1024,Z1024⟩,⟨Z1949,(R (R Z5855 u112 112) u126 126),Z1949,Z1949⟩,⟨Z2751,(R Z7573 u24 24),Z2751,Z2751⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4416 u87 87) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u26 Z1311 26),(R Z5535 u87 87),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2228 107),(R Z6818 u24 24),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2999,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z4672,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1505,Z5694,Z1505,Z1505⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z7127 u64 64) u128 128),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,(R Z3260 u128 128)⟩,⟨⟨Z750,(R (R Z5268 u79 79) u96 96),Z750,Z750⟩,⟨Z1781,(R Z5776 u96 96),Z1781,Z1781⟩,⟨Z2649,(R Z7430 u24 24),Z2649,Z2649⟩,Z3632⟩,⟨⟨Z1044,(R Z5417 u126 126),Z1044,Z1044⟩,⟨Z1985,(R Z6066 u30 30),Z1985,Z1985⟩,⟨(R Z2784 u126 126),Z7623,(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4506 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1385,(R Z5560 u87 87),Z1385,Z1385⟩,⟨(R u43 Z2245 43),(R (R Z6880 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3052⟩,⟨⟨(R u78 Z503 78),Z4712,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1576,(R (R Z5712 u96 96) u112 112),Z1576,Z1576⟩,⟨(R u113 Z2514 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3378⟩,⟨⟨Z932,(R (R Z5293 u79 79) u112 112),Z932,Z932⟩,⟨(R Z1863 u40 40),(R Z5800 u126 126),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2669,(R Z7459 u30 30),Z2669,Z2669⟩,Z3710⟩,⟨⟨Z1123,Z5450,Z1123,Z1123⟩,⟨Z2025,(R Z6366 u30 30),Z2025,Z2025⟩,⟨Z2821,(R (R (R Z7654 u24 24) u30 30) u40 40),Z2821,Z2821⟩,(R (R Z4214 u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4276 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1160,(R Z5483 u112 112),Z1160,Z1160⟩,⟨(R (R Z2100 u72 72) u112 112),(R (R (R Z6599 u30 30) u64 64) u128 128),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2885,(R Z7702 u30 30),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z231 65),(R Z4568 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1415 26),(R (R Z5586 u87 87) u126 126),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u109 Z2316 109),(R Z6972 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3105⟩,⟨⟨(R u76 Z611 76),(R Z5211 u79 79),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u96 96),Z5742,(R (R (R Z1622 u79 79) u87 87) u96 96),(R (R (R Z1622 u79 79) u87 87) u96 96)⟩,⟨(R u113 Z2553 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3500⟩,⟨⟨Z999,Z5324,Z999,Z999⟩,⟨Z1887,Z5836,Z1887,Z1887⟩,⟨(R u113 Z2719 113),(R Z7535 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4382 u87 87) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u96 96),(R Z5521 u87 87),(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96)⟩,⟨Z2206,Z6750,Z2206,Z2206⟩,⟨Z2958,(R (R (R Z7758 u40 40) u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u8 Z309 8),Z4612,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1489 u30 30),Z5679,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2337 45),(R Z7007 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z5247 u79 79),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1754,(R Z5764 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2616 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3575⟩,⟨⟨Z1028,Z5387,Z1028,Z1028⟩,⟨(R Z1965 u40 40),Z5861,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2757,Z7584,Z2757,Z2757⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4473 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z1321 26),(R Z5539 u87 87),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2233 107),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3009 43),(R (R Z7817 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u65 Z440 65),Z4684,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1513,(R Z5699 u112 112),Z1513,Z1513⟩,⟨(R u49 Z2495 49),(R (R (R Z7162 u40 40) u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3317⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5273 u79 79) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1815 107),(R (R Z5780 u96 96) u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2653,(R Z7435 u30 30),Z2653,Z2653⟩,Z3641⟩,⟨⟨Z1076,(R Z5423 u87 87),Z1076,Z1076⟩,⟨Z1990,(R Z6122 u24 24),Z1990,Z1990⟩,⟨Z2791,(R (R Z7632 u64 64) u128 128),Z2791,Z2791⟩,Z3882⟩⟩,⟨⟨⟨Z141,Z4524,Z141,Z141⟩,⟨Z1392,(R Z5566 u87 87),Z1392,Z1392⟩,⟨(R u107 Z2270 107),(R (R Z6916 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z4722 u126 126),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1580,(R Z5716 u96 96),Z1580,Z1580⟩,⟨(R u113 Z2518 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3397⟩,⟨⟨Z941,(R (R Z5303 u79 79) u112 112),Z941,Z941⟩,⟨Z1869,(R Z5805 u126 126),Z1869,Z1869⟩,⟨Z2673,(R (R (R Z7478 u40 40) u64 64) u128 128),Z2673,Z2673⟩,Z3718⟩,⟨⟨Z1128,(R Z5454 u96 96),Z1128,Z1128⟩,⟨Z2032,(R (R Z6448 u64 64) u128 128),Z2032,Z2032⟩,⟨(R Z2836 u87 87),(R Z7669 u24 24),(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R Z4224 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4308 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1164,(R Z5492 u126 126),Z1164,Z1164⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6650 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2893,(R Z7712 u40 40),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z239 65),(R Z4576 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1422,Z5662,Z1422,Z1422⟩,⟨(R u109 Z2322 109),(R Z6977 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u45 Z633 45),(R Z5216 u79 79),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5746 u112 112),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3519⟩,⟨⟨Z1009,(R Z5333 u87 87),Z1009,Z1009⟩,⟨(R u45 Z1892 45),(R Z5841 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2731,(R (R (R Z7556 u40 40) u64 64) u128 128),Z2731,Z2731⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4400 u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1280,(R Z5526 u87 87),Z1280,Z1280⟩,⟨(R u43 Z2214 43),(R Z6794 u24 24),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u26 Z2965 26),(R (R Z7768 u64 64) u128 128),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R Z4632 u112 112),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1495,(R Z5685 u126 126),Z1495,Z1495⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7033 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z5254 u79 79),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1769,(R Z5768 u96 96),Z1769,Z1769⟩,⟨Z2633,Z7419,Z2633,Z2633⟩,Z3613⟩,⟨⟨Z1032,(R Z5401 u126 126),Z1032,Z1032⟩,⟨Z1972,(R (R Z5866 u112 112) u126 126),Z1972,Z1972⟩,⟨Z2770,(R (R Z7596 u64 64) u128 128),Z2770,Z2770⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4480,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u26 Z1329 26) u30 30),(R (R Z5544 u87 87) u96 96),(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨(R u107 Z2237 107),(R (R Z6850 u30 30) u40 40),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3031 107),(R Z7835 u40 40),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z459,Z4692,Z459,Z459⟩,⟨Z1517,Z5704,Z1517,Z1517⟩,⟨(R u113 Z2506 113),Z7192,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3324⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5280 u79 79) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1828 107),(R (R Z5784 u96 96) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2661,Z7442,Z2661,Z2661⟩,Z3672⟩,⟨⟨(R Z1091 u87 87),(R Z5428 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1994,Z6162,Z1994,Z1994⟩,⟨Z2797,(R Z7639 u24 24),Z2797,Z2797⟩,(R Z4190 u79 79)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4536 u112 112),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1397,(R (R Z5570 u87 87) u126 126),Z1397,Z1397⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6942,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3080⟩,⟨⟨(R u107 Z558 107),(R Z4730 u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1584,(R Z5723 u126 126),Z1584,Z1584⟩,⟨(R u49 Z2524 49),(R Z7230 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3460⟩,⟨⟨Z960,(R Z5307 u79 79),Z960,Z960⟩,⟨Z1875,(R Z5810 u112 112),Z1875,Z1875⟩,⟨Z2677,(R Z7489 u24 24),Z2677,Z2677⟩,Z3756⟩,⟨⟨Z1132,(R Z5464 u96 96),Z1132,Z1132⟩,⟨Z2041,(R (R (R Z6492 u24 24) u64 64) u128 128),Z2041,Z2041⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z7678 u24 24),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,(R (R Z4234 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4330 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1171 u24 24),(R Z5497 u126 126),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2175,(R (R Z6698 u64 64) u128 128),Z2175,Z2175⟩,⟨(R u113 Z2928 113),(R (R Z7735 u30 30) u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4584 u96 96) u126 126),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1431,(R Z5666 u96 96),Z1431,Z1431⟩,⟨(R u109 Z2327 109),(R Z6983 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5221 u79 79),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5755 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2579 49),(R (R Z7271 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3540⟩,⟨⟨Z1019,(R Z5374 u96 96),Z1019,Z1019⟩,⟨(R u109 Z1930 109),(R Z5850 u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2743,(R Z7567 u24 24),Z2743,Z2743⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4408 u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1304 u90 90),(R (R Z5530 u87 87) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2224 43),(R Z6806 u24 24),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z2994 u90 90) u126 126),(R (R Z7784 u30 30) u40 40),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R u8 Z354 8),Z4652,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1499,Z5690,Z1499,Z1499⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7094 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3250⟩,⟨⟨(R Z746 u16 16),(R (R Z5263 u79 79) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1775,(R (R Z5772 u96 96) u126 126),Z1775,Z1775⟩,⟨Z2645,(R (R Z7425 u24 24) u30 30),Z2645,Z2645⟩,Z3617⟩,⟨⟨Z1038,(R (R Z5410 u112 112) u126 126),Z1038,Z1038⟩,⟨Z1981,(R Z5994 u30 30),Z1981,Z1981⟩,⟨Z2779,(R Z7602 u30 30),Z2779,Z2779⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4492,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1362,(R (R Z5548 u87 87) u96 96),Z1362,Z1362⟩,⟨(R u107 Z2241 107),(R (R Z6862 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3041 107),(R (R Z7848 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4702 u112 112) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1572,(R Z5708 u96 96),Z1572,Z1572⟩,⟨(R u113 Z2510 113),Z7200,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3352⟩,⟨⟨Z921,(R Z5288 u79 79),Z921,Z921⟩,⟨Z1853,(R (R Z5788 u96 96) u126 126),Z1853,Z1853⟩,⟨Z2665,Z7449,Z2665,Z2665⟩,Z3684⟩,⟨⟨Z1102,(R Z5444 u96 96),Z1102,Z1102⟩,⟨(R Z2018 u40 40),(R Z6302 u24 24),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2815,(R Z7644 u24 24),Z2815,Z2815⟩,(R Z4206 u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4546 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1407,(R (R Z5575 u87 87) u126 126),Z1407,Z1407⟩,⟨(R u45 Z2301 45),(R (R Z6958 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3093⟩,⟨⟨(R u76 Z599 76),(R Z5197 u79 79),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1588,Z5732,Z1588,Z1588⟩,⟨(R u49 Z2529 49),(R Z7234 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3465⟩,⟨⟨(R Z985 u87 87),(R Z5313 u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1879,(R Z5823 u112 112),Z1879,Z1879⟩,⟨(R u49 Z2682 49),(R Z7502 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3761⟩,⟨⟨Z1136,(R (R Z5468 u96 96) u112 112),Z1136,Z1136⟩,⟨Z2047,(R Z6534 u30 30),Z2047,Z2047⟩,⟨Z2869,(R (R (R Z7686 u24 24) u64 64) u128 128),Z2869,Z2869⟩,(R Z4242 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4252 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1144,(R Z5476 u112 112),Z1144,Z1144⟩,⟨Z2087,(R Z6594 u30 30),Z2087,Z2087⟩,⟨Z2878,(R (R Z7696 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z225 65),(R Z4560 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1412,(R (R Z5582 u87 87) u126 126),Z1412,Z1412⟩,⟨(R u109 Z2313 109),Z6964,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3102⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z5206 u79 79) u126 126),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u96 96),(R Z5738 u112 112),(R (R (R Z1619 u79 79) u87 87) u96 96),(R (R (R Z1619 u79 79) u87 87) u96 96)⟩,⟨(R u113 Z2550 113),Z7240,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3495⟩,⟨⟨Z992,Z5321,Z992,Z992⟩,⟨Z1884,(R (R Z5830 u112 112) u126 126),Z1884,Z1884⟩,⟨(R u113 Z2713 113),(R (R Z7521 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4376 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1249 u87 87) u96 96),(R Z5506 u126 126),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨Z2202,(R Z6719 u24 24),Z2202,Z2202⟩,⟨Z2947,(R (R Z7747 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R Z296 u72 72),Z4589,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1461 u90 90) u96 96),(R Z5671 u96 96),(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u45 Z2332 45),(R (R Z7000 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3163⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R (R Z5232 u79 79) u87 87),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1742,(R Z5760 u96 96),Z1742,Z1742⟩,⟨(R u113 Z2605 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3566⟩,⟨⟨Z1025,(R (R Z5380 u96 96) u126 126),Z1025,Z1025⟩,⟨Z1953,(R Z5856 u112 112),Z1953,Z1953⟩,⟨Z2754,(R Z7574 u24 24),Z2754,Z2754⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4418 u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 Z1315 26),(R Z5536 u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2229 107),(R (R Z6823 u24 24) u40 40),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3002 43),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z406,(R Z4676 u112 112),Z406,Z406⟩,⟨Z1506,(R Z5696 u126 126),Z1506,Z1506⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7136 u64 64) u128 128),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5269 u79 79) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1782,(R (R Z5777 u96 96) u126 126),Z1782,Z1782⟩,⟨Z2650,(R Z7432 u24 24),Z2650,Z2650⟩,Z3633⟩,⟨⟨Z1064,(R Z5419 u87 87),Z1064,Z1064⟩,⟨Z1986,(R (R Z6098 u64 64) u128 128),Z1986,Z1986⟩,⟨(R Z2785 u126 126),(R (R Z7626 u64 64) u128 128),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4510,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1387,(R (R Z5561 u87 87) u112 112),Z1387,Z1387⟩,⟨(R u43 Z2247 43),(R (R Z6883 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3054⟩,⟨⟨Z512,(R Z4714 u126 126),Z512,Z512⟩,⟨Z1577,(R Z5713 u96 96),Z1577,Z1577⟩,⟨(R u113 Z2515 113),(R Z7215 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3380⟩,⟨⟨(R Z933 u90 90),(R (R Z5298 u79 79) u112 112),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1864,Z5801,Z1864,Z1864⟩,⟨Z2670,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2670,Z2670⟩,Z3712⟩,⟨⟨Z1124,Z5451,Z1124,Z1124⟩,⟨Z2026,(R Z6404 u24 24),Z2026,Z2026⟩,⟨Z2827,(R (R (R (R Z7659 u24 24) u30 30) u64 64) u128 128),Z2827,Z2827⟩,(R (R Z4216 u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4280,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1161,Z5485,Z1161,Z1161⟩,⟨(R (R Z2101 u72 72) u112 112),(R (R (R Z6600 u30 30) u64 64) u128 128),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨(R Z2887 u128 128),(R Z7703 u30 30),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4570 u96 96) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1417 26),(R Z5653 u96 96),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u109 Z2317 109),(R Z6974 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u76 Z615 76),(R (R Z5212 u79 79) u96 96),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u96 96),(R Z5743 u112 112),(R (R (R Z1623 u79 79) u87 87) u96 96),(R (R (R Z1623 u79 79) u87 87) u96 96)⟩,⟨(R u113 Z2554 113),(R Z7248 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3501⟩,⟨⟨Z1003,(R Z5325 u126 126),Z1003,Z1003⟩,⟨Z1888,(R Z5837 u126 126),Z1888,Z1888⟩,⟨(R u113 Z2720 113),(R Z7536 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4384 u87 87) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1253 u72 72) u96 96),(R (R Z5522 u87 87) u96 96),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R u43 Z2210 43),(R Z6752 u24 24),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u26 Z2959 26),(R (R Z7762 u64 64) u128 128),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u8 Z310 8),(R Z4614 u126 126),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1490 u30 30),(R Z5682 u112 112),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2360 109),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z5248 u79 79) u96 96),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1755,(R Z5765 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2617 113),(R Z7411 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3578⟩,⟨⟨Z1029,Z5394,Z1029,Z1029⟩,⟨(R Z1967 u40 40),(R Z5862 u126 126),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2759,(R (R Z7587 u64 64) u128 128),Z2759,Z2759⟩,Z3859⟩⟩,⟨⟨⟨Z88,(R Z4474 u96 96),Z88,Z88⟩,⟨(R u26 Z1322 26),(R (R Z5540 u87 87) u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2234 107),Z6834,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3011 43),(R Z7819 u40 40),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4686 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1514,(R (R Z5700 u112 112) u126 126),Z1514,Z1514⟩,⟨(R u49 Z2497 49),(R (R Z7172 u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3319⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5274 u79 79) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1818 107),(R (R (R Z5781 u96 96) u112 112) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2654,Z7436,Z2654,Z2654⟩,Z3653⟩,⟨⟨Z1078,(R Z5424 u87 87),Z1078,Z1078⟩,⟨Z1991,Z6130,Z1991,Z1991⟩,⟨Z2794,(R Z7633 u24 24),Z2794,Z2794⟩,Z3883⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4530,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1393,(R (R Z5567 u87 87) u112 112),Z1393,Z1393⟩,⟨(R u107 Z2271 107),(R Z6934 u24 24),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z4724 u126 126),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1581,Z5718,Z1581,Z1581⟩,⟨(R u113 Z2519 113),(R Z7227 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3399⟩,⟨⟨Z957,(R (R Z5304 u79 79) u112 112),Z957,Z957⟩,⟨Z1870,Z5806,Z1870,Z1870⟩,⟨Z2674,(R (R Z7482 u64 64) u128 128),Z2674,Z2674⟩,Z3719⟩,⟨⟨Z1129,Z5461,Z1129,Z1129⟩,⟨Z2034,(R (R Z6458 u24 24) u30 30),Z2034,Z2034⟩,⟨(R Z2839 u87 87),(R (R (R Z7672 u24 24) u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩,(R Z4228 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4312,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1166,Z5493,Z1166,Z1166⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6654 u40 40),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2916,(R (R Z7729 u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨Z247,(R Z4578 u96 96),Z247,Z247⟩,⟨(R u26 Z1424 26),(R Z5663 u96 96),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 Z2323 109),(R Z6978 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u45 Z634 45),(R (R Z5217 u79 79) u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z5752 u126 126),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2558 113),(R Z7262 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3521⟩,⟨⟨Z1016,(R (R Z5335 u87 87) u112 112),Z1016,Z1016⟩,⟨(R u109 Z1918 109),Z5842,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2734,(R (R Z7560 u64 64) u128 128),Z2734,Z2734⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4402 u87 87) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1293,(R (R Z5527 u87 87) u112 112),Z1293,Z1293⟩,⟨(R u43 Z2221 43),Z6795,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2975,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4640,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1496,Z5686,Z1496,Z1496⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7036 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z5255 u79 79),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1771,(R (R Z5769 u96 96) u112 112),Z1771,Z1771⟩,⟨Z2636,(R (R Z7422 u64 64) u128 128),Z2636,Z2636⟩,Z3614⟩,⟨⟨Z1033,(R Z5403 u112 112),Z1033,Z1033⟩,⟨Z1975,(R Z5867 u112 112),Z1975,Z1975⟩,⟨Z2772,(R Z7598 u30 30),Z2772,Z2772⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4484,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u26 Z1330 26) u30 30),(R (R Z5545 u87 87) u96 96),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u107 Z2238 107),(R Z6852 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3033 107),(R (R (R Z7836 u40 40) u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4696 u112 112),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1518,(R Z5705 u126 126),Z1518,Z1518⟩,⟨(R u113 Z2507 113),(R Z7193 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3325⟩,⟨⟨Z883,(R Z5282 u79 79),Z883,Z883⟩,⟨Z1833,(R Z5785 u96 96),Z1833,Z1833⟩,⟨Z2662,(R (R Z7443 u64 64) u128 128),Z2662,Z2662⟩,Z3680⟩,⟨⟨(R Z1094 u87 87),(R (R Z5429 u87 87) u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1995,(R Z6198 u30 30),Z1995,Z1995⟩,⟨Z2807,(R Z7641 u24 24),Z2807,Z2807⟩,(R Z4192 u79 79)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4540,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1398,(R Z5571 u87 87),Z1398,Z1398⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R Z6945 u64 64) u128 128),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3082⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4732 u126 126),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1585,(R Z5727 u112 112),Z1585,Z1585⟩,⟨(R u49 Z2525 49),(R Z7231 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3462⟩,⟨⟨Z971,(R (R Z5308 u79 79) u126 126),Z971,Z971⟩,⟨Z1876,(R Z5814 u126 126),Z1876,Z1876⟩,⟨Z2678,Z7490,Z2678,Z2678⟩,Z3758⟩,⟨⟨Z1133,(R Z5465 u96 96),Z1133,Z1133⟩,⟨Z2043,(R Z6498 u30 30),Z2043,Z2043⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z7681 u24 24) u64 64) u128 128),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,(R (R Z4236 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4331 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1172 u24 24),(R Z5499 u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2176,(R (R Z6700 u64 64) u128 128),Z2176,Z2176⟩,⟨(R u113 Z2934 113),(R Z7737 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4585 u96 96),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u76 Z1447 76),(R (R Z5667 u96 96) u112 112),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2328 109),Z6988,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5223 u79 79) u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5756 u96 96) u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z7277 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3543⟩,⟨⟨Z1020,(R Z5375 u96 96),Z1020,Z1020⟩,⟨(R u109 Z1931 109),Z5851,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2748,(R Z7568 u24 24),Z2748,Z2748⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4410 u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1305 u90 90),(R Z5531 u87 87),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2225 43),(R Z6809 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z2995 u90 90) u126 126),(R (R (R (R Z7786 u30 30) u40 40) u64 64) u128 128),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z4656 u112 112),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1500,(R Z5691 u126 126),Z1500,Z1500⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7109 u24 24) u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3252⟩,⟨⟨(R Z747 u16 16),(R Z5265 u79 79),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1778,(R Z5773 u96 96),Z1778,Z1778⟩,⟨Z2646,(R Z7426 u24 24),Z2646,Z2646⟩,Z3618⟩,⟨⟨Z1039,(R Z5411 u112 112),Z1039,Z1039⟩,⟨Z1982,(R (R Z6026 u64 64) u128 128),Z1982,Z1982⟩,⟨(R Z2781 u126 126),(R Z7603 u30 30),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4494 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1365,(R (R (R Z5549 u87 87) u96 96) u126 126),Z1365,Z1365⟩,⟨Z2242,(R (R Z6868 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u107 Z3042 107),(R (R Z7850 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R (R Z4704 u112 112) u126 126),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1573,(R Z5709 u96 96),Z1573,Z1573⟩,⟨(R u113 Z2511 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3357⟩,⟨⟨Z922,(R Z5289 u79 79),Z922,Z922⟩,⟨(R Z1858 u40 40),Z5793,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2666,Z7451,Z2666,Z2666⟩,Z3688⟩,⟨⟨Z1105,Z5445,Z1105,Z1105⟩,⟨(R Z2020 u40 40),(R Z6304 u24 24),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2816,(R Z7647 u24 24),Z2816,Z2816⟩,(R Z4208 u79 79)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4548 u126 126),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1408,(R (R Z5577 u87 87) u112 112),Z1408,Z1408⟩,⟨(R u45 Z2309 45),(R Z6959 u24 24),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3098⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z5201 u79 79),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1589,(R Z5733 u112 112),Z1589,Z1589⟩,⟨(R u49 Z2530 49),(R Z7236 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3467⟩,⟨⟨Z986,Z5315,Z986,Z986⟩,⟨Z1880,Z5825,Z1880,Z1880⟩,⟨(R u49 Z2688 49),(R Z7507 u24 24),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3762⟩,⟨⟨Z1137,(R Z5469 u96 96),Z1137,Z1137⟩,⟨Z2048,Z6540,Z2048,Z2048⟩,⟨Z2870,(R (R (R Z7687 u24 24) u64 64) u128 128),Z2870,Z2870⟩,(R Z4244 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4254,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1146,(R Z5479 u126 126),Z1146,Z1146⟩,⟨(R (R Z2097 u72 72) u112 112),(R (R (R Z6597 u30 30) u64 64) u128 128),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2879,(R (R Z7699 u30 30) u40 40),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z226 65),(R Z4564 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1413,(R (R Z5584 u87 87) u126 126),Z1413,Z1413⟩,⟨(R u109 Z2314 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u80 (R u76 Z609 76) 80),(R (R Z5208 u79 79) u87 87),(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨(R (R Z1620 u87 87) u96 96),Z5740,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u113 Z2551 113),(R Z7242 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3496⟩,⟨⟨Z993,(R Z5322 u112 112),Z993,Z993⟩,⟨Z1885,(R Z5831 u112 112),Z1885,Z1885⟩,⟨(R u113 Z2714 113),(R Z7522 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3771⟩⟩,⟨⟨⟨Z35,(R Z4378 u87 87),Z35,Z35⟩,⟨(R (R Z1250 u72 72) u87 87),Z5507,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2203,(R Z6722 u30 30),Z2203,Z2203⟩,⟨Z2952,(R (R Z7753 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨Z300,(R Z4604 u112 112),Z300,Z300⟩,⟨Z1466,Z5676,Z1466,Z1466⟩,⟨(R u45 Z2334 45),(R Z7002 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 Z703 78),(R (R (R Z5233 u79 79) u87 87) u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1745,(R Z5762 u96 96),Z1745,Z1745⟩,⟨(R u113 Z2612 113),Z7398,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3572⟩,⟨⟨Z1026,(R Z5381 u96 96),Z1026,Z1026⟩,⟨Z1962,(R Z5858 u126 126),Z1962,Z1962⟩,⟨Z2755,(R Z7576 u24 24),Z2755,Z2755⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4420 u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u26 Z1316 26),(R (R Z5537 u87 87) u112 112),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2230 107),(R Z6824 u24 24),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3005 43),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u1 Z414 1),Z4680,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1507,Z5697,Z1507,Z1507⟩,⟨(R u49 Z2490 49),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5271 u79 79) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1784,(R Z5778 u96 96),Z1784,Z1784⟩,⟨Z2651,(R (R (R Z7433 u24 24) u64 64) u128 128),Z2651,Z2651⟩,Z3635⟩,⟨⟨Z1065,(R Z5420 u87 87),Z1065,Z1065⟩,⟨Z1987,(R (R Z6100 u64 64) u128 128),Z1987,Z1987⟩,⟨(R Z2786 u126 126),Z7628,(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4516 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1388,(R Z5563 u87 87),Z1388,Z1388⟩,⟨(R u43 Z2248 43),(R Z6905 u24 24),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3067⟩,⟨⟨(R u43 Z530 43),(R Z4716 u126 126),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1578,(R Z5714 u96 96),Z1578,Z1578⟩,⟨(R u113 Z2516 113),(R Z7218 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3392⟩,⟨⟨(R Z934 u90 90),(R Z5300 u79 79),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1866,(R Z5802 u112 112),Z1866,Z1866⟩,⟨Z2671,(R (R Z7467 u64 64) u128 128),Z2671,Z2671⟩,Z3713⟩,⟨⟨Z1125,(R Z5452 u126 126),Z1125,Z1125⟩,⟨Z2028,(R Z6414 u30 30),Z2028,Z2028⟩,⟨Z2830,(R Z7663 u24 24),Z2830,Z2830⟩,(R Z4218 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4296 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1162,(R Z5486 u126 126),Z1162,Z1162⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6628 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2888 u128 128),(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4572 u96 96) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1418,(R Z5658 u112 112),Z1418,Z1418⟩,⟨(R u109 Z2319 109),(R Z6975 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u45 Z3111 45)⟩,⟨⟨Z618,(R Z5213 u79 79),Z618,Z618⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R Z5744 u112 112),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u113 Z2555 113),Z7249,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3506⟩,⟨⟨Z1004,Z5326,Z1004,Z1004⟩,⟨Z1889,Z5839,Z1889,Z1889⟩,⟨(R u113 Z2725 113),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4388 u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1254,(R Z5524 u87 87),Z1254,Z1254⟩,⟨(R u43 Z2212 43),(R Z6781 u24 24),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u26 Z2962 26),(R (R Z7765 u64 64) u128 128),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z320,(R Z4616 u126 126),Z320,Z320⟩,⟨Z1493,Z5683,Z1493,Z1493⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7016 u40 40),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z5250 u79 79),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1756,(R (R Z5766 u96 96) u126 126),Z1756,Z1756⟩,⟨Z2626,Z7412,Z2626,Z2626⟩,Z3589⟩,⟨⟨Z1030,(R Z5395 u126 126),Z1030,Z1030⟩,⟨(R Z1969 u40 40),(R (R Z5864 u112 112) u126 126),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2763,(R Z7588 u30 30),Z2763,Z2763⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4475 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u26 Z1323 26),(R Z5541 u87 87),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2235 107),(R (R Z6847 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3018 43),(R (R (R Z7822 u40 40) u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4688 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1515,(R Z5701 u112 112),Z1515,Z1515⟩,⟨(R u49 Z2500 49),(R Z7190 u24 24),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3321⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5275 u79 79) u96 96) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),(R (R Z5782 u96 96) u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2659,(R Z7438 u40 40),Z2659,Z2659⟩,Z3654⟩,⟨⟨(R Z1089 u87 87),(R Z5425 u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1992,Z6138,Z1992,Z1992⟩,⟨Z2795,(R Z7636 u24 24),Z2795,Z2795⟩,Z3884⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4532,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1394,(R Z5568 u87 87),Z1394,Z1394⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6935,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4726,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1582,(R Z5720 u112 112),Z1582,Z1582⟩,⟨(R u113 Z2521 113),(R Z7228 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3412⟩,⟨⟨Z958,(R (R (R Z5305 u79 79) u112 112) u126 126),Z958,Z958⟩,⟨Z1873,(R Z5808 u112 112),Z1873,Z1873⟩,⟨Z2675,(R (R Z7485 u64 64) u128 128),Z2675,Z2675⟩,Z3733⟩,⟨⟨Z1130,(R Z5462 u126 126),Z1130,Z1130⟩,⟨Z2035,(R Z6486 u24 24),Z2035,Z2035⟩,⟨Z2840,(R (R Z7676 u24 24) u40 40),Z2840,Z2840⟩,(R Z4230 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4322,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1167,(R Z5494 u112 112),Z1167,Z1167⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z6670 u40 40) u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2921 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u8 Z260 8),(R Z4580 u96 96),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u26 Z1426 26),(R Z5664 u96 96),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u109 Z2325 109),(R Z6980 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z639 u14 14),(R Z5219 u79 79),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5753 u96 96),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨Z2574,(R Z7263 u30 30),Z2574,Z2574⟩,Z3525⟩,⟨⟨Z1017,(R Z5363 u96 96),Z1017,Z1017⟩,⟨(R u109 Z1924 109),(R Z5844 u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2736,(R (R Z7563 u64 64) u128 128),Z2736,Z2736⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4404 u87 87) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1301 u90 90),(R Z5528 u87 87),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2222 43),(R Z6797 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2986,(R Z7778 u30 30),Z2986,Z2986⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R Z4644 u126 126),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1497,Z5687,Z1497,Z1497⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7052 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u78 Z717 78),(R Z5257 u79 79),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1772,(R Z5770 u96 96),Z1772,Z1772⟩,⟨Z2637,(R Z7423 u24 24),Z2637,Z2637⟩,Z3615⟩,⟨⟨Z1034,Z5405,Z1034,Z1034⟩,⟨Z1976,(R (R Z5868 u112 112) u126 126),Z1976,Z1976⟩,⟨Z2773,(R (R Z7599 u30 30) u40 40),Z2773,Z2773⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4486,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u26 Z1333 26) u30 30),(R (R (R Z5546 u87 87) u96 96) u112 112),(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u107 Z2239 107),(R Z6853 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3035 107),(R (R (R Z7839 u40 40) u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z4698 u112 112),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u78 Z1553 78),Z5706,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u113 Z2508 113),Z7194,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3328⟩,⟨⟨(R u26 Z894 26),(R Z5286 u79 79),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1837,(R (R Z5786 u96 96) u126 126),Z1837,Z1837⟩,⟨Z2663,(R Z7444 u30 30),Z2663,Z2663⟩,Z3682⟩,⟨⟨Z1095,(R Z5430 u87 87),Z1095,Z1095⟩,⟨Z1996,(R (R Z6230 u64 64) u128 128),Z1996,Z1996⟩,⟨Z2808,(R (R (R Z7642 u24 24) u64 64) u128 128),Z2808,Z2808⟩,(R (R Z4198 u79 79) u87 87)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4542,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1403,(R (R Z5572 u87 87) u112 112),Z1403,Z1403⟩,⟨(R u45 Z2299 45),(R Z6947 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3087⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5193 u79 79),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1586,Z5729,Z1586,Z1586⟩,⟨(R u49 Z2526 49),(R (R Z7232 u24 24) u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3463⟩,⟨⟨(R Z983 u87 87),(R (R Z5310 u79 79) u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1877,Z5815,Z1877,Z1877⟩,⟨Z2679,Z7497,Z2679,Z2679⟩,Z3759⟩,⟨⟨Z1134,(R Z5466 u96 96),Z1134,Z1134⟩,⟨Z2044,(R (R Z6530 u64 64) u128 128),Z2044,Z2044⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z7683 u24 24),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,(R Z4238 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4332 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1173 u24 24),(R Z5500 u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2177,(R (R Z6706 u64 64) u128 128),Z2177,Z2177⟩,⟨(R u113 Z2937 113),(R Z7738 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4586 u96 96),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1448,(R Z5668 u96 96),Z1448,Z1448⟩,⟨Z2329,(R (R Z6991 u64 64) u128 128),Z2329,Z2329⟩,(R u109 Z3150 109)⟩,⟨⟨(R u109 Z664 109),(R (R Z5224 u79 79) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5757 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2602 113),(R (R (R Z7282 u40 40) u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3553⟩,⟨⟨Z1021,(R Z5376 u96 96),Z1021,Z1021⟩,⟨Z1939,(R Z5852 u126 126),Z1939,Z1939⟩,⟨Z2749,(R Z7570 u24 24),Z2749,Z2749⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4412 u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1309 26),(R (R Z5532 u87 87) u96 96),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2226 107),Z6814,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R (R Z7790 u30 30) u64 64) u128 128),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z4664,(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1501,Z5692,Z1501,Z1501⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7112 u24 24) u40 40),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3255⟩,⟨⟨(R Z748 u16 16),(R (R Z5266 u79 79) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1779,(R (R Z5774 u96 96) u112 112),Z1779,Z1779⟩,⟨Z2647,(R (R Z7428 u24 24) u40 40),Z2647,Z2647⟩,Z3619⟩,⟨⟨Z1041,(R Z5415 u126 126),Z1041,Z1041⟩,⟨Z1983,(R Z6054 u24 24),Z1983,Z1983⟩,⟨(R Z2782 u126 126),(R (R (R Z7604 u30 30) u64 64) u128 128),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4496 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1371,(R (R Z5550 u87 87) u96 96),Z1371,Z1371⟩,⟨(R u43 Z2243 43),(R (R (R Z6873 u40 40) u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3044 107),(R (R Z7851 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R Z4706 u112 112),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1574,(R Z5710 u96 96),Z1574,Z1574⟩,⟨(R u113 Z2512 113),(R Z7206 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3372⟩,⟨⟨(R Z930 u90 90),(R (R Z5290 u79 79) u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1859 u40 40),(R Z5794 u126 126),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2667,(R (R Z7452 u64 64) u128 128),Z2667,Z2667⟩,Z3707⟩,⟨⟨Z1114,Z5446,Z1114,Z1114⟩,⟨(R Z2021 u40 40),(R (R Z6346 u64 64) u128 128),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2818,(R Z7648 u24 24),Z2818,Z2818⟩,(R Z4210 u79 79)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4550,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1409,(R (R Z5578 u87 87) u112 112),Z1409,Z1409⟩,⟨(R u45 Z2310 45),Z6960,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z5202 u79 79),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1591,Z5735,Z1591,Z1591⟩,⟨(R u49 Z2531 49),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3488⟩,⟨⟨(R Z988 u87 87),Z5316,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1881,(R Z5826 u126 126),Z1881,Z1881⟩,⟨(R u49 Z2694 49),(R Z7508 u24 24),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3763⟩,⟨⟨Z1138,(R Z5470 u96 96),Z1138,Z1138⟩,⟨Z2076,(R Z6548 u40 40),Z2076,Z2076⟩,⟨Z2872,(R Z7688 u30 30),Z2872,Z2872⟩,(R (R Z4246 u79 79) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4256,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1159,Z5480,Z1159,Z1159⟩,⟨(R (R Z2099 u72 72) u112 112),(R (R (R Z6598 u30 30) u64 64) u128 128),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2882,(R Z7701 u30 30),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z227 65),(R Z4566 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1414 26),(R Z5585 u87 87),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u109 Z2315 109),(R Z6971 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R Z5210 u79 79),(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨(R (R Z1621 u79 79) u96 96),(R Z5741 u126 126),(R (R Z1621 u79 79) u96 96),(R (R Z1621 u79 79) u96 96)⟩,⟨(R u113 Z2552 113),Z7246,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3498⟩,⟨⟨Z998,Z5323,Z998,Z998⟩,⟨Z1886,(R Z5835 u126 126),Z1886,Z1886⟩,⟨(R u113 Z2718 113),(R (R Z7533 u30 30) u40 40),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4380 u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u96 96),(R Z5508 u126 126),(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,⟨Z2204,(R (R Z6730 u64 64) u128 128),Z2204,Z2204⟩,⟨(R u26 Z2956 26),(R Z7754 u40 40),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u8 Z308 8),Z4608,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1477,(R Z5678 u126 126),Z1477,Z1477⟩,⟨(R u45 Z2335 45),(R Z7006 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u78 Z705 78),(R (R Z5234 u79 79) u87 87),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1746,(R (R Z5763 u96 96) u112 112),Z1746,Z1746⟩,⟨(R u113 Z2614 113),(R Z7399 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3574⟩,⟨⟨Z1027,(R Z5385 u112 112),Z1027,Z1027⟩,⟨(R Z1964 u40 40),(R Z5860 u126 126),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2756,(R (R (R Z7577 u24 24) u64 64) u128 128),Z2756,Z2756⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4470,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1317 26),(R Z5538 u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2232 107),(R Z6825 u24 24),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3007 43),(R (R Z7814 u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u1 Z417 1),Z4682,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1510,(R Z5698 u112 112),Z1510,Z1510⟩,⟨(R u49 Z2491 49),(R Z7146 u40 40),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3263⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5272 u79 79) u96 96) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1789 43),(R (R Z5779 u96 96) u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2652,Z7434,Z2652,Z2652⟩,Z3639⟩,⟨⟨Z1067,(R (R Z5421 u87 87) u96 96),Z1067,Z1067⟩,⟨Z1988,Z6110,Z1988,Z1988⟩,⟨Z2787,(R (R Z7629 u64 64) u128 128),Z2787,Z2787⟩,Z3881⟩⟩,⟨⟨⟨Z139,Z4520,Z139,Z139⟩,⟨Z1391,(R (R Z5564 u87 87) u126 126),Z1391,Z1391⟩,⟨(R u43 Z2250 43),Z6913,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u43 Z531 43),Z4718,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1579,(R (R Z5715 u96 96) u126 126),Z1579,Z1579⟩,⟨(R u113 Z2517 113),Z7223,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3395⟩,⟨⟨Z936,(R (R Z5301 u79 79) u126 126),Z936,Z936⟩,⟨Z1867,Z5804,Z1867,Z1867⟩,⟨Z2672,(R (R Z7473 u64 64) u128 128),Z2672,Z2672⟩,Z3715⟩,⟨⟨Z1126,Z5453,Z1126,Z1126⟩,⟨Z2029,(R (R Z6446 u64 64) u128 128),Z2029,Z2029⟩,⟨(R Z2835 u87 87),(R (R (R Z7666 u24 24) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩,(R Z4220 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4300,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1163,Z5487,Z1163,Z1163⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6630 u40 40),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2892 u128 128),(R (R Z7711 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4574 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1420,Z5660,Z1420,Z1420⟩,⟨(R u109 Z2320 109),(R (R Z6976 u24 24) u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u45 Z631 45),(R Z5214 u79 79),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R Z5745 u112 112) u126 126),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2556 113),Z7255,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3517⟩,⟨⟨Z1005,(R Z5329 u87 87),Z1005,Z1005⟩,⟨Z1890,Z5840,Z1890,Z1890⟩,⟨(R u113 Z2726 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4392 u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1255 26),(R Z5525 u87 87),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2213 43),(R (R Z6792 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2963,(R (R Z7767 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z4620,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1494,Z5684,Z1494,Z1494⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7030 u64 64) u128 128),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z5253 u79 79) u112 112),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1768,(R Z5767 u96 96),Z1768,Z1768⟩,⟨Z2628,Z7413,Z2628,Z2628⟩,Z3591⟩,⟨⟨Z1031,Z5396,Z1031,Z1031⟩,⟨Z1970,(R Z5865 u112 112),Z1970,Z1970⟩,⟨Z2764,Z7593,Z2764,Z2764⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4476 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u26 Z1327 26),(R (R Z5543 u87 87) u96 96),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2236 107),(R Z6849 u30 30),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3028 107),(R (R Z7832 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z455,Z4690,Z455,Z455⟩,⟨Z1516,(R Z5703 u126 126),Z1516,Z1516⟩,⟨(R u49 Z2505 49),Z7191,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3322⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5276 u79 79) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1827 107),(R Z5783 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2660,Z7440,Z2660,Z2660⟩,Z3656⟩,⟨⟨(R Z1090 u87 87),(R (R Z5426 u87 87) u112 112),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1993,Z6140,Z1993,Z1993⟩,⟨Z2796,(R Z7638 u24 24),Z2796,Z2796⟩,Z3885⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4534 u112 112),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1395,(R Z5569 u87 87),Z1395,Z1395⟩,⟨(R u107 Z2276 107),Z6936,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u107 Z554 107),Z4728,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1583,Z5722,Z1583,Z1583⟩,⟨(R u49 Z2523 49),(R (R Z7229 u24 24) u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3447⟩,⟨⟨Z959,(R (R Z5306 u79 79) u112 112),Z959,Z959⟩,⟨Z1874,(R (R Z5809 u112 112) u126 126),Z1874,Z1874⟩,⟨Z2676,(R (R Z7488 u64 64) u128 128),Z2676,Z2676⟩,Z3735⟩,⟨⟨Z1131,Z5463,Z1131,Z1131⟩,⟨Z2038,(R (R (R Z6490 u24 24) u64 64) u128 128),Z2038,Z2038⟩,⟨Z2841,(R (R (R (R Z7677 u24 24) u40 40) u64 64) u128 128),Z2841,Z2841⟩,(R Z4232 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4329 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1169 u24 24),Z5495,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2155,(R (R (R Z6672 u40 40) u64 64) u128 128),Z2155,Z2155⟩,⟨(R u113 Z2924 113),(R Z7734 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4582 u96 96) u126 126),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u26 Z1428 26),(R Z5665 u96 96),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 Z2326 109),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5220 u79 79) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z5754 u96 96),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2576 49),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3536⟩,⟨⟨Z1018,(R Z5368 u112 112),Z1018,Z1018⟩,⟨(R u109 Z1925 109),(R Z5848 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2742,(R (R Z7566 u64 64) u128 128),Z2742,Z2742⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4406 u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1302 u90 90),(R Z5529 u87 87),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2223 43),(R (R Z6805 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2993 u126 126),(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z4648,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1498,(R Z5688 u112 112),Z1498,Z1498⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7081 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3237⟩,⟨⟨(R u78 Z722 78),(R (R Z5258 u79 79) u96 96),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1774,(R Z5771 u96 96),Z1774,Z1774⟩,⟨Z2643,(R Z7424 u24 24),Z2643,Z2643⟩,Z3616⟩,⟨⟨Z1037,(R Z5409 u112 112),Z1037,Z1037⟩,⟨Z1980,(R Z5872 u126 126),Z1980,Z1980⟩,⟨Z2776,(R Z7601 u30 30),Z2776,Z2776⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4488,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1360,(R (R Z5547 u87 87) u96 96),Z1360,Z1360⟩,⟨(R u107 Z2240 107),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3037 107),(R (R (R Z7842 u40 40) u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R Z4700 u112 112),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R Z5707 u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2509 113),(R Z7196 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3351⟩,⟨⟨Z906,(R (R Z5287 u79 79) u112 112),Z906,Z906⟩,⟨Z1847,(R Z5787 u96 96),Z1847,Z1847⟩,⟨Z2664,Z7445,Z2664,Z2664⟩,Z3683⟩,⟨⟨Z1101,Z5443,Z1101,Z1101⟩,⟨(R Z2017 u40 40),(R (R Z6232 u64 64) u128 128),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2810,(R (R Z7643 u24 24) u30 30),Z2810,Z2810⟩,(R (R Z4200 u79 79) u87 87)⟩⟩,⟨⟨⟨Z194,Z4544,Z194,Z194⟩,⟨Z1404,(R Z5573 u87 87),Z1404,Z1404⟩,⟨(R u45 Z2300 45),(R Z6950 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3092⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5194 u79 79) u87 87),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1587,(R Z5730 u126 126),Z1587,Z1587⟩,⟨(R u49 Z2528 49),(R Z7233 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3464⟩,⟨⟨(R Z984 u87 87),(R Z5311 u79 79),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1878,(R Z5816 u126 126),Z1878,Z1878⟩,⟨Z2680,(R (R Z7500 u64 64) u128 128),Z2680,Z2680⟩,Z3760⟩,⟨⟨Z1135,(R Z5467 u96 96),Z1135,Z1135⟩,⟨Z2046,(R (R Z6532 u64 64) u128 128),Z2046,Z2046⟩,⟨Z2867,(R (R (R Z7684 u24 24) u64 64) u128 128),Z2867,Z2867⟩,(R Z4240 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4362 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1240,(R (R Z5501 u112 112) u126 126),Z1240,Z1240⟩,⟨Z2178,(R (R Z6710 u64 64) u128 128),Z2178,Z2178⟩,⟨Z2942,(R Z7739 u30 30),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z290 78),(R Z4587 u96 96),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u76 Z1449 76),(R Z5669 u96 96),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2330 45),(R Z6992 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R (R Z5225 u79 79) u87 87) u96 96),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5758 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3559⟩,⟨⟨Z1022,(R (R Z5377 u96 96) u112 112),Z1022,Z1022⟩,⟨Z1943,(R Z5854 u112 112),Z1943,Z1943⟩,⟨Z2750,(R Z7571 u24 24),Z2750,Z2750⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4414 u87 87) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z1310 26),(R Z5534 u87 87),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2227 107),(R (R Z6817 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2998 u90 90) u126 126),(R Z7791 u30 30),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R Z4668 u126 126),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1503,(R Z5693 u112 112),Z1503,Z1503⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7117 u24 24) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z749 u16 16),(R Z5267 u79 79),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1780,(R Z5775 u96 96),Z1780,Z1780⟩,⟨Z2648,(R Z7429 u24 24),Z2648,Z2648⟩,Z3620⟩,⟨⟨Z1042,Z5416,Z1042,Z1042⟩,⟨Z1984,(R Z6056 u24 24),Z1984,Z1984⟩,⟨Z2783,Z7614,Z2783,Z2783⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4504,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1383,(R Z5556 u87 87),Z1383,Z1383⟩,⟨(R u43 Z2244 43),(R (R Z6877 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3045 107),(R (R Z7852 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4708 u112 112),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1575,(R Z5711 u96 96),Z1575,Z1575⟩,⟨(R u113 Z2513 113),Z7210,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3375⟩,⟨⟨(R Z931 u90 90),(R Z5291 u79 79),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1862 u40 40),Z5796,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2668,(R Z7458 u30 30),Z2668,Z2668⟩,Z3708⟩,⟨⟨Z1122,Z5447,Z1122,Z1122⟩,⟨Z2022,(R (R Z6348 u64 64) u128 128),Z2022,Z2022⟩,⟨Z2819,(R (R (R Z7651 u24 24) u64 64) u128 128),Z2819,Z2819⟩,(R Z4212 u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4552,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1410,(R (R (R Z5579 u87 87) u112 112) u126 126),Z1410,Z1410⟩,⟨(R u45 Z2311 45),Z6961,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R (R Z5203 u79 79) u112 112),(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨Z1592,(R Z5736 u126 126),Z1592,Z1592⟩,⟨(R u49 Z2532 49),Z7238,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3489⟩,⟨⟨Z989,(R Z5317 u96 96),Z989,Z989⟩,⟨Z1882,(R Z5828 u112 112),Z1882,Z1882⟩,⟨(R u113 Z2708 113),(R (R (R Z7511 u24 24) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3764⟩,⟨⟨Z1139,(R (R Z5471 u96 96) u126 126),Z1139,Z1139⟩,⟨Z2078,(R (R Z6568 u64 64) u128 128),Z2078,Z2078⟩,⟨Z2873,Z7689,Z2873,Z2873⟩,(R (R Z4248 u79 79) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25253 ok25253)
