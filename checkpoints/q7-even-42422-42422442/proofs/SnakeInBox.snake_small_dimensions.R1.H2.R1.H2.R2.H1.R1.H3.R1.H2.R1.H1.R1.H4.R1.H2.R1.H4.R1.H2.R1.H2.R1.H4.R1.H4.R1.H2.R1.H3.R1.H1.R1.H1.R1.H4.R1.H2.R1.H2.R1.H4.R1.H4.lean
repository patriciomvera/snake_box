import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s41866 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 8707709969688055742500) (lf 57349)) (node (lf 127005875298439) (lf 1144021519950659638) (lf 127005875298439) (lf 127005875298439)) (node (lf 1581233) (lf 8264979101420431556638) (lf 1581233) (lf 1581233)) (node (lf 1826975) (lf 122607359016998) (lf 1826975) (lf 1826975))) (node (node (lf 11342520455) (lf 3424585) (lf 8707908131370195288106) (lf 11342520455)) (node (lf 1360147564766511118) (lf 927825091356753944) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 5302231115) (lf 8264961099116549947444) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 1099008065611399276) (lf 16577781927) (lf 16577781927))) (node (node (lf 1712265) (lf 3539327) (lf 8781695128555888640080) (lf 1712265)) (node (lf 105015642841255) (lf 7822320290746845429784) (lf 105015642841255) (lf 105015642841255)) (node (lf 5436465225) (lf 7600923351756606799930) (lf 5436465225) (lf 5436465225)) (node (lf 7449944145) (lf 8560027917512914272268) (lf 7449944145) (lf 7449944145))) (node (node (lf 2080612379) (lf 878294296917508126) (lf 2080612379) (lf 2080612379)) (node (lf 8389107771) (lf 1135009369000722460) (lf 8389107771) (lf 8389107771)) (node (lf 6510288981) (lf 9372081013107238862932) (lf 6510288981) (lf 6510288981)) (node (lf 16980598971) (lf 8707709957593427836942) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1335443) (lf 3490077) (lf 846773498109460518) (lf 1335443)) (node (lf 97318121824421) (lf 900827140743299136) (lf 97318121824421) (lf 97318121824421)) (node (lf 125908377215173) (lf 9298077834343338311710) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 1098994318964588586) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 3424599) (lf 1098982774495150142) (lf 1006739467)) (node (lf 102816619585683) (lf 9371657641756916432920) (lf 102816619585683) (lf 102816619585683)) (node (lf 100344827939109294114947084) (lf 9298023803242437673012) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108407095464) (lf 792724803009429512) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 46731190542357) (lf 864780748853870616) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362510361) (lf 9372080980121890029592) (lf 4362510361) (lf 4362510361)) (node (lf 1008921229322191048) (lf 7822347331036307374138) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8389566549) (lf 801737500090843148) (lf 8389566549) (lf 8389566549))) (node (node (lf 1302559) (lf 1008895937332641822) (lf 1302559) (lf 1302559)) (node (lf 1135012671898730676) (lf 954875276826345500) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1008925627771322520) (lf 950349690724188172) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 16980599021) (lf 846773496901500948) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 11074084997) (lf 3457325) (lf 8781587019075087368230) (lf 11074084997)) (node (lf 483371) (lf 1008916280780783688) (lf 483371) (lf 483371)) (node (lf 13490512007) (lf 6863008542915004121128) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 134154580000884) (lf 1876069) (lf 1876069))) (node (node (lf 1946263557) (lf 3285391) (lf 8707709977384637136946) (lf 1946263557)) (node (lf 64324987412517) (lf 7527082313574408159256) (lf 64324987412517) (lf 64324987412517)) (node (lf 130305886822541) (lf 9371954894725486215220) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501029) (lf 7010609499510527197192) (lf 8389501029) (lf 8389501029))) (node (node (lf 954846693886673028) (lf 1143997876692082712) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94905178124558541550665770) (lf 864783491727163420) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 134705007206597) (lf 7822338327135587500096) (lf 134705007206597) (lf 134705007206597)) (node (lf 1103514964915290292) (lf 8707709956493916209164) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1581215) (lf 918841538447507508) (lf 1581215) (lf 1581215)) (node (lf 4228341791) (lf 6862945487022662680606) (lf 4228341791) (lf 4228341791)) (node (lf 1728715) (lf 1098994316951322636) (lf 1728715) (lf 1728715)) (node (lf 115457101795695841518534718) (lf 8707800032884510294036) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 8560136020396645777450) (lf 13355786375)) (node (lf 7315169293) (lf 1144027568137027662) (lf 7315169293) (lf 7315169293)) (node (lf 128106595147973) (lf 7822284270745919422504) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 1062972120223285308) (lf 15906676901) (lf 15906676901))) (node (node (lf 927828394254614662) (lf 3187075) (lf 8560226102284798001212) (lf 927828394254614662)) (node (lf 134702322573477) (lf 7379535382582227583000) (lf 134702322573477) (lf 134702322573477)) (node (lf 100949364644899552838074382) (lf 7822320307239519846454) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 909415) (lf 6051171644292049518604) (lf 909415) (lf 909415))) (node (node (lf 12282159251) (lf 107215269134364) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 1144013269854748700) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777875) (lf 8265069196502723313736) (lf 1777875) (lf 1777875)) (node (lf 958569) (lf 792723703900438542) (lf 958569) (lf 958569))) (node (node (lf 1351717) (lf 864791194952532022) (lf 1351717) (lf 1351717)) (node (lf 864796144299327646) (lf 9297969747952281223198) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6241755165) (lf 116010289233956) (lf 6241755165) (lf 6241755165)) (node (lf 16913268928) (lf 801737501701455908) (lf 16913268928) (lf 16913268928))))) (node (node (node (node (lf 1106053) (lf 3391763) (lf 8560172045895129923620) (lf 1106053)) (node (lf 1035927981061849222) (lf 918841538850160698) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1614019) (lf 7527136360068471586846) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 1098994318696153126) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110512261111943) (lf 3457357) (lf 1062947380406353970) (lf 110512261111943)) (node (lf 32439284441139) (lf 1143997876691763224) (lf 32439284441139) (lf 32439284441139)) (node (lf 15772278987) (lf 7379535397975390371892) (lf 15772278987) (lf 15772278987)) (node (lf 860263) (lf 7674476113383164837896) (lf 860263) (lf 860263))) (node (node (lf 3422724115) (lf 107212584484888) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161190) (lf 7822338305145354944536) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510223437) (lf 9371810782835944980538) (lf 6510223437) (lf 6510223437)) (node (lf 202317522370640) (lf 792724803277864972) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 10671579275) (lf 819744752982736926) (lf 10671579275) (lf 10671579275)) (node (lf 4362575901) (lf 927847081589604380) (lf 4362575901) (lf 4362575901)) (node (lf 6510288969) (lf 950352988990685192) (lf 6510288969) (lf 6510288969)) (node (lf 16846315707) (lf 9003056021156922195982) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 872488965) (lf 3440927) (lf 1044931881714122790) (lf 872488965)) (node (lf 128104984289447) (lf 927848738507571264) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670172896167502018) (lf 9298113863140357341214) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 116011228856382) (lf 1876131) (lf 1876131))) (node (node (lf 10403029131) (lf 3318163) (lf 1098986073030033476) (lf 10403029131)) (node (lf 8929043885775664726162) (lf 7084306412609045069848) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306155323595) (lf 7822320306140008218676) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040960235) (lf 7231889363602151653384) (lf 16040960235) (lf 16040960235))) (node (node (lf 83417800140907063963435012) (lf 918817891968114712) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 434201) (lf 837756396002066460) (lf 434201) (lf 434201)) (node (lf 1728707) (lf 9298113878533520130106) (lf 1728707) (lf 1728707)) (node (lf 68727329169461) (lf 936845488912203788) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10551960982613777367054) (lf 1135014319085289502) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356244535) (lf 954876376337989660) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007691) (lf 116010289037324) (lf 1007691) (lf 1007691)) (node (lf 16980549853) (lf 1062946279015677972) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 13221601413) (lf 3195187) (lf 882802295396925482) (lf 13221601413)) (node (lf 128655344099490) (lf 954875282128011340) (lf 128655344099490) (lf 128655344099490)) (node (lf 8486430125394151096454) (lf 7600878305864728363048) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 1044951123972915250) (lf 7315693637) (lf 7315693637))) (node (node (lf 13758472331) (lf 3457393) (lf 8707800049377184710706) (lf 13758472331)) (node (lf 7852236853) (lf 9297969744653746339864) (lf 7852236853) (lf 7852236853)) (node (lf 8707800064226900869260) (lf 8264979114614571089974) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893005) (lf 8707709954294892953608) (lf 893005) (lf 893005))) (node (node (lf 1237015) (lf 107213658325020) (lf 1237015) (lf 1237015)) (node (lf 105016045559987) (lf 1008898681950502940) (lf 105016045559987) (lf 105016045559987)) (node (lf 9003002018649834406036) (lf 7822347334334842257472) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974963) (lf 8707718963693170966540) (lf 974963) (lf 974963))) (node (node (lf 1843353) (lf 1008905283517022260) (lf 1843353) (lf 1843353)) (node (lf 8523341879) (lf 7822176178857304195102) (lf 8523341879) (lf 8523341879)) (node (lf 1663131) (lf 950363984509779982) (lf 1663131) (lf 1663131)) (node (lf 17114783983) (lf 7674593222366639472676) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 7674701312056231444522) (lf 11208417415)) (node (lf 4228210727) (lf 1135030264486920288) (lf 4228210727) (lf 4228210727)) (node (lf 114912455598217) (lf 8265042157312772997160) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892455) (lf 1071979319612260414) (lf 1892455) (lf 1892455))) (node (node (lf 1171593) (lf 3391869) (lf 8781695117560772362300) (lf 1171593)) (node (lf 134702859460757) (lf 8264979098121896673304) (lf 134702859460757) (lf 134702859460757)) (node (lf 131405532717199) (lf 7822338321638029361206) (lf 131405532717199) (lf 131405532717199)) (node (lf 8523735143) (lf 8707502790911056789516) (lf 8523735143) (lf 8523735143))) (node (node (lf 6715326495144419672198) (lf 112163272884252) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9224227824150619963546) (lf 918834384642424860) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777815) (lf 8265069198701746569292) (lf 1777815) (lf 1777815)) (node (lf 8389615731) (lf 7674593210272011567118) (lf 8389615731) (lf 8389615731))) (node (node (lf 99517145063557) (lf 927848737836482614) (lf 99517145063557) (lf 99517145063557)) (node (lf 1144019871287656606) (lf 7379517371482252951582) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16980386013) (lf 950362886474530852) (lf 16980386013) (lf 16980386013)) (node (lf 3219847) (lf 936845490522816548) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 8781587017975575740452) (lf 1597573)) (node (lf 57727112241189) (lf 1135009371618508858) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 9298023791147809767454) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843417) (lf 950362886877184042) (lf 1843417) (lf 1843417))) (node (node (lf 110511187370117) (lf 3490127) (lf 936852088397889596) (lf 110511187370117)) (node (lf 92487031301390908245950482) (lf 6862900447727854010392) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1679437) (lf 8264979113515059462196) (lf 1679437) (lf 1679437)) (node (lf 7047028777) (lf 7674512142180183867400) (lf 7047028777) (lf 7047028777))) (node (node (lf 12013707411) (lf 878300893584719896) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 8265069170114444247064) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14027448525) (lf 8265042167208377647162) (lf 14027448525) (lf 14027448525)) (node (lf 16577896691) (lf 6567806579146423091212) (lf 16577896691) (lf 16577896691))) (node (node (lf 837756402512576650) (lf 878304192522305566) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8389107765) (lf 1144019866924613660) (lf 8389107765) (lf 8389107765)) (node (lf 5973286937) (lf 950362884595482632) (lf 5973286937) (lf 5973286937)) (node (lf 68727732084797) (lf 6936714443421567451156) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1409392645) (lf 3178789) (lf 7674692302657953431590) (lf 1409392645)) (node (lf 128104447385737) (lf 1008913531800387648) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670172895966150788) (lf 9372080983420424912926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 116012436815952) (lf 1892515) (lf 1892515))) (node (node (lf 11476787339) (lf 3473761) (lf 1062977067220303976) (lf 11476787339)) (node (lf 4094074931) (lf 7822176175558769311768) (lf 4094074931) (lf 4094074931)) (node (lf 130305886871693) (lf 9298077846437966217268) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846282987) (lf 846773496096194568) (lf 16846282987) (lf 16846282987))) (node (node (lf 99516071190675) (lf 954870333587488792) (lf 99516071190675) (lf 99516071190675)) (node (lf 335897) (lf 927828389891653660) (lf 335897) (lf 335897)) (node (lf 64327403610181) (lf 9372080998813587701818) (lf 64327403610181) (lf 64327403610181)) (node (lf 134706483601589) (lf 1098975075497836556) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12819095707) (lf 878307491728326696) (lf 12819095707) (lf 12819095707)) (node (lf 4362592311) (lf 1008922871206674460) (lf 4362592311) (lf 4362592311)) (node (lf 1827037) (lf 1004406080392364044) (lf 1827037) (lf 1827037)) (node (lf 16980353213) (lf 9002812830075578630164) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 7231862348606289805445) (lf 3178809) (lf 1071953479746830378) (lf 7231862348606289805445)) (node (lf 4093992997) (lf 1008918479804039244) (lf 4093992997) (lf 4093992997)) (node (lf 44535120437257) (lf 9371765736944066543656) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 950367286131720252) (lf 6778560549) (lf 6778560549))) (node (node (lf 2080497675) (lf 3309941) (lf 7674701321951836094524) (lf 2080497675)) (node (lf 33538661720085) (lf 7379517368183718068248) (lf 33538661720085) (lf 33538661720085)) (node (lf 1695823) (lf 7527136373262611120182) (lf 1695823) (lf 1695823)) (node (lf 1135037413930598604) (lf 8560145008904202862600) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2080563219) (lf 100066497314844) (lf 2080563219) (lf 2080563219)) (node (lf 103916399648923) (lf 837768490630152220) (lf 103916399648923) (lf 103916399648923)) (node (lf 974937) (lf 8265096213702441074752) (lf 974937) (lf 974937)) (node (lf 8523800631) (lf 8560226075896518934540) (lf 8523800631) (lf 8523800631))) (node (node (lf 303139) (lf 1135006073083625524) (lf 303139) (lf 303139)) (node (lf 106115691405471) (lf 6715425577628246376478) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321749) (lf 116010289102868) (lf 6510321749) (lf 6510321749)) (node (lf 17114833121) (lf 6936741473815424745508) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 40134926082057) (lf 3195205) (lf 9002866885365735079978) (lf 40134926082057)) (node (lf 7449600043) (lf 711652306021744664) (lf 7449600043) (lf 7449600043)) (node (lf 128107668971721) (lf 9371900844932887904296) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927751) (lf 1098994320709419076) (lf 7449927751) (lf 7449927751))) (node (node (lf 14027202703) (lf 3506557) (lf 9003083068043453907004) (lf 14027202703)) (node (lf 1098981675319574676) (lf 7527136356769936703512) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8781650092566125297806) (lf 8265069186607118663734) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144045712696983758) (lf 7674512144379207122956) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1677893641) (lf 123151745048604) (lf 1677893641) (lf 1677893641)) (node (lf 35738222026805) (lf 1135007169977434140) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827015) (lf 9298167931624653324364) (lf 1827015) (lf 1827015)) (node (lf 8523833451) (lf 855780695753605134) (lf 8523833451) (lf 8523833451))) (node (node (lf 1026913085091496068) (lf 1008906378532012067) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953575613) (lf 8264961087021922041886) (lf 12953575613) (lf 12953575613)) (node (lf 1135030266232471756) (lf 1044951123033391140) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3293443) (lf 1098975077108449316) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 9003074047650059616292) (lf 1597575)) (node (lf 2751766537) (lf 1144016570873266234) (lf 2751766537) (lf 2751766537)) (node (lf 97926681115943859833552900) (lf 9298059819944828796958) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 950373881993625642) (lf 942183) (lf 942183))) (node (node (lf 13490266249) (lf 3473749) (lf 1098981674983522364) (lf 13490266249)) (node (lf 133602945179827) (lf 7600770210677578252312) (lf 133602945179827) (lf 133602945179827)) (node (lf 59928820162573) (lf 7527136372163099492404) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108541542568) (lf 7231862342004387381256) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1220629) (lf 878301993096364056) (lf 1220629) (lf 1220629)) (node (lf 4362526745) (lf 9298113859841822457880) (lf 4362526745) (lf 4362526745)) (node (lf 123709085556937) (lf 7822338323837052616762) (lf 123709085556937) (lf 123709085556937)) (node (lf 16846315699) (lf 8560054939110678544396) (lf 16846315699) (lf 16846315699))) (node (node (lf 10478164998020038606868) (lf 918841536971112478) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 139101174472891) (lf 1008916274136809500) (lf 139101174472891) (lf 139101174472891)) (node (lf 14564368537) (lf 1004417075240370184) (lf 14564368537) (lf 14564368537)) (node (lf 14020088513050675216444) (lf 792727002838024212) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 9002857875967457067046) (lf 4630683653)) (node (lf 1044928033423917192) (lf 1144021520621748288) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6912860231) (lf 7379508369780556333096) (lf 6912860231) (lf 6912860231)) (node (lf 1990851) (lf 129756533489772) (lf 1990851) (lf 1990851))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 1099008063262589036) (lf 7453250302387237781643)) (node (lf 33538661834789) (lf 6715425574329711493144) (lf 33538661834789) (lf 33538661834789)) (node (lf 130306960662733) (lf 8265096207105371308084) (lf 130306960662733) (lf 130306960662733)) (node (lf 15772246187) (lf 1044931879700856840) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108257235077) (lf 1134990677303123992) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638710399019) (lf 1144001175226662940) (lf 34638710399019) (lf 34638710399019)) (node (lf 102762974726248130400632852) (lf 8265042170506912530496) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134705544077493) (lf 7010609501709550452748) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8191210140077751713934) (lf 878301994975412276) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823350956063) (lf 1144037459110920220) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810587) (lf 1044951121422778380) (lf 1810587) (lf 1810587)) (node (lf 14093884496544902529118) (lf 8707709960891962720276) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 9002812842170206535722) (lf 2617368583)) (node (lf 7315365931) (lf 1008919572671741987) (lf 7315365931) (lf 7315365931)) (node (lf 99135754527523827993837576) (lf 9371783751342576058408) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241477) (lf 1044951124644003900) (lf 15638241477) (lf 15638241477))) (node (node (lf 13892706443) (lf 3408249) (lf 9002866895261339729980) (lf 13892706443)) (node (lf 103915996995749) (lf 8264961083723387158552) (lf 103915996995749) (lf 103915996995749)) (node (lf 100949364644900102929465414) (lf 9298023804341949300790) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135037413930598604) (lf 8707800026287440527368) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10671562903) (lf 107214866432028) (lf 10671562903) (lf 10671562903)) (node (lf 105015911276699) (lf 927840484519739420) (lf 105015911276699) (lf 105015911276699)) (node (lf 974919) (lf 9371954901322555981888) (lf 974919) (lf 974919)) (node (lf 17114783927) (lf 8707908114877520871436) (lf 17114783927) (lf 17114783927))) (node (node (lf 1351843) (lf 1144013269854871604) (lf 1351843) (lf 1351843)) (node (lf 105015911309471) (lf 7527082316872943042590) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241820749) (lf 1044951121959649300) (lf 6241820749) (lf 6241820749)) (node (lf 17047716064) (lf 8560054952304818077732) (lf 17047716064) (lf 17047716064)))) (node (node (node (lf 79791760605869319544422404) (lf 3342661) (lf 8560226092389193351210) (lf 79791760605869319544422404)) (node (lf 7449403407) (lf 837753097467166744) (lf 7449403407) (lf 7449403407)) (node (lf 8560262138234951729288) (lf 7084369478396991160372) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 1062977070374420584) (lf 15638257863) (lf 15638257863))) (node (node (lf 1450125) (lf 3408255) (lf 8707800059272789360708) (lf 1450125)) (node (lf 1499191) (lf 9298023787849274884120) (lf 1499191) (lf 1499191)) (node (lf 44535523156041) (lf 9298167919530025418806) (lf 44535523156041) (lf 44535523156041)) (node (lf 139654017630414) (lf 6936714439023520940044) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10268876937) (lf 138549404860444) (lf 10268876937) (lf 10268876937)) (node (lf 4094124085) (lf 918836583665713180) (lf 4094124085) (lf 4094124085)) (node (lf 1630359) (lf 9371900865823608832078) (lf 1630359) (lf 1630359)) (node (lf 114248139091603013227069498) (lf 1098975075632054286) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 88859811120682653817520134) (lf 1135007169977540662) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581247) (lf 7379535385880762466334) (lf 1581247) (lf 1581247)) (node (lf 778271) (lf 1098994318561935396) (lf 778271) (lf 778271)) (node (lf 3178761) (lf 7010609514903689986084) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90119) (lf 3195149) (lf 8781496945983028166692) (lf 90119)) (node (lf 819747502366670982) (lf 864793393975787578) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1597507) (lf 9297996769550045495326) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 950362886608748582) (lf 1843297) (lf 1843297))) (node (node (lf 13490004103) (lf 3457353) (lf 8781695107665167712298) (lf 13490004103)) (node (lf 12953460905) (lf 954846689523630104) (lf 12953460905) (lf 12953460905)) (node (lf 13893214411) (lf 9297978767246163886132) (lf 13893214411) (lf 13893214411)) (node (lf 15503777959) (lf 792710509358055432) (lf 15503777959) (lf 15503777959))) (node (node (lf 14027202697) (lf 107215269134371) (lf 9003056057440805912656) (lf 14027202697)) (node (lf 105015642742935) (lf 9298059816646293913624) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510223439) (lf 7822284280641524072506) (lf 6510223439) (lf 6510223439)) (node (lf 7315726417) (lf 8707601870102859120652) (lf 7315726417) (lf 7315726417))) (node (node (lf 3959660571) (lf 810737553727979550) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 1144016568389681180) (lf 68723570860061) (lf 68723570860061)) (node (lf 5973385289) (lf 950336496316022792) (lf 5973385289) (lf 5973385289)) (node (lf 17114816755) (lf 9002857862773317533710) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1597587) (lf 3522845) (lf 855780697364217894) (lf 1597587)) (node (lf 92919941079177) (lf 918839888039215168) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111478853765) (lf 9371864810638310735902) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 116010423550002) (lf 1925349) (lf 1925349))) (node (node (lf 5033287691) (lf 3359067) (lf 936856486444400708) (lf 5033287691)) (node (lf 133603213631667) (lf 6641584554839210524696) (lf 133603213631667) (lf 133603213631667)) (node (lf 100344827939107644646129676) (lf 9371810779537410097204) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1925227) (lf 7674593206973476683784) (lf 1925227) (lf 1925227))) (node (node (lf 46732801155093) (lf 878307490654584856) (lf 46732801155093) (lf 46732801155093)) (node (lf 532533) (lf 756691601501437980) (lf 532533) (lf 532533)) (node (lf 696403) (lf 8265069188806141919290) (lf 696403) (lf 696403)) (node (lf 8389566517) (lf 846773496364630028) (lf 8389566517) (lf 8389566517))) (node (node (lf 10551960965571011592206) (lf 1008893184392585246) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138551351550138) (lf 1008918473160097820) (lf 138551351550138) (lf 138551351550138)) (node (lf 761931) (lf 1004392886252634124) (lf 761931) (lf 761931)) (node (lf 16980598973) (lf 882802293920530452) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 13221568645) (lf 3359023) (lf 801737502104109098) (lf 13221568645)) (node (lf 7181131819) (lf 1135017070347386952) (lf 7181131819) (lf 7181131819)) (node (lf 15503843527) (lf 7084369471799921393704) (lf 15503843527) (lf 15503843527)) (node (lf 7315726437) (lf 134155385307252) (lf 7315726437) (lf 7315726437))) (node (node (lf 5167489029) (lf 3375473) (lf 9002857882564526833714) (lf 5167489029)) (node (lf 64324987412501) (lf 7600869289869380583448) (lf 64324987412501) (lf 64324987412501)) (node (lf 130306960629901) (lf 7084387493895012302902) (lf 130306960629901) (lf 130306960629901)) (node (lf 893029) (lf 7231970428395444469768) (lf 893029) (lf 893029))) (node (node (lf 954862087250813074) (lf 1144021517937393688) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 94905178124558541550665754) (lf 900812289282998300) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134704470204565) (lf 8265060184905422045248) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298262528114529304756) (lf 8781496932788888633356) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1843359) (lf 927848737702264884) (lf 1843359) (lf 1843359)) (node (lf 8523341883) (lf 7084306415907579953182) (lf 8523341883) (lf 8523341883)) (node (lf 2056403) (lf 950352989393338382) (lf 2056403) (lf 2056403)) (node (lf 17114816759) (lf 9003056024455457079316) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 8707709972986590625834) (lf 10134610055)) (node (lf 7315365901) (lf 1008922877850550356) (lf 7315365901) (lf 7315365901)) (node (lf 110514274869385) (lf 8265006128515753967656) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 1071972722408276028) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722761) (lf 3219847) (lf 8707800054874742849596) (lf 9597722761)) (node (lf 134702322573461) (lf 7527109335172172431384) (lf 134702322573461) (lf 134702322573461)) (node (lf 131405666967751) (lf 8265042165009354391606) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735119) (lf 6272532573176966791180) (lf 8523735119) (lf 8523735119))) (node (node (lf 10671546503) (lf 109962102112284) (lf 10671546503) (lf 10671546503)) (node (lf 7010609527555859234970) (lf 837769590141796380) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827033) (lf 9298167929425630068808) (lf 1827033) (lf 1827033)) (node (lf 1693418338862825560) (lf 6936714440123032567822) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 3557105701) (lf 878307492667850806) (lf 3557105701) (lf 3557105701)) (node (lf 1144019871287689398) (lf 9371756724247253647390) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 8389369885) (lf 122607359000612) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 846773497975242788) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 8707745998485074772004) (lf 1138821)) (node (lf 1384489) (lf 927848738104918074) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 7600923336363444011038) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348688) (lf 116010289283114) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11342520453) (lf 3359055) (lf 1098976177425383474) (lf 11342520453)) (node (lf 63225878470707) (lf 6198817661073102192664) (lf 63225878470707) (lf 63225878470707)) (node (lf 13893197963) (lf 7527109350565335220276) (lf 13893197963) (lf 13893197963)) (node (lf 860261) (lf 792711608869699592) (lf 860261) (lf 860261))) (node (node (lf 82814444134824463330082835) (lf 734173610880778264) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1107989974220161174) (lf 9298077831044803428376) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510223433) (lf 7527172404258653405242) (lf 6510223433) (lf 6510223433)) (node (lf 202317522337872) (lf 6936723446222775697420) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 12550660251) (lf 878301993499017246) (lf 12550660251) (lf 12550660251)) (node (lf 8389140541) (lf 954868679756480540) (lf 8389140541) (lf 8389140541)) (node (lf 794713) (lf 116010289004552) (lf 794713) (lf 794713)) (node (lf 16846250171) (lf 6272631656766815633428) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409359877) (lf 3473695) (lf 1062946280223637542) (lf 1409359877)) (node (lf 128104447402121) (lf 954868685058244672) (lf 128104447402121) (lf 128104447402121)) (node (lf 7822338331541218279556) (lf 9371900839435329765406) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 122608298623038) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3375457) (lf 1044949474571255888) (lf 11476770955)) (node (lf 8929061900174174208146) (lf 7379454317788934766616) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 114912724082829) (lf 8265042163909842763828) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846266603) (lf 7674611221371986198536) (lf 16846266603) (lf 16846266603))) (node (node (lf 83418980840614172431630340) (lf 918841536568459288) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362412057) (lf 864777994168942620) (lf 4362412057) (lf 4362412057)) (node (lf 1990867) (lf 9371900854828492554298) (lf 1990867) (lf 1990867)) (node (lf 112434676543674628493180980) (lf 1044931879969292300) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 86441664369572064459407374) (lf 1144021518340046878) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592315) (lf 1008919572671741980) (lf 4362592315) (lf 4362592315)) (node (lf 614427) (lf 122607358803980) (lf 614427) (lf 614427)) (node (lf 16980549821) (lf 1071953478270435348) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 11074183301) (lf 3277107) (lf 936845490925469738) (lf 11074183301)) (node (lf 128654337392778) (lf 954875284275494988) (lf 128654337392778) (lf 128654337392778)) (node (lf 1646665) (lf 7822239234749645635624) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 1062965522482430002) (lf 7315693605) (lf 7315693605))) (node (node (lf 13758472325) (lf 3482023) (lf 9002947954557074407474) (lf 13758472325)) (node (lf 3557072917) (lf 9371756720948718764056) (lf 3557072917) (lf 3557072917)) (node (lf 8707854109071898132620) (lf 9297996782744185028662) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501005) (lf 8781496930589865377800) (lf 8389501005) (lf 8389501005))) (node (node (lf 2080579607) (lf 98959536447516) (lf 2080579607) (lf 2080579607)) (node (lf 105016045559979) (lf 1134999473395925020) (lf 105016045559979) (lf 105016045559979)) (node (lf 9002984002601856041108) (lf 8265069192104676802624) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1040503) (lf 8781505939988143390732) (lf 1040503) (lf 1040503))) (node (node (lf 15101075609) (lf 1008905279020490804) (lf 15101075609) (lf 15101075609)) (node (lf 69823216672799) (lf 8264898036627138740254) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056347) (lf 1062965520066510862) (lf 2056347) (lf 2056347)) (node (lf 17114783935) (lf 9002758795676143108132) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 8560145027595900534826) (lf 13356032135)) (node (lf 2886000655) (lf 1144037459110920227) (lf 2886000655) (lf 2886000655)) (node (lf 128107668906181) (lf 8265060171711282511912) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944167) (lf 950373883738456132) (lf 7449944167) (lf 7449944167))) (node (node (lf 11879440521) (lf 3416479) (lf 9003056046445689634876) (lf 11879440521)) (node (lf 134702322458773) (lf 9297996766251510611992) (lf 134702322458773) (lf 134702322458773)) (node (lf 131405532684431) (lf 9298077847537477845046) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735119) (lf 6051198665889813790732) (lf 8523735119) (lf 8523735119))) (node (node (lf 1253401) (lf 113262784528412) (lf 1253401) (lf 1253401)) (node (lf 9224218816401005428890) (lf 927841584031383580) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728711) (lf 8265096220299510841420) (lf 1728711) (lf 1728711)) (node (lf 8389615723) (lf 6936741461720796839950) (lf 8389615723) (lf 8389615723))) (node (node (lf 125906229469349) (lf 954863182198259747) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581121) (lf 7527091324072197799966) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 1004406082002976804) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 1044931881579905060) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 8707908128071660404772) (lf 1138823)) (node (lf 2751782921) (lf 1135009369000796218) (lf 2751782921) (lf 2751782921)) (node (lf 55531042054213) (lf 9371810767442782191646) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843409) (lf 1004406082405629994) (lf 1843409) (lf 1843409))) (node (node (lf 110512261111941) (lf 3375445) (lf 1044938479454978108) (lf 110512261111941)) (node (lf 92487031319405306755432466) (lf 7084261376612771282968) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 42336231399437) (lf 9297996781644673400884) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608430249) (lf 6272631650169745866760) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12013723795) (lf 819738698689306648) (lf 12013723795) (lf 12013723795)) (node (lf 4362526773) (lf 9298086838244058185752) (lf 4362526773) (lf 4362526773)) (node (lf 123709085573321) (lf 9298059835337991585850) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846332147) (lf 6936741460621285212172) (lf 16846332147) (lf 16846332147))) (node (node (lf 33537050976269) (lf 864780749256523806) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810909) (lf 918844280247222300) (lf 68723570810909) (lf 68723570810909)) (node (lf 729113) (lf 1004406080123928584) (lf 729113) (lf 729113)) (node (lf 68727329366077) (lf 8707601874500905631764) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 8560136018197622521894) (lf 2483134469)) (node (lf 128104984289417) (lf 1135012670153392192) (lf 128104984289417) (lf 128104984289417)) (node (lf 1630279) (lf 6715425583125804515368) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 122609506582608) (lf 1990891) (lf 1990891))) (node (node (lf 13624270987) (lf 3490145) (lf 1071984266475061352) (lf 13624270987)) (node (lf 3557187621) (lf 8264898033328603856920) (lf 3557187621) (lf 3557187621)) (node (lf 121510062301381) (lf 9371864822732938641460) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943819) (lf 855780695350951944) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108257235091) (lf 1008913529116033048) (lf 117108257235091) (lf 117108257235091)) (node (lf 11511056562061215858712) (lf 954849988058529820) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 64327135043605) (lf 7527172407557188288576) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 7674647252368028483596) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671546511) (lf 1008898681950502947) (lf 10671546511) (lf 10671546511)) (node (lf 35738356211743) (lf 1135023662652096540) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810643) (lf 950367282910494732) (lf 1810643) (lf 1810643)) (node (lf 139104664527037) (lf 7010609506107596963860) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1105927) (lf 3211577) (lf 1098975077511102506) (lf 1105927)) (node (lf 2885984269) (lf 1135019269370642508) (lf 2885984269) (lf 2885984269)) (node (lf 57729259970569) (lf 7084387486198430908456) (lf 57729259970569) (lf 57729259970569)) (node (lf 107598678076773038304034852) (lf 1004410481660166204) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 2080497671) (lf 3342709) (lf 8560145037491505184828) (lf 2080497671)) (node (lf 64325524299813) (lf 7527091320773662916632) (lf 64325524299813) (lf 64325524299813)) (node (lf 61028331806735) (lf 7600923349557583544374) (lf 61028331806735) (lf 61028331806735)) (node (lf 138554371817700) (lf 7674728314962298044424) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 2080563207) (lf 107214597963804) (lf 2080563207) (lf 2080563207)) (node (lf 103916399583387) (lf 864790088797028380) (lf 103916399583387) (lf 103916399583387)) (node (lf 729111) (lf 9298113881832055013440) (lf 729111) (lf 729111)) (node (lf 17114783987) (lf 8707800028486463782924) (lf 17114783987) (lf 17114783987))) (node (node (lf 319523) (lf 1135014320561684532) (lf 319523) (lf 319523)) (node (lf 140200686117051) (lf 6862999530218191224862) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321741) (lf 122607358869524) (lf 6510321741) (lf 6510321741)) (node (lf 17114833089) (lf 7010528450110397169700) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 9740061028098481635332) (lf 3227973) (lf 7674728333653995716650) (lf 9740061028098481635332)) (node (lf 7449436175) (lf 756688302966538264) (lf 7449436175) (lf 7449436175)) (node (lf 8560262142083443769540) (lf 9298167911833444024360) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927719) (lf 1062965524495695952) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155209) (lf 3539325) (lf 8560172060188781084734) (lf 1155209)) (node (lf 1098977826827436180) (lf 7600923333064909127704) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8781650092566125265038) (lf 8265096208204882935862) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139654017663206) (lf 6272631652368769122316) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10330573011789929414664) (lf 123156241842204) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575931) (lf 1144014369366392860) (lf 4362575931) (lf 4362575931)) (node (lf 2023647) (lf 9371954907919625748556) (lf 2023647) (lf 2023647)) (node (lf 8523833403) (lf 882802293517877262) (lf 8523833403) (lf 8523833403))) (node (node (lf 8412526037914533249156) (lf 1008906378532118582) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575613) (lf 9297978755151535980574) (lf 12953575613) (lf 12953575613)) (node (lf 794719) (lf 1044957720103157796) (lf 794719) (lf 794719)) (node (lf 3318163) (lf 6936777502612443775012) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3391773) (lf 9003083054849314373668) (lf 1204363)) (node (lf 7046766629) (lf 1144016568389754938) (lf 7046766629) (lf 7046766629)) (node (lf 117111747322053) (lf 9371846796239801221150) (lf 117111747322053) (lf 117111747322053)) (node (lf 843811) (lf 1044951123436044330) (lf 843811) (lf 843811))) (node (node (lf 110512261243017) (lf 3490133) (lf 1044939578966605886) (lf 110512261243017)) (node (lf 102816485367955) (lf 7822131139562495524888) (lf 102816485367955) (lf 102816485367955)) (node (lf 59928551661581) (lf 7600923348458071916596) (lf 59928551661581) (lf 59928551661581)) (node (lf 1049465172316979368) (lf 7674584199774221926408) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 46730922074131) (lf 837759151089598488) (lf 46730922074131) (lf 46730922074131)) (node (lf 532535) (lf 9371900836136794882072) (lf 532535) (lf 532535)) (node (lf 14027432137) (lf 8265060181606887161914) (lf 14027432137) (lf 14027432137)) (node (lf 9224480056519836713138) (lf 8707628891700623392780) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164998020038606860) (lf 927848736225869854) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 139100906021045) (lf 1135017065582231580) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101272265) (lf 1044951121154342920) (lf 15101272265) (lf 15101272265)) (node (lf 14020088513050138345532) (lf 6936741465019331723284) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 8781505954281794551846) (lf 4630814725)) (node (lf 1044931881915957384) (lf 918844288233209928) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 98531217785703672605851654) (lf 8264952085320225423400) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 129757338796140) (lf 1990819) (lf 1990819))) (node (node (lf 1155085) (lf 3309923) (lf 1099009162774216814) (lf 1155085)) (node (lf 33538661834773) (lf 6862999526919656341528) (lf 33538661834773) (lf 33538661834773)) (node (lf 130306155323533) (lf 9298113875234985246772) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 1062946278210371592) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136316053) (lf 1135014318682636312) (lf 117110136316053) (lf 117110136316053)) (node (lf 33539064487979) (lf 810740295393411100) (lf 33539064487979) (lf 33539064487979)) (node (lf 102762974708232082422267924) (lf 9298059838636526469184) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1135041812513980628) (lf 7231970430594467725324) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1302681) (lf 837768497676632116) (lf 1302681) (lf 1302681)) (node (lf 4228341815) (lf 1144052852273938460) (lf 4228341815) (lf 4228341815)) (node (lf 1827019) (lf 1062965519932293132) (lf 1827019) (lf 1827019)) (node (lf 14093884496544902398014) (lf 8781496937186935144468) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4764852231) (lf 3506491) (lf 7010609518202224869418) (lf 4764852231)) (node (lf 7315218445) (lf 1008919572671742019) (lf 7315218445) (lf 7315218445)) (node (lf 99135754527527676485877768) (lf 7379562412976084877352) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 1044957721713770556) (lf 15638241445) (lf 15638241445))) (node (node (lf 10671480967) (lf 3424633) (lf 7674728343549600366652) (lf 10671480967)) (node (lf 103915996995733) (lf 9297978751853001097240) (lf 103915996995733) (lf 103915996995733)) (node (lf 100948774286038799349235726) (lf 9371810780636921724982) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 138554371768524) (lf 8781587002582412951560) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 10268893319) (lf 105557411520540) (lf 10268893319) (lf 10268893319)) (node (lf 105015911211163) (lf 954862082686615580) (lf 105015911211163) (lf 105015911211163)) (node (lf 581655) (lf 7600977402648716738632) (lf 581655) (lf 581655)) (node (lf 16577781943) (lf 8781713105571002810380) (lf 16577781943) (lf 16577781943))) (node (node (lf 1368227) (lf 1144021519816441908) (lf 1368227) (lf 1368227)) (node (lf 140200551866551) (lf 7600869293167915466782) (lf 140200551866551) (lf 140200551866551)) (node (lf 8389369941) (lf 1062965520469164052) (lf 8389369941) (lf 8389369941)) (node (lf 17047716032) (lf 8707628904894762926116) (lf 17047716032) (lf 17047716032)))) (node (node (node (lf 9740205152083657170950) (lf 3342663) (lf 8707800044979138199594) (lf 9740205152083657170950)) (node (lf 7449600015) (lf 864774695634042904) (lf 7449600015) (lf 7449600015)) (node (lf 8560262142083443769480) (lf 7379517383576880857140) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 1071984262045827155) (lf 15638257831) (lf 15638257831))) (node (node (lf 1712269) (lf 3441023) (lf 9002947964452679057476) (lf 1712269)) (node (lf 4228309043) (lf 9371810764144247308312) (lf 4228309043) (lf 4228309043)) (node (lf 53331750412365) (lf 9371954895824997842998) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144045712696983758) (lf 7010501415318493364236) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14563877013) (lf 138551552344092) (lf 14563877013) (lf 14563877013)) (node (lf 33539064504349) (lf 927843783054671900) (lf 33539064504349) (lf 33539064504349)) (node (lf 2023575) (lf 9371954909019137376334) (lf 2023575) (lf 2023575)) (node (lf 17114833147) (lf 7010609502809062080526) (lf 17114833147) (lf 17114833147))) (node (node (lf 100616656707719) (lf 1135014320695902262) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953559217) (lf 7527109338470707314718) (lf 12953559217) (lf 12953559217)) (node (lf 1843423) (lf 1099000915631702052) (lf 1843423) (lf 1843423)) (node (lf 3211529) (lf 7231970443788607258660) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155659) (lf 3244301) (lf 9002857874867945439268) (lf 155659)) (node (lf 1035927981128999074) (lf 878307492936286266) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 565315) (lf 9371783745845017919518) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 1044951123167608870) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92919001325703) (lf 3490121) (lf 9003074050948594499626) (lf 92919001325703)) (node (lf 12886352040) (lf 1008889885857382424) (lf 12886352040) (lf 12886352040)) (node (lf 15772262603) (lf 9371765743541136310324) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 6936606350433440595976) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1712305) (lf 113262784528419) (lf 9003083094431732973676) (lf 1712305)) (node (lf 135802505322663) (lf 9371846792941266337816) (lf 135802505322663) (lf 135802505322663)) (node (lf 53331750395977) (lf 8265006138411358617658) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657385143260479568) (lf 8781388846397831544844) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 3959676955) (lf 878300893987373086) (lf 3959676955) (lf 3959676955)) (node (lf 4362575925) (lf 900825483422728220) (lf 4362575925) (lf 4362575925)) (node (lf 729173) (lf 1004379691844468744) (lf 729173) (lf 729173)) (node (lf 17114816747) (lf 8781587005880947834894) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 882802295128490022) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 918841539252813888) (lf 128104447402149) (lf 128104447402149)) (node (lf 125908377247941) (lf 8265069173412979130398) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 116011094638652) (lf 1990885) (lf 1990885))) (node (node (lf 5033517067) (lf 3391835) (lf 1044942877501489220) (lf 5033517067)) (node (lf 6863008549520194945170) (lf 6715371531134182948888) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100344827939109294114897932) (lf 7527172400960118521908) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8255283307) (lf 792727002032717832) (lf 8255283307) (lf 8255283307))) (node (node (lf 46731190509573) (lf 900827138058944536) (lf 46731190509573) (lf 46731190509573)) (node (lf 3557105689) (lf 810734797835190300) (lf 3557105689) (lf 3557105689)) (node (lf 679955) (lf 9298086856935755857978) (lf 679955) (lf 679955)) (node (lf 7852564565) (lf 855780695619387404) (lf 7852564565) (lf 7852564565))) (node (node (lf 10551960982613777399830) (lf 1008913529518686238) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 138551351550132) (lf 1135019264605519900) (lf 138551351550132) (lf 138551351550132)) (node (lf 1007709) (lf 950350790235832332) (lf 1007709) (lf 1007709)) (node (lf 139105067245805) (lf 936845489449074708) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 10000375941) (lf 3457327) (lf 846773498377895978) (lf 10000375941)) (node (lf 129205167022219) (lf 1144024269602144328) (lf 129205167022219) (lf 129205167022219)) (node (lf 13893165191) (lf 7379517376979811090472) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 950362887414054962) (lf 7047258181) (lf 7047258181))) (node (node (lf 5167620109) (lf 3408241) (lf 8707718984583891894322) (lf 5167620109)) (node (lf 4094074917) (lf 7822230218754297856024) (lf 4094074917) (lf 4094074917)) (node (lf 8707854109071898132676) (lf 7379535399074901999670) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501005) (lf 7674692286165279014920) (lf 8389501005) (lf 8389501005))) (node (node (lf 954862087049461892) (lf 107212987154460) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124558541550600218) (lf 918826688060915740) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003002018649834406084) (lf 9298077853035035983936) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041811574325428) (lf 7674701295563557027852) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 15101075615) (lf 954870335466537012) (lf 15101075615) (lf 15101075615)) (node (lf 69823216705567) (lf 7379454321087469649950) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728667) (lf 116010289053710) (lf 1728667) (lf 1728667)) (node (lf 17114816751) (lf 792724804888477732) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 8781496949281563050026) (lf 11208351879)) (node (lf 1351139265865924644) (lf 1135023667417153620) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 128107132035271) (lf 9298023796645367906344) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547813) (lf 1098994320172548156) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171597) (lf 3244411) (lf 8781587031169715273788) (lf 1171597)) (node (lf 103915996881045) (lf 7600896311467144855576) (lf 103915996881045) (lf 103915996881045)) (node (lf 131405532717255) (lf 9298059833138968330294) (lf 131405532717255) (lf 131405532717255)) (node (lf 1040495) (lf 792711609138135052) (lf 1040495) (lf 1040495))) (node (node (lf 12282224791) (lf 109964249595932) (lf 12282224791) (lf 12282224791)) (node (lf 9224227824150620029098) (lf 864791188308672540) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777863) (lf 9371954905720602493000) (lf 1777863) (lf 1777863)) (node (lf 2056315) (lf 8707601871202370748430) (lf 2056315) (lf 2056315))) (node (node (lf 6778298373) (lf 900827140072210486) (lf 6778298373) (lf 6778298373)) (node (lf 9371810785588751548574) (lf 6863008537417445982238) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15101305045) (lf 950357388916310052) (lf 15101305045) (lf 15101305045)) (node (lf 3187075) (lf 855780697230000164) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 8560226089090658467876) (lf 1204357)) (node (lf 2751782949) (lf 1008913531397734458) (lf 2751782949) (lf 2751782949)) (node (lf 1663171) (lf 7822284265248361283614) (lf 1663171) (lf 1663171)) (node (lf 1585320401457315920) (lf 122607359049770) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13490004101) (lf 3440975) (lf 855787295105073212) (lf 13490004101)) (node (lf 92484965266054652776169490) (lf 6641539518842936737816) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 15772246155) (lf 7600896326860307644468) (lf 15772246155) (lf 15772246155)) (node (lf 860233) (lf 7674485120582419595272) (lf 860233) (lf 860233))) (node (node (lf 10134659219) (lf 878288798956634136) (lf 10134659219) (lf 10134659219)) (node (lf 1107986125593821334) (lf 9371864807339775852568) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 114912858317001) (lf 7600959380553625829434) (lf 114912858317001) (lf 114912858317001)) (node (lf 202317388120144) (lf 7674593209172499939340) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 12550627475) (lf 837756396002107422) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311901) (lf 1008911876090232860) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510288921) (lf 122607358771208) (lf 6510288921) (lf 6510288921)) (node (lf 9372081034555501134010) (lf 792723704303091732) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 2483101701) (lf 3490079) (lf 6936777503711955402790) (lf 2483101701)) (node (lf 97318121808009) (lf 954870336271843392) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412634141899923931268) (lf 9298167906335885885470) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 116011631509572) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3408225) (lf 1062963873080770640) (lf 13624254603)) (node (lf 8929061901273685835922) (lf 7527028270378879615000) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 130305886871749) (lf 7822338320538517733428) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 8560054936911655288840) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980840616371454885892) (lf 927848735823216664) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 532521) (lf 900806791724777500) (lf 532521) (lf 532521)) (node (lf 1728659) (lf 9298167921729048674362) (lf 1728659) (lf 1728659)) (node (lf 139104664576213) (lf 1062946278478807052) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671579287) (lf 878301994170105896) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244511) (lf 1135020364117164060) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007643) (lf 950357387305697292) (lf 1007643) (lf 1007643)) (node (lf 16980484317) (lf 1098975076034707476) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 13221666949) (lf 3309875) (lf 1044931881982558250) (lf 13221666949)) (node (lf 1053944578863022218) (lf 1008918473160097827) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 40136939708425) (lf 8264961092519480180776) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 1098994319501459506) (lf 7852564549) (lf 7852564549))) (node (node (lf 112159649513604) (lf 3506545) (lf 9003074055346641010738) (lf 112159649513604)) (node (lf 7852171301) (lf 6863008534118911098904) (lf 7852171301) (lf 7852171301)) (node (lf 8707854107422429315212) (lf 9371783759039157452854) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 7231979435594699227144) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1677910023) (lf 98966985670684) (lf 1677910023) (lf 1677910023)) (node (lf 105016045559963) (lf 1144006672784883740) (lf 105016045559963) (lf 105016045559963)) (node (lf 9003002017000365523092) (lf 9298086860234290741312) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974951) (lf 9002866868873060663308) (lf 974951) (lf 974951))) (node (node (lf 1843393) (lf 1008913530995081268) (lf 1843393) (lf 1843393)) (node (lf 8523341855) (lf 9297915704756752678942) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956932425629850) (lf 950350790772703252) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114718399) (lf 792727003911766052) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 8707718980185845383210) (lf 7305658333200028598407)) (node (lf 7449436199) (lf 1144037459110920259) (lf 7449436199) (lf 7449436199)) (node (lf 119310502109321) (lf 9371864816135868874792) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274567) (lf 1044951125180874820) (lf 7047274567) (lf 7047274567))) (node (node (lf 1450127) (lf 3441021) (lf 8781713131959281877052) (lf 1450127)) (node (lf 846776247694688404) (lf 9371783742546483036184) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8781650092566125297862) (lf 9371864823832450269238) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485263) (lf 792714907673067532) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1677910037) (lf 116559171977244) (lf 1677910037) (lf 1677910037)) (node (lf 9224227823600260169882) (lf 954863182198259740) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023635) (lf 9298113888429124780108) (lf 2023635) (lf 2023635)) (node (lf 8389615675) (lf 7674611224670521081870) (lf 8389615675) (lf 8389615675))) (node (node (lf 810740302977712260) (lf 954863182198366262) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 4362592317) (lf 7600878300367170224158) (lf 4362592317) (lf 4362592317)) (node (lf 16980353237) (lf 950373881590972452) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 1062946280089419812) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 8781695104366632828964) (lf 1204359)) (node (lf 7046766631) (lf 1135014320964337722) (lf 7046766631) (lf 7046766631)) (node (lf 97926681079912863791333380) (lf 7822320294045380313118) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 950363986388828202) (lf 843877) (lf 843877))) (node (node (lf 11342651529) (lf 3391829) (lf 1062952877964492860) (lf 11342651529)) (node (lf 102816619602099) (lf 7379409281792660979736) (lf 102816619602099) (lf 102816619602099)) (node (lf 59928820162629) (lf 9371783757939645825076) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108474212521) (lf 792723703497785352) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12013756563) (lf 819744752580083736) (lf 12013756563) (lf 12013756563)) (node (lf 3691421721) (lf 9371873814539030609944) (lf 3691421721) (lf 3691421721)) (node (lf 14027448521) (lf 9371846811632964010042) (lf 14027448521) (lf 14027448521)) (node (lf 16443662515) (lf 7010528436916257636364) (lf 16443662515) (lf 16443662515))) (node (node (lf 10478020865789331144716) (lf 878307491057238046) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107741) (lf 927851479636181020) (lf 8389107741) (lf 8389107741)) (node (lf 15101272277) (lf 950363984107126792) (lf 15101272277) (lf 15101272277)) (node (lf 14020088513050675347548) (lf 8781388850795878055956) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 8707709970787567370278) (lf 4630618117)) (node (lf 792726454291169416) (lf 1135014321366990912) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5302198343) (lf 6862999535715749363752) (lf 5302198343) (lf 5302198343)) (node (lf 1925315) (lf 127557510234216) (lf 1925315) (lf 1925315))) (node (node (lf 11476885643) (lf 3514795) (lf 1099005864239333480) (lf 11476885643)) (node (lf 3557187605) (lf 9297915701458217795608) (lf 3557187605) (lf 3557187605)) (node (lf 130306155323589) (lf 7822347327737772490804) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 882802293115224072) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136283283) (lf 1134990677302861848) (lf 117110136283283) (lf 117110136283283)) (node (lf 1531963) (lf 1008893184392282140) (lf 1531963) (lf 1531963)) (node (lf 102762974726248130400632900) (lf 7600959383852160712768) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461493) (lf 8707664920497642422284) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12819095695) (lf 1008898681950724136) (lf 12819095695) (lf 12819095695)) (node (lf 4362592287) (lf 1144030862041055260) (lf 4362592287) (lf 4362592287)) (node (lf 1810635) (lf 950373879980359692) (lf 1810635) (lf 1810635)) (node (lf 9335178535360133824700) (lf 7674692292762348781588) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1006706695) (lf 3277113) (lf 6936777505910978658346) (lf 1006706695)) (node (lf 7315218469) (lf 1144026468625399884) (lf 7315218469) (lf 7315218469)) (node (lf 57729796874249) (lf 8264979106917989695528) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 1004417078730031164) (lf 15906709733) (lf 15906709733))) (node (node (lf 5301854223) (lf 3252619) (lf 8707718990081450033212) (lf 5301854223)) (node (lf 64325524299797) (lf 7600878297068635340824) (lf 64325524299797) (lf 64325524299797)) (node (lf 43435743043599) (lf 7822284278442500816950) (lf 43435743043599) (lf 43435743043599)) (node (lf 130307833233612) (lf 8707745983091911983112) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 3691241495) (lf 102258473984028) (lf 3691241495) (lf 3691241495)) (node (lf 138001394393259) (lf 900818886352863260) (lf 138001394393259) (lf 138001394393259)) (node (lf 680007) (lf 9371900858127027437632) (lf 680007) (lf 680007)) (node (lf 16577880247) (lf 8781587004781436207116) (lf 16577880247) (lf 16577880247))) (node (node (lf 352291) (lf 1144013269854748707) (lf 352291) (lf 352291)) (node (lf 106115691372703) (lf 7084360459103108497438) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389402717) (lf 950362885400789012) (lf 8389402717) (lf 8389402717)) (node (lf 17114603713) (lf 7231889378995314442276) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 9740205143286557491204) (lf 3260741) (lf 8560172049193664806954) (lf 9740205143286557491204)) (node (lf 4228177935) (lf 810731499300290584) (lf 4228177935) (lf 4228177935)) (node (lf 7969930299079227113608) (lf 9371954888128416448552) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 1062972121565462608) (lf 16040927463) (lf 16040927463))) (node (node (lf 11879424137) (lf 3359103) (lf 8707800055974254477374) (lf 11879424137)) (node (lf 9002857884217955877012) (lf 7822284261949826400280) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8781650092016033906830) (lf 9298113876334496874550) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131407344877774) (lf 792723703766220812) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10268893333) (lf 123151745310748) (lf 10268893333) (lf 10268893333)) (node (lf 35738222026781) (lf 864793387331960860) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826967) (lf 9372081008709192351820) (lf 1826967) (lf 1826967)) (node (lf 8255332411) (lf 1062946278613024782) (lf 8255332411) (lf 8255332411))) (node (node (lf 1026919682161262724) (lf 1008913531129298998) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575601) (lf 9371765731446508404766) (lf 12953575601) (lf 12953575601)) (node (lf 778319) (lf 1062965521542905892) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 8707664933691781955620) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335435) (lf 3440925) (lf 792727004045983782) (lf 1335435)) (node (lf 57727112224777) (lf 1144021520219095098) (lf 57727112224777) (lf 57727112224777)) (node (lf 125907840344261) (lf 7822338308443889827870) (lf 125907840344261) (lf 125907840344261)) (node (lf 942147) (lf 1062965521945559082) (lf 942147) (lf 942147))) (node (node (lf 7379454317793297612932) (lf 3539285) (lf 1062953977476120638) (lf 7379454317793297612932)) (node (lf 133603213615283) (lf 8264852997332330070040) (lf 133603213615283) (lf 133603213615283)) (node (lf 100344827939109294114947140) (lf 7822284277342989189172) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1049465172316979368) (lf 8560027915313891016712) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 46731190509587) (lf 878304192119652376) (lf 46731190509587) (lf 46731190509587)) (node (lf 450601) (lf 9298167903037351002136) (lf 450601) (lf 450601)) (node (lf 15101206733) (lf 9298077849736501100602) (lf 15101206733) (lf 15101206733)) (node (lf 2007157) (lf 8781415867995595816972) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663780156267462668) (lf 954870333990141982) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 139101174472885) (lf 1144024264971190300) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101272217) (lf 1098994316682887176) (lf 15101272217) (lf 15101272217)) (node (lf 14020088509751603462204) (lf 8781415872393642328084) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 9463472261) (lf 3260711) (lf 8560226090190170095654) (lf 9463472261)) (node (lf 1044931881915941000) (lf 927851487487967304) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 13893181639) (lf 9297969753449839362088) (lf 13893181639) (lf 13893181639)) (node (lf 1597603) (lf 130856045117550) (lf 1597603) (lf 1597603))) (node (node (lf 1946263563) (lf 3342691) (lf 7010609522600271380530) (lf 1946263563)) (node (lf 64325524299827) (lf 7084360455804573614104) (lf 64325524299827) (lf 64325524299827)) (node (lf 130306960629957) (lf 9371900851529957670964) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 1098975075229401096) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283269) (lf 1143997876691820568) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576115755) (lf 819747494782369820) (lf 34638576115755) (lf 34638576115755)) (node (lf 121510599237781) (lf 9371846814931498893376) (lf 121510599237781) (lf 121510599237781)) (node (lf 1135041812513980596) (lf 7674692288364302270476) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12953313433) (lf 864790095440904244) (lf 12953313433) (lf 12953313433)) (node (lf 34638576148511) (lf 6641584558137745408030) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056415) (lf 1062972117002059788) (lf 2056415) (lf 2056415)) (node (lf 14093884496544365527102) (lf 9002857866071852417044) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 9597689991) (lf 3522875) (lf 7231970447087142141994) (lf 9597689991)) (node (lf 4093943821) (lf 1008919579315667022) (lf 4093943821) (lf 4093943821)) (node (lf 99135754527527676485861384) (lf 7527136365566029725736) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443613413) (lf 1062952873400885308) (lf 16443613413) (lf 16443613413))) (node (node (lf 13892706439) (lf 3449251) (lf 8560172059089269456956) (lf 13892706439)) (node (lf 134702859460787) (lf 9371765728147973521432) (lf 134702859460787) (lf 134702859460787)) (node (lf 100949364644900102929465358) (lf 7527172402059630149686) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 9002947931467330224136) (lf 1957999) (lf 1957999))) (node (node (lf 12282175639) (lf 105564055535644) (lf 12282175639) (lf 12282175639)) (node (lf 138001528610987) (lf 1008905279020367900) (lf 138001528610987) (lf 138001528610987)) (node (lf 974871) (lf 8265060189303468556360) (lf 974871) (lf 974871)) (node (lf 1144050111280365750) (lf 9003074034455920082956) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1400995) (lf 837769597188259894) (lf 1400995) (lf 1400995)) (node (lf 140200551866527) (lf 7822230222052832739358) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241820701) (lf 1098994317488193556) (lf 6241820701) (lf 6241820701)) (node (lf 139654889996480) (lf 8781415881189735350308) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 9740205152083657170948) (lf 3375433) (lf 8781587021274110623786) (lf 9740205152083657170948)) (node (lf 1360147564766511142) (lf 900803493189877784) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 8560262142083443753096) (lf 7527091336166825705524) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 1099005866588143720) (lf 16040911047) (lf 16040911047))) (node (node (lf 14027202701) (lf 3473791) (lf 8707908145663846449220) (lf 14027202701)) (node (lf 3691405351) (lf 7527172385566955733016) (lf 3691405351) (lf 3691405351)) (node (lf 5436465229) (lf 7379562422871689527354) (lf 5436465229) (lf 5436465229)) (node (lf 7449976937) (lf 7231862344203410636812) (lf 7449976937) (lf 7449976937))) (node (node (lf 972861642219094152) (lf 139648916504604) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 68723570860085) (lf 954865381221548060) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076798002143725928598) (lf 9298167936022699835476) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980599027) (lf 7674692289463813898254) (lf 16980599027) (lf 16980599027))) (node (node (lf 127005875314855) (lf 1144014369366392867) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953559217) (lf 7600896314765679738910) (lf 12953559217) (lf 12953559217)) (node (lf 1827023) (lf 950352991003951142) (lf 1827023) (lf 1827023)) (node (lf 3260681) (lf 7674692301558441803812) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3358995) (lf 8707718976887310499876) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 900827140340645946) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 581699) (lf 7379562407478526738462) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 1062965521677123622) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187370119) (lf 3391821) (lf 846774598292176946) (lf 110511187370119)) (node (lf 1466419) (lf 1134990677302804504) (lf 1466419) (lf 1466419)) (node (lf 13758980235) (lf 7084387492795500675124) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 7231754255613330292744) (lf 1908841) (lf 1908841))) (node (node (lf 936845489046913160) (lf 89620398440472) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 855784546461073558) (lf 7600977376260437671960) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5436448841) (lf 9298023806540972556346) (lf 5436448841) (lf 5436448841)) (node (lf 202317522370664) (lf 9002749775282748817420) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 10671579283) (lf 819741997224189982) (lf 10671579283) (lf 10671579283)) (node (lf 35738221977629) (lf 918839882200645660) (lf 35738221977629) (lf 35738221977629)) (node (lf 5973385241) (lf 950340894362599432) (lf 5973385241) (lf 5973385241)) (node (lf 17114816699) (lf 9002947934765865107470) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1089541) (lf 3408159) (lf 936845490657034278) (lf 1089541)) (node (lf 97318121824393) (lf 927847087293972544) (lf 97318121824393) (lf 97318121824393)) (node (lf 117111747289221) (lf 8265096195010743402526) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 122608164405308) (lf 1876163) (lf 1876163))) (node (node (lf 9597722763) (lf 3490139) (lf 1062957276011003972) (lf 9597722763)) (node (lf 8929061901273753084066) (lf 6862945483724127797272) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 114912724082885) (lf 7600959377255090946100) (lf 114912724082885) (lf 114912724082885)) (node (lf 7181262891) (lf 6936741458422261956616) (lf 7181262891) (lf 7181262891))) (node (node (lf 46732801187861) (lf 918817891967852568) (lf 46732801187861) (lf 46732801187861)) (node (lf 434217) (lf 819741997224149020) (lf 434217) (lf 434217)) (node (lf 1745107) (lf 8265096210403906191418) (lf 1745107) (lf 1745107)) (node (lf 7852433461) (lf 882802293383659532) (lf 7852433461) (lf 7852433461))) (node (node (lf 10551960982613777399822) (lf 1134996726899245086) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 1144026463994478620) (lf 1564735) (lf 1564735)) (node (lf 761883) (lf 950352989259120652) (lf 761883) (lf 761883)) (node (lf 16980549869) (lf 1044931880506163220) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 11074117765) (lf 3162419) (lf 855780697632653354) (lf 11074117765)) (node (lf 102266058326154) (lf 927853686511222860) (lf 102266058326154) (lf 102266058326154)) (node (lf 15503777927) (lf 7527091329569755938856) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 950367285460631602) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887797112474035109892) (lf 3441009) (lf 8781505960878864318514) (lf 9887797112474035109892)) (node (lf 4094074901) (lf 8264952076524132401176) (lf 4094074901) (lf 4094074901)) (node (lf 8117504253868195217548) (lf 7527109351664846848054) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1024109) (lf 8560136001704948105224) (lf 1024109) (lf 1024109))) (node (node (lf 954862087250813060) (lf 92369915805724) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 94905178115550791936065562) (lf 954855485616750620) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8117540287063797563540) (lf 9371864829330008408128) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 8560145011103226118156) (lf 2023543) (lf 2023543))) (node (node (lf 1581209) (lf 1008905279020367907) (lf 1581209) (lf 1581209)) (node (lf 4228309023) (lf 7527028273677414498334) (lf 4228309023) (lf 4228309023)) (node (lf 2056395) (lf 122607358820366) (lf 2056395) (lf 2056395)) (node (lf 17114816703) (lf 6936723459416915230756) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 9002857878166480322602) (lf 13355835527)) (node (lf 1351139265865924620) (lf 1144030866671910996) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 128107132035269) (lf 9371810772940340330536) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 1071972722542493758) (lf 15369543845) (lf 15369543845))) (node (node (lf 11879440525) (lf 3375485) (lf 8707908141265799938108) (lf 11879440525)) (node (lf 134702859460773) (lf 7822257240352062128152) (lf 134702859460773) (lf 134702859460773)) (node (lf 113813078204559) (lf 9371846809433940754486) (lf 113813078204559) (lf 113813078204559)) (node (lf 909391) (lf 6936615359831718608908) (lf 909391) (lf 909391))) (node (node (lf 12282159239) (lf 112161125400604) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029082) (lf 900819985864507420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2023641) (lf 7822347340931912024140) (lf 2023641) (lf 2023641)) (node (lf 8523849851) (lf 6936723447322287325198) (lf 8523849851) (lf 8523849851))) (node (node (lf 88255274414891845003001860) (lf 918841538581725238) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1144019871287689374) (lf 7084369466302363254814) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15101305037) (lf 1004400584444756004) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 882802294994272292) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 8707800041680603316260) (lf 1335429)) (node (lf 22542605918217) (lf 1135009369000722467) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 8265006123018195828766) (lf 1613893) (lf 1613893)) (node (lf 1843421) (lf 950357389318963242) (lf 1843421) (lf 1843421))) (node (node (lf 92919001325701) (lf 3457359) (lf 882808892869345340) (lf 92919001325701)) (node (lf 92487031319406406334308386) (lf 6715326495137909162008) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8634004080183119200394) (lf 7822257255745224917044) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 860201) (lf 792714907404632072) (lf 860201) (lf 860201))) (node (node (lf 10403094675) (lf 810737553325326360) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220062870) (lf 7822347312344609701912) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709085573325) (lf 7822320309438543102010) (lf 123709085573325) (lf 123709085573325)) (node (lf 7852679219) (lf 792727002301153292) (lf 7852679219) (lf 7852679219))) (node (node (lf 12550627467) (lf 837759151492251678) (lf 12550627467) (lf 12550627467)) (node (lf 4094074909) (lf 1135012667535654940) (lf 4094074909) (lf 4094074909)) (node (lf 729161) (lf 950357387037261832) (lf 729161) (lf 729161)) (node (lf 2072701) (lf 6567779561946705330196) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630585349) (lf 3522847) (lf 7010609516003201613862) (lf 4630585349)) (node (lf 128104984289445) (lf 1008911880586788928) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412670170696942895236) (lf 9371954882630858309662) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 122608701276228) (lf 1892547) (lf 1892547))) (node (node (lf 10403045515) (lf 3440993) (lf 1071971072335528016) (lf 10403045515)) (node (lf 1482805) (lf 7600815246673852039192) (lf 1482805) (lf 1482805)) (node (lf 112713566560397) (lf 8265060178308352278580) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 8707628889501600137224) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840616371656237060) (lf 954852741401444376) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 532505) (lf 918821190502694940) (lf 532505) (lf 532505)) (node (lf 1744981) (lf 9371954898024021098554) (lf 1744981) (lf 1744981)) (node (lf 139104664576181) (lf 1071953477733564428) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671579279) (lf 864783498371137576) (lf 10671579279) (lf 10671579279)) (node (lf 69823350956091) (lf 1144027563506122780) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608356753915930) (lf 950362884863918092) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980484285) (lf 6936777493816350752788) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 13221798021) (lf 3326259) (lf 1062946280492073002) (lf 13221798021)) (node (lf 1053944578863022218) (lf 1008918473160097859) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 57729796874309) (lf 9297978760649094119464) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 1099000916571226162) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 3277173) (lf 9003083062545895768114) (lf 1171471)) (node (lf 7852171285) (lf 7084369463003828371480) (lf 7852171285) (lf 7852171285)) (node (lf 8707854109071898083468) (lf 7379562420672666271798) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 7674701293364533772296) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3691192343) (lf 107214463729692) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648939) (lf 819754091852234780) (lf 103916399648939) (lf 103916399648939)) (node (lf 729159) (lf 9371873836529263165504) (lf 729159) (lf 729159)) (node (lf 974903) (lf 7674728317161321299980) (lf 974903) (lf 974903))) (node (node (lf 123158188507288) (lf 1135006070465789987) (lf 123158188507288) (lf 123158188507288)) (node (lf 106115691405495) (lf 9371702681051725103134) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810525) (lf 950352989795991572) (lf 1810525) (lf 1810525)) (node (lf 9408965512754617893054) (lf 6567806592340562624548) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1122313) (lf 3178821) (lf 8781505956480817807402) (lf 1122313)) (node (lf 4228210703) (lf 1144037463741677664) (lf 4228210703) (lf 4228210703)) (node (lf 128106595131529) (lf 8265096200508301541416) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 1062965523690389572) (lf 7047274535) (lf 7047274535))) (node (node (lf 1712271) (lf 3473789) (lf 9003074060844199149628) (lf 1712271)) (node (lf 1098981675319574692) (lf 7379562404179991855128) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8191291231262545068174) (lf 7822347328837284118582) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773452495) (lf 6936642381429482881036) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1677910025) (lf 116561319460892) (lf 1677910025) (lf 1677910025)) (node (lf 1548349) (lf 1008906378532012060) (lf 1548349) (lf 1548349)) (node (lf 1728663) (lf 9371900864724097204300) (lf 1728663) (lf 1728663)) (node (lf 8523833459) (lf 846773496498847758) (lf 8523833459) (lf 8523833459))) (node (node (lf 1026919682362613922) (lf 954870335600754742) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 175926223028284) (lf 7822239229252087496734) (lf 175926223028284) (lf 175926223028284)) (node (lf 16980353229) (lf 1004417077119418404) (lf 16980353229) (lf 16980353229)) (node (lf 3285391) (lf 1071953479344177188) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3424537) (lf 8781713118765142343716) (lf 1335431)) (node (lf 57727112241161) (lf 1144016568389681187) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115941660810297348) (lf 8265042151815214858270) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827459) (lf 950367284923760682) (lf 827459) (lf 827459))) (node (node (lf 13490135177) (lf 3424597) (lf 1071960077219250236) (lf 13490135177)) (node (lf 100617462112403) (lf 7526983234382605828120) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535388872717) (lf 7379562419573154644020) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541542600) (lf 6936714436824497684488) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7748434236364146507923) (lf 819738699561877528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 450613) (lf 8265096191712208519192) (lf 450613) (lf 450613)) (node (lf 15101206735) (lf 7600977394952135344186) (lf 15101206735) (lf 15101206735)) (node (lf 16577880243) (lf 7674611223571009454092) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478164980977407000588) (lf 900827138461597726) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115557187765) (lf 954873077803057180) (lf 106115557187765) (lf 106115557187765)) (node (lf 14564368585) (lf 950373879711924232) (lf 14564368585) (lf 14564368585)) (node (lf 14020088513050675347516) (lf 9002749779680795328532) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2483200005) (lf 3326245) (lf 8781496947082539794470) (lf 2483200005)) (node (lf 1044931881915957412) (lf 1144019869408149568) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 4899528711) (lf 7084360464600666636328) (lf 4899528711) (lf 4899528711)) (node (lf 1925283) (lf 127558315540584) (lf 1925283) (lf 1925283))) (node (node (lf 13624500363) (lf 3539297) (lf 1071986465498316908) (lf 13624500363)) (node (lf 7852171315) (lf 9371702677753190219800) (lf 7852171315) (lf 7852171315)) (node (lf 114912724033677) (lf 8265069185507607035956) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846250155) (lf 936845488643768328) (lf 16846250155) (lf 16846250155))) (node (node (lf 99516071190661) (lf 1134996726496591896) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638710399027) (lf 1134993975837704220) (lf 34638710399027) (lf 34638710399027)) (node (lf 102762089264516544363790356) (lf 7822320312737077985344) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664330421) (lf 9002812825677532119052) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 105014031999119) (lf 819754099167117364) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523358271) (lf 1135030259721961500) (lf 8523358271) (lf 8523358271)) (node (lf 2056413) (lf 1004417075508805644) (lf 2056413) (lf 2056413)) (node (lf 2089087) (lf 8560136008302017871892) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 8707664936990316838954) (lf 2617319431)) (node (lf 4093992973) (lf 954876383787122766) (lf 4093992973) (lf 4093992973)) (node (lf 99135754527527676485877828) (lf 9297996775047603634216) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 1044938474622967868) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671480971) (lf 3375481) (lf 8781505966376422457404) (lf 10671480971)) (node (lf 64324987297813) (lf 7822239225953552613400) (lf 64324987297813) (lf 64324987297813)) (node (lf 61028197523471) (lf 8265006136212335362102) (lf 61028197523471) (lf 61028197523471)) (node (lf 138554371817676) (lf 8560226073697495678984) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 10268893331) (lf 102265520603164) (lf 10268893331) (lf 10268893331)) (node (lf 105015911276715) (lf 918833285130780700) (lf 105015911276715) (lf 105015911276715)) (node (lf 679959) (lf 9298167925027583557696) (lf 679959) (lf 679959)) (node (lf 17114783975) (lf 9002947933666353479692) (lf 17114783975) (lf 17114783975))) (node (node (lf 417827) (lf 1144013272338382900) (lf 417827) (lf 417827)) (node (lf 140200686117047) (lf 7379508364282998194206) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321693) (lf 950367283447365652) (lf 6510321693) (lf 6510321693)) (node (lf 16980385985) (lf 7674611236765148987428) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 9740205152082650513412) (lf 3293509) (lf 8707746001783609655338) (lf 9740205152082650513412)) (node (lf 7449600039) (lf 819738698689249304) (lf 7449600039) (lf 7449600039)) (node (lf 8560226109437932765320) (lf 6863008549512073887796) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 1062977069569114216) (lf 16577798375) (lf 16577798375))) (node (node (lf 14026907785) (lf 3383707) (lf 8781587032269226901566) (lf 14026907785)) (node (lf 1098981675319459988) (lf 8265006119719660945432) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1712209) (lf 9371900852629469298742) (lf 1712209) (lf 1712209)) (node (lf 139654017663182) (lf 6567779557548658819084) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 84122774184073) (lf 123158389325852) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723839311931) (lf 900822184887795740) (lf 68723839311931) (lf 68723839311931)) (node (lf 2023623) (lf 8265096221399022469198) (lf 2023623) (lf 2023623)) (node (lf 8255266875) (lf 1071953477867782158) (lf 8255266875) (lf 8255266875))) (node (node (lf 1368103) (lf 1135007169977434147) (lf 1368103) (lf 1368103)) (node (lf 12953575601) (lf 7084387480700872769566) (lf 12953575601) (lf 12953575601)) (node (lf 1040479) (lf 1062972118612672548) (lf 1040479) (lf 1040479)) (node (lf 3514795) (lf 9002812838871671652388) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597579) (lf 3473693) (lf 6936741474914936373286) (lf 1597579)) (node (lf 7046766601) (lf 900825489529700416) (lf 7046766601) (lf 7046766601)) (node (lf 112713432342661) (lf 8265060166213724373022) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 1071972721200316458) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1138699) (lf 3359063) (lf 1071961176730878014) (lf 1138699)) (node (lf 133602810945683) (lf 9297870665461944008728) (lf 133602810945683) (lf 133602810945683)) (node (lf 100344827885064449117683724) (lf 8265006135112823734324) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108541313192) (lf 8707601867903835865096) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 29139004497941) (lf 864774695634100248) (lf 29139004497941) (lf 29139004497941)) (node (lf 450585) (lf 9371954879332323426328) (lf 450585) (lf 450585)) (node (lf 15101206729) (lf 9371864826031473524794) (lf 15101206729) (lf 15101206729)) (node (lf 7852679253) (lf 9002776796880513089548) (lf 7852679253) (lf 7852679253))) (node (node (lf 10478164998020038557708) (lf 1008893184392323102) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 105565801365684) (lf 927853678659469340) (lf 105565801365684) (lf 105565801365684)) (node (lf 14564270233) (lf 950340894631034892) (lf 14564270233) (lf 14564270233)) (node (lf 16980599029) (lf 801737500627714068) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 10000343173) (lf 3391789) (lf 8707800042780114944038) (lf 10000343173)) (node (lf 1400875) (lf 954873085252239432) (lf 1400875) (lf 1400875)) (node (lf 15503794375) (lf 9371756729744811786280) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 130856850423918) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143932939) (lf 3391845) (lf 7674692309255023198258) (lf 42333143932939)) (node (lf 29140480991253) (lf 7379508360984463310872) (lf 29140480991253) (lf 29140480991253)) (node (lf 121509793800333) (lf 9298167918430513791028) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501035) (lf 7674647250169005228040) (lf 8389501035) (lf 8389501035))) (node (node (lf 810731505810817156) (lf 1144003925751349272) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94902964506261946789871642) (lf 837761893560287260) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 134704738771093) (lf 7600977398250670227520) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513849524) (lf 8560136003903971360780) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 15100797081) (lf 878307492533633076) (lf 15100797081) (lf 15100797081)) (node (lf 69823216705591) (lf 6715371534432717832222) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826971) (lf 1071972719187050508) (lf 1826971) (lf 1826971)) (node (lf 14093884494345342271550) (lf 8560226080294565445652) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 7674692304856976687146) (lf 11208302727)) (node (lf 7315365925) (lf 1135020368882270286) (lf 7315365925) (lf 7315365925)) (node (lf 114912455614661) (lf 7600923341861002149928) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 1062965523153518652) (lf 15906676933) (lf 15906676933))) (node (node (lf 13892837519) (lf 3506553) (lf 8707746011679214305340) (lf 13892837519)) (node (lf 99517816152213) (lf 7084387477402337886232) (lf 99517816152213) (lf 99517816152213)) (node (lf 100949364644900102929432590) (lf 7600959378354602573878) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 909419) (lf 8707908112678497615880) (lf 909419) (lf 909419))) (node (node (lf 10671546515) (lf 105557613084700) (lf 10671546515) (lf 10671546515)) (node (lf 102816351084699) (lf 1135006070465789980) (lf 102816351084699) (lf 102816351084699)) (node (lf 103367511432038938879508502) (lf 7822347338732888768584) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 974965) (lf 792714907807285262) (lf 974965) (lf 974965))) (node (node (lf 1466531) (lf 878304194132918326) (lf 1466531) (lf 1466531)) (node (lf 140200551833759) (lf 8264952079822667284510) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389369933) (lf 950352990869733412) (lf 8389369933) (lf 8389369933)) (node (lf 17047486656) (lf 9002776810074652622884) (lf 17047486656) (lf 17047486656)))) (node (node (node (lf 10268778631) (lf 3408201) (lf 9002947950159027896362) (lf 10268778631)) (node (lf 1360147563424301070) (lf 918817891967795224) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 1663051) (lf 7600878312461798129716) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 1071986467847127148) (lf 16040911015) (lf 16040911015))) (node (node (lf 1450121) (lf 3506559) (lf 8707908152260916215888) (lf 1450121)) (node (lf 4228309031) (lf 7600959361861928157208) (lf 4228309031) (lf 4228309031)) (node (lf 53331750412361) (lf 7527136375461634375738) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449976913) (lf 7674584201973245181964) (lf 7449976913) (lf 7449976913))) (node (node (lf 1269787) (lf 139651063988252) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 1008908577555300380) (lf 4094124061) (lf 4094124061)) (node (lf 1777753) (lf 9371954912317672259668) (lf 1777753) (lf 1777753)) (node (lf 16980599019) (lf 8560136005003482988558) (lf 16980599019) (lf 16980599019))) (node (node (lf 127004935774343) (lf 1144014369366499382) (lf 127004935774343) (lf 127004935774343)) (node (lf 1581245) (lf 7822257243650597011486) (lf 1581245) (lf 1581245)) (node (lf 2089183) (lf 116010289250342) (lf 2089183) (lf 2089183)) (node (lf 3293449) (lf 8560136017098110894116) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p41866 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a247558ed9233f02ac357824ca33302ac1235195888200928c9c62d0c4a1a6220bc4050a66105a8a5c5970af9234e026914a8feb1fd4469518d8d521b4a8c5c18f031a00928c3c0650411200e4718802a30b18cc37947e38fc6001a8c0c065049618ac104517b831a0d9a8bcc1d305fa0a3a3f3c7e7000d3b7633086d28863102426084309db71014326853308313b4e0ec804b05ca07d2767c5970a91234625e84ad0b99211e47088468fe7171c265412d8e5604b43f988d09d7f10242184e9180d615f2467c40508321cac43a88c1119d3a360ec804703d9366603282069173076445c46db83b21b6a41cc8e11071365e0ec804f0cce07ca46ac6750d3122f630f87f5117920ee205806709d619f4224409f813e3ada3f7d17b1d551f9635586ad0b9911f631f8025040218fc012875b0407059c18741d583b2199438a81f5001a0aa20dbc7ab0e79027e0ec91871d22027c15782b5058e0b3c41d8ebf1d8a3b7411086651d4607d40069183069206da04fc1d9013e088441d884b1d5611f4767918503e2002410382030cf60c0476b8ebf03aa0cec76282e711a9075604f884b1d56088423e8ecf03b246140f8800904060c040238e8905f2075441d917f1da6461c3f282e704ae3b1223ec09f03aa088441d87ef08f9212e11081d9109207c4310862323150756110883b03b207540eb8eab1d7e21240f886210c46081414a82489093002400582070c56092a3f7c2211076076419a87ef1d5609241238623001607c23f7c339067a1fba41dc1d903de46040f647ef9d7e0b64762447d813e088423e8edd03b21fbc02391928fdf027c11081d90fde0be417d8ebf05b23b148cc866103e2002410147ef9d12461c04f822122fe3b4c23e8edd0fca0b6476291990cc21d8476b87e98cf61a623f2ce911dba14cc3268039080a3afc084828d108e1f94405886f025a031420c447d813e08840ec866503e207bc005804705ce3a24762826304ae3b6475582ff8d5e092a0dbc1b71d9d0a36084828c836f09a417f8eaa813f3a8c04f81b708fa3aaa30ec7ef109511f60ec8ecf05ff09dc13a9178836f027c76782691d45027e17f8edd231a3b648ca8ec5013e0964755409f85fe3b748c691951d8a199475181d3230e3a440ec919f03e207d4105822f05c23b5c75f810905fa06dc04f80b101563a347448059006211f441d87e90fce2124003861d052106de7488ebf0212074c6cb8d990496091c31a86b90d6a0cd41ad8edb051a21243f4883b08fa09e40298e8d004a045c2bc81b709da03828cfced9008e098c74451959db219940ec82e703ea002c0238e8904b63aac1a58246a31b3a8c17f8edd0cca1e9c8ca42ff9d46463417f8ecf0ec23b5c11783f705094676204804f0cce10b28cbc7cd0fbd463e204804f0cce10ba8c6cea3231e465c8c6481182561fce3f98810a32f465c75f81d90cb607c40f7804705b23b148ce9199a3323a228ced17f1da6461c74885330cb6465c75f81d903de0b640f880471d123b140c9800b0e3a365c8ce82571d55467635786d3049a1eb414a854d16d9466e35786d4a333098c76c519783a6461c74881090e1e0bf414888470fca21bc8c7917f1da6101432680390a66105c3b0844b0d3e3b5a8c3c1d90096461c76c866103e207d4175918f1db9465636986a90d5e3b6c1368eaaa32707c432d918ca30f461c8c8c0f91d11461e02581d9230e0b941318ec4a31f08bc8c6c7611dad462e10391898026092a8c3c1f5230b196c33288d51dad133e2b4830e8993133c2da84c891ab1d8476e48738b3e11ea402c80511aa21ca8c1c715055546060238e890016076431186611db2092c12d8eaaa2ff0764027866703e145f635c80b7049945ee1a78ec49173199438a82ab001a07d23f5c7eb1172187a8bcce8d1db645de05891758d6a092a36dc2a5054e003431281f48daf1b5c31186daa2e723dc41251718cea1a5a8b7c6590d2d45b62af882911ba22828b5c71522d30b843a05167865a0c6c1978aa4a2cb0c741988acea2c7141c8b0c68d21fd457e11d82350cb61a5a759c0b70b993a2e7598e8b04de3a928aec0b30b99220e346868f17891a8646588828d3f1a84310869ea2b717ec287848309dd44ae2fe912aa2b311ac230857ca2af1ad437a51558d6e092a8a9d1490de145461b5878b8f161e2431f514fa23a06e40c48024a29b10fc220820888fb19bc0fc447788fa159423b514b8812150c33184308f971f2c3ef51498d661ac42e651478b3e05f28a2c8ad228723ac44a5141831202e289fc5dd0a6e065c89ec89711ba207289dc5d7032e181c89cc81b226f23ac4565135891613d2448c1d903b608e23fbc7f7112144ce0e58b2aa25b1f3489651298b36144c21e9129225a11ec24486750de544c609d817ca25f17f421e84830a1a13ba896c5fb0a2644ae21e84f2a25310f42fd851309dd449e3c087b48df33a8410a8eb8849f1ad412746f78df218ac37b51258eb20f9a891c7bb224320b445a88fea23f060c1bd834286cb1ae42e6436386ca172c1b1511d82be061c0dc511b8cae1a5a88cc6cd0d9e18fa88bc38906e62dfa88ac5f90302444e1d9910ca2231c0437f90e6a21f17cc2c085d10c1144360aa81a4a21702a405685cca21318dc311804b03e9441e08882a89dfb3bf4019802d1d0d3bf677e80291d31) (q (ReplayFast.packedGroup 6 0x4a0e47b88f524331dcc1e191ff8bee486242cc75125064aec8ff8858a61b175c3b98183078a48a6914930b8aa6154489152838ee60efc94153098a5a15f2983c0fb0989493638284d90d7a4932982c58b0ee60f1491452598c0210f428a9258a503166494052bb8ee617dc95d53038196009229bc5230a6d15162a2925308421b52980c81b10c54bfe21a845a918f237446351f58bba47d297ec7a709914bee09391f4a5f3104422b52f78096050297ac12703314b7e17792df05e14bce16182bd03314bc642687f1800e22a43f852ef8bae0604934c5f924d14a0639b9280a5db0d8c975c18f22eb07748ba45498a4e17b42a451ed8bf247b2974c18f25cf121c2e651ed8e8e15748f6830aa5cb04640cc52e3852a0bba886c5f907964432970c523023214e296fc04b03e14a2e2fc928a913722d444d488b91ee222a96ec6750de14b6e3c0839b245d4b662fb874b25b10bfe0ee82fea5b31b9438587bf2446230a96bc11925ab16b42d28198a5a7148c2c281270e4e177429c52538a4e494a8ecc52723b1232646588c8a5a310842a24ecf8a4e17b439b8ecea2ef1d648bb925aa503149c2f692808df340a410f86f8908b232c42252cf8bde1ed2966c12103314b2e2939280a593484443151778f0e0f6c0c59177257d4b1e1e291238bee448a962c76725794a9e2918121254d4b0e96082f10e621ce431f52c1827a04d401252bf8c0205940c581b8a57b0e4c39191f2a5770f0c3dd52b983060dec08f8198a56f15e42bb830aa56b17b43da522789061732459c3ab244e22ca942c5f30baa1d9c94248958bb62252184c1270bba1c9c8fa4307860e15ec18452b3904222d447848958ece1d2c29185850e422252958c76d0e464abe1be8798a55b49cc3b15123a2460692955c5b70b720d9a954c523254f1c8429c52a58bc6164c3909234a547479c1f752a1852a0f6c8f2529f87b6488244ac539112a226c47588b511b223e447887630f721bf43ca529da286236294dc6c522c547ce2f9858b0baa47ca94cc8eb10b1227e47b889f0abd4a5e3a987570c7d48762d6921c8a9316642a4486b90da21aa94ac8fd111f232c447529383024a362fc928ca4cf17e41e59266a5230604947c5f90b164a362eb8609115623dc412928b878e4432944c58b0bae1822943c5f30e9e1dcc1df92858f7648943045177a2ee0da2941c289223d4a0609d8548a4ff17dc1e69218a4fb0a5417846058b12142c302527b81be44ba93cc52b0b9949de33d869aa4eb442c01252738ab2116a938c767243949be08f8393033149b632d81eea4cf1d9c933910ca437175c90d523990c221a447b88b5104a22cc91c81a4a4d70ee42fb86e507de218447b882511ea06942ae87bea373149c8dc5269a436052c45b81a5105f21b4417481791ba205a8fcc8f723f1499e890921c91d323ac474879aa3cf479c47a522b8be6061430388ab11ee052c1e0922aa45b48b441252658f0a1e0c31f5263808a04fc930c01b0199497e29587830e3520b64169227a44e0fba92ec273212d496e2ff878707ba1f3a92cc0df09dd495e29385eb0a9149562938548a4a7106c2a252518a22120c263524f8caa1b4a926c47f0999492e2938544a49322d445952478d52472a152c111054949160c183750331490e0cc92419036205291fc1810296477c0d2523d8296483a91dc4410af948e62a98608a46f17e41e081a4a46b04848fac52323e948ce14a8362a4631db41bb8798a45f0a541b352298bee48a2916c8f7115547e62fb91f8a45720940d252298c1222ac47b91f9904a23d48fc51fb8bc647ea913c8b510d14896455922391ee23d2910c2950615487e455910ea43b17dc3a883cb0f7547ee1dc91faa437163430452198dca1ef290bc76d242b17e40aa8289077a0d0c42c88eb104e0692909c43d08f5484647588e8a41f17e41d681850349483647688970a71482e456910ea4132254475887ea40f44dc887489791ba225a902c5dd2407148c2c085392403451488751e18bee1d9c8f087bb11d247fe47588f8a3fb22544758814a3f717dc3b391e111d223ac41388f923f306942ae87baa3ef22544758826a3eb14e444b88dd103a06628f9c7990c1244de89b88e8a3e30a541d251ef916a20b28f6c3a7034947ae89c8198903723ac40d51e9916622d446f51e791ee21828f2c15d23c71d6418551e18ece1e628efc19923bb209447b8818a3b7063c24685cca3b317ac20d8546a3af02ac8ba46818d061a042be51d58d6a1bca8e9c6330c6e045415551d18c6e18ac02f8206a39f011406651cd8caa1a628e5c6550da947160ee80ab04991fbe3f78eb6a30f19ec8c351998cfe1bca8c8c0b50b991fbe8cc87ef2321462633f86b5231208228d0c6af049146660ef91991d8a027c8d08e9aa33346648e28ed8a39319548e3c67b04521a628e2c3fd0f5e0e8a8ccc1df013e3a6c12a82611d56466474451b78cb246da8dec1df2379470e331873ca38319ec1148d98a37f018c2be51bd82220b8c8c151bb836a0f828dcc5e50a9146de8ac8696a36b02c412551b38cf211d28d8c5cd221612bc0664877915221da3f7c09f1d36094c12e87eea35f189431986d4a35b03348d5c4b109861732751c43f08f508461088ea2a35330dc61a83751675469e08891a5808a04fa8d1c4af0b99468612e825104be) (ReplayFast.packedGroup 6 0x4f6e1de818526a94f6635486d4a7af206c0cb53d58cea1bd29e9c04908594f4626c92950f7147f68fe8538a79f176c09187290a714f360b2875907be0c2a9e5c5910e3a1534207876108b94f262e384cca78f02ec26653c58eb20f7c3e753c3910e207a9b6c18526d94f063b393bb8e964eea9dfc88f105548ee031923aa77b4c5c2e652e18e3a4b829ddc6e30f714ee6021803d09914ede242863ea76b446424284c4a7671d5414c871aa677103c99d53b181264ebe2118474a43b45cc911921d22194eb647c921126b14eae3b393a98e961ee29d3c3610b994e960c581b8a747006c09f53a18f0e17329cfc0b122e94e762998762a7371af438453998ee647fa9cbc6eb0f7d4c6e38e931a89d34524274848ea72b10f42775393890e131a942c74b25094ab6390868d25594e4632e86d2a71f12142e6538d814e033289fc167227d4bf6929841b25f94e2e1e692eea713052c0c081a2a70f1744390910f228a14d29c2c5d70c120604455917303454e0e8a188ad0c114e062088537093a221c44c537f8ba21c9c9b5537d8a6e450c4568606a413176420892090a6d4dee26c87050fef1fdc466415f82be00929bcc74b0ece1eea9bbd2d50f314dd6373913aa6e723b43cc53718cc610b29b7c48309d91d1637384de8e7f1d14312873ea6db1dcc1de9122a6d7181c8a28538a6d3452437a53678a9a467417b53658fe2187a9b1d32726c347bc47f935f8dca1efa9aec65908594d6e37e84d8a6b3178c3b683830f3147f68fe8172a6af03a404588e2840707ec101534981560332995d2b708e94a269448762a60b1d2c3b3932aa5f7013c33381f4a513156422b528789021362937c81b1169493614a8306a47f01342165239890613ba91ac6e507921efa915c47f0d7a132a254c4a90b99480e3b3927ea3f719642145133886a0354899411b8056046c03b91a18fce1fea8c4c03f0086151a8c0c16700c215f28b2c1190a95453e025854aa27f0584012513b8bea4932899c5f5269115162938544a263177497d48f78bf248fa475c5dd246923962f99238919f193446748e38c02453a470c523227d23762f9913a91b7061498248cb8b1a48aa460c5d1240522fe1c691fa9177162c94348b58bc649ba454c5f32511229e0ee9180914b07748d048a383ba4622450c32d22c90a360eb828c9093077442448898b3244c2436c1bf2265069e2fc81a68c1b17cc306429183ae0a42147c1d7051d0a4e0eb8292882b101420a4419880a106229dc5230a75136e2fa84da8a73148c29c45358a4614d2305c5f30c151eee2fb87ba835717e40d541a38bf2068a0d4c5f903511ef62fb87bc8f7317dc3dc47c18bee1f02270c5f509c1137e2fa84de89b317d426c44dd8bea13720f3c1d103cd2176436885c8b5f22d42d74821916a2082442c8b511091f9e47187e690e3238c438480d91c62032419c8e31065221e46588889083232c420455f91ba157a43dc8dd11b5194e4758652900f23ac40347ed91d61fb242fc8eb110d20fe475883e901323dc404410b91ee042a42bc8f710ad210e47b88428877217c21d487990be21e23ffc8a90ffd21564608854901f230440747e391c21f8a3bcc8e50ef1194e45f86528c3f22ec30f45af914e16ba404c8a30b5d201e45285ae8abf22842af443b90f610ea085c80702151fb6404810a800f1fb400352c78e9607e63b98185258d074e0e981f88c0b17cc30241b78cae06da9aac155034b17e40d246078be6181a9a9c357049218cc123935180360aaa929c5970bd6494a3dfc5f70f7d444e2fc9112a5a317b496842a583be0a9276dc0391db5461e0ed9186a36b07748da4d9983b636628ebc1dd23ad45ae332916aa307077c8c148b985c222e20eac2e103a945360ed914ca69f19fc8ab515583ba455289ac5fd2269093e0ee824e83eb07640fa41f383b207ca214c409085110be204842e8e3714ac38d41178a5a045a0f7c1d903dd07c60ec81f083db07640f6420983b60822123c1dd048d081e0ed8206840b076c102454d8a4e15322a3c5270a8d152e293854a891f1034247442b881210aa216c409085913be2fe84ee8893102c224424983ba0922126c1dd0499092e0ee824a89e317f427844ed8bfa13b2279c5fd09e513d62fe84f48f9f17fc3e74e9b813e3a6a155c1df05550ab60ef82ac8553077c15442a783be0a9a883c1df220d4afe1ec92bea4bf1d4c92f519f83ba467a8e0c1db238145f60ee917ca23b180488e534d883e131a0dcc60103714d2e21f857ca693068c2d584daa68f10f428a847aa68b120c26553438a3611d2968c5270e664b429a0c5fd087a15f299fd299104d4cf62998e40a41b1ca4906533b8d0e11ca998c5e303060e0c0cc48c78e524cc2440c70b118e2202906c5230bc60e4c9065339913623c299bc6dd0e094cd632d869aa41b1e64093920ca413482422b521b8be6486a953c5930bc64a9a999c47708ea195c33c8698904b23dc412928aa663178c1c992fa8c1317cc304532f83024a2a996c3830eda47ca995c3cd22454ca646c8762a64f17e40a581a4a64b17740909244a64713fc97f53218a161c2a98fd0931fc649b60ec926ca63b0eac1f7531b8232495298cc86107dd4c5e3bf877d0c7d4c5628884c4a62716e42e587b4a6232374440482390da208a47ac8f70bee23d43dd530f9156))) (q (ReplayFast.packedGroup 6 0x1ee42a885590c0e4f7426c48fd91fa23fc447924909b2153c303555d9e463f8c1309094a2f31c3c8bc555b8d5e198436a5559808e0332aabc68d12c955560798101098d54062c595010c19554e46488b0aa03540445855518bda17bc75f554f88961a5aaa6c68f168530e63468c38aa973fc412e8f30aa63424c7f58251209943268498f2b04ba3faa816d055217a09a481650bfa17e3ff41298f3ca17f095c1288efe9fb7417c78b825d1fad3c4e17b811105593be67ed90bf1e26095477c50bf84b654c27edcf412002094c8314f1b9e36095c12e8fda9e373c6c1288f029e6742fc79982632191552612d90e2aa8f039c07e84eeaa8b002c00d8140aa87002400a8140aa83007c00880ccaa7f54fcaa0906d04ae3d22aa0c25904c63c52a9fd0d520b6096c79c553d8d1a290200bc01700324a5a7f2d0471fca0944846553b9fca427412f908caa7319840f85537aa6a142c2848a3aaa6b29042808a5ca6d716049b5513186f644c2a99c66503dd54c61308fd0aa5f4f940d1552da272066aa95c6b5049102160428024aa53518c95c4ff5845a07b2412c18127ea209440c4f119e223fd412a82531e693fd67fa825b1ded3c4682b8fcf04c23c42a93d043211209547f0552580360512a91d5231fee0b3c7c75523859a0b2c7d855218b0a0c22a8fc66103dd067e0228144833b1784062819c832b06542d3819eaa3b19dc3ae551b8e462baaa8cc58b0c11545e26e85a30c0d54562e98606aa27174c2848606aa23012c2a6550f8096013c2a3550d8c5e18d437a550b8c5a18cc37a87ceaa1318a4007863b027e1cf492a55078cea1a5ca82c6230de9540e10487570cfe1f3aa46c1550e9e162c1e5948d243b4874304550191921c22658c6c70d9232c2a4ad495115926ee0ef81dd06c626ea9ebd3d7104d53fe2d484d8a9fb197439e54f9a49653e492a54fba4aa492c08894f9809a04faa23c5b70b720da2a10c3cb288e5082389d3170e2553de3408208a9eb4474a7a81b911c6172422284eea9eb15e40b184ef29e7122c01254f18b9206e28ecc59723b153be356848ea9db165c23d54eb9e4a064c8464837906e079aa74c6d529cf18ac34b54e5808a01242a354e38116020401254e1808e524aa6fc76d0f3153762c68608a9b7171c26254d98ad215e423c5449a8924d52a6bc44501ba13baa6ac09908e9534e3198740a9a31ca446053838ba24e0a90bc18506fa485aa67c1870b99533627d94cb89021372a64c78106cd4e060c682a882bf058c0af535b8a0e12049ad9380a8bf10d41e3945e829f053c0a58b26a98f1d3c3a58b72a98b1b9c6bc54c38b36147c23d54c18a3e02642cd847aa97f060499353378d7a4cdaa5ec6c50eda1e6aa2fc0d528be06aaa5dc7230eda0df48f954b98b5e23c2a5bc7850f9d52d6365879aa9671c8c3908cb8a96352c4a59904504ba3c3aa59c25104a63c8aa58cfe31dea095c7e654af84a2095484a54ada1323cc412b9052a957012ca54c66503e9529ea5194a5879a0f0c5f252d98d1a4b62a51c3c707760f2460254a1813211daa4dc58b2935527e0268ebea93b1694304549b8b0a164c58b549988e211942be54978cf219dc2be549590be128247ac8f50c0d524e33081f4a9231d2c3a78cfaa91f002c125548d8b4e1694891548b8e4e1c8c58c54898306178c1c1819aa90f175ca42c58b280d520e2eb88a922724fd2a2cd45908e552061e78397052a4aaa921d24302e5482e3a58773221e0f0c47ac8f5115545168a292d2828f206c9054143828e00340a1547f8cf60822a3ec14b260b0604982547b8e964d8e1e69362a8f34d649088826a8ef1d843835475a84247bc47f83cb0ea24d7aa39d2110f3151c60588024914f02c445346bf8d7e4d92a37d10f115a450c953546d904a22aaa35c2950f0e50b43ac836325d61f3aa34c6af1db9519e08284c6a8cb19ec0b38206a8c744e490d546183024a2c8b988ab2435517e9df84dea8bb02ac125521da43a22aaa2dc483284a13b2a2cc0431d7d515e20685cca8ab199439d545381aa068aa28d4410c11513e29a944d881e131aa25c5d10c0d5126916910ea88f44843df54458e961d8aa21c57b037151061de8185115645cc9aa543f8d7202dc12552218ad2159c1e79220a87b06141e081a6a877062c96d5439879a4c9aa1bc29525b60bc4177810f25ed50d602381f4812702240498024a8671a4c34a863ea8631aa431f52af8eda4aba30fc61f10ee1052a17c695083a11caa16c29528571e1c1b35429830a0f04993542783e20024103483790f220daa12c6ef0dda18faa11c65f085950860c0910ca83f06040d2541d889215f29b6c15526d9506e4738794a83314d4a0bd29d0ec550563b68808a82715743b154118e52049c1c98fbca81f195c88d940d8c5a1cf2a05c34310bb21744795409a7ea501e89c8608a80b492430447138e261cf2a01c7870f9d50062bb847aa7ff14549fec43d09d94dde456881b24224dda9fdc5eb24ae151c38e840f25114fe62d484a0a7ef21ec9889288a7eb06040cc53f38b92132a9f8c04927df198c21753ed886a4a1a9bec5d10b021414208937ca7d703740125383a70614e29f4c42f0cbe132a9f3c78107361ed29f2d22d0c0d4f8e151871aa7c315942bc817ca55b4c4443d92ac8e8b10d43a253df8cce3afa9eec88f1161) (q (ReplayFast.packedGroup 6 0x4212b27c24d0c4607d2b26c40b0a5215f2b25c6c90e1159262ff85270bda1dec88551cda39a1954ad456478536045ab22cff12172095482956439e6214cc776469d8c4618ac34e411782ae045ab20d08f1fce097c853563f82b601b2b1ec1df03b60c32b1dc56d0a5658e6155830cac6f423c84c85331f4158d6220806ca17f025cb0a90beac6711ec23a954d8cb23afa4b6c5230bb2201a4a8c96d12de009203ec95312a2009203dc68d2a99000603d800100f950560c29414ac6326244c58024934f269c4d48024a72b14549ca562f8e961dcc37193d0aaf31d643a982a8aadb1b143468507090210d49bd54bd8bae4872a52c5df297948560c29214a6ff162c9bf54a38a0655b28bcc2b722f148d63a89234a6d717449b5542d859e55e29fad4a50f6e528a9d8c59727614e1e2c093868fdb0f6ca1645258bae4fd221dc5250fd9042e292810a880f101c21d48bf830222fa1a0c6630681556605595589feb01047fa562d8162091aa1dc3d928754f3e2c393ceac571c5c319862d0dea1c643e748958bee2252475c59511d552ae17594aaa5a3165c96856298ee60ebc8ff561b853a497a906c585241957d6093961a90b70d0c42d929923de23e4afa5627905a069aa79c4f309e21114a7956258c0a142cb11c8b12c43232438655dd852a07ac0f495dca297149c8a544d989fe10d426c44e98b9a02cc274529f8eb24a7ab0fc15d01362222030c06108c61122ae9d5d305ed483646385ad241958760c586010f0217bc2e6561b8ba21604a0444db8902136a3dcc7730f7158661bb94bcac171024205862f0c4e165cb05561784960da2b09d613059243bc1669000ac27406416290ee93a7584c4e2872113a5585631786270d31584e393872314c958462ca85e5249557fe2068635081618bc28b95feac1f102420685e70a3a1312b06c409081618bc313859b0a3e582e23984752c13026434c55e98a3657a2b03c4090c72189c2cc8547249604ec39e5605a6721e5ab01c78d0b99580604d90beabff1bcc27655fdaa460acc7cb55fb8de613d2afcc22d03e157de3468924a17f1024205859f08f13f6e85f8fdaabeb0614af9c3c50f7657c62ae81a4abdf078477c825f1e3557b61ad85ccabd717fc294840b2bcb1d64af254958ba613ec2409495289557a6204840b012e167c23a552d8ba254b4a2552df845e4b7aaf3c22f2b7d57960ae857cabc70dec0c18198abc3059418755df944a104451655dd860e07ec0fe918b0f160d9a9adc0d9091613ba904c4350bc2164420881210a6e4824449888b26b523ae2f285468683150c217433f868216b419f479d8b0e23aa3cbc7970b4a1e72aedc6c70e1148a60c09228abb3182c91681a6abaf20bc48093969c7f16942d692689b8f383471f82731b8d575617b865d2ba70bb438a873aab8f5744ac255b19c4e378c1288e0cab37389c6f1825f1c7510c6024865f08610f9eae883e72b0b56ec7138de304a2097c70695cb1c750f9eae383e72b625612ac5c63504950f9e16f958b07cd565625a919cab170bacaca88a52b1556562b985bd05be0bac38d95c703d607642df85ff0c020d9cac586af05fe007c31f959b03fa0fa21f3d5d10b7e16f41b583e70ae615d418595951c55571eae381f100960104ac255cf98c21c8463254a78bfe1804a5395cf29460f0466654278cf6088432d9426aba31004ac855cf8bfe1804a5194a717e937de16f83669b7b091c124800b2b89368e6fb8db11b46097c6de55cd84960daaae5c0ab05fd572600780ccab8f1984332958aaa73011ca9c55c58c4607c2ae1d5ab03cd57060558246ab7f196cadec04703e1568e2ba85632b450a4e3878292ab7736acadccde304ba389aad8c5fb0c0256c2adbc65b2b6d56162fd85750c02158cac255b7846256d602081f09bef37dc130825d1cc156ce14a83e8ab6302540e755af906a1ffc039480d901a1feaad6c0772b571ffc41a55a98c561b526fbcdeb04c637daad3c3eb2b21569633d91ccab4703cc0be55958bfe1804a5194a72b2a336a917c67f040938de1e68d089c0316fc2de922e9b1b378c1068219041638dc700959f1b19568602f8206ab3f017c33d8206ab3b0154039536d8ea24db22d8c5b10ac60b7c1709254aaf738fcabd8e2aab3716fc2de85730bfe15d43008367061a0fa2ac5c5bd0b621ed4ac552298ece48a2accc3c10786304aacbc67f040d56562ff8601076e0ed41d58c04ab27015c0e955918bfe17ec3ef43e78bfe18041f383e8aaf709dc700957b04f6371aac0c78f0fb10f9eac083e6a94f17fc30094a6ab1f0fe41f3558d8162093aac5c5ff0bf61f72ac4c3f907d1561e0c085d7032d56160be81ceab0316fc2de9580ab07162c306544b8b02512aac0c29506d555fe632838318a555f62fe85ff0ded366633f8d98aaf717f430080b100ca0382abcc2c70596401271bce370436378a85dd0a120a609c485d557785de150c1764805806a105440280c6aaeb01ac03284eeaae71abc8da5571a33a10b4021823caadf21e440044db886a13fc26d44dd8dce140c26e4d5b8a12356aab6c4fd0a0235726adc5030a16356aab5c6a90da14ef62f793bcaad311bc32c8043085d559e08780af004955962c4860caac72bbc9298af0aac30194a81555f8a9e156c303922d03494fde2c7868d27ed1ee628186e311fa) (ReplayFast.packedGroup 6 0x5f56a1287ceafa7077c0ee8362a56b1cdc95a53678bda4d9abe8c3892f095f3e4288332af9b162cbe5d46d2ea14e86243818f27415f26a6b918aaf8f0f340d357c58eb20f6ca018311269e0db2be1c7671a795f061c9965eaf7f197c32e924aaf7b06049458c78af770c74629576f886a0354bb757b99a9a033c8ad57b7808a0502bb3c3db2ecd5ed64459664a5db0f6c3f6829525da500abd9c50125fd5ec632f86d2a7875ec4bc293c327f15ec62f183950d965e14959879aa473144491c57af879a34f2bd6c62b0da55eae28585031a19357e28585031abd5ea60c297a38eda5e8abd3c87b0ec55e969249760af470f0412083810d8e0d1442e879aaf4318dc369579f884e131abcec3912ed55e6e1c0879aaf33146c20d84c6a37f019c8df5271a4e251cc47c57978e624eca934c5d524d15e562cf851b08f55e4e39085d8af230c6c59e578fa8ee1e5a980c3ef2602066abc6c14b02aa2b6abc5c02d03cd5276a4e91feac8f0634b2353e9a7d2131abc4c1992f0f4c041f757858bc203140cd55c5808e02acae2824a90b7061442d57838bb65e06390923090230424408577f8e725df6212854caef71cc438d57798906144426557778ec21e5a408c81110995dd63db87daaee71edcba45771819e069abb7c6e70fed5db636e9734aed71b1c3cb405188464624a72950f00a120b641681a4a7db13e49f65769876a0354b135767852a1fb41b181dd23155d9643183eeaec7211c146575391565d4c89157618b165d42954c5db2551513e44d847f289d5d7e280870aaebb106c2cb9195010611d2badc41b08ed5d6607890b4aeaf23941f752e7a27e462c9735755884a5842ba9c5a70c115d462ea86088fef1c2c3fb84deae9f1bd4a0151c38a8e470c92a449d8bbe1e6c2d4849cae9b4acc0cd56b3a81a5acc37a574b907615f2ba4c3eb0fb55d1e1f587e08bb3141c2ec57458b0a1c9c0c08127070e47d2ba1c31b06460cbc55c57418c061f82b9fc31b2e7b0cbc56d46a18d1e1a3462d45d98bb2104434686a0ae5316142ec8534ad93056cb6454b3ae5252cc65f534b8eb64d2ab9dcd7f25023302b9cc32d06363132b9bd18902f95cd63ac83db28055cce32f84288d43163c350573182ba05f2b97c43d0a2a58cab96c15d2e57026c8a35729855e52cc3938d7cae4f1cd4397863ea833163c2ec84110a6a1d8422b52898b0a506246cc74b030a0f143b991ff11f223ec94c887b0ec60b2415b83429133141c97c46a18a6a22648a186a111b24a22b92c3692e471ae4247572187724de2b88c40f08ad128eb8884a2ae3f0e44b2f51b98b2a46e2289c59b087a144c23a519588164652b8ec329063e31e2a2cc513087a166ca2c9662ae371a3464b5719a2e650a2401c8030ff55c5e36484a0ae2b155440357138a2e535ab88c40f2e1f1c74b08570d990e4b1c651570b8caa1a5ab84c3732ce55a362ef968cae0f1c843cc570590c616b447456f7adee0092ad9c36b2b660da2b81c7570f9d5c060b396c8adff1ccc92a56fd8132041ab2dd1732446596ab7dc51522555be634685070e15599627e80d52cc95bde89f81fb01020374222806cadeb10f4b79c09908f55bc6240888b10121554943540d8c425032b77c32915ed5bb631386390e79580e31c8635081a580ab75c6290c621a5ab74c6270c5e1a5ab73d4970d2d5b9611a9187047957ee317840b0c6a1034afd56e3878e33eab70c15d061d4f7e02793deadbf0c7c64156dd8c4618ac34c56db809607cab6cc6c90e195b5e04c823aadab012ca494f139e260bbab69c11105555b4631486370da95b3e2ca91b926e223aab66d13f0af95b2e9119234ad9311048a556c78d5e0932b62c08103f608d2b61c23d28665af2252c1df054211f224fc49f0b461292b60d6c1078a0ef467d56c19a5e0f2c66453678e6e4d9ab5fc5670ad20c32b5ec23d046a19ec88d5621ac4223ba61cc68f18714d76233935cad7704441b352a98b0a4aa2b5cc65f0d5a1b42b5bc5670ad20c2ab5ac441011211e2b59c6230c661cf2b50d6a129f95ac631186330e755abe3b6876718b15ab633295bcad570c7c6795695ad2a2b1c1938ab2ad53198c0248ebea8371db4a0a941aad4f158c2e656838e2a5a0ab52c65d0cbe1532b51c5670f9d5a8631286330da150562fc9414ad3f485c62a48fd890213ec37588fd0f7d5a76220847aad3713eca8a53eb81b24faab4cc66503e55a5e1e683c11a5d5a56194833118755a4e3a59668ad2317f421e914aa55f44dc95748f5878623d2b46c76d2d19133e2b384cead1f0f149cc568d870252d2b45c1a3019e13d2b44c85704820d1ab43c65f293d5a1621e935aad07199439e5681aad652dc368567f8bfe1e1c7598368a6cf49542cb9366acfb488c95d54d38c46534ab3dc1d905d959e63938538acef1a1c23b567586f259ce1208344ace31ed42a2c5970a8959be392871f26c959b633287b4acd707ec11d5669829607e2b33c6e72cca1fdc38456658dce532a964d2c907dd598e2cd85132425598630990aca7f316949fc565f8e4659763628796acb747fc2d69326acb345cc91181a70b5a47fab2bc185075a0dccb1356559fda52bc82756538e9e1d2c66d50c5a18a1c8c3908c9ca18b32843938d52a0af415c83690c50676435282bd65320c60cdc82b5653867a0ce486056518ec2)))) (q (q (ReplayFast.packedGroup 6 0x3e4415e8f969df30b447d782c11f790b4616b82d1057e430a779cef91e36098c12c8ef2b21f1c4438b82f4b21b1c3c148590b8c9e0b5c01b81e6b213191c0f3559385fa564ac83c20d03cd64160b287c10b9606e2043c59f232a00940438474b20738f42e6590187560dd41f758ff812e167c2f5841b23b2146cbfb8475026646540649392b1fb04acc3484188253042409458fb8cc64f4ac7cc7870fb163de0878190b1eb17442e985d717412f1e5e686c5178d63ce4c28317131563c62eb958731df206c456860aaa5f06042c585d72a5d63b62c59384abb30604aec55939072211cac98619052163ae3228453000255beab78414b1d31d2c3a78c84a27344e499858e78b161a3430291e9a3d21d8a0f9c0410cb607cac72c52d0a4e0512c71c383294963863b08f50835706140aa83bd03555b6e17596dab1bf0154c6ec02900ed636e058824cb18f4b048dc555daaba631ac6cc18b0f0e496c9cf8368846f08dc6fbc2e51bed116e2c8855b02de116a965c599259501462cb8050b1af0f3caee58d58d6e0932c69d8d31fee0b1486158d385620acc80258d1ab064894b1458cf9156215c1a18287061548c62f1881b24224cc4bf09230b19b2064473933126b25f8608c97e0b1971abc3558368b19345d40098206aabb6324796825d2ab9632612f82611e45631e7f68ef504c65572c62c6812839630e35b8248b183047c47b58bfac520dd495158bd821e04fac5dc5270a561d0a9afc3b726bd4a5604d96628f831d643e741a98352069c2ad855d0b5616b427092950f8162e6006800b069e093431982aa8c8700a4321849b316f114c20a5131830644c2c5ad3db245b48b4bb048bb8bae22eac59c72126595156a2a82f080bf017c1138206b163175c30453cb823205c49e558af82ce0c2ac56c12111ed5a2e0c283ad034d59661dc9658aa2f05242bc968aa61706143b9930b0c19153e4159517111e153c26f58ab8baa182ac33c5d52f35045e0c68116ad731604c3353e38eaa4f8ab0cc4ad2d714fee2c793faabbb0764aee550980425422956c583255947f62c391fca41313f490445df8bbe5862bd8d7b1098d62a624286baa55f17549579750b14f0b8438a8742abe7061491191730ee657cac50c3cd0dca6282c52c67f23a9628e08c88c0a3f30ee48fc58a1915657c68b992230f7a1efc2d695f0b13f19943a147298e525e72c4ec04b03e9626ea5596d50f6962661a4830eb12f19743a1577da9525df40fa5895881a102426644a585461292c49c52d0a560aa2c48c56b09dd623e1c583eeb11b196c1129276b117114cb125889a4925d42c43c44309dd62168978c9a98bf035462f58438a16610ac41c3cd1c7d620692491ef29ba169c99357538d8e1e6ab3cc58b2cf15c76b8e8abd062e2b3aa4ec58b2939596e191832f159538fe71f814b0b161d2cb2d9752ad0b1454b4258498a126122c3fc503196961f624380b8b0f71b3ca125879affe1cbc31f87352ffd515e2949456a8ab515417658778d1a1c12c3ac6270c721d02b88c52b0e81045e1508116a2775c4489d567b83be59eac39c087228d61c6288986f890613c2b3cc5d12cf161b61978accb0d744dc3cd5869901e21d2c33c5d10a696196296852b05595e6e3b686c72f35618e18f8cd8a44f17f49135861884e151ac2fd1d9237a494ac2ec4010479616e8978696b0b30c7c66658578aee01b2c2ac48504954e6e241850d309e132c36e939ab0a71c843b15851878249a2c27c4830a1a4ff2c26c1a70502211441552798c7e1e2c93c5517905645cc44788ab2a2d612e219914ab0931a3cb6c546d86620c7c62354098bae502281ed46d0c0d3b5e76b900d041e40f2c23c37f1a095dbe280976eb08b1a34b1256ebadd623e2a03c5d7280e561aa0bd4170a71610e2818d34b08303449b2583f8ade056c93a419d871e06728a2d145221d60f6a4b8698b077013423a48fd8ba623f2bdad7b511551ba63749364b07359946a558378ec60b241678198a46f060491b5835824214e2c19c0bb032960c61e08cc2b05f0f04977582d88ae0f04aaf5437873650dac15d10b019925b61bf97848927124c4b653b58bde146c04c925308361cb423b8693276a50cac14d2550a9a165c8ce58278906535ac12c50b0a1234cab75d29906892246b758890b047197c75f5821b0422aa41938abcb0430ca41988c36b03f0c7c621581d805a192c0f3581b822260660258144b02f0c6c1978ad8a59f1af49674341809a0d02c0ac1fb00d9604e1b983eeb0230c8cc07c32f14e9603618d832f14ed4bb63ac92ecb01710445b458098a161832a4ec8d7293a237a30ac6152b25601e30187dea6431a3499058058a8e4dc492a54198a0a5062c01d2a10fbd5016a028868b003012c0f657ffa7665ff688c87b4aff70c8c196832f1545591e0989646afe3162cbf857f986360c8c5a757f78b3e04e402857f58eb214b4087811126825f12bf9d2e524a95fc64308869293b488c924949cafdf05743ac83db2fda500c2ff87810a4e17b42cc95eb0afa462c33e844909ca1732bf6c1df03b60c428d1c5ed0a4e1e043d583512346492abf5c86310364b52bf4d22d11515f9e1c39482afcb554c38557e38e6e46e2bf0c71d23715f7e39693e2afbb22a4bedc74b1156488c9af4aaf81aa2ababecc68f0e155f5e5b081231769) (q (ReplayFast.packedGroup 6 0x295c94187d714bd4a0ecda93389f6325ac7d889c314161024b08871d0e6e297c3ea935914c24a0c4734fb1941618e431382af1f62295cc3a873d33721f5c52e59b98c72189c15798750e7a17b42048329125a16642a3896b02320dec0c185d7290a0662c3ac2af0812004401198750bda492c2a68599027d61d6204961114ba52ec52f4fb1804618e415782ab1f6157f6a9182b52bf93ec6157852f30ea1c9c00880230c4e25ac0a281271f620acc0fa8f9683e708c40f959b7878262b2914c3cd245166d62048119024223ac52b53238b124c8acd9c6e71a9d66c62f6924aaa5b0314a9659af8eb21f7acd6c04b05ca07b2c53c2cd2f154dde1c9921b023e4ddac29c665314d4eb616c834f2c9d160e2c1868d30a54de69bc8721275948963b991ff244a5462cd5cf09041a3bd2cd4c09528ff08d4a3f823cb34f08248af59a58bde489a47ec3c911f9668e911935eb34311ec23b841f2329667e21a85010dc653fc9d4477d8e5e1df242dc77310b54b661db92d8a3e34afc0c597350f0e47c2ccec5c90989666e6cc830eb3331d54151830ab32f1af49e359958276152a90fd96f243d51ae1cb83d328d55c56c6c93a4a3e345dc9cf91f106d94f463b3874b09fa12049e086e32e2a4f42b17c6e32c5e4ea2a5cd4b9294958beb179715ae2a23e2cc9c3af317d1ef695187bca4c301149308140a7571b949d5599182422252cc7c18128f56636a8794a8b18b17749664e919d226312cc5c1810f3947760c0852523ba0692a67c52d299d662606582d486cb0d941b6598785ce54ca813cfe9041a409acc2d5b7013d49069208172a5bf4b7c177503d8bae060481e56d785065b5acc1c51b099566068108f6f04d64112cbfc4b5284563062f18393318165f600f80230322515acbdd5332a2207b2c56c5dd315965e615b990ca6bb12dc9ae51b1809246c2cb9c65927a565663fc8072b27705c40158078b0d30154017864908a264ec16944178b32492a01cc039082d564e0849592abf317aca884c6d9db600e42998c6ca4ef08a493b429382120a4a6bac0412bf1186601484970c3135ce1a891d28e8718cc3a14ced8f561cfa659c7a70dad31b6c34812e825b14cc01c81090e1e0b0c0964c23974e65e461199731aea2954cbd8d6f2e8a32cccbe8d73115222ac45b917310d64454676838929060464cbf8d1f07360a54176832d18da57741d39958b2ff0eb41f7597d865e0724586597b865e2c34cb98d7525020c8c659597983760cbc5865977a2fe152acbad2b3266165ce3c79748b2e348c4431596f877257c2c19c119306554460279510b2db057c2be53b38eb20c3a3bec77d276552d62f18395296965ae0908536acfb5464b3e88aa829b01540a68172910f1c849c144a3903e208c44388f30f361e5c2d484a2a8c7518c29253a786be4e9ac1ac5dd30694dce44b85ad26e565a609e8050b2cf1cdc3f059658bba04840cb596382220d8ac20c5ed0b9948168b9941e8cd71d8cb5c866b0c8a6102374c5810bae4814a038537006a028432686e8b2c30fac3ef595f811e05f2caec3c311f24a64b39595b8f1e1f82cacc1810bae5d5ac8fc09502f95e661db88fca67f4cfcc8f575db2aa17242dc851b23b25e64c7f810f317a0324bae92c0b2af15dc23a59558b9216e428d841f0196131a071c483225e10f426380e308e962de3e896630ded60f632d983cadb71994b6d570385be0a92839c1df03b60c1a30cc645316d00160c5878707ba0da2001c00500060bf4148861903a53f2683e826b2081085e8398fc9042e3b5a839c1e1043a3b5a755d07308a63aaa77ec02f1df948be102922f2e05654e2f5841b098965461bb931cb29f096c0cd527f879a49fc890941eb29b0eacc0952e3b1ae4b8aca5d17d0d5e4644126594985664332c9cd9433271651e29582aab28b26fc18b89e2b27364e45f059438e461c9c61459418c660ab2c9fc3b507620eac5f2593da136427e84f86fd21395f5693297d4b27721e44008074b2731c845ee55e58bfe5792c9bc25b1f995eb631097acb26b5ac49c8578b8c9e5e2ac1fc157307d64cebf883eeb263197c25a86d70a42508c214804d0f4e46e2888d9312222438437e90e2b2634394874870321d952be7f194af20894ce6390935926724aa2c97c2b7059a3fcac96c22f24d94bd62ee92f4b2570d3c15559298e96639aba9c5e3072a5d4a8f5c11923d56226c4488f0b24f0e54bc25925878250a499f9672b247215cc8f568d8b121414b469515a26e5452c40d88111fe4862c90c18530a159ce0c1837f2ce5647e3b683812ce564763b6838303060d0ab65d21b2d9622aac8dc74b26bd4a162c59284a80b50141f758cf915645cc0c283ad241e0524c675917876a645ac8cc1650eb20f7c1d598ce8aab209c4158807111e1554270591783020e34416538fa71e18fac8ac50f30dd644e0358206af4b5e94434540b8eda502c3cc59118dca57c2985d30b2be622aab67c7cd1c51510ea2187cea6330ee4af89318a18715bc2b0817ca00b17948c496ce9fef5f4c3c3875906d2080c8c5461f880a187a78dd6a50a9a4954260859727a53be63e686f68fd3123435d85cb01710b5632c842e85a71254228841485a3119c21442bb8cb61fa215cc2bb05a23be416982b91f610aee78d82bb200a0b0c7f942bb85760b547fb4f1b9f1e) (ReplayFast.packedGroup 6 0x58ba495c1190242476453248378b2e1dbe2f684090022008c41b854689f310244958925127624c427c8721082243ea374c9310e4224ea189c3130dd219ac00885290046102c00f8019125a22cc281831b00fa1dbc484859f2bca63444bf476f8022008c33586e9062624b4459801f0032140c18d807d0b16102c30698d1115622b44bf9173242217fc3ac923d128a05948a589510ba25e043b7897a9f9321acc80492d8dd20c4cb06866b125a298c3ef8fc911ea26e2496c977030617d429185dd125a29bc3b99629065e23e449988072bd21204528492d92ee420c2cf8933125a21a4c805083865e24ccaf589b893cf0c6c4f34e578646253a6afc32f127528eecba935893730c6c4fa496b8b3e579246fc3a912d520de994924a862719ac3748e57147617b42048d5f0b324a04925871d106e162c28183130636237c34689e511ea634452248df86361d8c191874b13b623d44dc43138022008c00f801911ae237c91192492c5222a44bf894f11ea0c4c03e48379cae28ec6af92810dd220dc19189cc9abf1ba441b8e571476357c7e4c32f1265357e335858b0a061834456881b1abe046419789090bae49126afc32f0bda10242a687370646244251dc8371abe1ba433587df0dce54dc29096e914761a34a869100947f544c9ee93ec947754dc2908a41147e28eca2588ab111619aca6583350c6a007c3178019049a1bd41d596651f9243dc4cb83df0411357e41b87df0dd220dc72b85ef2106298c6af90bf0c0228fc346840900221034011801f00321deca2b895102fe0dd445485d7115a206c0cd91e1278d42fe5318335133a0eb49858a670bfe5a32841c6e9106e19ac8418a410a06512c45b886b32022592841ce57210642fc2e885ef0812103434691e123f34c1c26651e18d7a589285fc83712ed420e72b86e9106e1f7c45995a70bde0cd43bd997d320221a449681bb126522ce1ba88b31151395e3f08837add21ba433584090022008c84191f90fa2478429788eb2c2204fc17582e9055e42fc197818306ea1024afb893b1ffe437472b85e3007619441969325106e10628f0c7d12dd218e4313873b065e2494afb8931127614048f053798812004401188eb2c224ca639b813ea3f318e431387d130ea1cec8fc53258eda17d424094b8a3f3102c294859d2bca47e418d89e4a3f3102c294859d2bca140434691f923c20c6c4f751f9881614a42ce95e50fa20c6c4fd51e18e42184c88150838c6a18bc37896e90dd20cd43358023003e070c0c891e10dc6072484190bf865e2422841c32f06ea17ec2068529210657dc2f490bf0b99478619781c91285444e30990e0a17f1e8c87450839276178c1ba8409128624ec1d7874b26f24784b87893094bb0eacb844a478bd6581a47ac52908161664af246e98dd223d451881c912460cc44d848f58cd6291c2818a5d14721d2c3b9858b11e9291e37489b10cd6291c19881bb1245291e4d8868f0a0617fc2c583350a52102c465860d217e25844578a21262210d418e845713c657942cc8a2d2bbe62cc51a877b148d40ee06a943c8dd319ac3748923039228c42818a610b160cd4ac887df0fc21dec81d85990b3e28b4510944b086a22bc98884572bbe17bc0dd997ca077162c294840b2bca278c0dd8995288218327d8c12126713e163b993ba8dd31ba43dcc31f13c51ba63dc83350cd618d400f862f0dd2112cb74824d0dea1b9c12090829edb23aca5596109197180c0e746e982d62884b0688cb0dd2073a465d60d0fbd1ba60b286012c1a28c431a840b0c5e1d648a58961145a62cc51a877b0dd11ee633584090c6a102c31786870d1a2884b068099146211e423b85030b2e146c5168a250ba2512c24088ab0f72222c51c831f13c61bd446584dd132a033c7b4c3df32093bce3cc921126512986343868d2c02288252fc37b137d29762eb896094af3db47b4826d1f09291e2f7997c947b232c4a24a29abfa0adca914a0babde3bca4f4c2fd2075270ec6982c9325d266e9f2941e92d70614a24492da4922084992910f12ed24163c099ba8cd719ac4968fb1065e28a2335c66b03922972335cfb1145225ac294840b115222ac45688af22e6488c8a193110cd6282cb148a610bfe0c6c4f495e50b32167c52b8a3d3166297c3bd876f133665f490785ef0ab65064523476f8ef618d431786e98dea4f12335c96b115222ac911866b0dd206ec4cd46e994be3ec4514831b2e4227a453092a10646270a335cfb1145225ac45488ad228622ac8b9890508061e04cdc99bb1336060488989e902ba5f9c4e1839b25020a549508a5723da29841dc965923f265bca0f876f0ee2054c0a886e91f6228a445488ab22e6060488989e9052a22bc43d88ad2286162c482840302320494178871d0cd55f9e7d88a2908125d14bf38a57023266f62cc8546b37718040c59456b3733ec4514896b115222b42f78a47103606ec4cd81812fa13ec67d881c712593ec67d8832913853ec60e3892d1f620e5c31a801f063e27a41e7829504960d8acdad50d2e69665637a9734910f162c44358758bca581ab46c77b32f93ec65058fb114ba25ac2eb968d14be1f4c530967d8e9659f2b46cfb114ba25ac50584092ec24cb4c5988ad0e3a295c40d93310232152c2a685970bd628f4b468a46a5071664cca4fb1839624b4505896b1f62))) (q (ReplayFast.packedGroup 6 0x6a221cc16d140e19ac31a862f14621f4451c86f10dc6184c201960d1441100e22585010d1a5ba4880416d940e1e3c47e84db034205b433585f50806180c2c588cb13be1f7c281860d115622b445788b1228621ec4648a15120625840c085d7143a278c3a78155063a63b44d88a610ec665149408a2d0a461c9438f889f0872135c26a8705100e1a943f58778943b4a8447a89bf25a628b250ac8fd140e180c3ef80110046007c00c831b142a66d403e4a1589b64c8c33549df89b6277c3354a078fae1f4c26d8a0714de25dc3a58181038e4d8c4994a078fa6136c3358a07038e277c4a14a078fa6281a506d6e90bea555c4bf89650dc61d2c21a888d1cf6157a503c9db310625fa4edc14b01aa63b247ec4db02da19ac47e89db143a281c26d89db034218d431c878d0fb217ec307997c940f1f5c50689df8a06420a4edc16d0cd6136c47e81c70faa28344ac85030b161f4c50a85d50c0e22ac8b9930a91fb136c0b6866b140a23f40e489da91fb28140d08a0d1196277c47e8a1c93bf256445488ab22e644544ef8529081657942cf8a06a647140c9914a07940e13fc991c5d701aa0ed4aec530b862624724d4c31f13e91dbe19489cc89b74c2c26d89a912661dbc0e0832f14614c2e0e1876e911b223447d999e89b71dbc0e084daa5ff4b342db92ab1bee0b842a552cda4960bac2a34fab85be0b842a64a55827e1532525c6350c5e5d3c3ec4a0193ce1c8418f89fa93df10240088023027e5bb42a549e7863e27ba4f2c1212705136e3b7816d09b628144d489db865e24724d4c1bb0edd23f64d4895889b7180c26d88fd0fba17b448249c1876e4a1247ec4db0c0623f43ee49a98e9622a44559223124b1bac1db87be91fb136c2c5866b081a14a4b0e8925144a25845168a392d361d2c456914325a626fca1d88fd13c5249620685292c3a136c33589a9124a1d2cbcc866a93531034294961d0b16299c52a897f2d3622b48a192d313b650ec18d8a0089b7136cba04997871a1c843cb44db8f0e66ec20685292c3a17b426d8a25124b25a452588a9115a450c96989c12876279a26dc78707ba062c31a862f09b61bd4a2144db8cd6162cb4d88ab111613ec3c380cf09b6532c36e925b278a159c4cb89e5063e06ec49249978812102c07780e908e9260614a94548edf2514966863502da2644317876f0fb2260448686f50022008c00f80192e6a0c7cb184981a59a1dbc3f0816d13221f641e9866b134a140c2c585d70c0e22bc43d950d2e6a500c3a389a90d1a26044cb49a99352162c20498f30ec61c74390928313392606343868f2c0226023b7c66b259a18d40b689910022008c00f862f00324bfc48681cf06520c7c3e98401130a58c44d586f124421b8c3b7899d028204847d552ffa59a05b44c880110046007c00c81c7132a1f7c18d83232c624a844c252cda59a265419781c912194b3696692ff133a25142f1866b0faa26ac371930b2c1a2664ab68996a6171e3cc3a890d0b261024b08871d0bca10343a58767278223e447d921110f61e543b186bd0d1a131428c8996a5ff25143eb89a90faa26accc881cb12194b363eb89a8a4df1b4cb0752098302069a8f0c4011e5d43ee3ea8a24a1ef025c8a350bf84363a5245ac181116928fe2c48a3ea107035437583cd0a9e06a27c2c0d52f8d28f634892fe912b1b1c3824837a4de22b2189c14b0302514a0b6c3130cd605b441b8503112a071c484897b0baa070451e492b863e242244ac503112a22acac14895a4463e143e9897e906f19ac189816d0b16060c2eb85030c0e22ac456922310363e1441b889521064ae41bf90830bae10245298199125604642f687d30a9a1cdc4ed50838fa6250a529c5d7259924ae3e98a66912b19ac0b688370bae162c2818607115a4844bcd88950bae162c2818607115a206c0c1896d14a522562eb858b0a06181c456881b0306225449d892b14870dfc0cc492b8bae162c2818607115e4c444958a430d1a05c499148958bae162c303816f915a4844bcd416d82de0c4c19a80110046007c00c816d039622544a893790faa17942fd85290046007c85f4895862605b444a90830fae2992841d0830626072c2fd83350a52008c00f85e526f242feb0181c503212256335816d112a420e3ea8312912b0e0c3b681830812225447596111cbb046438e8a3a912b178c2fa8a6727824f4447c8a4b0bce39720b6c3130cd6420c85f876d0e4205b4484935911ce488c9dd87d5128505b685f83131f6222543ea897f02da4b1c0e28944912b22543ea897ea17f0044297802321060504189866b217e43dc49d81212c1a5ba4521868d0a0248247df851d14a543de3eb8312a17f1f5c4bd508383960c4a496c72114c505be0b78837838e0c4a0b7c9770c6a0c4c3358011004618bc499892d0fa61bc453787730e961b8c9dd88fb02de20dc0a08a6302420ca44e6839d06fe3eea0b7d3110b2619ac2fa96e92a7a54d45208e7b25fe10d40b7855e925b19ac189892d126625dc534876d07063ec453185eb14d2102420686350c4e420c36984c4a107178c27b851b2a7a290407d84350812103426686bd0f36239c477888b11924dd272ec5e30812103440d92110336665c3cd492d92ee060c31a862714a2120427e85e1125a29bc3e98a690da20e0c362932507fe3972496c5f50ee6) (q (ReplayFast.packedGroup 6 0x362402b912500e6373c0b5933f07e2050c17482db1c420c3470782fd22f2074c19a867307c61f3470f4469a6ba369c234933f84ba3842215c5c10a4e16cc2154469906a1ffc9ae8da7275a149c9cb93b31b1255a4234933f1c354ece019820d0a4e14b402b912500e6373c0b58140a72f4d746d38033041a4e5c9d6c043009a36246e7805722494e5e70c88350ffe4e5c9d68e1a88574fa421553ad8e061c043b08e1d1c3e38843d5865d23194e5e293956905aa3624225937580ae01da9aec8350ffe0834293804926ba38649ba8e1b2ad20b546c4844b005a015c03c876f02d6483c6e7535d8092149c9ae84b71c365aa49c1c7611c414dd629384310e06387299fc76127de388297fd2ff0a4e1944325864f1c2e387471084311b4e097470887b332694bfec838027005a00dc6c492ff1b9d4c9615782b33126383a70ace1504ea382c991c0ed1b854c2e3e687daa5ff149c296926f82f20502909c25f04a23872907c5270a5a5eda8f4cdd502e236426c5cdd102e2362a899c5612d4d4496107802d059605c4ad79906a22b564c3fc5103a206445478782591e454456131825b2089440e796904f04ae4252880c2cd3291420e37287bca083308c6a34e6b893639aa814c32d06362efa813c65d3175401631086230de5126624c8e6e9f8b3bf41a48a288137167c04d92129f7f17f42b584e70b993bf677e942d1f220b347de4f979a7610446a94f898aee0c327c3c6570e813bf6a1682c505923e5a772d12507c10d761ae95ec9cf704440a04d73ac863c9a139c26b04e641026afc18b285529be1e0988094cb0f74c6c4a63805e63aa530c0292b3927962c089e494970684465412d8c9a04b2523c15d276529162c3996a9483165480242d38c920b4a4b7c52d12dd285610c98a6941b0b649d6429385860a4a503c6a9249d28060378efc93eb161cc1a40398c9a00e216cc2d9317124c63c4893093db57ec03e49ebabfe01f24f3c0b72e45277e2f7987893b717bcbff447da0e611f24e9c5ed2ce1271608697f493731614a0b49b18f0e5f124d6c5f52de126a627e9666933717acbbe4981831e59fa4b7c56f2c7524ce2c4980892631d54bef492daff6608248cc2e5009604fa488c70b2aa6512a481d47927b523f62eb899a917f0f0499f47eb830a17541bb97568f732b2c0908b608ef31e249f1476f82e201e23a1d98732ed1be60248431098253b4a1146f19ae64522335c5eb30c118e637c821504263ae210dc21b041a08547f5421b9f8a086c81444ff8c461d0a27cc1ef03da188c005824c89b73c2479782791dc908de81590b704f23dd20b6c38907dd04ae1978ad706ea060c2eb89eb13da06ec5f788a9115622b48b9881b241e5a2c922819b02a2054c0508031000e203c191812a80fb05b411b974102da08dc27f807d1abe28d203ec23709fe13e449187b90cd6136c03e823711fa18d43178313105e24049019995147113e626d816d046e13fc374866b0de218e4313873b0c26583421c832f09f11bc626d807d063608dc27f86e911fa1024b08871d117e0cbc48c99b512851ba60d081ce89ff136c0b6807d046e23f420481c9146229a418d89f509aa29bc45f83230e3a1dbc94189cc89af07343ec4237838e073403e816d11fa004431c8023046e050426b86f109fe2804374476f925a29a2378c397130113fe31a84d7072e00440118141293618e4313873b24fa1b4c27f893b0d8e0e5487744ff93ce27944d444d7a936274c26b84ff14c629944e285d726ed13fe4f2876e89af24cc4989145122108de47e84ff072e135c1e986350812007c3178627003208dc34b96150b2e0264141946b049651fca2392cc846f102420582370b2e582c0808478846f23f427f839709ae0f4c3c381cd09b601f40b6866b081218bc00c86f11496159c3ac854b249608243bc85b90bd610042c5850325fe08dc290903d204e26b2378c66b09b623f403e81cd0de20f4c38e807d02da23f452587470eb21de42c591e911511de626d807d030219ac4998a412a6a27d40a586e728bd1bc6a9e89db2bed13fe47e84d707a607340b689ef0ace292a26bc1cd09ad10e631a862724dd01f621c807d0de225da03ec66b00fa136c4b4858b2f6a5a6a03ec77912ee19ac281816d12f61de44bb84db09fe19ac03e871d0e4225bc92987eb12c901f60b6843912f61de44bb84db09fe5d84455922322e624240a588fd034219ac00886390046007c3138019063e01f43f589650a36038406a920303463e1c4bf817f0e7a0ffc3f647eb92f65d84455888b22e624240a5913289ff05b44bd877912ee136c33580110c72008c00f86270032291c39d89510e4257a44b284ff01aa555cb7491032eb23e223bcc4390de3072c21c84db0cd618d431789090b26052c3ea86f12c1a283226bc16d0fb110e621c816d09ae25da352c31b12a5135e4bd8409081a18d4313860f0c261b4cb0684c50d8e5ba44b2916312d110e60b6974088073e14890892482db23f426d8a0702da10e420181a10fa225dc0e789b909ab4a8447a89cd2e8a298a201c6350c5e1bc421c816d09b619ac20186e314de184c33584db02da10e431a862f0de2100c3718a6f12fe0044011960d2dd22914280868d03924de44a1814114ce04847df440389aa29bc30984032c1a291226ac74b07724e5c47f91ef01aa) (ReplayFast.packedGroup 6 0x1624285903ca04f0604735837b1996162c9aa9173115662c2735c1810a4a4bd408c8e191a52485467a454f8a9e0ca45ed454f8ef6056457c8bdb0f8a153c0e08a9e8a9f1dec3c38aeb03060dec3c185c70eca16dc3ea8b1d0bae153c5898e6b15b61d648a2858b11522c6445588ad115e45cc40d887b2a2e1494b4881191606470c3468565306e13d42ae80cf31d9153e3bd878715d6060c37380d50782069c281854e9f0f0f0488f4edb9a5a30b467c8e6b86f648526fece191aa6049c6464ddf9a0e0a9c66c8289077a42f2646c73f1919323eca9939124a532361d090c51f7931fe2eb952897b71dec0ac8ca117b607045f04bdb8ef6056465087d50ef605646508b5f197e1dec3c38c93115222ac8b981c728522b220acc7c70ef60c8c0ac8b5f17b632fc63f8be10ef61e1c6498cbf06ea1d943e1831b1152633c6414c7f8ef61e1c649818306ea1d94454831b3232320a5edc32302b21dec0e4832f15912046964879a82b31e1c1918ddf0ef60fac1d08811191e39ac76d815907c21f1484690d70b8e0fbc08280ed10c243442788f7b22e6134c6468c7f27b62f6a0acc5e30f0e323c3e287850b961d940ac87c721ae06e46fe902f07de461c43190d324221d843cc4edb8f0e0c8c4088ddf191e3b6c5ae97a507dd3b6e0e48e6b90225d0a647c3ab076231da408c5cb102205941ef81b90f0e0c8c6ef877b07d60e843c298db01da1f14846904504e2425a408c7870646377c7358811065e29d41f7886924925d840e48b5c9023323c2f18e6b05f21e1c1918ddf0eca3b6c40d929924226474bc087991f0e05ac922948902130424018881132193e1e2f192112f020fac19781cf24622b1276dce6b0f0e0c8c6ef9764991f39ac3c383231bbe1e0c3bd87650b6e2d445e98edb0302323c413932703922aea735c787064639aa647c5e3103648440cc879902321c7439091b9191d3b6e6ef83eb16a22f4c648948323e6073c08c87211c32323a735c3b507562f4a710c7230f2d387e3bd87e09c3b16548e14e1b96fa0eb45994e198b32470a70bc5e30eca16dc40d921103324c6c3cc4e15876a0eac6014e11a04209e484b4e0faf621b5a705c85710c137f613c826d1ef6636c82d4ddf871a0ddc5a84dcf8a5a651a2efc6c52c42177a6e1c2c9058e230224cc4991cd639ca6d3c56d0ade0c2a6c4c2f70f4e5752168c65905a12ac65588e7699db376c74085331cdd2ac63b08e8090ef1e4c73e483983ba14ac29486af0cc218fa418c6a90f6719743d386d28edf39943b08e588087149c2b5856100850fce1f9930a8087608cb99804308f5126624b84988c9f088cad041b5836a073a325c10508e9185e225869e88d300ac0b89593041b015ccac40038006382a01dc5270a5a6062001c20d1b12000c6ef856f0ac200eca558dcf0c2e661cb568e111b4e064c0be817108d229ca30bc20d1b12000c6ef803b2956373c015820b044208bc6fe8e1b00ae19bc30b8e1708a61dbc3fc883903a60be417e81d51c1d185e02b80031bbe52ac6e7802b0a4e463c97d844b055e0b843b791151c1d00ee0018ddf1c42185c32580031bbe012c71081f10cb600ea30bc20d1b9e000c6ef856f0ac205f430b864b845e00ea30bc20d1b1205c40018ddf0a4e45fc70b8533156211a6109821f1bfa509c70d420d8006377c6ba95b70cca083201bc675006d074632c84748007000c70540378a5614a432a94308007000c6fe81d11c3e19fc0ed852b0a5200dc354863f0caa19741064037806e484c70843e38d521bd20e8c1d105bb100414241d1800637f41148e1b0e02041470c40379c1603e4705803707c6369c019864b1b1208640e88e1b321220d43ff82dd1b9e05c4530932285bb11a470d41d18c96362410c8da70066382c01b83e3000637f4293867b045247046e1805501420744530816b02e2373caa1820683a307443fc87fb1066079cbc586171c421f8c16e82e91c1e04246e7464b81fe382a234c2e9270500de70580371b12000c6fe852707e233b410643f1844e567a01bc3f11b9e0f8c0018dfd0ade1584037821902e205f45518037041a08a4705420d9c4200ee3b08e1a806f0f8c2b083f10ade01bc0be8dcf02e208645518037000637f40f0803b1c3a607441a87ff041a369c234959d1b8511a603781db0a5214b42b5856100ca029c01280491c2e11a48e08e1b08f2114c55f44698a56149c7c3823c87e30f8c293814302d614b40a2803f1b1208640268e170ca20d046d3803303ce20d43ff8a611b86000422880ef1c310f8e15782c505960b347088dcf1c420d041068da686830114c72420d8076098470e403b8f66409a001c1f71c2a000c15782c505664c944b78e110692383a001c20d0a4e4bfc41a87ff00061944325864f0c8e385c70e8e211c3610c4ab48da71b1200cc02b807700e6112c0b883411b9d000e0018da725fe11a470b803b106a1ffc10683e31b12015c70580fd00ee114470c43e381ea382a001d2ff08d2385c01d88351062211c41c8e15041a07441f1825d1c22101443b83f1224a373c001926f1db63882001c1f70ada15bc1868e0f05fa000c084828d0fe20cd402c91bb1b8549be295852d06920b741554edb9db6125c0808e18a24b149c296803f24dd0f8e97f84691c2e00ec41a87ff1062211c41c8e15041a07dc293856d0ade))))) (q (q (q (ReplayFast.packedGroup 6 0x22b4625881b26625d8445793110e3a162c7e18c4724a617ac62292cb23c62a921d4d14313e90df6178874305e50a2614492af18e50a261448c3d18662ef461a818506fa499c61f437d98660c6c3ea8c3685134f041448c4117822cfc18d8c530726178c39187d52d5e49c462c428985122cf45df85e32562239c911968f18a21f541918c428513485c59192170e460a240c185e306fa2164a058bcf07521f545e14c7398e630ea957d3b3255e4f0618b8c4ea55f162c39192af062e31029d9cbbd187a30d4c5a8c3298e73134639969f17954eb6004828303d251fa9d1c2830d3d4c562419314a72f1e1c1b653839fda413c1298f2c9cf7050c73d82eea6bb092ca1f8249031e173294ed29d1aa2303c9aac1812a414a7645488ad1036450c29292d3181914ee94e853aa67f043cc7b839b02894c96c9f932507760f1c5fb5325b0622f9a836d06d264a3f4c12d8efaa64b098412a8f14a0db3d24803825320d94c8e88591cea63709244c0824a89d313a40dc52ffa5fe422c1598ff0a5ff0b3415b8fe0a5eb3c8415b8f30a59317b4b7f52b9a5824762952d611247e46e26afc3dd1abd49be1709698a42b192401a8414a2cf48548b38aa8a42b459cc0f5213876e0ed460d51f38cc235d425a918f22fe08bc23d51eb8dce2a02892c25304ae37a2735c6212b5132362f784ca853f0a7c38d469b8cb608bc34d486d8cb608bc34c47998bde131a2cec6611da50c2639c925482b339ac0ac91eb191a21b418487d515390c26892859d06121e640c185e30eca0f0495888e710ae59d2436c86d22493236184859d0f3244942f18c8d2571449689291eb83820562892c7c7224a39ac0ac859d06121e641c191eb151a0f041ff908ca3d71f1c89281590b3a0c243cc81cd07060ffc8f583c1211947ae1c181830bc61d942db8bdf0b263ec47e191f32ec22f745ec871d115a22bc929881b26222f5c0cc91e38a164f2a8e1c3bb07822f428ddc3830306178cba69358a30f0b3c7dc51318b2a53e2892c40102b107460e8869ea23f0c5c56c5115958e62cc56250278a2213b2436c59d10da0c227e1c5092a2a5292735c1c702b13876bcd992311cd38662c088c69bfb07f41874bdb828e294a3e1d7bf0da11e1600593a282b31dec3c383a10b3a0c243cc83830306178c0ac87830f0a170c2db85ff0f861f1c70e8e6b137e26f46fe8e190b32385c08c96d3104e22b40cc8bdb104606fc4798bd526b252949ed871d193231e4baa815d1f8537f63bd8765039237f2735c7c70706178c3c1877b0b6e39ac0df87232562483447888212662046470c873f181a0f0486c4e6b8706060c2f187650b6e37f470c8119222938762ce83090f320e0c0c185e302b21d948138e1d1cd6445664681989c3b409c2ce83090f3205643c1877b0b6e178c958920d11e2208495c933115ea046470e50278f8e1f0c2ce83090f320e0c0c185e302b21e0c3c2877b0f0e170c2db85ff157a26fc4de92a5193a387c2ca8e1d02325b4c0cc831f104631e44799359294a1c7464c94f92eaa05847e1c63f1db71a041884e6b823e4af457b4dfda18a37f49968c9e9bfb37f42c291309bfb4af46a84ddf83b2199c8c7934b0c7d323641188f325612f6ebb08c9e8f330c242ce85e302b21e0c3bd87870eca16dc5ed8c870e460e4c3cc88f11042226c9698d03191a2fdc6ef92bd1a09377e3c38c87037e0ca456f4c8d990e0e4c2f183290302323456f4bdb861216743c3876517b61f54648858b316222b4908975297b70c242ce85e30f061dec3c387650b6e0e4c4368bdb037a1f54600872303021e64478882111364b4c6938c8da5ca38625edc86d0f0e0ca43ea8ae890db1d9495e459d8f0e32345a8859d062e2d8a2cecddf0f0e32345a883090b3a2f6c53c886d16fe1e0c3bd87650b6e0f5c8f296d31c321cfc6fe8b772e5a0c9c59f4dfd8e46175434686051f8622b416394729bbf1e1c6468b510b3a2f6c53c895912ae1e0c18b8b6307ae291c8f2867b2da6499432d865707fe3bf2646c59d038e21b45ed830914ea52ec542486d8faa16765ed830902b21e1c5ba8b5314f6377c2ce8b65242e21b22cec1590b3a1f1c5ed91e514f516763e387c302b22d4c184878716ea0df45ed8a7b0ef60e843c185b7054e5b4c70c8c8d0e7e377c0ae859d064e2d04b98942d04460c3a6efd4bb17192f6e0ac8bdb06522d4c3ea8b5c97b70c240ac878717b62dd4a5d8b5297b70c243c3832916a20704c908b248a9f05941eb91e286131dec5ed83090a9e355e1948a8691275c64449454f8ef60c240ac81c7171d0c262a78309037a153c1848bdb02b21e0c3bd87870b6e06fc6ab85d71a0e060c1bd8dfd23d622a2184c54f0ef60c240ac8bdb1cd63b6c3c38d0706f60e843c185b70f8e377c6fe96d323c937f6683837b1bf93b6e0c087830ef61e1c3b285b70f861f1c3ea8edb1a5a05741bd830b2da63864a908d7c9cd71dec60887d518590c263e38bdb0ef639ac2a78309062e2fca7c3c6590cae492a184c77b0b161e1c601818306f61e0c2db875902ba0c2cb698e19061230a2735c54f17b61e0c3bd87870b6e1f1c735875902ba0c2c14396d31c32162cc5888ad22863e1c9698d289f0f162cc5888ab10ae1d947c34e6ba90e1e0c3bd87870eca16dc735837b19960f1c3bd87870b6e1d943c19026a1a3) (q (ReplayFast.packedGroup 6 0x24bc5738cef15ea48a458c88cb07b227048f88b1aa4532bd44658d6fa8762b161918ac499df1b046778ae7038235b658c8603153635ac58d949b316222b49088d6d28d62b126b6c7232f3935ae2eb922899df29240e08b098dca2a6c1e695f1115662c42a9855126c2507a360c1cb16121b04ba04b0f81924c0a360cb0f1ad6163467a975111622324455917316da1b042c6814b25de4e14677827b26423382677c58d02964e1418980cf225e33ba360c1c117dd1afe36086be9ad70c7c5874d19a65e30a2587ca8315ae2c6468c8af511960e341d883ef10d249245874d1995ae07045418b190c062a6c0c0949b2f952c3ec5589331603140c580927b161d2c265848d189acf0c645b64d199a320c7c1978cd49a8315bc9d24d1995ae0c6c57a4c1d8f6e1f7a584c1c10fa62c245248cf7176a51846154b0996123074b658ce9a7162fba656c31f16d930765b6948d16652c2656b948d153529263e98b1a83972c2468c8a491ade072c6b598f52cf92e861e6991096132c246a08c1d174232b260ed5e9183a33a45248d6f039635aca1d89c11ad92e8658483231a812c260e58d6b174229246b781c1038e30749c58b0899d333a418d8d411ace30740de831f1611359e0e58d6b2bbe2926a448b0914920ca46564a49a4fe34645248c1d25e63504a448b0928d6359aa44ca49183a4bcc0e38d40a4ff49fc6b681cb1ad6292460e9761115645cca449429161152265248c1d24fe35b40e58d6b2ec222ac8b993db115a484440d885702d62e841e08108a4ff292460e92f30fa63502524c1cb1ad6292468c927f1a8222cc5d0527f949234643e98d6d039635ac0b7c5d502de5d82524ca49161206f46a0831b2bb233a2524cba1031629241948cad072e1fb46b3c31f19d129260b583dd0316072c6b58d41063633a495f80ef01be03b46b38a4925b632b40a18503023e3e92524cd41063633a41ee8a4923e1072e0e58c1d037e2c240e295ea839752246a0927f03962c2293fc14b29123504af68d6d0faa35bc3b3927f174157b60e48b090fae57ae1978d40a6331b9498c55e9974252246b592f31ade22a43a599a31155577ea468d6ea5e72e84a448d6b115222dc43592f316120c6c674815d32020c8c68c929f19594bcea4492f31ad5576695083231959522619781c916114bce0b583eb149504260c1991d0bc64d64998948925e60422aead5d52bb23ffc1318f00abb3097c1308f3eabab3d64809825d21cd503e4f3835c860b5704aae430386060c1474852a5a33a4b3251ed7a7111916462f28595281e3e1c95240718b2201c451e55c993ce1732ad7c5952d425efc95255a98dce55b2ad0c5e7244d567e564838d14e956767778fb904b63e6aabdd4d709065492ab4d427033d552e2dc836aaa6f552c84c55358a4e5394c15475da0963fa412890908e231c443ae42d785ae422aa94c2512091549600480130199548e2b285670d09545677681711d0554363c0836aa9db413479594cb84ae424aa57d08f1e4e095c8244fed88161034276807c9f9b52bca658fed04b23f32a65d4af04be5952a5ccb3501aa2eaaa43c29b22f55216b608bf118020efc61754838f02630aa3cc0c515a550660559418a8e7523c0f854638f020a74397990f0e35517e12e8f8ca8af1e1400d800b0bda53e49b285972845514e9318f1aa8932f74c418ac4a887620c54154418b423a42a18c3cd1afd50ae00e95c8a7c74f8cb4b83c3185d383670682c7056a421a706cfa105623e7a6d5ce271b56095c7065427803600340665419807a0332a0bc5273081502e1e18cfb877633ea0cec12725a644f40ce506f8dca41ba9f6c015001205129f2d17d048e54acabd80b532054f8eb4b8c00a7a316649c153cba37a63da9e3c5070822127a9d9c18327654f060c192baa7671d2c95dc77304820f0cb7592baa70717b497d998d33614d962f6854ca6a33e7c15b8faca6733bb412d8fa885b33ecc16c81f4a563047ca3152afb31a492a90bc5d7242d4a6671f8a74a4e304540c8526784f63dd277ad3831dea0984c9b4ef59dea095478751ad801a04548d640518bda014290bd485033546f60059524a30b02ac8e74de5856e379285ec179007e04fa7d9c6230c4a3b4e9a8824c98e7196c7694c598cca50d2625d17d188f46441234c41844a49b2619c04103d92f1e12a8fa8948f0f4c34c88d50eae500a481c65b0d3121661eb8a468e87052c2c688fc840b081418346a7a49a5cd414a82058cfe0812336c18b06d119163169184840b08141038759315d0df67fc837d059a0b2c86c91bd1f650df67fc82b321790a2e0ad987285130a7438d40a384323faa02dc05b01462f2a0d5c1270a71028e5e08b23070617543b68bbf0f1e0c7c545828931665d849968bc9115a1c742cc813b2422495c5e3879a80b71d0c02d8c55167e0604be6405b8e861e3c0d0885916920a241c185e3136626d41de805b18de06ac47b8ab30276240c38e93db0146209c1439299323906ae4da89b300b631bc1de811912061c749ed88272532647414380a3063e2aca051c59906f9016e3a783830bc60ef40c2876d02aa17e429185850e424ce49ac8ef32816049408e88e711e20a2c8b98857282a227c44d81ab068a1a9c051805b0cda14d4322936490b362d43a1c78f03422cf46268c4105120e0cbb0932d3166) (ReplayFast.packedGroup 6 0x32ec5ee8c29a5de052c46593848ecf386c58b8c2710ba052c0c08d7d065232e4a35876696034c3ca8948cb8a121b149bb485d83822c0442e8ae716fa232c69487d31a552ffe062971696032174465949b0a9e072c5808bb32a2622ac91187d324322ed2580c85d1196526c2a781cb16022c64a8988ab24461f4c90c8b1a960321744658b010fa660bc0e08c2892db060c4b6485d9196349c6be87d310b9232e5ff8b7d11960704a4d854f0396544c4559173150650a45994bff9f86232ca2881c117fd51462a781cb15ce486ca18c6c50a1222c446488ab22e64bbc9c4937784f61c227e1c8cb0a9e072ca4d83831f85232e69388cb0a9e072c58b8bb107065294b8c88e68a9f07342a7536383024d8a2a7c1c70a9d4d86a3d8d7e8ecf35fc3a587672862448a2a7d36107fe153c9bb53ab8e02424a2a7c54f09220c8469383d103162c5c3ec878106ce0c7c6798295065232e29bbd36109220c846bf8bb1184e0604a3d8b16a6c31244190854f1a4e2c5c1948cb928d65aaa465c1c1184d153e0e6854e91770fe4465454f89220c845d89361117635fc9bb8cf30fa635f43b6854f2ea522ee9bb88bb19e54dde0c1837f02ba48246bf875907ae1f4c1858d7d050e1db4ba9968911cd4d8658b8bb126c235fc3e98d7d0eda5d4c4739173038250a46135361a4122ec245dc183117548263b9995d2431386eb558b1690bb07340e08b171afe5a4c6134321864204ac19a885d171648245998e1b030a4c7e1b99813116a21842d288572e1148260dd885d17160cbc541485d838e0704599818510ba1f4c5d99851150521769048a8303762172979c50b25b14826904832f171548260e0885d976a2ccc1e2885d038e2e2caf98861302521765998a6f150504ae09581bb10b9239638e98e6825704ac190885d25e622cc0e588e5055e0dfc0ae816b0306175c60688a9115a206c0cd81990182046487b8d370d1a142c1e088a9115e4c4443d88ab22e6162c2eb941f2abe15740a884570ec61934c7e48e59166327445488af10f622b440d88ab22e6162c60685d707824822095c32125e604ac18d88e518194c0e2db85c7098d4bce0e3885c91cb5fa49ed48bb86fe1d4495d485d83960c8442e88e50c061f8445d929d243622ac8b99429116e21acc808c0d07be31fc64e88ad1036210c3ac85d70ef61f3c36e877d0bde05945168a2b03060cd41bf819b017654ac12092f304060c3c0fb867f04fe446406781b911c617240f484cb020a3bd2979c33118c14a764598af4917722ec90d88b710d622ac91199012432355245dcaf5163622ecc5f50838ee6420a472c85d064223942eb87d3253a486c4569211115645cca1481c12f3630a294ec7d305f22c640e08a9b183b22a41e08109915622b442b881b24220422472c8e51603486c4559173244650a40e09219185523962eb86031636486447f92492936182245dc3ab0786355242ec32103962174095831f0306175c57a83bb06ea4c7443488e524922a6c4998b010c15217642e88bb243622b49088c1d0fa6619c67a4c1d863e22ee301949b15ae070445d48cb8802423245dc5d728a22a6a42ec85d243622ac911831f243233da42ecad711762c6a2a7c85d077659ca095c12b19a90c86190854f16fa232c0e38b8b0c060c8c5ad92a1183a2ed2465cb6d038e0c6c5c5454f8a9e0c844658d0f83762ffa465c5d70302071c6878d028e8b03543a2454f8642153c465929d0c06600c93f81bb24514a7693f831b03762fba93fc1bb181948a61918bdc9197153c19088cb23e2154495085512e6a1b7445488b1119206843018c9d24520dbc94e8119064e49fc6305229993a1544b9a86dd115222c446481a10c060e3c94e8119245249feb9693211a6d48a664e8c61050a1a3c0f1931ea4130604904941f019e03542ae8d49306e44bc3468d369197232c8f8c1810bae343e1da88e502d924be1c4993291974a4466a48b5876a5d5a2a8c1811aaa0f3437295f1115662c42a9855126c20692360c4f500f9153e0e383218c06072c360832116fa2a0c2c6854f11964afc07780ed01be2ea43f092bf019e140c718860d2c3a22ac23f888b09b9153e541858d125e2ecc45a97511156488c9d58bb50a9e0a5468748b5950622d45da8d81a8d6343a497ca83125e50ec687c32916b524be3e98bb5116b510c5994321925e22d41908cb5865e340a190c8b52e8222d449786c10396343c95f943b01da037c0778d21243622ac44592bf019e50ec1908cb530fe137423f8e312c3934861948c9c9a1f232c45ac1c1116a24bc0e58bff243622c446488ab22e6052c2c69385019e4bbc189827b1a4244bc9908d0e997b22b4c5848b5838222d24e0c6030fb122d636089c10c0622d4654d46b0fb122d649781cb0d82270490d88ab22e60ca45ee9389019e22c446488ad103632f445a97350dba0c4c65a912f264232a265ec5d728924e2c614994326ed22d66c08c2b116a32f24e0c92f0d82072c0e087d3138234ae695938b17fd299e1948cbc9383486c4559173079e0e64be987810fa617bc4e08c2b14ce4e2418980cf1af2120c28884ef30de535c2b584430c8a489c88c8cefa316032c26549c193824e2c1e792db0b920a5418385ef0efa0e64be9899d06622f24c6b81fd03f60bb488c918b009a011426649c1a7160ca45ee492f8d82))) (q (ReplayFast.packedGroup 6 0x206c90881992fc25972af5c013032157a62f080c52601578631f8733084a105aaefd2d10c7d5766ca68e0b2ce51b06205840d0d81567e29385992bca1d640ae9341088a5fba45ac181116953c61d6882ca9a31424c779784a7031e2c1b2863ea6f74facb7d51dd86c64e041b45149a316452265ec6e72ebd23a6382937b118a16a447445538a4a477440d855319795316cb89950a94b0a1c95b53dd8886456a8e9d1d322914e3e3c5938e89f713ec9ee94cca91316e40bf97f2a7bb4f74305479b809e11da24ec81b10be4844b2e871d0d8a12743cd516589de01f28a7d2fb229d127624e92d5081e4592a30c4210a952c6e3628b1a9cbb476472e9252a8a31f9436952e1a5c20bbaa24c3b528094be608c942e8a0b141497c54439dea0d2c1a7830aa85f0254b9852a3a5462492a10c3b507622fd23a8c75128414ede9b9830ca4a317bc928441d8992132c20e93b6a5c34b84176450f8a1e4dba9b9c57d0d02644a3cec5dd0f3a4dcc4fa47b9824e1ee2a0ec1db03b208d23dec3b70f7a5fac1f747bd8dca0edc3de53618bde44642669315090a1bd2987c5670af6647a96bc72f2c354ace09b995ea53b218c98e47458a021d12946c5e724ff143c9a2525d8cbe11da91cc165253d48a688e82a8a26f037ca7892589f8708a470fc75907be578270ec7af0fc1386e3ac83df1c2135de6bb925a9c23387c3e74d819ede49748224d7d9c223dba6bcc515225e5a1406681069aef0f742bd93a49adf0f740c5836c82c7058cb1a4d6d802a055ca0e4d55a3ae55721c3c375070e2f4a179c14105e534663168d189a57040c2644d29a5661e5a1d9c3b302aa20b2693c12729a134861ba838715753446bd58d112f5614046914d198c661bd2687d12f15a133a606f9870995b037c91c4c6f81de1322615c6f50d521322038c50100e130561ba838d15d52fbe37384d8976b14243854b1b8a121c22408c6c510212b161da978695371b143834551870e567a0e8ca9b03920742190c18106ea0eb498041d183a22a6c2a88b1b06420c6c0dd8ac517dd2c6e2a881d1063633ca2a8c55103a22a6c58d88a91156488c5da81bb24524a84c8d8c2a976b22a445b886b3202343a58dc1bb184d2b5e06d806c8aa3074454d855115ae0c84562c18115892b5e1da816d10c245cc911941f0aba4d7c6bf92a119d115460c0855106422b1645488ad10365f422a8c1811a4e0dd41d69901065a5da4b13886110c631bc6bb80cf10ae206c04a855112da072a2a8c511090613bc9f092d72ce5074654d81c90a9e074454d8d510aa249fa0e8cac50fa22a6c2a78d51064206ec2c595131156222c60696651a9245cc9978cd5145a28ac56b97350dba1bbc58d8d370b3e10f45da8097268e14540e84bb58b3e0f6cb9a809523ca0a8ca128695268d2c6e2c5951311622324b7c4ad78b16544c456881b12da340a3b3c76731c52b1654d81c919592a6e60a831b176a30545628d1915ae34845738b1b1ade2a6a58dc7d116360e2498c4d218fa2664c58d4bb5982a0c6c60a8ac51a42346456b8d6f176934862a78d19162e4a745734d19865e3052674c323197130562a78af5182a0c7c66a4c158a9e2bd45628c1519d21f446aa874b06523274a1d9363181933a62a78c1515ea2b145da943b1a4130562a78ac51a0633a42a78d0315ea1f446aa874b2cd23052674c54f1aa20c8457a921b17bb29244564ac597ba2b14674831b15ad33a61978bdd8a9e2b1466a831f15e907460e886989793613c21e942f28492b162a797410a9e5dd45ee8bc9158a0cbc58d4c71b2aa462a562cc710a9e1f840e18ce9158a4a7c0a4991697bb2f242a78d5117ba30546a98af5072a072c6a986c503020314bc28c29103e209c67bc841297e4e24137826699eb59949df831297bb35541ed8d51145a28ac5ee86a7052a14742f3973507b61e1c94f8da70af205840b3830703fa32d4241935b22b6489cb7b94e301da0394caa81e9099633beb85823c996b4d3c37a9397090a1aa46774bc98a9e2f2465a8ae69793153c5e48d5318e30cbc58c4bc9979231c2674c32f153531c62a78c710bc6060c1d58e1c995b153c3f04c719aa230560e18c0c958b0cbc5624bdd9a422bd25e4c5e303065e8a5dac54f039d1d563aa830a9613167c533c0972e5d292640d896c935b162ca89454f838e153a4cec509070662ac89b94a490bb1b94a62476791ce1b9c4d6454f839a07042a78a83195a153c5418b33176221746c094431769153e0e0854f162e1d9c5848a488a9f07045ee921b1156488c8b987670fa6153c67b923519d1153e5ee885d0ece1f4c2a78a67065251222a7c3cf0fa60e642a781cb0bc20a54919924d25b650dc0c6871d17920f3c14a8cbb256e49349198c71243622bc43d858d0e9664a419887630d0e26725e4c84b05060bb44248140933b0f3c9c5899d182a2f2404c95dd047931c690d88ab22e616346158cf502964e1419880cf18e213d40fe91d497bb309c0c087670fa64d823b3c1c10ece2f7454d81811a322b5ca4d928c9a332f743b38d6d10b933de615932f19ed33d61898d789977171c2e4836697bb2f743ec4c29a422206cc9385ad29692f7642e876717ba30a490d88ab22e6346467a4c2990ba153c3b38bdd03960c7c90d88b1119216346148bee97bb0ca490d88b1119216342a781cb28d6) (q (ReplayFast.packedGroup 6 0x2b4405e8b1f247224d2589c8a9116e21acc808aec95a32c4c05e8ad1302d2c160628b0496270e24385858b0bae22a4a0288ad107e0c6cba18add074e0e2405e83eb0fc20e6c002823f287e2c4cb0e856f274a03b47124b13a8f22b4c582c6c904cd2b4645488b710d60c6cc808acc957f1edccb04925915222ac911874b076e2494942832315864b6c5894941a9321a5a49ed31d157524d61918ac68e1702f4c0b438dae8e02f61978389126a4c6405e437580e62c8205ec70b071a0e2449a8375039207442ee818103421f4476d893d12822bb40b6832d2c4e20b4980886310ca033c2ad855d02a2054c06080bd018a206c43d93110fce308c92287fb00e62c84582912f2ed22c52385c38d0fa20c8c1c681c906361c2c1cd8add052a24d41c681c907120c8c385837503a217742c28181076a57a40b697692c4e4c046118863162a033c05d9143225e49448c792e095372b442088ad2926b24d43a583b726be479c0b644038a02100a4cbc87b1119100e3468402926b072449a87d1071924d60e1893492770c6cc364939865a2f3a49ac32f15411c2e3e88aca871b5dcc0e4870b071a24ec4cb81810bba2afc1da8a9b0eb20cbc5758939126a305498e832d2ed220b4b13886310ca2ad458981490ab615740a88153019e034440d887b2622491409287e30ff201cc5908b03013244b46ca859b26812c862c2868d273a116249dc1c9132e06041c6870b0bba0c8c54d8abf065e0f6c2c2893b15920a541da929f0d4e05240d2882d104e0dbc8a195dd25c12afe1978b2095370e34b9f4997871a070cb1d490ba7c211d21c6c90b0e160e341da83ef10c64844363899692170724385890b065e070c54897831f9223ca485d749071a1c2c19785dd06462afc0e497350dba1c842c281c3151a242c54b965d0bb223c44778a951136232428f8535065a2a6c2078a8b0d0e5282485c51d0bce070c14a890b121a0f6c3ac8787065a2a2c94f82031b4e493495b8161196a2c3cad081fd26b6456cb7b927f18e2538c07681e919dd2afe19781c903860c6c547493f890e4fa23dec61308e9024ea19851901266682385c37503a112762ca84092c1e1e9ccd844038dc61c2c461888b2446667a1bac1c9065e127420183752fc604641c487bc86eb12740e187d106ea308c5508181076a53121bac49d0806070c3e88aa1030224f44a0893f2fc6046439b937924a62c142c7868d06362b7455f8edb15da0dd4c099657105a218443188650aba05440a98857103621ec0ca92d50ec60284060834325e265e255fc77d2fc604f439b85950bca149c2fd93e72c5e44640c7918b0eb6111cb664403865e127455f81c30fa20c8c5468acb03021d2c1968aa301322b2c1dc935f080623fc56191ef2ee244a255fc32f06462afc6908ac10a0e12743e892d91595348624e81c30fa20c8c19796312cb60604b2c8d2124d559663a5890f26f21e04af6840315851fae1d687eaa9e73fb4a79559387fe22eaa31c39b28c5485615a95929adf1e1c6b7478989364852144c789051150761709682948b177452242d3805e0b4a5c5c54f17154b8ea0e96c29fef0f6c7fb4397872e4b8ab2ac575307d590e1cb98d6938b1e1c4e255938426564a10bc06f042d038e28a80e2abf74e5c1b2c36526b957be8ca847a85d347641749252a98b0e24af444a38d96128aa44c1fd060d4a7614a830703fa07ec8c5938ea4631e24bcb4915a0e6245276dcaed075a2a8270bc5e50b2a17ec29394fb22621de4baa818d02c24e043ad8eda95330c6c1918bd0893b072424e44598d1a163c22c4937a216131a408cf872dcd12761f587db038612741978c15126e20445858a9f15d606041d695e8902312741978c15126e2a6424e8c1515c6204454849378386127421c8e17065e24dc54f8c1515d6060418d83ad15b61d641918ac92c425da4b138b13019e6454a1287c505325dea70bc49d065e0e3470b92311cba57ec54a52318a3a17942ca8a9115c2060420d976901c62b9270bc68d0b1e53141c685e30b2a149c54881812ed2645c1da83ef15ca157443188651036385c43d95a129121d8a54cd231253912761f5849d0fb5154697d8f6c893b0c6c0e18551093a2a64b9e849d03860e341978a8f10222b4a54cc78708725cf41c6832f151e24540c095ed2ed22b5224ec1c30c264a7c0a4849d03020ed41c4882c893b57bc94f81670af20f6c8398787052a1d64bbd97352c761b742f28595065e243454b849d09fa2a64a12935b25820c22af7c3db20e610e4af74551ac861544b2a832f06462b22b2ac38d065e0c8c4088ac08aa3590cb2a85950bca54244f787872bda060419785512ed22c4ab2ac38d0b2a1794a8489ef0f0e57b40c0832f06465da45615643838658c2b1dc32f153d58c619783231519108639c84212c2158be3c085270bf61cdc1cd92b52c532344b0856218e725d52a44c71d29110a060678280ac2b3e1c34b466b827a19aab03c51923b260cc97e5603961e041ab00c133022d57fe08c97e2abfb206c90881992fc21e5a251c5e3018a128cbc255fb871a0eb49189764abef5684222918aabdf1e1caf683db0a3a179494f81670d4e32d614a973507b649340fe8cb4abdb14742f2852709065684b89818d161e5e7c8c5449d8d8a0e342f18709093a2312408c3b50bc620441f785ad10c6) (ReplayFast.packedGroup 6 0x22662d288f690cf0f340a5818111ee16943a5912290cb4084134904490232c7c1e6908c871b149c2fd844b07191f9e9aa81d08eef001c0e48afa8e1702a4c7b434d869a0d4418546df83922b3a338c1c117bd13a626b87da89ab1c843ce438d8d1a204488943898b1e1a3415b8762870f1d6c6fe43758ade15b4b8a4321a27e5a420b6c60109d1030638e873713ca0742003c32f0642001a05ec4830a22535cb014007800e22cc0608007115222c446488ad228622ac911892f0e1602f41f583751322263cc8d831b180a2f940ae875902da0e9c70891e5061e1b7414b867f26422fe42cf83870406587cb9692b3004a074408c82e305b64aa4b428e1517fa1dec28189db2c962fea1c3c32d17810dd61ba83b706ea5f74003437586ea05b41d3838701821c2c00388a9115a484440d892f02ba4a8414a9073249a26acb5b81fb2566462c96d8c3107125d4c97c92d4870f05b41d883750182569c00388a911622324456883f125e1c2ca10838d07120e1c5f58b050a1209c4b254387812a0e6c3c3898913160e9cb2385ef09aa07a41c38e25130200940ad8671212e4c843e48be90b3e146ccd09159010d19c61d3827b04ee3dbcab09020870f0254b23822f131203b4082838726422fa42cf99a108f615ac4c044d5812a4b5c1cd89891316135411a823d2dca19ec7b7911904f655747e691d7212d1356076810501f20e1c9908be9225e2fb42818ffd1e7a0984a8043878dba1b9cc378bec86eb001c45488ab2446646c060892f0e160dd4950893886eb24bc81440c1800e47c400388a9116e21ac19180c1125e0e1c98e8bd282db001c45488b710d605b2060c0c1064347c400342a38b3250ba060c323125e0e3406083212e6a1b743ac83db130a260c385815d000e22a445888c9115a206c9908bd706ea5cb48f2830f02320a8c0fe8389032a02ec0628bd90bde146c88c841c86eb0c8c497832d17790c864978323000e22a4455922332362f8a060c389000e175c45a892f153102fec7b85cc800f02f455f8389071a0dd405f86710dbe082c385877703a213540c083b501820464b9683210efa05743ac8095000e4f84b1e8181018217743bd85ff125e0fbcb13882d2602218c43280d301a2156c2ae80bb103621ec98887e70bde65f44f947e7824a047410580bd0fce5e146ae47e78b0a1a34590889914c2293c52691a08643060405e83b50182049408e97450bba272c4e38c91195664041909627105a219405080d30ab6157443d93110fce2c843fd8a6081831774bc44007ae8a0ed42ee858503020be405e976907de589c41693011a46296c52c8d6110c2034c068815101821a341208857000e305419f861d321913563bb81d12e8a17742c2815d0eb258f404a8181017a135495083db23ca5da41da82a3196e0fbc416930110c621942ad80bb10364c440cc81192e5a4f8465589f30d1a2264657477782ba1d64b1e80bd11ea1664940942f023204e44f883b50646324498e886310364b54aec46df83021c2c0ae80bd10ce07442ee97450dbe4a7c1da832d136631544da931d0642589c416886310ca0284069855b0aba054440d887b2622066408c812521ee1f8c3bb8c6890cf02f494083230dbf0cb461d46718e160e341ba80bf0ce2082c05e8a6d14d606041da882d07de589c2ad855d02a2054c431886501a2206c43d93110dbe35fc2ee930103320464092972d0fc635943bbc7f914c22c8236fc52f06465cea338c0bd065a31d205fc375071a24bc05e80bf185d10de3738cbd086a14044618857111653fcb3940bf817a24bc385877702ba0c8c5ef929f18020eac0c19281184e17742c2877d012a26944d089a3133e6404980886310ca219c05d881b262223240cc8119023a0494b9693e1182e1a3465e8c2513e6307c44c80bf2df2176433884370dbe59ba4f9c5ef0a224d14c3d936e93e3166429395e50bda1d642ff83db2e6a567c101867d127f452437a4777817a24bc1968bca86eb0e3465a870b0eee4a0449f820b017a0ed40c0831b13e227cc67985dd158a20b41f79627033205242ad855d02a2054c43280d10232049443d931121ee1f8c67187f906e932d649780bd06362fc2611c55d24093056430886522e621eca0981a4962701f406f89ec95a306240dc4ac38ec2424a553c7611e8d24fe05e9738927b002c49f492f83761c2a3bbc0bd125d090e3bb8243068924be191831b1901245692b919c8e1702f41f581cf122a1d2c05e870b076e0e244978925a7822ba2385c9150e9602f40c5870b07b24afc06f8389124a2c441db92a28e1724541db892f0e1524565688389017a0fac48a8ac31626386c36e8e1f03ee24f406780df115222c446488b710d622b440d88ab1116210c2eb8389320209fc572850309ba1c242d5994e927b2b4448a80bd07122b0c58983eb1c3622a445b886b1c3e0e34191893d02ca1d642eb858b280a0e9c1858299115a206c19681b902fe066cbc280bb075605940dc85c90b8a16e433f97ed0c0224745538ae3040644649b088e3191a660c213851128812b0e1f58b1f15d20f7c70d83ab048254ac3f0904720b60a147e187ab126b41ac3b09070922b2b4417c80bd07d60f6495f80e501da03bc06780df126a22a44558843064624543ef97352472387c8bb86dd158607dc70e850304fe3ca412d90ac926b)))) (q (q (ReplayFast.packedGroup 6 0x3ebeb5286d29ab74384762845321b529266ad8a489f373a9c1298e96945f001c5174f91881610348b24f678d5e3d9c4524f7b800e352a7b3c78126b93cfe00191251b5d3ce67ff8f3f04a6418279acff920b6094c79c420f841e408276dc22505753b0e849821f1d6138567f18eb1043a424a6fec67f319137562bd98569b2b106c8b74d7f863e2b1a6bdd05f2a923cf26b8c2fd242a5f3a6b4c5b93339083e1078fe29acb015cc6e4cfba87e1bdc8ea939f19f535860f781ed0c46523a3f9c5b70fe535762db93c89a4716e49f949b58d9626d2690c1710711347e7538ec904b63a12358c6b10de533ee33e84ee99df33ec86e84551d8532be6778cae99f7113c2288ec6984f309c8734cef99de3d9c1348f6a99df09d4137901e99c73a5c76482551d4d32e665a8ff3056a3e4265ac2b305963eba657cf7b205e09ac82d4c1f983e438a63ac56732ad31567c08ee704c23d8a618c2611e71309e7ff825520c130968718ffd04c23cf260fd05f04aa3ff260bc6b527a9083e1078eb0982b19d48ea4bfd8026002c04e4bed93162e3a5f4c65b11a92f66300996c9797057c0dc4bc78cea4cd238cc3610e320ab2590d13f06192c7e023804f09992b167328e510a663752094c1710251200e35488a526ba1e043c390050da5031e01480a131be200c0634abf88ce467254cc6611ae929b632f93d294d75ebc6034a6184822dd2527ca4f16ea0eec5b24a5b87560edc5c14a4f87560ec45b149978dca265a524d4a31ac2141c6b44a3d8dca1b9c6bd49f199f634ba4e6cb7514f65a4c5c849cb863e33424cfc18529e1265e3738bae93171c845c5492f98121b1460848f991f2351c1d68d1e91f30ee41e28cfe916b1b1c3648ba4911b1b1c3648d7085cf0b9c17298288eef45f426284cb009210bc31191c48ce3189431986d28bc3001c2f085e31a8917de7c68bc71f3116be0038af115be070c549968f149223e2201c5e70bee323493f847f15e616bc47f93ba833b1c8457a403d89d226940ce816b000e1ddc2018cc1193e00f43388cb9028604844978fa08ce31e9c3d087ad000e327c3388a4f000e327c33896d50f5a2234735892f133e165c655970b0d1a4322446c6712daa149c3d087ad0d9a24bca5895bb26b919c63d387a10f5a5a9478d936524aa4bec2b1859719561a3449794b1219253a4293898a807b1d2c0b5803d1972050c0908fb90d9232bc2f786710e3a22d2338c007193e662c338403d800e327c3a5816b0bda00f43c28997116a05ac9318045317a1e140038c9f0a7e52ac2a1888d13e232ac14180fd01ea4cca4cbc9cb125f0a0cb4a403d8bda164c4978997195e1b247dc803d26ca49542cb8cab32e61a34873403d9cc217b4293879f305600f40b88ec8932f164c49785ed0e964764655888d116b449c45a488d8d1a032c2f685270e96164c4e489cd0e3a1e7c3b1887b111a32dc288957b0aa2489c5878c91030e5a4c5ef492f800e327c4978a5b195d24be2f6874b23b232ac346892f25f64d9498a871d147a32da201c0070fae328c20181190386219c5ea4403800e1f5c20187a10f4e46e464e81211f7a265c07c8fa0932f04842f480071dde031464c86cd1f4204846ea89971f36094c7c8992d0ec23eda4cbc5fb26b9100e00387d719461d2c4de89bf0bd217ec2018c9d0bba04846ea8fb90d92326428e8fb50e061bfc4dc8fb71f761c7433a93130f6a4c5c8a986592629100e00387d719461d2c2c989bd137e17a42fd859523721c743cf84032a6a070c8ec8bd5192e052cb86868d2bda1d8c4cb8c9a88071f5c00384031932296e06286c91e81100e3eb85e90a3a49fc97e8c9b0806325a52cd1270f6a63547e64a4fa8a6011426084b1317a44cccd84a4d827e62f4b5d49f1ab363f34c2a89c7282d272e881955d3136271e3c098d4936b03147a049b38992131c2e49450934b0674003877707fe328c64f83ff000e1d2c0e18925a6c62f5246cd7bf28a11dde194819c871b0c7c66b419d871a06743bb81c7158d1dde1c681c70eed2046a99914f03d91dde408819d0eee1d2c4924811871a071c46c819d071a26940e08a9d079e0e64b4a8283102126960e3911e93171b349ae49398f4e514a46cc19d0fb122d69e08c9090b7166497d998d082d154628884832f92489a24ec3cd2bae3e121c6c7df033b07340ce43898d8e1b24585419d8eee262c3ed818107120e340e881c9000e2af40ce8af0871b07242a885950a4e17a40c085fb000e2af457886c90bc203140cd88192be62b7c3c09535071a3d043d397bf0daa1f940c69130871b16542f487ab0f5e53ec7ae8f0305823cd21c4c38903a207240c080072a422af21c4c7db000e072455e8939116a032c064838915be1e041c643898e96001c1e295f310b6235c40c83892c0e2bba1c6c595000e0724490849d0a4e17a42fd95ed15e61b8c3a88acf126244fc1c68aef25a25d749a5938e871b1654280838c916b0724490851d093a4bf4577858f0d1a236456f87812bda22d249cc0070392248424e8491073e1e8c3d595ed1271067e088819e93471b1c3648d44931707244c549a1a0063d0c1299064933f5574a5897bf2335262e003898983862a4a4c2c5270922568449cd563116b100c57947778eee22d458f492faaba4e8caea48b5800e071c6ac4777839a1dda459d1df2711) (q (ReplayFast.packedGroup 6 0x2084972980486132be43ce89211246056470b419d82921f440c083ff03920e9403785fb06de204c3c380ff01d20404308860f01e63e440ce859302962ccc0e8852708ba178436b82e724863bd408c81dd06a60c2452091b906aa1cc4a1296fa88bb0ffc3078611074a4624293810101d23e4407987870fa2060403785fb06de0ba4b1089b3081e11743b48a331a7657b4346927e8ed31b1c606445dac42164c3c385fb10fe0c7c8b289e1199e57b4346845d0a02334a0cec3ff030206842fc836f15f21b1c4c283ff15f21b1c49083a5020203a47c8860f00de17ec1b78491033a3034af6917710fe2bcc2c7868d2f6506762488af90d8e178c48f80f3020201bc0ce81d10f2e148c2c288e711e223b48fa889b10f6049429a840f2aaa170423f84831366202457986410ed21dac40a861f0d121d343b148158a024ab2409c1490fa230aa2d7c33118a50b9618f8cc2829306041ff81a103920e9403785fb0c060dbc3ed803d0f5e1e8c3d8839b32fa03fc08080f30292164c0a58b3303a25f8c08c82e502e63bd4409881522fa45cc40d8c8d297e5e1447c4149874a0ffc0798611020203fc3ed860306de00f41cd87b10f5e068403785fb15f62b7c95485af2be64b1c3be84910996132443e81490ab617048be8485081e116477a91771bbd30362f195fc9667161cc6281212481100e9ac91bb11ce02eca0a922b0805288ebdd8cc292cf001c4b448ef9446001c4b34899981a001c5994881980e001c596455786523262201c76d0a46176c39090292836513c47843a5a1060e941ff840316a60ca40e48a7a8807155c84183a507fe100c3e88b8f11022e1c362895d12c217ec1b781c914f61b5c198831f16822d9494f83db052a15a42b7857902ce49340fe86130c1e226491888ef08f665a434a918b270123be5c2961522c52266362905f13165e4c3cb8b8511e211d444d840f2e51155e1ff9083074a100c3e8855691030ffc84183a508061f445c7836f0a3a072453d83290b260c7c5a98b6503862cac30885570f0e0a54b9a83db248a4adc36e905f13161b1c2ed879711e223bc44d88c90a6a1c1c207868d1101155e5c791ef16e9128e46187068807420c1ff83a50fb6072453d832916a60e6c97c43a5a106180c1b783ff0806070c1d287d1007a0e6c44c860306de00f41cd855706de048425148999826219e9048bf68aaf0744bf181190947219c68483c1113264921d2c1c30c1e184420183ff21060dbc2ab8c2b1a520e946088d450302268c06297851032207c8b98cf6874b34a43c385fb06de0e94980831f09aa128c5f381d102fe0a541ed85272bf50e960c083a5094717841b786d7134613540e884a305ce288c512831f19a25cd41ed924d24621b7433f929d0332066c08c817106123a7c31f82530d6a3aba94ec81f10462324479978e9a5317ec1b7843923be34a46088181063e336494f8579253a209c40d98c503a258843359164a53b4e2418997b8a3bf10e43c3816b06de4c048cc95091c2f57b4b8e973507b6385a8ccc1d1218a662a694c5fb06de34a44c98331063e13545e18be703a20f6c91885272c4219ac94e4d298f0e17ec1b784d503a258843358d2922cb149c1ed923120e64a743534d2985d20c7c4f08ccf2bda1a34bb78cd298570ffc1d1455787fe1f6a201c1c307fe420c20187d10c260e8c0e48a9303022be41b783a50d8e155c4c2d1df15e2067469499268aaf1b1c3c3892312420dbc248855722ee57b434691988aaf178c0c08923124207440ce858526be1e5c14a83db2e6a4a7c47388f1256e0c1c0a4816102ce45cc44d867f03462c3c29a80cf081e456c615440387fe420c301836f0fb600f43d587af0f460e6c30981c915262bec56f81810b5e1dcc96395f30aae20648b280bb1a46100c4c29354a2cb45940cd53a3a89a29129cecca126c30ca457c5165832a17748b2535f8bc613542c28721159e1e5c3a788f111da226c43d85350b061d8c207967715dd220623a8b8480e31a444408070a6ab17740e853358c46539a98cc6e533654aa69548ade91b3149c46c530186522f523ced0c503a21e749068abc9aaf355c5af52f9939a4b660e18b2aa5532a4c9b68acea547070c608527faede3532190d685064149aeb0292a6a48b17942ca852712ba2584174866b0aa248165c28b8923e31a34bb751ef8f1e0cd41d151e786a6459a8efc36f15262bc40c084a2a3335dbc579517795e20ba45775167a87e17328b2d5ff03a1449690c8b74a1070fac00390830f1e1f6c0e181c9224a604270bd6b31c2d44960e4878f000e0dbc197831b14e229dc8b2929f029244928b2c3eb0745454e28c975aa25b001c8965149800e5fe22efc00714fe29e42ef8a7ca263001cc06512d863629da894c2db061544961da91238d8e623c41685a72e09177e34685070bbd0d561aa95c8a23f121c89f50838392420a86ec36f2631420e86e911f07361f441b7832f000e2a2453c83af875e420a88fc32f000e444e1918a74a1bb001c86dc32f150d267e0a5899ea0e35c64c6648a19142459a82fc1d1171540a62ed9706a03f052c2c693849fff19549ec867530b60f8a6adc0b301c133be6778d5a9ffb1aa48cc4fc9ab76505a7dec6af0cc251ca7dbc1351d9d3ed67b582531ec53e6e7cd8e84945f498c2a54973945e25ca1c6c38d15ed) (ReplayFast.packedGroup 6 0x333c285916ca0770dbc45f839d223e4a04248812b221e22ac8b981830bae22b440d819b03321ddc2f7839b032a456c2ff877b32fa02ec45888c9115e4c443be815d0eb258f44889843207645b41d387c122ef1b74990516d8d1a16042eb916ca07740ec69a49118bde5de44f9844322311dde0c185d706de22fc88f9281092204ac88788ad1036066c05d85ef032a0e743bb8c0b0f5e5de23bbc5030306175c1b788bf25021244095910f115a206c0cc8119116223240ca839d0736090437389110eee5f64343859f012e146c5e1847b0af25caa8b6d41f2abe157422b853331cd447e0ca88bf073a294e0a481ce832b06ec0ca42db82921f7a0cac8bf073a0e6c88f8adf243622c446488ad1036294c684814905b6065467e42db863e4c8466186dd1c35065645f839d073606540e88ecf05b60c7c9e68cc2832b22fc1ce839b140a280c0a4836f02420c7c0ca8cc3017603143be8e1f1c3633fc33f8e1d0f62146c20e511fa23e060c2eb836f117e0e741cd8a531366486c456881b033204644b6898b0bda1cdc9b2840f115e142c98891e327ed447e0c185d706de22fc1ce839b14a626cc90d88ad1036066408c896d131617b439b92550aca4d942048ecf1162232469e8a1f1a66109c65698431a6a1b9cbec8c5b223e0c7c667511f8ad2159c1ef82032d6e0a5c4d249b38306175c57d8241115222ac45688b11116206c464896d03362bc405d85ef13662bbc8b2984515e61af4bbc49b393662484491851b27362bcc37395010d7a132c69184c908fe45f4243841f09ba41f40af80cf0f9a06e2529c8bf073a0e6c1b7911f243622ac45688b12446206c46486e527524c842d692d522da294c08c8ecf03a111362918121148a227c2268172a2db482467e45dbaa26176a3bbcc070d1a142cc2289110d7a1b246058c090a22120c2f78777268a1314cc49078a2cb1b9c990515b829222fc1ce87dea273120c288977929ae2c3a896cacf063a2aa288fcadf276629ea518c977000e28c2889ccd7000e2dba609cb39000e304a86ec4bf2361420e3748b2a95cf1c8457340a58782029270bc08b27592b46b168ad1048d27361b789cc9bbf62844544d4db142443a694ca872d262cda4e6c74b07864aec2d39224920f44e4ba845db95e2273457745538b4e169452e40a583061db42f985533162241c45588ad021245cc42b85db024a0474a0f8345323a0294c86815325e133dec2786e71a9530467d490a70a6642e2599c6c716661e5c903812a981b0f1c5b24b1181aa2c42483c5d5120d1a9e1ed86a696671b1c062850927852906a2595532bb526ce285850313662bba4e6c6070a0626ce93d8af29223140c3738910934b238c06b8024931726140954989a9c608f24c2c18314a5247e3638706920f6224a6f48f9a4a629f2403d32f17ed176e29185db100d23a636580c50bc6181c456885f24224fe4a5a48bf87fe22ce0a487e09137061445f942890ff4a2c566487d8d1e2a2a433d86b2ec12086a148d1c902b0c7c5f9479d8bd61e72409c31f17c9202635487c08f3b109439c924b0a9a0b6cb5b476b8b2e51823b4c5eb2efd1d9e8f1817124e6639a2f0cc79063e2af22efcd0127b6334a048c15d026e02440be445d830222ca1f9d2bf245104a60158128874b17e40aa874f22da4f6a1d1cbad000e35321aacc11000e2cda173c745277e50f20a4d08302920ffc96c82e703920ffc301836f06aa26943e8939c86ab070c1aa87d107fe0524609839b10cd0e8628e84c886ab052417383ff25450b9e0a483ff05ce4b62184c31f16c90b9e1ff814903920b9c0e1930113110b9e1ff878f0fb605242fd836f06120b9c1aa87870dae1b1c0ce81d10b2a1794a9a81c30d8e0ffc1d28c09018a03fc796435585ce0c241ff8149074a0dbc0e1878f125e2fdc604819d31c60744478882126620464520809906622f0a1a1c4fd0bc61db40c187668613178c1ff878f0fb605241b7843905ce0c243c381c313261b1c0ce81d105d257b44408c0b0d1a10d4280831f11d25db45f3430987fe1e3c1d142e787fe05240e48988833b1c84935414982920cbc0a480070392444c0e4819d0fa205241d2800701d203fc079860f150e17ec17386c7061229fc36b96611e5a141c24b84fd14fa429c5408099272a45fca1f8ef48613001c3c38909120e44b41ed8295065a29cc0458081253e369c97342e7839206743e88149074a001c0748a8706de29e43b683ad030a0cb418d8a7314ee0264ca897690bbe21845408857322a456c1a183f3294906760a4832f0292001c0e490dd151105260e483ff029229ec0ce83ff02920c243e88b8f039229ec1d285fb01fe183c07983550f0e0e845c386d708ba149c17391e71de911765c59793170a02641988b4087430ffc0a483090fa22e3c1aa86c70f0e183c0e48a7b12c225741d2836f074257b417492048743164c4b0895d13162e2c18f87970bb62d94478889b0a6a0cc42078b41253e5554045911e86ab0ffc18487d107450c260e483ff029229ec3ed89cd073606761948b52829307241ff83a500de0dbc0c081490fa206741d083090b2646640a583550bc2490c08c8a41013224b21aac36f074a0ffc0e481a102921f440ce83a1061246642f2859523bd0c260c08af9157a178c3ce85950bca46241848af1064e597c55488f10132))) (q (q (ReplayFast.packedGroup 6 0x20b60489366903f0244abb48078a9e22623f8d28127a11fb604892b48f3b02449194777812264aa3bac0911c011b8604887ec836f02440db42f581220bd2178c09105e10bde04882f685df024417742ed81220bb21cfc091073d194e2608a6c868302441a045df81223fd22d8c0912cf5154e2d884fa8a1b024474644fb8122571a1f3c09107cd116ec6193e4886f0244961441d881657da209c50d17910fbe2f295ae876702049ab43af803646b21d2c00714390e7604892de873702444ef438d8122276a1a2c0912b650cfe04892e0861314b46b642e981223622173c51b191d0a4645f9454850322fcae942679b9e474a0f2c5d309f5069e8f993de81871c7439b80c2832b486c4578817262222b48a188ab0b1a17cc285868d08b611320a9c331189d054618f833118a1030e4f2854e8123024445f8149032a069c5d1839b16fe25d44b8839d171a0dbc15786c903ca2cd40c283ad076620b4b2b981302a2054c430886310ae20fc52e824101a21dd4133833f0522030c97841e5837607920fbc3ad302507960488149032a2a1445f839d02920654048832f1719069e45f8091029206541b7839d171a0e6c5bf83af177209041d581a703762cd40c297690766589c5d58b6f019e44bc5cc868d03ed069e45f8091029206541b7839d171a0e6c5bf95a7150a0a040a4836f171a2dfc1d78bb904820eac0d383192225069e3bd85ef07be079407681a68503267c59a42438bde45f4452834483cb1dec2f783df02ca069c3d781b9020a03e4691409183ca090c2cf8149117e0e740ca92810736001c68281bb181e0a046a1896d103245cc44593db19ae024453398388503065445f839d0292001c0f282430376303c1cd8d05030609041e08281309a1b7467b4281819e03548978d4a8487052445f839d032a001c0f282431a721a349408d510b0a148c1cd8d0506de09041848d430376303c1e082e71a96120c28881f719ae4f6c1d2882b086621149b784ef0dba0a02173c0d505cd07de45f877d02920e740ca897314620e6c24185111222535cae08b0f03ee04c404a93e101ca13ba0f2c8bf073a001c1cd8195029234141208af7030625cc518836f04860c246a181cf03ca0ba428d8d51318a207444b8a45081e17bc00381490f5e131426485c9090e032c072831f17960f7c66b41e5917e05240ca839d000e0dbc1cd8d0504820c246a185ef04861dec2ff87af03ca45f41a2c249048e570405a84cd0c46002ca0b842e83cb052445f839d032a001c69c82430d1a1ebc0e7836f0736341412083091a8617bc4b98a3103ee07941a28007020a03e407693451a4613242658d4b084e121c21b83a717950d160a488bf073a065469c868d209a0e341ef8165070e1e7434b41e5917e0e74003839b032a052468282410486000c3d781cf06de0c246a185ef0bfe25cc51885a103ca1d641ef81651c3e0c2c748829722710c264b68b051082207a121c149117e0e740ca839b000e34149048d5883ef0a1434f904c83cb001c45f839d02920e340cac8bf04864a040ca800707360dbc0fb8b7d0b161744887940511620e9c464832d06362cfc5b1815d03ca1dec3ac87c122521b74b95932116ed079645f839b032a0dbc0f241f7861206541b783ef032a218443488572492162c0fb43098756065213fc59f0121090e45f819507360dbc13f931d1c16090a13fc00704fb0cbc53c42438b164c74434924903ef154c30441e5800e296c1f7886110ae162cbf894050aa62e0a0d3ce291896411a0cac8bf032a069c9408b8b0ba216041cd839d16ea0dbc157915b0c1222ac45691731086215c13f8b2b27b62d940ae875916ea4f6c5b2818512b6257c53083c1287a090c19f8345034a033c06a80d101a60a1c3ba815117120c3414881f7109a213c13e87f10dba1b84b7d88bd170a1b0c392868b08260794329427f8376069e0ca88bf073a069c5c38a7b0736052413f8b912106174c2c688bf073a06542848607116223243648309117e0e741cd81491c3654ac36e87ab0f5e2984b28870484ff174c53d858d0a12181c45592232249069e0ca88bf073a052484188bf073a06540d385ef14f60e6c0a4841d05d22e14499831f06622d945a0877d02ca0f7c70f8e1b070e07dc13f441d917e0e740ca8a7b061222fc1ce8195034e2e2c88785ef073605243be8e1f1c3607dc33f827f8dba54ac3d788b1119222ac421895d12c2298413f9321019e2e1428d912f083a2e2407c85032095069e45f839d032a2e441cd89cd16e906560ca85d7117e0e741cd836f034e2fdc0c085df29a233fa2efc195117e0e741cd8bf70302175c1b7911f2502340c88788ab115a45cc40d819b033202ec08c85df1a121ddc4038cc28eef22fc1cd839d2502340c88788b111922814501877d02ba244487b8d0122ca33f22efc8bf073a0e6c0ca8bf7223e4a046a68d02834f0dbc45f839d032a060c88f9281034e177c2eb81d1221e22ac45688af22e6206c98893db12da0664668811902ba43dcc128d33078245b22efcc0911321424a9641a7917e447c94084910256443c45591730eee060c2eb836f115a206c0cc8119032a0e6c1ce903b0b3e025cb989325034e033c06a912f0bbd40ee1b788bf073a447c94084910256443c45591730306175c456881b03321ddc9ed88af262206541cd903b264a) (ReplayFast.packedGroup 6 0x3864a378aba931f03045e98d27180519a60e3810b0fa619a408f854f055e263c5078a1315d62646444843a931f06041ca854f17b62bac5738b328cd3153c08f80c102162a4409088870fa6300a08fc1c70cd2042c2a787d3023e180c4d89115159126360608a9f18fe2f82334c1c71396042c3e986688e4b205454f46698a9e0304c5989b1153d042e2a7810b0cd21c946a6914519291c96334810b0a9e0abc3928a171436263c225898d0877443c4578817115a450c40d88ab22e606042c0812113ca052c9c49965148a0c7c198843a931f153c68a8889131b071c576488993ca1d7c0ca47e39a9a153a21dc71f02e60534050843b31bd1c1637182630e0910ee01a87f9108e1f8c147843a8e4b153c6a6866982160304602866917a60ca40e38a908cd3153c0e3874b01822a44887812113ca66440ca88ab115a1c7438f87251806488c40d9143063e29145f286e50182175c9d485ad0eca1dc40cb8035018a26444c6898f17f6187c334838c8217153c44481c7030616042eb85f3137e443c98688ab115a22bc08f87b9159627544ec91731036450c40b94070a4a0cc4460853725de052c9c483370ebe00d40b9844d0216053405091a131bd26fe2eb967d137d22260e38889139702441bf89ca93bf1e84ca549cb878222ea444c1830a9e03044e588891541272e905854e937f030408f8be29363060c444c37f17b502162cc8889256602124d2c13713bd049e093937c931718bc31a86f31fd926162848503144e63fc69f40c183760302359c1df03b20bba2f0c6050a161a44bf244df8d3e167cc1e44dd8dfa42ba172c31f243631dc6418e5d130a320a0f2d11d055507861988c34828f45142a7411f824e175c0a395e28183070406088630382030451181590c0205941ef8759278a07840c592bf01be666c08f9741282e1acc1c386f4823f18040608a2302b207042f093c50dba07840c592bf019e037c0f2921b115a450c08f967903a107960038af31152079445588ad15e2222c8a192d315ea149c2f585cd08fe13720f0c5e1065203045118159278a1b743ac81650bc207042eb800715be060c1bd858b1316078445688b1228623249698af505ca2bccb48932115dd0b960e080070bc2162c2eb8a2303c222b48a192d315ea17b445888c9115e4c4440d88ab111603040ac93c50dba0f7c0b287592fda180428182e50372066c05d84df15e228fc943984b15dd137e491975d15de10d4346913a85cb248c36e81652fda033c172999b09be2bc49da843515dd262e0e080070bc252ec57c45e18182070400385e1018207040038abd144605649e286dd13164afc06780df1936079464c80e501b603bc0b283dd0316486c45888c9115e4c44455888b0b1a26f44df860313621f8426e82a10bde11fc4d2934d1395262e0e08007018217840e0800701822af490d88b11192288c0ac816507be4f1436e898b1936037c0dc85c924b24c8464b498b818207040038c87018207040038abd243622b440d898b12da32624c5c6030382030451181590fc24f1436e875907be05940038abd243622c446488af262222ac445858d137a26fc2f7898b13964ed4bae999b0371272e281971b192e1c1421a84d90d7a115c23f840f23f1262e248921b115a206c1bf898a936704042394985892222bc98888ad103631dc63d838313164cb499885eb23c5257e281850b15fd20d62848503160d06ae2eb86030a9e526c4af81aa8bb717bc656856b244d16be37283c913d2431a24fc0072afd0dd60038cfd070634ea172c0cf01be533457941e18c0a176a060ca5b01821e04a1d818b0382024430085d714460014a1f941703a2443c456881b10be0784b0e82e506ea142436480c5094216accb24375800e272a172c00715e2142436480c5093e52542088af324b22bba0f0c3dd06e9030652d8a230ef616bc10581c11366486c456881b107e030452e82e506fe0782172c00705c9078604885d703062614120819b0332074405d87ed0d7a2294132904520ce0784c8580ed01fe04147ed88351ed63a9c28587ff31bd297652d89b30182486c45888c9115a206c511877b0b5e001c0e0860302ca1d6470d8e1f2c7a1b74a9581fd14c20dfc52e4a61940a02441c68a670a1233fa52ec0910bae060c4c282410332074482281190e6e088417b49b394461edc52d800703822b7c1bf89b294470704c0349db800e0e5452e45af8b5e296c0e089db28760c7c00383311885276e52d85af2876070453645af93b6296c00381c10b5e0dfc51145af94da0a1400386030fbe1dec2d7921b115a206c530896d13162c1645287ec94db001c8964a67ac961c249678cfe93b707044ed83df300d276e0e08285000e02444ed8a6706fe16ba533c09103820a144ed8a5b000e180c3ef8e1b2a5616bc530c091243622b440d85d7030625b44c5819b03321cdc05d8119296245fc9b249db800e276c56f4a5d86fe341a4edc37f048241144ed952b212d296e0e097408eab0a643aa4a1da2fe3eaa4efc1e905ed0a1e14382f093b72734b169044939b42344cfc27b1edd25d618f8cca82a70c7c0a9497182e23ac2433c5d510cd257e297948a8de30244378495b81223c4a488c0912ecd226604895dc90d33e44a7a4863ae865c72162c2c5196921860b39814908b052470e484381224bb2420c09124f9)) (q (ReplayFast.packedGroup 6 0x5440cac8a9185222b20b9d2ef11964e220a9c515087a4ec419041519382016cbb088b1119222ac8b98ae30b1a052c9c280cf25de28241eb90730eb200d413d83131a2e4c846859395064216d4cb4414d99160534571413d8bfe16c41eb87592bca2164b9891810d065f54224405b838e0654143805b15d625d40a58329192622a445591732712033c97783a7115e205c98888ad1036162c01a85eb0bae054c68983310356315cac38173050602ec03781070a220c4c692405b850e06544e08035027a0ca402d82e50302056445488ab22e64e2406792ef074e22c446487c10dba0b8c990815085c7494c89796b280b704f4143819505c622a44579311115a206c01a85eb0bae016c1a381ab067d016e45488ab22e64e24067814b115e205c456881b0b1600d4060860323b2146c08c958702e60cc405d806f00b60a0c0834347863e3312171c287027a065497783a7029622a445788170b1600d41a3815305c50d1e97788a9115645cc9c488b1119209ec99042e3915222ac8b988ad103600d42f585d705c50cfe1ca852485c70604171839503350b8e9c480bb019e0c4c68684830a225de4c3786a91c1d04f61438181032a22a44569211103622ac44589c1006a17ac2eb813d02b22aec1c9951b257a0c5c0cc819b0f2e16a4566811901761af41eb87c123b25de436e815109b22b9209ec181115222ac8b9887f006a0f5c09e833f15c104f61eb891b123a22a445888c9115e4c4443d88ab111600d42f5868d0a160b8c09e8135068e1d1457243478906144489c93eb266e13c2171c68d123624743b493fb0aca15a43aa874515ca1444a2d4287818206544e08a911806204c060832917a600d41eb82870b2e476420d92530a360b8c19892b729aa2f02143c0c1115222bc98880350bd6175c5fc81ab072a22a4456921110364b54ba941538b2e476420d92530a3604640a94195850e065219fc59723b2106c929851b0e720b8c95b830708e611d433d9608850f0dfc1e09592832b27040608195153e263440a80c1006a17ac1eb82870b2e476420d92530a360b8c19892b729aa2f32143c8a9115e4c44456881b0182060c01a85d71832290c0d5c50b0d1a162c3b341958b1600d42f580c1035622a4a5d8e5d032a4cb20d5c58b265a241c38e8119050e060c2eb8383115222b440d819b1156215c3b6886704b60d1a08ec11d15d9065648388af151a2f5c98891e282a705cc171806f265505466448ae11a26053641b921a828f5f9430441258e9e160a08ec5d7261a4874566410b8bde5ff201ac54f228a071c092854f023a00d40a38151023a153c88788af102e16040a58173115645cc9c4814d0bae22b48a18537080a230440d8525280e042c3e988b1119200d419a85230be62224198875f0ec210ecc6f889f0c36275440084070a061c120a8d10f0fa622ac5d08aca828f1f4c88788ab17421ee2092c1c70a9e04740928dc32be904962a7811d221e22b48a1803502160cd42c085d7024a230429b84050e422b244e78990824b00d42a7811d02422b243908150823b071c2a78035023a051c3e980c117c62a3437285d72a3222b445888c9103622ac91189e502424ea42d692d532ca098ca3b411d806a153c060993913ca2a3454f81ab112e23b4bce40c3a5162b7201ac1c7021600d408e80c30a9e065488788ab22e60604945812482a306040a841258a9e443c4569143055e0cd40a987d3024a4a9c44489f713f210ea092c7d315b6153c4438125270e1c84105910f11622324457887b115645cc45682af0b02001c19f855d0b061d8c199868b10a621c46148414867f4e14a0f80cf01aa09ec58d932115aa343c569415395ba27f44ff8990823b153c0ca910f115645cc0c0928b023905461ca8b32823b030c0ca81510fa6153c88788ad228604749538152823b0f4c2a7910f11622324457887b0b02244c48b8aa515b61a3c39088870ec6049408e87470aba1d343a49403270a1b7406980d10d7e1c1a0a8c15115b9030e2a78195221e22b48a185810bae071c0618295067e1c7e1e7879d2c86007cac540c3879e0244926879d0a9e160488788ad2286175c14a833f1976520483988b1119222bc43d88ab22e6060430186a70fb26294a1b92db01862adc4a1871d0f4e063c34796b90ec6103c8f69517227e2c540238503099a5b645864195838e1c7c2a781950e4a160406085d70e9e0c7c55087d3153e1c849c3860931ce103c45688af152a21ec04c87630d0e11dc28d8c29152d1c960608bf5151e1f4c090888717e506560608771032a1c943e9831d179d0656060872113ca06523b8c0c1151e0cc45df471f8a9e03042eb81c70e3e0a542c08609115a450c19f964328d626aa38fc0c10d4e2f3c1988aa0806b1f8c01a46898122521a334c041007e0bda01ac1c70069187e8978b08832b0c7454540358a9e16042eb810b0cd218244559223018221f418f854f018216042eb86091156488c43e89e5115a450c522864d024222c4464881b130e1d2c0ca871f0dca4ea42d6877125aa659401a80c504c6187c344870690fb48d4547472581821c92334c54f038e35343db86030fb20f3c2a780c10bae50dc38e80c30e96243414a85810c122304457811910f60bb43b1964310f9047e30195808217153c08f86690216071c3e9898f030226c48a28c929363) (ReplayFast.packedGroup 6 0x5d446fe88ad288e0da440d817f0336066405d81192962440cb5281ee933f016cb9a840110230ffc1e79073102226444cecd551f99264636b85eb13de19c4bd694fd2f7e53eca7c863f0f160634357836c931f0d3429385eb244e1bc437a498da6422d52493c58d0b1229f209cc1392e6d193e4938b608bc32cec2f08b548c37193c59f44d98c3613645b149878f4e0bba4bac1ff046925c61e683c31651250e08e831f25de2f92494ca8d063e2f42493d88314e9247618f8a708ecf1d9c41b491bb1062cb2103c5ed0f020fe41034917a9f253ec0b0830a922b016c46d43bf877e2dcc1de8b3892072fa448186770f9d244e2f584168927450c40d996509262912483c18127ae52fa46dc7050baa241a382c8db0b1a182445592230e0a163430488ab22e62e84a148b8291b729e453888db1511243659293cf14e1241e5c08a87166e29bc5dd48ed960229fa465d37b00fa14547f647838f065e5a444c5152c1521fe18f8bf090fb0c7c5b748678906409a42cc50b2ec222bc44381712559215ea14984516ed214e18f8a72906f2c945ae929916c120d6a5d832914f120862859876858b0c9c53942b1858a0b1c1588f8e902b426c3b090a0902716646cb950f2d32105a3f1c2170fdd1ee65af8035197d1e5e18f8b628ee31c0c849476993860a9477e47498e922d3a3b3cb4f07962c923aac0892d39023e29388f50b320094af2808f02724f823a9cd7f19011d3617b811105dd1d2618f8a748e8b0c7c6264725878230b20b9c5990a4e05ca0fcc1f9180207e41e38cc88e0f0cc454347059672486459443c987925b8c61746bf8f0e462c1b4468b985a00d459b411d95d22a442c5811c8d072f8c63f8aa08c9f29ccb498b2283f30eec1e08bf0829f531c593814f03f10f165c18b7f16c6523459443bf878a0efc593461b89b20f0c5b945f396e20c7c5434537879227c226cc3bb07922e0a21dcd2d077633e2203cba1174d0e4e27784f1088647521a3cb2314e651ec5a6433f98762a8c59d8bbd271630fa172c62505510b8e01f8a4c840f53ec8bd94f882e705742ff875926e6216209ec2f702a20bc2061c1c7018503a632d8a46818704f40c0805b01d20e9c1e992691ad648b406140e9827a024402d80350a4e180cbe982071c2e0a0c3ec87870d120b8c08080f301d2020404c8f91004a462c4c083670bd60a7436b817329e650940f5955c82e7180c524817285c7016c30182070fb21e1c344828301225f4c09e803505c608ec11e95612a0607ac009801900d60cfc17280bd2ae20d1ca238fab06c50d1ea1f917509e90b96048813d040e0b8c30187d900b61e1c141823b2a060cfc0ff80692ac2060401a85d705ca257c30588ad10360e540cd852501760d1c2b3940311461bd43549102868f02ec1ca85ff0a4e3a443e494eb133e425a172c091040e0a0c2eb82e529b90cfe141823b00d600d42eb85972d6a11ec20d84f70dae182c4569211067e0e541c4977721cd0cfe2eb860b05cb22b440d839512e21492171c05b0c06081c3ec8283027a024417182e522be1d5c33a940285cb1e1c14182252a0619ec00986972e16188c1258fcc85c7016c30182070fb21e1c3448283027a385c04897d3006a175c2cb869305ca08d417180cf01de582c19f93eb088211d46ca901f106a182ca9788ad02aa30a456942e39af21a4c34a85970f0e17fc04897d300fa0cfcb1a857b28061bd48ab8633288e0b8c966953508ce041a19fc68901225f4c012918b06ce0da414e824528650b96349869500b6180c3ec85ff05065f4c01a82250412453400c806922961d4c17186d72a4a5572171c5270bd65d749c742078802016c048813d13821e1c917803505ca081c171863904362ff4ada86230496511c50e8362840f1e1c344922f01225f4c2938597040e04040798083011a582c012918b13020d9c2f586d72aba49bc0a842078b2e18e49a38207155e2a940aa98ec840f06042eb858d02965374103938485cb024401a869f148e165c311865b1f0e1954a23824b01565572171c1810bae0b8c2c6814b24d253749c288ab116245cc464928b04f64c8462242e395564344552428785be24542a54207915645cc06a928b189106ae4f680ef13150656398961a82e70e54848415185be65da0a6c4c52b96131a09ec05b014b51ac4e0405b818202940a6858b00b63084a898bdd027905360e3813d115222b440d896d115222ac8b980a500b62084585413d814a04f46498329038e2baa09ec0a50b160304601805b1a3a142409e903d199504f606080a5180622a4455814d006a04f45d08d30829b029457580c1014a300c45488b111924bbc02d8d1d0a12052cc7686c926ed029605283830eda1b1c43340a58182029402d819517f502960a8816b029a029401a852f018205ccbb094bb316a470c0844173806a05ac29782f9183905460a680a500b65d84a5d88ab22e60544a148ac082a326740a6c1c700b602940c0814d115222b490897c111622324455917302e62aea052c1c7014904f609d85992e62057429385ff11ea1d641eb885923021d5434082070c9e587c17b87390279029602d8151014a60bc4ce98b515a502960a8899d00b60544c1782f907060abc49489270b1602920a8c151115222ac8b981ab265e2b320d5c8a900b60544a1888a9115645cc9978cc682a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4640b780bb2aba277ca58416f8bae561c0cb818317f661245e0413983c22aea08fd5bb3295034e5c18b29310629e2051c1c101450296826876120a5028e0e380a3014a022c02d8b81166e34a45dd83d705062e041e082411206411a051c08b00b602945a581c70e0d022e04597350dba02943e9878728d61d642ff81c1079e180c051828301a6071c1ff89910ad215fc2cb96b7099e14f436b899d25f6088c0b791d7273e054c08385cf09ee182445888c91aae047c5648be10e86407c6589376823f0ca4581838930ed034e045946b0fa6029406940a3811651ac3e980a50146034e0e3813881471004052808b0fa651ac0b980d307fe5cd40e083cf014645fc619926d02de37f431c40a38fa6034c19281e306622b22045c3cf13820e643c080a301160a543ce87752902369c7b381ab0fda449cb21854f0e3a047a045c0a313820e641e782830116081c0e381c1006a153c88788ab04360ca42ea421b94e22e845444207a5f61e042f6938331365adc2a681530f4e054662c91028117028c4e081c70382081c04580350ba9022e14196c507320f3c0e397d30c9e06aca1f808b046a08f40fe815081171e0404580f323163f22103c0a313820e641e78283038e180c1718235047a07f43438151006a153c0a1949b221e3bf4457871d10f65114404415187320f3c0e387810bda193ca1f87952c2a054cb5b40a3879e27040518151038e48843ce924d29022044a1b8735109207c20a8c0a3079e27041cc95332a3e449c6b0944681472704051829505da0bbc08c871d0e6e23042a740a393820e640e380a3006a153c0a1815116760cc453a41519dfa1c7446081230589028e4e085ed0a4e071c3c0839903820f3c30184010c9e50fc3ca869f01460b8c39481510f4e3d9c2b1820682a350fc2f687812aba566c055941702fe0d7c1a396b71c2a53940a882b081471a7c19f8c391b1a086c051935d23a23ae2394c7290c9d1e5620085ed0f020e642cb82070f4e5574acd80fb32a654d2394c38f0bda1a7c39487a72aba03ec8eb91108e531a7c2eb838f138653ec77e942d054215fc09f8609008a22b4864881b0a4a220a171c78101e60b8caae87a71df9193e2f6836329623f3415087a7234a3c6a2eac64f16490c965af8a87064a2d2a0f1c38f03c62f349588ab483c7078c7f14139806a355a08fd8a305d9046e12b904681a730f41948ab481a3166409c40a58382047c1eb80a50a9e00d42ea81c70e52443c44388ab115a1c849c3917324221014bb5838112aa29e459488590662052c3638b77167e1e5414180990b5a1d940d187c1019e54ac06980d102363a2a394c11f0f1e0294a35873f2e6a1b7401a854f0e42071c2ea86c70802443c46088ab115a22c49c39173228648444648405121a1ca43ca8821129629d45aa85ad0662052c0d18b3b0132034c068811b1d79202654497d7118117864088a1d2d6d08161c8838116a1066e058943f22aa17320b7c363288e0a842f0415386be50fc8994151a2aa2932052c1c102de02440e3878f0c0602941418ca900b624541eb875920e6066c0a886d7060a0814bb088ab115a222c908986716522de4b32895902a62dea102c19b124e4a94ba885b7115a22c43e0921111921b74c3386c710422dda0cdc5d50afe165cba888ab115a45cc90898670d8e29e442b8b2882a317ac3ac820320e602440a8830503d64b34204841b050e0c1c18581fd02c2499458791390f82455c88141518bfe2364bdf85cb10121b4a052c78f02de02940a8859700b601ec2bf9751115a48443c7805b0baa20d20a8c78f038e05bc04880a5122a0f5c0cd86d7112a240c48b88110b6e1f040a88204922f03e45054903aa56630c3e048958f1e1b5c1eb816f014a0244182917f112a20442db890311b64adc0a8c2e102a1236e4d98478912b4a942db87c1040a0a1e1708286860b0c147e6419b8f1e071c0b780a5122a1d641eb805b0baa066c493975100f622b490888358d8e619cb128b76902345fc966419bb0be106c28d92b7060e0c2ca32847282df05bc141819b038e1e3c40888db112a15fcba888ad2422619c41a8b50912b0f5c0ac87c118561d6444a85eb0dae267497d952b1362440a44ac99f122e20c44ce481182de066c0e3878f0c060f3c4c885630ace15a42bf85972d6e5d4445688b12422232408f81592e6a1b7429e881106522d546588820902329d4b8f8a7e8a7b0a841e7838720e60a0c2f5853d131e267497d85e1a83a272a29ed70b0d5214f436987852daa189c4c4416f8336071c2f0883502de2d422f0c3cf03361754408857f0b2e133cba888ad2422047cb9a86dd1bfa17842008391112a0ffc8818e8d1f99225635e8e209023071c08f84012e6a1e3c408453d8d523eba0cdc19b05061e3c02d83cf038e180c4c8857f0b2e5adc2679751054222b44589211185223244df92fb283a088c1ff87d92e6a1b744e585eb0a7a511c36b9559273e041c27b89cf194a1a3444a49cf872a1b1c8c3979c9397544452a49bf879e1e3c4c88569070e165c14183ff0fb20564b9a899d0dae5c2c35485eb30ba1b4c17196a493230f3c839828313220ffc3ec81592e6a267497d899f255650742a5914f149926c662c8a2e9357196c8b8499fa5f64aba0cdc1c7072a1e3c02d83cf0baa047c0ac973507fe10044cf857f099e) (q (ReplayFast.packedGroup 6 0x9ce60283b717ed099e02d92810069085e13f861e835344840d4421188c611b42be41fb8d920d320f0cf7f0ec23e0a068c75902ba58f2030c75902ba58f43e98197250217b429385992bca1d642ff815d0fa207ecb48826707b60f7c3e680d104e663dc2a485472e5a47643d587a722b2018422f881326e644441a381e12352085c003821084e7034413387cd0eb205740fd969111ea065c3e887d32c9202bc05a839924a60d1c29385992bca07ec2f688f5032e034405a82670f9a02bcb248399082e117c3ac815d2d2201842ff915907b6112c3e9810704e64edc1868221073e3f6a139d2810bda0c0413940d184ce1f341ed875902ba07ecb4892d10896166447a81970fa21dec3e980d1250217b429395e50bfe505c8be8309232a592424380b3091a0e6431f84170e364564030845f06020d1c139c2730fe208e2139c7ef02d6204c3f1800114ae1fec13988331fae285483f4347868e0d3427e8f7b17550d366a1800717450d1e28189850a120cfe0038b9e8613065c2f6815d0b3204cc2a3806102f9099e3ac85ff03f65b240ae969111ea065c3bd80d10bda149c3e0893f0eb207ec0ae96910ef61f040cb92810bda17fc37a826723c907ee2cc88f50fa21dec3e980d1250217b429395e50bfe05740fd84452fde0d1c19f86dd0f9a138c27285cd23ca0d3408a8308869b17fc293877b0bda1734940813331ee592405a91832da6105c312923f250217b426586bd0f5e1fc41a6800706f63f6c1eb850b16ee22041d68f3487af001c59a83b51e690dee88b837b0a1654021bdc00716ee0dc45aa434d9fb60d3479a82e316a60dfc643434d869a142c67e83c1180d0d3668283c1181d0cfe0fd88f50a4e1664af280d1032e11141a6877b0bda17fc1bd8133004a53ccb24848b0b9a02d41cc841732fe1f4c06885270b3257940fd84452fde23d40cb834d06f604cc01296490bfe1dec2f6848b0b9a02d419f83998e661cb43d387e90c7d0dee0fd859901a20d342f6987130090d3606885270b32579422297ef0ef6065c2f688f509d6139c7df9567015e1524964872d0f4e18fc12386ba868f386c1ef883b11c507ee29385990eb217fc0ae8e911c3e07ea184d1830a9107ee09c85270b3257940cb8449002617fc3ac830911ea1dec2f68191282e07ec24795e10a4e1664af281970892004c2ff877b0eb20c240c894170bda07ec24787d30e5a105c468833f873e1ed20fdc5ff0eb21664293819702ba3a4418492810c6658e209cc75902ba58f40cb80d10bda17fc2cc85272c020f6c09c830f13024dcc0fd808e864b03044ae42c5937a001c4a6421b935e001c4a34197832e1d6c317862d01a205742cc9281058a0a0c0fe8387285e072410d830d2da64d4c7fb87de858b071c16242e3871e0de41c28b74858b0a140cb427b8192121c646421b8eb618b4187830d06925b4a100cbc3000e2c8a0cbc21b0eb618c431780d102ba166494085ed0a4e065c340867f040207f440987ab0a9204cc01287af04f602ac0538dc684f70ffca21839e832f086c3ad815d061e18b4940830d06925b4c0cb421b8eb618b431580d102ba166494085270fe2086c187830d04f64d2c2be8447058a0d5c76942c58c6218bc2cc85ed0a4e52c47e68653082e151c3d2813324e909ee3ad815d0a4e166410d830d061e56ecacd95b106ae467a10dd5850d01085e5a08371167d08461bd8c52840f078c85590b10dfe42ca0f1c1e30e061c0485b41e389ba42b20f0c2171dae084474d40d18bda057406841978f5615220b7c0c1007904e683989310f02149cb26834d0afa0c3ca0b806b004a122c24695df0891047e5c883cd1655034e0698ee104c63d92069c25f04ba3ba2051c2571f3214cc824408b8146047c06981c101160fe483983ff006a071c14187d3035607840f18139079a081c90d88ab115a22c4911881b11920f0c1948196827304e46028683048205bc82241398bda0f0409c901f04de09ec22d904483c70e3c1bf8139243622ac45688b12446206c46481e3192a30140b7901f04de09d413d901d20a207f48028ffd262e1fb20f1c37f071e0f340cbc5d717a61b9439b93a9264216b45fc8ecf24a604645fd80c5032d078645d837f027207840f14207a7662a420f1cc0525de04e20f0d7db243505bec618b0481a7022c05187d301a6070408f81c715122e0c4bf897d16721c14a1485d30ba245cc5d3854f11564ed44998b9c81a7071c0b7808b014607043e980d282df0f0c9cc88ff2492560c27b874b2cfa169c95d83790ba2153c2e981c1023e028c3e98603038e262c41b89330e6e1acc0b793b5123629f20b7c58b165e5a4c476411f8382028c3e9808b023e071c0b7858b0c361d2c34780d312e21c149cc949d0ba6174447f83310ec629fc2a792490e3a24cc47c416f823e028c3e981c7169a0cc4544411f87f2047a09cca9111526284576411f8146071c01a85ed07fe022c200816f02721cdc2f0874d02e6078408f955c827317b4cbd817322fa047caae80fb0192654c126869f0d6a44441c7837f0271047e2f685270f42467c08f41738bda149ca588fcd2b6203243d387a1096202fc78d416f8bda22a445688b1103623240b7997b02e6509c0f089391f9907868be80ab233e0644c6a959b282d05ceaae94b10f4e515cb63416f8bda149c2f0882d09f6) (ReplayFast.packedGroup 6 0x1c0958c6318c2049c62d412b82920dbc0038c63000e04acafa8bc28b4f169c6f28df88b4f0acc1668e4c8a7b0b3c9a8452985660b3479b44eb82b21f62273ce2d267a3742272c5eb29fa1532271c2cd05664162249c67f07c5123e9098a6a88db3f7412e8f1c88c7403c12e8f528893410c12d92f485b3024416c4439a1120adc85c440b8d921b1c6754409859e59121eac3d51f150fd619e8fde87ab3e4c12d8eea867b406412d8f06864b37b46f785cc858b098485c82c121110a8e79882c11e4103462b3857708f212d423d403f807e60ea00ec01d058a26f406883291241034600e82c5067a0c94162801d13260f54519833d137a07640ef895d228a22a451588ad10360fd438e831701a20a8a1fac549023214941b789c285470b1400e8993067a28dca4689e10e96257445488af10f626f48a28a2b0b16076401081db0ec60c9c34389af054642f411c43d5803a0b144de833d12ba0f549628a3687ab0c5c068c0d113c10df63ac81db03be0f7c0b28310867b0074162833d137a0ca40e48920858b007419182c485630ac465c433d803a25ca134c1dd03b252c200ec3ff07aa09a40ee81df08120d8c205863703b218a400e83f5067a3fcc12a86d320ad007600881dd03be0d8c31d863703b20084007801d0c5210e41be847d05f62772205c39106f22842204c26907aa18ec0ee81d903be0fdc7e694fd138509a613483d507ee07740ec8fcd03b2077c204426983ba077c1b183d5081609a41c7895684d307740ef83630fa6286431b86310de609a4372906484d307740ef8363143218dc0ed86310de61b9486b8269206d10e60ee81df03b640b2205c3d503ba07640ef837907ea0cf47f9825520ae10263d389c2867b0fd41ea837903ba077c1b181d9067a0df21fac3d506f207740ec81df20aa0acc7e843d587aa26ec1fa87d313ae18dc0ee86310de609041e1906e87eb0f544dd863703ba18a40ef89d10da61b1c82b43d58c6e07740ec862907ea0f543e989d687ab071c48783a70fae272471f831f13060f544db43f58da60fd47e643fd8c4254121ebc5b729b50e9600881dd28e106ae22280dd2c7d030ea8f81ed008e440a047c1c9038e01f664f800716b9008e12e8fd8803300f41ca837f19221f5c6494011802200643e981aa803f0e3c01e4019874a00442f684090032030c0038995120a03045028a3111d64de43e8813b14be05ba00cc011074a01f400c8007003e4de4374401f80220e9494088f5328900664b083a500fa008c31e801f00320cb4197831b1292118c047895280fb01f4061c961074a004419784632502395a03ec00708da1d2c0d083a5002217b420483d713d628840e78a31082e175c47240118186004403e86350c5e189c36883d70d2e102c5108a35144a141c34686c507fa43fa205c0070c4e18bc1eb8697018618d4368801100fa25ec4b486c512ca458c1fec5170fc10f5e1d2888900f9004606180110c6a189c36c954107ae29a44bb8a51072a1b2c0628f4107fa3cb21ebc3a5081205247b683d681870e9403e84090c6a189c20540118b160044011801f0032022c061897b13f6030494989a68187022c0618953038e24aa061c3a500fa102431a862701865504205c5eb0da64c52061c3a50c6a189c06185eb0891030e0608395002218d431386d9081607d404880c3136a2662205c3ff07ad0e9620584930c4e0e9431a84390da1102e249840b2c1a5ba2205c40b0926583c003862700fa51644b284932c1e138c20580070022008c00f8019091e17644a844e392ce102a22dc0ed2205102e24983a50816139451a440b89c6139c205845b1449102e249807d0c6a102c31786f30a1d139e24983a50872138c87d849289c7124c22d960d09c513963ea89ea89c728b4bc98a2089270e9422d87e0891f0e940088023003e00644bd872112a1116e31a8627074a1b4c008801f0496123c22d828307fa124a206c76121710e96272800709c610341d284e7146226546ef8a3889cf139427183a5006a262c03e86350c5e189c288851514a21b54aa086972a7a1b240628f5889cb138c20683a50022008c00f801912fe25444a2897709ca022ca46895289cb258490f86dd1fda03bc36044e3874a27aa26ec4011f99103658983a58022008c00f8019074a1f4c3e8895112ee103488788b1119225844bb807d0816138c26e8cad12d1138e4b08e1b0d491376294840b0dba0c6c5da89532aae0cbc4b58908881b1f441d289770fa62584206831b0646254c421894e881b008c00c8011003e254488788b1119222ac8b9894512c201f420685290816256446f968b247a254c067890909ea25ac36e932112c90e963e980070ef628b426e8a250bde1f44003807d0bfa28c4060899532fa443c45588ad09c645cc8a183a5265e278a26ec007145a17742c287d1146214240608607132a22b445791432622138c26e8007018226540c085090bba1614294840b12d60e945108a0508221a34c1644e3800e28c406086e91329137681e89e287a30f44336449383e20f5a247c0fb01ca3e42246c493104d11b651c800712fd118e49180071211117e2278ed088b7004431391031dea02440fa44498da662521ebc635003e092c50543999fc23fc41618f8c86f7411c811826b1ee10c2600383b5164909fe24287e5098909ce13983b51c6d))) (q (ReplayFast.packedGroup 6 0x1f340af845b0cfa00144a380c1223a1bd615581bb279a25ea33ec9731165116e9cf952b287e4e944bf856f1abe5874459415f929e1f344a386030122057c9cf897d0bde1f820afc091129e1f340ec80d7130626140f4815f0d52259c2ed86f50cea19f433f894d223a03b411d415f83b2253c3e68091130a07a406b815f000a1f244a380c108b61c141018a4f2a7e03e447fd08d11fe42724c2c94f0f9a035c4c1894703b20a144c2845b22064474ade80bd07f926168bf80c10cc2259c3d3953903e217bca88804b01462d1c1968b8a93070764020815f076603fc07981f10cc2440a4a6c15f15ae009206bc0d7129925eeba18a7b16a60c545b24947928e05244bd87e092ff4afc9d2911d0af20aa46568d1892f725cc4a343b187620eec68249738f5e253c3e685db1a3217bc04881590c020e7c97d818b12e6447495f93a5055215bc1b28d6e92e703946374947929e07644a38d1912d217bc3e487cd0fa225cc4bd8a6512ee1afc33f939f01da2194846497b8bde34644a781d912fa32bc33f86f50d7e188c4bd497d8d6a54ac6a0931a92f732bc33f86f5090a2c7c0f882211ede4234137904492ef563422d497392e2001453293a50d6a15bc98d4971a22e611c5c6445b81ca116a4b2c51d0bce25924b4c1c30fc124e64ed8938928f253c28880df090632b4a6b85790f8a1f340dc85b9128d176e241851129ae253c2f7877b0bb6251e0c4894692cf19848c649658992131c33084850da5253e0e0894e92c325845d58501173125862858503172925663868957aaa618324aad0532172096c798495382363c924a8d319000e265a4a7c1c30fbd143631584850f490f5e2f7917f03e214341eb966c929b03240c4987c9297011c020810692934bec262493992722dd41c08b8e928f1804a67894583b20094444804f098d24fe1bf8d2c92730e2c1b98b8092634804b5c492b84264082493d4d30495248e8a193a292430f3c3ce491b85c20b7c05148f9ad9e03b46e4454b8a9623e248ac1d10d1a2e5a488c0031c4a09446f0490f94b202ac7e6490d8bd21ed2428d2cd133d1e26a368aac8c871e2412e828d1bc20ffc05d864290170a5417747458e8a2aca3c4c3ff01760a347128643a9625574adc84e38f5a3d9a146c3ff09c652ac33295330e6e45acada95bd055e1e9c200828d101645fc1f59593210e3e848478eb105f605c4321886f10ea485442a902106660aec7614643a12a190c3c486170c4d202e13190891d763ea41fc8193213a202c094428d8802138c33295bd2a661cdc8b58f2109c61e9c33295bd07fe1004a9982af2b6a52ac79183eb07f254547418eed1e4a0cdc17d828d108e2144199821f0426189c15d8f0892133c8412b9042920b13e4a8a82571209202e17d83372ec6202a482c1711f3113e674182571d49138e200917f09c619840f8804b26ca002ca9c83ff0a9e0bfc05144e388020ffc27195bd0c46188431284f9238a56fc1e849038ec2439a47fc259208d13e60ec8781224e0044aac83f9288d138e1ff931309c645fc20083f909f21e043f68df711f310342a744f987fe10046de910289c70ffca8f8e8d09c613e4200910289c707b4006800b03de189431183ff2a3e4c4c3c084e305520f3cb0b440d881a58da271c7812b99028ea5680a32c6d103660882631ae5028e0518d7287a310340528259158642621e2c78107a10b16a428267077e0f12085c4e31f9e0adc7ef40c384a614a203ccd610185009e1ff8fcd2aba02ac0e39419239e0334013804901ca03ec03c810b2c823d847c68e95058a3fa2085d55d1f9a506405d810b1d3e403c0b88ac70a122b0203cc8f92c823ea47ba90ad1d76194402a845100f1079ead681e680f305c410c95c300f123e612f8f6f1f4259047589091058b05c4c3442a3858a0a8a47ac6b50c7d042e78192631f250046008810a810b004404248ed802244e2190c01106411546008855091cb004459048e380222f6246fc0111795236600889f2817b004405e48bb80224e3a049c0110125226600895ec912b004463844138022104a444c011161d0ece00883b2910f004495c48598022538a42bc01127d52126008975c872f00441cb483b80225c9a0afc01102bd20de0089654810f004404348358022631a1cdc011073520860089278871b00441c6481380224ed2408c0111221202600896f6894b004425247ef80224b8a3f4c011227d1f8e00888988f4b00449de47958022559a3c5c01123151c4e00887128eeb0044a19475b802250923a1c011262d1cce00892c0886f004421b472d80224a5a394c01124c911f6008847c8e0f00443c547058022238a360c01122a11afe00891188c7f004431f40258022009235dcec50e023b1a352c39500791a0eb2282b72a4d1a065a198ff1689103620690b08c5318a4bd0466d85f6102a327c64f20260944840464f84be09647ec463d88c6309231dc0110d7d118e231825f04c63bfa31bc4cd01fa131231ac0f51a5518be8498feb04be42c2313d0b12126098c795461f8f9a401230dcb6f06fe3322102c3950409182609f8143009a66c2303c5790ad24d0a00fc2af003d17861c88385171d17668ba8a0a8bab33643628cd08ba730240038b2e8aeb00442ba856f00c6462c8ae80248367610c69c85011a9504ae008857d17b206cc8a041278292) (q (ReplayFast.packedGroup 6 0x56c414e892109d61e8499184c124a62224008924b0afe27bc33d81ff00f513ae50c840107fe52c451081cd038e02ec36b97ad0982494c925970b0afe08f403dd531110601ec347874480f7501c03d4309839a071c20083ff296228641fc8309234a658c2754309943210041ff94b1143628840e381cd07f2287478d8a230fa628943a98035061128960e3808b17be2b1c660998f16b9288e33887d90f720564102839523ba022c5ae4a218f5a130c36b44eb922252c4ad8926302864694087817309d646aa50ed4b11e3652c42a784312c6d286e0e3840107fe52c415789c3234e3bf250cc40107fe3f3250bc04d10ad284e5888a9c941f44bc507912a8de713bc27884430de5284600c8b5c941f40149ec4a098f9e500cc614a05a00e3d2412e90d493b31c0c38089d893ff3b7c76382591d5927f69fa985915d9273e4e790d893f7502c29b8cc893f32a9c7a6497ba87e1a944bd49f7aba23d9a4f9c9f30a02142c65b49f39956140c65349f1938a439a10ac2151c0d26c62b7856b0a5a26c24f7c5650ad201b24f6cc1f13da096412f8fd693db41ec128900e93d73a4c12c8e9e93d3087c76449e59ea6095c83d49d19f6a27424f1c7a128a1277e330804b03e127164e28f1904c642024e2c25904ae3d62011cf390046095c4e249dd8fae1b5a4eccf5b21da097480b49d79cbe36ec12e8df493ab17ec29385e5119927467718ee104a23b9a4e2c2511e012636a1f835d119923e636483890fa62c32327c64f184d0ef668a8ce7077a306a466d43f3186311a461d7ad2e15222e0a38b5285cb153c64e41ef95920e5453a402380463c62069c0d318a907b60f681ef001a0b923b3d89d0c4a441a352c2ff0016524a246c181091a52fa1f5c7e926120092084d8b3021107de0fb8b5c86131d9c5b041f78d4a32fa0a3c00711160fac30187e113a20fac0038b250c061ba418d8b4f077201845ad910f1162232445b886b11861b741848b57028e07dc33e43098a12592a0a3c3b9000e2744592831b169e0f6c1f586030dd2230c36e806116b6443c45888c9131a167c3ac815d028e140c5ac912f26820c2406788f8828f001c46186dd13a20fac59286030dd20c6c5a783b900c22d6c88788b11192263428d80970b3e17442c5801d2fb254040a38b3b0d7a1a1ca17827b138a6682461c0071116001c4e883b9164a0fac18d8b4f2e6a061433e43b993a2230c0038b2516c20ee400e858b250a0cb45af8b3b119a2d543728ba1243e22ac5ad951310262d5a466c00716c24bcc461c0071117023cc0745a391862334445924917de168c30249d18376001cc0749cf8ec2434a282c5890a091436311850c82a70d840a9411f876e047a3b4c2af0ed11a2e34583548a6f0be429b43c985f20f224e5c2491f990fde1fb930a921b025cbca45e1871e1782094c2b502511c4e00e871291eb077447a41ab8292243203fc07f03551ace359801c8b6316c400e49c983be1c5431f40938b36024a038c50100e127061c59122883b15ac20e43af8a5a0eba1cec6b307391eee06a87ba937f525c75149bd8b6e552a41ac739106926ee69a8007172926de0038a86936b000c71282591c711efe0038395071e3282375cb9b000e34ea0d4c3cd0dd606a43df47bb8e961eec37581a8936301b401249af85be5b524d3c44f08aa3aa41288e98930b3784712825f1c7121de2e185c1130a21dc72c43b787d60ed41db8c129333266485649959d76265474a499984be3fa24cac25f1d61264e08a82f0932303045a0498f8f160daa4c5ce4b056a376a4c4cd831b0a17324c2ce791cee17324c1c3ff0f5622ca4bfc18b073d23d633a88f492fb162c3b096232a2525de003979085c70b8c33e837f06e62d4a4b9c317128d0b5e16b9322928f335c0608b6487330abc4964365a87e132a1a9d2ff07324bfc07c89c307fe22cc78887b113860e7c45987810b4e0d2c1a98364895755cc08342c1a5fe270c1fd82cd0566270c51482c10b4e22cc1cf87810732440412a90590f620d4c8c291d70b9a12ac86786ff21950b5e2f6956885830acc16689c30582098484582d7219914a629482cd0566393a294cdfb056e379a160c52905810e664e182d78f5e270c45983fb13850b0677b82b71e0d01ae03594f684e709cc1d59598857f0e6415f8f9f05823eb215fc2bf05ad049e03e81270a4a2d02254c4b9095117d63ac83108aab17d42aa46f58a12140c19f86f491db06cc00389608deb14242818d3e875b303c2818c0a830b06141d6931e8db362641864525864601f208bc7e50cbe1b6203ec0910292045c1ff807c822f0ffc0a487e10122251c1ff897301821bd445488ab22e65ef4048894707fe25f4651836f12ee25cc06086f5030222a4456881b2f0a32642f78525023222c44648149039e0074b9a81170f5e1b744768c9b0a065f6461b972d192e5c6cbb7497d92e603046ef86f492e70ffc4b9497ba5f613324bbc3ff073d25ce4a3809116a5251e0038091065e29d40dd832f000e02441b7914914ea0c244a3993316c1251e1f581490fc2024437a858b000e0dbc0308b5b0ba2512237ac3ff01222f540038b248cfb2d440038c868bb734140038b7e88b7196cc9694352205057e0af9741128d057e4a787cd02be116c33e8005128e03042ed8d1912e625dca49800d0de925ce2ed8d19129e) (ReplayFast.packedGroup 6 0x69e6e082631d0100c601881a701224bea0d3c86f006245fc0d3822f044638e2437c0310a4e4f7c432917e834f15ac29385610062069c8bf886f0d2620e2437c527000626d4218888290cb15ac2b0851b2de512dea6081ce88f3336418f8af885d737043b08db8844700c48bf86bd009e149c9ef866703b214ac2968561136a21bc6d484b7015638c4012875511ea1bfc71e41f39a8a04be0038ba4806307cc01882df05d615ac2b08223073a11e454c822303e600c417582df073a0244097886504c61dba432c1f300620bac16f822310ca0e7632d839c90cb07cc01882eb156104be0f9803105d6170c2d980910f6a088c09782df143a15b42b78daf1b5a36ec43a800310960c346d282fd0815088e097803103e6024411189df101f21bc6d442238ada15840f988650ad611e4048812f1106000c50e81eb044636a4437880f107121be71282631c7121960f98091025e220c001803105d6012c50e85c30ad616cc2b095b708ea556c3da85270a5a147c3f081c70281192e11295be807338f46ff82791b8900c60f98091143a17142e1856b0ada15bc2b080310cca0b844328479228e21bc32580392bce56f4001836b136a388c11280a51b160cec186893b15bd192e43781f3012228743258da91106098c001955b1c71192e2b0856b10ca192a43ac25904ae36ea437c1f310ca15842b584750122041471248658062219454c8665143a15ac2b695b52b6e088c6ff93d91c7a1a1441c826d00052196018866503e602446ba8e251c7226d413180391b51203e9ec8684806300c4097c0fb10c900e650e9558806307cc225880f007236a453585271ba2064c5c58031025d00e62b0856b0072192a407c5610ad600e423a810509cd0a4e8cd8257000500e60f9844b14ba2a6453284e7153229ac2938b8b007204be1b98b7c80732a64018c3350a4e2e2c1578da91c8237447168039006221bc43a8847101e0a4c0978e23052a359a535c0911c49299652e8a9909ce149c0e84a5d83e6024450e8472936736ec72f81931bb51b2e6d787931b8111ce2e185b30f6a11cc3658ac519da29741318dc08d97149c0e58bb317161b2c1c58e5e88e7170c2d987b50a4e11cc52e854f1366072a52ecac519da098c6cf85331b6526ce2938007018a354c1ca8dae88e737746e081931cc907ce2b5856108e607cc4d9447394ca15842b584790cb600ec2398a5d143a14ac293856f1106000c8a387412ab610345358a6d83a2417c1c28b5a94d7149c56291e910590f662e285c30a5614b41b4836b07b20aa2534c51f039d29962b0856b08f200ec5324a678692373a532c56d0ade31048a383ff073e1b644314a619ba20b3c72042c39b3e37041618dac88e715ac2b0864b0ad615840f9810308e529762b5856114ba11e452fc65b286929762b5856103e603dc2394a5b8646051a50ec51b10c9286e1ff87e093bb000c441cda904ae3892432c56b0ac211d4adb8472905b153c57a800715050f761ee894e902b051c55e453dad7e11d42bc8f88866f09446d0412b82563f4c12e8a5e84e3532c826413b8a7a4d4415a908a82573cd412b8a5e814b1004052888314b61b5c1ff94b10cc207d43d687a71471029605286d682370cdc48440a58122220c52d82692962198473587430236277405287a707f2205409d82f106c61eb43e981c70382286c087819100264f8c0458208814b046c4418a5b04e202443d38a1d10ca095c052411b9106296c138864302760244a5886610daa1ab41348e6b0e8646bc0f48dab2b6e08944ee83f90fa61e9c8af812b0236423209dc09129620b7c416854f27be246a095c09106c60c1c17884d92a3a2974293813b026a505c2cb99b108c246dc09595eb02d1297601a81c103f1246e048891b296109c61fc84011106296c7928a5d27b23c3c1388f2e94bf3cd478a82511df529763308a5b110610041ff94b094b71abc44186d50cc2195432e8a5987fe100452a4a5787fe2956a9b8761219129465238701212e09747f74a47a12209747f44a4380160bfa51fcde706a5268623689a0947352c4a88804f009628de051854e946b045408782f09437220c1ff8dab235e5b4473594b10cc218fc35686d70fca505c296854f27be4bdc05149938f1602bc3ca8993032111b6236825704a23c12441c6d707fe28d433094e12a7239ac9ec87d30f4e50ac3a186d5235e0a0c0e68047019a02a4056938d038e509c07d81c107f213c4c65888301160ab417892611436505a441ca3d110639a473384ea946b572c518c1c1106128be1e98362945b475c2784a2b9d3a09447564a279c6238cc3f24949a9262522511d48527ea142c1de4a1dab2610041fc89529437529c7154a19827666f2490c21f217d220e1d398cb27c520c650c807b0cba1e9c20083ff122252c4ad886290dae5eb4275883122362124c9a483188020ffca588a1900f61e9c36b84bb0eba20c4a9881738e0241440b9909689d728843f294510daa1e848d543098e4242ea0b9c2511fdd01ee18482f7038e0ffc20094b1008a39ec184874d0d6603ec3ae80e501e6073448895b1143201ec0b98a210dae1e84c154173922252c4ad880c924a605cc05e98f7118625843ec8d11235654c41bf87c50e02425a03dca1908020ffca588a21038e011473d83090e9a0bbc35980e501e604640e680bb1222)))) (q (q (ReplayFast.packedGroup 6 0x1f843d8841701221f7c1598621335e05643e0815d061e08a402f95970d3e4fb48a342b388020524159834907b61f7a1a4c401073d0ace1598349080201f438983230edd0d2620083e0856721d404886250cb6195c36c93ed00fa0d2c1a4810b0802052442287df00fa196c1a486570a520d4c15986210f9a406c104826d1f9521d61cc84010cb2195c0a4859933621f8236cc07d01223f141538a2887331b64200807d0732100404881490fbe3f0c43146d98802294a2b7c091003a1de436c863f0ade1bc2437cb8f000e32840e4800726c11efe92f83492c5517863df85e1111521760a180ab239e17ac02298bd31ca05648b34845859a0adc51f483992aa0b3c99c8f988fcf159c42847bbae6a1b7403e81491166073c030878d0f362e345c5910f0e4e22c446088c902324c841938b852e5a2d023cdc07d06de1f9a3c6c07d0292303c5959145100d095678f82551eb905464c181508eef02d4759476f80fa0c5e18b8b648e2701f40a4800712e50c463f483108dd7318c0038b4885e71f9436a402183be003c01082f28d971aac3c646a393ea44f4cb24673874e1f04992412b82563cd2164c2c9056e421a337c1d903ba3f322efd7250b9916ce25d86d68b3b419c13690388adb2e1c27e8b8889c32bcc27e8af08937268c00388b489330e8c28086ea892b26648484473948e3ca2202c3950dae438a1fdc3cd0f750f5e2f297f70b2a149c00e85fb0a32476420d9253026605e40ba8477010e26fc32b84870e2624da1cec2cf1d790cee020879a832f065c3a0432b99c627ac12f82511d5d0c5641d828885030a0439f42eb940a0bac131825f1df50bae6188ff88587011c1eb42b5a2fe1322149c323064e0c5c62142239322318a10ac92b1d61075e6d48e2504ba37820d3c88f09c1048e35a86a91f9902e64bc8007146501d603a832b31b9016629380590a9e03e405c80590a4e17042d98031231e13340e58105093236cc6dd84951b6902e607c80b9042a03e454c884523d2048c33080590a4e00c48c785c10ad616cc076810509de131c9ec86d7052636fc3e8885c8247211454c80590a4e048c86181a7105a073c8f486a507b20b8a0d3c2af03ae069a10aca9921860164293882c83af149c01880591229069e54c81a71b36074e1178284834f2a6409190c3108a1af402c85270062463c0e98dd91cb205c457a838b1cda069c3d38b1883a7149c018918f0b8216ccaf3869b28ce39aa0d3c5271bb239f40e8817118da069c58b412395321af402c85270062463c2b6856f13be5b54a55822f04420abc16f830d0fc21e3c0918e6d1c0a366c73e8e49005e0bf438788cf19e6069e284897c824715b42b7830d00b2149c018918f11061d847268e711c12114c17e8ce080b3048c02c83fb1089048e07c80590246149c018918f0b8216cc08284c71966069caad8002834f2b1412b8db303a6367a091c0f900b202e60ec89df04422a640258123034e03b42e285c10171069e110822f0ad615b441c952b0d09048e2b696d505be277c110822f0b3a012c33080310b8a170c2e085270ad616cc1b588390d0a4f6408293e880b3149c29680590246069a05cc0b91361069e02c85270062463c2e085b303ae0854170847303ae149c018918f00b208541708ac5034e076402382590006212c05582231aea24ea111c0ab1096011c0ec8623236a03d44d8421583ae069c2938031231e085462c9435158a188c12c945d000508562938031231e075c10a86652e2108562d9886e83af069c02c85270062463c295852d0ada15bc04880f90eee299c1548003061e096c1108db31b3e54cc0e9c5331b81069e02c85270062463c29581a719da19948b441a78a4e14b4091c04b05be051202cc1231c96016403e898b056e52ac74040598246392c2938031231e39bc2e085b301f213342b6856f1cbe088c001884b061a381c17e80591366602c5b340599096381c0e982fd03ae149c018918f1cde1014a5581a70c9a1c3c15a833522f2213c30e883d117a016435191b51b95074e29586730cde39fc73b865b11e9016670380590062074c13c820b042a39fc5e38e76856b54acb168e7f04f2372a111ce5f1c9636ec2938031231e17042d984cd0b8a170c2b5823f06760dac08280ed093213bc7398d0b0a02345a091c0f9024608844258003044601f4cd6998704b60b0a091c5270a5a048c02582b50122051215ac2b5024615b42b7830d0b8216cc2938031231e03e426685c50b86287452e94ab05fa1ed417582631ca239946c8849b056e33746758c7d08a60e7443b42eb8a4e00c48c78db30d9633ac2088ce4856b048c07c85df045a5b6cadb876f04c60baa091c0f90246177c11688750cca56d2091c5c10b66149c018918f01f21334861856d0ade0c344c4809100fa64b40918315056a29946d642b5856a0bf46e64a658a4e00c48c78e471b1e392424d845315f9048e2938031231e29945358123056a2a6c7234a6b8a4e00c48c78dd71bb2361c24d845319b929962938031231e36cc6cf812315352626861856d0ade0c342e285c30b8216cc50e8a5d05fa29948f482631b3e05c44c44a658a4e00c48c78a7715a62a6c0628db294bb39141318dac943b380c1318da49277039c4d848838ec2367243ac5b30a4e00c48c7886f8b8211ce2668472844721d472f825b1b5d) (q (ReplayFast.packedGroup 6 0x158c41886af0a4e4d7203dc13900f6009c05281df080200ec51886af2b9605d417b95451cf65b1c3348361053a0a5452a924f002219ec11a864333561d1401a819f90a62cf20bac401007654dc2a781431dfa05b40458b5d158e0484a598eed0fa6517c01e416d8ea600d43a44139804e0294200803b02721eb426194b10d5e493c52c4139880200ec09c94b102da05be1b098c282db00ec0138139080252c435795bb03ae4d7209cc0272b9606f441841278b9616fc2e285b906be652a03dc7d7004e02942f381c50c2601ec35786d30cbe0bfc0559392822f1e1cc6a4027880200ec7e6955d0156045c3eb890f0bde473c77e82f7004d045e01d84011f9a045c1af83612aba02ac4c2959b024e01148e781c71cf617ac8b34127807610044c2959b2aba049c2da91b10a9a07342a7803b1dfa0bdc20087b90d8e3042093c2f700763bf420089852b36173430781270802183c09981c70e9200d42f580268267071c3a941278076100404581f7133a5cd208bc40102270c1401dc3ff00750446126824f296d042e754825b1d0d0246468811680fb3d4c7a886fd1ea900ee01d88b280d71f24ba5403f890e505a01dc10b00d60ffc3d787a30f621eac01d803f2c8a3bd403e81130d060acc0cf82cd1bc646c201fc10b00d61ebc3d5807d0122049c01f813900fa2464088813282731fc4c0d8133856e10e201fc091024e627431087ab0f624bec1ff839f009609541529801007e1ebc035810b00761e8c0a491cf033e039407d80f3244e13141b6813308ee16ec0e7823b0fe205ec1818208824f024497d87ab0f621ebc1ff806b021600ec3d1816f1d1a011c07281270267011c1cf8091003a18044bf910b07ba237a093c20b007e1eac3d887af07fe01ac085803b0f4601f40a481cf01e605acad1982b0922049c0998a63073a3a3a099d0a9059e3e8a093cfa7059e42d201dc127012200ec530807c824f0b0403e410b80d60ffc3d787ab00fa0244093839f069e042c1a0803b05463782085c3ff024e1e8c3d887ab01220b64085839e824f049c03e87ab00d60b5c09d412780d60ffc3d5807d073e0d3c15f406b87fe02441cf806b01da06ec95f886280d704cc03583ff01fe03e408287af0f5600fc03e8091027205b497d812682db01f4048816d059a211416783d502220514026812788ee0c9c093413980d60ffc1cf87ab00fa0d3c1a480911ac104ce1ff814900d6073c03e829300c21f7a085c07d069e14a48f3406b87fe052407f81cf073e1ebc3d187b10f5600fc04883510a4e216c2a481330b3208e40ba95910fbe479c09c810b2af201aa1a8c3ff02921f7c292839f00fa1e343dd879b062d0d2e43c880100010ade22482b712a90cf637e8f2e85b3442412a824a85af0d3c16c42b386a20e7a152c091031662f420b933e833f02440cf8417234d09563c287f1237908ae0e68b7f038e29e40458796836f29ec0608af682db0fd412a825304c2421202fce1f23823da201fc34b007e1c540db403f87fe05243f0834b01220accc49816d220e0a941a7862d02221e8c3d7822b07fe017c04881490fbe564434b833d007e3bd40cf91a305ad00fe048833d23261efc114803e82db0acc1ff807d01220d4c5298549062e0c8c0b643538376218a159c3ff02921f7c15987b10f5e0d2c11583ff00be024400e807d0bfe1d641cf834f2e6a1de433a856f0c7e08a437882c18582044a159c34b07fe017c048892d02ba0acc46a869f23265cd4b6990f6869722fc3d5822b06961ebc085434b80fa08ac45f87ab069314a42d387a30f620ffc8f3839e867b167c2cb814280d701ac2be42c186823bd2085c07d021614a442282c12c8a03e419e403fad0a10f428a801d007e04fc03f802485970c8c165431786460c5a16dd9af06190ace1ff82da84570ffc02f807d012264b44598c7303ea50d44c187af001605bc506813a82df260c41c807c822710242fb405f87fe017a061c1c70285017e02f82b30cb2195c0898007018605b63cd878c8227044c1a4815d0cb601f432b805f14520acc312809102920dbc0b78e1f07be05643e081e51b3206bc3f0822b07fa1ec486199a502d90d26159800700fa052452980c12ddd017e159811300be195432d862502920d2c0e7809106de05940b793cd0eb20d221a5c2b3000e044c02f86550cb6189403e809102921f7c3f0806103a217749698327228622b43cd835306964f321a9cc0f0402181434a888086975b4c0cf834f1de90ace29282b283cb4afc0f2434981225b4c8d39442856701f415982cb865229ea159c11300be18943118091003a01f40a487df0fc20acc3ba832716810ace0a48b8d00c22e2c03e87270cae196c5c2850b26fe0b2c7f842a783a22db2089c3ff00be196c32b81130cb205243f087b1069218840488863012a105c11a8209a7da0822089c07d0c4a0244311801d07fe044c3ba82928227196c32b8625012201f451482a705521b641ff805f0226005400e81490d3e66a40e783f307665b92061c14926ca286a02fc6590cae195432d86250c4601f4048814908020e6415987e10f62105c02f80c314520a9c1a7807d037603e483683230f1a1e6c60640c38f62105c0a484010fbe01f40489107237a0e7c12593970376042c99f80451e22030c15b83f486930a4c03e405f8cae0e6432c84010292) (ReplayFast.packedGroup 6 0x1bdc031806a8a4b00ec07690948a1b001c5c944e7a33a4f7c1b6914a89b709e4876447d8076100484a44738076090482288a52129117e01d9098887300eca558439038a52c2226c03b08e5112601d80ab015256c448891aa88731e9c01d94ab0cba572c36b8629272246342d995b11222130426186ab04fe442c21c8a310fc110e608794ab039a0724bdb884903861f6cc7b80f32e6a5af44504417807614ac48881dd0d5e18fa204c03b0bda505c89983e7133e56c21ffc03b1fc90fd607380f513dd0fce01d8f6e87d3016c49f429182820a421eec2470492006cca043d58076275c12f82631b410e461c78391176d0e960ee84ed29e611141d243cb807617c42ef42d5809a0b521e4c03b0d820d8c0c583e8878b00ec50581d322050ece2428636828b2344c11413f827e244c0a2439f8bde1e0400e9251009a63942a8434180160d021ced17d25f62c7c26680ab2c9d0e662f7897a872f253c0e743818eb64d3a1b7d0912756425a1b6c56728010d4e7d48fa104be3e321a8c65d06790d3e00d943f119a45540c685cc86933e547ce82511f750d0627f824a867b1abc3694327a87e05320a4c1490a3e145cc984149829217942ca97bf0a4e17ec16c8fdb28a218a436b918d10922684461870100450c260a4830885b317942ca97bf029217ec3e887a72372584402682d9296203b41848a0f085a12b436686f286131bdc4a889a085b31304a9a42d78a3e147421642a783a20a9c18d8b8a859b35ec4f2826304b23c5a162cb9116ca0f2c59542c185823b3422a90f28583114422f42bf8dfa425c131833c846f08dc6be826309b50ade1e48b6e8567098c74142a5a0960964848423184160894adb8230854709647cc420da2063f3402394a908b60f42053c0a701b60092015cfb9218240d4764921500560832118d08720423e846b88eb084231dc48484209872a0e0411541f7a13242e412c9052834b412c12b8f28807f1e843d382f1132600fc39941a385ea0072093c4c30982492c2b28cac822b0b7cc0d407b8412045401381a3008e077c0548025024e172c0bf80a500f626bc2618f1b09761304a709539017610042a7957b039a071c42c8211038206441ac80e503ee08c411a8a132972659440c917324460694617923517e106960a581a50792035467842358a9e00d488788ab22e608d418f8b2728722dca11aca8914e2443453b42318802153c3e989670f9e159c2bb874708ea08c401a910f115e21ec11a8a7d0b062a1a11ac31f06122dc2118d49b142621fc2fc814b10fa659440c881d102e225c22689f50e42358a108c115052a07040c842098346009c052807b135e130c78d84c129c254e433081df0802082414b82110a9e139c2754211814a15cc44483f9040508260d18027014a01ec4d784c31e36130433084010a9e139c27585ff0346572c0d18027014a01ec4d784c31e36153c26b87a107f202940d184c1004e26bc03d8661080200ec1b49865046213aa0fbcf791ee614cc7af41a3804e07dc352821103461eb401389af03ee049c05286cd0f420a3403d866103be10040f4829d0c7e08d412d82090a9e0a8c27384a8854750fc3cc425b895a12d4468941700624fa211ac9af014a158c2b885530a9e08c425a918f0d265bca118cdd31c8614cc7174211914a07de1fc803b08020a4c01380a500f6068c4ee94ad1b561b343d0828d0fa61eb43eb86611472524c0fb84b511a2045411a82110532022c23e818927c5084608a81f70526077c156862d0e2e08440d788690df613646c080c10a6e186a108c29313ba36ac0c88013015e0b140b4810704620844511825b31c10a4e4a9908c846b00ec20089dd03461e846d580a5004e01ec3d68a39292607dc4688115096a12b44d783f90d9a0a343e987d70cc21af40ef83c5053a0e5c3c5818f0c7e08d414592cb27d108d60ff8447007610044ee8dab0aa2216437b823b020e1a1ca8e86930aea15f42bf823512b2142c281895f063e337a11aca3d212e254c48283c915b107de104891b0a9d068e1fc80270346135c76e89670d561f020d1c03b004e07dc200823522fe013c05284b5097a0b7c03d81df1dba259c33894690d5636aca5689dd012205fc08a82ad0f16062c26b87d52806159c92b918f0a9e0a2c0448107019e09c448287210d165e340d18827103663142f942718a9e1c84345978d150e63b458e425b8ec209c211ac027014a07dc10482df00f6100401d854f28d2028a104c5eb1f5507de052802700f6524cafc96d525f6100401d86a5146d01eea55871505c21e9cc4f92fb09c9009e200803b004e01eca58955d038b1abc3d9407b80f6100401d80a51f9a02ac066804901e603944c2959b01f654941fc80270e2a071432b88f502ea1fbcb5e86b72df60c14a3f835f0bbe0a543d4873c82eb5b74125407b804e1c540ef8401007601ec7e6959b130a02ac0ba836106be05bc12541c5807610043178495017607340e381c101e62654c2e847708aa24845a18c6915562f142c68171280d05be242816e82eb100401d807b2b823f320b7c6230b9a14342f5873a80f701ec8cf8a3082731f043ec407b80f6049c0c5883080f7009c3d383f90076632c9c84027838201ec01388310272049c05285eb0a4e100401d84c1095a56ec2e68361114904e6418816f00f6009c05285eb2496))) (q (ReplayFast.packedGroup 6 0x7fc012409b8076146c7ed805f0046026c38089a0813700ec0ef851b00be52c4142809908ee12b404d84930471026e04d843d24b212da02fc1df0f4e007c0f2805f0cea5c2c1f18fff0e9a1acc17b8483087a551c50b925080bf00ec0f281df0f421e9c366801f00be5c2cc2786b305de1afc1cd8137053a26840b481fd0fa206ec373815d22622e220aec0070182352a02fc1e500be0a1209bc51b23921b3c27d80cb019203d40738317136213aa02fc6790c6218b40ef81e523921e843d386cd003e17bc3ba82330e9a0bdc02f84c1066e222202fc1df0f4e007c0f282ef0e9a1b34318862d0eea19e4433816900be0b540ae813680bf19dc316805f24b60ab20b4c3090fbd04de0ef86cd0c6218b43ba81e50cf2219c16a8169026e07f20aec01f03be1e9c3a68889026e07f400182f70d9e13ec0ae817b82f65b9a0b4c1970612073a09bc01f03be1e9c3a6888900060bdc3d086cf09f617bc40592e9004a1ccc09b804d02d24944b7385a10fa20c2216ac01f03be1e9c17b87a1070e12d416a928105b10e1e01d8009003e077c3d381e505ee08cc8e485ef01da27bcb1f924b1cf50cde00480e707ea01b4925810c83cb00ec0ef87a10f4e007c27d94b11222079422491ab0d660c0c44483170d3e5c2c42c897485b30b640e743178f4e032c35987a10606130492983172f6e0ba2181c4fb021e0c0a18bc4fb010e04c4181c3af05e90b2e04a823883fb00ec0fe42b98d1a287a0efc03b122e3f32058c0b120ee094480540b184be09647ea408f8906621a00fc0b11462023c0ef86030392007c16542a9820a3f6a0f2c03b296212ec7e641df9462077a001c03b00063cfc12b8336816328c405881df811e1f7a058c03b1462023c30183b91116328c01e82e30f0202c407c81df0b92120c1b48c9b1df21b8c4d041df807607240ef8bd507b258720efc74b11164d8c40a40b1807628c40478603111600f417183b919461d2c0e4881529623f3448884b12c3a2492053c1cd06fe3254648808b0182162c63b94bd17a5023e3e9803b0ef600742f780b129623f34224891109761b34367875d0e5a029c0ef87d10f4e07940a38bd50dd2039404741e58076032c26085ff235600740f28191027e154415c83592a160aa20f2c03b075e043c15c41df807602c4a588fcd0ef6112406580a70d9a1b3c48885ff2356077c1ed84a506c5077e01d8fcd0d7a0b8cc7b92710f4e0ae4239867c814f00ec05894b11f9a24442ff877b235612ec00e818703be0f7c9e287d107e21e9c0dd80cb234a029c43482b91a3207920efc03b01623f3400281c303be0fc20fec3e1264a04aa0efc03b03f902c601d87d10162077c00280f914160fc40fec7a70ed1077e01d80ed01f204147ed80b10fa2073c04781df1415023e04781470a16140cc428c9683bf00ec366877b062e0c8c1c787a71dfa1da41cf81b3075a274c0c09521054d02c601d81df0fa202c407c80ed1416073c1ef911d07e21e9c3048efc832f3f0c0cb40c7807627447cd80c704f23c2a0efc03b122e1594058801d03be1afc3e887a7039e497c1ef8cad2c55077e2b480b1050a0e1c1ef81978fa2073a058c03b050a057404a801d016208a40fe80f91416008c35f819703be43dc3d38efd028e5c6a0efc01d0d7e14ac0dd877b0bfe17bc03093cb0952489c9b488d10f8211dc0bd8302832f0f6cccc40b181f200ec14287592dc20f6c4b7809504721a1c0ae830d039217fc00e8a0b0d7a1b34058862d032e19e434994972da614a446c857f13e6256404740b180760a14505815d061a025411c96e1039205ac10580b12e16112c8cb89a101da0b8c2ce8f9b13a200043fd883304f228547e341a383be068a294c03b1df90cb6196833114f5111e6298007167d065e310862d032d01a6223857d00d21a12292c1d10bba26e226dc03b074e0d8c99243f19116051c0608c9e82ef4ca40a0410d821a050441b817711210ec60ed81fd10750aee02c866113ee0cf210eca4f000e03041d88946842700eccc0420f8076083a0f3c007173100cea1f93fc805700ec0708213020a444401d85491d92038410e821321ce00ac80085251f02015408290e30a52282ca1f8f410066191c24b90df08aa079c72f8e610bb254ac67d800b016a1e1c2e682bb206a4d3cb0993950cc6150421742bb807600ac2928f8101c204142948a0b0aa633ea10ec03b0426439c015900101c2087415d4213807600ac80083f11d92086401d821301c21494294802b07e23b2432c90df0c823d0480080331f0214dc24bc451092e55bcc6f43f1807614947c080e107e240d426d803b0a4a3e0407083f1206a084c13a861f21a9084e01d85290056282c07085251f02471c81a821321da30542a9c7cd04ea4352109c03b0a4a09e47c0402b8426196c01542138076439c015803b0a4a3e042a48ec9042614a47a080e10cce437c22998df0ff621c430c8536805700ec0158fb9009603840f894ab045e240c877402b81c200ac11082dc805700ec81a85491d92149408c82131f0205c4015826b04f209d483190ed21aa0d5ca95454981fe0382109c03b01c2084c15dc0ff1d91084e01d80e10576418c425821320690aee01d854921ce14947c0820b057609ac81a4549807601bc4f44537820a438a294c0f901c300ec84a40b18cae2722035c0b101c2) (q (ReplayFast.packedGroup 6 0x1f4c14683f9080207ac0f482df0efa070408e98a51db64f8cc9e411d80760a3433784cf0239007e3e9822b003e34bc3a581c703822ba49b18c00823b152caa887b524aa1dfc053c05f085d007e115809b01ae00643e9808b018200d436d87f10fda04743b288a911560c7c9118ccd27ea47fa00cc03b0fa6035c04d840107f20064a5593130282053c88180e5003e029c0b9820c814f4f8c0dc816513f5007e01d84010136053c88180bb0282029c3e9801f0307060c1bf9216829f029c00c80d70136053c0cb803531861fb20cbc1410fa6007a0c3c16515a1053e025814e82e7050405387d30116030413389fc8283029c06b87d30282022c06080350fe2564c1bf8942828300ec200809b07f223fc05380d7003252ac3378141049a63543158633002255647929593018a0dfc68d41418802026c1fc801901ae071c01d88ff0156006c02581410a4e17b40c340a78076035c00c804b0fa60fe4200809b0456029c5dc83c311fe05cc00d8e2b038e050429385ed119905ce01d840101360fe411580a70fa62ee41e1824711fd053e12a964e814f08ac3e980a70382022c0e38173029e29da0b9d36d1239029e0458b73063e071c54440198fa6035c04d8401001a0064045817309b200ec04580350bae17b40cb92fb014e4e0c9b2847d0b2e0834c74871d0d920e74c738ca482e700643e9800d013605cc01a9593014e065e39b82f082e7022c3e9822b02e62d845b982f10e6e153c88788ab063e45cc54493db037a2ce20b9c03b045610041fc88ff032e57040b941978b9e48920b9c03b07f210044078186803300ec3e983f90802003404d801904562d745dc82f10ee61d2c38e87a90e6e1e7c0b9854f2206203c2c2917d078638ac8ff85cd11f602d443d824f213e1d8a00cc03b0802026c00687d300320bc40b9880f0f520fe401d9103030e4f8c30088cc830f00ec8818e2b119905ceae0816f80761f4c1fc84010136049e00f88fe81af00ec200809b0609030e3638cbe801b026c01d82af003a10040068fcd2aba2614acd80270562270c05591c5239e030cc6a863302de03ec2a18d68801b00ec2008127055e4bec00681f52952189406b96d305563ecc00d9103019a58dc4cd854e81af0abc00694a9017f00ec164845e801b00ec157800b001a011c0259103049a18cc1558e0c8137035c200807b026e026c05f413780760ac421c89c2824f0de41c7822a81af035c05f8126825708241f4411b8076360205fc0a5017e046c26084c30fb23b74355896707f21f3c3f39934823700ec05f8edd0d56198419e97ad12ce01ec1fc8401014a0a4c08d87d90f9e64d42b385eb10a212d46ca836e817f01ec200812b017e00ec330833d0ce2029417892fb09ca28da05fc1c10076259c330833d1dba1aac09589df02e602fc02d840107f20a4c9f1803b00b610041fc82930f8207e205fc03b080201ec1fc8293023642444ee8dab014a070409b88d1017e4dbc4b080990fb25a8c23a40bf8aee4adc3e780be82e700ec20089dd1b5601ec05284a9038204da08dc20907d2046c1154137807610041fc829331ee02bc09b87c103f2016c115811b1b0104de9f1805b011602fa095cedd0cc20cf44b3807b08020294a1a85b30986070417880e530de04ac3858a26825700ec2008d8104120fa45db85031759049e518807b0802035c05286af2d8e049c2f584bd272200ec2a782ef0f7246f41029636824f00ecb6380b50802467cadd81d722fa01ec2e683510ce20bbc0ac86ca81af00ec05285ef08021e8404d800f233e5b1c8be81d72b76464204dc1c1114a1e843d3807b07f210043e9809b01ae022c9f1409b807602942f786cf052650d41788e2b014a071c04d40d78fa6521405f85d7006a0a343d386b3014a1af440993f5308a0ef205fc3bf0455026e258920f019202fa02fc7752dad007e0e093e2801f000c00f800f004301ec4c3400f80761374001c1df0d9e007c3d387a100be000c25d84c10196032406b800f24a611dc04b808300420092007c01f03be1b3c3d387a10006003c2f7809a81af13ec296830309d502f6296818709d5026e01d80c9019612ec27d80f901ca24443ae84eb0606026c0dd81b111da12ec093802110d1026e01d819111da1544c3791972fa5003e01d800303be130425d805f0f421e9c367801f09f607243e89611004203e407280f312221d74a98817309d60c0c05e86f6800700ec0ef86cd2962000c28e87d10612120c07686f2800700ec04d94b101ae04dc3ef81cf000a003c00181df0f421b3c00f81051fb623b4cd28ce90eb606c43be821d0255035e01d94b10136077c36780d7085e49440b487d1032d035e01d94b10136077c3d380d724a258440cbc8ed0551035e01d8197000e04dc04d805f0046000c0ef87a1003e13ec25684b511a205247ed81cf01ae061c47694d7004a1a344b14197807604dc04d805f0046000c0ef87a1003e13ec0ed8197095a12d446881491fb606cc0e794d701ae061c15c8024832f00ec04d94b103be1e9c9289611032d079669c80c11709076e01d94b10136077c367842f24a205a43e8819783660aa209bc03b29620a1404d805f0006077c3d087a70d9e1b3400f84fb03924a044d282cb0fbe10bc0ed874d05de494439684931c220c0409b81bb03f904de0ed86cf0d9a17bc96b92e90c7e) (ReplayFast.packedGroup 6 0xb842a5917f0af60a541c4815306dd0e2609d837886df0034200807b0c3209142b387d90bfe0d841af8041003e0fe417082df0a960f2c25986ff01ad054e92b808508160c7c1c4413ba3c202fe13190b6808310040a98041027602fa01dc03b06dd1d3601d8cee842300ec1084237807608da118c03b04610d2601d834886a700ec1a942a580760a9215fc03b057d07de01d81f68e7b00ec68f473b80762742393c03b13b91c9601d89a0880b00ec2024719807653b2337c03b0cdd075e01d81d68e2700ec4c2470b80762942166c03b0599167601d859c842b00ec10a46fb807652ba378c03b1b55048e01d81228dc700ec51740238076008a36dc03b13691b6601d89fe865700ec19540d38076034a365c03b139d0bae01d82ea8d8300ec4ec46bb80763e6a35bc03b13291ace01d89f08c9f00ec32746a5807627b2345c03b13791a1601d898e8d0700ec488445b8076116a1e8c03b07a1028e01d80a2852700ec149449580761252206c03b081919ee01d94c88cdb00ec47f4079807601e22a5c03b0a95176601d85d88c5f00ec317463b807618ea31ec03b0c7919a601d86ba84d300ec13441e180760782008c03b0021197601d89cc8caf00ec79f464780763b0a321c03b1c29190601d96368c6f00ec65d463180765752316c03b2a19189e01d959c8c4b00ec98d46218076504230dc03b1385186601d91028c0b00ec3ae400580760012300c03b222117de01d91268bbf00ecaae45a780765f4a158c03b0561168601d89808b3300ecb20458d807656ea2b9c03b2b6115be01d8da28ac700ec8644553807654c22a6c03b1e65152601d8fda8a8300eca9f4537807654ea27fc03b1395137601d944689b300eca5644cf807652c2252c03b2555124e01d86c088e700ec785444980763f1a21dc03b1bd510e601d8db087eb00ec72d43f1807639621f4c03b20650f7601d903887b300ec86943cf807640ba1e1c03b1ca50efe01d8f3a877b00ec82e43bb8076423a1dcc03b1ca10eb601d87b4873f00ec7be43918076398a1c3c03b21c90de601d909686d700ec7654369807643c21b3c03b21d10d8e01d8f4286b700ec6f443378076400a18bc03b1fa10c1601d8ffa860700ec7fc43018076282a17dc03b1d2d0b6601d8fcc85ab00ec77742cf8076384a165c03b1f410b2601d8e24857300ec71342b380764232156c03b1ca90aae01d8d90855300ec6c942a380760da2150c03b06cd099e01d8ec084ab00ec870424f8076424a126c03b21d5092601d9020845700ec7f1420d80764242104c03b2061081601d8f3c83fb00ec74241f980763ac20f6c03b1efd077e01d8f6283b700ec77341bd80760daa0c3c03b06c5060e01d905a82df00ec830416d8076419a09fc03b208904ee01d854f25f6614cc0d816c817f054c09f813b00820e4439f80be827700ec09f80410a9e054c97d800d011605bc09d83f9255632ec6e184cd030504ee0b796d50e7e04ea0b7c03b25f6614c3b3816d81461a94206413f8082153c0a987b90d8e05b423e813f032d05b601d92fb2daa51a476e84ff014504fe04581c702d901060b7815325f60034020818708fa06f404582a10186507444681db2bf204fa0dec0410ece06f20edc03b08be0b3c7d04187807601040b783f92206054c0c38197011606f20cbc391032d06f601d800d02de440c020836107f2054c97d81d503da15342a585b50bd615942b385970fb21f3c45189ab273e08ec08080d7036713bc5244197997e0e545ae4187807600341b0804b038e2932020c03b07f2054c00692ab10b6010402598f9149901064cf96b70b2e65ec97d854d295250340048041334d060e23e95930cda049a0b7c15325f60294b6a867109c9054e01d800d02a60fe403d86a506c5054e01d828d001a440c0a9818f2626249c01d93132952010400485b90f02626c881835b06be16fc00f938300a25adc9ae862b334d054e01d9103001a1e0497d816f079e0d9c0a9981b02e5054e2f68153270505ce01d854f22d610320b7c03b001a1e0497d83f906ce075489385ed0a9e606c206412b807604ac7d041399d760964752412b85463ea2094c2b31d75035e856803b2122098c794409b82522034c9d405b8d8e00aa00fc03b101d0066131909c801b026c00680190116016c00f8bb680b70fe402d80d7030e006206bc0d7001a016c005824f00320fe4c6a813881af00ec04d83f9001a04ac06b801900b65704ac98401011619bc0b7817308be1d840a0865b044a07d4183829911ea092435b87c127c505cea0e866529124f8c394952b0f8105be04d840101ae016cae0800d025607c432d866508be053e3b081418076189a02dc03b001a0064045809b08020fe447f81c1003e1c946964019801a026c0a0803b0802026c00c83f911fe00340a7805b003e10ea0a7c03b0802026c00c83f911fe0eec115401987ba0034200809b0032564c09382fb0283007c5b8805b19f1049e01d90868033071c00c401f84121b1c23e4019801a082409585f2801b035c200809b051a006445c800d0db65c0c0f581e9003e570408e87190036271a08ec03b0fda1ed42a795510819007e01d800d003e1f4c1fc84010136440c47f80bb02de060c26c400d8076026c3e983f90802022c09387d301160034ae0811c801b0034508411d8116026c06b80191172))))) (q (q (q (ReplayFast.packedGroup 6 0x154c34845100565384a9c82af05c2082c1188127000e026a052c00d170e03041a6409d801a1782045c157026205f2044c00d304a1424285850c80f70034476405f801a1f7a020c00d00be01ec020917f010a17bc3d3943f0999021600687e080f7133c0e285de80830034020805f8c321e9c3f04041801a1f8403d943f0082016c0f487a700bd01ee00687a90fc101760a082bf1e59016e0069966808352ac97d804100b617ac4bd405ba9564bec0208399068252a2020c6190f4e19c42729896800700340ec81dd000500d66f9900d1be212a2013c00d07c100867868263207d00361fc81cd0042009c02d805d001a12940c38637006a0104141917f28d21332020c1cd001a0084013805b030e0174a3481cd001a0084013805b094a007c02e80350c6e132c3ec85a10112660c07781870c4a45d499a838924ce1bf40a040358802009c052801f039a003401a802100b618dc0c384a500ba01043ec87870b421a2403d8085273e03a41034085839a029401380d700420764083894b004a535c0418a4880f707340068021004e016c25280a50802007c02e87d90b4200d431b818722ea03bc0e6800d0f0e17fc8bf87cf0ace15ec2bb983d09ea236c2904035814a07340068021004e016c0c384a500ba01040e382830e3e007c044803500f61edc31286b50712081c0779267013a23e203dc027039a02140104035839a00840138085004208940528027039a01040448283003e07a4006805b030e129402e81c70bfe18941a793350c661ad4148859707124b3455f80d70dfe09da013c021008e009cae291d72b9602acaac824b0c4650d407980fb01ca50fc278828300420734006871f049618cc31581d9038245540e380350fa617bc00887ed07f2053438e81d50a9e526c103840f0cf61a1c0bf8235147a524494487630bba235c15b8bb92be22cd201ac2830042073400681d922aa0fe4344802509ae28242bd857700da08941034027806a01ec0e680270fb101ee01081cd001a0a3414183f9030e13742fb82e102a100d60e6800d00f604f2013c1cd001a1b8c03d81cd001a0f4c010804703b218eca9287870546171426e85510b921f4c371941d000a10040fb80f301f603944a48d690f3a0b7c8bf812b07a208944f79257039a071c2a78213004e09c45098721006a17ca013c171027100860e6840107f2070404580c30042009a061c0c3004f177c07d871305b2070404580ab001a13ec0e38027094a18dc17691cf098a207c1a797b6818707040458a3106a2009c177408b87f200340e381330bfe1f4c3c3813702e6022c5ae8ac7197e030c070819d014a19c42a785eb29fa494c4618a571462217478d408b804e28c42528637054205fc04581530bbe02ec90b4153806a0294357833d02a6109492796a50afe555408c8643047a50245de408b838e022c3a44173838e065c0f7808b0e920e54b6f4137826e0032099c00d026604de0e38027094a18dc09b861b0562177c0a18543260e498a099c1c7144a04cc49481c702e62ae453a9475159505ce18f98831909054ebdf833c827b0fe40c3413b84ae414208ec2571269029e0ec89670dee19149ee86be813b0c7c205408988023c9400c9592810b1f6402ec05b0082076400687810fa60a340f581e90e3e10041fc8187094a18dc33d86890b8a16fc3c5808525d63d9c9ae83ad071218ac4cb871100b90216020828d03d20764006805b07f219ec3c5818f0b7e17143e987810d1218dc252818708021c7c0f58f6726ba45d41d687ed0c5600d4388805d147a0e2202ec3a5088a13d42ba88a700ba250411d405f899a660c9f7405b8082003402d8401051a07a40f582df0f020b8403d811c80b70034200807b0c320d84020801f05be0a5414e81d90fb217fc02d86b5114645d49ae800b00be17ac0b9917f0cce029a02fc40100f6186402d87d922ea002c009801f0bfe1ad4006836126ba010414a88a3053a17c402f808503e223d4080823a810b13dc17082df001a0a540f5865b0cce1dac09e9283013a15fc31c81c10e8a1e2430688ab22e6067c4748c4f265e2f3202fc40100f618648ba800b287e4e7c020800d052a228c35a82e105be0a740ec80d700be1d6c27781eb0aca04f202fc1d907fa292402f81f080b70fe4006840100f618641b087d90f9e15ec2b3804105c20b7c14a829b03b2054c2a5917f009e199c3968245004a0d7c1439257010a022416a805b2ac20dbc09d801904c6499a1b7c65d07110b561b7802b05aa34840fe436f9e5a1e4c798435f801a010414d807b07f2100430c83610fb21f3c2b382df05c217fc2a5804f03b2199c3968245004a45fc0a9835f003e50fc2e6857b052a0a742f8842f0966104cb9580890eaa3b6cb1a80cf0382016c1b78395027654548f5436f88be0b540fe817104e1016e02d813b0032098c13bc2772055054e006840100f618641b087d9287e0fe43e7857702a613b407784f482a71f641fc800d080201ec30c83610f9e1d5c2b3804105c20b7c14e81d90a96054c333863e82a701ec1fc800d080218641b087d90f9e159c02082df05c217fc2a5804f22fe0d7c00f943f0b9a15ec14a829b0c4609140a9847d079610bcb95836e879715ec16f81d9010a0dbe2f98f2d03263ea20a9c00d00820a6c200807b0c3209140ec83f906c21f643e7856705be) (q (ReplayFast.packedGroup 6 0xc6c5b685d1030661145b586c919d22da2016c13106e60424346813107560f6434f820b06360184084800706460cbc1598fc3045e08a41198b6d06060f3c13385d100ae00b4b1280732b566072030c00d021204c43e88061066a06140cc93210dba386c10e41998a16163c4ab418582fa06140ce83d90d3e0acc7e18198833b0f7c0ccd13125024522030c00d0fa2001c18d911300c206620c2c17d000e1f443bd813102120dc40a392810fda1af40c28199865e2a120c2c50b0b1e25620bec68d021104c609887d1030a06640be800706362dba0c2c18502fa48e452d4131833205f40038131176e06fc86d41998332142c084419982fa0424ab288b1119245dc00681bb0c06386c898418582fa001c0dd827c83071a342d18cbc82fb0034098817d038600340dd81b7030a037c95f8182830b00340c281bb036e00149a7831f1c3e251a0c2c00d037606dc70d8183863e251a0aec00d02ba2e220bfc00d30c505f66838b7501821f442ed413d86620042098c78f0331042600681310212001c5ce817f110205f45cd813d0fa21ba209ec13d0212001c0988b9d06362d9c9508a5a827b0034084800702fe22045bb832f14fa07240c2813c82fb00340bf88810212001c0988b9d030629f40e4813d02fa1fac5bb4199801a25a20bfc109000e06ec0bf4197801a5dd2098c19d039204c20c1c32f021104c60cb8109801a04c408481c915dd04260068131030600340a58b85033234cc0cf8d3b0262287c67a8109034234dc838930519fa34f41948c97032a0c7c66782950dc20f6cb9a8637031e1d6cb898834834300340cc8d33170a06040d0819f1a76161c4638c970382333c0e681c5038e123c37092eb2e69071e09085f90bc652fc47b81c709190736006819f170a33f41ba99b6838b00340c08587118e325c2fc879d074e0f6cbe1848c838304842c385f90bc64cbc1e3882711ee12348a187910a7106660068b85033e34ec2f181310bce14740e088810302071469b858702420664463840f192e0734263814d0176241c44d83a7078e33f43ce8cce839b04840c085e308fe120c08480d506261b9c2aa845d038f209c3c883a8838b00340e0888102962e14098819f1a7616548388cfd260a34f40e2866b0652325a0e2c00d02620ca464b85950a4e179c2fd8a1f0f0e4ba444c831f199e1d6414a87e907b63a442fa4199801a07044408b850302067c69d85e30242291444e8823072a06620e0c1c3026106a628e85e9064d067e0068131170a1f4469e874b26c6060e0e18c068263003409e8b850262220445488ab033e333c5d08d3d010a060c0d48061254234dc8a28c968353003409886e91101060e0068131110204f45c288a911562e8469e80850ef617fc8b98cfd078250f406780d5021206a4288837f0482090cc3787cd030506a60068b85027a22a4456881b19fa25b4699419f801a04f45c28131252222020cec7b700bd065e003817f865e29f20bec00d000e0c8c18d8a4b028e4a845b3415781aa06a209ec00d03ce34e209cc00d32b504de3c784e8821300344dd4083801a11e2008c00d021208040418011000e04dc5a686eb0436620c5d086e514e622ac90f89ad12661a045a34137801a004404186eb0212080409b86e90272061422341398022001c09e413792ee0042084c011000e04240dd8a7282130cbc008c00d027204dc55480830dd62d042eb82231786086c0ab80e1115222ac45688af22e6450c988817d088e0f04a1e941f019e317c2ad855d021231943bd806118c24b4c61b877d042e316c35098e70a0a1c7462e80110a22023a084c109115105f60068b4101061bac09b8aa902ae038409c92a1186e451463080610fc1055e0068b410106088c5e18181251e1baa09cc00d0106088c5e186eb18ce377c5a04137801a020c1118bc302d61ba2041c00d0272001c04181c31785020e00680830272001c3a581c926c62aa2041c00d0272001c633808318ba04dc62d86a10d3e141c0ab85e50b2a05f463286c50c2609548b1849f03925efcab59735114105f60068139000e1f446334157801a316c62e8c612f26055a09bc00d0272001c09b8c37001a001c0e48329155104de0068139000e319c09b81578fa2319209bc1c9001a04e4003808318ba055c36285e50f1e166c554817d088e04dcc66802b22e65efc368851f038655ac3568bc327fa317c9c4417d801a04e40038c6702ae1794cb485fb02e61d64b80881082e700344504157801a04e40038c6718c207240be4083801a04e40038c670bce055c2cd85190fa231942f1817301060744ae785230b0a05fc0df8bc3032e111c09b8402832f00342fc85850a46001c9508c430e9e055499788271052450c43d855f0a6a1d8c219933a82ff00340038c6502fb2aa47d88c530d4e2282041c00d0272001c3e88c6502e614642cd85e70bf6086c293841b24a639749998c530f0e4ba4041888682e700340038c370652483455483d718c1055e0068139000e319c0068285001a04e400386a10d3e093c0068139000e1f441ca8c6482a70134174413da5420c8c59d4139801a2d040e4832f14e504de0068447093e2d041bb8b4a826708340fc8451077504c600681e481d300343ee40e1801a2cf40038c4281870b2c0fc8171077623ac06186411059030e16581f902e2039407d83f3041a) (ReplayFast.packedGroup 6 0x41c33087270de209a42358693027e1b343d287430d7e1e9c0d7839b00ce48ec1f88717002e0f2209fc0b305720194267917f044a281c09f40b38572002426780b312ca0212059c009057204cc08486072606019408384cf0cc21c9c37882690d9a1e9c97e80b30c7e06d40e485870aee1c6c4d780a3105a0cbc82f41b5899e198413486cd0de21c9c0838607016618fc3d3930300be1cb492f89af228e06e40da815f0f9d02ce98186930cea19dc33c84df0b0e0e5c0da87ce80130ae426786610dae002435586d4801302cc004858d82660422004c0090166019492382b9041a041c26786610e4e1bc413486d50d5a4ff43d685cd035e1e9c033804b014660a40e581d109fa2ea2033c99303e90026059810704d20024009801501b6019c04384750b3606e2059c065248e0ae4267917f044a04fa032c1070572133c33087270de209a42aa804f25f601948ce93df06da165c751923b0aea163476787950e6602cc204458d80ca1b5a2bac5b70d561d0c3e140658aaa0ae426786610e4e1bc425e806507eb172c4f140658572133c03289670075019608385550572133c0cf81af25f6013c13483f500ca12ae3d3899287eb133c2aa823b22fd0fc61e9802705250ae625582b90aea12e425a851b02121634a3483b91ece0f0e1fa83c308a60aa21dcc2ab0772114c1f8458d8c2615d416485a101d21abc25c858d05f9168625c81d68aeb1b5caad85658f5a075a165c6550a361b5215cc6af249e1e8432a86d50bde0ae4164935c824f17bc4e383ac81370b2c04d812687a3017c3bd83ac849f15941bc424983f215d4127413f849204fc136837885fb263431242db804e0f4447240e18492085409382db05fa03822c3c6110f7908ae32a919a843308ac106420f81f20044079820f005603ec10895bf01f20044079821884571bfc1bc420faa72083cad28642843307e410c822a8aff4d2416c457588a60eea2b6c20d049e113c1dd45679d42114c81245658dfa093a2adc02707a619b22abc66d05be0c1c26d455588ee1d34084455181da5bea2a7d43f0989152e229810883af133c2c681d71ecd150e29396288a73598c0844535887a04220cec6c7033914662cd81088a1b13dc28380de85df0bbc0038b308a0b072404243818f3a5cd40ca838124990c463ac973507b61b8414a879d0b92063c44a9955062255d49a7429194fe001c14844ff975e001c190421d85b203d4180410b8e9a0b344e2844f08aa042c76a400d801a08721e4c00d079109ce0068272865b003419644db801a136a1cbc00d072d0f1600683c48813003420441d3801a074a27dc00d10dd0c26006830885b7003416d4169801a05a20a4c00d02910b1600682c4836f00340db449b801a126a272c00d0ce507ce00681f28933003424c44b7801a12da270c00d0ad913760068a6889af003427044b3801a205205cc00d017112960068946893f003444542e3801a0b8a24ec00d0bb5123e00685d2891b00345f6415f801a057a23fc00d0de911f6006867c88f300344b8445d801a24e2223c00d0ba90d36006834c868f00341a3411f801a047a0fdc00d03f511160069112886b00344ed43a3801a0e8a212c00d0dd10d560068354882700347cb440b801a155a201c00d10c51006006931887f3003447741b5801a06d21f3c00d125d0f9600689a287c3003436f43d9801a38421ebc00d232d0f4e006932487a3003477243cf801a41021e5c00d335d0d1600683448757003486243a9801a594a1ccc00d07cd0e26006959086fb00343e54377801a25721bac00d19b50dc60068cd886df00344f04361801a351a1afc00d1a7d0d460068c98868300346684339801a2e22193c00d1a910c8e0068c9a864300346a74303801a2bca177c00d18150ba60068cd285ab00346a542bf801a335215bc00d1aa10ace0068d52856300346a24291801a2bc2146c00d15f10a160068ace8507003457d427d801a2dd213bc00d198509c60068cfe84cf003456f4245801a280a121c00d171908f60068b64846b00345c34223801a29ea10dc00d171d085e0068b908407003464f4201801a31e20fbc00d165507be0068be683cf00345fb41e5801a2f520eac00d1525073e00683e4839b003465141c7801a341a0e2c29d0d090706357824b2ae6002c00d94f2837f043cbdb41b9801a073a0cfc00d25f6067c1f388d0834f548c75141a18e861ca4074419f8a4e00c48c74097812e04220cec38b0055066622d82d8830b11dc0844183801a2dec0038d0082df0fec2d680d507f63e1424e85a9105615640d3408d8a2a10f40468759064102362cb808d275d05763c388988223120c06fd3fd021101c61c2814680c3070c0164057801a44c40308946805b00343f0800d0fa200b402b89470376018618f81b680af00343e88e1b0dba00b4084868d026206ec0db805700f60574a83843500c201c400840618eb20f7c1be8165066a037c88e81b90312044403082030049037e36e80cf0fed015e00687d11c3604243468131066a1bb4377805702de1d641ef837d02ca0cd406f911d037206240888061101105be7e189ab2e1613fa030c061048241aa030c06103da09bc0b74061801a0cd419c904d01f20b8c0f4802280af003401687d1037604f40db402d8fa200b4003832f03762a12016c061005a0f7c3e68109000e))) (q (ReplayFast.packedGroup 6 0x31e05481dd0d5e092c452807907124ba2056c0ad0b7e171432f803d097a02a406386cd26ba003a063c0050002197c01e80ad01da44bc248844b067a46342a4873b0e4a134c38083a3004604ac1058229326a1674063872103a104ae16e8000815b197c01e84bd0152107c00081f103ea02b419e80ed000208841178967326a030e0f080c306ce034613c83e881871d841ee816d04da0da2056c001045e034411081d90f4e28d405681a70d7e0e3438d8289135e030c0128189004e0f4c36540c38f4e28d40098441129a026a056c0d10f4e000405680bd8eaa03b44f740ad8f1600940578189225e3be436598b707a65b840dc40a98b8616f41fa4087833e195c46840798ad614ac3ba847a807b001432f93d90dae1b548cd968727be1ab42a493fd0f4e048c30187d10a520bdc01e849e800b197c26086530862165c36b8e6b2da21eb43a183892a690006002800100f20124260865f086250ac0669349015202b436b8e6b0e86102203cc001000a01e406181d9008e5384330839901f61554164864b09d602a404381bb017a25348ca8008810f000400280fb0186076416494e10732011c03c8a210cc213ac2e580a9041e06e441b858d010e043cb9540c3800a030c07d85548187000400295cb0002195406180050d0615cc00784eb248e172407d80c3001e01e4302813302124ff4091c47f069a13f4070c2d5000e2eaa061c08500f3000400285fb00f2030c2aa865501c21b5c19e86d30c52032c06484c303921a0c09986ab04fe042442481bf0b36070c23a9195075e64d417a8a290966051c1d5849f03ca662c82f40e180f2000400280e11cd6046eae5800e81c3030c00087ad0aaa195403c85fb000a105cb85859b039211d43d384eb01ca110492581bf034603840078895233d038600092470456046a061c0790002001425d851f1cd60424b85868d2b96154a03cc5fb000200140ec80470cc201e425d851f0b6639ac36a80cd02121eb43a193350772442a03cc0050aaa192c7b680010cc2011c0ec85fb01ca072403c80c9136213ac0df80c281371e9c35f82f1053a49c203cca210cc2011c2fd86d70daa03343d093350062442a00bc5bb07322522000c02b00b6000410c82110cea45bc00b800180b600ac3378005041e082c07080cb0d8e086410886750d2a0e24095813f0bde1d0c03c81c9106e017c3e4844b041a0b240fc915900020eec3fd887105a501e6070800500561b1c02d820f042204ac09f866f043219d434a80790136017c212812f0246001c5428a810a060832091c1b703a9026e070800500561b1c02d820f042204ac09f866f1026086433a869500f21b74105844b03861f44072912f25ba048ca6994ab22d607e41f982af000201543fe88550136088c0ea83330ea20a0a04dc007013504fe04281c9029d01e603c81c9027e053e4db828c827f1d0c0354079834201e2095c0050056016c10780e104221a5410c86750192032c337816b027e494c8eb82d908b6057c112812b037e0b7c24982db0aad04fe002802b00b608648eb82d9295604aa070c00500b60382095c1f902e204aa097c6750cde1bb48eb883b0331038610780e1005607ec10c820d08fe5a1406691d7008e0b62070c02b0cde17ec2cd849b0d92086410885e90cea1a540e181c90e86123c14881ab2a6a0cbc38e905f331608d2059c049233a15fa02dc0fb000900b699a824a802f001407d858c800b016c0028017005a35740208079810a01ae2f783ac805b016c01683c9000a00ac36386c900ca00b402d81fb0212162400b85df091e06e40b587f1039601ac11a95f528120d4408c840d05c20924118869e80d7016c002802b03f61b2401681b90bbe1b1c03287f131ea123c08485892891019609783e480b7184c0324033a73e00ca016c005005a00142ef805b00f2016c002802b0d921b0c28f851b0c32145427b801703f201ac105844b0bbe196cc4e81f5010a01440e5814f0819016e28d800500561b2402d81cb0a3e145427b844b002e07e42ef8619016604fc206804b05be07c432d94d9049e4d3c070413f800a177c01586c90d8607e438e813f0c8e3b6c10a413f827e31aa059c02b0d921b0c28f851b09ee112c10580b3029f1c740fd813f92624dac017841502e20d2a059c5df03d603bc28f861908be103416f805f24be053c47a8225046d016e002802b0d921b1c28f851b002e165c02d99b103e5005e002802b0bbe18648bf801700ca1454233806b849e4d3c11d4065800a00b630c802b020e4e7c10c4017800a177c97d8399003e1864015919d231e17acbbc80170a3a16540e1810700d6086200bc0050bbe46748c785eb25f601049658009872e00b40dc40058572133c00480172b2a005c08480050491005e15c80090a361b5c3d384d9000a1d8438c400d8d1e0042002c00901de002400b851f00be0ae42678edb08ce11c428d86d70f5a214437882cb0e4e1f943d386a908ca01947b480050362003414940658e4e133c13484dd12d658fc15383f10146012c3c54017801203bc15c84cf311a084a004c2b9020e019400480b3002e230c106813f007e11ae0e183c9805a253a01fc4cf231e1fc497d804f0de209a41e48287007d0f262ca81b8827f133c8c786610e4e1bc406e80632dce165403d401780ca0ae426780b322fe002425692fb009e) (q (ReplayFast.packedGroup 6 0x684125413185b2177c089d1d7040d03a608980e900de00042cc806b08ba1c4c16c85df0cde0e6409880fb092a1144084817718ea1a4c34a82890e0e18fc47a86b909d21f3c307835c82630b642ef80ab00221a3c0ba862e822701ac04240e980d60b642ef80ab022603a48e788eb010903a608987310e7201bc000859900d61174389866f073217ac50c80e90a7e04c408488490c0e146c4df88ba826311440a4849481d30cd447591d9037204c40744177834e11da089c06b05b2177c05580b3ad62092a035c2d90bbe02ac4e387ed02260424035859908a2069c24a406b81664fc4035411382260b642ef80ab138e1fb4389866f0732068c2078049019a146c2f7806b095e43741ae871d2c3a4e9c0c681770fa20c448eb824b03720a9c10383d92dba16140f18747261e1d8c08c853a82ef0b642ef80ab138e0334035805f039205dc17641a382260b642ef80ab138e1fb403787130732068c8e79463034e125423b81b70e6a23d41a98c7503b6017c2f481c90a26503c0e18537023e0edc0e8812109ad076e3e883d90f5226320dbc1a305b2177c05591cf05ed069e07d85de8347146c16c85ef0a9d068608493350d1a18ba0ccc39f070e09e410440cf81fe18c431e800108ee042422a844f019d05b60b68455089e3a6412f8ed482db053c12f86ff2029053e76f845121f904fe22a844f1daa096475440cf9d0e098c76a40c79b6a097419240ad86aa0e540fb408788ee042c0844077aaca22c446485890e1225642b3845304da4122032d0a308a642aa002c7cf00bd000600280f900010016063814f00ca077c0438317000a09ac2244005800a02b403b85550caa471c0004087818e01941ad843b00ee1af411f8265107e231404384f70c261c3434380cf09c61b5a043c0770d5e031c032835b087600142aa84e3249d01960028001010e019403b8001287e1abc002924f239604143cc40cf8d5e001425c851b02120f0c1dc8f6705fa03a2032c001027e033c032814f018e1cec1298005077a19445008001092e05a20a7c0ed0001033e00080cf01da076a069d3d9001e4632067c001020a001403b80010aaa195406791c708e63ffc13c836280ef019400280c714020004015814f015a155431e82d308a221e4400816d0332034c02a813f00ed06668e082dd08e6082c9ba416d80560b4c43c880108a209840b680d323820b74224820b1ac905b6324813f092d053e1df8261060904fe10582dc825708bc34f886d0a3e166c8d9406580ca1aec063c005000204140e9855480cb0194357812b018e493a095c065000a155415482ab05fe229430980c70dae03a425c93a0818f0aa415584e280cb00040fe802b000a0194043c1050aa90196000826103a60bea011c0230d261ca43a184e88047184475187430c2613a47518728800b000407c8005005600040118065010e030c02f877b00d60eb40fd85b50bda031c3188703021d031eaa682d123f6002c31e84610bb213b423f40c3809e199caa883d0810f008c0028065000206ac3c0808722fe013c333822f05ae1fcc30098b70859021e180952b018619640434065810a001401586c70d92019400085fb0bce4a3428e84cb1a461704a1f8301059a45fc11784990c02184475193688047001401586c90d8e198c063806502560c040a780230bb2002c09f871511ea18c4381808505ae18f209fc00502560c040158001018e1b1c3648065029e008c2ec80b52a56041409f414f8dfe052431e412b800a00ac36386c9018e019400092fb22fe08bc170812b029e0524300414fa2ea02d4a95813f02931474042413f8fe633ec3e682a0825752ac002802b0d8e031c39e862702e204fa063c663000a000406381d925f645fc0278221045e0b8439b955127de3afc28d9779330618041b6827b1df250fc0af88e509b61502063c663000a00ac00087a9018e008c37f810f820a18f2063c30103ba15bc2ec952b0d6a02dc05a82dd104219d433f823881870c040158087018618f437f80228187147c16b9335291d021e31886010d1a00f628f810880470d8c13083368013520c18040058186197c00486d5025600f400280870846042499a868d0045021e32f80090daa00f429380c70f5a001409580c3010e1f9400093d92da239ac8d794230b2e1e9c92a810f119605240a78609068e05a60828548829f165c2939281037206240c5919511c60f2c4ad41498cbe1d0c0a441478e02008a099c18901a346544a640c3818e197c004800127b204ac01e92fb22fe0884117873701da030a004c0c7025600f432f80010836109c007810903e207d43f88221045e1cdc34680ed001203443e880a706cd04be42b84f081a31a3406881e0818f00f436b8427096a197c8c6812b000a000406386bb06d607c41178668818f00f436b841b021212f425a865f0da64634b0c97ad025600140008133025e1a6c063412f800204bc11080ed0d1a0d9c1f4827903d904ce084917f0d3a04be2a48455004504ae01e865f2336106c25684b5067a1eb4ab985271ece17ec2ff8f67072601ec156403d800a197c01e918f085e10a400584b5097a12b417f80c78212152400786bb08aa383c99a8022807b00f4056c1050001021e21c82cf04a610ea01ec001007a02b416e80050002197c25e80a9033e03b489784ad2266031c04385ff02d1) (ReplayFast.packedGroup 6 0x64a1f814d083e03a42b0886500f203b411486af04f626c2074c009003250fc16e8099000203147b380f9330503162fd85fd073201c4050838f0646140c10140a18672140c121405b88f2140c0c1837f06e60ce2011c7750d2614ac3d2400989ee006402d80f901da03fc3e880a100121e843d38023018a08ac18440c5800213dc23b865f27b2466c0a3846c80475b4473580ff000203e40e185fb09ee0164330886d2ab64f6436a94c306761f94220878b2b1e063449a82571e8e1c047a5400989ee016c07c80ed01fe02843e886f7018a0024052812a8013016c00c80f901fe13dc3e8800101da028437b80c50d0e070c2cd81c90bf60c041ea81dd13ce008c63a84750af2110400481ab0b9a1c749998229131a233418782eb0f160fb420183a9058a65a426b905f02421492011c4f700b603e407680ff01420c044f387d10dee031416e8659003203e418081dd01fe00041ea81c90bf608a4011898d119a06ac9d388d3060e0bb420140c589ee11dc05280bb8d8218c2052c1d922fe4f7c97d866700461fb2050c59b2d0a15449a39175248e03a4436830080b713dc00c81232d0a03b407f9395225600042e385c9091245d41eb805f05461bbc17184790a120fe441d83ad27b2491c92e40198b6a17bc2f4801900b6048c01480ed272901d603a83ba80b717bc00c85e900b600a2044c00100ea114409440759e4e098c853405b8f5a17bc00c84f70bd216d409193fd272a4e7c0a9405589ee4f6427881228053042404485070699006602d80bb02f21eb400c81050bbd00660bc810502f2040402d87ad0f5217b42f793df0f1e000401482632172429c05d8619081a3ea40c9812d171642241b98b7d06ae0fb400c40298bde17b42f4805b0f5a02ec9ef800104c6429c0948029000e0314052834d039606e42c0816b12b2087c53140298002016c05d85e90f5a1ea413190b90bda045484481790bde03bc7ba80a1025201549ef90a70b9e01d45d88b8b311600a203ac64d00b6098c2f485ef0a620684208802912fa090a014c70f057a00a41b980750ff2211c18d828e83430d34402845312b105e63d6805b0176035c31e8179045a0b720bcc5ed0bde016c05d863d27be000404f826321f205e423b854b21fd05e602d80bb0c7a074c06b405b8f5a17bc02d80fb01f2030e24a9559036d016e02d85e90bda17bc2e785b501862e2c11a824328961b2445688b110be232425093c70e12120408486dd27fe0ce2061c1a10bd217b42f781fb0d92072c2f785cf0b0205e408c80c282f30304a25940711ba22b424785ab10be2ffa07bcf4f1d123d4423b854a80b705e407c81790f5a001c0df849500d603dc02d849e837f17bcaac80fb036f0a9485641798bd217bc0bc81fb03431eb479681051ea505e60d08179036d068600381be82f3512c4558581000e17a42f780c3034206e4247817900020e141b9849f16f2071418d8b68838b17bc2dc86e1080d06fe0db944b116e21ac2c080c30bda17bc0dd814303420a4418c8b69287665345bc41b78bd217b40618119036e2ec42f781cb0b1606820dbc007056e0304c7888068343173c30588b111921b24b2581b712b1030e2f685ef0186072c2f485cf03422ec430588b111921b24b25870d036f1b7434387ad00fa041402e41a18bda0742061c5e90f52068408282051eae3bc43d6853308c6030c7a741a18bda17bc3d685df27be10320bfc0ed02a7039430c40b982421774a5f8907104e02ec491408389d202140d0800702fe0424030858f06aa060404182b103920a3405c82b30826048406288e081730684003817f0c1e184c308810901060ac428384fb254a02e41b886d71086275435240b98342001c0e4831f0519020e0e2840f02fe01841aa81a1000e0724146851d0bce0604084858f09f6020c159918f024206fc47080bb27d2054c265408382fe01840d080070c22020c1aa81090d1a13ec05c81b7038f1e0c33596210a4e14742f385ff304e120c3ad8867025e64542bc844300360a5c07680e52dce10dc26586af0e31020e0d080070392020a0e2c1a1000e072404181a1000e14742f384fb017206fc26395550192032c00087e9253e10d20dfc17f00c20d540848483036f47c41d1417f8342001c27d85ff0172166c28f817f0bce07240db81bf03a2149c20d9621109219ac3c1827f0c7e0b9c9a584870fd106fe0d080070172147c0bf84fb039206dc18881c703860d5414681e101760cc400881bf081e224c52241bf8132179c28f83a1098e11dc356924e82ff070c0d0800703920a340bf81a106aa001c0e4828d038a0ac40f081d1017202340df41e18296164c0c085f90a46659409086a306622064470875f0022227c20780990866161a0efc687096d07160d08007018a0ac20dfccf5074506de0d080070105069e3018084834314140d041a3813a00020d0d0db04350636272827282ef09747f3405b870a016a0bacf6704e6563c149414984e6563c1ff41178c7e1c1c0e240e98cf219d427940b3964e001c0f7406b8bbe01ac07986b680d71c4c16c85df01560e64037800100d611740748049019a12fc25793a7010a072405982f509d20b642ef80ab0092033438981170292437492981be81670b642ef80ab01d20124066806b0e2619bc1cc84e9022e43740a488490165052616c85df0156)))) (q (q (ReplayFast.packedGroup 6 0x264ada400f8cc2556c36a93350e3100269ef918f096a21ca002c0050042002408280f9059900160108005001e074c01b80050a3600d41cc8021001e2a6400086cd0d9e000c004833b08ee07c426082210256172c033859b03863a8c3aa87a7316e0e6c08b818d004e04747a240678a36003c19d800300be1e9c51a8133037224349f0843f135e497c35f403780420014007810501f200dc117869e806f0424004868d00d100d60108005001e2a64004992d29c24bec0338021000a003cc9694930a360cea002c035000a524cc968037020a0cea01bc035000a0064b688e6b0cc21d0c97d8a99325a016401b80210012019e0338108800b00d400281e905b9001601a86610daa016400c83990fca5b447358743006e2a640008021001207c4110822f000a01e42cd808730465f8c7db87d1135e184c1b6847b2bde15e48ed8189061a09cc0e7906904ae3d12043c0350cc207c41178a990c2611da03ec1af03621c1203cc1f1045e00840048109085a019e0828078800b00d433081f1045e006402c96d11cd61d0c01b8a9900420014004806702121484216807880cf00d433086d500b200641cc87e500ce1e9c51a4067806a19840f8822f04421b5402c80190fca5b4454c8133020a11dcc1187f1037100de02394e1073260aa01ac0f9001205a4010c0f90032008415d802101fe0004004810505fe02d4a41943f00320c94063825d1b6e3d9a010c2dd00120084081822d0c79008600c9483075a0b74105943f006a00240008037021e212c11794ab020a01f4010809f04c63f0473a82c708d223349d3854c806f01641ea4035801200648eb952b0d6a55f43c0935d00b200d431e83d50206000201ad57d003254ac3c086b526ba01648ba80b7016a505c0028d1907fa23d416e800b23ae00248cd886502124fa408180010d1a00d412e8db8800b00642fe806703ba520c04380a90a2a040c0848001000a1ad49ae805907aa00dc3468db904ba37c2002c0a90a2e03c40339483287e17f400c84f50aee15ac4c680048153019ca41801901da50fc2fe839309de13c4376856b26b9021ea1f80e701fa28b2033c0f905ba0024033822f02d1019e08282dd0bfa0024166854903b208b43308087087a4d1c23b833b0ad2139c3d39827025644bc6568066810f05f40344079800201a407b82571d5501a612a8f5104ae41e200dc2e129510026034801b00f25b447358009021213dc28385010052021c3e891d5038101e6054801b00d2002408480790caa197c07f8001016202ec228900904a241d205dca2b000102c64d380008153006c03480090212198403cc6d50d5a4f6427b85070a02021c07684f0803701a40048109003602c48ce80a9017603fc03c40bbab7e0f12058c10906020874000832b08a211543279973016102a6117822d00f3000409f86d9029e114412c90748037006403c8059003654ac35a87812afa4d7200dc01900d201e4004801b138e0eb43328d75000200b44258059233a042416e824b287e091c3198507005203143e88f6d131a17349d38741079e0b043f1818b0b5e0f345f5407980d20024084801900f203d405591d70002271c1d698fb005a05b203cc069001213dc00c856f00f24e7c2ec952b0d6a02dc3c08cfb26ba1f442b581b280f301e4034800909ee006c01680ce80370424280850709ee002c00d80b7074a021e19f835e80f7006403d4079803201e403dd483075901e6034800926e2002c8ba86c1005a18c2034c4f700d209ec03c807b22ea021c07c80ba810f13dc034827b00f6049c0048019014e13241d9945c80f701e427b80690012003c03d822d01f2003c084801902161fcc05383ac80f7003c8bf82c30c6a021a03cc4f700d209ec004802d001e08bcaf382b480d3002427b801900d202a403c85fb0d3e08bc0078f6705fe06a4005842a80f301a4367800909ee006405e807b0bfa03a403c808f30de171434d880301a503a6ab981d3001d02a6367800900d249dc0018019019203d407380cb2bce00044d8800f018a3d9a034c6cf003202a403440bd80321b3c05440698f4e01a2053d18f0e6e4bea03cd9a509066242034c069001213dc03c807b334a120c2b580ed09dd01e600c806901fe0004062800909ee1f442a180f9127a01e40538059334901e600481090a0213fc34686bd129e0bbc3728ba1094501a600c85c50b7e01a454c8f67001d01a6366807900d2029e17f800e80d303e436680790b9216fc2e286cf0006002427b80190f32463c97d917f044228d44a2982701da01ec4f78dd50fa2029c143871b00d218fa03cc5c90b7e171400c8009021213dc0c780af221602d48a0893d001e1fc428081b90fa209cc379958f126a09040c1400989ee002416e80990002031403c800f045e11dc07484c10256172c05e811503861f44c5b818f0f4e0634ac7811d13f104ae007822f08ee1304333833b003202a412d411581d2002403c800f05ba026427b822f08ee4bec00180bd0b361e9c51a99a0817b0b7404c84f7001201e4007822f08ee03a425692fb0676000c05e912f304e496425540bd85ba026427b800900f2003c11782210002000c02d80bd112903a60048079001e0b7404c84f7045e11dc97d80010006006407c8c8d2ef21fcc6918485075a20ec170843f037a530c02d407980120b7404c800309ee) (q (ReplayFast.packedGroup 6 0x6d403b8108806b005c01095b700020b8c0f4802308f2001400184f9044a003435e803303721fc401a8109231e142c03b4035800211e417182690d0e167c045858b004a5a1402d89588067008c00280030e4e1bc400687a10042005cadb82690caa006401987e50daa12a41e4819f0369008e00280030e4e1bc4006801903861f440ba800d0042195400b8019000a000cadb87a7039200c40fa80230d26184c08386110fa2070c26c87270de21e84112820b04d200d40098053088246fc1a280370daa1514aa1809a806f0cd4157844b000a000c00084f9004200343c786330d9a5474b1982f9052a14bc484870f051e2134427861d0ffe1fd441e98dd0e56185478440358f161f9408b40318002013c0259511014624144164023800a008400b95b70006184c083861103861c9c378800d0caa1a1c007970b13565b9c33c850f00c600fc6ad8798802f003400180050ac9000e00680210caa005ca70839900320764a9c80370f42192c02380030ca6042407980e501f600144d5869729e619e473580c9111225344f7806d10c258fcae58851021a06e43e880230a0266147d2913102e210040334023ab120bbc27f83cd06f5005e00680411cd60034010970b0007003401080030d2654e408d91cc800703cc07d800d0042195400c80310006032426084b10d9a032c63a80432a7253843258035002e008c01b80d10321010e018804182360032018c005001a008432a8031008601041cc94e1045615ca018c031082d0106072800d0042491cb7d80f3000203ec32a80050032442c02094ef008e011402885cd0f4e08ac3028055038607243e8814900920ffcac48359108228a40388323039a0794200816e8093047c1db81d109ae1004090834880871e840064041803260aa010c00d004203ec07980410ca6130421880490cbe1be40218571087e50ac2cb80190aea60aa020c02101e6001407d802988ee0424014804100ca3ada020c44f08aa3ad2014c47700520422016c3bb02ee3c9a010c005004200640eb800c80430034330802d004200343d3802d000a010428d955b0e321d8426c4041801a1e9c3d08041005a00c4330800504d2006419d847706da041ca49839900ae067c1794057873206bc0dc859f2476264a020c02d00620034330800504d200642fd81c30a3e166c19d87a10f4e524c0f880990eaa11dc1b681071d46010412d86bf015e0a7c44a81908083524c33086d513261f92016c1090d1a00b2019c1ad00f900a685580291d7100b60028719003200b44bd80050e320e640068005003238d47b3402d801a0014aad871880531144852400d80660014014802d0282010400c800d0c32007c04c800100ae03bc034805d017e098c71d898d24ce64f2034c619003e1ad403a805e80af1864103939f020d00ce0168057000a00a402085df0cca186428f833b040e07c49cf96fc805b015c00c8005005201042ef94ab0e3a00b430c86872b6e0004094806903921f4428f86111db6035c08380a50a8e00cc8b5853d2262135c27083a902e21492034c0570032001401480410bbe52ac30c801f00d252a4028805f29a601d61c482fc80d3001401485df2b6e015c00c80410f3e52ac0168619003e0e6439b93df00d2041c01989e70b9a06bc0dc859f121501a600280290c32177c02b86650e5e23d41cc8019008252ac00f80ef00be01a40ed8d770af643dc26e406987322332020c0050052177c0168619003e04248ce807500820504adb808901ae0064309838900be4cd417e4057800a00a403d86188083113c22980d7020204a4000402d800a00a430c85df003200b41d685f70b8e1dec6ae87f3073a660c4a7851d231e4a040dc402d800a18642ef866f005a1ae402b83a10081015e00284a7014e4bec8bf80410e5e20ec04c86110eea3a8a016c0050bbe00642669983014d00a600280fb01e6039401480c9019600b416c82c300f2021c03481c30376253c0af8f6900ad01a600282d902a21e7c11d801b0cde01a434281872cd607fcac4809f107501a63cf800505b2054400d866f00d2156c3ac87e907620c2c04fc7cd3151021e002802d0032021a03cc005005a006403c8087875a17dc3bd894f00d101e603c8005005a0b6452f864b01f600a416180cb019219bc00d872f10761dd433b80a711ca35a4316846b0ab501e6016800505b203ec01480cb0032005c36d80e50cde18ac3bf98a9090a057c2629335225e1bdc3e887c9037220dc8db4067a2620a1411182830ea20752016c02901f600642a7802901f603940648127005a3164397866500ce23d4c3780f3000a19bc065864b0d0e271c3f694ab0586006400b871d081e029c06580c913620d3cae0898d111203443f18dd50516500c89883a920be4a242d285dd0672085c1fd81f680cf03ec0028112805b03ec0028131000a00a4064812701f6019c257802d00d6654c4934067803200a407d854e805303cc07d80050032030c01480ab138e556406691cf075a01ac35b80490b3211440848051124d00a6002952501e6000400c82d90db6011c03382e3073260ac3bd8029038601a6ac782730cd900a600282d9008e033407d80290185019e00282d90cde00643c085f700361a12014c0292d0a048a01bc52d0f4e28d42754035aa72538434983150ee9009e3028553089e15b4a948fe68043) (ReplayFast.packedGroup 6 0x3e14d868a8017000c042800309d2003c00387d10106004c019800b0032003c17783c10706001cc569071064d004e3e8808300161db41c185e30032001c0e480130d0e00540e88fb10e42161481481d51de6239c1e08c22802b1f44041800b0bc6005438e8020802b072400986870029004e3e880830016004c1c185e3003a1c840e88021a3720464998882311e65e6a00ec517049a1844347868d00225bd4084401383921f44041800b0bc60064003871d002607447d897a903a9004e0e48019003a1a3c34680110026042200ec1c9002b1f44041800b002a28ec08c85b111d6103c00e808d0211007651d935911e2221447391730eda0e0c2f18019000e163c779855d0ab211640b8923703a9002e0018019000e007400581e709d2210c00a400b800e005400e84e910860724133813d0106008427486110c1e005400e81c9000e210c133814b048a145c2fd800b074e507c4139143254e074404681090d1a071c6148270801700543ac8083006e0a5c14c80230016122c9ad812f0ad61bb43e2875b0eee442c0f58e0f060100de95b830b26b60584011c8590045008600e800f000e060c019800f000e020c00a802106420f6cb9a879d269e4932010c019001e51f4177401d801e001c0e48021039200fc041801509d200e400e81430e7e00dc31081d0806f001c041801d0756178c259814b05ca04848fe806f0045007604181590a2e007444c808d07de164401b929b021100fe00c81c9000e079419481d48073001c23e832904cd00ce0e483028033070c00c402186060ca419140198182005400780e100be0f7c0b2913700c1003e0108139000613a40e180030106003c00c95a9021100660018083001e006436289a88033147c00a87590006020c007849109a2001c06a84fd0686079cb9a83e707b60ff4b4090f504de09d483d934f207d003e00184e909a217ec00785e70fa21b9c04180150d8e0e54000802b2f5a0f8cb9a839106f2233416e822d01ea1c92007c01901061f4400383610386003c24740198032070c24781c905224a9c8fb8312803313440e8813707f2005400381c3091e0724148803720e209c4b9a83db07fa0e0200ac007002a005c018801903a21d3c29185850066020c18f8721008607542fc8155265e0c74414801110f6157c09287630866077c0844035af2600fa00cc04300620054003803500724cbc00c4039905e240418f9235050500d601a81090b1e1a3400a874f0086005c01887d10106178c022932f105221ec3b1871d2372046401c4045800e0062021c1c9002d0106ab6803f8fa2020a01cc395104900de003840b052100d600b81c902e6026401a8023010500d600b8031002a00ce3e88007063e00cc997882f120248d40e482828067001c0e481d48063070c00b4023872a0002010c0030105006618f81d4802f000c04240158006001c00a81c3094900560418017002a02cc0c0800706de006414292ef02964c9cc608445260a209c8b982010bf60dd48a192a7057e149c2f298cd04ee1e1c0ca851f00420cc48ec841b25d22124008813504fe024a010c0830166001c00a8181264e209c61483408033001c0b581a707c2111200bc0150166060404185e3000e042400b844525de1624499850b050a23f4457955f0aba21ec988868d0b06639c22b82bf0e3a1c8c20792830401005e08480b3000e005c8f882e8802f005c28b801501660604041800706de179c0e48483050a02e499382bf22e620bc4809203319a0dd40ae8276802b02cc00383cd07a60dd404280150212020c3c3800706de0f848f882e9002e226401040178a2e001c04181090682111c2838404802b020c042800701660f341ba801507a61e1c1d3836f0b36005c19482010d1200642f3802305d21b9c189882b1192247a011d12f01c6107c42b4019874e001c05983cd06ea0f4c3c380850106005c19482010d120dbc1a08cf505d2183c00c8021857e0e5426a4019832a65a4210875b1195005e042800707c100560e480070d0e1a34084868f0022005417480b3050a33d41898341104e450c953809922a6074200ad295002710f425b400f8e96055a006c211005500160d2820c800700140018013002a003c267917f004256dc006869f2dba473416581b4802b003c00180050026133c8bf80212b6e1c9c378800d0caa1a7c34c91cd0b36147c30389be802700640068003000a075c0068fbd001f004c0068a43001d004e0068017001e556c01095b7044a000c32a8005003207d41cc9573020e14447b38c170071003e00687a70042005cadb8003000a0064011800f002606e4018803280270034002800304d2005c3d08013001e005439386f10f4e0084adb80010fe200bc051803503d229b201ac65503ea2104153402f809e1e2c0a24015809626bc342400f8026008c00280030e4e1bc40108017044a56dc00680150372056c007859f08820a2c2be89af06fa061a007c021002e08940118005000656dc00a81b902b61fc40b5800d0caa014c3d384d9000213e439386f10416463c37d864d005e01cc3fd8871001e124420c817b0145003e343800e8027008c01080172b6e000411282e303d200d400981b9002b036c0b183c88027005400980212b6e000423c8005000613e439386f1001a1e8435e801903761fc403f819100b617340a294ef0952))) (q (q (ReplayFast.packedGroup 5 0x2904005939f00e9005600180830222028404e8a408023000c04186c7059a0c0415181bd045e006c359870107ee025c88240098006020c009809500b60e6403980110d521aac3578111013a1c940e98059030a011425e806d005e062c010804900120262008c05f00ba0612007c003010600340078011002a00ec088838b013a3cbc85982570e16021c8284015801a003c008805107c6018c3548075099e03641254011801a13242ef8619040e45fc9cf809e801f000c04186c7001e1324691861901ae007c0158e3b0046041c9cf819b0716028a007c0030106195402780650222133cadb80010026027409d8f2e801b000c041800d01f2003c36380f301ca0004009801100ea002c049809d038601a406a8f77009e3dd2007c00f01f20034001808301e6039400980118006020c36390ad009e61bc04e90ae801f000c04180cb01e60394000807300260254285850100fa024c241986f011e13bc20e87c50d61003607c800301061b1c006800f09821a34858400f81920044006856d001e00a2008d5cb22ea081a007c00301061b1c006805500ae0e2c04a8027001e0044a9c86912161003e1cc80c9019602040f580250f1614b414d800f037a0054a6d400d8192003401c80f90006020c0c284c10d8e081c8ba80e5209e3dd403a826f1df219b2006c2dd001a13040798028801b0b7406480cb040e0034035917500aa56f480283fd0c3e019c06e80748147179c050c07f0a160444005406b80d603cc02d402d889a00b42278562813f00e4083409b82ce026c2be409d8dce024a01bc52905ee01e200ec0370039026e3ac84e8808f011c00840998a3206e2005c00b0141025e005848c812b002c1bb409380160ce2048c00b0479023600582228117002c10b4089801607da02ec65f00b90016001844d28d2001201fc519007d007600e8048810f1984032407f8016090a03ec3950716090a03dc00b046901e6005849e800f5cd4003404780160cb201fc535007e011a03bc7590bfe0faa03ac48300dd01c602a80530055001e005827d065e001c038807380aa0002038c1c9093a0254008809701fe040428586910c2e42aa037c53509dd01b6001809080d3000c05640678b4e18ea032c0030679018e001896680c3000c8c6405f8006493a02ec0030da5016e00181a280af000c04e405580061172029c0030dad014600197ac809f000c503404b889610ba024c47b0211011e23a8108808b106c0844043883e042201fc515021100e604c8108806f1a4c08440338d2a0422011c46f021100862208108803b10fc084400784ce001c53c40198606001c540401580065142009c38b0001) (ReplayFast.packedGroup 4 0x141c27b863309121434037918d11ea05fa007c015001d006632f9619231a037a00ac003001a020a000c0010f8500260008008802700049ef40118002527a007c00100f5003600080530339002e898808d063e0242004c33500e1001614080368003000428e80168003002c0028009001a000404e80930a0201441f18f55070e095c12e907d010e4042000c0030106001400480010a16140407081c90386006417783b502962702000c00b0006020c002800105ba0144009838b07c603ac113819880170014004800b0006020c363802b0716024c2809160801700140008009001a002c1178233000618f404185010026024a005c6170011001600b8483000200342f3928d098e197c076806130dd000600184e90062001400680090022003400180830012041c000807300b6004c034800f00160a4c3ce83c70121003e30c800f01ae4e7c0514011802213242ef800f2772199c2f5804a8023002c26795b70d1a1c62005c6af010e017c02e802c800b000c3e687c700121a342ff800d010a179c007800509064dbc263856b0886197c005954f0e31003e1b28618800b02140e48009001a00142808093065e0062005c35d3295002600680030106003c16e8039000201cc009800909921fcc69180450086417c008943f0996179c03e80150dba)) (q (ReplayFast.packedGroup 3 0x1436e80010082024a000c01b01161bb4377800f0036022c009807f000a145c008800f0b2a17943e8800101061b148b18f872a9d004e3018016802300d482f4005802e072400780170386022401e808d0042146400d808b0006020c362800b012a007c01180470072007429c803f006600643948015005618fc012801300220012012d79700ad008e023800f007a146404186c50bfe00e400e8539007e00cc00c87291ce63b64194809b02e201e47e0804d002201dcbcb80d90eb644d200fc00f0d8a007c0494021801e005c00180830d8a14d404981c30112007e06a89a88017005c0e4800a8037000c0cb4015801e) (ReplayFast.packedGroup 1 0x6020c006800f0036022c005801300fe00043e8800701061b140044001801e006c045801300fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41866 : (runProg 6 (evenMask 217) (s41866,get4 s41866 0) p41866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h22 h23 h28 h56 h60 h64 h72 h78 h80 h87 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u56 (R u23 (R u22 Z1205 22) 23) 56)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41866 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,Z7457,(R u1 Z3 1)⟩,⟨Z982,Z4512,Z982,Z982⟩,⟨(R u128 (R u80 Z1671 80) 128),Z5263,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6356 u24 24),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u72 Z173 72),Z3654,Z7623,(R u72 Z173 72)⟩,⟨(R (R u23 Z1172 23) u24 24),(R Z4914 u78 78),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨(R u45 Z1892 45),Z5593,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2616 113),Z6694,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3886,Z7834,(R u80 (R u72 Z397 72) 80)⟩,⟨Z1397,Z5023,Z1397,Z1397⟩,⟨(R u56 Z2055 56),Z5710,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2846 56),Z6941,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u45 Z622 45),Z4192,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u22 Z1528 22),(R Z5146 u78 78),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u43 Z2243 43),Z5862,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3141 109),Z7141,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,(R Z7503 u24 24),(R u65 Z31 65)⟩,⟨Z1016,Z4556,Z1016,Z1016⟩,⟨Z1771,Z5290,Z1771,Z1771⟩,⟨(R u113 Z2506 113),Z6442,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3719,(R Z7665 u24 24),(R u1 Z195 1)⟩,⟨Z1292,Z4936,Z1292,Z1292⟩,⟨Z1967,Z5615,Z1967,Z1967⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6794 u24 24),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z472,Z4082,Z472,Z472⟩,⟨(R u28 Z1425 28),Z5056,(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R Z2096 u120 120),Z5732,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u60 Z2958 60),(R Z6971 u24 24),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z724,Z4234,Z724,Z724⟩,⟨(R Z1568 u78 78),(R Z5166 u78 78),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R Z2294 u124 124),Z6042,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u128 Z3186 128),(R Z7229 u24 24),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3531,Z7554,(R u65 Z64 65)⟩,⟨(R u23 (R u22 Z1044 22) 23),Z4604,(R u23 (R u22 Z1044 22) 23),(R u23 (R u22 Z1044 22) 23)⟩,⟨(R u107 Z1819 107),Z5352,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2522,(R Z6486 u24 24),Z2522,Z2522⟩⟩,⟨⟨(R u22 Z264 22),Z3823,Z7701,(R u22 Z264 22)⟩,⟨Z1316,Z4983,Z1316,Z1316⟩,⟨Z1988,Z5646,Z1988,Z1988⟩,⟨(R u56 Z2745 56),Z6848,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z507 u78 78),Z4119,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1488,(R Z5078 u78 78),Z1488,Z1488⟩,⟨Z2198,Z5762,Z2198,Z2198⟩,⟨(R Z2996 u124 124),Z7005,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4440,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u23 Z1586 23),Z5197,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2322 109),Z6094,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3237,Z7279,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,Z7600,(R u65 Z118 65)⟩,⟨(R u22 Z1114 22),Z4672,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1866,Z5376,Z1866,Z1866⟩,⟨(R u113 Z2555 113),Z6588,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3866,Z7782,(R Z352 u87 87)⟩,⟨Z1342,Z5003,Z1342,Z1342⟩,⟨Z2022,Z5674,Z2022,Z2022⟩,⟨(R u56 (R u23 Z2794 23) 56),Z6886,(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4152 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1510,(R Z5126 u78 78),Z1510,Z1510⟩,⟨(R u107 Z2226 107),Z5797,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u60 (R u28 Z3067 28) 60),(R Z7070 u24 24),(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨Z883,Z4474,Z883,Z883⟩,⟨(R Z1619 u87 87),Z5245,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2338 45),(R Z6302 u24 24),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 (R (R Z3316 u120 120) u124 124) 128),(R Z7423 u24 24),(R u128 (R (R Z3316 u120 120) u124 124) 128),(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3403,Z7469,(R u65 Z19 65)⟩,⟨(R Z988 u87 87),Z4524,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5269,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6394,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z177,Z3675,(R Z7639 u24 24),Z177⟩,⟨Z1255,(R Z4920 u78 78),Z1255,Z1255⟩,⟨(R u109 Z1930 109),Z5599,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u60 (R u56 Z2633 56) 60),Z6725,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4052 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1408 u92 92),Z5030,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u56 Z2063 56),Z5716,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z6947 u24 24),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4206,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u22 Z1533 22),(R Z5150 u78 78),(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨(R u43 Z2247 43),Z5978,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3150 109),Z7165,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,(R Z7507 u24 24),(R u1 Z36 1)⟩,⟨Z1022,Z4564,Z1022,Z1022⟩,⟨Z1778,Z5301,Z1778,Z1778⟩,⟨(R u113 Z2510 113),(R Z6462 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3756,(R Z7671 u24 24),(R u65 Z225 65)⟩,⟨Z1304,Z4942,Z1304,Z1304⟩,⟨Z1972,Z5619,Z1972,Z1972⟩,⟨(R u113 Z2708 113),Z6811,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z480,Z4091,Z480,Z480⟩,⟨(R u60 (R u28 Z1429 28) 60),(R Z5062 u78 78),(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5741,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2965,(R Z6976 u24 24),Z2965,Z2965⟩⟩,⟨⟨(R Z749 u16 16),Z4248,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1573,(R Z5172 u78 78),Z1573,Z1573⟩,⟨(R u45 Z2309 45),(R Z6054 u24 24),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 Z3196 128),(R Z7234 u24 24),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3555,(R Z7571 u24 24),(R u65 Z68 65)⟩,⟨(R (R Z1090 u86 86) u87 87),Z4626,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1833,Z5356,Z1833,Z1833⟩,⟨(R u49 Z2528 49),Z6514,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3829,Z7719,(R u72 Z277 72)⟩,⟨(R u28 Z1320 28),Z4989,(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨Z1992,Z5658,Z1992,Z1992⟩,⟨(R u56 (R u22 Z2750 22) 56),Z6852,(R u56 (R u22 Z2750 22) 56),(R u56 (R u22 Z2750 22) 56)⟩⟩,⟨⟨Z512,(R Z4128 u78 78),Z512,Z512⟩,⟨Z1493,(R Z5083 u78 78),Z1493,Z1493⟩,⟨Z2204,Z5768,Z2204,Z2204⟩,⟨(R u60 (R u43 Z3002 43) 60),Z7012,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4450,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u23 Z1590 23),Z5202,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2326 109),Z6138,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3242 128),Z7405,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,Z7606,(R u65 Z128 65)⟩,⟨(R u23 Z1159 23),Z4704,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1876,Z5385,Z1876,Z1876⟩,⟨Z2575,Z6620,Z2575,Z2575⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3874,Z7788,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1352,Z5007,Z1352,Z1352⟩,⟨Z2038,Z5681,Z2038,Z2038⟩,⟨(R u23 Z2805 23),Z6897,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z559,(R Z4160 u78 78),Z559,Z559⟩,⟨Z1516,(R Z5130 u78 78),Z1516,Z1516⟩,⟨(R u107 Z2230 107),Z5818,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3111 45),Z7089,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z923,Z4488,Z923,Z923⟩,⟨(R Z1623 u87 87),Z5249,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2358 109),Z6314,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3320,(R Z7428 u24 24),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,Z7476,(R u65 Z23 65)⟩,⟨Z993,Z4546,Z993,Z993⟩,⟨Z1742,Z5275,Z1742,Z1742⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6414,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z182,Z3686,(R Z7654 u24 24),Z182⟩,⟨Z1278,Z4926,Z1278,Z1278⟩,⟨Z1943,Z5603,Z1943,Z1943⟩,⟨(R u56 Z2647 56),Z6758,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4072,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,Z5037,Z1412,Z1412⟩,⟨(R u72 Z2079 72),Z5720,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨(R u113 Z2921 113),Z6960,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z665 u78 78),Z4212,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u22 Z1537 22),(R Z5156 u78 78),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u43 Z2251 43),Z5994,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3165,Z7193,Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,Z7533,(R u1 Z40 1)⟩,⟨Z1031,Z4572,Z1031,Z1031⟩,⟨Z1782,Z5312,Z1782,Z1782⟩,⟨(R u113 Z2514 113),(R Z6470 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R Z7678 u24 24),(R u65 Z232 65)⟩,⟨(R u28 Z1308 28),Z4946,(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨Z1979,Z5630,Z1979,Z1979⟩,⟨(R u113 Z2718 113),(R Z6820 u24 24),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z488,Z4100,Z488,Z488⟩,⟨(R u60 (R u28 Z1433 28) 60),(R Z5066 u78 78),(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨Z2169,Z5752,Z2169,Z2169⟩,⟨Z2982,(R Z6980 u24 24),Z2982,Z2982⟩⟩,⟨⟨(R u80 Z753 80),Z4276,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u23 Z1577 23),(R Z5178 u78 78),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2313 109),Z6068,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 Z3200 128),Z7246,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨Z87,Z3581,(R Z7575 u24 24),Z87⟩,⟨(R u22 Z1100 22),Z4632,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1850,Z5362,Z1850,Z1850⟩,⟨(R u49 Z2532 49),Z6574,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u23 Z314 23),Z3848,Z7770,(R u23 Z314 23)⟩,⟨Z1324,Z4993,Z1324,Z1324⟩,⟨Z1996,Z5664,Z1996,Z1996⟩,⟨(R Z2781 u120 120),Z6858,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4142 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1498,(R Z5116 u78 78),Z1498,Z1498⟩,⟨(R u43 Z2213 43),Z5774,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3018 43),Z7022,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4462,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1601,Z5235,Z1601,Z1601⟩,⟨(R u45 Z2330 45),(R Z6186 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3293 128),Z7414,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨Z161,Z3633,Z7610,Z161⟩,⟨(R u23 Z1163 23),(R Z4904 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1880,Z5407,Z1880,Z1880⟩,⟨(R u49 Z2587 49),Z6646,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z389 72),Z3878,Z7794,(R u72 Z389 72)⟩,⟨(R Z1356 u92 92),Z5013,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2046,Z5688,Z2046,Z2046⟩,⟨(R Z2834 u120 120),Z6911,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u28 Z579 28),(R Z4169 u78 78),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1520,(R Z5136 u78 78),Z1520,Z1520⟩,⟨(R u107 Z2235 107),Z5830,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3119 45),(R Z7110 u24 24),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z932 u86 86),Z4493,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u80 Z1654 80),Z5253,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R Z2381 u78 78),Z6330,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3325,(R Z7432 u24 24),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,Z7484,(R u65 Z27 65)⟩,⟨(R u28 Z1003 28),Z4550,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1756,Z5283,Z1756,Z1756⟩,⟨(R u49 Z2496 49),Z6426,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u72 Z186 72),Z3712,(R Z7658 u24 24),(R u72 Z186 72)⟩,⟨Z1284,Z4930,Z1284,Z1284⟩,⟨Z1959,Z5609,Z1959,Z1959⟩,⟨(R (R Z2676 u120 120) u124 124),Z6786,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z459,Z4076,Z459,Z459⟩,⟨(R u28 Z1419 28),Z5045,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨Z2086,Z5726,Z2086,Z2086⟩,⟨(R u113 Z2937 113),Z6966,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z694 u16 16),Z4224,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1549,(R Z5160 u78 78),Z1549,Z1549⟩,⟨(R u107 Z2272 107),Z6008,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3181 u64 64),(R Z7215 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,Z7537,(R u1 Z44 1)⟩,⟨(R Z1039 u92 92),Z4588,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u43 Z1801 43),Z5343,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2518 113),(R Z6478 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z244,Z3769,(R Z7683 u24 24),Z244⟩,⟨Z1312,Z4979,Z1312,Z1312⟩,⟨Z1983,Z5638,Z1983,Z1983⟩,⟨(R u113 Z2726 113),(R Z6824 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z500,Z4115,Z500,Z500⟩,⟨Z1468,(R Z5072 u78 78),Z1468,Z1468⟩,⟨Z2178,Z5756,Z2178,Z2178⟩,⟨Z2992,Z7001,Z2992,Z2992⟩⟩,⟨⟨Z776,Z4424,Z776,Z776⟩,⟨Z1582,(R Z5186 u78 78),Z1582,Z1582⟩,⟨(R u109 Z2317 109),Z6082,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3232 u64 64),Z7261,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,Z7586,(R u1 Z100 1)⟩,⟨(R u22 Z1104 22),Z4653,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1861,Z5372,Z1861,Z1861⟩,⟨(R u113 Z2551 113),Z6582,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z330 72),Z3859,Z7774,(R u72 Z330 72)⟩,⟨Z1338,Z4997,Z1338,Z1338⟩,⟨Z2017,Z5670,Z2017,Z2017⟩,⟨(R Z2785 u86 86),Z6870,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4148 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1504,(R Z5120 u78 78),Z1504,Z1504⟩,⟨(R u43 Z2222 43),Z5782,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3044 107),Z7027,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4467,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1610,Z5239,Z1610,Z1610⟩,⟨(R u45 Z2334 45),Z6214,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),Z7418,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨Z165,Z3641,Z7618,Z165⟩,⟨(R u23 Z1167 23),(R Z4910 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1887,Z5588,Z1887,Z1887⟩,⟨(R u113 Z2604 113),Z6676,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z3882,Z7819,(R u80 (R u72 Z393 72) 80)⟩,⟨Z1360,Z5019,Z1360,Z1360⟩,⟨Z2050,Z5700,Z2050,Z2050⟩,⟨(R (R Z2838 u87 87) u120 120),Z6937,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u80 Z602 80),(R Z4182 u78 78),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u22 Z1524 22),(R Z5140 u78 78),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u107 Z2239 107),Z5842,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3127,(R Z7116 u24 24),Z3127,Z3127⟩⟩,⟨⟨Z960,Z4507,Z960,Z960⟩,⟨(R u128 (R u80 Z1661 80) 128),Z5259,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6342,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3351,Z7453,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3373,Z7458,(R u1 Z8 1)⟩,⟨(R Z983 u87 87),Z4514,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1678,Z5266,Z1678,Z1678⟩,⟨Z2435,Z6366,Z2435,Z2435⟩⟩,⟨⟨(R u72 Z174 72),Z3656,Z7624,(R u72 Z174 72)⟩,⟨(R u72 Z1244 72),(R Z4915 u78 78),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u109 Z1918 109),Z5596,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2617 113),(R Z6719 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z398 72),Z3934,Z7835,(R u72 Z398 72)⟩,⟨Z1403,Z5027,Z1403,Z1403⟩,⟨(R u56 Z2057 56),Z5711,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2852 56),Z6942,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u45 Z628 45),Z4202,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1529,(R Z5147 u78 78),Z1529,Z1529⟩,⟨(R u43 Z2244 43),Z5954,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3143 109),Z7143,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R Z7504 u24 24),(R u65 Z32 65)⟩,⟨Z1018,Z4558,Z1018,Z1018⟩,⟨Z1772,Z5291,Z1772,Z1772⟩,⟨(R u113 Z2507 113),(R Z6450 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3733,(R Z7667 u24 24),(R u1 Z207 1)⟩,⟨Z1293,Z4939,Z1293,Z1293⟩,⟨Z1968,Z5616,Z1968,Z1968⟩,⟨Z2681,Z6800,Z2681,Z2681⟩⟩,⟨⟨Z475,Z4084,Z475,Z475⟩,⟨(R u60 (R u28 Z1426 28) 60),(R Z5057 u78 78),(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5733,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u60 Z2959 60),(R Z6973 u24 24),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z746 u16 16),Z4235,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1569 u78 78) u86 86),(R Z5167 u78 78),(R (R Z1569 u78 78) u86 86),(R (R Z1569 u78 78) u86 86)⟩,⟨(R u45 Z2299 45),Z6044,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 Z3188 128),(R Z7231 u24 24),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3536,(R Z7567 u24 24),(R u65 Z65 65)⟩,⟨(R u23 Z1057 23),Z4616,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R u107 Z1827 107),Z5353,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2523 49),(R Z6488 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u22 Z266 22),Z3826,Z7703,(R u22 Z266 22)⟩,⟨Z1317,Z4984,Z1317,Z1317⟩,⟨Z1989,Z5653,Z1989,Z1989⟩,⟨(R u56 (R u22 Z2747 22) 56),Z6849,(R u56 (R u22 Z2747 22) 56),(R u56 (R u22 Z2747 22) 56)⟩⟩,⟨⟨(R Z508 u78 78),Z4120,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1489,(R Z5079 u78 78),Z1489,Z1489⟩,⟨Z2201,Z5763,Z2201,Z2201⟩,⟨Z2997,Z7006,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4444,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u23 Z1587 23),Z5198,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u109 Z2323 109),Z6118,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3238 128),Z7285,(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,Z7601,(R u65 Z125 65)⟩,⟨(R u22 Z1115 22),Z4676,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1867,Z5377,Z1867,Z1867⟩,⟨(R u113 Z2556 113),Z6590,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3868,Z7783,(R u72 Z380 72)⟩,⟨Z1343,Z5004,Z1343,Z1343⟩,⟨Z2028,Z5675,Z2028,Z2028⟩,⟨(R u56 Z2795 56),Z6888,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4154 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1513,(R Z5127 u78 78),Z1513,Z1513⟩,⟨(R u107 Z2227 107),Z5809,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7073,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u22 Z894 22),Z4476,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R Z1620 u87 87),Z5246,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 Z2339 45),(R Z6304 u24 24),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3317,(R Z7425 u24 24),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,Z7470,(R u65 Z20 65)⟩,⟨Z989,Z4528,Z989,Z989⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5270,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6402 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z179 72),Z3680,(R Z7641 u24 24),(R u72 Z179 72)⟩,⟨Z1267,Z4921,Z1267,Z1267⟩,⟨(R u109 Z1931 109),Z5600,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z6736 u24 24),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z429,Z4054,Z429,Z429⟩,⟨(R Z1409 u92 92),Z5034,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u56 Z2066 56),Z5717,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z6950,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u109 Z660 109),Z4208,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u22 Z1534 22),(R Z5151 u78 78),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z5982 u24 24),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u109 Z3151 109),Z7189,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,(R Z7508 u24 24),(R u1 Z37 1)⟩,⟨Z1025,Z4566,Z1025,Z1025⟩,⟨Z1779,Z5302,Z1779,Z1779⟩,⟨(R u113 Z2511 113),(R Z6464 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3758,(R Z7673 u24 24),(R u65 Z226 65)⟩,⟨Z1305,Z4943,Z1305,Z1305⟩,⟨Z1973,Z5620,Z1973,Z1973⟩,⟨(R u113 Z2712 113),Z6812,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z483,Z4092,Z483,Z483⟩,⟨(R u28 Z1430 28),(R Z5063 u78 78),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5742,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2971,(R Z6977 u24 24),Z2971,Z2971⟩⟩,⟨⟨Z750,Z4252,Z750,Z750⟩,⟨(R u23 Z1574 23),(R Z5173 u78 78),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2310 45),(R Z6056 u24 24),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3197 128),(R Z7235 u24 24),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3559,(R Z7572 u24 24),(R u65 Z69 65)⟩,⟨(R (R Z1091 u86 86) u87 87),Z4628,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1837,Z5357,Z1837,Z1837⟩,⟨(R u49 Z2529 49),Z6518,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3830,Z7721,(R u72 Z286 72)⟩,⟨(R u28 Z1321 28),Z4990,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z1993,Z5661,Z1993,Z1993⟩,⟨(R u22 Z2754 22),Z6853,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4137 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1494,(R Z5086 u78 78),Z1494,Z1494⟩,⟨Z2205,Z5769,Z2205,Z2205⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7013,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u80 Z822 80),Z4451,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1591,Z5203,Z1591,Z1591⟩,⟨(R u109 Z2327 109),Z6154,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 Z3244 128),Z7409,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,Z7607,(R u65 Z130 65)⟩,⟨(R u23 Z1160 23),Z4705,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1877,Z5392,Z1877,Z1877⟩,⟨(R u49 Z2576 49),Z6630,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z385 72),Z3875,Z7789,(R u72 Z385 72)⟩,⟨Z1353,Z5010,Z1353,Z1353⟩,⟨Z2041,Z5685,Z2041,Z2041⟩,⟨(R u23 Z2807 23),Z6902,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z565,(R Z4164 u78 78),Z565,Z565⟩,⟨Z1517,(R Z5131 u78 78),Z1517,Z1517⟩,⟨(R u107 Z2232 107),Z5823,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3113 45),Z7098,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z924,Z4489,Z924,Z924⟩,⟨Z1625,Z5250,Z1625,Z1625⟩,⟨(R u109 Z2360 109),Z6316,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3322,(R Z7429 u24 24),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,Z7479,(R u65 Z24 65)⟩,⟨(R u28 Z997 28),Z4547,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1745,Z5276,Z1745,Z1745⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6416,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z183,Z3707,(R Z7655 u24 24),Z183⟩,⟨Z1279,Z4927,Z1279,Z1279⟩,⟨Z1950,Z5606,Z1950,Z1950⟩,⟨Z2664,Z6780,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z446 65),Z4073,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 Z1414 28),Z5040,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2080,Z5723,Z2080,Z2080⟩,⟨(R u113 Z2924 113),Z6962,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z688,Z4214,Z688,Z688⟩,⟨Z1538,(R Z5157 u78 78),Z1538,Z1538⟩,⟨(R u60 (R u43 Z2252 43) 60),Z5996,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3176,Z7198,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,Z7534,(R u1 Z41 1)⟩,⟨Z1034,Z4582,Z1034,Z1034⟩,⟨Z1784,Z5340,Z1784,Z1784⟩,⟨(R u113 Z2515 113),(R Z6472 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R Z7679 u24 24),(R u65 Z233 65)⟩,⟨(R u28 Z1309 28),Z4947,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z1980,Z5631,Z1980,Z1980⟩,⟨(R u113 Z2719 113),(R Z6821 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z489,Z4104,Z489,Z489⟩,⟨(R u28 Z1434 28),(R Z5067 u78 78),(R u28 Z1434 28),(R u28 Z1434 28)⟩,⟨Z2175,Z5753,Z2175,Z2175⟩,⟨Z2989,Z6986,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z755 80),Z4293,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1578,(R Z5181 u78 78),Z1578,Z1578⟩,⟨(R u109 Z2314 109),Z6074,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3202,Z7257,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z88,Z3582,(R Z7576 u24 24),Z88⟩,⟨(R u22 Z1101 22),Z4644,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1853,Z5363,Z1853,Z1853⟩,⟨Z2548,Z6576,Z2548,Z2548⟩⟩,⟨⟨(R u23 Z317 23),Z3849,Z7771,(R u23 Z317 23)⟩,⟨Z1325,Z4994,Z1325,Z1325⟩,⟨Z2006,Z5665,Z2006,Z2006⟩,⟨(R (R Z2782 u86 86) u120 120),Z6863,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4144 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1500,(R Z5117 u78 78),Z1500,Z1500⟩,⟨(R u43 Z2214 43),Z5777,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3037 107),Z7023,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4464,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1602,Z5236,Z1602,Z1602⟩,⟨(R u45 Z2331 45),(R Z6188 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3294 128),Z7415,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3635,Z7612,(R Z162 u8 8)⟩,⟨(R u23 Z1164 23),(R Z4905 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1884,Z5410,Z1884,Z1884⟩,⟨(R u49 Z2588 49),Z6658,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3879,Z7798,(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1357 u92 92),Z5014,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2047,Z5693,Z2047,Z2047⟩,⟨(R (R Z2835 u87 87) u120 120),Z6933,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4170 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u22 Z1521 22),(R Z5137 u78 78),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u107 Z2236 107),Z5831,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 Z3121 45),(R Z7111 u24 24),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z933,Z4495,Z933,Z933⟩,⟨(R u128 Z1655 128),Z5256,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6332,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3326,Z7435,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3452,Z7486,(R u65 Z28 65)⟩,⟨(R u28 Z1004 28),Z4551,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1768,Z5284,Z1768,Z1768⟩,⟨(R u49 Z2498 49),Z6430,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z187,Z3713,(R Z7662 u24 24),Z187⟩,⟨Z1286,Z4931,Z1286,Z1286⟩,⟨Z1962,Z5610,Z1962,Z1962⟩,⟨(R Z2677 u120 120),Z6787,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z463,Z4078,Z463,Z463⟩,⟨(R u60 (R u28 Z1420 28) 60),Z5046,(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨(R u72 Z2088 72),Z5727,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2942,Z6967,Z2942,Z2942⟩⟩,⟨⟨(R Z695 u16 16),Z4228,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1552,(R Z5163 u78 78),Z1552,Z1552⟩,⟨(R u107 Z2273 107),Z6010,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3182 u64 64),Z7218,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,Z7543,(R u1 Z45 1)⟩,⟨(R Z1040 u92 92),Z4592,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1807,Z5347,Z1807,Z1807⟩,⟨(R u113 Z2519 113),(R Z6480 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z247,Z3773,(R Z7685 u24 24),Z247⟩,⟨Z1313,Z4980,Z1313,Z1313⟩,⟨Z1985,Z5641,Z1985,Z1985⟩,⟨Z2731,(R Z6825 u24 24),Z2731,Z2731⟩⟩,⟨⟨Z501,Z4116,Z501,Z501⟩,⟨Z1471,(R Z5075 u78 78),Z1471,Z1471⟩,⟨Z2179,Z5759,Z2179,Z2179⟩,⟨(R Z2993 u124 124),Z7002,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4426,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u23 Z1583 23),(R Z5192 u78 78),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2319 109),Z6086,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3234 u64 64),Z7262,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3595,Z7597,(R u1 Z101 1)⟩,⟨(R u22 Z1105 22),Z4655,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1862,Z5373,Z1862,Z1862⟩,⟨(R u113 Z2552 113),Z6584,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3860,Z7776,(R u72 Z331 72)⟩,⟨Z1339,Z5000,Z1339,Z1339⟩,⟨Z2018,Z5671,Z2018,Z2018⟩,⟨(R (R Z2786 u86 86) u120 120),Z6871,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4149 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1506,(R Z5121 u78 78),Z1506,Z1506⟩,⟨(R u43 Z2223 43),Z5789,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3045 107),Z7031,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4468,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1611,Z5240,Z1611,Z1611⟩,⟨(R u45 Z2335 45),Z6218,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 (R (R Z3312 u120 120) u124 124) 128),Z7419,(R u128 (R (R Z3312 u120 120) u124 124) 128),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3651,Z7619,(R Z166 u8 8)⟩,⟨(R u23 Z1168 23),(R Z4911 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1888,Z5589,Z1888,Z1888⟩,⟨(R u113 Z2605 113),Z6677,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3883,Z7821,(R u80 (R u72 Z394 72) 80)⟩,⟨(R u28 Z1361 28),Z5020,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨Z2051,Z5701,Z2051,Z2051⟩,⟨(R Z2839 u87 87),Z6938,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u80 Z604 80),(R Z4184 u78 78),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1525,(R Z5141 u78 78),Z1525,Z1525⟩,⟨(R u107 Z2240 107),Z5846,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3134 109),Z7137,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z970,Z4508,Z970,Z970⟩,⟨(R u80 Z1665 80),Z5260,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6344,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3352,Z7454,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3375,Z7459,(R u1 Z12 1)⟩,⟨(R Z984 u87 87),Z4516,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5267,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2456 u64 64),Z6382,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z175,Z3658,Z7628,Z175⟩,⟨(R (R (R Z1249 u86 86) u87 87) u120 120),(R Z4916 u78 78),(R (R (R Z1249 u86 86) u87 87) u120 120),(R (R (R Z1249 u86 86) u87 87) u120 120)⟩,⟨(R u109 Z1924 109),Z5597,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2626,Z6722,Z2626,Z2626⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z3946,Z7849,(R u80 (R u72 Z399 72) 80)⟩,⟨Z1404,Z5028,Z1404,Z1404⟩,⟨Z2060,Z5712,Z2060,Z2060⟩,⟨(R (R u56 Z2861 56) u64 64),Z6943,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4204,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u22 Z1530 22),(R Z5148 u78 78),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z5956,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u109 Z3145 109),Z7160,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R Z7505 u24 24),(R u65 Z34 65)⟩,⟨Z1019,Z4560,Z1019,Z1019⟩,⟨Z1774,Z5293,Z1774,Z1774⟩,⟨(R u113 Z2508 113),(R Z6458 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3735,(R Z7668 u24 24),(R u1 Z213 1)⟩,⟨Z1301,Z4940,Z1301,Z1301⟩,⟨Z1969,Z5617,Z1969,Z1969⟩,⟨(R u49 Z2686 49),(R Z6806 u24 24),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z477,Z4088,Z477,Z477⟩,⟨(R u28 Z1427 28),(R Z5060 u78 78),(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5736,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u60 Z2960 60),(R Z6974 u24 24),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R Z747 u16 16),Z4236,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1571 u78 78) u86 86),(R Z5170 u78 78),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u45 Z2300 45),Z6046,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3189,(R Z7232 u24 24),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3540,(R Z7569 u24 24),(R u65 Z66 65)⟩,⟨Z1088,Z4620,Z1088,Z1088⟩,⟨(R u107 Z1828 107),Z5354,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),Z6498,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u22 Z267 22),Z3827,Z7708,(R u22 Z267 22)⟩,⟨(R u28 Z1318 28),Z4985,(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨Z1990,Z5654,Z1990,Z1990⟩,⟨(R u56 Z2748 56),Z6850,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4124 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1490,(R Z5080 u78 78),Z1490,Z1490⟩,⟨Z2202,Z5766,Z2202,Z2202⟩,⟨(R Z2998 u124 124),Z7010,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u80 Z813 80),Z4448,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1588,Z5199,Z1588,Z1588⟩,⟨(R u109 Z2324 109),(R Z6122 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3239 128),(R Z7399 u24 24),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,Z7602,(R u65 Z126 65)⟩,⟨(R (R u22 Z1117 22) u24 24),Z4688,(R (R u22 Z1117 22) u24 24),(R (R u22 Z1117 22) u24 24)⟩,⟨Z1869,Z5380,Z1869,Z1869⟩,⟨(R u113 Z2557 113),Z6594,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3869,Z7784,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1350,Z5005,Z1350,Z1350⟩,⟨Z2034,Z5678,Z2034,Z2034⟩,⟨(R u56 (R u23 Z2796 23) 56),(R Z6889 u24 24),(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4156 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1514,(R Z5128 u78 78),Z1514,Z1514⟩,⟨(R u107 Z2228 107),Z5810,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3105,Z7078,Z3105,Z3105⟩⟩,⟨⟨(R u22 Z902 22),Z4480,(R u22 Z902 22),(R u22 Z902 22)⟩,⟨Z1621,Z5247,Z1621,Z1621⟩,⟨(R u109 Z2356 109),Z6306,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3318,(R Z7426 u24 24),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,Z7474,(R u65 Z21 65)⟩,⟨(R u28 Z991 28),Z4536,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5271,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6404 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z180 72),Z3683,(R Z7652 u24 24),(R u72 Z180 72)⟩,⟨Z1275,Z4924,Z1275,Z1275⟩,⟨(R u109 Z1936 109),Z5601,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6742,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4056,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1410 u92 92),Z5035,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2076,Z5718,Z2076,Z2076⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z6953,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4209,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1535,(R Z5152 u78 78),Z1535,Z1535⟩,⟨(R u43 Z2249 43),(R Z5984 u24 24),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3153,(R Z7190 u24 24),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,Z7513,(R u1 Z38 1)⟩,⟨Z1027,Z4568,Z1027,Z1027⟩,⟨Z1780,Z5305,Z1780,Z1780⟩,⟨(R u113 Z2512 113),(R Z6466 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3759,(R Z7674 u24 24),(R u65 Z227 65)⟩,⟨Z1306,Z4944,Z1306,Z1306⟩,⟨Z1975,Z5626,Z1975,Z1975⟩,⟨(R u113 Z2713 113),Z6813,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z484,Z4096,Z484,Z484⟩,⟨(R u60 (R u28 Z1431 28) 60),(R Z5064 u78 78),(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5745,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2978,(R Z6978 u24 24),Z2978,Z2978⟩⟩,⟨⟨(R u80 Z751 80),Z4268,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1575,(R Z5176 u78 78),Z1575,Z1575⟩,⟨(R u45 Z2311 45),Z6058,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3198 128),(R Z7236 u24 24),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3560,(R Z7573 u24 24),(R u65 Z70 65)⟩,⟨(R Z1093 u86 86),Z4629,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1841,Z5358,Z1841,Z1841⟩,⟨(R u49 Z2530 49),Z6526,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3831,Z7728,(R (R Z298 u78 78) u86 86)⟩,⟨(R u28 Z1322 28),Z4991,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z1994,Z5662,Z1994,Z1994⟩,⟨Z2768,Z6856,Z2768,Z2768⟩⟩,⟨⟨(R u43 Z521 43),(R Z4138 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1495,(R Z5087 u78 78),Z1495,Z1495⟩,⟨Z2206,Z5772,Z2206,Z2206⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7014,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4452,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u23 Z1592 23),Z5206,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2328 109),Z6178,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3246 128),(R Z7411 u24 24),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨Z139,Z3620,Z7608,Z139⟩,⟨(R u23 Z1161 23),Z4707,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1878,Z5396,Z1878,Z1878⟩,⟨(R u49 Z2578 49),Z6634,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z3876,Z7791,(R u80 (R u72 Z387 72) 80)⟩,⟨(R Z1354 u92 92),Z5011,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2043,Z5686,Z2043,Z2043⟩,⟨Z2827,(R Z6905 u24 24),Z2827,Z2827⟩⟩,⟨⟨(R u28 Z568 28),(R Z4166 u78 78),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1518,(R Z5132 u78 78),Z1518,Z1518⟩,⟨(R u107 Z2233 107),Z5826,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3115 45),Z7101,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z930 u86 86),Z4491,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u28 Z1626 28),Z5251,(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u109 Z2361 109),Z6326,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3323,(R Z7430 u24 24),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,Z7480,(R u65 Z25 65)⟩,⟨(R u28 Z998 28),Z4548,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1754,Z5279,Z1754,Z1754⟩,⟨(R u49 Z2490 49),Z6418,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z184 72),Z3708,(R Z7656 u24 24),(R u72 Z184 72)⟩,⟨Z1281,Z4928,Z1281,Z1281⟩,⟨Z1955,Z5607,Z1955,Z1955⟩,⟨Z2670,(R Z6781 u24 24),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z449 65),Z4074,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u28 Z1416 28),Z5041,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u72 Z2082 72),Z5724,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u113 Z2928 113),Z6963,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z692 u16 16),Z4216,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u22 Z1539 22),(R Z5158 u78 78),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u107 Z2269 107),Z5998,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3179 u64 64),Z7199,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,Z7535,(R u1 Z42 1)⟩,⟨(R Z1036 u92 92),Z4584,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u43 Z1789 43),Z5341,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2516 113),(R Z6474 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3763,(R Z7680 u24 24),(R u65 Z237 65)⟩,⟨(R u28 Z1310 28),Z4950,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z1981,Z5632,Z1981,Z1981⟩,⟨(R u113 Z2720 113),(R Z6822 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z495,Z4113,Z495,Z495⟩,⟨Z1466,(R Z5068 u78 78),Z1466,Z1466⟩,⟨Z2176,Z5754,Z2176,Z2176⟩,⟨Z2990,Z6988,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z758 80),Z4295,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u23 Z1580 23),(R Z5182 u78 78),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2315 109),Z6078,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3209,Z7259,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3585,Z7579,(R u1 Z89 1)⟩,⟨(R u22 Z1102 22),Z4648,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1856,Z5368,Z1856,Z1856⟩,⟨(R u113 Z2549 113),Z6580,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3854,Z7772,(R u23 Z320 23)⟩,⟨Z1326,Z4995,Z1326,Z1326⟩,⟨Z2009,Z5666,Z2009,Z2009⟩,⟨(R (R Z2783 u86 86) u120 120),Z6865,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4145 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1501,(R Z5118 u78 78),Z1501,Z1501⟩,⟨(R u43 Z2216 43),Z5778,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3041 107),Z7024,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4465,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1604,Z5237,Z1604,Z1604⟩,⟨(R u45 Z2332 45),Z6198,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3300 128),Z7416,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3637,Z7613,(R Z163 u8 8)⟩,⟨(R u23 Z1165 23),(R Z4908 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1885,Z5411,Z1885,Z1885⟩,⟨(R u113 Z2602 113),Z6660,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z391 72),Z3880,Z7804,(R u72 Z391 72)⟩,⟨Z1358,Z5015,Z1358,Z1358⟩,⟨Z2048,Z5696,Z2048,Z2048⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z6934 u24 24),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4171 u78 78),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1522,(R Z5138 u78 78),Z1522,Z1522⟩,⟨(R u107 Z2237 107),Z5837,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3124 45),(R Z7114 u24 24),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R Z934 u86 86),Z4496,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u80 Z1659 80),Z5257,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6334,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3328,Z7440,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3454,(R Z7489 u24 24),(R u65 Z29 65)⟩,⟨Z1005,Z4552,Z1005,Z1005⟩,⟨Z1769,Z5286,Z1769,Z1769⟩,⟨(R u49 Z2502 49),Z6434,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z191,Z3715,(R Z7663 u24 24),Z191⟩,⟨Z1287,Z4932,Z1287,Z1287⟩,⟨Z1964,Z5611,Z1964,Z1964⟩,⟨(R Z2678 u124 124),Z6788,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z466,Z4080,Z466,Z466⟩,⟨(R u60 (R u28 Z1422 28) 60),Z5049,(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨(R u72 Z2090 72),Z5730,(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨Z2946,Z6968,Z2946,Z2946⟩⟩,⟨⟨Z696,Z4232,Z696,Z696⟩,⟨Z1558,(R Z5164 u78 78),Z1558,Z1558⟩,⟨(R u107 Z2275 107),Z6022,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3184 u64 64),Z7224,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3503,Z7552,(R u65 Z62 65)⟩,⟨(R Z1041 u92 92),Z4596,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u107 Z1815 107),Z5350,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2520 113),(R Z6482 u24 24),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u22 Z255 22),Z3774,Z7697,(R u22 Z255 22)⟩,⟨Z1314,Z4981,Z1314,Z1314⟩,⟨Z1986,Z5642,Z1986,Z1986⟩,⟨Z2734,(R Z6827 u24 24),Z2734,Z2734⟩⟩,⟨⟨Z505,Z4117,Z505,Z505⟩,⟨Z1477,(R Z5076 u78 78),Z1477,Z1477⟩,⟨Z2194,Z5760,Z2194,Z2194⟩,⟨(R Z2994 u124 124),Z7003,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 Z809 80),Z4430,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1584,Z5195,Z1584,Z1584⟩,⟨(R u109 Z2320 109),Z6088,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3235 u64 64),Z7263,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,Z7598,(R u65 Z115 65)⟩,⟨(R u22 Z1112 22),Z4656,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1863,Z5374,Z1863,Z1863⟩,⟨(R u113 Z2553 113),Z6585,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z333 72),Z3861,Z7777,(R u72 Z333 72)⟩,⟨Z1340,Z5001,Z1340,Z1340⟩,⟨Z2020,Z5672,Z2020,Z2020⟩,⟨Z2787,Z6872,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z548 107),(R Z4150 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1507,(R Z5122 u78 78),Z1507,Z1507⟩,⟨(R u43 Z2224 43),Z5791,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3047 u124 124),Z7032,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4470,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1614,Z5241,Z1614,Z1614⟩,⟨(R u45 Z2336 45),Z6226,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 (R Z3313 u124 124) 128),Z7420,(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3652,Z7620,(R Z167 u8 8)⟩,⟨(R (R u23 Z1170 23) u24 24),(R Z4912 u78 78),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨Z1889,Z5590,Z1889,Z1889⟩,⟨(R u113 Z2613 113),Z6682,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z395 72),Z3884,Z7823,(R u72 Z395 72)⟩,⟨(R u28 Z1362 28),Z5021,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u56 Z2052 56),Z5708,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2841 56),Z6939,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4186 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1526,(R Z5142 u78 78),Z1526,Z1526⟩,⟨(R u107 Z2241 107),Z5855,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3137 109),Z7139,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z971,Z4509,Z971,Z971⟩,⟨(R u128 Z1666 128),Z5261,(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6350,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3355,Z7455,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3401,Z7464,(R u1 Z18 1)⟩,⟨(R Z985 u87 87),Z4520,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5268,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2457 u16 16),Z6386,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z176,Z3672,(R Z7634 u24 24),Z176⟩,⟨Z1254,(R Z4919 u78 78),Z1254,Z1254⟩,⟨(R u109 Z1925 109),Z5598,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2628,Z6724,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z402 72),(R Z4050 u78 78),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R Z1407 u92 92),Z5029,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u56 Z2061 56),Z5715,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z6944,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4205,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1531,(R Z5149 u78 78),Z1531,Z1531⟩,⟨(R u43 Z2246 43),Z5962,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3147 109),Z7161,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z35,Z3462,(R Z7506 u24 24),Z35⟩,⟨Z1021,Z4562,Z1021,Z1021⟩,⟨Z1775,Z5298,Z1775,Z1775⟩,⟨(R u113 Z2509 113),(R Z6460 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3739,(R Z7669 u24 24),(R u65 Z221 65)⟩,⟨Z1302,Z4941,Z1302,Z1302⟩,⟨Z1970,Z5618,Z1970,Z1970⟩,⟨(R u49 Z2700 49),Z6809,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z478,Z4089,Z478,Z478⟩,⟨(R u60 (R u28 Z1428 28) 60),(R Z5061 u78 78),(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5738,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u60 Z2962 60),(R Z6975 u24 24),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z748 u16 16),Z4246,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1572,(R Z5171 u78 78),Z1572,Z1572⟩,⟨(R u45 Z2301 45),Z6050,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 Z3195 128),(R Z7233 u24 24),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3553,(R Z7570 u24 24),(R u65 Z67 65)⟩,⟨(R (R Z1089 u86 86) u87 87),Z4624,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨(R u107 Z1830 107),Z5355,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2526 49),Z6506,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3828,Z7709,(R Z269 u8 8)⟩,⟨(R u28 Z1319 28),Z4986,(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨Z1991,Z5655,Z1991,Z1991⟩,⟨(R u56 (R u22 Z2749 22) 56),Z6851,(R u56 (R u22 Z2749 22) 56),(R u56 (R u22 Z2749 22) 56)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4126 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1491,(R Z5082 u78 78),Z1491,Z1491⟩,⟨Z2203,Z5767,Z2203,Z2203⟩,⟨Z2999,Z7011,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4449,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u23 Z1589 23),Z5200,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2325 109),(R Z6124 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3241 128),Z7402,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,Z7603,(R u65 Z127 65)⟩,⟨(R (R u22 Z1119 22) u24 24),Z4692,(R (R u22 Z1119 22) u24 24),(R (R u22 Z1119 22) u24 24)⟩,⟨Z1875,Z5381,Z1875,Z1875⟩,⟨(R u113 Z2558 113),Z6618,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z382 72),Z3873,Z7787,(R u72 Z382 72)⟩,⟨Z1351,Z5006,Z1351,Z1351⟩,⟨Z2035,Z5679,Z2035,Z2035⟩,⟨(R u56 (R u23 Z2797 23) 56),Z6892,(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4158 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1515,(R Z5129 u78 78),Z1515,Z1515⟩,⟨(R u107 Z2229 107),Z5817,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3108 45),Z7086,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z907,Z4484,Z907,Z907⟩,⟨(R Z1622 u87 87),Z5248,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2357 109),Z6308,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3319,(R Z7427 u24 24),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,Z7475,(R u65 Z22 65)⟩,⟨Z992,Z4545,Z992,Z992⟩,⟨Z1731,Z5272,Z1731,Z1731⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6406,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z181,Z3684,(R Z7653 u24 24),Z181⟩,⟨Z1276,Z4925,Z1276,Z1276⟩,⟨Z1939,Z5602,Z1939,Z1939⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z6752 u24 24),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u65 Z437 65),Z4070,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1411 u92 92),Z5036,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2077,Z5719,Z2077,Z2077⟩,⟨(R u49 Z2902 49),(R Z6959 u24 24),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 Z664 109),Z4210,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u22 Z1536 22),(R Z5155 u78 78),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z5986,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3158,Z7191,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3467,Z7531,(R u1 Z39 1)⟩,⟨Z1028,Z4570,Z1028,Z1028⟩,⟨Z1781,Z5306,Z1781,Z1781⟩,⟨(R u113 Z2513 113),(R Z6468 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3760,(R Z7675 u24 24),(R u65 Z231 65)⟩,⟨Z1307,Z4945,Z1307,Z1307⟩,⟨Z1976,Z5627,Z1976,Z1976⟩,⟨(R u113 Z2714 113),Z6814,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z485,Z4098,Z485,Z485⟩,⟨(R u60 (R u28 Z1432 28) 60),(R Z5065 u78 78),(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨Z2155,Z5746,Z2155,Z2155⟩,⟨Z2979,(R Z6979 u24 24),Z2979,Z2979⟩⟩,⟨⟨(R u80 Z752 80),Z4274,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1576,(R Z5177 u78 78),Z1576,Z1576⟩,⟨(R u45 Z2312 45),Z6066,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 Z3199 128),Z7239,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3561,(R Z7574 u24 24),(R u65 Z71 65)⟩,⟨(R Z1094 u87 87),Z4631,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1849,Z5361,Z1849,Z1849⟩,⟨(R u49 Z2531 49),Z6528,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,Z3847,Z7730,Z300⟩,⟨(R u28 Z1323 28),Z4992,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z1995,Z5663,Z1995,Z1995⟩,⟨Z2777,Z6857,Z2777,Z2777⟩⟩,⟨⟨(R u43 Z522 43),(R Z4140 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1497,(R Z5115 u78 78),Z1497,Z1497⟩,⟨(R u43 Z2212 43),Z5773,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7016,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u80 (R Z826 u78 78) 80),Z4461,(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1599,Z5207,Z1599,Z1599⟩,⟨Z2329,Z6182,Z2329,Z2329⟩,⟨Z3263,Z7412,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z141,Z3632,Z7609,Z141⟩,⟨(R u23 Z1162 23),Z4708,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1879,Z5403,Z1879,Z1879⟩,⟨(R u49 Z2579 49),Z6638,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3877,Z7792,(R u80 (R u72 Z388 72) 80)⟩,⟨(R Z1355 u92 92),Z5012,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2044,Z5687,Z2044,Z2044⟩,⟨Z2830,Z6908,Z2830,Z2830⟩⟩,⟨⟨(R u28 Z573 28),(R Z4168 u78 78),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1519,(R Z5133 u78 78),Z1519,Z1519⟩,⟨(R u107 Z2234 107),Z5827,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3117 45),(R Z7109 u24 24),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z931 u86 86),Z4492,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5252,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2363 109),Z6328,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3324,(R Z7431 u24 24),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3434,Z7483,(R u65 Z26 65)⟩,⟨Z999,Z4549,Z999,Z999⟩,⟨Z1755,Z5280,Z1755,Z1755⟩,⟨(R u49 Z2493 49),Z6422,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u72 Z185 72),Z3710,(R Z7657 u24 24),(R u72 Z185 72)⟩,⟨Z1283,Z4929,Z1283,Z1283⟩,⟨Z1956,Z5608,Z1956,Z1956⟩,⟨(R (R Z2675 u120 120) u124 124),Z6784,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z455,Z4075,Z455,Z455⟩,⟨(R u60 (R u28 Z1417 28) 60),Z5042,(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨(R u72 Z2084 72),Z5725,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u113 Z2934 113),Z6965,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z693 u16 16),Z4220,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1546,(R Z5159 u78 78),Z1546,Z1546⟩,⟨(R u107 Z2270 107),Z6006,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3180 u64 64),Z7200,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,Z7536,(R u1 Z43 1)⟩,⟨(R Z1037 u92 92),Z4586,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u43 Z1793 43),Z5342,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2517 113),(R Z6476 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3764,(R Z7682 u24 24),(R u65 Z239 65)⟩,⟨(R u28 Z1311 28),Z4951,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z1982,Z5633,Z1982,Z1982⟩,⟨(R u113 Z2725 113),(R Z6823 u24 24),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z499,Z4114,Z499,Z499⟩,⟨Z1467,(R Z5071 u78 78),Z1467,Z1467⟩,⟨Z2177,Z5755,Z2177,Z2177⟩,⟨Z2991,Z6990,Z2991,Z2991⟩⟩,⟨⟨Z767,Z4422,Z767,Z767⟩,⟨(R u23 Z1581 23),(R Z5185 u78 78),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2316 109),Z6080,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3211,Z7260,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,Z7584,(R u1 Z91 1)⟩,⟨(R u22 Z1103 22),Z4652,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1858,Z5371,Z1858,Z1858⟩,⟨(R u113 Z2550 113),Z6581,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3858,Z7773,(R u72 Z328 72)⟩,⟨Z1327,Z4996,Z1327,Z1327⟩,⟨Z2015,Z5667,Z2015,Z2015⟩,⟨(R (R Z2784 u86 86) u120 120),Z6869,(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4146 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1503,(R Z5119 u78 78),Z1503,Z1503⟩,⟨(R u43 Z2218 43),Z5781,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3042 107),Z7025,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4466,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1605,Z5238,Z1605,Z1605⟩,⟨(R u45 Z2333 45),Z6206,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 Z3306 128),Z7417,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3639,Z7614,(R Z164 u8 8)⟩,⟨(R u23 Z1166 23),(R Z4909 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1886,Z5587,Z1886,Z1886⟩,⟨(R u113 Z2603 113),Z6674,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3881,Z7805,(R u72 Z392 72)⟩,⟨(R Z1359 u92 92),Z5016,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2049,Z5697,Z2049,Z2049⟩,⟨(R (R Z2837 u87 87) u120 120),Z6935,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z593,(R Z4172 u78 78),Z593,Z593⟩,⟨Z1523,(R Z5139 u78 78),Z1523,Z1523⟩,⟨(R u107 Z2238 107),Z5838,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3125 45),(R Z7115 u24 24),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z936,Z4505,Z936,Z936⟩,⟨(R u128 Z1660 128),Z5258,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6336,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3337,Z7442,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3455,Z7492,(R u65 Z30 65)⟩,⟨(R u28 Z1009 28),Z4554,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1770,Z5287,Z1770,Z1770⟩,⟨(R u49 Z2505 49),Z6438,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z194,Z3716,(R Z7664 u24 24),Z194⟩,⟨Z1290,Z4935,Z1290,Z1290⟩,⟨Z1966,Z5612,Z1966,Z1966⟩,⟨(R (R Z2679 u120 120) u124 124),Z6789,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z471,Z4081,Z471,Z471⟩,⟨(R u60 (R u28 Z1423 28) 60),Z5050,(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨(R u72 Z2093 72),Z5731,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u60 Z2949 60),Z6969,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z697 u16 16),Z4233,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R (R Z1566 u78 78) u86 86),(R Z5165 u78 78),(R (R Z1566 u78 78) u86 86),(R (R Z1566 u78 78) u86 86)⟩,⟨(R u107 Z2277 107),Z6034,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 Z3185 128),(R Z7227 u24 24),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,Z7553,(R u65 Z63 65)⟩,⟨Z1042,Z4600,Z1042,Z1042⟩,⟨(R u107 Z1818 107),Z5351,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2521 113),(R Z6484 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z256,Z3776,Z7699,Z256⟩,⟨Z1315,Z4982,Z1315,Z1315⟩,⟨Z1987,Z5645,Z1987,Z1987⟩,⟨(R u56 Z2736 56),Z6833,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z506 u78 78),Z4118,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1487,(R Z5077 u78 78),Z1487,Z1487⟩,⟨Z2197,Z5761,Z2197,Z2197⟩,⟨(R Z2995 u124 124),Z7004,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 Z810 80),Z4432,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1585,Z5196,Z1585,Z1585⟩,⟨(R u109 Z2321 109),Z6090,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3236 u64 64),Z7278,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,Z7599,(R u65 Z117 65)⟩,⟨(R u22 Z1113 22),Z4668,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1864,Z5375,Z1864,Z1864⟩,⟨(R u113 Z2554 113),Z6586,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z335 72),Z3863,Z7778,(R u72 Z335 72)⟩,⟨Z1341,Z5002,Z1341,Z1341⟩,⟨Z2021,Z5673,Z2021,Z2021⟩,⟨(R u56 (R u23 Z2791 23) 56),Z6874,(R u56 (R u23 Z2791 23) 56),(R u56 (R u23 Z2791 23) 56)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4151 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1509,(R Z5125 u78 78),Z1509,Z1509⟩,⟨(R u43 Z2225 43),Z5796,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u60 (R u28 Z3056 28) 60),(R Z7041 u24 24),(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4472,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1617,Z5242,Z1617,Z1617⟩,⟨(R u45 Z2337 45),Z6298,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 (R (R Z3315 u120 120) u124 124) 128),Z7421,(R u128 (R (R Z3315 u120 120) u124 124) 128),(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3653,Z7621,(R u72 Z172 72)⟩,⟨(R (R u23 Z1171 23) u24 24),(R Z4913 u78 78),(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,⟨Z1890,Z5591,Z1890,Z1890⟩,⟨(R u113 Z2614 113),Z6690,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z3885,Z7833,(R u80 (R u72 Z396 72) 80)⟩,⟨(R u28 Z1365 28),Z5022,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2054,Z5709,Z2054,Z2054⟩,⟨(R u56 Z2843 56),Z6940,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z618,(R Z4188 u78 78),Z618,Z618⟩,⟨(R u22 Z1527 22),(R Z5143 u78 78),(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨Z2242,Z5856,Z2242,Z2242⟩,⟨(R u109 Z3139 109),Z7140,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z972,Z4511,Z972,Z972⟩,⟨(R u128 (R u80 Z1667 80) 128),Z5262,(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6354 u24 24),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3357,Z7456,Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41866 ok41866)
