import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s37493 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 57349) (lf 57349)) (node (lf 128104447402149) (lf 1080987063388209187) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302214667) (lf 8855392020763685584954) (lf 5302214667) (lf 5302214667)) (node (lf 7449927719) (lf 936849887092932622) (lf 7449927719) (lf 7449927719))) (node (node (lf 110512261243017) (lf 3318163) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362477609) (lf 9371846792941266337816) (lf 4362477609) (lf 4362477609)) (node (lf 53331750412361) (lf 9371900864724097204300) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080994218402152652) (lf 130852890460196) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 46730922074131) (lf 954870333587488792) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015911276699) (lf 7822338308443889827870) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728711) (lf 15839518828) (lf 1728711) (lf 1728711)) (node (lf 141303419117745) (lf 7674728336952530599984) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1269901) (lf 1008913531397734458) (lf 1269901) (lf 1269901)) (node (lf 1663171) (lf 7822257256844736544822) (lf 1663171) (lf 1663171)) (node (lf 14832804045) (lf 1153049057083326472) (lf 14832804045) (lf 14832804045)) (node (lf 17114816699) (lf 134156257230956) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 7379409281792660979736) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344827885064449117683724) (lf 7600977398250670227520) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129453998121) (lf 9003056021156922195982) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476885643) (lf 3309929) (lf 11476885643) (lf 11476885643)) (node (lf 102816619585683) (lf 1008889887468552216) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085573325) (lf 1008922872817385556) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503584177088541540430) (lf 12349390886) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 3691192343) (lf 864780749256523806) (lf 3691192343) (lf 3691192343)) (node (lf 35738356211743) (lf 9371954882630858309662) (lf 35738356211743) (lf 35738356211743)) (node (lf 8120967257) (lf 1152998479547695112) (lf 8120967257) (lf 8120967257)) (node (lf 2007157) (lf 1062950679075455026) (lf 2007157) (lf 2007157))) (node (node (lf 1302681) (lf 954868685058244672) (lf 1302681) (lf 1302681)) (node (lf 8412670170696942895236) (lf 8265042165009354391606) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457315920) (lf 1153011673955860492) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358985975) (lf 8781713156148537688168) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 13221601413) (lf 13221601413)) (node (lf 7315218469) (lf 6863008534118911098904) (lf 7315218469) (lf 7315218469)) (node (lf 130305886822541) (lf 1008911877701107776) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080992019110461608) (lf 1153035863748902932) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9961593097067773902854) (lf 3449251) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1499191) (lf 7527091324072197799966) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 14161117196) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 828760199379959850) (lf 1974385) (lf 1974385))) (node (node (lf 10330573011789929414664) (lf 878307491728326696) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015911309471) (lf 7600923341861002149928) (lf 105015911309471) (lf 105015911309471)) (node (lf 680011) (lf 6494001586253917896712) (lf 680011) (lf 680011)) (node (lf 134706416615636) (lf 140750643200068) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 303109) (lf 1080973874818842696) (lf 303109) (lf 303109)) (node (lf 40136939708425) (lf 8855446061760190873654) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892547) (lf 12349177868) (lf 1892547) (lf 1892547)) (lf 141304291786944))) (node (node (node (lf 13355835527) (lf 3440975) (lf 13355835527) (lf 13355835527)) (node (lf 16040468623) (lf 837753101628162072) (lf 16040468623) (lf 16040468623)) (node (lf 100949364644899552838074382) (lf 954873080219074632) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846250155) (lf 8560081973902582349860) (lf 16846250155) (lf 16846250155))) (node (node (lf 5436219405) (lf 3473791) (lf 5436219405) (lf 5436219405)) (node (lf 9076653868811560468630) (lf 7379562407478526738462) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729159) (lf 950367285326413872) (lf 729159) (lf 729159)) (node (lf 132507192107217) (lf 828760199782613040) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7969822186296669536392) (lf 1008913531129298998) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115691389105) (lf 9371864816135868874792) (lf 106115691389105) (lf 106115691389105)) (node (lf 2056403) (lf 936849886690279432) (lf 2056403) (lf 2056403)) (node (lf 16577781943) (lf 114362363281476) (lf 16577781943) (lf 16577781943))) (node (node (lf 127005875298439) (lf 1144026468625399884) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595131529) (lf 8265042167208377647162) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564549) (lf 1153049057351761932) (lf 7852564549) (lf 7852564549)) (lf 3408145)))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 1204357) (lf 1204357)) (node (lf 101716168335497) (lf 123156242038880) (lf 101716168335497) (lf 101716168335497)) (node (lf 15772278987) (lf 1008908579166224442) (lf 15772278987) (lf 15772278987)) (node (lf 15638257831) (lf 114358739402766) (lf 15638257831) (lf 15638257831))) (node (node (lf 900812294652502150) (lf 3473761) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 925745) (lf 8855355973274968883224) (lf 925745) (lf 925745)) (node (lf 6510223439) (lf 9372026965513663807564) (lf 6510223439) (lf 6510223439)) (node (lf 130307833233612) (lf 1153035864822644772) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 5704458261) (lf 83570937061400) (lf 5704458261) (lf 5704458261)) (node (lf 102816351084699) (lf 9371864810638310735902) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023647) (lf 2097363) (lf 2023647) (lf 2023647)) (node (lf 9445818464107209818288) (lf 8781587024572645507120) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1810573) (lf 102265521111098) (lf 1810573) (lf 1810573)) (node (lf 97926681115941660810297348) (lf 9371783759039157452854) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778319) (lf 828740406157099020) (lf 778319) (lf 778319)) (node (lf 1711434936395595868) (lf 8560226106682844512324) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 4630585349) (lf 4630585349)) (node (lf 8560118005452542083208) (lf 8264852997332330070040) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306155323595) (lf 918839885153534016) (lf 130306155323595) (lf 130306155323595)) (node (lf 108807456308923179341512744) (lf 93468420816916) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 106507) (lf 3244399) (lf 106507) (lf 106507)) (node (lf 837769598262853778) (lf 1143997876692516888) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132506252353743) (lf 1144030862041350228) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194347) (lf 104464745218086) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268893331) (lf 927848736225869854) (lf 10268893331) (lf 10268893331)) (node (lf 69823216705591) (lf 8264961092519480180776) (lf 69823216705591) (lf 69823216705591)) (node (lf 8120901657) (lf 828740405888663560) (lf 8120901657) (lf 8120901657)) (node (lf 958579) (lf 17181327410) (lf 958579) (lf 958579))) (node (node (lf 1843353) (lf 1080969474624847936) (lf 1843353) (lf 1843353)) (node (lf 6912860231) (lf 7600977392753112088630) (lf 6912860231) (lf 6912860231)) (node (lf 17248821457) (lf 6494019602851450667020) (lf 17248821457) (lf 17248821457)) (node (lf 141304358953151) (lf 1153055660864077932) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 7231862348606289805445) (lf 3375433) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7315267597) (lf 7822239225953552613400) (lf 7315267597) (lf 7315267597)) (node (lf 8707800064226900869260) (lf 1144019866925072448) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080992018976014504) (lf 828753601907441700) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10671480967) (lf 3187075) (lf 10671480967) (lf 10671480967)) (node (lf 11437260579116744491030) (lf 8855256897381701435422) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 64327135043605) (lf 1004399484933111844) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 1044936280029069354) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1261056275853246472) (lf 107213658980392) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 140200551866527) (lf 864783495485456424) (lf 140200551866527) (lf 140200551866527)) (node (lf 614427) (lf 828755799051681800) (lf 614427) (lf 614427)) (node (lf 8523817079) (lf 140751448506448) (lf 8523817079) (lf 8523817079))) (node (node (lf 1026913085091496068) (lf 1144024267454660680) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729796874249) (lf 1144014369366933558) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925283) (lf 1071957875780075532) (lf 1925283) (lf 1925283)) (lf 141303352131776))) (node (node (node (lf 1677795335) (lf 3391829) (lf 1677795335) (lf 1677795335)) (node (lf 12819193999) (lf 7600923333064909127704) (lf 12819193999) (lf 12819193999)) (node (lf 113813078204559) (lf 9371954905720602493000) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194667) (lf 828760198977306660) (lf 7584194667) (lf 7584194667))) (node (node (lf 1225023082331226124) (lf 123158389325859) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 106115288604825) (lf 8265006123018195828766) (lf 106115288604825) (lf 106115288604825)) (node (lf 974931) (lf 1062965522348212272) (lf 974931) (lf 974931)) (node (lf 141303419363537) (lf 1044936280431722544) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3959676955) (lf 864793387331960867) (lf 3959676955) (lf 3959676955)) (node (lf 141300197744817) (lf 8265096200508301541416) (lf 141300197744817) (lf 141300197744817)) (node (lf 2056347) (lf 104462731952136) (lf 2056347) (lf 2056347)) (node (lf 1693419988264583256) (lf 134153572876356) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 22542605918217) (lf 1080977167783411779) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906121) (lf 7600977394952135344186) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241477) (lf 828752500919402510) (lf 15638241477) (lf 15638241477)) (lf 3375385)))) (node (node (node (node (lf 1204359) (lf 3391789) (lf 1204359) (lf 1204359)) (node (lf 97318121808009) (lf 131954482544752) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551710789) (lf 1144016568390189114) (lf 59928551710789) (lf 59928551710789)) (node (lf 15503777959) (lf 134149948997646) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885804043) (lf 3162467) (lf 2885804043) (lf 2885804043)) (node (lf 7583834161) (lf 8855364980474223640600) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192781) (lf 9371900865823608832078) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856897103) (lf 828755801064947750) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10268876933) (lf 1144003925751349272) (lf 10268876933) (lf 10268876933)) (node (lf 1126004372998078618) (lf 927828392710619166) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2023575) (lf 140752455336016) (lf 2023575) (lf 2023575)) (node (lf 111830139851395719213236274) (lf 8781695110963702595632) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10551960965571011592206) (lf 900825483422728227) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 112713432342661) (lf 7822284278442500816950) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827023) (lf 828743704692031500) (lf 1827023) (lf 1827023)) (node (lf 1711434936395595868) (lf 8781695128555888640080) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 4630683653) (lf 4630683653)) (node (lf 10994736881380117200906) (lf 6862945483724127797272) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130305886871693) (lf 8855365002464456196160) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789404873) (lf 97866467393556) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13758472331) (lf 3457393) (lf 13758472331) (lf 13758472331)) (node (lf 8929061901273685835922) (lf 7527028273677414498334) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132506252353737) (lf 1144046255204139120) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735759) (lf 129753513033766) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671546515) (lf 1080953531370700830) (lf 10671546515) (lf 10671546515)) (node (lf 11732696719070832541726) (lf 7600896320263237877800) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15101272265) (lf 1152999579059339272) (lf 15101272265) (lf 15101272265)) (node (lf 991349) (lf 13960151120) (lf 991349) (lf 991349))) (node (node (lf 319523) (lf 1144019869408149568) (lf 319523) (lf 319523)) (node (lf 15503794375) (lf 9371864823832450269238) (lf 15503794375) (lf 15503794375)) (node (lf 106994141370981130044981282) (lf 828759097855049740) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9445881521099733975230))) (node (node (node (lf 4764803079) (lf 3490121) (lf 4764803079) (lf 4764803079)) (node (lf 12819243179) (lf 9371765728147973521432) (lf 12819243179) (lf 12819243179)) (node (lf 1695823) (lf 918844283200045128) (lf 1695823) (lf 1695823)) (node (lf 7449960491) (lf 1153012775078117412) (lf 7449960491) (lf 7449960491))) (node (node (lf 1006739465) (lf 3416479) (lf 1006739465) (lf 1006739465)) (node (lf 101717107957927) (lf 7379535385880762466334) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771093) (lf 140752454975524) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129722695729) (lf 107763548586026) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101715094462601) (lf 878307492667850806) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325151) (lf 7822320299542938452008) (lf 17114325151) (lf 17114325151)) (node (lf 1810643) (lf 96766150443016) (lf 1810643) (lf 1810643)) (node (lf 7986896951) (lf 1071986466035187820) (lf 7986896951) (lf 7986896951))) (node (node (lf 88859811120682653817520134) (lf 1008918479804039244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877768) (lf 7822284280641524072506) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8929278100447367282850) (lf 114358605185036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293443))) (node (node (node (lf 4899282953) (lf 3359063) (lf 4899282953) (lf 4899282953)) (node (lf 16040583311) (lf 864774699392434200) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092566125297806) (lf 7822347340931912024140) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194637) (lf 1044936279626416164) (lf 7584194637) (lf 7584194637))) (node (node (lf 3422724115) (lf 837759151089598488) (lf 3422724115) (lf 3422724115)) (node (lf 101717040758936) (lf 7527172388865490616350) (lf 101717040758936) (lf 101717040758936)) (node (lf 581655) (lf 134152767570003) (lf 581655) (lf 581655)) (node (lf 132507057856721) (lf 104465416306736) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269899) (lf 918836583665713187) (lf 1269899) (lf 1269899)) (node (lf 17248559289) (lf 1008898683561574440) (lf 17248559289) (lf 17248559289)) (node (lf 6510321741) (lf 129751499767816) (lf 6510321741) (lf 6510321741)) (node (lf 1040507) (lf 130855843250256) (lf 1040507) (lf 1040507))) (node (node (lf 57727112241161) (lf 1008922877850550356) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 918836586618650682) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676901) (lf 93468018163726) (lf 15906676901) (lf 15906676901)) (lf 3490073)))) (node (node (node (node (lf 1335435) (lf 3506485) (lf 1335435) (lf 1335435)) (node (lf 128104447385737) (lf 6198817661073102192664) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 8265042170506912530496) (lf 59928820162573) (lf 59928820162573)) (node (lf 66528037642341) (lf 9002893891570336563214) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476770955) (lf 3342691) (lf 11476770955) (lf 11476770955)) (node (lf 132504104607913) (lf 8855392002071987912728) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510223433) (lf 1080977168320561230) (lf 6510223433) (lf 6510223433)) (node (lf 110621361578709332567834702) (lf 7674638259462424887334) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1237015) (lf 837756396002107422) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 954849990474891294) (lf 1564735) (lf 1564735)) (node (lf 5973385289) (lf 6493884492663606050824) (lf 5973385289) (lf 5973385289)) (node (lf 16846348531) (lf 9003074054247129382960) (lf 16846348531) (lf 16846348531))) (node (node (lf 86441664369572064459407374) (lf 918839888039215168) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111747289221) (lf 9371810780636921724982) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517712) (lf 828752500785184780) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902529118) (lf 9003074071839315427408) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (node (lf 3288686629) (lf 7822176175558769311768) (lf 3288686629) (lf 3288686629)) (node (lf 121510062301325) (lf 8855392024062220468288) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789388457) (lf 114359142055956) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5301723147) (lf 3252619) (lf 5301723147) (lf 5301723147)) (node (lf 7852040213) (lf 9371702681051725103134) (lf 7852040213) (lf 7852040213)) (node (lf 1080987069898670280) (lf 14161084424) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17114718439) (lf 8560226090190170095654) (lf 17114718439) (lf 17114718439))) (node (node (lf 12282159239) (lf 1144003926154002462) (lf 12282159239) (lf 12282159239)) (node (lf 12953575607) (lf 837761897721184296) (lf 12953575607) (lf 12953575607)) (node (lf 761931) (lf 90169080578056) (lf 761931) (lf 761931)) (node (lf 134706416615636) (lf 16376070260) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1400995) (lf 927851479636181027) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 8265096208204882935862) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876163) (lf 8781442889593360089100) (lf 1876163) (lf 1876163)) (lf 141304358904033))) (node (node (node (lf 11208302727) (lf 3457357) (lf 11208302727) (lf 11208302727)) (node (lf 11879637135) (lf 7600896311467144855576) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929465414) (lf 8855365006862502707272) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 8707628904894762926116) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435940873) (lf 3359103) (lf 5435940873) (lf 5435940873)) (node (lf 9076653869361651925158) (lf 8264979101420431556638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8117540287063797563540) (lf 14161362986) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312605488242360368) (lf 130853293113386) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12416393353) (lf 918841538581725238) (lf 12416393353) (lf 12416393353)) (node (lf 21475369022) (lf 7600977385056530694184) (lf 21475369022) (lf 21475369022)) (node (lf 1827019) (lf 8781442887394336833544) (lf 1827019) (lf 1827019)) (node (lf 17114783987) (lf 114361960628286) (lf 17114783987) (lf 17114783987))) (node (node (lf 15503532199) (lf 112158239719459) (lf 15503532199) (lf 15503532199)) (node (lf 114912455614601) (lf 9371810782835944980538) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258181) (lf 134149814779916) (lf 7047258181) (lf 7047258181)) (lf 3293449))) (node (node (node (lf 110511187370119) (lf 3359067) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071961176731369614) (lf 7822320290746845429784) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 44535523156041) (lf 9371873843126332932172) (lf 44535523156041) (lf 44535523156041)) (node (lf 893029) (lf 107763145932836) (lf 893029) (lf 893029))) (node (node (lf 12013756563) (lf 878307490654584856) (lf 12013756563) (lf 12013756563)) (node (lf 34638576115755) (lf 8855337962174994251806) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827033) (lf 14161674320) (lf 1827033) (lf 1827033)) (node (lf 132507057660081) (lf 129754184122416) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12550660251) (lf 954865386523361338) (lf 12550660251) (lf 12550660251)) (node (lf 565315) (lf 7084387493895012302902) (lf 565315) (lf 565315)) (node (lf 761933) (lf 8560226073697495678984) (lf 761933) (lf 761933)) (node (lf 8523833459) (lf 130857453863016) (lf 8523833459) (lf 8523833459))) (node (node (lf 57727649128457) (lf 116559172272212) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302231115) (lf 8855364999165921312826) (lf 5302231115) (lf 5302231115)) (node (lf 9003074085041038983332) (lf 8707655914397899292686) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440927))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716705222823) (lf 1080987066810892384) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893214411) (lf 954865383637680186) (lf 13893214411) (lf 13893214411)) (node (lf 16040927463) (lf 1062950676659535886) (lf 16040927463) (lf 16040927463))) (node (node (lf 756688309476966532) (lf 3375457) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 401449) (lf 7600977376260437671960) (lf 401449) (lf 401449)) (node (lf 62127843434569) (lf 8855446073854818779212) (lf 62127843434569) (lf 62127843434569)) (node (lf 131957302051044) (lf 134151425392676) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5704425491) (lf 1008895936929988632) (lf 5704425491) (lf 5704425491)) (node (lf 138001528610995) (lf 8265060166213724373022) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023635) (lf 16376291444) (lf 2023635) (lf 2023635)) (node (lf 9445818464107210014928) (lf 8560172052492199690288) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10403094669) (lf 1080966176089964602) (lf 10403094669) (lf 10403094669)) (node (lf 1613893) (lf 8264979114614571089974) (lf 1613893) (lf 1613893)) (node (lf 1810645) (lf 1153051256106614792) (lf 1810645) (lf 1810645)) (node (lf 16846315707) (lf 17181802604) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 872488965) (lf 3359035) (lf 872488965) (lf 872488965)) (node (lf 6789194545579406164104) (lf 7526983234382605828120) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100344827939109294114947084) (lf 7822338327135587500096) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500509225) (lf 1153055654555844622) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624500363) (lf 3342697) (lf 13624500363) (lf 13624500363)) (node (lf 133603213631667) (lf 9371954879332323426328) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178595533) (lf 9371954912317672259668) (lf 132505178595533) (lf 132505178595533)) (node (lf 13503584176538450182222) (lf 936849888703545382) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 2080563219) (lf 878307491057238046) (lf 2080563219) (lf 2080563219)) (node (lf 69823350956087) (lf 1080950780041494558) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510288921) (lf 6051171642093026263048) (lf 6510288921) (lf 6510288921)) (node (lf 8121131123) (lf 114361155321906) (lf 8121131123) (lf 8121131123))) (node (node (lf 1581215) (lf 954870336271843392) (lf 1581215) (lf 1581215)) (node (lf 8412670172895966150788) (lf 8855337975369133785142) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17248821469) (lf 828753600296828940) (lf 17248821469) (lf 17248821469)) (node (lf 141304358985967) (lf 9003074085033454960744) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11074183301) (lf 3293509) (lf 11074183301) (lf 11074183301)) (node (lf 7315218445) (lf 7084369463003828371480) (lf 7315218445) (lf 7315218445)) (node (lf 130306960629901) (lf 9371954901322555981888) (lf 130306960629901) (lf 130306960629901)) (node (lf 8855486620552901755048) (lf 1153055654958497812) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10671480971) (lf 3473785) (lf 10671480971) (lf 10671480971)) (node (lf 34638307680295) (lf 7600878300367170224158) (lf 34638307680295) (lf 34638307680295)) (node (lf 1990867) (lf 14966423564) (lf 1990867) (lf 1990867)) (node (lf 62129856946281) (lf 97867943788586) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1261056275853262868) (lf 900812295390167080) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 140200551866551) (lf 7822284270745919422504) (lf 140200551866551) (lf 140200551866551)) (node (lf 1007699) (lf 91268592222216) (lf 1007699) (lf 1007699)) (node (lf 16443539668) (lf 1044949475108126800) (lf 16443539668) (lf 16443539668))) (node (node (lf 92370051022980) (lf 109962102505544) (lf 92370051022980) (lf 92370051022980)) (node (lf 57729796874309) (lf 1008906380142968886) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892515) (lf 882806691430170636) (lf 1892515) (lf 1892515)) (lf 141304291655872))) (node (node (node (lf 13356032135) (lf 3457359) (lf 13356032135) (lf 13356032135)) (node (lf 12819194023) (lf 9371783742546483036184) (lf 12819194023) (lf 12819194023)) (node (lf 131405666967755) (lf 9371900862525073948744) (lf 131405666967755) (lf 131405666967755)) (node (lf 15772246187) (lf 8707655926492527198244) (lf 15772246187) (lf 15772246187))) (node (node (lf 5436219401) (lf 3506559) (lf 5436219401) (lf 5436219401)) (node (lf 106115288719529) (lf 7527136360068471586846) (lf 106115288719529) (lf 106115288719529)) (node (lf 974937) (lf 950373882396278832) (lf 974937) (lf 974937)) (node (lf 132507192107185) (lf 97868346441776) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269787) (lf 1080963977066709046) (lf 1269787) (lf 1269787)) (node (lf 12953575609) (lf 7822347321140702724136) (lf 12953575609) (lf 12953575609)) (node (lf 1728667) (lf 1044936277747367944) (lf 1728667) (lf 1728667)) (node (lf 1144050111280365750) (lf 127556503011396) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 8486322021408760414342) (lf 954876383787122766) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668971721) (lf 8855337977568157040698) (lf 128107668971721) (lf 128107668971721)) (node (lf 6778560549) (lf 9003074034455920082956) (lf 6778560549) (lf 6778560549)) (lf 3457297)))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 1335429) (lf 1335429)) (node (lf 128105521160359) (lf 123158389522528) (lf 128105521160359) (lf 128105521160359)) (node (lf 13893197963) (lf 9371954898024021098554) (lf 13893197963) (lf 13893197963)) (node (lf 16577847527) (lf 127552879132686) (lf 16577847527) (lf 16577847527))) (node (node (lf 900812294652502148) (lf 3490145) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4362477609) (lf 918817894920978456) (lf 4362477609) (lf 4362477609)) (node (lf 7583965263) (lf 1144026463994839116) (lf 7583965263) (lf 7583965263)) (node (lf 131957302001868) (lf 1153049058962374692) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 5704425477) (lf 89620399194136) (lf 5704425477) (lf 5704425477)) (node (lf 138001260109995) (lf 7822347315643144585246) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826967) (lf 2097247) (lf 1826967) (lf 1826967)) (node (lf 9445818464106941382832) (lf 9002947953457562779696) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14832279693) (lf 102262634995770) (lf 14832279693) (lf 14832279693)) (node (lf 97926681115943859833552900) (lf 7379562420672666271798) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1040479) (lf 78074720927756) (lf 1040479) (lf 1040479)) (node (lf 208915397509228) (lf 1153035866970128452) (lf 208915397509228) (lf 208915397509228)))) (node (node (node (lf 2483134469) (lf 3244351) (lf 2483134469) (lf 2483134469)) (node (lf 8560118009301034123400) (lf 8855148807692109463576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912724082829) (lf 9371864829330008408128) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807751456828358694338600) (lf 828759098391920660) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5167489035) (lf 3342703) (lf 5167489035) (lf 5167489035)) (node (lf 1089973376620322978) (lf 6862945487022662680606) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123709085556937) (lf 1080987063925211232) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735783) (lf 107763280150566) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671562903) (lf 954870333990141982) (lf 10671562903) (lf 10671562903)) (node (lf 69823216705567) (lf 7084387486198430908456) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101272277) (lf 78074452492296) (lf 15101272277) (lf 15101272277)) (node (lf 7852679253) (lf 1153055656971763762) (lf 7852679253) (lf 7852679253))) (node (node (lf 1843393) (lf 1080971125838446656) (lf 1843393) (lf 1843393)) (node (lf 5302181895) (lf 7822338321638029361206) (lf 5302181895) (lf 5302181895)) (node (lf 9445746397716005191888) (lf 828755799320117260) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 140204578889967))) (node (node (node (lf 1006706695) (lf 3408201) (lf 1006706695) (lf 1006706695)) (node (lf 7315169293) (lf 8264961083723387158552) (lf 7315169293) (lf 7315169293)) (node (lf 8707854109071898132620) (lf 7600977402648716738632) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 91270471270436) (lf 7449976939) (lf 7449976939))) (node (node (lf 13892706439) (lf 3219847) (lf 13892706439) (lf 13892706439)) (node (lf 11437512784544503578646) (lf 819742001653530654) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974726248130400632900) (lf 14161313828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 1062950678538584106) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 101715094462613) (lf 837769590141796387) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819292319) (lf 9371810772940340330536) (lf 12819292319) (lf 12819292319)) (node (lf 1007643) (lf 93467615510536) (lf 1007643) (lf 1007643)) (node (lf 8121147495) (lf 1062977067757174888) (lf 8121147495) (lf 8121147495))) (node (node (lf 125355399856260) (lf 1144024264971190339) (lf 125355399856260) (lf 125355399856260)) (node (lf 99135754527527676485877828) (lf 7379562422871689527354) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990851) (lf 1098979473544347660) (lf 1990851) (lf 1990851)) (lf 3162371))) (node (node (node (lf 4899020807) (lf 3424597) (lf 4899020807) (lf 4899020807)) (node (lf 16040583339) (lf 7822284261949826400280) (lf 16040583339) (lf 16040583339)) (node (lf 131405532717199) (lf 1080973869785677896) (lf 131405532717199) (lf 131405532717199)) (node (lf 7315742797) (lf 97867541135396) (lf 7315742797) (lf 7315742797))) (node (node (lf 1225023082331226120) (lf 734173610880778264) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 864792845495894168) (lf 8855301933377975222302) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 679959) (lf 140751649767472) (lf 679959) (lf 679959)) (node (lf 141303419363505) (lf 1062950678941237296) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3959644171) (lf 864793393975787578) (lf 3959644171) (lf 3959644171)) (node (lf 17248559295) (lf 8855392010868080934952) (lf 17248559295) (lf 17248559295)) (node (lf 9224371956932425629850) (lf 107761266884616) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1693419988264484952) (lf 17181474884) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 57727112241189) (lf 113260637388878) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769540) (lf 7822338323837052616762) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241445) (lf 90169483231246) (lf 15638241445) (lf 15638241445)) (lf 3408153)))) (node (node (node (node (lf 1335431) (lf 3506477) (lf 1335431) (lf 1335431)) (node (lf 128104984289445) (lf 1144046259834699888) (lf 128104984289445) (lf 128104984289445)) (node (lf 42336231399437) (lf 7527172407557188288576) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266164902) (lf 17181032462) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033287691) (lf 3195235) (lf 5033287691) (lf 5033287691)) (node (lf 12953460905) (lf 927825094175735832) (lf 12953460905) (lf 12953460905)) (node (lf 6510223437) (lf 8855446074954330406990) (lf 6510223437) (lf 6510223437)) (node (lf 69826572574799) (lf 93469628776486) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295441557) (lf 1144021517937393688) (lf 14295441557) (lf 14295441557)) (node (lf 1126004372998013082) (lf 9371873817837565493278) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9076798002143725928598) (lf 140753864646772) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577896691) (lf 9003056039848619868208) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613777399830) (lf 900825489529700416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377215173) (lf 8265006136212335362102) (lf 125908377215173) (lf 125908377215173)) (node (lf 2089183) (lf 81373255860236) (lf 2089183) (lf 2089183)) (node (lf 208914994790492) (lf 9003056057440805912656) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 4630814725) (lf 4630814725)) (node (lf 12550758539) (lf 7084306412609045069848) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323589) (lf 927847084408291392) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789404841) (lf 12349243412) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13758472325) (lf 3482023) (lf 13758472325) (lf 13758472325)) (node (lf 3422855189) (lf 7822176178857304195102) (lf 3422855189) (lf 3422855189)) (node (lf 1008921229322191048) (lf 1004392885984198664) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114734831) (lf 130853024677926) (lf 17114734831) (lf 17114734831))) (node (node (lf 12282159251) (lf 1080971123556745246) (lf 12282159251) (lf 12282159251)) (node (lf 106115691405495) (lf 7822257249148155150376) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101272217) (lf 81372987424776) (lf 15101272217) (lf 15101272217)) (node (lf 8121131093) (lf 15570763880) (lf 8121131093) (lf 8121131093))) (node (node (lf 352291) (lf 1144021520621748288) (lf 352291) (lf 352291)) (node (lf 13490512007) (lf 8265069186607118663734) (lf 13490512007) (lf 13490512007)) (node (lf 1892581) (lf 96766418878476) (lf 1892581) (lf 1892581)) (lf 9445881521099197104318))) (node (node (node (lf 2617368583) (lf 3539273) (lf 2617368583) (lf 2617368583)) (node (lf 11879669903) (lf 7084387477402337886232) (lf 11879669903) (lf 11879669903)) (node (lf 61028331806791) (lf 9371864833728054919240) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040960235) (lf 6494019616045590200356) (lf 16040960235) (lf 16040960235))) (node (node (lf 3288457229) (lf 3441021) (lf 3288457229) (lf 3288457229)) (node (lf 135802102669491) (lf 7527109338470707314718) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007206549) (lf 1004399485067329574) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129722499121) (lf 114360618450986) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268876937) (lf 900819985864507427) (lf 10268876937) (lf 10268876937)) (node (lf 9371810785588751548574) (lf 8265042157312772997160) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1810635) (lf 7231916385199915925512) (lf 1810635) (lf 1810635)) (node (lf 8523800679) (lf 1099008063799459948) (lf 8523800679) (lf 8523800679))) (node (node (lf 10847144912192639614982) (lf 1080976068271767587) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99135754527527676485861384) (lf 8265006138411358617658) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876069) (lf 127552744914956) (lf 1876069) (lf 1876069)) (lf 3326211))) (node (node (node (lf 40134926082057) (lf 3408215) (lf 40134926082057) (lf 40134926082057)) (node (lf 855780697633505422) (lf 9371810764144247308312) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8781650092566125265038) (lf 8265069198701746569292) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 925805) (lf 1062950678135930916) (lf 925805) (lf 925805))) (node (node (lf 10134659219) (lf 837753098071392280) (lf 10134659219) (lf 10134659219)) (node (lf 864792845495894168) (lf 7600959365160463040542) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 974871) (lf 134154580066420) (lf 974871) (lf 974871)) (node (lf 132507057856689) (lf 107763951239216) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1532059) (lf 918836583665786938) (lf 1532059) (lf 1532059)) (node (lf 17248559281) (lf 9371954888128416448552) (lf 17248559281) (lf 17248559281)) (node (lf 794717) (lf 130851011411976) (lf 794717) (lf 794717)) (node (lf 1007731) (lf 134154378182736) (lf 1007731) (lf 1007731))) (node (node (lf 26940786647049) (lf 1080980466318344227) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769480) (lf 9371864826031473524794) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547845) (lf 828759097989267470) (lf 16443547845) (lf 16443547845)) (lf 3522841)))) (node (node (node (node (lf 1597579) (lf 3359031) (lf 1597579) (lf 1597579)) (node (lf 101716705222793) (lf 6715326495137909162008) (lf 101716705222793) (lf 101716705222793)) (node (lf 59928551661581) (lf 8855337980866691924032) (lf 59928551661581) (lf 59928551661581)) (node (lf 66527500738601) (lf 8707800029585975410702) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13624254603) (lf 3178857) (lf 13624254603) (lf 13624254603)) (node (lf 131954281685160) (lf 954846691940007960) (lf 131954281685160) (lf 131954281685160)) (node (lf 7583965257) (lf 9372026966613175435342) (lf 7583965257) (lf 7583965257)) (node (lf 13503584177088541573222) (lf 8560081975002093977638) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1677910035) (lf 837759151492251678) (lf 1677910035) (lf 1677910035)) (node (lf 35738356244535) (lf 9371900839435329765406) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120901717) (lf 828739306377019400) (lf 8120901717) (lf 8120901717)) (node (lf 16577880243) (lf 1153052358302613552) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546511) (lf 918841539252813888) (lf 10671546511) (lf 10671546511)) (node (lf 8412670172896167502018) (lf 7527172402059630149686) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600517712) (lf 90169349013516) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902398014) (lf 1153051260938453072) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 3288686605) (lf 8264898033328603856920) (lf 3288686605) (lf 3288686605)) (node (lf 130306155323533) (lf 954868682172563520) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108474212521) (lf 129752305074196) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2080497671) (lf 3375481) (lf 2080497671) (lf 2080497671)) (node (lf 169332575715364) (lf 6863008537417445982238) (lf 169332575715364) (lf 169332575715364)) (node (lf 1080987069898653896) (lf 14966390792) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16040911055) (lf 828759099868315690) (lf 16040911055) (lf 16040911055))) (node (node (lf 6715326495144419672198) (lf 1144021518340046878) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140200686117047) (lf 9371783751342576058408) (lf 140200686117047) (lf 140200686117047)) (node (lf 1007709) (lf 7231862342004387381256) (lf 1007709) (lf 1007709)) (node (lf 16443654372) (lf 2097336) (lf 16443654372) (lf 16443654372))) (node (node (lf 1466531) (lf 954873085252239432) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 8855392018564662329398) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 1153018271025725452) (lf 1876131) (lf 1876131)) (lf 141304358904001))) (node (node (node (lf 13355786375) (lf 3490125) (lf 13355786375) (lf 13355786375)) (node (lf 16040468647) (lf 7822257240352062128152) (lf 16040468647) (lf 16040468647)) (node (lf 100948774286038799349235726) (lf 927851482454802504) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846282987) (lf 828759099465662500) (lf 16846282987) (lf 16846282987))) (node (node (lf 5436219407) (lf 3383707) (lf 5436219407) (lf 5436219407)) (node (lf 9076653869361651925142) (lf 8855274911780210950174) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 14966669354) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312604388730732592) (lf 134151828045866) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14563877001) (lf 954870335600754742) (lf 14563877001) (lf 14563877001)) (node (lf 175926223028272) (lf 8265060171711282511912) (lf 175926223028272) (lf 175926223028272)) (node (lf 2056415) (lf 1153018270757289992) (lf 2056415) (lf 2056415)) (node (lf 16577880247) (lf 127556100358206) (lf 16577880247) (lf 16577880247))) (node (node (lf 100616656707719) (lf 112158239719491) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035269) (lf 7527172404258653405242) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258149) (lf 17181016076) (lf 7047258149) (lf 7047258149)) (lf 3326217))) (node (node (node (lf 110512261111943) (lf 3391835) (lf 110512261111943) (lf 110512261111943)) (node (lf 1071961176731336846) (lf 8265042148516679974936) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 53331750412365) (lf 8265096220299510841420) (lf 53331750412365) (lf 53331750412365)) (node (lf 893005) (lf 114360215797796) (lf 893005) (lf 893005))) (node (node (lf 7748434236364146507923) (lf 900827138058944536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 900806794946347038) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777863) (lf 14966980688) (lf 1777863) (lf 1777863)) (node (lf 141303419314385) (lf 130853695766576) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12550627475) (lf 954870335869190202) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 7379535399074901999670) (lf 581699) (lf 581699)) (node (lf 15101305045) (lf 1153035862943596552) (lf 15101305045) (lf 15101305045)) (node (lf 8523833403) (lf 134155988795496) (lf 8523833403) (lf 8523833403))) (node (node (lf 97318121824421) (lf 116561319755860) (lf 97318121824421) (lf 97318121824421)) (node (lf 7181279307) (lf 927843785873408058) (lf 7181279307) (lf 7181279307)) (node (lf 7449944167) (lf 9002803819577788989454) (lf 7449944167) (lf 7449944167)) (lf 3473695))))) (node (node (node (node (node (lf 1106053) (lf 3227943) (lf 1106053) (lf 1106053)) (node (lf 97318121824393) (lf 1080987063388209219) (lf 97318121824393) (lf 97318121824393)) (node (lf 15772262603) (lf 9371900854828492554298) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 1098979473678565390) (lf 16577798375) (lf 16577798375))) (node (node (lf 900803497552822404) (lf 3408225) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 532529) (lf 7822338305145354944536) (lf 532529) (lf 532529)) (node (lf 5436465225) (lf 1008918474770874444) (lf 5436465225) (lf 5436465225)) (node (lf 1080994218402152652) (lf 17181212708) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1677893637) (lf 1008913529116033048) (lf 1677893637) (lf 1677893637)) (node (lf 105015911211163) (lf 8855355976573503766558) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728663) (lf 16376389748) (lf 1728663) (lf 1728663)) (node (lf 9445818464107210014896) (lf 8560226095687728234544) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1220749) (lf 1080971125435793466) (lf 1220749) (lf 1220749)) (node (lf 46734412161093) (lf 8855274924974350483510) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810637) (lf 1153055654153191432) (lf 1810637) (lf 1810637)) (node (lf 16846250171) (lf 17181818990) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 1409359877) (lf 1409359877)) (node (lf 8560118009301034123428) (lf 7600770210677578252312) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344827939107644646129676) (lf 8265060184905422045248) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108807751488355205487820872) (lf 90169885884436) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 7453250302387237781643) (lf 3162479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945163411) (lf 1080947481506611224) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085573321) (lf 1080980466855444564) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735787) (lf 1044936279760633894) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080563207) (lf 900827138461597726) (lf 2080563207) (lf 2080563207)) (node (lf 69823350956063) (lf 9372026940224896368670) (lf 69823350956063) (lf 69823350956063)) (node (lf 8120901705) (lf 6124958618387998687240) (lf 8120901705) (lf 8120901705)) (node (lf 66528306159701) (lf 129754318340146) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1843359) (lf 1008911880586788928) (lf 1843359) (lf 1843359)) (node (lf 1630279) (lf 900819989085880374) (lf 1630279) (lf 1630279)) (node (lf 15101272273) (lf 91268860657676) (lf 15101272273) (lf 15101272273)) (node (lf 141304358985919) (lf 1153052362060709992) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 13221666949) (lf 13221666949)) (node (lf 3288637453) (lf 7379517368183718068248) (lf 3288637453) (lf 3288637453)) (node (lf 8707854109071898132676) (lf 1080969471739166784) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1049465172316979368) (lf 6272640672762163413028) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113810124955787) (lf 3506553) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638307581975) (lf 7822239229252087496734) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728659) (lf 14161182740) (lf 1728659) (lf 1728659)) (node (lf 62129856946257) (lf 12349423658) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330573011789929414664) (lf 1008898686447255592) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819325087) (lf 8265006128515753967656) (lf 12819325087) (lf 12819325087)) (node (lf 679963) (lf 8560036922513145774088) (lf 679963) (lf 679963)) (node (lf 2023543) (lf 1062963873617641552) (lf 2023543) (lf 2023543))) (node (node (lf 125355601207458) (lf 109964249989192) (lf 125355601207458) (lf 125355601207458)) (node (lf 44535120437257) (lf 9371954895824997842998) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990891) (lf 1044936278015803404) (lf 1990891) (lf 1990891)) (lf 1157564758318907584))) (node (node (node (lf 7305658333200028598407) (lf 3539279) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11476983951) (lf 7379562404179991855128) (lf 11476983951) (lf 11476983951)) (node (lf 114912858300559) (lf 8855446071655795523656) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224444023324234301610) (lf 8781442902787499622436) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1225005487863463944) (lf 3539327) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 106115288719513) (lf 7600923336363444011038) (lf 106115288719513) (lf 106115288719513)) (node (lf 729111) (lf 1044951123838697520) (lf 729111) (lf 729111)) (node (lf 141303419363561) (lf 12349472816) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2080595987) (lf 100066497855542) (lf 2080595987) (lf 2080595987)) (node (lf 141300197744825) (lf 8265069178910537269288) (lf 141300197744825) (lf 141300197744825)) (node (lf 2056395) (lf 1062950676256882696) (lf 2056395) (lf 2056395)) (node (lf 13872496543863466164312) (lf 129755526299716) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1384489) (lf 1008919579315667022) (lf 1384489) (lf 1384489)) (node (lf 119311039013001) (lf 900822188109135930) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906709733) (lf 1153051256375050252) (lf 15906709733) (lf 15906709733)) (lf 3490065)))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 1597573) (lf 1597573)) (node (lf 128104447402121) (lf 1144037461594194016) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634004080183119200394) (lf 1080966173204283450) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911047) (lf 129751902421006) (lf 16040911047) (lf 16040911047))) (node (node (lf 1006739467) (lf 3514795) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446953) (lf 9371864807339775852568) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750395977) (lf 8855392031758801862734) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 1153051257985663012) (lf 1957999) (lf 1957999))) (node (node (lf 10268876947) (lf 83570937323544) (lf 10268876947) (lf 10268876947)) (node (lf 855786745484361882) (lf 8265069173412979130398) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2023623) (lf 2097375) (lf 2023623) (lf 2023623)) (node (lf 9445818463007429755056) (lf 1153035865627951152) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 120956615032972) (lf 107214866939962) (lf 120956615032972) (lf 120956615032972)) (node (lf 117111747322053) (lf 7527136373262611120182) (lf 117111747322053) (lf 117111747322053)) (node (lf 778271) (lf 7674485122781442850828) (lf 778271) (lf 778271)) (node (lf 208915397509212) (lf 1153055658179723332) (lf 208915397509212) (lf 208915397509212)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 4630618117) (lf 4630618117)) (node (lf 8560118009301034107016) (lf 711652312061558808) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 130305886871749) (lf 7822347334334842257472) (lf 130305886871749) (lf 130305886871749)) (node (lf 108807751488355205487591464) (lf 96766955749396) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5167489029) (lf 3375473) (lf 5167489029) (lf 5167489029)) (node (lf 1089971177395601554) (lf 7084306415907579953182) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132505178579145) (lf 9372026976508780085344) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192058063) (lf 114360350015526) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10268893319) (lf 1008895937332641822) (lf 10268893319) (lf 10268893319)) (node (lf 69823216672799) (lf 7379535391378320605224) (lf 69823216672799) (lf 69823216672799)) (node (lf 14564368585) (lf 7674485120582419595272) (lf 14564368585) (lf 14564368585)) (node (lf 8121131109) (lf 12752191550) (lf 8121131109) (lf 8121131109))) (node (node (lf 123158188507288) (lf 105564055994432) (lf 123158188507288) (lf 123158188507288)) (node (lf 98531217785703672605851654) (lf 8265060179407863906358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843877) (lf 93467883945996) (lf 843877) (lf 843877)) (lf 140204578824383))) (node (node (node (lf 1543577607) (lf 3424585) (lf 1543577607) (lf 1543577607)) (node (lf 1351139265060618252) (lf 8855256894083166552088) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 8707854107422429315212) (lf 8265060189303468556360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742795) (lf 7674593222366639472676) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892837519) (lf 3375485) (lf 13892837519) (lf 13892837519)) (node (lf 11437512780695877238806) (lf 9371765731446508404766) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 102762089264516544363790356) (lf 14966620196) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856716849) (lf 1098979475557613610) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268893321) (lf 837769597188259894) (lf 10268893321) (lf 10268893321)) (node (lf 17114325175) (lf 7527172394363048755240) (lf 17114325175) (lf 17114325175)) (node (lf 104576584825608356753915930) (lf 1153014972222357512) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121147447) (lf 1099005864776204392) (lf 8121147447) (lf 8121147447))) (node (node (lf 10847144912192706764834) (lf 1144024269602144328) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 99135164195684672269221896) (lf 7527136375461634375738) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990819) (lf 104463000387596) (lf 1990819) (lf 1990819)) (lf 3195139))) (node (node (node (lf 2751668233) (lf 3473749) (lf 2751668233) (lf 2751668233)) (node (lf 16040419471) (lf 8265006119719660945432) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125297862) (lf 9372026963314640552008) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 893035) (lf 12349374500) (lf 893035) (lf 893035))) (node (node (lf 1225023082331209736) (lf 878288798956634136) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 105565532897448) (lf 864777997927317534) (lf 105565532897448) (lf 105565532897448)) (node (lf 778263) (lf 140752455073840) (lf 778263) (lf 778263)) (node (lf 132507191877809) (lf 1098979475960266800) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302683) (lf 864793387533336634) (lf 1302683) (lf 1302683)) (node (lf 12953526449) (lf 9371900844932887904296) (lf 12953526449) (lf 12953526449)) (node (lf 1810525) (lf 114358336749576) (lf 1810525) (lf 1810525)) (node (lf 1693419988130267224) (lf 127557308317776) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 26940786663433) (lf 113262784872526) (lf 26940786663433) (lf 26940786663433)) (node (lf 7969930299079227113608) (lf 8265060181606887161914) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443613413) (lf 91268994875406) (lf 16443613413) (lf 16443613413)) (lf 3424537)))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 1597575) (lf 1597575)) (node (lf 101716168319113) (lf 139648916504696) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162629) (lf 7600959383852160712768) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 1153025967741452302) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3228003) (lf 9597722763) (lf 9597722763)) (node (lf 16174686377) (lf 9371873814539030609944) (lf 16174686377) (lf 16174686377)) (node (lf 7583965261) (lf 1008919574282502222) (lf 7583965261) (lf 7583965261)) (node (lf 69826438324303) (lf 828759099599880230) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14295408773) (lf 819744752982736926) (lf 14295408773) (lf 14295408773)) (node (lf 1126002723126591642) (lf 8265096195010743402526) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1777753) (lf 140753864745076) (lf 1777753) (lf 1777753)) (node (lf 16846332147) (lf 1153049059767681072) (lf 16846332147) (lf 16846332147))) (node (node (lf 10551960982613777399822) (lf 900825483422752832) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111478853765) (lf 8855301946572114755638) (lf 117111478853765) (lf 117111478853765)) (node (lf 1826975) (lf 6272631652368769122316) (lf 1826975) (lf 1826975)) (node (lf 2089087) (lf 1153049061915164752) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9463472261) (lf 3473729) (lf 9463472261) (lf 9463472261)) (node (lf 15772115115) (lf 7379454317788934766616) (lf 15772115115) (lf 15772115115)) (node (lf 114912724033677) (lf 9371873836529263165504) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608430249) (lf 1062950677062189076) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112159649513604) (lf 3506545) (lf 112159649513604) (lf 112159649513604)) (node (lf 7852154917) (lf 8264898036627138740254) (lf 7852154917) (lf 7852154917)) (node (lf 1080978823360118984) (lf 1004393985495842824) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16175194319) (lf 134151559610406) (lf 16175194319) (lf 16175194319))) (node (node (lf 10671546503) (lf 89620801847326) (lf 10671546503) (lf 10671546503)) (node (lf 12953575611) (lf 8264979106917989695528) (lf 12953575611) (lf 12953575611)) (node (lf 14564270233) (lf 6125057697579801018376) (lf 14564270233) (lf 14564270233)) (node (lf 958565) (lf 15839199340) (lf 958565) (lf 958565))) (node (node (lf 1351843) (lf 918844280247222307) (lf 1351843) (lf 1351843)) (node (lf 15503843527) (lf 8855364996966898057270) (lf 15503843527) (lf 15503843527)) (node (lf 1925349) (lf 7674638245168773726220) (lf 1925349) (lf 1925349)) (lf 9445881518900173848766))) (node (node (node (lf 9597689991) (lf 3391821) (lf 9597689991) (lf 9597689991)) (node (lf 16040468651) (lf 7379535382582227583000) (lf 16040468651) (lf 16040468651)) (node (lf 61028331806735) (lf 7822347338732888768584) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846266603) (lf 828755800930730020) (lf 16846266603) (lf 16846266603))) (node (node (lf 5435940877) (lf 3506557) (lf 5435940877) (lf 5435940877)) (node (lf 135802102669479) (lf 7600896314765679738910) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 1044957720237375526) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129454063665) (lf 127554758180906) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12416393365) (lf 900819985864613942) (lf 12416393365) (lf 12416393365)) (node (lf 1581121) (lf 900812292504485928) (lf 1581121) (lf 1581121)) (node (lf 2056413) (lf 7674638242969750470664) (lf 2056413) (lf 2056413)) (node (lf 8523800631) (lf 140753327554668) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282306727) (lf 1080976068271767619) (lf 12282306727) (lf 12282306727)) (node (lf 114912455614661) (lf 8855301948771138011194) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315726437) (lf 129751768203276) (lf 7315726437) (lf 7315726437)) (lf 3350935))) (node (node (node (lf 79791760605869319544422404) (lf 3424599) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1071961176731369638) (lf 7527172385566955733016) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8781650092016033906830) (lf 8855365009061525962828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194637) (lf 140749837729828) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013707411) (lf 878304192119652376) (lf 12013707411) (lf 12013707411)) (node (lf 105565532782744) (lf 7822320294045380313118) (lf 105565532782744) (lf 105565532782744)) (node (lf 103367511432038938879508502) (lf 14161576004) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419347153) (lf 114361021104176) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10671579283) (lf 918841538850160698) (lf 10671579283) (lf 10671579283)) (node (lf 1153027620231119024) (lf 1080956277599633448) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6241820749) (lf 134149546344456) (lf 6241820749) (lf 6241820749)) (node (lf 1007723) (lf 17181573200) (lf 1007723) (lf 1007723))) (node (node (lf 57727649128485) (lf 1080980466318344259) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443753096) (lf 7822347331036307374138) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 96766553096206) (lf 16443547813) (lf 16443547813)) (lf 3359007)))) (node (node (node (node (lf 1335443) (lf 3408183) (lf 1335443) (lf 1335443)) (node (lf 128105521225897) (lf 6862900447727854010392) (lf 128105521225897) (lf 128105521225897)) (node (lf 100344827939109294114947140) (lf 900825486644019264) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642313) (lf 9002947934765865107470) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476787339) (lf 3211625) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 9371900836136794882072) (lf 1466419) (lf 1466419)) (node (lf 7584096337) (lf 1144027563506466894) (lf 7584096337) (lf 7584096337)) (node (lf 13503521126143666995278) (lf 8707655927592038826022) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 2080579607) (lf 837756396606275614) (lf 2080579607) (lf 2080579607)) (node (lf 35738356244511) (lf 8855446048566051340318) (lf 35738356244511) (lf 35738356244511)) (node (lf 5973385241) (lf 76974940848136) (lf 5973385241) (lf 5973385241)) (node (lf 16846315699) (lf 1153055656837546032) (lf 16846315699) (lf 16846315699))) (node (node (lf 12819095695) (lf 927847087293972544) (lf 12819095695) (lf 12819095695)) (node (lf 7822338331541218279556) (lf 7600959378354602573878) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457348696) (lf 7231862344203410636812) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544365527102) (lf 1153052360450097232) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 10000375941) (lf 10000375941)) (node (lf 7315267627) (lf 756688308335345688) (lf 7315267627) (lf 7315267627)) (node (lf 130306960629957) (lf 9371900858127027437632) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789159081) (lf 134150351650836) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5301723143) (lf 3408249) (lf 5301723143) (lf 5301723143)) (node (lf 169332575715348) (lf 7084369466302363254814) (lf 169332575715348) (lf 169332575715348)) (node (lf 696403) (lf 1044957718224109576) (lf 696403) (lf 696403)) (node (lf 17114718415) (lf 96768432144426) (lf 17114718415) (lf 17114718415))) (node (node (lf 1253401) (lf 878301994170105896) (lf 1253401) (lf 1253401)) (node (lf 17114341567) (lf 7379562412976084877352) (lf 17114341567) (lf 17114341567)) (node (lf 761883) (lf 8560027915313891016712) (lf 761883) (lf 761883)) (node (lf 16443654356) (lf 936856486981271620) (lf 16443654356) (lf 16443654356))) (node (node (lf 335909) (lf 1008916278633300040) (lf 335909) (lf 335909)) (node (lf 44535120453701) (lf 954863184614424630) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925351) (lf 828760197366693900) (lf 1925351) (lf 1925351)) (lf 141303419248833))) (node (node (node (lf 10134610055) (lf 3359055) (lf 10134610055) (lf 10134610055)) (node (lf 12819243151) (lf 8264979098121896673304) (lf 12819243151) (lf 12819243151)) (node (lf 100949364644900102929465358) (lf 9371873840927309676616) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 96768029491236) (lf 16040943819) (lf 16040943819))) (node (node (lf 3288440841) (lf 3408255) (lf 3288440841) (lf 3288440841)) (node (lf 9076626847213796245654) (lf 837756400163045406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9002984002601856041108) (lf 14161412144) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107241) (lf 17181261866) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14564139161) (lf 1008906378532012067) (lf 14564139161) (lf 14564139161)) (node (lf 175926223028272) (lf 8855355982071061905448) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826971) (lf 97865662087176) (lf 1826971) (lf 1826971)) (node (lf 17114783975) (lf 129755123646526) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282290311) (lf 112163273244748) (lf 12282290311) (lf 12282290311)) (node (lf 114912455598217) (lf 7600959380553625829434) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693637) (lf 8707745985290935238668) (lf 7315693637) (lf 7315693637)) (lf 3293455))) (node (node (node (lf 92919001325701) (lf 3490139) (lf 92919001325701) (lf 92919001325701)) (node (lf 1071961176328683662) (lf 8855337958876459368472) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62127843434573) (lf 8855392030659290234956) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057873101) (lf 127554355527716) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1220629) (lf 918841536568459288) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957843482) (lf 9371846796239801221150) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2023641) (lf 15571083368) (lf 2023641) (lf 2023641)) (node (lf 141303419314353) (lf 134152230699056) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12550627467) (lf 1008908577555300387) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 7527109351664846848054) (lf 1614019) (lf 1614019)) (node (lf 15101305037) (lf 8707908112678497615880) (lf 15101305037) (lf 15101305037)) (node (lf 17114816755) (lf 17181769832) (lf 17114816755) (lf 17114816755))) (node (node (lf 101716168335525) (lf 1144030864524427348) (lf 101716168335525) (lf 101716168335525)) (node (lf 5167996939) (lf 9371873833230728282170) (lf 5167996939) (lf 5167996939)) (node (lf 7047274567) (lf 1153018271159943182) (lf 7047274567) (lf 7047274567)) (lf 3490079))))) (node (node (node (node (node (lf 1138821) (lf 3309863) (lf 1138821) (lf 1138821)) (node (lf 128104984289447) (lf 1080987068958376032) (lf 128104984289447) (lf 128104984289447)) (node (lf 13758980235) (lf 8855446063959214129210) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 107761669537806) (lf 15638257863) (lf 15638257863))) (node (node (lf 900812293645844612) (lf 3440993) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7583834161) (lf 8265060162915189489688) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192783) (lf 9371954907919625748556) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957302051020) (lf 8560226089090658467876) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 46730922074117) (lf 1080971123154092056) (lf 46730922074117) (lf 46730922074117)) (node (lf 138001528610987) (lf 918821193455861790) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827015) (lf 2097235) (lf 1827015) (lf 1827015)) (node (lf 8892402629997261095088) (lf 8707800048277673082928) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1810581) (lf 102262634922019) (lf 1810581) (lf 1810581)) (node (lf 97926681079912863791333380) (lf 837769594302578742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 794719) (lf 6493893502061884063756) (lf 794719) (lf 794719)) (node (lf 1144052310303654074) (lf 17181868148) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 2483101701) (lf 3440955) (lf 2483101701) (lf 2483101701)) (node (lf 8560081976655523119240) (lf 7822131139562495524888) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344827939109294114897932) (lf 8855355995265201438784) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108807751488355205487820840) (lf 828755799856988180) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1155085) (lf 3211631) (lf 1155085) (lf 1155085)) (node (lf 133603213598867) (lf 9372026936926361485336) (lf 133603213598867) (lf 133603213598867)) (node (lf 132505178595529) (lf 9372026969911710318676) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192090831) (lf 1062950678270148646) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3691241495) (lf 918841536971112478) (lf 3691241495) (lf 3691241495)) (node (lf 34638576148511) (lf 1144001175227400222) (lf 34638576148511) (lf 34638576148511)) (node (lf 5973286937) (lf 6493893499862860808200) (lf 5973286937) (lf 5973286937)) (node (lf 7852679253) (lf 134152364916786) (lf 7852679253) (lf 7852679253))) (node (node (lf 1581209) (lf 1008913531800387648) (lf 1581209) (lf 1581209)) (node (lf 5302198343) (lf 9371846809433940754486) (lf 5302198343) (lf 5302198343)) (node (lf 17248821465) (lf 1153012773467504652) (lf 17248821465) (lf 17248821465)) (node (lf 141304358953199) (lf 1153055660595642472) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 13221798021) (lf 13221798021)) (node (lf 7315267621) (lf 7527091320773662916632) (lf 7315267621) (lf 7315267621)) (node (lf 8117504253868195217548) (lf 9372026958916594040896) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080992019110232232) (lf 6494001601647080685604) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13892706443) (lf 3539321) (lf 13892706443) (lf 13892706443)) (node (lf 65425170161703) (lf 8264961087021922041886) (lf 65425170161703) (lf 65425170161703)) (node (lf 1744981) (lf 1004393987374891044) (lf 1744981) (lf 1744981)) (node (lf 62129856946225) (lf 882806693443436586) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1261056275853262856) (lf 1008913530189774888) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 17114325179) (lf 8855301938875533361192) (lf 17114325179) (lf 17114325179)) (node (lf 1007691) (lf 1153012773199069192) (lf 1007691) (lf 1007691)) (node (lf 8121147507) (lf 1098992670636671056) (lf 8121147507) (lf 8121147507))) (node (node (lf 1026913085091496068) (lf 1144024264971190307) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729259970569) (lf 1080963974181027894) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925315) (lf 1062950676525318156) (lf 1925315) (lf 1925315)) (lf 1157564758318907584))) (node (node (node (lf 1122313) (lf 3375445) (lf 1122313) (lf 1122313)) (node (lf 16040419495) (lf 7527136356769936703512) (lf 16040419495) (lf 16040419495)) (node (lf 131405666967695) (lf 1008916275747618888) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941613) (lf 1153018272636338212) (lf 1941613) (lf 1941613))) (node (node (lf 1225023080049508360) (lf 107215269134371) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 101717107875993) (lf 7822284265248361283614) (lf 101717107875993) (lf 101717107875993)) (node (lf 680007) (lf 1044957720908464176) (lf 680007) (lf 680007)) (node (lf 132507192074449) (lf 936849889374634032) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080595979) (lf 107214598504502) (lf 2080595979) (lf 2080595979)) (node (lf 12953575601) (lf 927833890268758056) (lf 12953575601) (lf 12953575601)) (node (lf 1663131) (lf 140749837500424) (lf 1663131) (lf 1663131)) (node (lf 1693419988264583272) (lf 130855037943876) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 26940786663461) (lf 1080977167783411747) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035209) (lf 9371846811632964010042) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443580645) (lf 1153055654421626892) (lf 16443580645) (lf 16443580645)) (lf 3522833)))) (node (node (node (node (lf 1138823) (lf 3326251) (lf 1138823) (lf 1138823)) (node (lf 101716705222821) (lf 1144037463741677664) (lf 101716705222821) (lf 101716705222821)) (node (lf 1679437) (lf 9372026955618059157562) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 130851414065166) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885787659) (lf 3539297) (lf 2885787659) (lf 2885787659)) (node (lf 7583703081) (lf 8265069170114444247064) (lf 7583703081) (lf 7583703081)) (node (lf 5436448841) (lf 954876378753957966) (lf 5436448841) (lf 5436448841)) (node (lf 62129856929871) (lf 1153055656032239652) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14295408787) (lf 107212585238552) (lf 14295408787) (lf 14295408787)) (node (lf 1126004372998078634) (lf 8855364983772758523934) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1630359) (lf 1098994321514725456) (lf 1630359) (lf 1630359)) (node (lf 1990771) (lf 8707908134668730171440) (lf 1990771) (lf 1990771))) (node (node (lf 1302559) (lf 1144016570873266234) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 7600923349557583544374) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843423) (lf 1152999579327774732) (lf 1843423) (lf 1843423)) (node (lf 208915397443676) (lf 8707908152260916215888) (lf 208915397443676) (lf 208915397443676)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 9371657641756916432920) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 8265069192104676802624) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807751488355205353373736) (lf 8707655917696434176020) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 630797) (lf 3408241) (lf 630797) (lf 630797)) (node (lf 1089973376418857106) (lf 7379454321087469649950) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132506252353741) (lf 1144037459111116896) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194343) (lf 127554489745446) (lf 16175194343) (lf 16175194343))) (node (node (lf 12282175639) (lf 1008913529518686238) (lf 12282175639) (lf 12282175639)) (node (lf 11732696719620923932726) (lf 7527109343968265453608) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 14564368537) (lf 8559928836122088685576) (lf 14564368537) (lf 14564368537)) (node (lf 8121131093) (lf 13154844740) (lf 8121131093) (lf 8121131093))) (node (node (lf 303139) (lf 107215269593152) (lf 303139) (lf 303139)) (node (lf 13893181639) (lf 8855355989767643299894) (lf 13893181639) (lf 13893181639)) (node (lf 876647) (lf 8707628891700623392780) (lf 876647) (lf 876647)) (lf 9445881521099734106334))) (node (node (node (lf 2617319431) (lf 3457353) (lf 2617319431) (lf 2617319431)) (node (lf 11879669927) (lf 819738703118647320) (lf 11879669927) (lf 11879669927)) (node (lf 8707854109071898083468) (lf 8855355999663247949896) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742763) (lf 8560036937906308562980) (lf 7315742763) (lf 7315742763))) (node (node (lf 927828394254614662) (lf 3391869) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015777091763) (lf 7084387480700872769566) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974726248130400632852) (lf 1044957720103157796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 104465013653546) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12416393367) (lf 878304194132918326) (lf 12416393367) (lf 12416393367)) (node (lf 140200551833759) (lf 7600959370658021179432) (lf 140200551833759) (lf 140200551833759)) (node (lf 1827037) (lf 828759097586614280) (lf 1827037) (lf 1827037)) (node (lf 8523800691) (lf 140753059119208) (lf 8523800691) (lf 8523800691))) (node (node (lf 10847144904496058220550) (lf 954875284275494988) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527523827993837576) (lf 7600923351756606799930) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1597603) (lf 107761535320076) (lf 1597603) (lf 1597603)) (lf 3252619))) (node (node (node (lf 4899151881) (lf 3490133) (lf 4899151881) (lf 4899151881)) (node (lf 16040386703) (lf 8855301930079440338968) (lf 16040386703) (lf 16040386703)) (node (lf 8191291231262545068174) (lf 1144024264971583560) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194661) (lf 936849888569327652) (lf 7584194661) (lf 7584194661))) (node (node (lf 1204243) (lf 837753097467224088) (lf 1204243) (lf 1204243)) (node (lf 105565532897432) (lf 9371810767442782191646) (lf 105565532897432) (lf 105565532897432)) (node (lf 974919) (lf 1728696) (lf 974919) (lf 974919)) (node (lf 141303419347177) (lf 140749837828144) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1269907) (lf 900827140340645946) (lf 1269907) (lf 1269907)) (node (lf 141300197695665) (lf 8855446054063609479208) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510321749) (lf 127552476479496) (lf 6510321749) (lf 6510321749)) (node (lf 2056315) (lf 129756331606096) (lf 2056315) (lf 2056315))) (node (node (lf 57727649128487) (lf 1144027568137027662) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560226109437932765320) (lf 8855355991966666555450) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676933) (lf 828755799454334990) (lf 15906676933) (lf 15906676933)) (lf 3473689)))) (node (node (node (node (lf 1204363) (lf 3424565) (lf 1204363) (lf 1204363)) (node (lf 128105521160357) (lf 139651063988344) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535388872717) (lf 7822320312737077985344) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642343) (lf 7674728318260832927758) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403029131) (lf 3309923) (lf 10403029131) (lf 10403029131)) (node (lf 16174817457) (lf 8265096191712208519192) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192777) (lf 9371954909019137376334) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438291535) (lf 96768163708966) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 954846693886673028) (lf 878301993499017246) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227823600260169882) (lf 8855392005370522796062) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288981) (lf 5239505895649074839560) (lf 6510288981) (lf 6510288981)) (node (lf 16443662515) (lf 8781713125362212110384) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960982613777367054) (lf 900827140743299136) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125908377247941) (lf 864791192066850870) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843297) (lf 6493992581253686394892) (lf 1843297) (lf 1843297)) (node (lf 69826975227967) (lf 8781713142954398154832) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 10000343173) (lf 3506497) (lf 10000343173) (lf 10000343173)) (node (lf 1053944578863022218) (lf 7527028270378879615000) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306960662733) (lf 8265096213702441074752) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789388489) (lf 1098979474081218580) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1171471) (lf 3391859) (lf 1171471) (lf 1171471)) (node (lf 7852154901) (lf 8855193846986918133790) (lf 7852154901) (lf 7852154901)) (node (lf 1080987069898670284) (lf 1004399483054063624) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 17114718443) (lf 17181229094) (lf 17114718443) (lf 17114718443))) (node (node (lf 12282224791) (lf 107212987891742) (lf 12282224791) (lf 12282224791)) (node (lf 140200686117051) (lf 8855274917277769089064) (lf 140200686117051) (lf 140200686117051)) (node (lf 1008925627771322520) (lf 6493992579054663139336) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 958549) (lf 15973417070) (lf 958549) (lf 958549))) (node (node (lf 1368227) (lf 918844288233209928) (lf 1368227) (lf 1368227)) (node (lf 13893165191) (lf 927841586850152502) (lf 13893165191) (lf 13893165191)) (node (lf 1990885) (lf 8707655913298387664908) (lf 1990885) (lf 1990885)) (lf 9408965512754617893054))) (node (node (node (lf 10134560903) (lf 3440973) (lf 10134560903) (lf 10134560903)) (node (lf 12819243175) (lf 7527109335172172431384) (lf 12819243175) (lf 12819243175)) (node (lf 61028197556295) (lf 8265069196502723313736) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726091) (lf 93469494558756) (lf 15906726091) (lf 15906726091))) (node (node (lf 3288457225) (lf 3539325) (lf 3288457225) (lf 3288457225)) (node (lf 7010591510958326464662) (lf 7822257243650597011486) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406084) (lf 140752454991910) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488510795824) (lf 129753781469226) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 101715094446217) (lf 900827140072210486) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926223028272) (lf 9371846801737359360040) (lf 175926223028272) (lf 175926223028272)) (node (lf 1810587) (lf 8560081958509419560968) (lf 1810587) (lf 1810587)) (node (lf 7986798647) (lf 140753864425588) (lf 7986798647) (lf 7986798647))) (node (node (lf 11342766215) (lf 1080976073842098252) (lf 11342766215) (lf 11342766215)) (node (lf 110514274869385) (lf 864793391090106426) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852597349) (lf 130851279847436) (lf 7852597349) (lf 7852597349)) (lf 3547567))) (node (node (node (lf 92919001325703) (lf 3490135) (lf 92919001325703) (lf 92919001325703)) (node (lf 1071953479747289230) (lf 7600959361861928157208) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1712209) (lf 927853681478058060) (lf 1712209) (lf 1712209)) (node (lf 7315693645) (lf 104464611000356) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013723795) (lf 864780748853870616) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 8265042151815214858270) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 13959323728) (lf 1777875) (lf 1777875)) (node (lf 141303419347121) (lf 127555160834096) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671579275) (lf 927848738104918074) (lf 10671579275) (lf 10671579275)) (node (lf 1597507) (lf 1144006672785539112) (lf 1597507) (lf 1597507)) (node (lf 761941) (lf 17180983304) (lf 761941) (lf 761941)) (node (lf 1007675) (lf 129757942218856) (lf 1007675) (lf 1007675))) (node (node (lf 57727112224777) (lf 1080980471888609364) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 8265069188806141919290) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 7674638246268285353998) (lf 15369543845) (lf 15369543845)) (lf 3408159)))) (node (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 128104984289417) (lf 7084261376612771282968) (lf 128104984289417) (lf 128104984289417)) (node (lf 100344237589254090412032012) (lf 9371846814931498893376) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642281) (lf 1153035863346249742) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624270987) (lf 3228009) (lf 13624270987) (lf 13624270987)) (node (lf 3959873587) (lf 8855446045267516456984) (lf 3959873587) (lf 3959873587)) (node (lf 114912858317001) (lf 8855446078252865290324) (lf 114912858317001) (lf 114912858317001)) (node (lf 13503584177088541573198) (lf 1153018272770555942) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1677910023) (lf 878304192522305566) (lf 1677910023) (lf 1677910023)) (node (lf 69823350956091) (lf 1008893186003435550) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288969) (lf 7231754255613330292744) (lf 6510288969) (lf 6510288969)) (node (lf 9224480056519836713138) (lf 12349489202) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8191210140077751713934) (lf 927848738507571264) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412634141899923931268) (lf 7822320307239519846454) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457348688) (lf 8707601870102859120652) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884494345342271550) (lf 1153055658985029712) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 11074117765) (lf 11074117765)) (node (lf 2885984269) (lf 9371702677753190219800) (lf 2885984269) (lf 2885984269)) (node (lf 121509793800333) (lf 8855446067257749012544) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080992019110461640) (lf 17181081620) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5301854223) (lf 3424633) (lf 5301854223) (lf 5301854223)) (node (lf 169332575600660) (lf 7379517371482252951582) (lf 169332575600660) (lf 169332575600660)) (node (lf 1745107) (lf 140752454746120) (lf 1745107) (lf 1745107)) (node (lf 9372026984762366017742) (lf 8707655929791062081578) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1261021641035644936) (lf 837761900606865448) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12819325111) (lf 7527136365566029725736) (lf 12819325111) (lf 12819325111)) (node (lf 1007711) (lf 1153011673687425032) (lf 1007711) (lf 1007711)) (node (lf 134706416615636) (lf 1062957276547874884) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 2751766533) (lf 1008916280780783688) (lf 2751766533) (lf 2751766533)) (node (lf 57729259987013) (lf 9371900852629469298742) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990887) (lf 97865930522636) (lf 1990887) (lf 1990887)) (lf 141304291786976))) (node (node (node (lf 11208351879) (lf 3408207) (lf 11208351879) (lf 11208351879)) (node (lf 16040583345) (lf 8855274908481676066840) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644900102929432590) (lf 8265096218100487585864) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 7674638258362913259556) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435924489) (lf 3441023) (lf 5435924489) (lf 5435924489)) (node (lf 9076653869361651826838) (lf 9371783745845017919518) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 14966718512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363565) (lf 1153055656434892842) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 119309428007049) (lf 1008906383028650038) (lf 119309428007049) (lf 119309428007049)) (node (lf 21475369008) (lf 918826691014000680) (lf 21475369008) (lf 21475369008)) (node (lf 1728715) (lf 12349145096) (lf 1728715) (lf 1728715)) (node (lf 17114783927) (lf 17181425726) (lf 17114783927) (lf 17114783927))) (node (node (lf 15503646887) (lf 1144026466477916236) (lf 15503646887) (lf 15503646887)) (node (lf 119310502109321) (lf 7822320309438543102010) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693605) (lf 1153035863212032012) (lf 7315693605) (lf 7315693605)) (lf 3375377))) (node (node (node (lf 110512261111941) (lf 3539291) (lf 110512261111941) (lf 110512261111941)) (node (lf 1450033) (lf 900803496411463704) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 954875279242330188) (lf 5436465229) (lf 5436465229)) (node (lf 132507057823949) (lf 129753378816036) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1677893651) (lf 927848735823216664) (lf 1677893651) (lf 1677893651)) (node (lf 105015911276715) (lf 7600977379558972555294) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777815) (lf 15839420524) (lf 1777815) (lf 1777815)) (node (lf 132506789224625) (lf 17181311024) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1269909) (lf 1008908582051905594) (lf 1269909) (lf 1269909)) (node (lf 1630403) (lf 7600896327959819272246) (lf 1630403) (lf 1630403)) (node (lf 1843421) (lf 9003056017858387312648) (lf 1843421) (lf 1843421)) (node (lf 17114816747) (lf 130857722298476) (lf 17114816747) (lf 17114816747))) (node (node (lf 92919941079177) (lf 1144030866671910996) (lf 92919941079177) (lf 92919941079177)) (node (lf 7181295691) (lf 8265096210403906191418) (lf 7181295691) (lf 7181295691)) (node (lf 7047274535) (lf 12349194254) (lf 7047274535) (lf 7047274535)) (lf 3522847))))))
set_option maxRecDepth 524288 in
private def p37493 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d347df511b8f36431c2ce51198c3a19c47bb51178a4a445630e876aa17f0fd485f45998a3e125c2cc5113898615aa85fc33f06220c4c15190bea22301bc6b6510f89de0f42886c7712181436e2be84af0b55222e28f84990b351fd6417883711b622343fa888b21b6064a85dd0bb023a223c0c987ff90761ffa885c2cb103f230440f51098286441e443910591821fb2881c57f21e144061ac877b02d220bc84bc8db212d43fe8428192a1fb2344467878ea1f70a7418850f9905e20dc46d888d0fea222c0c9853d0b3942de19190b72185420684088d8a1ef1ac423650f582420c9c87a50d3a1a61fd287ac5230b0e05a48708192a1971dfc3be85d08ffb1ff4865835aa1e7164c3c083490f6d136e25f858109b543c625f84daa1df0e3426b50ed824e4292875c5e50d0543a61fb844ca1cf12fc26b50e5911a222a871c0f5055143867e38142a1bf047485250dd8b260d4435987b481170ecc28940898112001404550db89ca167235cc6b70d72174286cc6b30f5d435e3bb878ca1ab1a9435585d0a1a3162c86850d391b6220a84bc58b212d43462ce888311b6425e3fa88d9212d426e28e84bd2135433e7d990cd86b2222c865c88d106d43263b88fb32182431e44190c591b62362861c58b0eaa0c8c3cd50c18b161d54196879aa17f08d42e850bd83be0b8285dc5230b3942e63cd90b791b2236c4178358a16b0c942c6857320fe427446784e311a222142ce50b382d21ddc2c68127053e0c9c17d882511a21fdc0c950b18eaa0c8c84e50af8222043401050ad875e0fca855cfe30f1942a646888cea13f147425e856f213d429e31784cea14b163418e81690325427e084909e90d321bc44688d50f19212e43488d11095428e3c68fe31f6521ae460886aa14312f428b909f899e18bc7d9509d8b161dc483f879b119e234446e509b899e050c84cc86911a21faa84bc19309e61e6a84ac3470f61424e30187aea1231e342ce8fe39fc6233a847c0bf01d53ede19083590b1a20bc41888db11a21fd44678fb70a961e32846c88d0ff9422e03380eaa1131da4843c88b111a2312842c35921071fd4840c8db105d41fe3b8878ca0fb14b42c184d8a0f716041c684d88c2314a40a3460f8c22183c28950798f0241de3af87b09fdf06dc3088fee81f317142e480f9055d41d64629073911a1fc2825c5f3209541c62f28640a0df179c320506d814215aa835c65520b941a62e28682a0cf1bcc2f28609040e19027fcc4fb09fa3fe2832c15505d5418e0dd8717055941860dd871d0559210e4408842a0bf06ec2db82aca0bb10c4221856aa0b70ec41f950598bda1cea82bc42f0ad541562ff862aa0470264811505387660082828c37909920e22818c5e72061413e3608640a09b14b4289504b89aa1d0a7f7c06303c522e60228fee913f22e444f50498ca61a0a0bdc17d02f600823e5c7cb00051f363e68002a08f17c434143a386fa11041d1504586f21784264838aa08710f4216856a8fe7051c3ebc7d70fe541062b2844aa07f17c40e4c1b5039140f60308512a0770df41d1503980c6144a0e1c1b5007e070a44cc5f5038b06d40e2480191922002402c6030c811f3e3e788048fab16c43ea8898a06f1a0481ac6550cae15aa0f0c5d1004207842e880210ec240ce09c82dea0631c5c39d480d91962032817c6f70d0540b60b98310a05717d4814c1b52051072e0da81caa05300fc0e5502786fa011c2fb839ea04b0df402385f70741408e32c8236839b06c40e6480b836a17ac0e2444f9192202a224c44f0aa61122810cfe70319407e296901d8b06136a420c8b91081406e38b82aea03306d40e141c7836a011c2fb81c6912b198c05182368d171f3c44a85b08d0f1a1c2da868aa02f06cc02981cea02b02fc619501391b61fd2808c4f50ff2230443a500f964602fc64c500d8e2e1cfa804d009201a313c23f8c58a01b12542458c4aa01706ec0b78173055d402624d848f090a31d2803c04f0bfe073a802c22b044617ac31f500382e24006051856a9fff1c5c7fec5e70e713fee45f88c110653fe62c785a70b4a1ebc2b2846c8c9322cc42746478c9216cc3234ff78b1e12fc29585129a7b07bc0f38d3c9feb163c250840308dd3fce2c88fd89c8b06c40d781b31c891c66289856b0e3217443bf87629fe30c541fac7850f0617420bbcfc1033e05dc01043ef87ea13ec1f74fef86fa13542f983a29fdb06d42fb81ca8cb7197432d856a9fd710242b5865b08e93fa629a81609fcf05bc0b880208c5f2214316c8d110d116b631785ad0c593f960bb80a49fc72344442441f87f2107a7f0c40b08e93f7e2c985130f4215aa276c4f309da1e6a7eec591075e100c24f846e9fb7163c2528fd9875e11ca7ebc3af0b1e12942374fd58f021eca7e9c58f095615f42d54fd1880611127e7c5930ebe1e043db8fcd84da0c4a7e5c7810e3a0aba7e4c1471f8f1fd446d87e89f8b16340b4877b032a0c3e3cd87fd111a238a186c30f0ad20c327e1c5fb0ca21a727e0c13102ea067a7dfc29f05953ef604083f09f770a7c15e4fb98a521da27dbc3211f613ed636486c51eed3ece2c385170ade16727d8c12703253ebe2b88493083d3eb62c3849d0a4616827d5c5710b0e124c6cec5230b31025e04b809b0ad534ee07a82ac9a3f34ec01580271a3d34ee6ce80231a75) (ReplayFast.packedGroup 6 0x3f3e1d783ea9f8b00dc01d84d89a7b04e446dc05b0a2523462bd85aa9197199c3c448c982660082460c589239122fe2b990a28b0f161c87c47f58b0e1fd20bbc59502ed22de0b49178916715bc85048ab8b223faa452c03f1fd9228e19f8fce912f0cac7e24893894e43da445c587111522460f68d3c911b07c480341958b1a06522d0c5870b41073e0d881ce83a706c40e94231836608c21c3c379070d0e261bc838887170de41c5445b8b12116a267c4bd099d132e25e84ca8b3f161c2cf479b8b161e6a0ccc58d033106462c68190832f16340cb479d8b161e723ccc58b0f3111862c4846088bf162422f44598b12116222ec58908b921de4468876908f223442347e5911a1f92428c88d10a121e646588788f9b232c3e6483f919620fa42cc8b310b11f8e45987e289eb230427a4881918222fa40bc8c1102d1c46468871090e72344439485591a2215240ac8d110292046468881090eb236c43a482391b6208a416c82d115521fe41688a2908b20b442243ad91020eb23eec8810fb91f6644087d88b6323242d847cb91921f2a43ec8c911491c4645b87108b6322442d8487b912e16c243cc8930b61153643f854c90ef21f42a6487590f21532439c87b0a9913d643a84f4908f21dc27a47d390e613d21d6c8470759000e3e98002a3c31d248b7c77b02d245ba0e8c1b103a116662c38598a3bf179c39d51dd824e064e2c68192a3b7148c2cdc5870b3543be296858121dd1e7e2c5879ea3b31d347dc50938b26424a7ecc4a71fb1438e0dd90e2a0fb12fc83e50458062411280dc1bb20353f562c98fd49fc316447f04fcb83763f2a1cdc37d07350e861be83a08e3f130c38f40fb898a03ea0f1c1b703c516ae2c785aa89bf12fc26f44d9897e136226ec4bf09b910361c0840c873b0df41ce439f86fa0e7a237c59108dd0ee61bf83b8846f06e411b44718b2211c2236c59108d911ce2c8847288eb164423a47b78b261eda3d7c5930f5d1ece2c987b2855f06ec15742b183760ac2156c1bb05590aa60dd82a8855706ec1554d3b837634ea3d8c5930f611ed62c987b4a2d30d048b450238372408a44ac1b911293f4e2988fd29f8316547e051d78e92454a8eac03b088d474e0b691d1826e0d2c0cfc595033d473e1d88512a39b0e141e651cb892219c47cd51c98322152422d51c78022045a8e2c1211b3b148c2c38147220e36728e1c40308951fce3f9888ea38344bc3b451bf806a020a8dec5e70e7216fc32051a98ae61dc43a491a8a1271d74849518f8212463a8ddc74922ad0f3e31183cea37316441d78512a36f0ae473651af83e2392a86dc8d510b7223442d509590762352427c58f21b51fc62f5864289af164c3c09094879f12fc0398529235e13cc27781470fde1fc4459888d109e23141e7876d07061c8426b51b5916613bc42783d08b3b161c2ce51a98a4246a28d9c74d0ed146c616c878ca2f304748bc51af897e14a431191af0ed613c446188c51166223442787f1079e04fc1c180fd09b146be29480730c4646b60a390750ed546ae2be84a1088946a6467878ca34f22f43b251a58b1a04740c951a381fa04fa8d0c0fd21e12136460884ca33f441c09f519d85d63cea3f6c7ed118220cc1ac519b8d1a09d27ecc6b51fb1450e2c5877b2285236646d858b11b21e6a8c9c5930d66464a86cc59321b146663bd858b06521d543cd50d1a1a21394271830ea32f131428950e98cce43a28cac74d0ed541de2ca834f20ed464e1a887b29fb316540668fd8899b12f42665187a30e0d7a8c8c6211aad463e399909aa28316348a0518d874e0f423e8c00311021f4285dc58d2175462e08e8142a31301b40a34fb18b1a0cb47d851458b26451287bc3af21ed21be32487ee9077223443747e790761f9a42ec8db10b9052630186be827f0524272813ea30f050c8c2d105106543be25f90eea0f712fc83d51838c46149403883a7090a0f428c0c88f22ff20e41af48b1916622c28bec82f06b945ee2538ff2a2f31ddc3a4916ea1ff163487f48cf8ed20b6616c88cea1070c7408e8359210642928bbc6bd1fb545d61ac914d22e742a44185171868605e47e79168a2df0cac187c58b061d45b639891378a5244da8b5d13d0ed142e62c590b8a2d3165409b8179033d459e30e83d0a0f31d7c2c99078a2cb100c2b55079868641e28b1c77122bd45863bb915f8e62424283cd0790f02456c3db515d87ee15aa8adc6b30f914566059818ca2af14847d987332111446e2c385730ee2446a8aac529023a1cc489b5153a0ea1da216cc8d111790b5e16b851105b1454608e909aa29f221446888cf229b1ddc8a5c7310f19443e8878764861f0c3c0c951498aaa155c1885147897a1cbc2675145868641e28a1c749063e42e28a0c7fd03254206840835aa27f1b0c3c4513d8c5a22f289dc7330ed144e63a4909ca123161c29085732121407e25f901ea26f050c83a8fb8903b0b2c17d881d104b23444125135806a02d240dc8db103544ce45e87688d6f1adc876513181b2051a853c4bd0ade3ecc39990a6a25f431445d487191b621c427a50ed8eb21d742e8508586424214876512d8ee242da895c7311f71407625f901ca253152c86051278e421da2892c58f096214c42d54839907620e2891c8e110c722cc431512180de051a88fc50d07e1447639887689f7f)) (q (ReplayFast.packedGroup 6 0x4e6e3a4874d17891c6e17183370f024dec69d871b06e21ec29ccc529110244143b584f302854de62949378a72f1e049bd87b10e3634ea9cac7171a754dd62bb873726ea426c08e8acaa72732a45548bc9272315dc9ba538f8a7a14ec1875385a70a23529c6c0bf1c254e2e28d872f0aee4a929c4c121226d4e1e469914c903320ec40c5385a0e6050a9c1c8cf2299442e8cc832902420a7c3aa910b11bd4e061d784a707e54dfe24e859ea6fb0c84093858706b14dee0b9931ea6f315cc3989327a64e16721cac395022a41f29a8d35107d54dde46c8882a1a7434c99c537582421cdc84d5373871e19fc222530d85c64c329b8d0a90fed4dbe0038084a3d30a4c8f4536d908a000a9b5c09d00414da60668474a6cf16c441e53658cb2411a9b1c4a90d6a1c2a9b0c75f268d4d7e938845ea6bb1acc3d9535b8aa616aa9acd12911054d5e2518470a6ab34ec156818d26a7005c00480b4a6a300ec81d534f870215aa9a6c5730e9216749a5c887110244729a4c2e305320dd29a3c6b30f694d1643f8002a6871eec9a0c337267f1acc7ea533da3ce421c7d9511b8eaa0cb488d533b852e0cd41ba53398ade166a99bc6b108d94cd639b90d6a6670cf435e87b4a66314440cf524d80de1874926503383aa40cc16b82a100414c663989318a65f05a4195877b21a14cb63a48768a65701ec03f8020a65318d431d85d0a64f421c8ec532580da3672991c6bd04f521ee43d8843070d4c8631d838f07d54c6e003931aa63f1e04188531da0e6051a98dc5850162408298cc7710e921e243b286c30f314c5e3b786bd0f6d4ac605f92b108b94c5611a8312a62702fc0735311817e0642987c5850ad54c361498374a6170cec86587b0a54705a4951506b880a16142238445030241aa8e2c06d23894c262f7839ea5ff1ebc3d8868d06324bfc22f53078ffe13ac0c843b98772144a982c0bf245548462659211084d4c0e42d88e2a6031ddc43a52ff90ca1ffc0ca4847908e231297ec75509ea237a95dd2bb03214bee1db80cb1fe94be631e84b107e54bde203844ca5eb1ffc46352f3a1ca1672978c7150e754bbe3c087b6a5db14341f952eb875e11b2974c61f0ed9478e2c084db09b21c841c191e2a5cf151c21152e5910221348f152898ce24a2420e52e387f221d2970c56708954b7e02085f307414b7605f8194a5b70e9c85152d9874217bc22552d7833e4b5606180c900414b4e251840324394b461d392769fa3128c7e852cf86861eda887c0710c46443a966c0030e961d1c3ea52cb83ae0192964d0d30b354b1e22f80d70db14b16151871ea58713ec2878160a44f21344409226a583100c23a52bf8bee40ea95ec86311114aee278845aa5730c9c0b491dca56f1af423652b58d264ace22f845d09e24ac62a48190a55f431442e92ad8ee21a4c3cc84ef08bd3efe1938fbea557194c34252a98a1a11d2953c0bf112d4a968b584ce8fa31f4430b887aa5470cac8d252a180820e7a94fc71d1a754a7684a8788a537100c94cc6b508d9448e22c91230f314a5e7e2822ca52b047405f8141252744149205291812a02d291ac4a724694a3e1d380bf24824a3642683d0a3df04248f7927e8c9b19348f9528b88464a262a38788a4ff15dc084927ea50f0e0c07e84d8a50b149c39084df070648f691e83cca507159422652818076021293fc737099d49f63af834f0f6d449e89390f0a4f70154042526b8ee21d249355279823a49de05f88c0a4eb1e043d852738f621ebc18c868d032e1174938c8630ff5022e02e808aa3f3148c8fc526f828649b62798768a4d71a4c3cc52698c2a0fc2933c03b006a112284cd099027d499620285d0a4c7151c3cc52618a961e6a92fc2330625497604b80b4a253404c8628fb1a2523ec292dc733021244da468c52b11a149662e8925788121a9c236525590c61172929c7490f3149464408768a49f0c2c2b550c1a18244bc8ec524da45a41d48ca524b82f2067a924c0370109491e01a8446a48b16fc39c52438d7a11c2425c84b099548be058922ea4831fe443088c0a47f48b483a91d8a43f0cb490f90c0a47b13c40a3523b806a02d40078084a4731dec91bc7490f35468639091a088d7196c235840ca46b0ebc23751f9821247e2919c385243148c61fc841f01a2116a917c407088d48b60908146a4570e9c22d522990f22272913c72f244b187488752238bda1a0a910c4050ad5232609c88c8a43f238c8468196a43b1ad4238521b8ee21e2290cc56f0e5e3ecc317c62f0995485e4419215a0260642909d0c70b39484642c886ca41f206c7df51f98ade47e2906c5bf0e75459e1d39166826304c4010520b863248263a492078ee21e6a902c6710dad480e29185a0a40317cc1cf51ffa27a132a3a1c40308d91cf63a185b70e7944ce28e872f0aee133c84d862d09e644ca1e0c74d0a3a12f4397857723b222ec45e88710c5a0f0426551fd87f2116a8fdc54908b547e62cd88850c5a451a8fbc59b0c5e133a8fac13101f547ce3e8887aa3e31b0c22c51efa13205028f6c1d504f547ae0ea82dea067076c81951e3a3c61d928f4c1d50455479e39791d8a39347240a34fed808e3fb28e4d1052391479684385a0a3c713bc1e551c9910e16828bcc19121f3404c87bc8830b41428e1fc8458a143151c3c7500783aa0b5a7f5c4290ad5) (q (ReplayFast.packedGroup 6 0x147c63546ad8d5a0ed42364fe58b02100c251867f072e1112062c0c51fc950f61f085e900760e82989c47f2625429e28c90a6a877147c240859aa873147c2d054379b6639741258ef8a86b044c26c4d639ce2358c0f48ea4a86722c44445431877618faa05c50d09fa12dc1f54d419a8207d40f781f91a693506a0581f703d63502a17d42f1dfd502ea058d36a85f3a141228ddaa85b3b5473e82391ded5056a0a8e84a85739ec11f8dd0a82350aca088dad0482366aa08c243282150ae6ea8e7f047e3b5aa14c2431edd41c636e9070a84f3d7476782431b995096505861d137d508e0a98082a8433bc473b82471eb9507e8438936a3ef145c8fb541d8532024c1ba541b8fce223a869c51721a5506612a87b2a82f12842d554159bb608fc76e54139cf637441228ef4a823092c72b540f81260bc2a06c0d301c24b240c84e69847208f411d8e691e424dd46de4e8d9cce36841248e8ca81707c4723540984224062a03c5f1038950163988a60a8071174a00c5390b354ffe07e93cca7fb15c42cd53fb8ae212442cd53f98e4243ba2fec523093201bc2d083ada20e48b21bdc37b0bfa0eb44508628a45348a431453f7836e06d411353f58086137a9f9c043008e13629f8c58321cd4fbe18c868d1fa94e3e093874d0a420cb49c79359a6b216729c4c17303194686440910523414796290849723ca445283dc52d21de41ec39080fd27114fb631986af0e1515063fd88630ff216342a043d38a521874037814710de0f4a2a0c0bf074e13d42a0845aa7d714a40a1524d8a5249328d0c529234247629f4c54708b14f9e1c183d2a34346840a1530387f21a4c21193030f314f96144867304994e263a69388a7c71c5c82c53e19aee035c70951278e7617cc26c50e18e9a14a495c81690ff2438444080fd224d4f7e31e83f2a7bb1dc43b4912f0f314f6e35987b50f6613f43ae855509b243c42f990caa7b312e49e684b6a7af3f049eb819f02ee159c1db846ea7af143c09a846f27ab102c01053d188e611c42878567033d4f36296907aa777195c20653b58a5a0fca9d3c03d0082136294fc313253e0c329c8c5e5044d4e1e87687b4a6eb00fc9cf46b78f621adc3d953678f1202bc973535fa6ce0e22908c5230b3945ae2b28444a2a313fc28783f0a2371cf47c3473f8b8a1cfa864c26d033d1c6e3a6938281271cf48a8809285d31cc47c34093a2d606ac17482e301262ef49d6836d06c60dc40d18b190e36446c654471b83462c648598c031faa1acc4868ca4812745ac17482e301261cf438d8a4f0e6e0db41b18371034628b48648aa91faa1acc9d38aa491671cdc459471b85c6068c90840938e360ba417187370e7a024c0848e3c8127293c0d18092a2d706ac17482e322d62a840d18ca1242304249ba51f58cf648420bac17523e94be611c8ee2a4231da416c8792a2d71cf48a8c73106e23e1a84dd0890b393efe23384b69f770fe422e490d85123bfa3a8c721226d0b263a882c925712426084909a908f14c497c48298aca1eca098c1350261208e28d852514f1208601a927a8eaf1cbc3ab481f8ce21ddc3c7481780ce0fb23c8c3a7108d1d5e8b584ca8ea3049c7df464d82124e42164d08d10410aee9af819882170cf43da4093897a4ed4486890914c228b414f8169064e16342bb87370eee0bec41388291046205c40f908d10ee23347dd82bb05920b2c0cc87910216040c3a887570126014c2ef864ca1eb15e49c150a78aea0e14908471b8356068c87a871b05d20b8c9d993cd27a2429c55d8a1b0aee4e1c93f50a785c60ba438d90f5279a4f449d980fd214e292c9dd857722a14f465dc916117014f3617490f52766068c39e82e30e36438c07e874d27aa049c9e893cd0ae61cc49c1913714b54f369e687311e4d4f563a693b327a22c5456b857327054f4e43b88d4a13715dc84d538790d64e1a870c12721c2477294ac3a7252921a643484cea7a31d349c553cf846e09b43bf87b69033133c40c82bca79b2ffc14f8bb8a1eb0ba438d82e321ea2e1c5278bbd279714742bb873724fe21ac46990d6a1eb1c6c17480fd21ea300c9c88a60a1eb0a7c87a53c98cf61e3a87ac73d05c61c6c87182e901fa068c9e48a9b163243d40d58ca0a7931cdc79353838e624e0a9e1d3c327964f2475e53cb847209146d653c9847e36ca9e1ce5d2786395a9e3c239048e3b5a9e2c2411df14f0e11d8d9aa38f00148e353c180864efe2fa81caa77b001c00b8116a7771ccc5dc53b38a424eca9dcc11d21c2469294ac06f25294ede29d859ca18f431c2cd53b5824e048451653b38a3614a454b46058c0e181428953b18ade133a9d7d3af275a1484294852514f54ebe28b851d0a3229ea9d6ca9b0a4632829d2c5f50e7d4e8e7c38f29056a3a129bbd3770b354e7e2f881caa21344247d553938242050a38dd3930e360ba407e82e306da0dc40d581a3030a1cf43988de71e3a4e8c28d91330aee4e749cf53a3a7464e942908769118a439407085a0a7271c6c17480fd05c60d8c1b881a31ebe4eb49c9832d145a4dd458c53ad949e4dd45de53ab8a364ea63998575254913361c284cca12b425483f53a785123bf29d2ca9719462ee458a87710e6243028e0c7310ee247043cd53a38e921d345df53a1a1ca166a843c769210e166a9cfc73325494e763a4874d14a1) (ReplayFast.packedGroup 6 0x198c20680b5274e1af427e92eeaaa7233419590c52411554619981730b0612fc20785930ebe1e0480092ef0ad6196caa150018b261e048008312aa9f1cc4996554d8e62552e33d878aaa9315e429095478b3a2214aa2c73109264d9aaa1c6bd08195506a938c00aa7f15e4290859d097a486439788852152220c2c6857902d21ddc43a84110f1154f63a6911caa770104a735367a15221542bc867b26cd54e6978873b05460c42991c1d505264c8aa9bd02709bd54d639095338a5e53928f4c2e323d154c6a73803f006a08b2a97c529028e1dac0338615045507860dc823504660782883d18b220e4842a96c4fd09fe5242a6cc11d22dd2e26190831d171151a6a3494d915bd54ae1ac90ff1062152ca94d0a92295549e9d484f3231d42b629884a5215954962d48f58a2ef02dc05f917717f1548e1fc80bf032249c422d5521a2e60d7aa8fc28506bd547608e832511b2482446f88e3220a423430880d7032d546e19290ff0a9642e2a8cc169063a4502973c53b25cd463e2ba918eaa2f043c08a802091b31d24192835d228220bc2a588d8aa2b1cc4338878aaa270c7c84094c8aa233bfc2d48ef4aa1f3e0c2d48f6e9ddf3b9c2d48eee9f8f0c7408e94831f8e18427a2cf550b523d12664c5291991543679885a91e75542e3b282d985b21e22a84c6330c72432aa83c6b3069a09eaa82c74d0e922e62a81cf5d1dae0be47925501846e16d40e554ff86fe130428951ff8a3647faa7ec25b04ae1edaa7dce9b0a5e4804a7254f984a2093c16f54f78b6a16f432254f5825203eaa79c12d00c94b2e1d992caa9e31bbc9ba822ca9df3bcc77e84c91c5953b61d98064a9b30c74a6c54eb80aa00d4043513b868e135c8ad92ee9097146c89d43cb90960f2a3b3c76709c61db2a74c6b525d547fe8ff876ca60305a498054258a3650928f5c34d0ebe04bc17391ea922f031c7f04915922a245c01054e7846602d2a72c1132039537e18f94de8e7f16d439f54e38d6a3fcaa70c75f0eb20ab2a6fc7490aea1cbc84e54dd8e62233aa6dc579070a1d5a9d4c52902124ea2266c5750999536618d831f159932de1c194b0996732cc65b53dd8e924f72484c7371211207e2bc881ea79f02749e751ef8a3a47baa6bc529231148fe294923ea467147c91954d58a524ba288ac51f2229487e093921e917f1cdc45f54d38cb21a12a32c32328c920162f38804a84700dca1151f78ade47daa68c659288d4f1611c93c4a75b4ecc9d652198a2e4862a67c52923295336294922ca9971dc486150718c0641c2a0bc57d282d031620580c4a81300e4a0448238a52208a917c585245d49fe28e927e9127164c44954938a56524aa64c77b063e48daa63c7fd03294f562398471076e4f522ccc599092e222445886daa1ab1d743ac90cb21aa1eca826c4bf2099531609b816d033e11ae25f8583013f15ac04f846a919f1d24467907ea9570df42e585b90b0652aaa61cf351b82106c79748698e6e21a2a60d3a111a952fe33d867313ad52f60b98337263d52ee31f8d411f4552e633894b78e5e3ea2a5ac8dd260742a43c4447d88fa4c0a74dc5831d3552ce854907ea3570df41c091aaa96314ac2bd90e6a95f1cbc7d34ddd870a19ec6ee54ad86fa172c2dc852f29571cec87354a98f0e15aaa53c5190a4a27eaa12c72f25393e462b98f8fa29e50e2730cf8f1e0a1b1c7c84e4f842207226a2c90f0c3a23ea6a0d425140d22466a08e611122393c0f98d44a94b0df41bf853507e150aea158ed2a9470cac3cdc79b294313cc0c94305860a15aa853c48f214d4be697c8e6aa93f14d41be837f0c7a3ef2a4cc59309820dfca1ac75f29314b7619592dc9d3714bca1a4db19b62371c11e8daa9cc335046ab8e6103d23a6aa4ec2132911526e2c184d8a93304bc28950d3a1a6064aa4bc099046d4a762bb929d099d481624a9204a92b129c7e754938af61362a48c1d5067e0b7a3c9c28929191e2e3c5853b0f25523633986d6a1c30c9c8704cd78742111266accdf291a336a668c005199f003c05a43a3808217bc1d14cc78d5e1aa42e84cbf83aa0b7265ecb490e5e2d0a65ac1bb03720c52446c1b1111932ce65986fd19ae33440f48cbe996732d46638ccf03e232ca65accd5196a07ac65e4cd583d207dc66a548f837208dc2e38020a91b08e4666548b9a02337c1238ccca07f00fc81f54898bd6521e01f81c8a90b330c666824519bd520e0b491a4a90317ac10c91ad80720722106c20d235951fe43e889aa8fb164c2c786f70f8951ee379829aa8f30f9c04354778c12078aa3ac05900aa09daa39cae7070a2b82a30d46115dd51c61958b78a35b1824669c05903c5332608e91ac996f51c46698cb703d23322a38d47103ce07b46595471996a07cc663546f88aa3f0aa36c1d9044951ae2b9932ea8d30c94191831f1575519e2c9858f0f892aae2c985951556164c2ca9467155a0cac5a554678b26165418e831f157151961968329159d518e0279456a8c30c9c5ec545f90020732a2ec6cb28b717ec31447d380a6515a388c7110fa52aae5958aab28b30c9459d54578c02073aa2ac095019d514e02985ff039d51462cf85a10a72138422d53398a2e4ce2a27c1cf289b18a4a25c87f1011512602a80cea88f17c43445445817e122487c8194a8870e9c240845aa88303348b4543f8a42)))) (q (q (ReplayFast.packedGroup 6 0x2604398952717fe407c83e839324621cec60591d70e2e1d248e08b3506320b8c80354e99f5e4e84a7493a10e621d2408e85290ed2231483994d70e9214a4a938b690e6218f43b491e9118a019c98e54e9aa4e328a9d0d01f20fa0e4ca74516f8e620474294916f1742123c037939b828e4d9c3f5516faa4e2ee480f907d07264bc439d87172a4e2ee42bc811d0a521634207939b170605a48a6877722de4e8446a539b8b0612fc0b9955106222f149cd8319238147fe3118575070a47fa8b7cbc5273645ba9d0c7bb2742341c43b51d78a52302c8eb94d6a7430fdc1fc889317654e7604e827aa703032c010530ba696166a1fdc3fb246714842b887310b3a221c44091bb8e9a5572528c58309bd292619b8fd494031a349ee43fb800628041fd8731149214842b88a51091a166c9b388849f57166c4428d9d8e624d9a561c5f52a71294639885210ae2124c2cd8885110e42a4440914d14aa3ebc9968a80949329142908571091a166c4438881110a42a4207873121ae48cc5208a4902e612fc2c19551273a1da2500ca511402286c5618a2f0a421cc48dd8a27203e41f41c9857129d2124c50e859b158b3f8c86b4ac38a4215c419d87bb0ebe3ebc3da8a1d0d621cc486b93a1144928065288ac3158a407c83e837d072648c439085210ae22804290857109263eac44388810ed21d9c2798615264a36749938ab8a4634c2c39d4ac5a5fe1cc429085710b3a549c4438b1b11024cb2561c5210ae2124c7d591f9110622144438ac510ba215444091050a5a407c83e872107061da43b384f309de18540a38067270248c456153a191aa11ec9d05553919246e2a62c7312aa6435a905c7310ecd29462b88a51298a14b480f907d06fa0e4ca74920b0e421cec98585210b3a221444390a911024cb4ab2d0d714c5482e7d58887220a220444290a911062174809811d0e4214842b8873b2616482c86b81470ed21d9c03384ef0c2a124c93c938117f9482e9058faaa6171d6c2e685bf0f764c2aa74c173066654e2a62ca51298a53a2a71c4a729c553a6ab285210ae2167444290a9229a296c8dd92ff29d1559639e8faf0e6214842b8859d110e220499685710a4216744438881110621748098731153a124c9368731109613bc93b8a95094e3e7c1b88f46aac718f48f454c5a98a2942aafc61523d15316aaf87311f564bfc9058fab110e44144419013092647e4a62555f8e62557aab0c3b10c25557e7d5920b1f5e1cf47d58887220a2204442862d11062174809811d0a42124ca6b927f0ed22db427782e324f23d1c2538c90aabb14843b4520b910e2204aaf4faf8f764512528c571081e557480f907d07263ebc2c184bf0a42167444290a9110643148a6873b25e2290438b81732aa20c449058a509f5f41f41c98383203e14b42c18faea1ab43549a34faf8e4215c4290859d110a42a442a888320261cec978871721ae3ebc08e85710a42167444391051102220c42e90130926051c3b4876700ce13bc30a938124f22dfa7d7c173031a0c440538319234a15247d7555daaba292424985710a421674a9f8884aabf1484996555d8ae214842ce8731110e2204442862d0a424cb439e940f24fe3d5c3dd8bbeaab71ddc9e455518b261eec19b87811faa40042b586a50d62103291cc32b2471531654e8c05023a520c0b494d7063206445b680b7017e0a5c0ea94c5192154fe3979366a9d354fc53154c58d6a09ea993c06723d14bfe19d87bb26c1486e397867b24354b9619b9274a21319ec0578422a137129ca7440038006068400181a314de30fc84d85210ae2306c246859b110e441403791a3183615c4246806f221230e42c185210b36221c882884d11023674942926ca21314842b8848d0b36221c4268385079a13c46ce509b8006068c61f852114de44245ca92e501fa426a972c74d0a4215c49d48c39203e1c8499351098006068c61f857114de442407e918f8e622812884c5210ae21654207859d2a4e221c61c8881203e41f439085f30ed21d143a48c47069e4bc4a6287b6a13704848844a058a4216744438881220a49ba001ca05000630fc290857115d6103c3e4918f21362e5409792ff18361234317859b1872221c74d85830a5e044ca7d83831f8a4b940b0862305ce2d1a97fd18f25fe46a462352ff8a6a04bc4d589a90b261d7c8a28bd502d2554425f8e9b29ca41348dc85f3074a0ec461890cb08f602fc97f5551a28a2f54a9f8c38a137000c502918f187e426caa8518f8e5e463c2978c38aaa314842b88c1b091a166caa3c887110246ca84dca05000614d484d918f8e421cbca728c38a1371d340018c3f0a4215c484d4a05800629bc0018c3f1f56221c4408885215214842b887c926f22e54398914d0ed22f543a49145188d000e0d380028fab0e147c5462f891a0e14317859a8007000c3ea8b1c94031d2484d47d587f628aa1fec5f50e750fee29485792a8d000e2bc9549153e14a43988003119e32b207fc30d05a209d2001ca9f2ab22f0408e918f193e000caa88c0680071cc408e8529140228142c6857902d21ddc8a69383119a235446984e90e961d1c8099073110221dc0c88143028e1d9c1fd83fd0096041407f80670c2a000c8f487d50c362dbaaacc7310a5247d62bc874d23e9555e2388475075e12eaaaac78102e612fc2c985830ad6) (q (ReplayFast.packedGroup 6 0x404c8399131032157063dc88d11e763e0c37082ef2b7f1d7c1a687b4ab7b08e474255b78cf615e420795b70a5656e43c788d520e62334809811d0a52050c0a380fd2926440c390957b0be6233c3448bd92a1e05a406c8190ab771ee434355b7ab7256dca12c109284956e63b8877717b156de5e8952d187956d609390fe8fa318643e855b38d6609daaadc5792ab556762aa959cab631cbc3c650fd9062152c87e55af8ace0632ad6c7b122b61edaad5c321023a0b2c1ac55a9aa96569e46b95a59072547aad1c33f04f50b2e3a68529105e20cc40d8881220a0b2c8ec82b7028556860b8856aab3f567c5e983251815567e18e832b18853cae2dd85cd0e75390e7478e4305663caaacec5690319566e1fd9599831e06b2906c5b32419565e08e952aa27b232489e5553aaa61032acace6d1e3e0acc71955938b72172c39d55918c1e078a320c5b90b821902a54c5cb0b8e0e04a54558f8b72170431f52a58a364a92ac6c4750dd211ba980c21126010fee0d383faab1701c451c52bf808e4afaac4c5ed29a5561e1f38646ab0b010c9cf54d58d821a1a97ac0f5055d463e29591032402524a7a2c6751e893d367a98eed0da23d3289ec3b32099109e32c82368843108429c8426a1eb476497a92b887f71cc41fd4fa383ba0b821fdc1ab07f52da636a8fa29173146c8a343fb9172463c1fd867101fa15e4a6a8b690eee1dc489e958506e2503c8a290f51545561633886c1081e1cf43438f52a9ab22e41fd867101261cf4a6a8f5285b703d416d54d587f61b042078686a27b4ecc5ff8a5d166a451c89e94d496d350943c48a9716d2234c44094d4aae705cc3c08312917306ac1fd86710d82103c45c95730d824b947c148b986e222e2ac1c6bd25dd22e61fd86710d82103c45c8f5525ca3d5a45cd18f07f61b043df818502fe164c2c184bf0ce21b0420788b91ea6560c29690e7072640daac1c6c1081e12ecac148b98d82103c45c92e52985560e24a8f46ab031c543c343fb86aa063c1fd557f876601ec1f8557d823a44daabdc5b50b8a1ceaabcc0bf08b54b969729058aaef04743a49136aaeb1c543c385b525e155c602a8082a96b1dc4a5a518f8356463a980c5f5290d463e8c78355031e103c07f8671260255c41b887312ae71a1c7d45571a6020d540c780ff231e103c34386710e623d4aab7c75f03aa0b5c16f8133055d55b60ee82deaacb1af425b53018e7a06ac9805559823a4c42985c7770ee2303a980c355031e03fc3389301081e463c9858f82aaa31d7c3da54b5a96a4822aa4c4f90ad54c2e2c184bf25ca4c2c340873b0cae195480e901f09be13e4813856b20164e8a980c371231e1efc1aa818f01fe0dac98053978b26225404c856b0efe08da980c40f260219c479a53858e2e0ff2980c58326161a043bf9300a61717b42f784dea6034b9439d92ab203a13f43db52e58b6e1714340518f86aa063c36083fb83560fea561c58d2601286e28d852518bd0fee00183fb01fe286c5614faf87660fca50dca1b1f5e463c160939722c628ba7d7c5210ae2463c38d8a1c943714842b8918f14364b947d78a2f0e92124c98552e58a4215c450e8493229e166a8c7c0fd0ae2463a561ca292ab22b0a919d2e511792b0e5638a2915863ebc9cd8b20958728a407e8ad90af214a49c1914d09e64e1207fc0ff24662b0a9edc47b27f92b0e07f83fb1586000a9cbc7bb066e4e5a8b7c7591a752b0e561955122dd2b0e07e81270e9a45b207fd54901fd07860f086390c6642fa0f0c1d503c22b0c11242d985b21da29d5c099016948c614181bd1cb9448e398956481ff0fec00193db149648c4a968a5d0e620ccc0b9874901fa103c14b956f27562a5c08a912301fe539cab651238ee21d2434686b527ba2a3c27083f908fe448aab7c1852add55b633d80af1bb255b46ea556f815e3702ab6c5ed2a7154b62bc94c4a7b74f6c1fd41e1aa5a075487382d7044a0a8c2fb81e1198e09d29edc11d01fa14a439881430fd64b96854954aa38317d40e450f5a266328a274c74923810fee00183fb09d24b9451490f527364d0c59050f595b214a43a690f4a5cb13a41fd800325ca4f6aa9bc583203e54daab5c5ed0e714b969729551a6862a8c3988579221a1dc446e90a90cf61e22972c1730582103cab587bb25ca140caa88583281e1cf43988f56aad714a43a6956b065a4702ab5c52902e61d3420793a90e62328c8ec8583118a0634839922d00de31a419a8395203e41f4a7385f325e20c4aab4c33d1ebd559e1db8474a7b745bc3a682c927521cc45ff91d9117643148868c0b0f760cf44bf898127b545be1648a5c89d30fec00184e922de2b1aaaec5830ad545be514852922de2b647d78b2129d315e4a6e51d7a8123a128b7c5290af21cc48a69383119e233446a874509de2c8442e883b06761eec93f87b5162a1a3435891d7161a2bdc23c90a289d30fec274916f14954e861fb909aa2df000c8b79231a5fe2a8a8b7c579298a2974a6e852527664e8453d44e987f6000c8b784e925fe48c49cdc5790a5253728a9c73122a6051a91ac583224f449c80e5231823a14a46349007891e01bc398939a89d353a480388b725fe1ddc0b48579023a14a42c6914d27062334274901310ea06441fb83f9016e48d464b51d78a5a407c83e8393295648c2803c11d0a52) (ReplayFast.packedGroup 6 0x4c1e3af834d22ed4c1630f8766a5171d3452052518f02400490dc31322db198c206441f88fe107a845c3f50ad53f6e42a9108922f0e14265841d90d61072457c3252411225e05f83f90af216340b4831d0eee065427387f709d621ca43bc4f324a11f8648b87e08fcb0a141ad47e1a2da050c3f28a6f092a050c0578289112e21dc3f088af0c2a1e4c3468fdb14d202fc0744fdb9fb642b405b908aa2db050c3f28a6f14ca187443bc671092a0a2444b88af0db51f960a1857f10ee14c498184b114e645b43f28a6a85b31cbc28d82d88fcb1cbc28d87710e9215e4057867b2436542c46a86150fca20ec265838307de5254033931314d145b643b81430afe4c0c539877111ee23e4057867b22da29a41fc80bf08fe225c42f87e108b64c4c07483a500ce0a0c4238a32a2db14c42bc909b22da0fdc80e94930e420e0c3c490db084932de23f845a90ef050c43b8cb714a545b6087811509521ad49ea80cb018e545a65bc14321f629cc65b8a64a2bb123c1fc9304996f1494a74489790aa02bc33d93672a7e10843908cb714d521de0a185790afe16340b4877722ba4c0c5398749065648248f0889711c613ac05f8877274229a28aec77702d2050c2bc857f0b1a2994247952d14e63fe453483f9017e0e9c22d885f10ca4c1c43951038e92225a87dc7b920a70d1c99f50078a56440a7a2c531075e12941f64d0f86fe414a5fec28706bd2cee3b7831921f5050e0a189178e6256a23f4c6670f150f4e42a90a92515050e3f48b3b07a6050c2bf9303081e56dc39e8731092a245c1778f470b523d5a48bc1730f0215fc2c7875f068645143db83130cbe16a4687856b2002550a3f4cb3b07a614c40a1857f2606103c48b87e905de12542bf9303081e1a1c7a247e98afe1fa45ca49178afe05cc3c0858f097e15ac1c08395196a14c43af83432b821edc80083130cbe10323f4c731023a468420ec8d32a95050e0a1841d07a615fc3608531023a1f042d58477094a54545fe87e882870f4c20e8b3b0d8214c408e85290afe103c3e085ab08ee1294803814301fa245a803c5290fae231caa787e897fb02fca9447e9986a1cc45fe441d87a62cec3f4952702e61cc420e80fd22b91fa61e98b3b023a103c3f49505122e265607e916c922f0e540b9857f031a524c80f839325e21cec38b94e706291fa63989007023a103c4ca80fd27d61fa442e90132afa13bc3a492771362245c62350078e6211dc46887c1081e265407e847f2afa1d244d88917922e30d24cac53129560e5425f81730afe163c0c69493203e0e4cabd92f10e7632d404b856b0e26554a4c8c7df01d11076abb8c3c87a7401c3608b3b27361e040b9811d07a61cc4a9395c487a715fc2c784bf0ad60fdc20795ab01fa131c24a811d0a520f4c0a1899513221fac3eb85790e6219c442a90a9118e55f420e84230f121db43a58747015a1dd430c935eab5715fcad555c7874e49e2ad5c18d231f14ac9d3918ea2bb549c29480af22ba1d24ad5515d8afe163c61e85790cf6552c25f9493203e23541c1839310b61094978915ca00f2cec9cd8529023a571c3a6900718362e2cacbc7b922894e6e08e939b2b2d571e39885292b5748cc3b455978a52401c60f55418e92546aa94c6931f76219443187ff11c206442a59252a6a312941d7853126a242b2a90c5ef0bca0faaa8ad52718594d8688293179066547a972c83306b948563af834d0f6d44c63af834d268d2ff6338921497bf2decadd8b84967744c4841857f16762ff45ef930326c255025efc11d17fa420c2bc87312b2e56aca93831917022f7c3af95bb2a8245de3dc934697fb420c2bc852929ba549c6024b3ba26215fc25f852b29562cec1ca8bfd26064c5c9b085792b2e0c64ad58731023a420c2948b8517f245dc3af83f908fe4b947dd845b0d1a13bc3db87690ede54a445e5317a10656ac98b936185225484a8a53178afe4c0c4c195c117092ff659d91312106547439893170f82303c4688671092a129490a8bfca62f44c48418b3b2a3a15e4acb8b890e62263c48b8bfd08fe19ec90a52e590be219485487ff2296152c0c84917872a14aca5583af0d6a245c7ed88c901963fdca8b875b2926407c1c9873a967714ac898857f081e2cec9b092e5262e19c424a950ea62f420c2bc811d17c6565cad5806f091e0c645c286110ebe1fa43f5901310ba42a4968914b262e2fe29b0c57f22622cec84185790f72571cacb95ab06324d845bd55c7823a01bc30887eb2152565c8a586b306321dbc3d94b3b8a56420c2bc811d2a3a2f9c398806f091e0f3c3088b3b0fd21fac3eb901310ba42a446392d122961e2c3b38bfd0cce18548da95bb261546d614a84a919931ad438347ef999246d43f755c5982e56ec61c4ff98f721ac42548ff90b55570e0ea82952a0d139e2c683f9017e11fca91819109ce21cc3fb55c18ebe15fc2c791b9075e129409c88c90b563f9c205856b0f4611b2981c7b922490f4e1e995bb07061c84a5852158af2047429480bf260613bc16c87690a96485445d5303817e0fe42bc952308b6152c981885eab7714a4037861d028e41d43b355b7aa4e30e2972d2e521ce4074022930890d3042443451318a52103c33d95b722621cf43988f812b763e1a898c40f0cf65704343950f226212545ea5131823a05a4aad88cd11aa))) (q (ReplayFast.packedGroup 6 0x22042b9869116620a4c19e8889116251148ec8b7f03aa596405b827b2cb71a343c956598ae604740c8854b0ce61e22a22c7210e5e43bc5fa4691823a02fc93c92b1032213bc2a58731227d0ffe290849d0b42221c44088852152220c42e901311de23cc52c8573017e0cbc0c892d124ee4ac42a58a5509de44fc390872f21de296a197c0bf0ae6148424e85a1110e220444290a91106217427884f3024e116c22f85490a8e0ffc3489445227e0cbc391872d0d1620aab2ad217166d594e30a91e92ca3019c0a346d985121b628ead1d5031944fe89f8764a42f148424e965097f3005c7e54b37966e122424c916117f22f8c83dc6bd2cad2e1690b959a966f069c29085a1110e441483d965314be04740d38a5f29ae2cdc19e86bd0526595c5f185fd2caa2e12b2bc403093e4baa83dc5210b42221c882888310ba404c0d3907b0ebe0cecb298a5f17f20474a6b92b1166e1a343da83732cab1d7c0ea827b279f4f3c13a56538a4259462d088852152593e2b9914ca0f7221c44088832026593c52f8b8523ce17f4600907b17c5593e0b492b9149a55645da530d86724c32a00c7fb2026218c441940108b559362c886ad2225324662e93cd192147de08491f6ac9312242b8859b1106404c42e9648a1171af4aa84fe59fca422ab25c4a308061ab42c883af24ae444c33f838f1fa1444e2e883f522254fbe05f901310ba065c9f792b0ac930fe4b23c0bf2575591605b921cac8716141c693cd030a111ab20c191256214f442e888323b5042eb1f850d0215500e3fd901310c6220ca01410b8d62042ab1fc40309464cdab1ec4ad07e558ee286850309fa16142c981810ad6101421790ed0c6e0faab1cc5850996133c1c180fd2b5f56bc22356378c620fbab1ac2a101f5166630e8598a4bf05ec92f8020a32b187c8ca50bd867e42f2b19cbd1064e2e42b18c56f02121ccc502562f8bde40eab16c003184d58ae0b98cb4ac5340640e3811509bd568e0ea95a2a59f1d7c9674497892e1682115c22b044618e40e55627905a2022a2cc31d28b1480626c920121e158961fd8b5aa5e74bcc41b562380864062b10c1270642065ab0fc1bb036e0b825c4c3251711587618e832517cd29d61fd8a74ac3707b4a314fa382723e8aa76d517203d076e0ed94ecac3306ec0dc830cac2f010c8e0561584fe0d7ab09c3a708f20f32b08c5ef0bda439ab07c8650ffe0642b06c5ef0d05582e30e8623168d58262de8682ac0f237c4408764ac0b45345bc56038ae614840c780ff0ce212442cd83d3110947562c2856723aa3f9ab00c5c90d053aee3338db10486092475d4fc9823a3f240c848698aee21a2945c731229a4a2c3b450bb8ae642ea883c573220d47865e691e1185557fe02a8020a51315e494454db8a4a536aafec51b2bf71cbc8d955f991a61e2a96cd2d9088d57de1908127228157d62a98fd6aa0f0754a8355f38aee1cbc86b55ad8ebe0d34ad655f1872e137aaf7c76f260957b63c09304a73303f49cc55eb90720d6aaf4c29106b5579e0b492dcabcb41cc30855e3a30a0d7a024c3991f8a0122af0c0970819577e339878a80934fcc0244ff99ff21ac425485530aaa11b428687aea5b711e496d55dd8d724852aedc8c905c15766290959aabaf15dc45c55d58c461d9aae9c38d1d355746280856aab9f0e341f7513d871a4f34917913cab9b15dc86b55cb868e4deaae4c291017e531aae2c397296144f61ca913d2a2d570620282350cc956de39e95ab8aca155497883970bda1112ad4c5470a72452aacdc5730b3955f62b990878a42421aa94d1452a521f22982c6b324290a36982828d22ff45fc4635577821244ca7d1c75f1f45554e245849b14ed550e53e8485152154fe08e8908aa571cc41ac8833110249b4a95853d21fd49b6272926caa5b1af490a52e78cf602bc97393c890ef139443b55058b2e41e2602c3550e6245348a583590ed230143b783190e8a56b2a72c31d06b1531636f92eea96b14849be54718d6254529f3c2c917154cfe3af83432b0549461969470996f0e1491947e187f232da1fdc3fb03521f82919c51b0aea132a8e7d2510ad5245e6dd8d5b01a237f2467c33f03aa0a5413d43fb8e6256a41fd48938ec2473a3b6c0bf07f24cfa1fdc3fb11262e4c3a6876d134e26943f0873105922f4c4678917186e47fe919884a922f14d474d94e50be655ec876913a919f0fec4498b930e6215e4621832d0cf652d2449c7e1025e1db429a83fb11262f4c83c83fb122e30dc28d87310af2233c621491787f61db43f08535025e224c5e984bf1d3653942f9873b0e2646e461780bf122e44ec621491788fe0fe4398857929ba138422d936710bd224e3988579298a435c62188cd0b261d7c42e8917186e1cf425e8ac307ee0fe461791b911261f246894917897e41348dc83a5274230ba3b6c3fb1832123c29287e10e621db45a2891717261d343b4936711791db6247852500e2188c8ff876d186e230c74d864927cd245e1fd8731183214942bc87e1081e541448b8c36aa531f0c37495158ebe0d0c97755058b0614bc08994fb1f8a5412a85c5ef0735541609782e702c13da61c28f689fd304bc04082e71fd14f262bc93c8a92b15e486b53a187f202fc65b52a78e924a9a3f0c3fb0fc2566a9cdc1d5044d4d7e29884a50b554cfe0cb9271196d) (q (ReplayFast.packedGroup 6 0x3fe201935680d308ac2cb81a706aa063c03486c101fe14841d48a8d0f76566c441901325fe291c95c86b31492295a5b6c4bf0b22100c25186ad1fc925ce290959b0fa3221c44095fa8753148411581a70752566c441858500d21f440b9873112e612fc848876f14b22a5454ec59122c9296624480bf10ba404c2a58547257525ce39885212b362214854862d0b0a2a7439e92192bae0e0c07e818d21221e2c6818d050ede199c2b58fd108562a542448f728fa31484acd8885215215cc89143a980d2069c3dd83a9268219a629085732b36221444390a911024a2a115c9730b2e069c1aa818f00d21b0407f822b0cd24de45d84669823a1484acd888726f258c43988881220a23cc52c8bbf071a2e9a115c973023a165c0d38355031e01a436080ff0a4208acb1887310ae6566c47991071902221462980fd215214b480f90d7246a2fcc3c1871702e60ccc188422b92e601a43348173023a1484acd8887220a535c440858516fe03f40c680b1016608ac5b693cd11e61f42115c58502e606340598297023a148417181d52ca208aa5b6d63116d919a6290959b110a42a42b9811d0cd22dfc07e93cd11e645345f34b7f8a42441a334c11d0a42566c443910529ae220444190130e6219a2599c40321352cbe2c8840309461ab47e8867f0cfa444a52cc52111e6051c3b38ba700ce185425683ee92e701a43dd86b3067a1ecc3b7915e87534bfc034c1a700d20ea44b99163154d2726290934b2b3525ce2cb81a706aa063c1d480ff00d21484acd88871102553c2908573023a3224b188731140a23cc65380fd279a31b24b8c403093e590a479c49900de4722477c0bf25691f461998b57139a27241719033052607543a2952e8ea33dd41b88f30809302cc02446a3a79a43bc07e87508cd358c433496530ecd1a3e39084df086a3dd2337c3832511031e06393808677161419d466996664a8c5b6433b8ace060422640ad83be09ea034c1a70a4201a43c0959b1106221c809885d110202b41d4873123662934967868d0d7a2a4424480bf16620cea30cc629070e185e41f889c87531484092d59b110a1cc485495de815b1484acd8887220a2204442862d00d205cc3c083370626069c1aa8597031e02b4398812501fe49fc9378c7d01fa12fc2c1818d20025552092c731015a0474290959b110e4414426888100d20cdc9bd8173034e0d542cb849d166e18642c181250752580c30b80a70d1a06348b792ee875347645cd926f0a5a03f480f87172469049630c84bf066e05cc2c190010f020c4c2c9856b0cc61034290959b110e220424e83a9023a44148a292cf06e611ac09246198a421e0419b959b110e22041d4873d1e71185e290959b111222c444290a90ae60d542cb86712c0648143c4854b28190ffeb2d87b287530dc43b487450f6102b6290959b110e2204441885d202601a40b98781066e0c4c2c98585075258c41ff873123b202b45dd84bf0ad6100c5da848924f213bc3b440ad8b0a0474290959b110e44144268881110a42a4441885d202615cc3c081730b26069c24e8b37015a12fc2b584030c3202fc9589279032213bc30b4619910247648828b9d27fe49ba056c585281e1cf4937876701fa1854056818c8c2f152c89f43ff86e650621d4c5212b360474441885d202601a43c08337228a4b3c1b8868d067658c41d483ff0d7a32321ffc5210757566c44488b1093a1e4a1d4d37b05461e04967875f0b0a05cc1898cb50b2612fc800856b0702099c16f84ff0272545c91a433b89124ac2197c0bf2565049623183ab1c01048e290959b020b221c440953c815b33cc2b584311e9901a68b0832f08a20ffc3ca81a70b2e04140348521093a168444488b1110e220444290a914ae15c447988ef06aa165c33887312c061e2405580ad0a961dd43b98123281a1b6c90286170c321a2c45486a2824713cc09281230fa21d92034c597034e0ffc0828069065d04161aa818f075101a608e85212b36221c88294d71102069c1aa859700d202dc39891d9020a580c0688146820b2df4597833b264501a624e811d0a42566c4439105110222148548883202615cc0c8854b02ce059439887890ce219a4337897312e249bc0a39087020a01a4966432f87fe069c1aa85210b2e063c1978169242e03fc63a8a89091202fc08e91788757051c06b8ee6865f0d542cb818f065e0ea607f8bee865f148424e85a1110a42a442a888310ba404c3ca83550ae62dfc47788f314ae2964338964907f20cbc93b92b10a96059c0b2842307560ea43478789015a1c8c39691f296ff148424e85a1110e15cc44088852152220c42e901316fe02fc6ce8be896ff04740c8854b0e621e243388be924f24ac4277913e966f01bc9124b3189e2117a1ffcb37034e59541ff86bd2cae2dfc52a861d166229043a691e49663069c52a833d0ebe1ed41b88373166228c40448647051e01c46ab4b7f966e069cb2a83ff0d7a595c5bf4bf5831a2f7e07e910696ff148424e85a1110e441408e94d711021cc48ec814717be56ec3b380672abe2cb2598c33d0d2348543be956e87ff1e541aa83ff023a148424e85a1110e44144268881110a42a4441885d202616142b9869116622f74037861d244e05041e88bf501fa13bc94287649663148424e85a1110e441408e94d71106404c42e88852152) (ReplayFast.packedGroup 6 0x45e62919106a2df3d0424e8aa48fe704743f95157817e12244419013023a455c29e8190a2af04749925147817e487a89fd64b16da3182353c7850d4e2e72887c85d202602fc0cb819509e247ea7dec11d032d367635a8d9d17393d5e291959a9e8315cc2cf4d9d8aca128c3a186ad06fe0fd433f84450bd21c1a689ca93193a2edc602c5730a464d625cec5910806128cae88742967721748098ba5149e571c5db4b2b8ebe0d34b0f95dc95872fcc8418a8c815b0cfc05690be9393143c16f47e99e820f1c7a746698a6a52621dfc63722f10af601f93aa820b0efc07e80690a42165c2b9959b11062214443888f218a18b485488811072451c15e810522c222bc3348113180919a644391051fca165c33490891f7a298a15ec5730a420efc07e959b110a42a440a817f020a54ac8a58b3b0e620af2082c069077e15cc29080fd2b3622143169147215204142cb818f035a044c398954b18450ffe27f82e0877f063c2cb8069035a041467985212b362214854964f0a42566c44488b1110e22042cb87e90f9258b456183ff077e45bc8f589c91a252b0e2cb87e92c5a1484acd8887110222148548883218a15cc56184911b392b0e98c8c2a8fd34654290959b110e21344408885215218b4441885d0ae62e7409791eb260a1d7c2b0876f0efa1e047ab8bcd13922cac5e884930f12443c561841122ae2f2c277853523721fa25cec5730a42566c4438881110a42a42cb8b9d22761d647ab954d227d4656290959b110a42a4aa29194a3931c849b35195985615cc398907ea2f318c42e843bf8a42566c44488b1110e220444290a910aa220c80985972c5a1f242c6857307fe1244338916f13922de43c49289024e1d348ca854b0a860e0c59591dd10e23a6c1df9632a2df165c3c083470d0e1eccab291ca87ff2f3424e8781068e0ffa8b2c68d291919be390866ea2bf0c841ae513f971a25cc6115089910a42a48445123880e0292844c57322953d5e2979234958714845614d1589824d3a675c11d2a3132fe14280e896972dfcacd41058a42566c44788392a3e0412561c73319d522e61928358820b1484082959a8753126424e8c1a85d312246164193889a112420184b8824b3e0476d823d1df9041656181252112221c4408885215218b4441885d202604142c280690a42165c17483a903261cf439888b90ade33ac9d883832c722d2c07e818d0f921bd419d48b98ae6457a0c9c75f0b2604bc2c284bf2a6614bc74d8113295a0e5c1cc8721246a144c97885cd0e2e22e40b18fe700c6064a45cc3a50ebe164c097856b29ea0fdc203840300421fa4031816903270b8418c926d03250ea656181252112221c44088850c5a220c862810500d214842cb87c307521cf439888b919d62d2e3b38f57078e05646c243a9aa6614bc0898721246a57543ad871707522cac91c8b4a875304bc1738cbe85d32b0c844818105d2164c1d4873d0e6244fa1d4d5331d360e5c97883a885d301a40c08ac32112165c3e182e92a6655d468683a895870414034859720f20494844888711022214854810500d2345424c8ac30e7a1cc4891960b0ecd2b0e290953302262b0c390861d21d2311a68ac069024a42244438881110a42a444181051a2a1cf439895d5224643a45a5512385ce165c3e18f56a1d315cc83f4d1582e61614a99852f022652b439092350b9a2db48914d13a2ca2f5245ccc3d24722f423f4cbcf017e122422d412580d2041444188852152422487487310e7a221c440862d0b0a14842cb8573024a1f2468a8d13228a44fc8af88b90fd203f45e58bd51fd245969748b2aa2bf435c5e841258ae601a40828883110a42a484490e90e621cf468985932a0a049489fc8830b0a01a40c090911a061dbc3bb856b080629645e74d1380d21cc468995b92121049686b8bcb024a2f42689c73102e6344c3b790909a2701a40828883110a42a484490e90e7a1cc42cb87c31a2634542c2856b0806448e2b9907f2122296461a50e98b2e54cc74d87210be60e34978857321ae2f2c83f9091183e29648a292cf182a1ac43e4508980d2165cacc4fbd8ede56b2561c84d110214bc8f149c98e421cbca998bd08fd31ddc2b988852152220c25e872f24322b0c3c4838321d1049625681248ecb100c2384125a1521cbc90c83830fd21122082c125296a1d942908105093a1682082c1250a4204123b2c125271e1d344e4858500d2063c62385930592455c5ea8c3902e61e0425f856b080630c42908597035a54cc2448721211216821dfc3a50a421cbc90c876507060efc30a8bcb0a6a3ef25dfc403177d3f9608e93ea9e9b1ddc2b9959b1fc61e3a700c2911c010496679812485d31cf41744cf3850a33ca700c49d23021682679c5212302566a092c069139214840928b9499d715bc2654cb58806574423a4bbf8ad6140c67587b104be1eba5dac777173719cc3c749c98a42566c4e48b7fab4a223a4e4c5212b36221c4408885215215cc0c7859700d206b42c28b9d02e627243a6873116fe2e6a5ced53d2c092e6e290959b110a42a444190910f1629643338b8f0806128c2254b7f80d21cc4290959b110a42a444185730b0a41fc8488b990ede29642c983a9171e1cf42018d030ad50ea62c284bf20ae3a6a115c63d07d501a68b1806883c30b8c19982972c3207540f082a105ad))))) (q (q (q (ReplayFast.packedGroup 6 0x12247a08883202640cc53085230fe6455c0338fb72ac62ce2819c0bf02d24b740c89005823a2aa27dbcbe500de2982689cbfb28d632725efc0ed020a344c2448f411106404c2b98bdf265e4ae45e44bdf94c22e1c6028c10977f02fc2448f411106404c42e957909e213840c88169220e2982187c127061d2cc6ae98c5a93f302fc24488c10b4214f429c84e1032a49c4abc468f89ca1a3a3cfcc3b2ba63072353c53d0b3d1a3e05f960f08b90ba635e833681db0ba408280ed034e1a3c2b985970f9245143c081730b0a1a9c598879f177e049c19089f9244a323c869854b19512efe8a287810b2605cc2c28bc7176e0a445df4b318b2e1f243c08c3313f32a7428184d68d4f15cc2cb87c90f0202fc24488c10b3e0c6444187b310ba4fbc3468b308d1f15cc34782e90f0203b40d38105260a15cc2c281730f022594353879f176e27e419090cc92cb1ac45ce479f8f0205cc2c284bf2a662a743908fb7176d1a9e2c281730b261e0468a8597118202fc24483210b3e2594441888f227621743f384fd0a061434142856b01d60fdc2028067288643b45d286372c791a3e174878101da069c082868f260a2e5a347c10501da069c4d6858502e60ba42c987811a2a165c093913b0f3e140c3ac875d186615ac3478405183a1744256867f071e58ec22442e981da069c08286a705d232c462488ef893a15cc5bf859e85d30ba44778bdf064a1dc445f8573194a37de148937f2bd6223a654c8bf191d2f7ea998721216923be2b98c45186612742cf8885215223bc0b98585097e54cc74d8a9d072e4bc2353d00501da04145ef8df702e6161450b8a15193a164420184a30d4e1ab45b6964b165e444c6548c6f0be6126439b8f9e9bef15cc244859f1106221452c90a90f1a1c84a99873719512f7e08280ed034e0ba40b985851bee27e444290a917be15cc0d388ef91de30ea174c4510ae640cc174832511810ba62b98c3b25120ba2819c5732a66122439092770b3d27e67d9959b13f627e4647851f227d37de0b98585098e54cca568721216a37da802c0ed034e165c3e14fb1864a425a6c0c489221d2fd624c943897bf0c948664b9b90721f92477c73720fd2306244859f221e220a408c6fb0dde1122174cfb305d2167a3cfc6b517391e762c2818d086a1362347c489017e147c44583a71106500442e88c0866f0d1c97740ed8d1e16140b980ed0f02164c0828597031e06b419b9343154a45bc441888521521e7454984030ad6140cac1479d8ae629645cd468f8ae64844442862d24fe2044291817301da1e040828597031e06b419b8313045e4d0c3478ca517be16140c680a727c91a3e2b992110a461e042c981730b0a041425f856b07ee100c3478bf50f0216140b98593097e15ac2b99211110a42a40c2842f09be1c84aef468f910a42a4441885d0ae6063c8078c9914b2510c3c693f918d503b62cb80ed06aa56622c3d013218a1e743cf854b29410786192882f106e161c86290e5276e13b2076c68f01da041453840ed8d1e078407646218492366a076c10501da03f49188497820a2a9424e8aa90b2e1efc8b788832026217486288ef1f622a4c5278971261a29fc51e8647011201c43108d8081db2a9424e890b121e2aa40b98585031a029c05880b30512125c54d85170ade3ecc9ac8883111e293c809885d0fce0ccc47780e901da2a4c05b80671fba29fc0388a3d05c60a4c81981d50ec2401224bcaa5051212745548597279a29fc28f84971106223c80990c50fce3ec40768a4f00e228f43df930c83c31a3c0828aa9247203f40f0923191662a6a0f0c7711216243c0b9858516da045454980bf243e0a5c52781e1147a40649185239820a15cc0b98585031a02cc91c8a9b1f664a2639b9277a966221291cc7710ae6242c4878b6d279a489c5498a7f091250e444290a924721e3a5a8c06f16a148e691c836d06e2486690c8efea4733cec7368373048e3b92913d3bf2be2072a347c52317be1a3a3a8c38106fa1132347c5232b362214316927f215215cc3a881050d1e3294654910d8ce61aee3b8878e8d1f063c2cb81ad066a5864082910d097e05cc2c2818d0a46566c44290a90ae6165c3df86bb08ee4f64215868f0b2215ac3b7878c8d7712fc2c281731eea48942c884030ad61e0cad5923509be13ec1cb87430d760df41fa5225893a3262886c59708a24f642cb87bf09123dd26fbc9ad18762db46194d9d9b1a03746fb47518b0a05cc2918bf5031e165c0d685232b362214316927f0b0a05cc19a9619052e367408e8105030a1d4464793cd167723cc62d47518166063c2cb81ad1676148cacd8887220a0a5c19a811d020a12240a38751087644349a48eff1f06406490cc2471d09443614b8371221a1bec79981f91dc9443603384ad0df647a4648c06f16a92cee291959b110a18b493f8887220a220c862858502e6063c2cb81ad066a586414b8d9d020a2cec5fa8185176e4434916806f19212cee291959b110a18b493f8883218a041459d910d220e03f4291811d195223cc9e68c6e9677148c2c2817317ea148cacd88850c5a49fc441858502e6063c2cb81ad066a586414b8d9d020a061459d5217898a130c1564b3b977a12249e68b3aa3f748bca8b51e58a464df28f1c4032acd47763dd935ca32b439484692110a7a4692187c755061d) (ReplayFast.packedGroup 6 0x1e042c991cea25f139427883d0a21b4e7411b4fcd82f21e047e690f2a20f198411b47f389121fca87cc59502da3452869c5210b41117642e90c508b943462bf85aaa12f196432a8312a02b396c73881ef1c9140463109437048a3752310c24b048e36ca307ce7f0c4250da1dcc60f0771167e2b884930b3d116645688b510ba43942cf85a10a72138422c500f8b1215c49715005897e130c3a04fb18ebe1eda22ec45f08ba13bc93146a78bca19122a1c54b0a8640440cc468f89122ce444186a70d1d32a6084838881570de4401883f0f9a02ac1c34c8f846e17141574bb58046175420d8b67878e0e1a1d4c3a91832126c61f4b31a102532a348c31b06b1191e89794ca892f05a418e81948217042c24b81a701da2fd47d9864728d6307cae98c3c8c8f2f2cae98bd088af032c8f1410b8216069c44787e71106404c3cf80ed020a165c5eb92b9172e115c3af86bd23d60d34b2b87b51692307424c87c901fe02dc598445781da04145eb89711891042e44190130f3e115c07681050b2e063c0d6849716ce4ae419e810b149e2a943af86bd2666595c1b9837114fe1a4451e80890c8e0a3c038919096cf115c076810514c12ce642e9013065d27e63fd940310c6138422f468f8b3e168429c868e918302fc809885d221e0c643da868d25651e7e4608bb5020a1e7c244849918b61ddcae98ca88f3f23040b489f9176a069c082879f18660c742b987f50b3e0d6c441828b20262d9c95c91eb176d1e7e83d88c113f22ed40d381050b2e161418e857316724ce4445879e96730c741938b972b5a15942b091eb16921d7c09789ad135e0c6405f85931106223c809885d0fce4014278845f0d1a1ed43e48b31183a14d444984ad26e6432a598c071050603aa460c9f9176a03b40828bfb017e122407681a7020a2f5c2b988c10b3e0c84441888f170e29643f391eb16720a2c075807117ca574c45f8c0293f32ed40d380ed020a425c598848913f12cc60828bb5034e03b484b900f02d230cc64e877b21a23ec42b78883191e2fd459849f9820a069c807901513f1425e6088bd717f60c94244907ba21e27e644189f8a01f0cac8075015a026579c887900f863a3122802c1690322429480a4bb588ae0414549848901da298424b8597031e06b4802900f0ae60cf49a38bb4a067167c44290a90eb9403e082875f2166293a802c57308ae0414549848901da298424b8597031e06b43dd8bb58b3e2a9444290a91769115e09e84569fbb43e4a414fb7a81e0bba689c07b25952e265c4946899330cf48ee4bdf8eb64b1250dc5211435133628c84cc900b1b944024bbfa0164d525c2c48b258d2cee294926e878304841e04541890a15024f5c48525a11fce24e849918b11c66b06844688af148c08e845702d21c643f98fdd016e2e123f9c457092e04143f98b3b13d6344c244922493d7041424b84570fe62cec80988830e32148c0c78597035a12b42b9859b091227b44f5833d23ba1acc14b93470efe1c2433f90ec967705a4291811d031e4ae4a418191177e0c6405f900f244a2edc2b9875f0b361ed4444868d0f2722c43c947f388ae05a408e8497031e165c0d681050f7632644418885202642a40c8875d201d1c6622b8497031e165c0d681050e322cec08587f317be344e809888324052f7e2018169023a520c0c88319016e344a59dc1690a4604745ef8191017e2cea5efd01311062f7c5fa8c5a97bf404c441848924052efe0b492b9032202fc8988bb68e33115c08e8497031e165c0d681050f761c643f9c49d093231aa38ccf41110a42a438c875d8ae62ed238cc7bb0a4623cc63544578a46125c07681050ae61fcc22b907b17f61c6424492c88e3326344c48523023a164c2c28bfb017e12240c881970b36058c18c8883111e21743f3927925620e9434687b30f6a15842b2877d0efe13f4288875f0eba1c645c3838f238a2ce49909329095a0fc46068067051203aa22bc0ed020a15cc3f98497031e165c0d687bb17be303422b907b17f5115e442862d11062174809849d023a49e49588457177e49fc6014bbfa79a03f45df47f38a4603b40828be51f6e1fcc4454d138d7a205e95487b482171eec0854141871a0e549e6852d245e03f40878d0f102e0502562c573158a566a596c06d165932662918fad0b42122464c4bdf94c23eb4606497182d24314809877b2945125e0828bdf0ae6125c441921122dd125e08284970ae603b45ef90331a26404c4b88fdd016e40145308c0324222214316927e92e304142b98597275e566c44290a912e24cbc5da8cb092e330448868c0c892f04140768bdf2066344c4b88497110645bc5fa8fad18d5125e08280ed17be40cc68989712026434c28f8597031e06b424b811d11e540ce05f84891e82220c809903318224abc6064bdf81da04145ef84030946425c84d85730b2e4ebc2ce8883202644fc5308fb7180604748f7509797be03b40828971212e404c4418bf518de51ac5f2509797be25c4076810521a6126484b50d398de29fc9518be4a12f04140768bdf12e2128c2018f41110e441484b90d301fa441c89fd645200b05a40ca819106564012883ca611f6e04742918140a1a7128cad584db09f64a6a84bc4bf0806128c2c28a9d02e20604223844b073219f411b939f28552f7e0c78597035a03b40828bdf1a26)) (q (ReplayFast.packedGroup 6 0x4fa492948c380de187424d91171186231432490731125133603784cca4bf58ac92f52558ad610ac92e517d8ace11127fcc7b91ff13f367e6924a8a8b0c8c894917c8a834f4c40f447da4d60fe4349847d26822384069925489eb150427a8545262151ae2a284f4a5270e9c9f25039817e12141d3811d25264482773d3f3277d0ee681c83b8879714641c28479074e0f2a751c5550cc939be7738ea303ce39ba5b3c02916cd3ece35286649d4b3ecc8904e959d4a07d474a44cd821213328c4c12123112db62c08b6ca8d3129c975544f8b7e1912a22c06d02d23f22a1bc8992c5150d62f286dd0d05506e32986e30d0950662f492a0a81f144c16a9590a81b17ec314924f1135415e020905724b91f2e0d9809100961f2aa01c52f21cd500638087c8a7fb07c49fe53ff806a0254a758261258e595c05a53fd8bfe0f1c01485dd23ba223433a944ca0a300c482841d1809e17fc0f881d0a213160488453f58bd640a29e3c0392031054602b815101054d860f585ff00a6513a972ce9b0e7932a644e88a119521f6403a46278bfe189a956c21b02ae0bd2727c0391c9d4a1601d9308a49f2004446512faaf61a2280fc5c50d112ec61dd80848fdf0474294861d093601bc3f79120958754947af49df80de126c30e835d106621348828893a25e4482165c12105950e4e4498a8d0726321c0d081051611224e1aa8393190e224caec4393834a0e4c5844893910e441442688812c623204449858318a601bc24c912111b249b2449c887220a2204294889301fa4fac279911c9127221c4408597027a407c83e87210be647647dc8bb10e8a13bc0d685830a5a12fc44290a9110621744f089df0b2a05b409b834b112646e40cf8c79016e122422d853907ee15ac1fa90d717e521a628e8868872706a4546811d2a560c845d89361027a15fc4f089df29ae44849f5890916c2314c07e8c810a620e5426c90f1246a0e4c978875b0e2e0694584952b15860c640b9831703aa08ccaed51a182424682445c31d02d2222a2c3c3250b0d468ea7d839ca14b1ffc47287fb10c602fc95648dd8a6212949ad92ea89db23743fb877b09da4292884c04727e92f1e098851297830c949e34bbb864a25c48be4baf82d245025d1c1130a5e0582210c0af0cf610825cac3f922112b26190832717a920a6184924e902f20a440b4a4d810a35b24b1c485245523668d19284911704249dc465d823a23620a0c65d149a4ffc5ca896311162f040d28ac9023a24245dd951f106644148908ba3178e050c2948baf09560502445d3ff172a2dfc445465d834206a49fe8ac8881b19742064fb3a20a4b92445c5732b363ecc2cf888b0a462eec5d78ba32ba62932272d0d7119a235480990e5214a1394acd53ff83462b240d593fd978204145e353f9837606dc16b4b678bb22d9a9f7c1790f020d241894643843a190a313c1cf2896189a9f2c325023a1db2696cd2d078e385a68fc0291a3d4f6608283fa996b16442c28cb4a79f0d4406687b70aca15a423a850f033d44e62bb872f22714f1e3b89081246d4f160ea95070d664f3a8cfd19f0b394a9639992a4a41f225432c906d046d2cee3988b3a90ef0c8418e8b86904f06ec0dc8316903b049ca8c42fb89860aba14fc7770e620a7c3a682fb0a7a452c9c188cd09ca483a17dc74d05f6207443b8826a76f309c57583fb18892d1e142828305122d1a9d8c73718fd4dce3989372a75f1cc439b8b18a73b164ca1a538f82da248c4908fe69ca7090c72953818b66582239fc73f24454de6398873718754dce39b89faa6bb06dc0dc8276a6b31cc439b8ca4a6af196c231840ca6ab1d244254fb5a6aa3ed47b686c31edd4d567b88f790d9e3dfa8dbd1b7278e4f1475e51b79cba39fc11e8e569c6746dc71942b59cda0ad478f51b7a36e3ce29a7c21310150aee1d38485017e0aea9a5c20b28ed053e0ae814f0a254d260ab8037043655c29a0c69309161dc490288ad2667217486290a309de1e62246c51f091a556c7f193fca6630c84a955221a44217423b2c4a10ec94c8e3bd90b6a63315cc29192f30d214bbe261851283c320bc0f087f5218a49862719260a5370d2c94d52e98e9242e2971cf831d0a4b761208edca5a34cc43db52cf864a161c8be52cd89463f4492b86ad259719fc2e852019f8a4802807c47b27fa403c441487b86f221ea5a8c335046d29e653c806d16a129e6ac58a7887c30f8495a4e31801e001c0434e259c62389474182b71cd538c69658e31056a38f2965c2b905663c9a964c00f000e020a963d57100aa0fa60d080ce82bf057c1f48088a58b04dc7d892bb8ad2067a95ac5e90c894ace29885aaa243149c89052b18a6a343c010807907d94abe35a8708a53704dc066909982da067a4c8c0bf16722642266d09909994a2e084909924fd3a7e0f481f31d3d4a267428e3f05663ca293bcd77078e3daa93ac01b001a02d2937c019001602d2931c033107e19d41c352398f021efa918c7312af903a624980af0b3e506c07450c9869205e493a8fd50a224322912c8d521ca4ce278ad2251e2a1b2478652258d9a1b2c7ca52118e2e0aaa8f7c169024e0c9c0cc51e38baa17fc1e486cf0c5147762ec888d239f0e1c8c8c83f100545be10d915782b2020a654c5e3107e32a2808c4bb0356306a7a0c4891e81183e808860ea27f) (q (ReplayFast.packedGroup 6 0xd343af829527890f2e17b85c7003608dc47f84810a3e1684443888f109a20e420083cb04fe0a541f4835b22620c6c4b3918312790f2e47f84810a3e168444290a911062174359801b002a09e405b80cf28860f2c2a38539268e1e3427e94ab26e5100618c835887d31c0437b892887971acc2e0801503420d441e5845f04f209f414a81e28797161487c876f02da120428f85a1110a42a4441885d06fa0e04260837f016e066ca218fdf0a7214dc3c6878f0e42199c26f81850ea10cee17b87c30b8e006c11b858506fa13046868edd1eea52a40c0833b1bb61be411d8efe86ef3b7477f823d1f05047e8a689dc82370f2c4e88a0b11fe05ac08d811f105e20cc8628881109a53248c18a0f128e47ac4b0874d07a2212c4f8411f83425394497411b941623a41bb890500de547c4178833023643144269105016e53248c194cd141e251cae18960823701bc2428525074e20bc419885d11022134882845b079a448409f8401023e046c936904500624db21e8c58129590f2e50588ff02d60df42078479096613ac1e583d100de0f1c48283e901ae0a5478043e986fa006c00a83e91c2d0f4647f8a0b081e12cc23c800d002a293423c83f9074e0f44abc81a1125d0f46292837d10c221341e683851d3627c21e5c47907f214941d3869507960f44424885d218a4b6c22d957929921a3405b892f141e117c14a83511ada083413d43cb86fa01bc4828e9b13e215d439983ca8d2b0df47c4838513e21a540378e9b12091a561be8f89070a27c400680151af23a6c04244eb941600342e085b9002a19144a380870c4601c46bc4459a95627c20ccc08307d905ae36c8459135e23fc49189a712a226cc0cc81a10e921dec29084891282239c1be8377001a0dfc00a88f9010601b48698883110e4314440884d220a1e643b4876b2306535c09f86970d2a185430d899709d6047c08d8d6d07e212b4296899b1346403c392810702d647ca4a8c9af1246269c29088ff09121b642ca845912820dfc2b9859b110e22044269183132e2cdc47c9325238a046427989510ebe413442589a2966f068436c4923834a1b6622c8941135e23fc49180bf166e23e436c81a9134d1b6605f8b3711f213041bf848920f61b641958327110e26cc4a8884d273a460c29a8996966f14a4a2249ef8a5a52aa36cc37d26723a6c4d1445f869e4b1222cc8ff13de26ac0cc859308b206a447c89af06fa0dfc3bb84f11346117c30a861d132e14c41f584ab133619c4a12445f935e13c44d1872f0aee1ddc294848b0f1a117c46a88d30a6221444408b37132d117e294878d08be23343a284ef0e9a404c42e94ff24f2254409b892289e314aca55445f8f1a42a48d3445993de26ac4d3819911fe0df422c868d08be268c74d88f91f5a220c80989e512460d443e494ab09fa1ed222fc9ab135e269c24593391106221c809888108be23e44f2892306a21f248f3955112a1117e8f581a112a2248c05f91ee88b326ac4d789a711fe122c22c89a32672220c443888910ba21344588b85132e117c47c8081294a185436c445f91fe26bc4d5848b134e11648fc89a288b326bc4d3848b06fa3a6c47c8fad08b2220c443885d109a2e14a55852d132d066647f89ab091626bc4d9877b0d26494c47190e50332434c4d34199935623fc4d789b30d261dec92988e110c6238c846848b08be13c47c78169065602fc0cc445f88be02fc7c74b858916149430e83a7170927be4d782f711fe27bc4d98d4d254e15fc2c7800d098200549c794a89a9b26bc4d98749134e14843e1848913661dec17b85c7003635344cd857127b64ddc441831906524ccc14a89510d1a075411b82749a9b26cc17b85c70b9616146a6949f11f21e1ca6c90f91245353617b85c7003608dc244837d001a16e400a8997229e15bc4d18e9b052a23e404281cb00de34fc6ad82391a99453e3bd937728760c64194888312a2431414a81d523361e62115c37d06fe08aa4f7c9ef229e269a115c531096208aa8a7c7b911fe003400a81a90afe23e48928997010a1214037914f133612bc6bd514f91fe1ee42bf9125132e12141d381a911f236647c7c1a5124536660b4811d2a4527be47f84890ae627bca4f89971f1e26ba4f7c57311f223fc24489af229e476a317c5170c5d27960b4955893c7078c13e44e7823a139a4cfc7f506b11926324961292ef048497e919892530df41c08585088923fe4f288ff034a24a214fc31b053d23fea5088ff1b32267c4f189ef13ca420c4bb878113db163c2bf81731a29278ea5088ff0ee227b443489e293db0df44f2959329612796a7d89ef294223fc4f285232b36221485487710ae6452c4f654fba9f6528447f89ed13ca148c2b9959b110a42a4a83914d12ed541ea5088ff0f024fa42c1963113c553ee4f689e5020a24a2a75c84b0e5e22f4a51d0a92b995286a5081a913c952864f68105034224a2a4cc771117d523629784d8a7d316540bc8d149b3306ac4f28d9913d94f4e2ca813729fd366603481a312511a862b0855b0a251a7e6cc8dab0482371a2d7c69f0b5e1a82607c31d181d4cd681a90eaa0a3175c1e39050a34710d48d1522581a6384a8c6c573244a4cd25c2cb852319481eacd84e3240d4d0669c81ed1c954c460908ea49a7b0fcc1f783911a1d231669e8fc50105120e1d384830d26) (ReplayFast.packedGroup 6 0x1c84492813b21de502a246c2c911fe19044978933090e05ac290811b123e123449d8573218e49aa246c93306fa171c2e585b91d36116c4958681091a1ce4a5b42c98236247c47f8641125e24cc243816b0a8e1efc006801f00360054a8a89150e9a0b222a3c8ff0c8224bc49984870b8e05ac08d891f0b821a3435f845b124e151c164413b801a007c1bf801b002a245409d874d209a445c492464189e205ac08d891f12561cbc2bb89ed0f0224ec3a4884b296622f230fc37d0702171c2dc86830889153624590a48a8f11ec2b884e309de166c95e90a28a831b8436f8ddf01a63c32246c671124d117e2dc85c70d0225d448f8985017e19c470d445b8f02164c1c084c102e64c3a0b5c45b023626340b5890f13da1dbc278886913f5116e22d893702d623fc4878a0b091215cc8ed888f1072547c0d189ae88b705ac47f811b131a006c00a818f019e243c505845f0d1a063c22d81ac88bf047405f848913f2590222dc68f121e116c50b80bf0d26284414b845f2b4630144b3445f921e003400a8949010601b41418d2688b705cc24485930f0234542b6858523b6277444283f91fb505ae08d898d11fe0df400f81a1126e06a450584891d3627ec99c888316723604346831902d6259c1968a17066e53849bd416b8d1a545450b8325034e26ba08dc16b0236151c2a0816b091a282c08d88ff02d215cc22f890f265e42ec50b832708b5117e1be8e9b0912117a2a0c8ff02d6123450585411421151e0d189368a83121c2b9903288b74bfc4b344598e5e27c20b5c11b0356116c2a0890502d6046c2a388b7141e11643dd818f11fe006c00a80cf017e0cf470a4547891a151c8b08a068a8f1504246816b08b6241408d88ff0a8e185430f8947017e15344b0873121e915360b493270a523f222a3c48d02d6116c48288ff13ca1fe4440920a8a8304140b545398e5e27fa275c72f13ed12360d5811a88b7069c08d4459864e4bfc4b0416b82d6046c8b081ab125d0b2649985210ae6166c443888106fa507c88a884b0e422494115892a82d7068c08dc4eb0a82116c08d816b11fe0b2422c818f017e125c3ff88e52992123434b8669141d123605f84970ffe2394a648169063a16241be837f0a6206a42468a13120e1d7c2948fc7023a4ee403380fd07da524c23b84ab0b5227dc4eb84bd0aea0fe42a6876f24e5116608d84590a62150422d816b11fe0df41bf81a51266122c14885390b520fac1f686410442087c77745399fa6249c49985c70b9616e427887390d0252e44954459859213ac2a0845b023605ac2e585b9140e24bc148813703421a54296951313e2283c1a787c90e724264aa8872f04c23c72164c54108b605ac47f8459091a0b240a0448d82d20c74ae4445989d6003400f801b002a116448a81a512c11166275854108b224cc0d28a0688b305ac08d845b09d60c6c3a695e910662204882848d034a14e4425851508b112361be837f125e14c40d488ed299e1234a66454188b6458422d816b0a8e046c0cc85412286283a2a0c11b0a8e06642a086950a5a27c448293050ede21a234bc11b0d2a14b44f8816b120a116c294888b125d1a560b5845b2286283c3af93d30359151e2a0845b023605ac260837f0a6a06a4a4f939d128e283c14595128a83116c08d816b09d615040d4949f12c2251c14581a1103a24ba2a0c19912c2241429485398e9a0df43488833110246cc4258721045627c2275d16108b508ae29693f083330df4006837f002a14c411584b103311236033926888b7116c50588ff0912116c505811b13de117e8c689fa88b7116c0d4890e88b705ac08d88ff13de27ec2bb845b119a404c86f81a5126d116e2bf877706fa0e043c78667034a13ac2558444879724bc08fc3fb13a1046e08f811b11fe1f241e5845b08be282c4fd84872319117e2e585b9023e046c3e483cb0e72563c22f8d41295e27c222fc8ff0236047c3e483cb08b6121c50d85730b362214854937321ad116e4e08a11140e27dc2408401a6721cbca518884879723fc1e589c11422281c2408f90879723fc1be83810796282c4e2848728721ddc2b988852152207c3c789dd0cce160425c844487971ddcac787312b263e9c8488d4085771ddc2c483f90a81047e0b5811f023605ac0d281a9001a0054042958f11fe172c00d85b9019e13c4a53873907960aec49b8933125601bc30e872f1afd0aee86f87fb0fc604740b4831d090a01bc05f82bb1f8e4a3c07586cb14210f2e2e585b90e72563c48788ed120e240405f8d450e5e388208dc16b11fe006c00a811b079610040d280cf03521ee42e585b909e21ce422d890f120223b439780bf1c45116e2e585b909e21ce4a53800d002a06a4042837d08be24dc22d848500de047405f84af1a5a4a3a22fc00d002a06a404287b9210624ac037872f1b0910062bf88ff05ee171c2e584f10f0e43e422f84eb08021232275c9dd112e24da246c57f0b960bdc2e3878721f21234493893b29be24aa246c59707f606a447e445f8afe0bdc260858f29520df41c084af0302111a200d08312761004495445b874e277449b84791b31100618f91388797046c0b5811f834a24940d4908311f5046e08d89bf22c2271208dc11b091a047a19dc1372131047e08d833b17ea22148548573023d0cee47f816b023612041e5833a87d3)))) (q (q (ReplayFast.packedGroup 6 0x267e0b4831d133d365609b834b25ad3616af181469b03149c4269105247923fe1a488fe9aff177401683869af31edc37587b098bb317405f8afc9a9b17c47278433204a071c10983f29a8b08fc6654d2d8ee2487a68fd3ad2766145c28e8aa08d731df43bf86b9270d345671992f5056932de7af8cb71e5133c60db81b904e932de17c8edc966f2cdc6a14c8b825e0ee41704c059fc61e225efc1090e6638da2f4d6110e0a17a42f390e6972b00240434b37966e3aba5c2c52b224d2dbe2979126967317c49c847198e321a1a59bc1f71c950bee26282fa949b05640444a1785820bca507c1ef28a527e625f850109ee58bca85803b07e5073630081cc93e316a43e149ed807208548ab49cf85a24d2a4e6c6170c51259e25f84c50072259a4ddc5db03d617fc31449b387760222474c3c711d126062b18551031925d601b896782a6045a260c0350982131404a95fe92c313dcaa4495983d2253a4a8c5850895253e30087d31293589c34e49479df236cc1218ebc92833aec6d8823b1d9524f675d8eea927724ec12282490476396249dc93b1b3e08e46d7493b847a091c6ca4937922a30aa497c51d253924ae24c849d189d249625f955c9247161496c491f892a127462644698b221404234856a922b0e4c64542b5856a3ce2489c48f1835241e2d484ba8327064c25d4901801e006400d809520410c16183830491ff05e498f48fd8e5e32da47dc3c7071123e60de8b6e91eb1bcc34348f38dda3efa0f0c32503c123a601491dc91cf178c93148e58a4e23ca3abc5770ead06662bc81988593149c16448bd8efe3eca317c5710c5d1e4600d87908e4b178c39248978ca650d2445c0671a3d057e110815e90e31c4c8ef41db8272076a40ec34d1f45028e051916c8ff746ac03440ada6ba02b23e8c6f729e11d5e28d87568f4316049134799aaa6550a0bec17d20011e4600c931a8f1f1d8485e41db80f6076a3b5c57b231d1d4619292508e4b00cc1c546d9844a056411346a3852257dc1ae853d106e43949bf469783be0b7a34ac78317bd19a62c285832075191e02083a308824ed498440498b020122320c6410c8e397c0f78e868c8f07ac0f38f048c833ae474c81f51c99187e320861f2029190674a8e488c3f079c0f58ee88b13071480c85b5000e08da2a3c731276114e6249848f14f5117e282856a833311fc5ca416b962a1cbc58f413b95ce1cbc576411f8d7a4f3a08dc3510d7a033440b93cf0f424b42034c199023604ec0c7816b11fe172c00d85b9002a06ac0d3811f08b6033c0348905141e04743a480bf207226fc35187390e6238141b88e22823f04ec0b58069035604ec08f816a8593121494a4199823604ec0c7816b11fe172c00d85b9002a0b2422f89a713da13c43c0873913461cbc1fd80cf133602fc71187c1095e06a470e8199090a265a22fc2c9023604ec0b5845f07f6274422d84dd141d117e164813b02d60fec0d4811b13da1e04278813b031e05ac47f801b002a033c22f891309bb0a145e0445f8b9616e439c837d001a0dfc00a80bf207254744f08539139a0a14702853109560fb48b78dfa8237046c26e813b031e05ac47f801b002a033c22f81051301117e0c781a911ea40e44b78199130a122c2d485a30c3e117a26ec11b059204ec0b588ff130206a41fd88f512ea3f4c81c896e859305ac082813b823604ec16484dd130108ae26094a8827704ec0d184dd059204ec0b58547120a14a447f89a70c8225843a6822b0b1227c4397884b117622f486290a92996283c22d954b13a116261be858309be4fa439087812366191c507422b920a2584090874d0a5216241be85cb0b7203f439d938b13e208ac1778731137e447467887908c8305ac26e813b02f2172c2dc91690e761cc445187c31f0d168639793dc89bb069409d448390c2237c24142c98276068c16444818e9a048443842c9827605ac290811b11fe0df41bf82c90a8e23d4240864100ce15cc2ce88870b421c84334897b0a5a0fc426e8615273119a6164811b11ea58c40b545a182d6148408d85730b3a221c440859506fe46cc7dc894f0e8a04dc82685a08c8315cc290837d233e03f483e85a1ac6225ea240c8f512de1204a1c8887220a213444083a70a4201bc47983cd027e49b4264897b0b0623622a3c1a102750b26164816b11fe160c87c876f0a42122484485a085930b240b5874911fe122491842c98a8e05ac164853927d21dbc848816a8a8f0b242c2854713c223fc0b5852127b6221485485392a95151e2c2816b0a4223fc2a389cf0ee24f6c442856da1524f222a3c16b0ada14842ce888711024d5223dc72f13750b263c093e90b06116c47f816b0f024fa42b685210b3a54140d082c908f62214854848d90aa4b9a164c95911fa4cf44e7413b91fe05ac32082c9003e003400a801b02762454497852106fa3a6c244892b0fa24ce209dc2c90c8224bc0b588ff027624ec3a4837d1d361224495856f0e66421a164c64111fe05ac08d82c9123d04ee08d891f2bda04ea164c92f11da15cc29084890b36221c44082c902e60e0426094ab0b0613e42b587812a9e24ea164d1f9125504ee24688ed059223fc320892f1266121c0b585210236247c1be800d003e006c00a85730b36220c44390c5110249ac49d8593228a24543a691e7299e476488b892b0c2a) (q (ReplayFast.packedGroup 6 0x49c61fd8aa0a0d316dc83452698cc21e1a932d47315c5498e2c688730fee217cb235259880a22545a88beaa4a73704736823f1d8949466e08e6d04963cd2925c6730cf6320a922d611218548f63b88868a46307b4728501f8b6e407a773c52f1fda3b9ca0146978ec21a5a903c6730cf6309a8c6ce811bae08fc76c4363a4620d8c90350f18a5e463487852319e760dac796522ba79a2f2a913c06f00da2cf2910c8c309e656ea905d5c524c9481e1b88f5ea3f3357c06e8dc0a3e71dc43bb8c10a3df52046bb51e786ca0da4772511d9dca09147364fcd8a0a140c7e64fb986b23ee441984f3220a4faa415c29f15b11a6e6a880d11be91a2e30081cf2c4e1a6a198c7750ee60cc43a587670f1620ac2ea868a89c3001c8f344878d26121a230c82f106220cc42e90a9110256a423084e109de447274cc1d91d31479e20392d8a3c74ca4255932b1a7947763a98444a3b71d348bfd17f0ed13fee5ed908315e13ee61ac8ffb1f7128fe0378071147d471603780711461468e02091a2a363180434e45438abe150a8d7ce8727a946ae3c295c09203001c48048fb8bb223ea855c6c928dd35fe0f891e28f230dfc85543178f020c5a358c41b1afd1aae00787908d4b1aac35286b100d21742055c023015532a620192cc8a831b8c2a0402f805e32a28d3c1f12819150e2a993568a7f14fc2a14143827a050a240c5290901366623f8d98a33f176c9b0512f8bda44ba4efc29113bd13b619584eca337042495251678ec2459a8c7cd0f07e5463638b8b6ea30712146b6516f94c60c7451751678a1a1d6c92c515788aa253a698c0d31a6145368a68f7ca29f0d4435b411f8ebe047a23cc3f908f142ae2dc85cb21551cd686587b68d730dfc1c087348d6f1ae435b514d8b523db288bd2fb02f62512351c3210d4543fe08e90fe88f311e49155115a25a05027d9c3231f65231625f88c4a223126c888482782f20d1441350f58e42136a413c82725ad43ce1fa9220a1bf12fcb089036a1a711bc03444918ce21242863c1b7037209ca861d0350d0542f635a90a2a1770c8c1928acaa1730c8c18f8b82a157331c1c0936900d12ea6249848917514296afa935ea14712843a1509584a63b72267d095099d42263dc884ea10315f425091c2a0f7578c9c950618ebe1e041a18d78a06701fc1134fc19f820ab2800d00121e51ed63e487b4a02b0d4413d500f8f6a1ecc28892ba84f30d4413c5001869214449254317869205e418b4fdb885610e42b54f1fa156566a36bcf1f1d420b0c796449189221b5a6ddd33f152103ae037848501d5199608e951a8907126c241884d0a5201bc8b3440988121992646c4ef251932068ae92712bcd11f63a484950ce21dc42bc847c98ff36ec6c780db1bbd31f60378fc898f7123c6b64c71aaae12da611cdc106e2376a5f5c5650ace0c425d5cf35048e39b2580c6c91ded2a16193956893ff15542b2844693fb27fc4fe80208f2f122464647538cfa4b2a39ac47500d11ca620186bd25520cda243c48708b9161e23a850f2495151e1b88efe89c70c8c29183590a8e42da0b3d0c927dd05960b28c7b09c6308c0d181668a8f14ec979416782ce2c020b2c54702ca06ac61144e389c62c040b687971902046c638858718f62dfc7a0458789c6151e0d28b0089c7059463d8167820a31fa0b2cc7f02ce31f42718c8102ca1ee48988baa82cb151c5428c7f02ca059c63e4547835231eca5a8c7e89c754747ed4165820a31ec0b290fb2a3a32020b3d51f0ce620c485485470f1505968418bea804b0474192877111721ca439a882f106220cc85c90ff2026161c854910509c61d4c0b281671f7a1aec0a3918b0c96012c01291f29fb706a454247979fb60c6418f8323064a40045f58bab160231c409b924b016e069463d84891e82220c22e8797246231fa7edc7711fb5400618f8323064a2fac5d5944116013f6e9748c7e9f6742048614fa78332436c9e445d7911a17fc2eb944c9c37386c51a4fa39eee39f41258dd29f234fcc94b49458afa2a724a1c1b5036e4fdc1f78891128612644a24f8f855a38927c4d1af1a713ca60dd81b51c493c366c98e3b048638a2775cd771d0a07dc7be4ee99bb63e0c739c2431db935961218d649b3f148c8cf469f9b3e3b2c34f823f1ce5336e66d81e71d9b07a46a84ec19d063bf41228dd89d2b3a5473d4ebf8b6e513a661ccc31dfd3aee2a9855701493ae611d8ed49987330c76e4e99998e09d274aced304723bd2746cedd2b7a3bfa743c37f070211b40344e53842e5222715cee51b82092479a4cdb9d2608e474b4cc78d6a01a46634cc38476376a4a3ccdf19b608ec661471f928e1c7c715823b1ba938ae76b871f849208f46d642a58b9a1d6c01082a50e3d365e01c939e927724ec6cb4e2788061ab26dbc23b1c5525067138ecd056e3b0249ec941127936a677390e69b2f36dc6cb824b1ca5365e6cb82411b5139c613f80e301ae36726f2c27f1d1a091c1228de49cbf16cc9224e598d7a12e272ac173062539360378aae9c931df438987b69c6f0c3483083129c47010c97a85b70391387624e94c09c3728dc1c28a389c2f15943d684749c2b3ba40f98e709c0b1e0418b4db79276398c75f823f1b6d37ee2bb87710e921cbc8d8884a9b630d6c41788371b5f431487292069b3f1a7c121824b1ca9) (ReplayFast.packedGroup 6 0x75c22886b51d6e3e1413b894f2046192c7c140b9915a3bfc0698ddb030a38fc06b8d7705fa207c06d8f7505161b041dd8fd907ba0f9c7b5907d1efa0de40188339028e1dc485b92e912ba2ee45d985ad020202f405c9344828f2f1465181210a3a051a462cb7316524c8c59a42fd83460bf2460c1a1011522b614a82970342467238dc71b011235dc3c9c06d0f2521de6128b4514da01b40578d771bb621d69649134905700d4ab847ed84e244c4045816d04e2437435981a106a2464c08d84fd0a1a403c03481a30186467414a8cf11e76453ca8487050e1617bc259910707e2082413a41478fda051a38dc08914761c6c6bb4821a4ee3df2138c08b034a09c4410808a903f42e440f8c0a9043068c0d0929b0799207e18d8bc486732974550830fa2862a8a17ecbd3172629b48858c42857705b408d4271896e3dd41388c8308fe324a138c4b71eea125415d408b811609c417e8339103e0c3c2bf9125035220ac43a882110ee22b48418bf0915b420c608929317f521de6378c5117ca316ca6c84ef27c920862548f7510ee123c5f9882117e121de8928be52c3a20860b4882090eb04741fd9541122920ae2bf912503520e7c0b4831d104220944158a9315163204554482b87f624549538a82904b29d453f4821a24a12a435a8f750b5613ec23980b7298e038c0708d771042376a209ca6500e228ca187c57f224a06a4208811d082630a45eb8c1d061e123c2548f74903f15fc89281a9104a207a3fbc7f7144201c450c48258afe06a4892882b104a01bc6bb808910e70a54424c2851dfd20ae5178a2d22862872412cafd15f6450c568481f943e2b8c570806f1aee02bc91d8dda86730ce498382fc8fef01b4726433986720bf21cfca6107f6295a187cc29183a0c3c619433983520f3217ec339073e567c17e816322021dea3d8d62516e11dee64383fb195d0e7e19c8ae916422c7c8a18ad886730ce417e81692262058c18e95b506c72eb41fd8bc286732c7c8988ae910562b1a194cae9035a0a2c1738ab4861f0e9c6cc42d583ea3a12138c1ab04e20b5417e8169034e0e7c657832b0ef60c3c19c42d5811609c414b8eff15b22c0c5908b1f034e0b549868ac706520d8a16aca291a1a2ad40368d771e760d8c0448329158e07bca938eb7162a0b542c1852d118907be0f781e703da3df48f78e848f2701bc5a9471b80e229ea138c1ab01161c6c17e92ff04e22a145e1427187f609c238dc1a714522b645818b1f0af214a497f871b158d104e1fd91e08823299c1fd8a7087f349c454343cd85de3cea1cfd3d9190e2fb445b8a8681f303e42b543399ebe0ce45e1408b811606a4193408b811606ac193c68724963e0a17ecbed07f63022138c27117590aee25b8c7309163dd2138c32706c5058e61283fb1881022e17e81ad0116058c1388b0515b61ddc15d831906360504aa886bd1f4e2c3a15dc57922ea2c8a138c2710ce245ba138cad3052209c418c831b1582554434686bd15fe122c1af8793106909c65698a23035a15fc7af95e9106220cc8548b0713be57cc7fd81650a6246841a68ac082c715fc0b183fb057609c418e8c0c84e330347af90b304e10aee0b182bb06320c7443b875f2aa20a4424a868d0d7a48145fd88c111590aee2bc86710576298408e82912bd243f48a042bb903e235c41c95e882c7058c544908317dd09c61a6814082c7058c18c831d06422df414895511dfe1af4130938d17d1058e7af816314ae0a4408e8eff04ba384c05f8be926be3a945ed416382d2058c14895f7069a291a0b1c11d05222eba045c1ad0afe341c685808b15d60fe45718acf143e3e0c2bc84950eee207c7ba88cd0b4a09c40b18181057621d46ed8ae5082612947b58ae10bde0e7c037803b1aed09c657583f91f063424686903721be17b409d8f86811706b404583fb188a15fc13883191a0e0f342088bd7064e422c5cb4411a01212d47ba43cda6be2f5c2bc8169057630ca138cf5f17ae207c466901329064ae41a68a42811706b46848d0d184e2f341388319064e2e343af95510f621af4610848b017e3dd470985a5096a022c13680cf17f232da138ca67023a06b42bf8f5f29061fe4440910504e244846094271984e4d7c61080bf1c2609741388eff069a3e145c686cb299e30a217ed28d190a45bc9478eff05fa303c1e6829107f319c457143cd8ce22fca17ed28f1dfe3d7c94a82fd07f2341c68583cd104a44045f783fb18190f366138a6f188e2f5460d89130af2149ca6c948302d225c43bd806f09de1fdc42483cd082221ca17ed28f1dfe3d7c94a82fd07f32bac592930b25d22c8a17ec57f0a6216ac23b935f1dfe341c1fc82fd104b32241fd8cb085fb0bf433d8bee85fb05a43bd84ed104a08f417e43f9984e311c5ea8c3102d21dec2bc83f924c54a563638f8504d608f476e528fa51e45be3438f8280e701cc94a9297063e2ae4036916ea52f47145685295a44e287a039d29528b25874192807322dd4a569138a730656294a947c673254a303e94b9295181e311a5f9d28f18560c745f952a59ebe094476e824105363a1494ec20f1e754a5e5758b25063e2b6a94ac32506562f52947c32506562f32946c1ab190949e61fd8b54990b1a1c7c1928d24f2321c5f68a87116e3212946cb1d0ce22c0a93cc67107f632aa939ca871452))) (q (ReplayFast.packedGroup 6 0x136b0d82651d6d012e7428d771f06090476e804b03d20142025cf831d0a090476e82551f0a09fc2ef8d77004e165c02683bb017a3dd49d5803d008238fc7b583891efa136444e802f107e012c074838687134eac0208f6b077609547c286ff096e11443258253049e384c75b89590fa60ce64738802817b090476e825301b2384a028c24f1d6d01367c182551f0a192c2ef8027035e165c6838d0b06723dd49d584bb096600f402086c10dfe114471f8f6b1efa0de405e83c70bf6226c44e802f0b6221f441f804d00a21a6415c83890e9e1de415985170e210ce612a83391ed60f7602093aa86730ce47c28f830d8a11dc20a8b4d189e0f7438144d98d86516a1eec21d1e7502f636086ff0dda3df47c283c728b5008e6ed80230d623dac05e85ef09b20f747ba881f1c9e1c6a26cc6b11ed63fb46ed8d77101e147205ec6b11ed6008c6ed80bd07ba3dd41ed871b0422071a1edc53f1f0502f67c18ddb1aee14743588f6b1bb6008c05e8d770776022c2cb84d91eea0f6c7be85d510e6384c4798f850d86469c75b81fb038d21ce0688dda89b313646ed46b19bb61ac440f803910e63bfc124939f1f0521de2f88e4e90e7207ca0486b0905b0354709481f9bb63a1440f82451dfd207e6ed80bd1f063a1411f8edd04a6384c06a88251ee91ac66ed8d770a3a008c40786b1103e209637c86868d63203c6bb8ddb00460eec7c185dd0d62210c45082431dba093c75b934f1efa07c42ff80d10c52384c361826d1f09207e1c1934f07dd203e6bb8ddb1d0a08fc76e82530fe30344709477b81a2106612c8e12804710640118eff1bb61dec01c80d31c26015404382151e751fb61e183868ef7008ca1746258c06189238dc0e11dfd189610c87f08a3b037477f441980460bc677f8ddb01ba35da011c0230a3a4a147b580231bb6106428e86f91eea0bc43798f7d0dc6022c1e180d50912384c62582530c4a3b7411f8e848a3b10640118ddb0116165c7c1851d1eea1bb425986250a7f14fc7424625842200e4044808700b6015423a85530ace054c0c6453f8496376a28ec4770a3a1c0c06a82611c25147610f80890837056479d44198046376c045859709763dd4178892a8047376c20c80231f0635dc37c83d480471b046bb808b0b2e037c7ba86ff0dda3e1401184510965008e7be8d770116008c7b59027017b092c74240238c9617ec2ea802308360f1c5da89b5107a210c43d887d11421a6431287490ae61c8c843408f811e023405e44d981be35da20ccd771bb6022c2cb84bb07ab037c7ba43cd8bde4a8219cc3c9078a3df4a0c8f6a85e3106420b8f83250a3daa0f7c6850cb23a3205ed0951c25022e05e857f011605cc17883cd224a07bc77f833909b240fc1ea8e8c89b315fc0c683f9ab0a50ba1eac1730afe06a40448d7707aa539c01e80410ed63dac0d58e1b050a489a1eac1f303f23a1479d8f7d1ca60f5219ccf831dfe0ce41bb41ef835207ba1ead623031907be14b81ee879b06ac14d8b471dfd0ce612382491d0a376c01f94e685e3022c05e82f1052a15fc0b98d091a1a0ce481a83cd0d1217c474643cd8afe05cc6848d0d206a511c2bf81731a12343481a82950d1218e42f69363014615ac18593a2867302f4178857f224a3e0c79d83391d0a409c10a81fd042e0d8e7b58d771d6e4ff47be4339852a3e0c194c2471dfd0bc605e808b03560bc434392071f050bc61788848864f14fc90f42f18d0e3e0c16a8f3b03aa3adc10e820f04363df47428d7727fa09041258f6b1dba54ec6ed42d58352051a0b1c8251441051e1aa83cc817b0c9c0a3808b02c606848b481a32882032406180bd10e607ba138cfed1ed507be17a8f3a82c7058c0a3416b877612ca0b1c1a103460f32012c02520fe45cc45c414781160c9c82981ef028e058c19f82d482c7051c0f7905306c6058c3bd81270eaa546a0a3c1ef035a414c0a38eff16062ba4590857902d642c456383291e7505ae390953302d507be82981471dfe05cc19a933b1ebe069c13882f1261a0fe43d881ef00da3adc6bb81dd05a2508c041914905fb00d40c642f186c60cb43bd4271834e051c77f8b03145209c49868b1f156a1c6ca9381ef00da2c5475b8d77072a07740414271834e28a4581933b066a051c178941d04e202bc6ed8095016a00d41ca8d7700de2bda138ceff1c26034c06b8ddb1aee00d410494e704e5051e8298297028e09c416acf5f02c60c943bd42718d820bdc12e825f04a2095c7098f851dba3adc04886510c0208c4407882d017e1a720a3c297035a0a54829827f16062ba45908ab5015e376c0c48b1f0e920d7c4198881037a212c7428ee7162904060718f7481730d44359900e8117022c0d2808b04e21fb405c834b1ebe06840d1929b026e05b40cf80c3019202f408080691a1a3cec16a831f12fe2fb45fb8c0908fe549c7ba814717fd0b56034813702da0d2c0cf80c9018634345068c87192e32bc23f95271eea328c0a3c4b30b060e54296951709b236541ea80fb05a64132080ca5d063e2a8a05ecc25185e11fc7ba84b3017a3bfc08081d50c7a02bc6ed80b5007e40ca080ca6d168a01b46bb83e701063df401c82d4817b0a5443b40b98fda022c13888c105fa207c7af819d1c260bf44568eff0d820a2c06d80d701a63dd46bb8ddb006a231405c80850966) (q (ReplayFast.packedGroup 6 0x21dc6bb934f1efa096c1698eb682034a7481f408f805602b40268e85011e079412d8eb703d641c47be408f9d0a013401580ad004606fc76e808f047e376a047c25b1d6e3a141308e13112e3df42ff81012322405a026c023015a00ac7c1808f1efa01341068dda809b0134742803f0652013474282551dba193c20782711aee096c75b85ff0422071c7b593011f0e096c75b82551dba4ffc12f8e130122405c401880d107e08c482282f7196e388c71f4271809a3a14207825b1d6e0d9c1388f7486cf103c21a82d391d23daa138cd7f113a20fc5b38270811f3e0c01580ad011e376c056802b041b095473941bf815a0954015408f9f065274742804d84aa4b72015c0ad0046103c7c281bf005621dc6bb804d1efa023c75b81f1041a376c4748f6b058f10cc1ea420d8bf635dc207843b08823dd47b592770d9217644e68b66811f02b40df802b10ee35dc0fd903f0ef6376a026c0ad269e00ae0df8f85015a008c742820d1efa013475b802b1c26094c76e823f1bb610ec22081011eea3dac42186c9078622844dd402b9d0a08347be804d1d6e07ac0d781bf1f0a02b4011840f00a61f4c401883f0202376c047802b058e03547ba84331ed60de439287cd098e03bc08189751c7d04062ed840f087611047ba8f6b00661fb2026cf85041a3df474285db037e02b4011840f02023b7411f8ddb087611047ba8f6b00660f0c1c3883d10fa0132163c0d11aed083674281bf1f0a02b4011840f20ce3adc1068edd047e376c21d84411eea3dac1628d77043e51ec9ff836704f90b162f1803303d2013c1e291cf28ad083605681bf0de6196487541bf9f0a02b40118f8305a606fc76e824123ad06fea048f830c96103c74281af0bbe092c6ed8253049e384c75b80530c0206fc7be86c303d6189c1f294571ed6200c1bc883f10f21c9439184c7223506fe742824b1bb600d46848d0d049e3adc30082531c26014c1288f5f0bbe192c2078d071a16087c20c81bf1e7608340af81511eea181436284550d3a22a445387cf1082074c16282c705860ef41f08f6a877b06bc1bc8725070e21e428c8727077a1dcc388441980a6177c325840f28ae200c20c8f6b07ca10d43628f74883320fc30081af0a390b4e7c28f83015a008c2078d770832106c76e82431bb600fca4e8f7d0baa1b0c2ee832905a51776a4e8f7d038e10d40fd8f751d6e14fe1e491a6883735dc7c1864b015a008c207824f1d6e14fc7be85d50d8607c416983e51bb6106c3f8453fa69e02b220ccd771f0a3e0c32580ad0046103c74285df049609046ed8edd08323adc0f4853f1efa1b0c16983e5886a094c1f28f748a7f3e1430081e91f06090476e824b1bb6192c011841b1c261f4c401853f1ed610d47ba86c522ad14fe41f8f830bbe06bc325840f0a3b0de43928879098e1cac3878ffd1f0d106e12980ac88333e0c742824102023b72169cd7708323daa106c21f0dfe561a080c24f015b3bfc28e8f75041a3df4056841b0202008c1698eff0daa103c220903f1ed607940ff85d907863adc000c5ff0c52226c44e8801107e073c0008386815b02b428e8f7508363bfc0118e85041a3df436a942f1d1a099c13684411d6e384c7b583c3233d083620d8897015b14747ba841b0202008c7438d971f0a3bfc2078d091a1a3a14a178e8d08823dac01985e3015a3df40fa83c3070e185ca2e40ad888610c481183050cb206e404c803508821794056827b00aa05ec82e91130f06181c8758ca90c664b1a056c5e5037201641068265006a408c0bd80ac8a3b040428e8d970835147620d8023087650ba20dc0e9020200e479d82152031012e1f3804a85a703846ed410185a635dc77f8101004610ec04542d39aee3bfc0458f8305a63bfc1bb8d77020235dc011840f086a3dac20d8f8504ce3adc47493f51ef9106e7b585dd1aee008c20793f51efa07e420cd27716ce185c26c42d39aee3bfc01180e901163bfc21d8100811703746ed404da1561062025c6e70c49008e045802300960134169841b1d0a084481f441b85a6013401a80b511ea3df404a93ab1dba147420d86e30d0d106e2ed8f751c263e1436484550ca23f0c454889f0a7e079420d92c88a7f17ec4a786291d6e0eec1028e308a3b2094169d375009a3a1477f8035275608e476e404d809a0b4c81f949d0be207940fd8f7d28363e144128f750d923e1475b803f275602d476e80950ca20f968ab8e1285a73a141f28f7d0bb63bac1698f751aee01346848d0d0a3a0fbc02085ef0cd2497432a86888a3b0f242cb80bd079a247c3718f6b1f0a17ec314889d107e124c5b343e591ea0132169c825009907bea1993fa809b4dd402640518dc24aaa026cd771dfe0404742859700a23df40268e8d24de4eac93a80990cb2109c004803d02e638fc94482b91e763e1c83185ed0e2e0b441698685217e331cab0404d9d0a176c6bb8eff03e612ec3708f85079a49dca2e889b1002035c746804d1c2501462f286f103dd012e011804b00a250247428f83006a4eac96e40518046014402543d982a2021c1ec83e5281d014601a8050871300d4a3c40e9a4323e0a05ec4931255012e011804b01d202f2194c1e5203103a66bb8f83293a3df40748eb727fa22947b540e9807e07ec80c40bd8046012c01f8051a7560dda025cf830046022c742804b0651) (ReplayFast.packedGroup 6 0x1b0c7844ffd89fa1d648934fcd86923f3239ac1d904ce1cd22a3c36d0a8d3c8e2978f22997f11fc65f453f8d9214fa7fdc40724b10b4e10482d295b72b6c9eb45e9852e17a226cc5d509b10fa6af683e88a8715642a143cd88820f323c8c5cf0f21250e23b8942854b172c1524d4d9a9a4afa5c2c57b17093f8e066806925a91e163c293149fb34f0c213860e890f02dc2438bfa9f87360444341e1864a07826d7d21323312b163978ac48f371224610453b919a36bc46a41e1905e078480990c50a7a14ec3cd4fc1837606e418b896a9e3f1c845624e1d8ae63c7a2cfc255066d12362cf8fe30b3e124c246888499330d3c19d46b78ae638743ae45e98d660cf467887bb0d66326419e93470d6e15542f44fb18ca63ec240bc3510d7a033440b4fa78cf6378a7c7c3fb15253d8e037928a9eb345a47e04cbf817e443c3ef80af197d34c66988d209e47054c9004ee78a4e01bc24791cc873f0e7c50e486fa962401c1c180fd10de584a2b6c56d2a3d3b3ea2589ba89eb0e9c292858d024e1d3427a9240991b01bc2938c8c9d9b159486c4e738e922e26398828522fd1d465c4875090df21bc09f4c8d89362ff4461861d191a20ca727d281248d393602d8ff49c731d248a94145824214a40a290752365386e2c78e1a9c6314ac7e28e229b6714a42bc94951b664e0a711cdf10109386e255913c8adb15b44184df180ae016c7fb4dcd864a44e26dfc5292be653ac46a84f3263936ce27995e511a936668c294cc92ef122c84744e78af205a4273458b8b1625da546ca2f07f62a326c9c74d0aee466a643d57715cd2e666438c488ea31d44a308b989b0f12fc9224d7f95ce0cac5e847518ea235fa6c2c0b70e5135fea328abc9acb468441986909a9312acae74d458ce60a1caf491410a7a43f2697c72f02c934965f293cd1805348e3988d1b97fa45ccaef4a8995122a92230c68d08c2547a012c325004a14f487f4d178916443a685c3471c092a2651583fb1511108e2ba84229a0f1b7c7434cf5aab6436c0cc4cc5a02602dc7de4bf9850a54625cdcfbd202620bc45c46798cf24f223bac0bf17f519e65cd88d6899f146c3978577099d041ea8f8833220a220441890a90c5a14a439785772266212c5fc926d0f16552c26581070e961d1c3ba91210cf221ea654c0db01c2345a5fbc28517ed325e06f8d8699230a149674c898e92482446f88812255321e57783fb185510462088a1e990b346c6b28d4899032204607c74922552fe62bb95b097ef1d245f9c5290e6245fa5e3c529023a36125e2cc6f090a32725dacd2f1a4a07ac6914bb380da01c453f4a3d992228f25d7ca3f16ad2eb62ea853e96e7002401e8f8e966f228459b4b718b662dc22f4c4fd0bd12dc62de8688965337c411f8dea91f72ca468e4029805223ea154c47f092630ba07bc0f705512cde7b68d6d078e3d82594cd4b047e34e2563cda51ba634744748dce95833b5411f8e7c94af2b0452b8ac6964308ec6e84b1f8b0a56ba56dc37f0702434a560cac11b15253e2f2894e958f37d406a8ef4958336cc06d8dd0950b003c9b74a7588ca028a52bc0e101a6382251dc58523a928a604c91349433332c66e82451981277e6c98dcf099237621f0c3e11aa236cc06f8ef4929f43b44a749cd8016007408b49b599b235146604975acae033a4b8ce7d1ba608fc76a49139cee3b3c11f8dcc87cb00dc1f24271922609c474b477389262cfa1b3c3671dc90b1e1638e5d1aa207dc77b469b817e37d2056c0ad0ee635421ecc3d90d352576325868a92b3383411e8df0929f54243d747738ee63bd246dced328523742302cf5901be37320afc05711b505460af81510c09252601c91c0925703546ff491f8aae45f2489c2711d9a397247ac55520811eae2aa92828cb7155c970412b8256067a305c65b0c161eac35f48f39a9635c41218d1c91cf161454e48c59d8a3cd41208e6c9183126c48f48ad85ee4842453ce8104823b62452cb4d00de28da450c8a11ec60f246b548a187860f146b7489f891e124c5a9481f903e3dda44bcd391ae209046a5414b81e6052c08b484390863a823bcc7791edd21f60aa811690e73b3c73b82411eb9210e0f58e6c8fe31fc459b48419c1a362c1258dea904b092c6e6481f9cfa090476a47f18fe207ac0f88d38901f37ac1208df08fe339f46b781e91d5d1fb682991070f651dee7b78e7b049637423bcced3048239ea34dc69b1b651dce06c8df48d63056c0a6851287c31ac41f0474f9e4639ec1598e388e4f05540d647258b2a2f1a391c131033d1c460c495e100991b9e15b8dbe8d63038c06e8dd0815b02b46b680db1a551a660c2876a8c9f0c2c38e82b08c4f428c27d94168c4b00fc023844c8c2f02742eec0cf00ba40f228ecc390c9a29ba263c5030ac21eba20dc28513551066281804c87cb471c04143e19a3a03846b643d987b234740698d2a87b3035c06e8d8a87ab192c8ab405d80ba033a1decd0319ea132466243679e6607e46af4329848e3dda169c059006a0f62163c2c71a7207e473e42c783ea07cc6b74271a68207cc0f38d42841b178c01983870c2e26ea0dfc5fb0c023aba080c2d120c502b607180d71c11023e300894928c501360c481810ad500ae0dc83f5220d008e056804d011e21dc6bb80230202376c1638023081e02b4015804d011e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b469c40bd837206ec18681b51d8639ac05e81bd052624fa115c1ef05f23cb41b78f5e83df06e40dd8ec506de32da05ec1b503764be2034c833220a20bc8629013234a49848c5401f8aaa45aa00dc00d03724daa00ad407203200fc38f400d801a1e4400d837d1d3613c400f81ac801b006c1be8e9b003613c4034801f00361f2411594ab00360df400685c10b72005428a852d010a02f431f84bb1f2a3e2c6bd8e871a820f1c34689b713820a440f7422b803e1f242dc80690b8e1a0400d89a7133626ac8e589ef097501a600f801b00d20f4427881ad019a006c2c08069003e0f4427881ad21f205b4a5584ff0b220dfc0cf8e17068a08aa00fc01f00360df400685c70b8216e400a8e9b295613c40d18299120a14b41e589bf09460214341863f1a8201bc6be401f803e006c1be8e9b03460e0408288ec8703006c2c1801f06fa0e04443959309be100607e8b3a8703576400fc01b0b060df4ac984df01fa13c45058573295614b44e28e9b121e01bc6cf401b80d2007c1c0801f00d2006c20084a91a0d100600d85b90b8e1004340401b803e1fec20a841b0036563a20dc415003e1fec2e585b90e7201a49a8841b08b227044e2867108f63e0222cc01f0ff6105420d837d08b219c488c8f65070a27ea22cc5cb0b721ce41be89f708b63da220dc5b9003e01a49a885cb0e72173c4ee89d7136e18747bd438187020dfc20d84a92531106e00f85c70b721a0c3fd84ea882b42ac00f4401803e171c2dc86830ff5006e2dc85c70d02007c034800d0702006c2528fd71d0e098413680b50e3d007e0348381003e100422c8415135e268c4cd872f0c5e265c84d841a882b4dcc2008459082a1e4424889dd020a249a248c4150802007c03486b50702426c2e585b90e723e1c3e1849113f618bc4e2441588b210042b9801f0b9616e439c806906fa171c34087c90b3228444fb845b13ae14840828f8d1f5210542cd8933110e205c44093551425173e69789dc8b3323bc2004491880215cc2908e8708ee166c4438881110a42a4a4a91b3092218bc4bd951512b512464b7951512ad07be0f7849088b3128c20dc5c70b721a0c9b9801f0f92172c2dc87391f5200342dc841b1e3a1ae476f824103963a3a200c01f0b9616e439c8a0b08b2100450387c90b3219cc7d44599880216e42e386828803128c200401f803e0a6450584590b9616e439c80690b8e17042cc84a30d0624a424f94ba8b33007c200c299141611642e585b90e7200342e3801b13a202d434480af1bc50a66339867b140e128c4e8401f8b8e16e414c8683003e1efc20084eba97e1a92200c5c70b721a0c2e58739125211dc20085ce88b713ac50844018ce6284c50889f709d64ce444290a921d1007e2e385b905321a0c034801f1252116c23b849f0b3219cc50889f7080226122ccc5730b3228444fb898509d64ce43bb8c048b3316644fd86b7131916662b985210b362214854875d0b3225ba00fc2990036003405a85c70b721a0c2e58069003e00544f090b3291e1af4a5e95150559278614c85c70b721a0c00d800d016a42c2352c5cb0b721ce42e7d3731f510a662e585b90e7201a400685c7003e173c1bf801b002a2784b1f86a50f7602d43448a49291e42cc14c81c926e6363a4f0c0690702426c2518fa7001a171c00d85b9016a1a244f0837d13f637744ee49e1a94e15cc24c859b110a42a486e816513c21cbc87450dda6e64d9a7d3c5cb0b721ce400685c70036271423d84a3016a1a244db80af1f4d37760578ddca15701a425490aaa1b74b8c85cc373236d42c685c90b087970f2c50550d3a53606b285cc293039142ce00685b9039624ea858d4110d72183a35bc5170d6d106e144841a894701a425190ab8d6a3a1a84ac405206a1112198c5232b36223c41c8359110e220444290a90ae644ac398914b02460cc27e1ce9b0226160c25f859302e61e0482b818c89cb15cc2724fa58a42551caec4fa1863657a27cbc395279a4a4245cc03f20561e84a9b41e183c222e234bc33f0d2e42fa78dd0131f79267e2b9899e88bb1224291845d21ed2fd60378bf509323f0a78bc82f106e217487294509e2b09fc7cb8e6087bf08f476243d787ae0f7c2894f118916121460d4f0f8d861b147ca4f099e2a3c6c7d286d51f393c1e7838f051e1e1b147884f079e0e1b3c3648f169e0f3c247834e619cc21b343698fa09f2f1b2c36a8f969f632b8c0828c2897572eac7724de78b26361cb0885691f621a0a6d4cfed1b511ae612a82530d71166614485989b1f3a3c7d4824b1bcd28b629781c727e64704a0148c1834628b205ec0bd118231942478c829a63327c9e58c06967744144408b3a925f1cdc084892e961f12245874917922e34c406b80dd1b1d32066408886a11f1934550508bacae49ea843c7310e6e328283ac6cf1ded41c615a90e31c653ebe03d8fae88eb11d428783b702ed11d67f084750ace1c8a465c54b11953a7eb0392089ab704246cf4bed98122b641fd8bec9a8f3cac7944ab59a8e2ad474f92308b43146c2d04a8d951a2aa26a3cab51a7e079c6a34ab59ab63a7c73344f5817e13d23d8c7b11569419e03680e696bb000c5ae42d98e921dc416c4ffda9c2043c7fe504d855a0ad2822c2491de9410632986be972b00445ca503d8d421eda80bd1e71e75403e2448c309e13) (ReplayFast.packedGroup 6 0x29f4431908d017e258c2a481949037206c54c88f903422c5a47cc1051949206e30881a1034e54cc390859710360b9c8b190b51645206ea9987210ee2574ca1f8e1c8c23458c55242e7984e000c62242cd835603ae0118cab01d61cc41b983711e7255ec9118e2b20562eaa088d10d04e903ae61f80eb163a0b3450182850c2204bc08888f923d63fa4173881b195a327c5dd85831d362e8c7918c07072e05cc00648f98c2230fc142829b120a3bfa088c611187e03ac58e8285059a04440898c9f10360a6c47c90191cb9206e8f58cad1b9a32aa308c1ad01d7184416681a12536324c1a581372132032406180b7153e301c67a8c83187e0a14501951f1a6220d427593cd0fc603ac6324611859a45c42ebc7c500450b3661f8927163a24a460381a1153e0a140a0891111fe0a74655812106be20cc8829121110220bc40d874d0a52476ca6794d70c22175c1664911987e32b419189109253050461f8929153e0c6c4938b1d050a4c441ac882f218a466465683511e5a3bc414d821d0436080c1078f5b1ad23aa473b8ecf111924a649381a11639249e0a08c3f064254ac6554911995a2cc461f490f867e172c19f956c921706841aa490583521f221aac355034e2baa1aac1a906aa1f2247bc1a50f8923c653e8c6d183631ac32e8af891db336466e8239199523ae1f784ad0f912326014924f107922ce1b88022906f041455b4827946201c452a4817976628f23fdd4ef13be092471d8f6509923e023facf6f1cf6091c77a46978cbe0f42006c00d0d2d031e00680c688eb003423a4735801a1cd22f4c00d0bd11e460068e1a8ebb00344a74753801a28ea015c00d00551c9600687248e47003439146bb801a482a35cc00d21e51ade00691668d4b00348ee4681801a478a338c00d222d199e00688268c7f00343a9462f801a36522e8c00d25ad173e00690d48263003409845cd801a53b22e5c00d24bd171e00692b0877f00341df45c1801a2cba2dcc00d1655166e006964a8b330034889454b801a593229dc00d16d913c6006950889d70034a8b44a3801a23220bdc00d02f5124600690ae88f7003485f445b801a43b222cc00d2195106e0069020882b00347f343f5801a0fd20bbc00d02ed0f960068ff087a300342e84021801a00821e5c00d00161cf426a91fa870322846b6437f8b7658021becf4f1cea07dc6b343299cfa0ca477b436f9be637a41238e0286d32dc435343659e623cdc7978e6d1abe0b147504361a822095430743579b8224ac798432b830a38ca18bc5ed20190b963e48fd4817b250405e82e485f7160482c84de817b0adc05e42e59b6e364207cc2fb01f108ae71a8f21056e3d4a0f7c6bd0f7d02f67348ee080d302f4034847f0912320a05ec48b092a127463940699926124c63a401d82ea3f8a005c00b017a26b405e800b03de23dc0348f2b0e6215cc2cb810522c228144908fc101fa1f0c00e41ef834202f40058921020a01a200ec1b50376390a00cc1b9037605cc702400b9a8e002c034801d00320684034800b1a8e03f40f791611216148cacd888f1072585414c41ef91e2148cacd88871676262200ec0fd133e22cc4bc9179022623c200cc1ef1235002e034800b2c320c640dc81b50031002e11596190632002c49c8359106e06848728f571221006629d85730d7636c4333827f236d002e2b9801d001600640098359219e20c441b87f513fa42a48ca854b0f1a54d448841efa2c224d2034c2e5037606e403481ef06ae24b418b897f0656257c14f8a0886af06e40dd835712fe05cc6854357863a54ac504432b8ebe06dc0dd834f026e0b82172c069045606a40f78f2b1e520b94478898906ae14a407e811d230e09fc14c42e583520b9418e908306d10b9679480fd035206e40dd81a511d624d43988fb91db60be4793422b8f0258aa0f7c1ef0b9a06d42dd81bb0e764e8a0f7c0bd00d226940d488f7045617340da85bb03761ee40f7873b135226b45c282b507f61cc417a82991332488410d821d1a92264a115c0bd06c901a605e806905ca0cac1b081a5045658ac1b789ac83df17342dd81ee86df02f43b785bb246e322497888df11ee54cc4409355134108ae490896b135a1d24a6c81a911ed01a6172832b06c20694034822b035223aa115cc89126901a61b0832b045609fc0da85bb03760dbc1be962b06ba01a407e92f11c490df6675951d13110dbe19582e503520da6a95890a86c30cac17281a5127202f44d8952b14290cae17280bd037206ec18c830d065626c44c7831d034a24e2195c1b903760b9418c830d017a0d844b5832b06cb06944904361837206ec18c830d064a0c7c1abc1a512350b9605e89a5141a0b9418c831f2c3225fa172ca0d045609fc05e89a50ee20d5c41790c5246e282214cc18502ad08ae0ab81851a8d07be39d89cd1e51055e0dc81b5278502f60d581b903760a642e481b50b76055c05e81ef045632dc7358241205e540a0abc1b9036a3a340dc81b5278646dc2dd85c90d1210ec74a843108821a0c66a81bb05320c342e686ef0f7641643c38f291a2a060c4a1892502ae024c1f242998b9a06e40da81bb05ca46dc14c836520b20ad2172c369053306e40da8e851dba3a3411c8361202d02f605e81b903760c340da800b036e004c149893f037a39dc72582c3129a4fe417288f10106)) (q (ReplayFast.packedGroup 6 0xc14964944904f50e061f783eb00b6508a0f6c2f524a1017625783970f7a06ac044805d2822183c12982f503d9017625780890afa213c1cb87bd0cb605fc0d290890356103c360867f0cfa1bdc37793c3058e286452b809d04ca09a47ec836900ba20e41c0860508262ebc19287f69073055c2be858f085a410c2cc830b0f1e0bbc3e8d1f91dc9196e355818d02e6196c37b8fd88f7b071ca038448872f070c0c081850afa163c34b84bf29260e5c80392f120ad104e91384128d3b0c2c9344697830a06ac34b43819ad635bc6a18381041a34e234bc2f50ce31cf47194641999633fc1238cdc8483336467f8241199518ce44a804c8c233fcc5ca91ae88f70474294946b234901c60388c7a86df11ec6b689630d2e349a1b4c369095206a435a804713321ef4238840b0cc60dbc17788cf046d0dbe02394e309521ad423983b708e2154c2b381a905fa0da414a899901fe0dbc6b68d2901b6353a1b7c47b057a1f441b780d901ae3bba23dc83912bd0bf692482fd01090da635a84a9008e06a44cc87bd29c60bd41b444698a960a142cd848f126e2ac45e08b5e86d306a404481ed9abe543406c8dfe83a7210c6b1417b9ae235441238d38808f12a41328253008e06a40e981ab02f6079417a8e6e82f71ad412980470afe07b406586710c22074c2548d6d035203341328269013a06e40bd86330c72088c015836908d211b444a847b05dd0da62c785630ace05cc0268fd882f715fc25481b929ee08dc0b983690e8605ec2e0436983520da445246118b1e51a48928f450abe15942b386ef20ae183a1b4c1a91ff2165c3fb8baf06d2508419283fb169107b60e9857f095206a435a8253008e033413280cb013a165c0dc870726c6190432c842702e625140f68227215a35b43fb88a507f628f20e9c57f095206a435a8253008e033413280cb013a3fe40dc81d30e0e4d8c32c84270f7a05cc4a28227112242b40f686890bde152c14288a10b372d5c5578b550cba28d22a5cb3d091e2cfa0f6c4030cfe152a0e9c04704a6032c35a867103a607b4123861101c635c20f6c1d30d6a166c30886b50196094c023867108a23bec6a881e90d82023c3258ef883a71ad40658253008e19c42cd81a908a21b040f68d371cca013c3008e670f7a1bbc731864b0d3a023c45481e50f9e396c50b81d283db1ad40658253008e19c42cd84510d8234e474081ed011e192c73f86ef1d0919c62bf81a9013a19c47ec860f02e61bbc0c688dd249119c601a908b1451184632c86ef0bca189c344459b808e094c132859b1d5e392c74b82471d621bbc75b459b8afe12a435a8253008e033413280cb013a165c0dc86150e0e4d8c2138173128a089c44890ad0ce218442cd83c324f22aba4a2c6590352251494085ef2cae1a224a2c1730afe12a40d481b90b8228a40c692490b4e3f3a338c615044e224485686110b360e0c1e185c11699184669a80e31c8d166e74b82451d560f346d2453b8bca1a220bdc3b52569011e25482530d6a027402384270e0e09941348111220e520492b850107c20af40c08944808f12a435a82530a76032c04e823502f6011c34486b504a612a43839481019605ec1f0453b8be21842023c1b90e8615f484084030a020ed42f884470056011c338417b837200fc15e817b0afa14ec2cd90250b812666239847109f64d6a048c651012208c202fc09500be00824cbcce519ce15aa1ffc4fd07fd150e38685430e091a5e7388ca88c07180c34b498f821201d24c6c215278d118e5eb8bd3020a2b3a206c463081926262be83bb027a100c250911112ef25dc727808492ef015472647df92ee1f7c809885d13d52526b0b894902c1261601b84a292f753142e749798e3a1e1a4b7c3c7078635824a1c9430e791346268873c92d715e48ba496381b6035468c483981b220e24afcd9d01c6325a4adc3b7082907e670a81f903ee396a4abd22f09d510de21b8fea929f05640d6494382260bd249cc75f05c107e60fc8e14926b3a247cf82b91c810ea649a83a912862534b2b8938929b24cc807494381d63094b2b8932927f116c19b414f829e06b249cc49d184d24d6249849501d524ce24e848b185d24b639e8b6f1d361c5482b492b9d923d2c1218dc4925304146584927820a2a6a488d0350bde1a2247cc1051805235e32c8688915f148c7ee48a381f60082024c115009120e67388d9d01a236d232fc65f046d206e2f5934f20521c7a3c6c23702f21c8a394cf191e161b3c789469b8be2412230ccf071e2a1b4473046118bd61c1a2a4cfed088913b62ec83c30bf618621adc4f10e09065eb088688832b0d6c0cb8a2b032a2a9c0d284ed14be13ce9f787c9219113b60cb8a2b034a03ac8b08aa486b7065c0d18a2a832f065c07581ab14de06545538197031e0d6c18c831d0642297c0a08173114655cca8a8a89050a1ca412a869b15210d6ea958aa4832f06545538aa522c2048caec873114be0504441909114b236ea0cac19714be06542bb84ec832f15245379115032a15dc2a48a6f0c2228ac19294990e6e03ac83f909d119a235c279901310720cfc0cb835b01b62b0a276c7710c2228ac2a48a6f09da42a43c687370329184630881a501d5152630882cc832b1e5440d80eb059a06a454c8a6f0a562a943e081a514562a2419288af282e3f4c47088e31522) (q (ReplayFast.packedGroup 6 0x107e436864910da2164433885d070a15d420f80d108f113862f885eb0e0513765f283fb17b512be1428ea4889758dc1f786370b310f2e1e583250ee219e422543cb889615e43b883cb2b4e452a23dc5bb036a172434491b68897011c0d281a908961d240d481a5008e137451185291711112e4ed89d91516009458343cb834a011c58387710ad9011e0d2804686f7336466e823d19fd075e01f803907c101862df85b3052a3a6202ed3c30dee5042023c0610d6a189c0d484af080615f402391c3088e1bdc1b48fed2785011e2578403243a12bc59981d708061ab42be858f217a1ad42878501008e1bdc37783cd00ba02cc0c28181009a4fdc35280c70e3a03ea023c0ff00ba011c14a91b506cb206c8db41d7880615f44bb40618352112c0eb806106ca0dec9d7847b0a520f2c267d577163511ee5178a270a360f2a225c4af03520174295847b0016112a23dc1d700c20d940d4837b08f628bc51085251ce511ee0eb806106ca0dec294873108f601bc57e83cb87964cb223dc37b00c212bc0eb87310a5214ac024836503520f2c3b4932d0e8a2bf4711918316250f2ead288c683af018425781a903560dec02e8295143e2b9449083cb0a5601242258ae100de12146b68a85289202140eb8df10e620d9457787490a522484257923f157a1d6c3b0863f08f609ec38383190c2a3a7a23dc52906ca2804577444b8c7a3ebc23d43cb83520dec03081ab190e287a030c4af0352017426785310c7a3ebc225837b00c213740d582950016138423d818507964de47608fed00864e7c22444cf86f612bc0d481ab00c2112c45b811d00ba13743a482950b3640e45e78995099d166e1bd84af035206ac030844b00ba137445b8749052a2f2c26780fd22a902ee3b8921f017e02ea270c8b7099e2f3c6449577207248ac6bf44cf8d5605cc267873d26f213822a2c531067e128c34a87852c6a1a02270cefd1ee6038c06d8d7528923842225c4af035201741bd806109ba1dc40d5829514d202fc90f91031486294c0b9833f0e62112c35584cf0e7a3bf47088f7301c651246ba44cf8afa06342c784bf0a56526c80395b720ad112e0d481ab0e6205cc2be80fd099e29ac2958da9030a183c760867f2a71018625781a900ba0a54270806101621aac1428eff14ae0274225406186f613841b281a900ba0a542c782852a22337477f85a70a8a37d406794490bba01843a2884717e62a042428a948a8b02fc06c8bc7152913861b284af035206ac1bd805d186a26c45399039183e14c431e8faf08f655dc61e447b871a255c9e6437b8352017414a81e503560d94360837b15da2c9c588912d1596075414295111d2e121457d863d1dee16b42ff945f11350dee1b284af03520dec554811d193a02fc0d58c4900ba0a541428bf91dfe54446fa8c110b4e2f1431e8faf019e08cc22586aa86f706a40d5805d0ee211ec1bd8c3314e2138405f82950afa12bc70488691eea30ec2d38da90fea3a54377809d28924e6a1bdc29506f60c943b8859b173602fc85b8bb688f71dc40d481ab08f6138485d85450b372a4c8a38a4e8a8b2e6c06d80bf0a8a2eda270cc33228e2e5a23dc771095e06a402e829503560dec6198a71090a3074298863d1f5e21a461d90ef07964f321bdc325050a2eec778833f0eea0c9414287e5177620bc78d8a6081770cb490488e3211a237c88288810eaa1dc4093858d0a52430490f94cf231211ec890872d01760dea03cc07924ce0082052c0b10149112e0c283810dee11241cbcfed28210e0638f958527850d96844853309fa12bc3dc88d10afa4c0c02e8365072e112c05983810b6a0e82225c44b12460114ace90d88897159421683610f5d0e5e25787b9211214cc02e84f70b1e41ac1c0c00b0d660a54384875d0e150196032802086cb12bc2be93030f722344844853300ba13f427b858f204a0d940c08295036a0e043598708870319fc82e85cf09e21eb438543659d9a111a140cb3b262d01ce71994930e790176257805d03861ef202ec1ab05ea12bc0d28073050208cc0b9805d09f642f42be8531011214ac1c080cf238e0d940c643819bfe357c06c8f3086cb14ac11c4281895e06ac0d2807302e60174298852b09fe13f427d857d081e0bd40058281031a4f0ca08867f0de61b8c006929f06ca095c07a861307c90d9617a80891c6e045c12b804506c90a0602e852b0d2d08e60c2867080e70174298852b0afa12bc1cb80b300e608e42d392e28473525c44a85b519ad01ce1cb80b100ba14c41c0808909ee12bc207858f0cfa0f34218842700e635b469c8d6b1a9606bc01985e30472354437986e3114235bc6b9804d0bf619443c3870f10f501ce1cb80b1084e017429883cd03560e0404484af082601cc2258e9509c20a041638e5d1de21a9c66d81df06a513860718ef3078a07b2225c1ab00ba14c42098381011209fc37b86f31dd62ebc0f687f7177647121cbc1ab00ba14c41c080890a5615f425784e11fb209fc1cb86f7084e1bcca1588fb08263bac2cd83c901be374a1cbc44b112a50421c0c05d0a5613f40d586b30f7243ec89887af05e61df439e8d1483db166c59e405d895e15f442783970f7a196c0bf81a5035601740f6867f0cfa1b7c37b86ef2cae055c9e18a19070210b43028fd9013a295a302c58f0b320ec41f9942300b2) (ReplayFast.packedGroup 6 0xaac128825704ba1e9412087790ed20ee4086893d0812497482b80350251043614a9487048249bc08680350c221c42086c295290e1de408687688773159c20a8471006a010409442ab93621bac3388701035226fc00c926f00f20aac66881a10b260a542de877f03c635e4281850d24ae5154319827c855726c437586710e0206a44df801924de01e466881a10b260a54a4389af292e116c12087791af2159422c86ad28aa1da413e8fef0d62043606c889680f30d1c0b98785127d006633889b1035226fc37589af00f20d1c00c89c080f3002c33881a9137e164c4d78079080a1dfc45e8251083235e203cc585016219c40d089b10e0206a44df86fd052a521c4d7949708b61de403c8011021a007c7e894fd019e1da44d5815902530fbc4b1410d8ce226bc4d881a9137e01e40b7810d025203ec14a9487292e09042c2859320ae1df41554079852a521ca4b824108b602c405981a10b261c0437e86eb004204b422b85c700f20ee429a918e877310bc05880b30b260e8429785dd077201343d2827c80f3008403c815f0a5e0e822e3c02108ae1de412081a10b26007c2e38d7929fa09743b4896302b6057a4b1c2950fe222844b149c1a35624fa4dfc9b1052e1f0a4dbcf751c2603646bb49b1852a0a5c1768f3a87bb10d41ee436386c63e0a4d7c297052a0bb44d64671852e0a541798671135b1bdc79d4671935a0a544d5824f0ce249440e391ad11233a8479994c31abe1dae4748f2e8ce30a544d5825304a209544d682970ce21c0479d4671935606e4a438099135e1c0c44883ef1362011c9d5803d0ed619c24d8c1ad0f8642648008511220e35e2448c8910ee526be43a8891808e22424d6c6fd1e7526ae4629487107320e476244c984a2094c84c4417882e037c6b5441781be105c6ba8d33099205924d3c2532821268e14b8295168a122424c82b716822ccc59e48a7914e3dfa3a8c751284d24f62a98ea2904b3d744128e7692571e0418587c325c523263e183da9123231404c81ad213202cc0984773838e01049d588c482172d140858aac8d3f02242098d6c8adf15bc6ad444f9d1639440f88d3e856f1dcc5a2422b8b0650da0fbd3ff04f9074644886e304aa207c0d9cf8903ee07ac6a140ab8d3e24ac49e80ab28123212055c0ab036624f434f81d10456090c748825901a237ba115cda31b5607ec44c9623038a40646e58d910b6e002415b905104b236f441e825b1b120abc2278dc905ee02420e8c0ab27fa06ce34f81b304863fb476341b38d3e3fb46e140ab927a1a7c7658dc7036650247f68c851e7e0f1c2ec81d11ea622649e081fb1c6a3a9c027888d100602ac41f8103005107467f68f3f0bb21c844649623038a406471a822b0b6e002482882af0d4e20f417b82c11002113c0e88ea704b2096c70180911ea123261e381e503f63a9c2ff89a30c561ccc46449a3913a20fc0578b66934356fc1a68de712ed266e7bb88e91ec9265604c82510f663f5488349818b6e48d24bbc2552821259e12a92e28f5f1a0c824877f0f5d209e4b3882692df3bcc6a88ef711d23a5a4b3d1c51659258e55780bf169d233e02a802090fb33bc10781c310f91f2e1bc803100521f2c41e487d897e13144c0804310f91eb61ba87ad0f7d0dee25f8cd906f60e8c46746799fda19e2459c3732801211e1009488851f211c145828f1871211e5a1829116d519e642386791301211e28084f70086259c1f885eb039519e628084f70cf25274a0483f08cf3211c15e8678908f06d426284f7116600fc0e190290bd655fc42348b3916612b42af85010aa213dc226939f00720fc49a788cf26ca33624a0ccd9119f330411d8cdc9167140427b83ed29020faa2a3c687052e233c2a388b30cb21a242f889448bd312fc90785e924d1233e46788b306e250ba467d4d10a8f151c76e83711d89151e4598c23119e08ec2a38ee4924300b437a86ef0dbe25044718ed512423b624a0c02d0476238c77d89211ded249e54b8927144d005600a80931b8102f605e894112c608ec7764963817a372a4afc3730045255e779823b1da1251688e8dc0924738cc07a82b49243105c27648e39da62c8477a48cf852e1a1a459c8b3119d23762448afe919f4dd4897832a90df1d844e486128a934e7c2a4486786e642e443388ed2786335443785ed20b24bc482e901e90df0dcc436c181278521a636a86c91df5216642c90c290cf0dcc9e1830386e20caa180c3030602417242cc4430d0d213e059884781620082421c6cf0d923dfa41ccf3504863702407c3c912de3cf23f6c3b7019611ba3f2c6590d051ef621d86868f5b165c1664787a20e15aa032c5050a021314032477582e648e42b54769901e38323aecb291b151d1625a87448eab1cf4a9c85b717091d16804877a8e5b1cb48538a3716b240e4558472d94722acc81c8b628d4f40640e2800920bd1a5634a8e8c8d3b010474d4617818e185a00ac01527851a5e251919700411a561bb937519851a0605193bb236d0bf602a82fc8cf323b49ba837a8c9310141e8463f834a2bea30ac57b1c6113b636484ec89eb121427a45c3807e2dca030c5c300c10b662bb82d88c0b1c7434e405f836e017a301c1b90c05173e19f961907ea0c443c282a307a117260dd871707a116fe293886e8b3714c4340415184420542292c6b30fd9)))) (q (q (ReplayFast.packedGroup 6 0x43605c829504a2093c12a81ed0b0a043400c80870b6a164ca4b8781066e05cc2819056821b095408680b907ba1c0c04c807105570a5c3e195ad20c2441a086c24f04aa094c37e86ff0d823a147c28f751c263e0c75b81bd07a9007e0388297035a007c05c810d0032021c20586b3055504360b681370992007c9718595026e0d2c14b9099017206240c2829504c2096417a810c83c7062481a905d0e2104363798e3310de0b5c2f69005206a172200fc297003e0a5437b82f51189007e05c801f00820a5c03885350219007e29a807101720a5c0f1801f021b06e4128825301321c8c0d6401f83c611a414b829500ce1c0437e83ef082602e403886f70a6a06b408691d1069609649488873003e39549828827063e11c20f1c46900ce1c0437e83ef052a02e403886f7000a02cc0f1825304b21de440f83c90fe210265a984931699078e0388297035a0a5405c86eb0a6a474400c80870b660d440f1840904f914d60c080b888d302e40c0829501721bdc179829700e211a404391d103590bce12982f288d30a5414b80b900e21bdc3758469237e21d401a80890022004c02b85850a6a06b41a885d08a6b1bdc38082970ace15a422295ad071e0062234c89704a2094c204c099030206b49689001220d0bce9ff889680e302e414b8295008e33440d281a9237e0bcc20487010dee1bf429a88971ada094c12793ab06d201041f7846900e22ed41e58915091e317229ac0470b2e14d4208806d155a2cfc0a18b488a6b011c2cb83cb122a2a340368ab902862dda204c2f3052a02e402381a919a246fc2bf81a5052e449420486f90952515429a8769112e104c1e58a3f18b914d620486ff008e02e42bf912505e60a540d48cd1237e0a5c1278d7708260f2c238c7f1175d10261798087035215fc14b82950b5613f427f840905ea53e2204d2e303520a5c14a82f50b1e02e4023857f030216ac27b90350a6a1a22179c0b903520a5c14a86b3260e1ee400c82f30557265429a88c4817302e42bf80a104a210248bb87b909fa0aac2d54409817206a405c80a106d2094c2bf81a5008e0a5c14a840907962454057847108fe32745898143152911c62e18471224a31740448a3f1a41102605c80a106d2094c2bf81a5008e0a5c14a84090b86449434f86f9108206cc0578dda8b871c0437b877a88e3210437c8d8c881302e4050836904a615fc0d280470b2e0a5c14a8071224a1bdc2088841036611fc5728143186506ce61080bf15c501c623b80890a9606cc0388485184106ce609847f182905565b0848f16ad02e6050825303661be437980b9049e05547ba89a3105a1022225cfb1184906ce1ed80b9849e02e40aa82970e021bdc37e877b035a3e8c4d1925102b206ca05cc1a102da02e437b805d04a647442059250817305b41ab80b888170a5c14a82f2817302e48e8808682ab055437b83570df2376c4168f7486af094ca0a4155852e50440dc825504a2094c1ed87010ef605549e8847108e606b42a9856708160edc248818c82ab50441ed8253052e11dc1ab81ad0896161432d815524a1112ea08825104a60d5c42088250896170c46e8b028b870c9418e80bf06422fa46398c7920c22ea2225d41104a60d5c249847f161a4f6464a435788ee0a5c14a81a102da47441798356881337846d081eb1b4d02ae14a829705da0d5c12980aa85571be41ed4087937e069404341298e020f6a086c6f7052e0a5417588c4810f021c14a81c30032021c2f88295055616d414b86a72032588c003810d2b3a40b2043c129010e006414b84090bda2322204c019052e0a542db81f785da0d4a094c2ab003216dc2d9829502521b8c2f6867f19a2078c2e193ab252209f20f6ca2903ed04a609480190b6e07b41a9c923209907b60f6870125c61c0400c85f30bce0a541278363145212b4972808883db00642f38087052e1f0c0e9c9670e05021e00c85bb0b6a16cc14b82950b1e011c04381ed06a610240d48cd110ea078c2bf8535118a3cc43b9836901464eaca4b803d02e638cc22585e703a611a229ac5ed065510261a981ed135a49421a9c1ed010e0aac00c85f106a61bac204883904a60d5a299cf811bb2090c76d4409803217ac2f880470b7616cc14a9353057a00fc94891af08110d4e0f68f3a810f07b4043410d846e04320f6c297052a06a41754087895212c438086ff0df2011c00c8297052a09fc04387210bea0d4c12783db014e28a40d4869903a607b43968d670cf62292043c4a909621bfc37686f9008e0aac00c85b70b660a543b1858f0b661024127853524a2071c43e88910072021c044853302bd14d61ee82bd0bf110260558cd128aa278a155c251025226b415543538bea2312155c019055617ac46242ab852a23140e180aa8257062492a4129852e0a5417640a180ba505200cc295038a02843808019135e0f6a050c019135e19c409481b904aa0944129824f06a61bf42048457112a0aac90e877b108214d411b845b000e02846bc812b11ea1164309959d0226054c1d8903b12c514d609482550812115c1558297052a55ec176907088af06e411a893e881319c40d482970f860d4a1dcc1591c650d4e4d7801907b60aae14a81c4825300644d78295038a5042086c3530ea100664d78671052a521c4d886eb0e021bf40d489bf0b26068400c926f19a2) (q (ReplayFast.packedGroup 6 0xd3c0e741d188b61eda0e7c137127107066f28ddb04923d544c680dd1b0506f600c87c88217161438b900b031a4f8c815800b081e46dca45864105ce0c2c82b8fdb0fea483435c85d30bce0ca408581db1de6073c72e83c3041a06f40e084ed1df6099c74b41cf87861864367826d04ce38bc6fc8e631d3a00c40f580530bfe473c0e7410b8e2e402c2c2818d20564f8c005948b0c8246dc173920d0d72179c194830b1fb61fd482b82ff008e1c1c359826d04ce3d645d58371035a056436c817b11d6074408583c916ae2abc0f08b5283b709fc32091b72916183c0c482e703b606ac0d18335051203ac141822d01da2adc591828706ea1dd42158403161e1fd2143c1ab01d60b8c091814083b709fc32091b70c1e522c17381890302076c1b182e10f023f6c54e87f5064e03ac1438932864f09fc320860f03b60d8c0c0948b236e0b9c17087811fb61fd40c48a9d050a2532170c28504fe19048db860f29160b9c0ed8363051203ac07682e115d5076e13f8641236e522c307809905ce06140c0822b034a06a45a3837d0512065419b8285045a2bac6228087023a14a43a481db02820cb4a108269060e09ac65a8fdb05e630c43fa845508a60c9a0edcaeb046a128cb1a802125f630c481c8c1b0a62076c2a2859b0e26185a1bec27f0c1e06040c281a90c8246dca45818905ce1e0482b949305120a140ca8c452aee30e21b1c28904590b9e04c8895220e0132116c283045a2d1c5ba81ab034620dc075422d84fe183c8db93ab145205ec14280e30fea0d8c1ca804105ce4544819822d04c609940499099188a309c9ec8aea85cf09fc30791b7275628a40bd828506c60e54320948b01320df431a863b0056013444a840d0d02115c25282e7236e522c307804d0cc602640498b510f590df61428283168e2dd40d58b5c86c712ec80881a900de065219bc285059b311c0d182cd12522c92179cf7f048e3a02170c1a50bad0a5e09885d08473572c9cb41c5842e202a086c2d103fa1a9a04ec09d012a24ea063c00b09a2250c086829705de1cf425f8115021e02e4063834d09a64f046f381850c1d031e0ea834d0ebe164cae186b3018e0712086c94304060874107821b00320a5c268800b0e7a55ec82582ef09a604540879223069a02e40c29411035a268412a92151f961eac11c87450b520432155c5ed08b6164c911920f068e25ea139c05500b209cc32f827a852f1cf48258e9a852b006414d422b836a06e48db41eda43615aa0e2c5dd013a09d20aec1ff19a502ae7888c3109363052043c58522b1006614a800d280e003414a81c302ba094412a8295001a588cace81c50032021c2f587b30e0202aa0e2c295001a05740e287010dfe071c12793c706c507160f6815d052a00340d482550b1208cc15584e1038907b60ae8295001a07b402382bd0456588c13ec57f271108ae0ae800d052a16220f6c15d052e08ac0f681ac847345441ff911f05c108ae14b81ad001a00642f585b5010e0574127825304aa0a540e3840b2002525c11b92c9112107b609b84c882bb057414a800d03863ba20dfcbaf147e01b4540415d801a0a540e18295001a057438088db038e11240e28899278e4064b11822b0b6e14cc0048f0d082e0abc373415d801a0a5403880872c460cfc0a7d59d1ca9043606391ae817305b43174071868e55ca00fc03f2521003600686f7021a0a5c14a801f05da231200fc00d00e20a5c00f834d0f85007e05c810d001a1bdc3808779052a1bac0f6827d05e606240c28181052e4ffc439807104ae08e437e881f0792025400f81a10016090436087c3125a1e54ad6875f1c6605740a785dd076a114422c88a7037e1fc42e985af28fe18a212bc37d061907b605c818501720cdc9a9801f052e01c4086800d0e021bdc12c82570ed21de40f68e332b2a406c1bec92b1ca90cde00f80b9021a003437b800b04b2077437580b301621054010849129ea0b5c46241ed81b2056444b400d83da003437c86e30de602e419b840f08823df47758d771d0a3e147b58f75004e13b219bc413066e07b400f812f001a1be4379807101720a549a9844f17460e8c1be444f8d12407cabd93a3055e402c167909688270cdc0f6801f001a1be437186f3021a01c405c82950b76174c33f85ed0bde33447be93a306fa0b5c1688095092224d46bb8f850a7e3ada1bec3ef06fa3d244108408866f07b414b8295066d00360f68297052a003419bc0190b6e17b40fb400d803e054c0f6801f025e0cdc05c8035001638cc2f695950e2e104c6689353082a003480d44138bda110c220948d0e710cde0ac801e85af0b3c168827c83db4b8c086c253021a07b437e86ff136d08e66598aaa83db07b408680b9049e095411c870307ba0d8a11cc07101720264155810d01720264127825304aa06e400f8297052a006404385b5292e0cdc27e85110a1a53cc24882ed02c107b600f80b904aa1bdc4ca8087025e1bcc086824f04a607b49d5869d037202e404c801f04aa094c127810d0de61bdc4ca8087025e07b466884910df201c414a83a307de235c2f68935047222842044239837a113a0f6d02302e602640dc867f0166173c03287610f1e184c185850720b9043605c824f04a2095400f829503da043437990230cfe05cc4d785cf02b221ba086c01f0172043474d81590471) (ReplayFast.packedGroup 6 0xc0c14a853f05ae3ac2042c0e31edd001670680911df2001406b8d70800b024416c868d05a6001402c8035236e026467f8d01016a10e4215827b03020b8a002c2d303b60b6401a8091236e1a34158870502160014042410b895a28a2002c22b006a10548db809900421244a7a8005021602d2169c0911df2383406d8f6e83b702440ed8ef8849b3ac41698f3481230c0c048836b1ae102460338303052a024410e8f34812339fc70682d91ae20c0c06c8295049a061471d809105af080c79a40919cfe3b5c0f28e0d0d1a3ac411487d310060acc205880d1e4a3e0404882d7115909360f281851c7606240c08f6f04fe029c67f8d01045e0f74173824d1eca204c127885b1d621f4c15988031e4a3cd441f830b043a15ac7bb899b07ee108c01442d99c1a375416c860f077f0c0c1b5c3271e690c2614a830386e63e0a16cc0d11ae10b462f385c8859f082475842b18df63e0a0aec03902ba07fc2d981c8855709947584273a9a2011c9b2426b8e6e3dca05dcbb90176328200ac5ed278206149e1948514321964344826b055609cc18b8ffb002a0c1418b956b0e2a40b200ad3c1030a09ac139942f002a0dac8a4427385564f040c293c30cb217b43448a19290a055c2c2827285574f040c293c30cb2488c2f6868904d61354269942f0dea00547fd844684e719642f6920f08aa397c22c426ba78206149e1942f1432055c32c85ed0d12161491180470e761f0c38a82aa83ef130c47681b90cb20f420f6d3e11dfd074e44f840909322d6a015c9591be9002600c8005801a0624004800d0056074c8db948b0c8200143e181730132104c82b86b308ae48542db85f90c7207da0e9d1b7001a03e6320948b05cd00160068019236e1904a45800520a60b9a002c00d003246dc04c8641291608ac0e980f9000a181401a8a290b0a07b4139841505f507b600c91b7001a28a401a80990c82522c115802b001205cc11a8fdb0e1209b43c68185077206b20e9c00d003246dc04c8641291609ac38482e702e60c1c17f8fdb1c4a06fe01e80b4800b003400c91b70c82522c07c800505cd03e600681851c4900160068185003219040b991b706160034a4580f91c660014095870904da26da002c553061605cc04c8005016607b42a192af0d6a11944e7827a81f300648db830b001a1904a45804c80570034004802b037e11dc0c28e3303a600ac0df8477255e03e20e9c295043a074a0dfc0190fea12a407cc57f0056003402393530b1e46dc32080992756028c01e8e251c660ac429286050ad605cc07c402b8afe00ac0df8047001a00246148019236e0ffc9d5872f0b4e4e9c0b241bf80121ee42cb81a5008e00340158b99035210440df81430ee219ec0c29007125e30ea0dfcaed0cf6061480382d915cd00ae3dc804707962454142867b00323be2004c0090c1e0dcc1ed4009830a436c00493ab00321614320948b01323894015949705f61714805402b9c66389400c90db00124eac1818641291616140dc802b26860c2c184823524aa415c0d3870909be1a3404982cf077e29340bd81bf14f2168440b42cf85463eda004c0190c82522c86d8303005600f47128e3301320024158803d00820014059818903020b9c26f830b012601340f686b5255e119413d82d128ed00ae86d830300321904a4580990e0a1c3420686af07ba17e4015804c85630b3c17f82b10b8a08da29ac66300990036006860e8a6700d404a88ce89f32dbc39e44e182b20bd222fc59502da117a206c42b0819117e22f819e89a322547f68625089a0264a8044c982b20bba23dcef516023bea238c4fd25d911a604c8181009a3f6c8b64455846e560444a906c886f011c9a9442d8bda1f920e0c1c11dfd0df62c9856a866706e423d432b842a46b217dc8950f0d0b8e182878685c3026492a86e908261f12116c0950bb9088e11186d320e9088e7b686d11de907e66e98eb91ded053e08b9375002b045c2a381f91fda5614a03939f03ca44240a79069002a105c043401586e600544908956829f045c9cf80092b0a0abc1568333029e4e7c01c940705c247a20fcd3c10e2e4e947f682fa822f0dcc08b81f92786183c32c85ed241a17220fcc11727c6061408b837302160dcc32081890302522c43382e70616415c2b58235030a069c0d181ab06e20dac08b8717145205ec0fc85e70b92180c304822304f629d43fa82e320fa0cac036853904590b8e7ff811683f3045c0d583730c8206240c0948b10ce0b9c1859057145205ec0c281a703460dc4a9881f905c60cae40b87b1020a1fda08bc86706fa151c08b830b220e1c7497a86aa822f045c07a83711c65045e1be8417085a151c2c281a706e60dc40d1832b143252140c68a9d086e4ef48e38117019e00dc1b7442d86fa151c2c284bf10ce105c21690e709f2114c1b983711289114e811830b20b910b620b86590a8e160425f8373088210b421994850ad60c2c38e85e90e31113e0dd82a10946243a20bc5690aba158c2ab8309241d0ffe1ff8f8086fb0dc41be44138f02441a07cc0f9292d102e15c8e7e87ff3a0c1238efc86fb0dcc195860e86c7305c0848a6485530aa461243378aa61614638432da2e6435a193c21b05290b8e83e873c85c31bbc9b2429b82e6161435c42878dfa087414d422da4e62a2c0828a22841b003c0088c8e839f))) (q (ReplayFast.packedGroup 6 0x65484f879685b30b6439486d316d10b66245849d05c50b5e16b82d9275e0a244c880ed05c71cc464a42d98e523e4c3688f9885af4d647a342d38356034c3db842b080613f428693210c3203ac9ac87f31e8d0a1e4af825f817a05cc12f81c106e238aa12fc5472b0a021c9cf425b848e000a05ec02306e60dc412d80bd26ea40a42da9497029f0a1c00140bd84b63fb41b8837304be151c0a7939f2b0a001c58f84270dea02f483483fc84bf097c001425b86e20dcc08b825b01f3183c07c91b6859f000c714823d1c590ac610081c6855b000c8228dd08557374c1248ef684bf097c0e585b51c56525c143c3df1dc9097e01f8e2a84b7565400a82b484af3bfc9128dda83e705e41a2831283d7101cad041d383521f1a0dfd3c3087646da0aac171224505462ed81eb20a90446a178e8d204607b40df811120a634340a8854714524eac55a803d03e617b471282ff06160554370827b14ea34240264155a85e3a349d580411eea0fbc2a581d3079605520f9ce8d0cb2054434441ed9d1a19640a8853a837f3a34132942f02a228a40f641119d1a50bc0a881bf0de20444514822682230544a178e8d0cb204440ea86890b6e4d4c15641bf82a250bc74680990cb204440df93ed03e6099c385820b05a238ca0f9d42f1d1a054446b8a2916710546a178e8d204610c4686844302a219fc33e81b9087607ca0a8d42f1d1a34346848151049b105c22941f3a7da05cc2cc4151a80e04469d18015251103fe22c87c2800b006430791b7013200142c980090c82104c08880ff068e18ca07fc6b30132104c90a80190b2609ec72487b709fa1444ac88cd101fe11a48ef870682231acc00c91b70c1e02642098641001209a43db88710e0e1acc04c841304d2392413280190b261cec2da811102e63f6c53a80d2800b164c00686b3003208ac8db8099000a099413486410826054429a81d082a319048db809904561c1c0a8822683a318e427881d0800b00648db86b303ca00143ca86c1000607cc19e835104c6093412d8efb1c1e095c37d80db1ee1096e12d8df5048e37aa12dc1e50d82090c74b80db1d5a1bec12bc227129e0892126cf851c263adc121c05312b907ce00c822b0d6607cc1ad87b283e71acc00c800d236e08ac00287bb03e6154c2b285670cc61edc968845b0eb218e4383842b0146538c0c281ad234613e42fc41f38d66006400691b703b7026420980d38b2610643db4085892253d2025cda504863a4a002c00500321ee442440058afe4c0c0d481a51ff206ac02380030cf630845718c132072299a001c24d010a3be412b8e0d01ae35c40028f7f04b6012c7bb81db1f061ba40f9828305120a145a381ff1d62283c404887f01a612ec61383bb000616b2069c25b010a3be412b8e0d01ae35c40f980051efe09340ed8f830dd22d1c0ff8eb105120a0c0258f7701a6375420784351eca176400083bb1cb21f1a12dc0851df2095c70680d31baa035c6b8803503b63e0c12681f3000a3dfc67f8d01236e026405a858503020b8212bc0051efe09b40028f7f03b609347c186e91f7e119c05b81f3010a3be467f8d010e3e0a2414280eb18621a3c575890b02da06547ed845d0f46311a0edc1db049b00147bf80851df23dbc06d8e0d01c635c402a8f3513da042e13691b6810b0c0c0028f7f049a02146ea80d11ae2095c108810a84af00144bb8f7e849b098470640859e6a021410e8294810b075c73f80051efe095404293530302061471d825f05723e041598f2520c6406c3aa8256810b0dac6b880851d6200147bf840f04c238344cd80d9086a3dba0fec1a90329075e10782948217138479a40cb82de0082042c00504b63dfa002c0851df2032c7b780050d1a038406d80e3050a075c6ea8e0d1ae2025400f80552902042c38383a9035206944ba927a8197001412680cb1d6207f479a40cb819635c40428ef901ba375406b8e0d000a007c04e840f27ea266a126c0cb1ae2021477c80dd1baa070c00241f39f060dc479a41e78bb20002085c039012a007c085965703465122085c1a724f5032e00280cb042a3cd2065d3c7000902160028309041e3cd2002ce7f000a0214065810b1ae201540f389a70c1d079e0f28cff1a020e247bb81eb0499042e0f981e9021505462998035030a28a40c0818905ce04ac185817529ea512424f82fc819700140a8860f236e021473f8cff1a02061471d82b31e4a032c14380cd03ce0b9a143c60f236e33fc680945508ca0836026830b05cd032e065820d03cf0c2c23441db88ee543a0a8cf351cfe0efc6b8800504b23ac4a318803010a094ca08809d101221fc40387d91dae19443008f831eca0de441f804f004e06bc1b982871eee176c4cd83c7005215d443c80750c561d1c8cd409d886a02460209290810b02146b88f3501220c0c1934091800a02146b88f350c1e054416780051ede02146b88f350d1a024477c860f0d9a46dc0ed8e7f1eee176c1158533006a027402a8cff1a02056493d83bb016a105420796570b0a0bec00094491eca06140ba830b20ad076e110815182b220aa048ce7f01223be48db81e7055502460f28e7f02a23ddc0f5809082a34d2471d8cff1a02094ca08803502a23e0c37e906f08163e02085cef9012309647584085810a3be40488f35043a0c22048c0851df239fc7b78f770bb6) (q (ReplayFast.packedGroup 6 0xc8c3e4914517ca0c741a68f5e87ef0c74457411f993202dc19183b5035a047c1858f1717f90f968c08f56876b06b4244929b06150ea60008323076a0ea41e587950352069414288f107bf348c19143b586460ed41e581a5035231ac57d8a7f064a0efe08e8d44876b0c8c3ca81e087130f2c0fe436b80322122197c32321062f92191c001064606b41b58c1f065e068453285232b36221c4408c0f18390dae0008c1d00020cbc19181ad22c2048c5e5917117150d8e98280a72b390cbe0008ae1064606b40828c1c864700041918c13034a2b840d48a6502863072191c001034a2b84191832f183a1af4851850d05d22f2c9f38001035229940d28ae1023a0c8c201832f0942490c05b86bd214614341748bcb02d206443fc9105183a0ed429489932a5a1164adb95c506c6462a197c001008e0c8c19787c10c4d0cbe3468001183e0c8c2508047183a1f0446885a1182d0c8e0008323183e307402380ab0616069457081a914ca306c2bf86732aee1cc4a868c17065e000c177852b17960d0c6f3432f93ca4dc43c5432380020694570830b008e02ac60d86930a9a0cbc43188e124d6307217ec00106e20a041c487c3064606b40d083450032033435a836b2c32426423a858705fa13fc2a993f301790e261df837107110efe0008371035a0a0489d850d2c7e12345784323864607841d4d16303590dc608281ac864707840d6810515f907860d68c6f0646078457d4323835a068453f829d96fe3d5a0d6c001053a0dc40d6429d80020a745f08323031e319c60c838982e60dd608d828086db00048a294710f910c8e000818f18ce30641918ba125360a02191c00118d230641918c6906e20db4633437186e2068457b43718002319c60c829d17c20dd43c095ad050a3f0c5d08c5f14361cbc8ed429d80020a7457b8c19063a0dc214ec00118320a745d0829f18cd0a760008c19071231a40c78c6725360a721c4c0011832450c633437598d20c941b8d52b18cd0cee00088f71ee90c7e57d828185020c7c19d8af500021cbc57b916315fa57647d28885157e42a4af9907915a10cee18f828115ee458c57e8593061612fc2c1833b06320dc4a9981130a5e1c847d28abf0ebe43c4645437180020a0418f81ac86b74584568433b95ee43347a0431f85020a740d0835b14f631a43b8836d06320c7c1918be117420cec06180c906e255dc62f4371826e26f40b684eb2c6a18bc043856d18990db66448a7a86b70a740d09163138e272c1ad8a8086d71cbc8d4957715010bf68b18c62853b0684000816d05020a741b58c9906e20db42aa82fd06e6458453d83e905ea1e4c6af437380021f24011429780820a5a1b8c73106da1dbc3c0909117c10db6000907722b649f21b5c795174229144aa895306b73d5c44290a92c9e0cc214ec0010582048c14f8be111fe0bbc3988f3b1e721f249f1938500090a06140835b034a0c2c57a836b15fa1cbc0d488231b262afc14e93cb15a10a762bb834326f6042414e881886d70f2c2d0869315f10a06140835b83520694510433d87961f02140c0010a5214ac1858281067a1f0446881a5096a2bf457c926b0d26237c9ee840121e90cf60d283cb15f90a0619e87810b1e05cc492835b01fa0a021adc27d292610bc34c433d834a2b440d2830b067a401c390852b0a5215ec6b28abf260e2be4245828d05222ff4a869511155e45fc4178831043a13bc42e90a9229a56a48f8878a867b069407e829f0e622afc3af8b3b1f7220cc18c8bfd22ee2be219ac67b00050c2e1858c57066a069457943358002305462d830b18ae06a453b857f0b1e26e484183fb17ba312c0b9804718b2041c3398c55000614ac6c3430b8002316c2908b4b18290c260b6859524fa11ac64c43038a0a19041298d1285ff025c04c867904810bae2d48d7685531bbc37882a885c73bd46a883c51de50b6600087810f8602f216bc60f292e46da169ce3f05723e1a15ac5850319022e0458efe85533dac6bb83c51ee90a4e00081ac850f05b4391425f882a228a12dc17307c9077600082a909261e6a0e1c00105d506ae8db871f007e06149df94ee834f00043e180228347047489041178016003c00393bd083502f608880e8802b58443f24001800202f408b837106e6005205ecf3b000202f2092c67f0e760ad205ec0bd02e60db4746942f1a1234340c280e90a8e114c94440ed84b63a12019c03309d902ee6848d0d0ad50056aca82b5030a00543074001850e00040e140938852225438f400180020cd405e400180020a4c12f83750126061445c4001817a0a1c815837100020c3415e8f39030a22e40d181ab05b1000614381851172062481593752052174c2db93f51fda0b4c01f837106e606d416b86c1017600049d5814e80030a843608189034605cc0d581e5081e02c42e082d90042340c09281dd23d214cc75a800101b63bb2000ce211c320f0c00040bb834e068c0d58371177e0b6405d80ed05c6427c5178dfb11810b8e58c9163163503b61718b14817703b417189270176328a171c2e317be37ec55142e3a11e2f0a16cd3af01da421a092c1250c0a34142348f7285af06ac3df82d3850e00fc053837106e6164c0d587bb0f02395415e809926ca05cca5e81a3034e06149c293f520521e84169868d0f4e1af4227921702560b5c16c80eb26b2) (ReplayFast.packedGroup 6 0x308227dc00115c513e60008c2889e700045c644f180023092276c001186513960008c2c89c3000461844dd800230d226ac00114d1134e0008b40897700045e744b580022b92254c001171d127e0008c2e8923000461e446b80022f42234c0011721119e0008c3688cb000461d446180021f2222ec001155911560008b4288a700045a4444f8002299a21bc00114e1108e0008a6c88330004519441780022f5a206c00112d9102e0008968881300045bc440780022f321fec00114a50fde0008bd285eb000417a43df80021f021dfc0010f8d0ed60008aec87530004574437580022baa1b8c00115790d760008ae686b70004567435780022bba1a6c001143d0cf60008c48867700045cb433580023112177c00118810b660008c38854b0004621427380022f62100c00117a907260008b92818f006406384a901fe3322063c5eb01fe00641b4871f007e031c31e81c8818f0da435a8019036a09cc13b8201018d09ce02380ff00320da400f871e81ff12a407f86ef0bca011c344925709f6434207fc0ff00324d8a07fc6f704e60b641398047095203fc85686f7288e018c32c93c3204e2cda139c0ff215a12a41e6830a83bf1cf415241d980020bba07fc1df03b21b7c01a804701fe4a448bd41d983be07642dd84370a66429407f41df83be1bdc2d1827306d20172139c1570952011c2c785f1007209cc344894124ae256c81a41df8952011c0ef833510ee1c2c3298688866b1ad4254833483bf12a42f881df066b26641ab870a83bf17c40ef42d986d24f0a0efc6e30221076625488d1008e4d4407fc047035248ea004c0090aae158c2ae8569003203fc2208fed278605cc90741259fda183a07fc0191fda00240b980f880133fb40008009066a0cec37b81570dbe19f42f78125008e077c02e80ff05b21f0c0ec87a522190cee19a8fed0032044219acfed00120032092c0010012071c0928433052a183a092c009038e049400c81dfa90a183c50c9042824b006400481c711ea17bc023833500024f0c119801702ae23d42b0855b0aaa40d402381110dbe1f0c07f877d0f4a44340ef864f00021aac832812483db1bbc0f6433585b23f6218fc0010f8500267f680090882006402391b701320b648834009800211042178435008210fc4b0831f0a02131425f83230c8209040dc809900120a5401092df00f64f7a191c4bf0cf2409218fc441085e10fc2b58fed0032522a18dc0190d0d0c2e59b82fd87de018a140c0010f92330c0e09365285d0206040806283c309949e141ada79a018a0b1c0010679047e201811ba5d6018a08ac8210dea2cda063d4f71d7e18242f583d080c70c8c03181a5035a0a74031816d02c6047c063832302360a0453f4063823e2bec08f8323018e018c18f8ff9035a04541ad4163823e04540d481ad03422b4457d852102c62bd478f953282c706a40d6811f03422bec2908115158a2b42031c0c700c60c8c08f8af902da0dd4635411f80c6047c0b181ad020a31aa0b1c11f00c60c8c08a8be30352420c0ca411f8646058c08f899f0359058e08f81ad022a04145f2411f808e165c08a84dd008e165c0c783230352420c0b140c783c2047c06381ac83c30ea4191811f035a06a4540811521062f9a08fc3a9023e0c8c08a8be721062a043bb84e5117e1c84a998c62823f0ea457e8c6f03422a0408a8be706464c64140929b174d045608f8323022a0bf40f08115023e1e04191817305fa06b4142848d18a216144b2830b23023d0216fc6870669047e0318c6b05be0c8c08f828085bf018c1d48c6d02e6047c08d8af8823f0dc408ac00100c60ea408a8c6d0f0206a40d281730afe06546358af9023e0c2c0a18c4f153a140c174411f8646045403181a9032a069457c8285017e047c3fe8fbc823f04540318323075231b40d28af9017e31ac3c083210282118490a41158002011c1d490fb0229031e1d482de80c70cec03183df15f5018e00080c70d8206942798323034a06b40318be50a423802031c11f00c606940d640638646018c18d834c823f0c8c031831b023e06b41a6c5731bed047e191833b00c60c6c0d48a2115f60b2c7d04063823e018c19d81a5157d0cee0c780c706460a4419d834d024e0c841ae81ad0352457c0b1882f2a32404c68b8a552c423614185435d86461a8c1a6c33b00c629140d481ad020a2e9219dc00106460a4406380630d820cec0d6849d1f5a0fdc44488b10d462dec1a3916505c90cee08e83231a8a0c8c148833b0a52047403186c10642254c3398107230e000c5cf80fd20d22e1219dc32300c62e94197c321077d031e19183a9018e06b40d48a81065e018c5d3832105220d741658c6e865f0ea406381ad05bf069457e406380c6047e0d680c791de0c8a031c32300c60ea40638be702e61b040d481a515022bf408e811f1a8a19cc18c8003212e488c34195c51212318a08fc00100c60ea408ac1a515fa06a45408c53028631ba063c0630752031c08a8afc818f0c8c03183a92106267c06341158002018c36081a503420ed486984b90675031e0d681a91501018e1918d2300c618fc08f8afa80c70d340d48a7f065e00041a681a914fe04744e1857f0ebe164c3c0951502e60d0c18882a31212318425f852b170a24940be811509d6128c28983b700c6183489f82df018e1aea1a6c0010d82))))) (q (q (q (ReplayFast.packedGroup 6 0x2b637d83de8123397471682b305723b8c81883fe805f05ec74b804f04e2000c72e85df01ba023c8db83dd1de602641dd8091016a00f41ca8e2d005e02b433a89bb1dee073672e82b907fe0acc2f3900d1dc502b6013838702ca21143ed898e8123037404791b70132522c32084ad085612ac1168efe811f0374056823b030a0734001818903023e5c11c8641291605ec8db80f901c609b47168e5d0bea3bec132864b04e23a5c047847f058a3bcc15c8091071e415c1ff87830e8108e611c80dc848b15642a4423b839a0eec06e80ad00063bd46b687f5050608f4769826d1ee20994756961b101221fc26c8f311ca63db20e6c0dd00c607343fa82399fda4fd418541cd800608ec11e82830472037405680e3090a32e465d817b0366352c1368d7304ca09a43258d431ad246c445487cf039a0b0c6af8d5d1ca60834217830a847708e405680dd1dea0b8c6a88499012201bc0048195035203aa11cc28909363bd2116c0ff009907d69fa80dc83e317bc3f240dd845a022c0f880dd07c208e42d4837281bb0f8417885a907b21c7c13280dd08c107c61f0823b03e207042d4828083e30f6411d871f045a022c13280dd83ea000c11683e10df603740f882aa84771a1c11683e10dea022a116c3e11aa2347411682450476000c69c8d4b29a24d9411cc4330de21bd411c412b82560c5a147c02305c20b941df41b3800605ec11e82bd1a9504ae142830b051e04ac6b58047018e12c40d28cd100c6515469586990366168c1c280bf09c904ae185828f197232ec6bb86f5000605ec11e803f1a9602640c0812b08260c7a147c2830616035c01180050dea000c123823d07ae0a3c00f8265236d0a3e2568265051e018a1ebce071c1600ac6f583c7057a0f562568062862f008c23085a906150ade77f8d77017a035c00f8e12847312b4410806282171e8c1df406b8d8635cc75993fd1ecd001608586f500d600142cd406b821616a4035422f9aa217cc77b406b82161ba406e82b7086a12b403185db0bae10ac21c86f50d8208bc0358cb91976352c10681810472166a035c0030c9601ac124868a851f3b541e38ed0845f03740858435095a018c2eb86e90bb61bd400187010d8208bc14781e2856f037408586f500061ba438086c1057a0adc1dd81e3062e0ef674b823d1d250c5e18b8ef71df617548d34317847a0a3c76c42b780c6409c25985d70bb61144325808f03c50a3e027895d04931e5418f40dd82161bd438080030492018c11687010dea000c15583c7051e03740928dce851f0494779424980060aac2ea86c1077607d42ff862911362004446822d9aa2092468e41f59a863a5c06e8da48217006418580ad07c2010404a810b26ea06d42fb870703ea409c95f852d07e6463c28783b302de043c07d85cd0e2e331a0fac0090615078e6a8823d1a95042e00c80ad07c2089c009810b0e0d056e6a18d731ada0f546954115883214fc22a82b723ed01e60c28013052a16b4a448e5d1c5a01e42f3808880f30a5400994890b5a03e47168e5d045601e4044c2b907fd01e6402807907bd004e0c0818500261bbc2f2854b10b21bbc14a84bf19ba0e8c14791bd0779004e14a903f0026163c2c88ccd19be33f40fa85ad050a1bd429f84d3091233ea009c0130112118207fc413077d0226009818903020a540d285a70b52022408a80ad08e242b41eb822c811306a48df808907660f5c07f9521088240da009c2950dbe056c00981a9008e46fc514947482b71bd414a85e90c0602b2009c185207e002c0098a4d079a0224aca8e331d360c5a009c18903021bd400983d7206a061481f815b02b20534aca8e330bda078c22d91b887af140425f83a307d5078e2f68189030240d40f185c90aca0ec47ef831e82b7004c01a86f5030220ac8df92c905260ecc02b872307d611044fc860d07ad004e01a86df0dea060427b815b105646fc964808905263fcc0098723063e1e940f1460d8f520c7a301c0950882010405a411580c60f3408a830b0876241a2fcc6ef0bca534a2fac5f50da61b1477d45f58bea3bd222dc45b063d17d63638f708be70f1c77945e9822a0bf22eecf2f1e620f0c79942a99dea3bdc1e18ef2822b0aa408a45db9ae63d9c1e38f788baf350c75583c71d5d01ee03d80628ba705b42ca878127de2494331854d09fa260422d45d1875e018a2e3c2f51dc917161df8022857f14a407e81851fca2cec8c387eb11a609fc40a878b0c420afa2e1c53100c5170695980628a8309b413093c286d3203c7a140e198fe0da406a80e11bf90da62a08e1e81ff14c41f540c786d2031c07f8019236d074e00c870704da1c7a000c00103a516ee0008726864f000419341d78002075a264c00109910b8600082e0837b00040de428f80020a3a055c001015506ce00081b2856f000415b444b8002112a2dbc001276d118e00084628b67000448245af800223aa172c00105c916b60008b4688230004208451d800214722d1c00124c904ee000813a8b4300043da459b800227c22c4c001126d161e00092ac8b030004564457b800232f22aec0012a51155e00095ac828700040a145538002567a2a6c0012275152e00094668a8f0004a3e42ed80020bb22a2c0011351150e000899c8a7f00045a2453b8002269214ac001052914e60008c2a8a6b000459f45258002) (ReplayFast.packedGroup 6 0x366c14a8dd3011a37642f680ad016e2d9c20795890d0a014432b80e2811b07946e082031b4a514c4018809107e21fc014873302a1014e016804b003e5044029877b04a6026a029c04b005a007c029941101a2094c420405380a60004025800301aa0274016801f011a008c06083bb1b365044001829503ca081c12a82531b4a023c42080ff0672518a060c09d011a012ca088001003e064c12a8253066d0236025815b2821014e0259411003e014c0958001009600b40019411013a023400f4053809600b4000800301aa5044029801e811b008c127808c80a7093c029409d8096007c04e8129018103566e7824b1cf10306025809d003e000418586fd07b50276000801f0df21bcc185404b803e012c14a820f1b81012e00f802d00964d3c000801f052a083c7508f33015e1daa046c08d052a095412980531bae362c6e98da50d8603fa029c25300a603449fe8dec811b373c035c0d104a6381a029c0d104a6382a025c01f03f60a52016c02d11f6007c017c295041e357a016c01f005a0a5410e8d5e805b007c14a81e5000235ac6b785d90096007c68e82531a56023401680af049e350c0178803107e0e1c1c583bb1aee007c000830b0df235bc0f2824f1a8600bc40387dd04a634ac02981b11ad60de440187cd0b5212e422880c1031e4d9411485bb020634ca025cd1d0002007c001824f1a8635dc025830b1ade02740f2825504a601ac6b98d2b048616a4124409d852a007a025c01f04964d3c69c402f84a6514c6954001803e00bc00080d5009623cc129809d05d60102025c0d50002007c017810102f6012c0868dd082f7040406a800102b7007c095c253013a0104086c5a91bb5040606f80d102020354000801f04a601042d48e128203037c01780d50002236c06cc5a900450356000802f01aa0e5a025c003052a50440fd804b042611dc04d80df04c2374c6eb8fb51759035600f80190002007c14a802f0006008c127825504a6035406c80d11bae369407f86c31ba6084c10e925081ff07941218795077d0366000802f1fda210206ac001005e000c68e824b1fda34e204ec09b1a3a0354695409b81b2037c6c540419ada02b47044001805e007c020809b003210fc21784351fda027403180ff0202008c0c0810d04aa0944129845f01a6000414941018016163c0808099049e094c032804c81ff02740318fed003e026c00c8435085e0a540f2802f000615842ad80ff020209541278253041a1d940c281a90e9e018c24d879900de056a080c8970ef201bc24d81fc81ff02740318fed013610d400f8019005e008c07f87790936126407540ff813203fa04ec10101390436120837d0b8904067f6809b085e10fc00f8041052a00bc2c7810105fe01342628241060606e401041018136007c00c8023071e0a5400581010c6a11641ef41018b4e040204dcfed013504062d483df20b6116204dc041016a026c94893ab003e00bc44b876901b21de400c81010b5212dc0f78c70820301049d5802f25c503c60018fb504aa1de4367881e811f375c1258e8081130d0ca8a82552ae500be080808f011200bc2f7868708660e341cc81cb01e1040604481f0811f022401785ef011e40941cd84330fca03c6031801f285623ec1e4938112e2190c92940ed9d2608fc6d2408f8112023c219868681c731c406ec5a9282902b606c80d11ba102760448372811f17bc0448027087a02443f2808e812315842ad85692185023e0448027004600bc00f80910a8e023a048c39102e205bc0b9906906fe343c2308531052a353469e821d0e7e3452047cfed136a410a044c019003d00be22080278636007e00f80dd005e0e8c25f83cd0882010434383330112009c32386ef0c7a522405e402781ba007c0178441004d02262f786690a0e0ecc20a8910807b0fc4031402f805e0c2c00f85e5007a007c06e8091011e337c66e80888123007c06e8cb919760222047c0e319f633e4044c18110b100f600f86ef1dfe3dd40718d76805f007c06e843b004e03743de801e804f1bd415b401f81ba023c013803f011200f40178847012202741178063003e02b415e818905ce060425684ab04c60a3a00fc09101ba009c0178847013a08bc031808f003e12ac2d78022815b00ac06e8185059e03740488d511d7a02747798027005e211c77b81ab0f963b94078810d1dc502767f6802681230374013802f108e023c095809d086a0f7401580d7036500f601380dd19ba0c8c01e4089804e037466f93f51fda04aa017c02f004e02240488fed1dee3a5c00181e327fa3bca048c1f5004d022600181e3004e023c06e80d70056027401ed3f5025500be06e8027011e0f7415e840f27ea0374095896e804f023c00180dd02f646dc1ee802705120a0c12380d7025637ac13682f30c960994725804f0d161e5405680ec804f0404320948b236e00bc01e8e2d004e023c72e83e3011200f430485e7012219141059594820346dc01e8e2d004e037404783dd29360732048c60901ba0b44331820c807b061406e4027800646dc06e802f04ce3bec325808f07ba3bcc1bc8e5d0bbe05ec01381af013208bc19482c70bf6136444d889d0b6220fc01483870e56103c1ff9353016a00f471682b31dc604045d5402f81ba023c8db83dd005e018c117809929161904048803d0306062c92a84131dfe)) (q (ReplayFast.packedGroup 6 0x1c84aea8202806330244198881106242a4316814112fa15dcafe851b0e5e212caeb8b8309961d9c3a587470aae00c430d86230ede21ec336878883270fdc145835f07ed05f610385d1044505060a08a5d181214a4605874917120fda0a0c14102d3068456c41419812154ca9583f681db160c0c640eb836e468200ac015028203ac0d08195053a03b20b3c24b039903b60a080eb01da08048b083348283069400a40ed802a06940d080eb032a064c00a81670113069423040498ba211ba00ac373011206bc19a8049028203b400a82010b0207f42be874d29061fe444091050346170c870884b05b100562be81a7068e06a4ab9937b009205040d381d90a3a14ac6d480151ffa167c5d540498112069c3af81690402012417484e08093022407681a9032a165c81c85b70b86069c044816904020d0c19a81a9032a15143af857d26f60a84abb82d9097e01240be84a3004206cc7fb416981da022419a81a9032a14a40b4824909c202fc7e4824b80ce0002124c1a70b2e16dc0768169066a14a425084030d7a490c23680b718fa1742123c77709cd09162bc83d281e303c4095424386d20bf2120c519083d02160b78084847f09544ca423b8a9e0912048c555012108d620782de811b08d404640938856024a0b1c163063d07ae2c281ea814b05c405241558162055211cc3930a7108c61dd84b8845f0eec29b422d87760e82114c3bb0739018e1f9806284470fac031420b87da018a103c4a700c5080e1c6806283f70e4403141f78c7a018a03fc07f00c507d631a806283e318c403141ef871e018a0f4c63700c5078e1f38062836f14b403141b38766018a0d5c3b100c500b60db802c8113069c07685930afe06a40ca811d03561e040b9962b03661d7c1a183111caa0a8c4848089194a08cc25f852b224e00040af84ea811304740b983430e620afc044875503af0a1477e41b38356069c076814106420d1c00082851e5a0c9c77841ab81da06ac0a09085064206ca0d5c0ed03560c740d38c0d035206540a18bef13060474abb873118020afc2958049246a136c35584a30e2e207412f41ab81da06a40ca81ab036754ac60641aba10603b61ba81b301d62c8c0d481950356050400080ed2a3d07367ab8523075906ce011859708c106ae0d5819506aa008a0d5c1a70ebe24c40d58063036206cc58b879105be2c120d9d577164506c609e8292835704f40d3875f1ec62c5c14983bb027a185400041a78356069c0d481950aee242493f8737023a21ac59288d320fd06be2cb85b6835706ac16681a7035206541ba81af040222dc19a41af82e6069c0d582d90a5606a40ca8375023a0b342cb83df066a16dc46887490e6244dc07e879c8357069c0d48195035606bc4fa89f3004a329a0d7c1a70a5606a40ca81b1035e058c7e9941700c640e40e641af834e06a40d78195023a06cc25780628367069c0d48195036206bc0d984a5075e32441ac868d105e331423941b3834e06a40ca81b103ae06cc0e641d793aa274c01241cd93ce27a401241b3a7ca13bc33241b1834e06bca958cb0835f14ac0d481950b2e0c941ef8cb107f60e4c7e9941700c640e464d41ab964a069c0d4819517ee2c8a0c9c5232b36221c44082cd181e0cd20c5c1530835060e2b2856701460c4a099c1332c6905ee360846082b712c403141518956018a095c223000504a62cb8589151a2b7c0a18c10821b000c77b823d1da902aea4085010cf213042378063021a0a140558cf8821b158c2b08ce119c60f0c4cb40ff912a0bec1918444803f0fbc03180ff021a007c6aa410d87860f246a940ff87de03fc031410387860f1c6b64101806e098c02c902d01ea172a07fcf051aae0f1478140ef894a018a076c0671b31038e8828d81250e04fa06cc0c70f72327206ac59708220f2c54640c1817a53440e040ad8d0e0f6a054c2d31d0902760d082f481370064ad9408fa8ea1052046c1732786062403ad1b70caa195c2de85b503ee33542b5406ba36e4f0c32a86570b7a16d40fb8cd50099014e16b80518a9a013e18f80e880970efc074402f82e60c52016c2630e6900a63f48d66804f4d94661401f9e020f1c7824001805e000400f8029005a52740eb829503f6009c0258002805f007c017802c804f00a400f8001005a5274013830a80973ccc79793fd1d4100b6016801f004606f400080d9061500b600f8029052a08740c28e3320625652013c43b004d00a6014805300a2196404e804b003e0a5412790eb045100a6028804f005200b4000801f052a01ac06880af043a080c6f688e91c150146014802d009e012c068875c809f00a401680010096007c12982590a8209748c68913052a02bc027823f01da3b444748ac1043a494a027c1e5015239144458e791cae392c1bc8651009e1804a318803101a1f3411880ef05ee0be4735805110f21c3c15740518bc2406c7414029803e01446c58259003e01446c582531b5a00046e7804b1b36178c0d78379005a222c6d2804f03d202346e983c70bfe09846eb9463158e19444018807101220fc43c87d910fe00a403a81510e8e4ea2046c01f011a0a52028c0011b9e00b400f829500a2018c1e3808d1ba5014600f829507760144046c21d1b81014600f8295005a374c028883d100222346d282031b810146029801f005a0004025809d1b9e) (q (ReplayFast.packedGroup 6 0x2df2083c0b11296045c02f80eb03160054094814316fa1fbc0a081ad020e2e020a0c0eb002a062c08b805f0522047429480fd230d04a608b81410315045e02f80eb0316009408b8129013a1d340d28047018e03bc5698ad529b601bc56b923f0e4216fa094c0b102522aea08bc0eb016200540c88abb0522017c08b80ea832300540c580eb00be14a4148819101fa41ea0c8c05f01d6062c04e8015249a06940128191032a12542458ad315aa100c2e892b6832b062c075805f013a49342e181a5123215fc0838ad7234206b480e949b10ae234c3378ad28323017c075809d016204f423b81d92a19062e05880eb170e02740c581a515b9062e07580b1170e05fc075805f01622e1c04e8025018e2fec81c80ee82ff0054197805e8163017c09e812901620a4a0bac5d1040e4cda058c025016205a69838014816302c4012412981d6017c0d2829d006103ae012841701d6017c058801502d200c4aec888708020094075817506b6326405b816d082e02c400a81690062576444787e702fe101c1b18417004a03ac058801502d200c40ba835b0926326405b95d9111e1f9c44388810816103402f812901ce419c335867700de1cc489587670e961d1c914417f8b0a0634053817f0932122425d85d12c7d05fe12580e682eb105c01280eb016200540b48141820a00c2094c417004a03ac058801502d200c4aec88850e620912075c0eb0062105c20481a506b60fec2038047002a163402f81410b8605440944141808e0054926805e81d7017c20b84090bfa03ac02f4129828206440d6846a81d74cf4075858308d503be2bf87b901dd03ae02f85292b364cf444380eb08d503be0ad85c0804b009400a80ef02520c7c1b5412981de009400a805f027a069402383cb025103be0128015082e03bc0b4c597034a011c1ad83fb080d03be20b827300be14a49a68030804b1b041ef802504e6105c02f80ef006215fc0d2835b27b2101c0968483034d03be02f841719023eb2012c6c107be017c01280ef0522045c02f813d05262b7c2bf81290fde04b60a885c081df009436083df00be1d2414888c30cba03bc08bc1a507ca00c2077c05f027a0a4c2bf85c30b5605440778ad308fa2b52012d1f318220a447d98b87022e009456e411780be05b40d280311f5a220c94d848723a100964c3898b004a017a058c0b102ea0652058c0b1022e05fc5f84117822e165c1fd812c822f1b040588175046a2b4a058c18b02ea1d7c02f8585022e246c56e86730522065405881a30d5606342b3816f03621874037849b0db605a445a41b18b0a170c0a88447039607ec01041a380be03f43988b3b2bf102c648c891b00be02c40008107191a2b5c2e181a31be213aa0cac1b100bd05fe691818a825b045c360823517e1045e02f8175027a0a4c02f811d03160a4408b806f0fde1f7c4c48bfa822f062c14885c302a206540c2817f022e002c2c284470806157c917805f023a062c0ba875f039a06cc06780011a8a295c01b83190b0e04b20e6c75f0b26082c4c28512822f062c14881950b0a164c101804503de072c00581170a0206ac22c856b03d6077c32441178b0a017c09e81170ebe164c34b41cb83de1d7c2c98139036606be3508513098616e20cac18b00be00040338bc7251634920c5c175082e0d6c0c5803107f6101c0c8819500be40e40d3c989097506562e181950347080ca4d4191882e017c07e8185032a1cc459d92210ff2234c0a882030322112429e88ca832b065402f419180be0474aac8191097602dc2e88ff4832b54fc235418b882e05d4082835a82eb1d7c360805f069e06942d080310d1a148c1d54049880601220b4d07310a2224a01dc03b0451050639784bd0e9a476491f87571176019c1e0838309020e94105405f8282017c0d48030825f011c00a405f8282017c000407d80fa01dc2c2818a81db044c076405f82d204bc02f95330226160c297923521e21d6c0ac82dd2b2a07fc4a4405f82d2165c39e805f117e1cdc3b78f870aae0c7a0b4c59702d202745c3810503422aea0b4c5970342118a0a0ca6102d200c42b9916314c6576444290a907fa05a404e8a4102820054af7914a82d3050400a8597034a011c1cf414187fa501468d412d8042128c16d41218ba211cc06bc6b50029027604e81a101ae2984091803081af059c018409d8062027406b8a1d09c62b7448c891d0661035e04e803123ca52d4530409d813a044c29795330b060b04005921101ae0484aca93f3145a106c03b812d1745035e160809d2a664844089852f1302160c9d380d70243056400040d78396565204ec031013a035c0b38a5a81af00c4326897314c1027601881a1013a145c9be897315b90276018805f834223e456b403198120fdc04e8b8300622cd40a0897f0e9a05a452e81d90a52048492d8bff0b0606540d183190e623cec79c923f226e476c230957b2422019c03780d701fa09fc35981d10dae1f440db8dff02ea3e4402f41a385960d620cac29302d302745c183f7266205a204ec031166a05048f58a5d181200c459a814103aa027456c81cf0aae1cc4abb85550efa2ffc97a9127036e48840c7c3e9002902760c78292806330241fb828b03ca00c404e87311dca0a340c9c019002900c61498169032620cc440818f18122fb41fd819500622ffa0cad5331d36) (ReplayFast.packedGroup 6 0x4e8a0c5c02907b5061e1de800282f314247ed40178b86005a0b5d0eb2c1a0bf20afd41326ca238a0adc34502f2431c391414d8e1a053405e41558aa2157c22341358bca07b434187e500d504c622481c70315049609284488217057c5d840f784fa0092079c70b002903b60f8801481c319a420d40d181da0a4a026c1f5009903160ca847b0daa1b347bc40c18dbe0382056c593014605cc182913e80d3081c00a404186920092016c8ff0049008e12d80248037056c00a4017802a1184784400d802e143c01181a50082009400d8069001a23fc5f5958d077d0036034801b030e00b40dc8185034a008c00b813701e6143c28285950c9e400c098804308c2034400640698082009401681b9002e1444287850509fe01a402180ac80d30104012802d0372005c288850f0a0a13fc03480ad84661c92034c02d0036061401b891700d2008c00b850f04aa4b040564069803600b40dc81850046005c09a81a100d1010601180cd05ee06140208257005a095417b8023002e143c282816d030e22ac0168fe1046d01a60628019122d010601180170a1e14140c38069005a06140d2851109fe030407b8701008103de12a93d0808306940208022818306e42ca860f00861c9456d847520061ba40854069805a06e40c28023002e04d428781a1019a01a406080c5122e034636f86f508e5031601b8bb1040e2b6a060c0170a1e008c01680cd00d206940c2936505760efca17406984aa3f84213402d834a00b4011801700160614062813100860174020c2bb077d00b600b813702da4a7c07b8190804700b400c8023030a069425b8069005a005c09a81a102aa066c020402d830a00b401180170a22143c28284ff02da16540ab93c300861c94060819b27861c7c2f88ebb206d0306016871f002e066c12b86f514ad00b600b819b034a06140118017026a068401680c10032030403484b71bbe387c06881551af503060608687038100b60d281bd0059055600c803701060844343877a805b05b40c38185034a008c00b81350a1e141427f81a10b2a00b401b8bb102aa183c2fc868712221bd40a04155806e068400b813501062ec40d2818503fe08647f6827b02821ba4140402d86de05ac25b86f50df6183c7f6803c804700b401140c984660092016c0170a22143c28284ff0b2a006c0c281a501920a640d180450e4a07ac0aa866100120efc3d190152c1a183cb1185f70059068e0d281850b0a069c97b81a3245d069e00d80c9053206940c280170262010c01b860f06de068e37a8460811306d41bf94108037066c00bc005006e426402a818501124d240d09571042a4f0c00d80f50412005c0d281a3039e0c7a0d1c005099202220cac47b1eda1b2c7b840898346065404441a3a132001402a81a1006e2ec4ab88017034a07dc2304195a13200140d080372ae206140ff820503c1022604481a1032a001484c80372ae2084400b818503461bd471541a3800a426401b8185273e074a0cad099000a068401b9571002e06940de822482ff094c130918d12e21b24a1540898112005a002c1a1002e06140d29099032a0f8423086fb000a079417a8366800b1bd40bf8004832b005c064c1a50379022e24d820a802f005c021818521325054129942e802f005c0d09099030a022c01281a30192069c18640c984a60fe40e0408b835a09b47c280c904a6022c77f81951aee3dd45d881e307aa06ac7be41ad8346069c65b41ab8d9600520d3c0f51fc5068e0dd81b92c32064665b8024802f426406690990322005c00c82991fc5005e0c3818501ea16540b68017098a00640d182fb0d29068e00c80c10619065638d8dda8323069425b80691ee9062e3bd8fa306c2210a063c0c7002906260ad82fc82c317dc116414d8be246b2078c5c30afe069407783cb0b562c4c1fd80d880ef011c29283cb01de31e2014c2950032018c01480d300ee005423085a901e1034e14a821f000100a603b86f708c20614343844129261cfc01483df00e241a414a93750177000410d8d14815300d46678bb080ef06240c08185005201dc054807325c610ec21895b7017502a614a8063015101de0c28029052a01cc971912f1c66086c0004073852a018e1088000809b06ac03140298002006400a829500ee06240268a29025a126c10d8029030a3cc41ee807280ef09540268a2904a20a5410d821f003200542d485a707be026420987b701a61434217822309363cc2026c295013206141288253037200045148035043e06041438293029a020403b825f004213140de8019002a126c12a823f0c0a239c1188d111f3a3c3c1268f9a80530a5404c818504a2094c1278019037221f41088213041e00fc05a8287030201342ad8565041a00a414992c329ea53cc427402984a20a541078099007e21f400c8253030a0844109804d031202d40b083dd0b5200a40a841618aca1522026c099007e06e414380b5002a0134215842f05fa126c1218d6c809b06240c08961009a142c2c78161052505fe132871e828313fc28782228253123c24c84f0822f1e0418f41078e1a0052082c26d006103ae0fb8014816314d4023853e813b5454012405f83da43aa018c6190e0e0052012c0eb022e00c40bf805f01d600c404e81170316050c0128047018e03bc27a8be88063045c0c580b1020e041401883fb008e)))) (q (q (ReplayFast.packedGroup 6 0x3c01080f50452037423d40478046003c098860f042a0002011c00f00ca011c025805100b20ab44a881a3034e008a02cc05900ca0144025828900f23bfa02cc06504420002025c12f008e1614032800f001211242228e53080a012c028c21d0529012e0748269011a014418f875f05d9011e032804700e607140f6404780b2019410f828f0096011c02f82951219017e10e82171d19012e02c85e50b0a012c13f812c80b31614032805900d6022411f81c3043a085c02f828f10da01d2044c06b0bca08c4263806b0b261614044856903c502262f2806b00ca424c827821d121901ae2f2806500e607b4195800080b301ac0a7805901a20272035c5e500ca003c045806b0a1e04e404882210112082c005820303f611040a580e08123179410f904e81171d7c2f280890b8605ec12c40898bca09fc2de828a80d717940358607209e019410e8217026901ae3af85930bca06ba032c0d300ca24340444065811202ec1168201051e101404580a500d6250447680b32902211c032406b8116022408b80bb0bca0a3c1008231001e01ac13b82b120d5022e044811701760a3c116808b0121045e2c78593008d022e00784f70a020dec4a08cf90982022a048c0bb01121794048822d0462161400781e303d605bc0b68117023e1d0c24d83b7109e053208bc0cf00aa000205dc0bb0113022400785850326034402c8009088a10140d3881b04d103460c9800f02be03440e0811704660dda0afc19303da520400040898b0a08dc044812f001e00240af805902c207bc222840527ea0c7c029809d0eb221c41a9408d80b208ac046845b00a5057e02780bd0bd6084c0af80bc846f02240c94213a052561415a415fa7ea0702044c28901a63b92011c023051e126c0078449040650f40004023804602240d185e50432087c0af8941128e09ca0afc023052a084c038815e834750449a7871e8047008c0148364804700a42f2822d043e068c10084310886110424d800f009e02cc011823700ea258411d826729021404105428f8bca0982146c19d001906462e1822282d71b04820415f8d82064200bc6c1002d056e360816a829b1b040af402582b6009200ac14d002902b6056802485171b0434140ff85ee03fa055c6c1015503c6078801481df03bc00a40a181420052044c6c101110a067138014816302c400a417582ea0052080c1010049060e0c1802484ff1b04a1841e983d2005213ec6c12c1906260c4801482fb05f400a407780ee0052017c02f0049035606a801480f31b0403c40d981b20052028c0510049026e04d801481231b04048427b8ba60092139c29b004909c641480248183030400a426985ee0b5a004c009002902f605e801484cf0c04012426586da0092131cfcd004907ce0f9802483db07b400a40f985ee03e2130c6c10fc9097617b82fa84b7115c01242598d821eba12bd02d004901c6038802484a70f2c00a424f85ee25e2030c061002904ce09980248493173c012405d80ba0052122c6c10d35090e3609046847f1b042d942379caa009211ac2f7241d08ce17b949684631b04824422d8d820dfa114d5cb0049087e360938084331b04834420f8d6e0052103c6a500290816333802484031b0487541fd8d821c620fbd2d3002907d617b842683e31b049b241ef902200520f1c6c12669078601290530029077e5ce801483b3166401241d3a4ae00520e8d3050029073e00a9597004907362ae80248397005487d8024838f54e401241bf8a9a00920dec4d7004906eea488024836345a401241ad85ee408a0d5d1450049069e17b889483470fd4012419b854e00920cac7810049062e33e801482f31ee400a41738df600520b8c6f500290586372801482a31b7c00a414f8dba00520a4c6b30029045e354801482231abc00a40dd8d821afa068c7090029024e33f8014811b18e400a40738de6005202cc6ef0029013e0b9802480971b041ef40478d820efa021c33f0049009e1a2802480330d04012400780aa2ec400380ce801f00640258585001e009c023818d0086002422680010126054c14983450019010e02780190096003c3078585008e0634021802703820efc1188403057611340688160809f0064025802707aa0a02023c04b0032003c307871f0b0a159c0b881730c4a5402013c0190096003c2d481c0801f003c00c804b004e16a400c804b001e0a02013c027285d003e00c804b02ae011c1ea86f50cfe04446618001235a00e403e8bb10526003c02a815b084d012e025843b003203e4000843909a226340a7404b8166006421d81730002012c027858f008e054425081a913662ec40ff8059002a06a42c785a500e5016602a84390032140c02c860b28ea0c1c13d40738512042c3398ce8809f05cc02780590a9a05cc02780731fb60c7c6864073863e342202cc50302f1013e000804f0095015e2998055010a2ec2027c98d022e3cea025c00102e602cc00c843b085610e40df948b0c823f6c41483050f02012c02787810032023402384a1035226cc5d8805900aa015c13d86bf02921e3c0ec946c809700641ea8151009500660398019031610ec06e88b3282906461ef941481bb062c21d801901b9062e00c8029282102ee3398002803300642d488b2803300640c8818b20d210b405d82948323062c6848585003210a42168d0d1052) (q (ReplayFast.packedGroup 6 0x45741a6852700de0ed401080290a56231c42996130706526c9f880fd0e420514017837102d20d5a014c1a50036008c8ae87d700520d5c3b8819303520d34037852725b61a3423c80b708ee15fc1da80210a5653341e7837108ba47b418c923701c6237a014c1a503520d340378169076a53341b840238012006c0d481a50b2e21943ff87e70046104403789e50051008e0158861220a213442f90a900360e9c23b81a90afe0694063834d06ae149c0378ee702f2584c1ae8383097e14aca4d93f10af2236486b802280572184426888100360e9c0d481a500560d34293806f1dce584c1ae83830a564fc4390802fa65a0ed2015c00910ca1e540d481a501aa1f9c3ff806f254600a6164931301fa029c07b4025a5de0f42011c009015a06540d59395005d008600484fb06ba15d41c282410276132a00fc009074e13d419081270eda2a2a00ec001002f002405440158b2e02c4229814308b9004600883a8802712d41fd84ec8023002427893d905dd003e00488e3282653441564009801200a400482950002084410d9253001e00440048295000208440c9802302fe004c10c822d00f601fc10d825104c217bc4ff814102aa05dc00a857d032214343a980170b1e08d200bc257037634ea00ac01100120a5400080810525004e0048295000208440c98023001e004c3bd8fa328220954421401180120a5403180090326126c011800f1eda002414a800f0022040c10d838300461772008c0090326126c008800904aa064c011800f1ec23ed432c827c802700a40044011801e50ac3bc84411ec1002600780110012008c917812f0026005c04981f5002a03cc12d831e802b004c0078011001248bc00b81f5009e062c049800b002a1614136815102220304676843103b1005e0078011004604bc00b4013801e0044011812f0026005e018810702920c7a009c0110012008c0078015003e365c00880150012008c007840f017a50b402e8e9502a23bcc0098e5d1df607940194015802204bc0078285002a06d40dc822b0a7602f474a81510932122408f8542802b00440048023001e0c2c1428283002204bc01a80150a7e02041498017006a0a14008812f0506005429f807b001e0024917807f0042131420a8023028216142ca8287004a42541a8825d14ae00e40c280db04be00ac127905c802f00d41428011025e0a0c00a853f00f6003c004922f00fe00842628415002e16140678595008e0974025828d001e007458f4015802e003c0088009245e005402a80cf02da00dc00b800f00220024917801500aa033c0d0816d0b2a16147f18083098a011c12e804907022c7a024c035002a005c0078011001248bc02a80cf0342020c0238fe3098a05b42c2859504ba012c00ec431033a3f8c262816d0b2a1614006806100920072025c28300220024011800f081e00c4086800304de08f40c381e71da1012600790950ad6081c3be824e808f3f8c26285950b0a0044004800f004e003458f801d0336011c1388061040d011e011800f0aca10c408281f2802b003c52b8017050a0a0c0078011001248bc01180b3008e00542698489009200940254049801e0044004922f0b0a33ec009891f0fea000c07f823d1da5011e2b98035002e0a140078011001248bc097807b0102105401084c5008e122426a82930a460a1c8e8802506a212a46d784dc808f02040078011001248bc2c2812f00720a4c2ca825d004900e6008812f001e3dd474a81ff01360c7a01ac017050a0a0c0078011001248bc02380490932014401a803880a326cc0d0804b8f3e117201ac0490932004428f800f006a00249178017008e16140c08cf900963d3411e8ed319f60972025c00f245e04bc012829302b23cc2024c00f002200249178017008e0a14141812f0a7e127c2428035007238241d38485050a0044097800f001248bc05f83a90302068414391d1004a108c1a881c90a4e0a9467b858a8073003c01a8011001248bc097844900fa238c0fa8025052500d601c80352825011e02a80cf02da06845d88037806e021a00bc00f00220024917858508060a0400b8447040e02cc0fb87ed01ae015c20a871d03bd005e007801101ae047a008c00f004604ac00882890046003c10f84410862007c02381ad0092016c3f680510446012c27e8017037a05aa028c00f0512008c008844105510126008800f0512008c220801f006a011c04c822d00421314024849b176233ec12680848093011c32c8011035a110410f8023001e0144111804b09fa005c0de826d00920372028c0110882008c0078141098a011c0d6804f0a0e09340c280fa808f004400782890046110400f8035088608b410f80471d1a0aa466a88ed1d2a50b4434804b036617440b587a3012e032c82e404b8046003c0c8817a808f004400782890046110400f80350862110c1168243048a08ec055808f21290046011800f008e00449e18245018900460078047029a127424d848b043e1614008802303e2098432c85ef02b607f491789ff163e100c0d38101006e012c30f822500b606445b24047801e0492008c2890046003c023814d00224f0c0fc82450be21b246dc832b01be3562008c00f0b0a011c0a6849b043e008c13086590bde056c0fe922f13fe2c7c0a08159006e100c0d3804b0022016c10281910525012e0ab82890046) (ReplayFast.packedGroup 6 0x221c8828007032a078403881bf005a060c131817302e2083427e850d124a183c95f803d0ff6019ca6684648017005429185730b3a220c00580250012001400381dd0926007429c84f3019a44a427d4025804a009a014c0690235009e00a8523000a15cc2ce888711022214316927f0922303c23240258012002c00a8523000a15cc2ce8887220a221442a81b727e240741c180fd27261084279400b802a04f400382930016007c010c573000a0054291859d110a18b4010927f08c90086004816d23a202dc00280072536077400a85230b3a2214316888310ba0084012800909ca47f40b24025a4fe0052010c0150a461674443888109de44aa00fc015027a001c0db93f1203a011408780b9052500760348120800b0a140028193002a04f42e3401b818602d2002c0050b0600540c9813d000e0004a8f828500ce20cc41a8ee5220a1f8c149898d0442082409f816d1cba3bdc74b80fd031a029c00b919f01c9001600d8015000e001400e864d1941007600281670029001600d801d003e006c00a813d000e1cf4650928b247a242439b81090526019c65781191c7a0d3c002401f853a005200ec01d000e2f0a00ec0151eae2214316927f1779006e0008015027a1cf43988f3905ea086c0eb40158012005400e801b089e124c2b884370a423eaa00ec015003a002400d8cf315150076246801b8036160c010801d000e00545508903002605b40118aa3003e00640d8800d1202526c09982970319008e004834f061200343be9234803700240098021026e0074003801515422a1c2118903152e1cbc01194df2be62a8c46688d50ebe0d3c64c885d107602dc91988fd0706006c547847f0fc23eec1d2868d2079008e0048015000e2a5c0108a8700462a8c13281cd0e7a2a3c23f826a8047002400a80071a3e2a84a748a868043001c00a80130046009402080211545009600380151542292c14f8422804700240038015150e15e45508a4b0e9a00742118013001a008ca758a97203a1c84196869080470024009800d000e00545508a4b0e9a2a1c4818021154609ec54b872f23fd0086003801508461e540b18146803b001c00a8aa1084613f400e81b7152e0084525874d109653ac45d81bf218a532c55140218012001c00a8aa109ee145400e81b7152e008427f801302da067c01180250ede2a1c2b68422804b00240038015150e15d4009816d0b2a027c93e94dd1545008e0048007002a2a1c00e81b7152e15d428a8aa10aaa008ca6e81d11545008e0048015000e1cbc54391f51495007e00380152286108a00ec01302da001c00a822f0b06007c0c68015003900860048007002a2a845438423063225ac0138012803f004c00a8007084600345508351061e009a00ac1a10027004c00a801f0e7a0a14000815300020ee44c694091dc9007ea9981130a5e48d4abd87130b06001c0c980091b52065c0294015800e0054008401b8b2205f403485d103d203b40e9820f004900560048007091a112a009c293000f00242cb81a50352004c00d800708220e240108a8c800f001c2cb801f003600ac1fd801504a6008c5e48321197d008e00380130b2e007c01583fb002a094c00d903908fe091c05f80231ada00a40368b76802b004c0d28597003e006c015847f048e0fec00380bf067a34b419d80231ada01bc0368029002900ae0048007003e047400d80bf0b12094c69684f909e614a40158e388053013c2e18193002600a2015c009003e004c0038589003602fc12984f92206013c81c85c30326019c0368535005301340ea80eb0492089c2fb81888047004c7048193002606940638055019e032404a88e2800f006c00f80bf002606a40d280c701de05e4242806f1af6001c70f401f8012006c00981a5003e13ec5838253047200860778179090a3dd200fc57f0026069400f83b50a5200842d5817900460d5a010c01b034a170c29580208047007c01181a5076a1dc42bc85290cf61e244698881005d008e0d287310769007e1258253003e069459384cf04a6007c0d28b270e6248fc5668db30012013c063858f0086060c492876f0ad9007e00d847f002605e47ba401b8012004c0d280c70b2e006c00f84b515fe094c0788b13091e01bc0bc88d11af62c2c01d87d4803f002400980c70b2e007c2768c7704a603c406c848f1ee9007e004801b018e165c1fd80770a4a01bc1298fc7039608e200dc009035206940638597144a3e3c5414013835206940638597003e00a40098f8f1449004e00f801304a6006c0d4857f034a031c2c7806f00462c4c0bc8b11005606ac3af8dbf161634246bb852b1f8a042a015c013018e007c01181a504a62c4c0bc82d48047004c129801f0b2e00a41fd80d9018e008c64e40298012007c0098253035206940638c7915062bfc0bc8023a106078200fc009034a06a400f80230026094c0148b088047007c0098253035206940118a2f005305e40b481468047006c037801308ee15fc011852b01c64c5a011c01f0026094c00d81a5099a2c6c0bc873d275e3e1a00fc01b074e004c1298597017e007c9d083fb207221943ff84972c4206a455481cf149d007e004801304a6006c0d485890046007c0b48a46804740e400d40138012006c0d481a5018e004c27d85252072113a009c0c70046165c0d280128047006c0d481a50046))) (q (ReplayFast.packedGroup 4 0x6dc011400d8e7a002e0048005000e002c00684670e6e13c400a841d24fd00361258005000e002c00a800f01fa004c9f8851505de0044398800d028a0c640e484e9069e0a92009c009001e03f40028007001613c42bc8015070604fc3f58855215219ec05790a10849003e0048583000a001c00584f1002a137c80e8383036e04a46c088570841002e0078015001601bc00285230ae616744439105245a15bc6cf8bf508d203f41c18a50801f00240028015001601bc00381290a4615cc2ce888f0fce003c07380a7002605b41a5800d031a160c010400f802a04f400380b723a60a4a005c009000a001c005800f03ba124c0ba85650036155c279401b801200140078493024613e2007c0090016005429180050ae616744428855001e004c15d801b09e60664254401b8012064c005814900260d44678800d002a148c00285730b3a223c3f3813d000e326400f8557016e56740539067031e15ec08a400f8012002c00982bb06a205240c9801d001e006c05181da803700240078e9504f200fc00d401d8026002c1a8800d0292064c160801d004e009413a815d0001009e05e817101f1009600080092a6e4afca6880150a4600142b9859d110e44140338a29299a1fec232401d8012002c1a8800d057605b40c98593002a148c00285730b3a) (q (ReplayFast.packedGroup 2 0x15cc5029161024603f427989810032071a007c009001a0054000852300161c840029203110e220400884f9265a49b48dd853911ca003c27940118002005490188852392002a000c009000a001c278867b0002002c3908015027a552c00188d50bda365c344885b0cae196432981990142127c00b8028801f) (ReplayFast.packedGroup 1 0x500060024a6a8000800b19cc000c015027a001c1498009000a0004007849309f200340038129036e05b400a800b0e42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37493 : (runProg 6 (evenMask 217) (s37493,get4 s37493 0) p37493).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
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
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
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
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h28 h62 h64 h78 h80 h87 h90 h94 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u30 := (R u62 (R u26 (R u22 Z1537 22) 26) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37493 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1019,Z4693,Z1019,Z1019⟩,⟨(R u45 Z1905 45),Z5739,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2588 49),(R Z7131 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z187,Z3756,Z187,Z187⟩,⟨(R u22 Z1212 22),Z5028,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2054,Z5827,Z2054,Z2054⟩,⟨(R Z2781 u126 126),(R (R Z7458 u30 30) u94 94),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z463,Z4100,Z463,Z463⟩,⟨Z1504,Z5286,Z1504,Z1504⟩,⟨(R u107 Z2232 107),(R (R Z6588 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2886,Z7667,Z2886,Z2886⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z4536,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5657,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2360 109),(R Z6877 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3147 109),(R (R Z7792 u30 30) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1035,Z4928,Z1035,Z1035⟩,⟨Z1966,Z5761,Z1966,Z1966⟩,⟨Z2647,Z7165,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z237 65),Z3799,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1292,(R Z5048 u124 124),Z1292,Z1292⟩,⟨Z2077,(R Z5854 u124 124),Z2077,Z2077⟩,⟨(R Z2812 u23 23),(R (R (R Z7522 u28 28) u30 30) u94 94),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u43 Z522 43),Z4214,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1578,Z5306,Z1578,Z1578⟩,⟨(R u43 Z2248 43),(R Z6730 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2946,(R Z7693 u28 28),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4566,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1781,Z5675,Z1781,Z1781⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6945 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3238,Z7843,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1102 22),Z4991,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1988,(R Z5780 u124 124),Z1988,Z1988⟩,⟨(R Z2676 u124 124),(R Z7282 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z326 u23 23),Z3861,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1360,Z5250,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6066 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2840,(R Z7578 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R Z587 u16 16),Z4276,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1610,Z5375,Z1610,Z1610⟩,⟨(R u45 Z2306 45),Z6794,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7753 u28 28) u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u26 (R u22 Z900 22) 26),Z4608,(R u26 (R u22 Z900 22) 26),(R u26 (R u22 Z900 22) 26)⟩,⟨Z1841,Z5698,Z1841,Z1841⟩,⟨(R u113 Z2513 113),(R (R (R Z6992 u28 28) u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3683,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1184 87),(R Z5009 u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2022,(R Z5804 u124 124),Z2022,Z2022⟩,⟨(R u113 Z2725 113),Z7429,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3884,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1412,Z5268,Z1412,Z1412⟩,⟨(R u43 Z2212 43),Z6466,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2869,(R Z7633 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z615,Z4496,Z615,Z615⟩,⟨Z1656,Z5396,Z1656,Z1656⟩,⟨(R u109 Z2323 109),(R Z6842 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3045 107),(R (R Z7776 u30 30) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z982,Z4648,Z982,Z982⟩,⟨Z1879,Z5720,Z1879,Z1879⟩,⟨(R u49 Z2530 49),(R Z7030 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R Z4698 u124 124),Z1023,Z1023⟩,⟨(R u109 Z1930 109),(R Z5744 u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2605 113),(R (R Z7139 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3761,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u22 (R u8 Z1217 8) 22),Z5032,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R u8 Z2058 8),Z5834,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7478 u64 64),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4109 u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1509,Z5291,Z1509,Z1509⟩,⟨(R u107 Z2236 107),(R (R (R Z6598 u30 30) u64 64) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2890,Z7675,Z2890,Z2890⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4542 u124 124),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1755,Z5662,Z1755,Z1755⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6891 u28 28),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R u62 Z3179 62) u64 64),Z7818,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1039,Z4932,Z1039,Z1039⟩,⟨Z1972,(R Z5765 u124 124),Z1972,Z1972⟩,⟨Z2651,(R (R Z7218 u30 30) u94 94),Z2651,Z2651⟩⟩,⟨⟨(R u22 (R u8 Z250 8) 22),Z3821,(R u22 (R u8 Z250 8) 22),(R u22 (R u8 Z250 8) 22)⟩,⟨(R Z1301 u90 90),(R Z5055 u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2083,(R Z5861 u124 124),Z2083,Z2083⟩,⟨(R u87 Z2817 87),(R (R Z7531 u30 30) u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u107 Z542 107),Z4228,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1585,Z5358,Z1585,Z1585⟩,⟨(R u43 Z2252 43),(R Z6738 u28 28),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u62 (R u26 Z2953 26) 62),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4574,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u43 Z1801 43),Z5680,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u80 Z2481 80),Z6959,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3244,(R Z7851 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z87,Z3652,Z87,Z87⟩,⟨(R u22 Z1111 22),Z4996,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1992,(R Z5787 u124 124),Z1992,Z1992⟩,⟨(R Z2680 u124 124),(R Z7401 u28 28),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u87 Z343 87),Z3866,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1381 u28 28),Z5254,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2175,Z6304,Z2175,Z2175⟩,⟨Z2846,(R Z7592 u28 28),Z2846,Z2846⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4304 u124 124),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1614,(R Z5379 u124 124),Z1614,Z1614⟩,⟨(R u45 Z2310 45),(R Z6808 u28 28),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3005 43),(R (R Z7758 u28 28) u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z933 u90 90),Z4618,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1856,(R Z5706 u124 124),Z1856,Z1856⟩,⟨(R u113 Z2517 113),(R Z6998 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3708,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u87 Z1188 87),Z5014,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2035,Z5810,Z2035,Z2035⟩,⟨(R u62 Z2736 62),(R Z7434 u28 28),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3954,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1456,Z5272,Z1456,Z1456⟩,⟨(R u43 Z2217 43),Z6478,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2874,(R Z7647 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u45 Z634 45),Z4513,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1660,Z5403,Z1660,Z1660⟩,⟨(R u109 Z2327 109),(R (R Z6848 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7780 u30 30) u94 94),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z992,Z4659,Z992,Z992⟩,⟨Z1883,Z5725,Z1883,Z1883⟩,⟨(R u113 Z2551 113),(R Z7072 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3528,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1027,(R Z4712 u124 124),Z1027,Z1027⟩,⟨Z1949,(R Z5751 u124 124),Z1949,Z1949⟩,⟨(R u113 Z2617 113),(R (R Z7143 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3765,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u8 Z1221 8),Z5038,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2063,Z5842,Z2063,Z2063⟩,⟨Z2793,(R Z7491 u28 28),Z2793,Z2793⟩⟩,⟨⟨(R u78 Z496 78),Z4118,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1515 u94 94),(R Z5295 u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2240 107),(R Z6672 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2916,Z7679,Z2916,Z2916⟩⟩,⟨⟨(R Z746 u16 16),Z4553,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1770,Z5666,Z1770,Z1770⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6907 u28 28),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u62 (R Z3183 u30 30) 62),Z7834,(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1068 u23 23),Z4941,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1979,Z5770,Z1979,Z1979⟩,⟨Z2660,(R (R Z7239 u30 30) u94 94),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z282 78),Z3829,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1306,Z5200,Z1306,Z1306⟩,⟨Z2092,(R Z5870 u124 124),Z2092,Z2092⟩,⟨Z2821,(R (R Z7535 u30 30) u94 94),Z2821,Z2821⟩⟩,⟨⟨(R u107 Z551 107),Z4238,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1598 u23 23),Z5366,(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u107 Z2273 107),(R Z6747 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u62 (R u26 Z2959 26) 62),(R (R (R Z7735 u28 28) u30 30) u94 94),(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4586,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1818 107),Z5686,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2505 49),(R Z6972 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3658,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1176 87),Z5001,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1996,(R Z5793 u124 124),Z1996,Z1996⟩,⟨(R u49 Z2694 49),(R Z7410 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3875,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1388,Z5259,Z1388,Z1388⟩,⟨Z2197,(R Z6348 u64 64),Z2197,Z2197⟩,⟨Z2853,(R (R Z7598 u30 30) u94 94),Z2853,Z2853⟩⟩,⟨⟨Z599,Z4476,Z599,Z599⟩,⟨(R u87 Z1618 87),Z5384,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2314 109),(R (R Z6820 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3015 43),(R Z7763 u28 28),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z960,Z4632,Z960,Z960⟩,⟨Z1862,Z5711,Z1862,Z1862⟩,⟨(R u113 Z2521 113),(R (R Z7003 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3716,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u87 Z1194 87),(R Z5018 u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2046,Z5817,Z2046,Z2046⟩,⟨(R u62 Z2748 62),(R Z7448 u28 28),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u1 Z414 1),Z4078,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5277,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2223 43),(R Z6561 u28 28),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2878,(R (R Z7652 u30 30) u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4521,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u80 Z1670 80),(R Z5409 u124 124),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u45 Z2331 45),(R (R Z6852 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z7784 u30 30) u94 94),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z999,Z4676,Z999,Z999⟩,⟨Z1887,(R Z5729 u124 124),Z1887,Z1887⟩,⟨(R u113 Z2555 113),(R (R Z7098 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3569,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1031,Z4921,Z1031,Z1031⟩,⟨Z1959,Z5756,Z1959,Z1959⟩,⟨Z2639,Z7156,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1245,Z5043,Z1245,Z1245⟩,⟨(R u8 Z2067 8),(R Z5847 u124 124),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2808,Z7506,Z2808,Z2808⟩⟩,⟨⟨Z512,Z4209,Z512,Z512⟩,⟨Z1572,(R Z5300 u124 124),Z1572,Z1572⟩,⟨(R u43 Z2244 43),Z6719,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2930 113),Z7683,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z750,Z4558,Z750,Z750⟩,⟨Z1775,Z5671,Z1775,Z1775⟩,⟨(R Z2456 u64 64),(R Z6936 u28 28),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3232 u64 64),Z7838,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1096 22),Z4946,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1984,Z5775,Z1984,Z1984⟩,⟨Z2667,(R (R Z7259 u30 30) u94 94),Z2667,Z2667⟩⟩,⟨⟨(R u8 Z304 8),Z3854,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u26 Z1327 26),Z5207,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R Z2100 u72 72),(R (R Z5994 u30 30) u94 94),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u87 Z2831 87),Z7552,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u107 Z558 107),Z4250,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u87 Z1603 87),(R Z5370 u124 124),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2299 45),(R (R Z6784 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R (R Z7739 u28 28) u30 30) u94 94),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4593,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,Z5693,Z1833,Z1833⟩,⟨(R u113 Z2509 113),Z6979,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1180 87),Z5005,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2017,Z5798,Z2017,Z2017⟩,⟨(R u113 Z2714 113),Z7419,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3880,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1408,Z5263,Z1408,Z1408⟩,⟨Z2203,(R (R Z6414 u30 30) u94 94),Z2203,Z2203⟩,⟨(R Z2865 u64 64),(R (R Z7602 u30 30) u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u80 Z608 80),Z4484,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5390,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2319 109),Z6826,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3037 107),(R (R Z7770 u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u87 Z969 87),(R Z4637 u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1870,Z5716,Z1870,Z1870⟩,⟨(R u49 Z2525 49),(R (R Z7007 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3357⟩⟩,⟨⟨⟨Z176,Z3733,Z176,Z176⟩,⟨(R u87 Z1198 87),Z5023,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2050,Z5822,Z2050,Z2050⟩,⟨(R u62 (R u22 Z2752 22) 62),(R (R Z7454 u30 30) u94 94),(R u62 (R u22 Z2752 22) 62),(R u62 (R u22 Z2752 22) 62)⟩⟩,⟨⟨(R u65 Z449 65),Z4084,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1477,Z5281,Z1477,Z1477⟩,⟨(R u107 Z2227 107),(R (R Z6578 u30 30) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2882,(R (R Z7656 u30 30) u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u109 Z660 109),Z4530,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5653,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6869,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u45 Z3117 45),(R (R Z7788 u30 30) u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1008,(R Z4682 u124 124),Z1008,Z1008⟩,⟨(R u45 Z1892 45),Z5734,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2574,Z7114,Z2574,Z2574⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1020,Z4694,Z1020,Z1020⟩,⟨(R u109 Z1918 109),(R Z5740 u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2602 113),(R Z7133 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3758,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u22 (R u8 Z1213 8) 22),Z5029,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2055,Z5828,Z2055,Z2055⟩,⟨(R (R Z2782 u86 86) u126 126),(R (R Z7459 u30 30) u94 94),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u26 Z469 26),Z4102,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1505,Z5287,Z1505,Z1505⟩,⟨(R u107 Z2233 107),(R (R Z6594 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2887,Z7668,Z2887,Z2887⟩⟩,⟨⟨(R u78 Z702 78),Z4538,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1731,Z5658,Z1731,Z1731⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6880 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u109 Z3150 109),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1036,Z4929,Z1036,Z1036⟩,⟨Z1967,Z5762,Z1967,Z1967⟩,⟨Z2648,(R Z7172 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z239 65),Z3800,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1293,Z5050,Z1293,Z1293⟩,⟨Z2078,Z5856,Z2078,Z2078⟩,⟨(R Z2813 u23 23),(R Z7525 u28 28),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u43 Z525 43),Z4216,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1579,(R Z5307 u124 124),Z1579,Z1579⟩,⟨(R u43 Z2249 43),Z6733,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u62 Z2947 62),(R (R Z7699 u30 30) u94 94),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4568,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1782,Z5676,Z1782,Z1782⟩,⟨(R u80 Z2477 80),(R Z6949 u28 28),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3239,Z7844,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1105 22),Z4992,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1989,Z5782,Z1989,Z1989⟩,⟨Z2677,(R Z7292 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R u87 Z340 87),Z3862,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1371,Z5251,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6068 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2841,(R (R Z7579 u30 30) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4278,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1611,Z5376,Z1611,Z1611⟩,⟨(R u45 Z2307 45),(R (R Z6797 u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7754 u28 28),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R Z4610 u124 124),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1849,(R Z5699 u124 124),Z1849,Z1849⟩,⟨(R u113 Z2514 113),(R Z6994 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1185 87),Z5011,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2025,Z5806,Z2025,Z2025⟩,⟨(R u113 Z2726 113),Z7430,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3885,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1444,Z5269,Z1444,Z1444⟩,⟨(R u43 Z2213 43),Z6470,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2870,(R (R Z7634 u30 30) u94 94),Z2870,Z2870⟩⟩,⟨⟨Z618,Z4498,Z618,Z618⟩,⟨(R u80 Z1657 80),Z5397,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u109 Z2324 109),(R Z6843 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3047 u124 124),(R (R Z7777 u30 30) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z986,Z4652,Z986,Z986⟩,⟨Z1880,Z5721,Z1880,Z1880⟩,⟨(R u49 Z2532 49),Z7032,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1024,(R Z4700 u124 124),Z1024,Z1024⟩,⟨(R u109 Z1931 109),Z5746,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2612 113),(R (R Z7140 u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3762,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u8 Z1218 8),(R Z5033 u124 124),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2059 8),(R Z5836 u124 124),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z7482 u64 64),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u26 Z479 26),(R Z4110 u124 124),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1510,Z5292,Z1510,Z1510⟩,⟨(R u107 Z2237 107),(R (R (R Z6599 u30 30) u64 64) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2891,Z7676,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z715 78),(R Z4543 u124 124),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1756,Z5663,Z1756,Z1756⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6892 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R u62 (R Z3180 u30 30) 62) u64 64),(R Z7822 u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3609,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1040,Z4933,Z1040,Z1040⟩,⟨Z1973,Z5767,Z1973,Z1973⟩,⟨Z2652,(R Z7228 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u8 Z251 8),Z3825,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R Z1302 u90 90),Z5197,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2086,(R Z5863 u124 124),Z2086,Z2086⟩,⟨Z2818,(R (R Z7532 u30 30) u94 94),Z2818,Z2818⟩⟩,⟨⟨(R u107 Z545 107),Z4232,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1588,Z5363,Z1588,Z1588⟩,⟨(R u107 Z2269 107),(R (R Z6739 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u26 Z2956 26),(R Z7732 u64 64),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4576,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u43 Z1802 43),Z5681,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2482,(R Z6961 u28 28),Z2482,Z2482⟩,Z3248⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3653,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1114 22),Z4997,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1993,Z5789,Z1993,Z1993⟩,⟨(R u49 Z2682 49),(R (R Z7402 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3868,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1383 u28 28),(R Z5255 u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2176,(R (R Z6314 u30 30) u94 94),Z2176,Z2176⟩,⟨Z2847,(R Z7593 u28 28),Z2847,Z2847⟩⟩,⟨⟨Z594,Z4469,Z594,Z594⟩,⟨(R u87 Z1615 87),Z5381,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2311 45),(R (R Z6809 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3007 43),(R Z7759 u28 28),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z4619,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1858,Z5708,Z1858,Z1858⟩,⟨(R u113 Z2518 113),(R Z6999 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3710,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u87 Z1189 87),Z5015,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2038,(R Z5811 u124 124),Z2038,Z2038⟩,⟨(R u62 Z2742 62),(R (R Z7435 u30 30) u94 94),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4054,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1460 u90 90),Z5273,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2218 43),(R Z6490 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2875,(R Z7648 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u45 Z638 45),Z4514,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u80 Z1661 80),Z5404,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u109 Z2328 109),(R (R Z6849 u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R (R Z7781 u30 30) u64 64) u94 94),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z993,(R Z4662 u124 124),Z993,Z993⟩,⟨Z1884,Z5726,Z1884,Z1884⟩,⟨(R u113 Z2552 113),(R (R Z7073 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3533,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1028,Z4720,Z1028,Z1028⟩,⟨Z1950,Z5753,Z1950,Z1950⟩,⟨Z2626,(R (R (R Z7144 u30 30) u64 64) u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z207 1),Z3767,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1232 87),(R Z5039 u124 124),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u8 Z2064 8),Z5843,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2795,(R (R Z7492 u30 30) u94 94),Z2795,Z2795⟩⟩,⟨⟨(R u78 Z498 78),Z4120,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1516 u94 94),Z5297,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2241 107),(R Z6710 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2921 113),Z7680,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4554,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1771,Z5667,Z1771,Z1771⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6908 u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),Z7835,(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1082 87),Z4942,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1981,(R Z5771 u124 124),Z1981,Z1981⟩,⟨Z2661,(R (R (R Z7248 u28 28) u30 30) u94 94),Z2661,Z2661⟩⟩,⟨⟨(R u78 Z291 78),Z3830,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u26 Z1315 26),Z5202,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2097 u72 72),Z5972,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u87 Z2822 87),(R (R Z7536 u30 30) u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 Z554 107),Z4240,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1599,Z5367,Z1599,Z1599⟩,⟨(R u107 Z2275 107),(R (R Z6755 u30 30) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u26 Z2962 26),(R (R (R Z7736 u28 28) u30 30) u94 94),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4588,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1819 107),Z5688,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2506 113),(R (R Z6973 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3261⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3660,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1177 87),Z5002,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2002,Z5795,Z2002,Z2002⟩,⟨(R u113 Z2708 113),Z7411,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3876,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1390,Z5260,Z1390,Z1390⟩,⟨Z2200,Z6356,Z2200,Z2200⟩,⟨Z2856,(R (R Z7599 u30 30) u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u80 Z602 80),Z4477,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1621,Z5385,Z1621,Z1621⟩,⟨(R u109 Z2315 109),Z6822,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3016 43),(R Z7764 u28 28),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z962 u23 23),Z4633,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1863,Z5712,Z1863,Z1863⟩,⟨Z2522,(R (R Z7004 u30 30) u94 94),Z2522,Z2522⟩,Z3327⟩⟩,⟨⟨⟨Z161,Z3718,Z161,Z161⟩,⟨(R u87 Z1195 87),Z5020,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2047,Z5818,Z2047,Z2047⟩,⟨(R u62 (R u22 Z2749 22) 62),(R Z7449 u28 28),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4079,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1464 u124 124),Z5278,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2224 43),(R Z6562 u28 28),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2879,(R (R Z7653 u30 30) u94 94),Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4523,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u80 Z1671 80),Z5411,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6853 u30 30) u94 94),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R (R Z7785 u30 30) u94 94),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨Z1001,Z4677,Z1001,Z1001⟩,⟨Z1888,Z5731,Z1888,Z1888⟩,⟨(R u113 Z2556 113),(R Z7108 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3572,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,Z4925,Z1032,Z1032⟩,⟨Z1962,Z5757,Z1962,Z1962⟩,⟨Z2643,Z7159,Z2643,Z2643⟩⟩,⟨⟨(R u65 Z227 65),Z3793,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1253 u72 72) u86 86),(R Z5044 u124 124),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u8 Z2068 8),Z5849,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2809 u23 23),Z7507,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u43 Z516 43),Z4210,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1573,Z5302,Z1573,Z1573⟩,⟨(R u43 Z2245 43),(R Z6721 u28 28),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u113 Z2934 113),(R Z7686 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z755 80),Z4560,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1778,Z5672,Z1778,Z1778⟩,⟨(R Z2457 u16 16),(R (R Z6937 u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3234 u64 64),(R Z7839 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1098 22),Z4947,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1985,(R Z5776 u124 124),Z1985,Z1985⟩,⟨Z2670,(R (R Z7261 u30 30) u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u8 Z305 8),Z3858,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R (R u26 Z1329 26) u28 28) u30 30),Z5247,(R (R (R u26 Z1329 26) u28 28) u30 30),(R (R (R u26 Z1329 26) u28 28) u30 30)⟩,⟨(R Z2101 u72 72),(R (R Z5996 u30 30) u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u87 Z2832 87),(R Z7568 u28 28),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z559,Z4252,Z559,Z559⟩,⟨Z1605,Z5372,Z1605,Z1605⟩,⟨(R u45 Z2300 45),Z6786,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R (R Z7740 u28 28) u30 30) u64 64) u94 94),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4600,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,Z5694,Z1837,Z1837⟩,⟨(R u113 Z2510 113),(R Z6981 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3677,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1181 87),Z5006,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2018,(R Z5799 u124 124),Z2018,Z2018⟩,⟨(R u113 Z2718 113),(R Z7424 u28 28),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3881,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1409,Z5264,Z1409,Z1409⟩,⟨Z2204,(R (R Z6416 u30 30) u94 94),Z2204,Z2204⟩,⟨(R Z2866 u64 64),(R (R Z7603 u30 30) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u80 Z609 80),Z4492,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5392,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2320 109),(R Z6828 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3041 107),(R (R Z7771 u30 30) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z970,(R Z4639 u124 124),Z970,Z970⟩,⟨Z1875,Z5717,Z1875,Z1875⟩,⟨(R u49 Z2526 49),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3359⟩⟩,⟨⟨⟨Z177,Z3735,Z177,Z177⟩,⟨(R u87 Z1199 87),Z5024,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2051,Z5823,Z2051,Z2051⟩,⟨(R u62 (R u22 Z2754 22) 62),(R (R Z7455 u30 30) u94 94),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨Z455,Z4088,Z455,Z455⟩,⟨(R Z1489 u30 30),(R Z5282 u124 124),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2228 107),(R (R Z6580 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2883,(R (R Z7657 u30 30) u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u109 Z663 109),Z4532,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5654,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2356 109),(R Z6873 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3121 45),(R (R Z7789 u30 30) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1016,(R Z4684 u124 124),Z1016,Z1016⟩,⟨(R u45 Z1898 45),(R Z5735 u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2576 49),Z7116,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1021,Z4695,Z1021,Z1021⟩,⟨(R u109 Z1924 109),Z5742,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2603 113),(R Z7135 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3759,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u22 (R u8 Z1215 8) 22),Z5030,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R u8 Z2056 8),(R Z5829 u124 124),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2783 u86 86),(R (R (R Z7460 u30 30) u64 64) u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u26 Z473 26),Z4104,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1506,Z5288,Z1506,Z1506⟩,⟨(R u107 Z2234 107),(R (R Z6596 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2888,Z7673,Z2888,Z2888⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4540,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1742,Z5659,Z1742,Z1742⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6883 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u109 Z3151 109),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1037,Z4930,Z1037,Z1037⟩,⟨Z1968,Z5763,Z1968,Z1968⟩,⟨Z2649,(R (R Z7193 u30 30) u94 94),Z2649,Z2649⟩⟩,⟨⟨Z244,Z3818,Z244,Z244⟩,⟨Z1296,(R Z5051 u124 124),Z1296,Z1296⟩,⟨Z2080,(R Z5857 u124 124),Z2080,Z2080⟩,⟨Z2815,(R Z7526 u28 28),Z2815,Z2815⟩⟩,⟨⟨(R u43 Z530 43),Z4220,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1582,Z5309,Z1582,Z1582⟩,⟨(R u43 Z2250 43),Z6734,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2949,(R (R Z7701 u30 30) u94 94),Z2949,Z2949⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4570,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1784,(R Z5677 u124 124),Z1784,Z1784⟩,⟨(R u80 Z2479 80),(R (R Z6950 u30 30) u94 94),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3241,(R Z7847 u64 64),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1107 22),Z4993,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1990,(R Z5783 u124 124),Z1990,Z1990⟩,⟨(R Z2678 u124 124),Z7398,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z341,Z3863,Z341,Z341⟩,⟨Z1377,Z5252,Z1377,Z1377⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6198 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2843,(R (R (R Z7588 u28 28) u30 30) u94 94),Z2843,Z2843⟩⟩,⟨⟨(R Z589 u28 28),Z4294,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u87 Z1612 87),Z5377,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2308 45),Z6801,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2999,(R Z7755 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z4612 u124 124),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1850,Z5701,Z1850,Z1850⟩,⟨(R u113 Z2515 113),(R Z6996 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3314 u126 126)⟩⟩,⟨⟨⟨Z139,Z3688,Z139,Z139⟩,⟨(R u87 Z1186 87),Z5012,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2026,Z5807,Z2026,Z2026⟩,⟨Z2731,Z7431,Z2731,Z2731⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3886,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1445,Z5270,Z1445,Z1445⟩,⟨(R u43 Z2214 43),Z6474,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2871,(R (R (R Z7643 u28 28) u30 30) u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u45 Z631 45),(R Z4502 u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1658,Z5398,Z1658,Z1658⟩,⟨(R u109 Z2325 109),(R Z6844 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3073 u64 64),(R (R Z7778 u30 30) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z989,Z4656,Z989,Z989⟩,⟨Z1881,(R Z5722 u124 124),Z1881,Z1881⟩,⟨(R u113 Z2549 113),(R Z7033 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,Z4706,Z1025,Z1025⟩,⟨Z1939,(R Z5747 u124 124),Z1939,Z1939⟩,⟨(R u113 Z2613 113),(R (R Z7141 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3763,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1219,Z5035,Z1219,Z1219⟩,⟨Z2060,Z5839,Z2060,Z2060⟩,⟨Z2787,(R Z7485 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z486 78),(R Z4111 u124 124),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1513 u94 94),Z5293,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2238 107),(R (R (R Z6600 u30 30) u64 64) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2892,(R Z7677 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R Z4544 u124 124),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1768,Z5664,Z1768,Z1768⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6895,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),(R Z7832 u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1041,(R Z4934 u124 124),Z1041,Z1041⟩,⟨Z1975,Z5768,Z1975,Z1975⟩,⟨Z2653,(R (R Z7229 u30 30) u94 94),Z2653,Z2653⟩⟩,⟨⟨(R u8 Z260 8),Z3826,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R Z1304 u90 90),Z5198,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2087,Z5865,Z2087,Z2087⟩,⟨Z2819,(R (R Z7533 u30 30) u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u107 Z547 107),Z4234,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1591,Z5364,Z1591,Z1591⟩,⟨(R u107 Z2270 107),Z6742,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u62 Z2957 62),(R (R (R Z7733 u28 28) u30 30) u94 94),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R Z4578 u124 124),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1807,Z5682,Z1807,Z1807⟩,⟨(R u49 Z2490 49),(R (R Z6962 u30 30) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3654,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u22 Z1119 22) u30 30),Z4998,(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨Z1994,Z5791,Z1994,Z1994⟩,⟨(R u49 Z2687 49),Z7405,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3873,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1384 u28 28),Z5257,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2177,(R (R Z6316 u30 30) u94 94),Z2177,Z2177⟩,⟨Z2850,(R Z7595 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u80 Z596 80),Z4470,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u87 Z1616 87),Z5382,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2312 45),(R Z6817 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3009 43),(R Z7761 u28 28),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z958 u23 23),Z4620,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1859,Z5709,Z1859,Z1859⟩,⟨(R u113 Z2519 113),(R (R Z7001 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3712,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u87 Z1190 87),Z5016,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2043,Z5813,Z2043,Z2043⟩,⟨(R u62 (R u22 Z2743 22) 62),(R (R (R Z7444 u28 28) u30 30) u94 94),(R u62 (R u22 Z2743 22) 62),(R u62 (R u22 Z2743 22) 62)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4056,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5274 u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2221 43),(R Z6492 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2876,(R Z7650 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4515,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u80 Z1668 80),Z5407,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨Z2329,(R (R Z6850 u30 30) u94 94),Z2329,Z2329⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7782 u30 30) u94 94),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z995,(R Z4664 u124 124),Z995,Z995⟩,⟨Z1885,Z5727,Z1885,Z1885⟩,⟨(R u113 Z2553 113),(R (R Z7086 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1029,(R Z4726 u124 124),Z1029,Z1029⟩,⟨Z1955,Z5754,Z1955,Z1955⟩,⟨Z2628,(R Z7151 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z221 65),Z3769,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1234 87),Z5041,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u8 Z2065 8),(R Z5844 u124 124),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2801,(R Z7502 u28 28),Z2801,Z2801⟩⟩,⟨⟨(R u78 Z503 78),Z4206,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1517 u94 94),Z5298,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2242,(R Z6712 u64 64),Z2242,Z2242⟩,⟨(R u113 Z2924 113),(R Z7681 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4555,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1772,Z5668,Z1772,Z1772⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6933,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3211,(R Z7836 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1083 87),Z4943,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1982,Z5773,Z1982,Z1982⟩,⟨Z2664,(R Z7253 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3831,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u26 Z1316 26),Z5203,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2098 u72 72),Z5976,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u87 Z2823 87),(R (R Z7537 u30 30) u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4242 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1600 87),Z5368,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u107 Z2277 107),Z6779,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u62 (R u26 Z2964 26) 62),(R (R (R Z7737 u28 28) u30 30) u94 94),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4589,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1827 107),Z5689,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2507 113),Z6976,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1178 87),Z5003,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2006,Z5796,Z2006,Z2006⟩,⟨(R u113 Z2712 113),(R Z7413 u28 28),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3878,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1395,Z5261,Z1395,Z1395⟩,⟨Z2201,Z6384,Z2201,Z2201⟩,⟨Z2859,(R (R Z7600 u30 30) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u80 Z603 80),Z4479,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1625,(R Z5387 u124 124),Z1625,Z1625⟩,⟨(R u109 Z2316 109),Z6823,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3018 43),(R (R Z7765 u28 28) u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u87 Z967 87),Z4635,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1864,Z5713,Z1864,Z1864⟩,⟨(R u49 Z2523 49),(R (R Z7005 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3328⟩⟩,⟨⟨⟨Z165,Z3719,Z165,Z165⟩,⟨(R u87 Z1196 87),Z5021,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2048,Z5819,Z2048,Z2048⟩,⟨(R u22 Z2750 22),(R (R Z7452 u28 28) u64 64),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u65 Z440 65),Z4080,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5279,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2225 43),(R (R Z6574 u30 30) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2880,(R (R Z7654 u30 30) u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u109 Z657 109),Z4524,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1673 u94 94),(R Z5412 u124 124),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u45 Z2334 45),(R (R Z6854 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R (R (R Z7786 u30 30) u64 64) u94 94),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨Z1002,Z4679,Z1002,Z1002⟩,⟨Z1889,Z5732,Z1889,Z1889⟩,⟨(R u113 Z2557 113),(R (R Z7109 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3574,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1033,Z4926,Z1033,Z1033⟩,⟨Z1964,(R Z5758 u124 124),Z1964,Z1964⟩,⟨Z2645,Z7161,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,Z5046,Z1254,Z1254⟩,⟨(R u8 Z2069 8),(R Z5851 u124 124),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2810 u23 23),Z7508,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u43 Z519 43),Z4211,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1575,Z5303,Z1575,Z1575⟩,⟨(R u43 Z2246 43),(R (R Z6722 u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2937 113),(R Z7687 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u80 Z758 80),Z4562,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1779,Z5673,Z1779,Z1779⟩,⟨(R (R Z2458 u16 16) u64 64),Z6939,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),(R Z7841 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1099 22),(R Z4949 u124 124),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1986,Z5778,Z1986,Z1986⟩,⟨Z2673,(R (R Z7263 u30 30) u94 94),Z2673,Z2673⟩⟩,⟨⟨(R u8 Z307 8),Z3859,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R (R (R u26 Z1330 26) u28 28) u30 30),Z5248,(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R (R u26 Z1330 26) u28 28) u30 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6012,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2833 87),(R (R Z7569 u30 30) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z565,Z4268,Z565,Z565⟩,⟨(R u87 Z1607 87),Z5373,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2301 45),Z6788,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7748 u28 28),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u26 (R u22 Z894 22) 26),Z4602,(R u26 (R u22 Z894 22) 26),(R u26 (R u22 Z894 22) 26)⟩,⟨Z1838,(R Z5695 u124 124),Z1838,Z1838⟩,⟨(R u113 Z2511 113),(R Z6982 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3680,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1182 87),Z5007,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2020,Z5801,Z2020,Z2020⟩,⟨(R u113 Z2719 113),(R (R Z7425 u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3882,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1410,(R Z5265 u124 124),Z1410,Z1410⟩,⟨Z2205,(R (R Z6458 u30 30) u94 94),Z2205,Z2205⟩,⟨Z2867,(R (R (R Z7604 u30 30) u64 64) u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u80 Z610 80),Z4493,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5393,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2321 109),(R (R Z6830 u30 30) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3042 107),(R (R Z7772 u30 30) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u87 Z979 87),(R Z4640 u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1876,Z5718,Z1876,Z1876⟩,⟨(R u49 Z2528 49),Z7018,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3388⟩⟩,⟨⟨⟨Z181,Z3739,Z181,Z181⟩,⟨(R u87 Z1200 87),Z5025,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2052,Z5824,Z2052,Z2052⟩,⟨Z2763,(R (R Z7456 u30 30) u94 94),Z2763,Z2763⟩⟩,⟨⟨Z459,Z4092,Z459,Z459⟩,⟨(R Z1490 u30 30),Z5284,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2229 107),(R (R Z6584 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2884,(R (R Z7658 u30 30) u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u109 Z664 109),Z4533,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5655,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2357 109),Z6874,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3143 109),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1017,Z4690,Z1017,Z1017⟩,⟨(R u45 Z1899 45),Z5737,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2578 49),(R Z7117 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1022,Z4696,Z1022,Z1022⟩,⟨(R u109 Z1925 109),Z5743,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2604 113),(R (R Z7138 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3760,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u22 Z1216 22),Z5031,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2057,Z5831,Z2057,Z2057⟩,⟨(R (R Z2784 u86 86) u126 126),Z7474,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨Z474,Z4108,Z474,Z474⟩,⟨Z1507,(R Z5289 u124 124),Z1507,Z1507⟩,⟨(R u107 Z2235 107),(R (R (R Z6597 u30 30) u64 64) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2889,Z7674,Z2889,Z2889⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4541 u124 124),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1754,(R Z5660 u124 124),Z1754,Z1754⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6889,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3153 u126 126),(R (R (R Z7796 u30 30) u64 64) u94 94),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,Z4931,Z1038,Z1038⟩,⟨Z1969,Z5764,Z1969,Z1969⟩,⟨Z2650,(R Z7217 u28 28),Z2650,Z2650⟩⟩,⟨⟨Z247,Z3820,Z247,Z247⟩,⟨Z1299,Z5053,Z1299,Z1299⟩,⟨Z2081,Z5859,Z2081,Z2081⟩,⟨Z2816,(R Z7527 u28 28),Z2816,Z2816⟩⟩,⟨⟨(R u43 Z531 43),Z4224,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1584,(R Z5311 u124 124),Z1584,Z1584⟩,⟨(R u43 Z2251 43),Z6736,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u62 Z2952 62),(R (R Z7703 u30 30) u94 94),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4572,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R u43 Z1789 43),Z5679,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u80 Z2480 80),(R Z6958 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3242,(R Z7848 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1108 22),Z4994,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1991,Z5785,Z1991,Z1991⟩,⟨(R Z2679 u124 124),Z7399,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u87 Z342 87),Z3864,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1378,Z5253,Z1378,Z1378⟩,⟨Z2155,Z6296,Z2155,Z2155⟩,⟨Z2844,(R Z7590 u28 28),Z2844,Z2844⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4296,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u87 Z1613 87),Z5378,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2309 45),(R Z6805 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3002 43),(R Z7757 u28 28),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z932 u86 86),Z4617,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1853,(R Z5702 u124 124),Z1853,Z1853⟩,⟨(R u113 Z2516 113),(R Z6997 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨Z141,Z3707,Z141,Z141⟩,⟨(R u87 Z1187 87),Z5013,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2032,(R Z5808 u124 124),Z2032,Z2032⟩,⟨Z2734,(R Z7433 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3934,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1447,Z5271,Z1447,Z1447⟩,⟨(R u43 Z2216 43),Z6476,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2872,(R Z7646 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u45 Z633 45),(R Z4504 u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u80 Z1659 80),(R Z5400 u124 124),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u109 Z2326 109),(R (R Z6847 u28 28) u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7779 u30 30) u94 94),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z990,Z4657,Z990,Z990⟩,⟨Z1882,Z5724,Z1882,Z1882⟩,⟨(R u113 Z2550 113),(R Z7036 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3525,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1026,Z4708,Z1026,Z1026⟩,⟨Z1943,Z5749,Z1943,Z1943⟩,⟨(R u113 Z2616 113),(R (R Z7142 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3764,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u8 Z1220 8),Z5037,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2062 8),(R Z5840 u124 124),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2790,(R Z7488 u64 64),Z2790,Z2790⟩⟩,⟨⟨(R u78 Z492 78),(R Z4112 u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1514 u94 94),Z5294,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2239 107),Z6666,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2893,Z7678,Z2893,Z2893⟩⟩,⟨⟨Z724,Z4550,Z724,Z724⟩,⟨Z1769,Z5665,Z1769,Z1769⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6900 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),Z7833,(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,Z4936,Z1042,Z1042⟩,⟨Z1976,Z5769,Z1976,Z1976⟩,⟨Z2654,Z7234,Z2654,Z2654⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z3827,(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R Z1305 u90 90),Z5199,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2089,(R Z5867 u124 124),Z2089,Z2089⟩,⟨(R u87 Z2820 87),(R (R Z7534 u30 30) u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 Z548 107),Z4236,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1594 u23 23),Z5365,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u107 Z2272 107),Z6743,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u62 Z2958 62),(R (R (R Z7734 u28 28) u30 30) u94 94),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4580 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1815 107),Z5683,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2495 49),Z6967,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3258⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1175 87),(R Z4999 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1995,Z5792,Z1995,Z1995⟩,⟨(R u49 Z2688 49),Z7406,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3874,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1387,Z5258,Z1387,Z1387⟩,⟨Z2178,Z6332,Z2178,Z2178⟩,⟨Z2852,(R (R Z7597 u30 30) u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u80 Z597 80),Z4472,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1617,Z5383,Z1617,Z1617⟩,⟨(R u109 Z2313 109),(R Z6819 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3011 43),(R (R Z7762 u28 28) u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z959 u23 23),Z4628,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1861,Z5710,Z1861,Z1861⟩,⟨(R u113 Z2520 113),(R (R Z7002 u30 30) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3713,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u87 Z1193 87),Z5017,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2044,(R Z5815 u124 124),Z2044,Z2044⟩,⟨(R u62 Z2745 62),(R Z7447 u28 28),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z406,Z4077,Z406,Z406⟩,⟨(R (R Z1462 u90 90) u124 124),Z5276,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2222 43),(R (R (R Z6534 u28 28) u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2877,(R (R Z7651 u28 28) u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4520,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1669,Z5408,Z1669,Z1669⟩,⟨(R u45 Z2330 45),(R (R Z6851 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3105,(R (R Z7783 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z996,Z4672,Z996,Z996⟩,⟨Z1886,Z5728,Z1886,Z1886⟩,⟨(R u113 Z2554 113),(R Z7097 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3566,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1030,(R Z4728 u124 124),Z1030,Z1030⟩,⟨Z1956,Z5755,Z1956,Z1956⟩,⟨Z2633,Z7152,Z2633,Z2633⟩⟩,⟨⟨(R u65 Z225 65),Z3773,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1236 87),Z5042,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2066,Z5846,Z2066,Z2066⟩,⟨Z2804,(R (R Z7503 u30 30) u94 94),Z2804,Z2804⟩⟩,⟨⟨(R Z509 u90 90),Z4208,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1518,Z5299,Z1518,Z1518⟩,⟨(R u43 Z2243 43),Z6713,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2928 113),Z7682,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z749 u16 16),Z4556,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1774,(R Z5669 u124 124),Z1774,Z1774⟩,⟨Z2435,Z6934,Z2435,Z2435⟩,⟨Z3229,Z7837,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1093 u86 86),Z4944,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1983,Z5774,Z1983,Z1983⟩,⟨Z2666,(R Z7255 u28 28),Z2666,Z2666⟩⟩,⟨⟨Z300,Z3835,Z300,Z300⟩,⟨(R u26 Z1317 26),Z5204,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R Z2099 u72 72),Z5984,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u87 Z2828 87),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4244 u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1602,Z5369,Z1602,Z1602⟩,⟨(R Z2294 u124 124),Z6781,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R (R (R Z7738 u28 28) u30 30) u94 94),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4592,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1828 107),(R Z5690 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2508 113),Z6978,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3674,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1179 87),Z5004,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2008,Z5797,Z2008,Z2008⟩,⟨(R u113 Z2713 113),(R (R Z7414 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3879,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1407,Z5262,Z1407,Z1407⟩,⟨Z2202,(R Z6400 u64 64),Z2202,Z2202⟩,⟨(R Z2864 u64 64),(R (R Z7601 u30 30) u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z605,Z4480,Z605,Z605⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5389,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2317 109),Z6824,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3019 43),(R (R Z7768 u28 28) u64 64),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u87 Z968 87),Z4636,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1867,(R Z5714 u124 124),Z1867,Z1867⟩,⟨(R u49 Z2524 49),(R (R Z7006 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3339⟩⟩,⟨⟨⟨Z175,Z3722,Z175,Z175⟩,⟨(R u87 Z1197 87),Z5022,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2049,(R Z5820 u124 124),Z2049,Z2049⟩,⟨(R u62 Z2751 62),(R (R Z7453 u30 30) u94 94),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4082,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1466,Z5280,Z1466,Z1466⟩,⟨(R u107 Z2226 107),(R (R Z6577 u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2881,(R (R Z7655 u30 30) u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u109 Z659 109),Z4528,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1678,(R Z5416 u124 124),Z1678,Z1678⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R (R Z6855 u30 30) u64 64) u94 94),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z7787 u30 30) u94 94),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z1005,Z4680,Z1005,Z1005⟩,⟨Z1890,Z5733,Z1890,Z1890⟩,⟨(R u113 Z2558 113),Z7112,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1034,Z4927,Z1034,Z1034⟩,⟨Z1965,Z5760,Z1965,Z1965⟩,⟨Z2646,(R Z7162 u64 64),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z233 65),Z3795,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1255 26),Z5047,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2076,Z5853,Z2076,Z2076⟩,⟨(R Z2811 u23 23),(R Z7511 u64 64),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u43 Z521 43),Z4212,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1576,(R Z5304 u124 124),Z1576,Z1576⟩,⟨(R u43 Z2247 43),Z6724,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2942,(R (R (R Z7688 u28 28) u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z776,Z4564,Z776,Z776⟩,⟨Z1780,Z5674,Z1780,Z1780⟩,⟨(R (R Z2459 u16 16) u64 64),Z6942,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3236 u64 64),(R Z7842 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1101 22),Z4951,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1987,Z5779,Z1987,Z1987⟩,⟨(R Z2675 u124 124),(R (R (R Z7264 u30 30) u64 64) u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u8 Z309 8),Z3860,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R (R u26 Z1333 26) u28 28) u30 30),Z5249,(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R (R u26 Z1333 26) u28 28) u30 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6028 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2834,Z7574,Z2834,Z2834⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4270,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u87 Z1609 87),Z5374,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2304 45),(R Z6792 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7750 u28 28),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u22 Z895 22),Z4604,(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1840,Z5697,Z1840,Z1840⟩,⟨(R u113 Z2512 113),(R (R Z6983 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3682,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1183 87),Z5008,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2021,Z5802,Z2021,Z2021⟩,⟨(R u113 Z2720 113),Z7428,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3883,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1411,Z5267,Z1411,Z1411⟩,⟨Z2206,(R (R Z6460 u30 30) u94 94),Z2206,Z2206⟩,⟨Z2868,(R Z7632 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z611,Z4494,Z611,Z611⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z5394 u124 124),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2322 109),(R (R (R Z6839 u28 28) u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3044 107),(R (R (R Z7775 u30 30) u64 64) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u87 Z980 87),Z4646,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1878,Z5719,Z1878,Z1878⟩,⟨(R u49 Z2529 49),(R Z7026 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3392⟩⟩,⟨⟨⟨Z183,Z3741,Z183,Z183⟩,⟨Z1201,(R Z5026 u124 124),Z1201,Z1201⟩,⟨(R u8 Z2053 8),(R Z5825 u124 124),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2772,(R (R Z7457 u30 30) u94 94),Z2772,Z2772⟩⟩,⟨⟨(R u26 Z462 26),Z4096,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1503,Z5285,Z1503,Z1503⟩,⟨(R u107 Z2230 107),(R (R Z6586 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2885,(R (R (R Z7659 u30 30) u64 64) u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4534,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5656,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6876,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3145 109),(R (R Z7791 u30 30) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1018,Z4692,Z1018,Z1018⟩,⟨(R u45 Z1904 45),Z5738,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2579 49),(R (R (R Z7128 u28 28) u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3467⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37493 ok37493)
