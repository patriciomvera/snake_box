import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s32560 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391821) (lf 90117) (lf 90117)) (node (lf 59926403964941) (lf 139651667968076) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772278987) (lf 1044949472155336716) (lf 15772278987) (lf 15772278987)) (lf 68727060930637)) (node (node (lf 1138699) (lf 3441023) (lf 1138699) (lf 1138699)) (node (lf 31339772698647) (lf 14966439950) (lf 31339772698647) (lf 31339772698647)) (node (lf 1745107) (lf 93469494558756) (lf 1745107) (lf 1745107)) (lf 132507057856689)) (node (node (lf 12282175639) (lf 1490998) (lf 12282175639) (lf 12282175639)) (node (lf 105015911276715) (lf 12617146428) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007691) (lf 101166478721066) (lf 1007691) (lf 1007691)) (lf 136905641238745)) (node (node (lf 10847144912192706764806) (lf 139653010145376) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12953526449) (lf 97865662087176) (lf 12953526449) (lf 12953526449)) (node (lf 15369543845) (lf 129754720993336) (lf 15369543845) (lf 15369543845)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 130304812916909) (lf 9298059833138968330294) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724082829) (lf 936842190511226894) (lf 114912724082829) (lf 114912724082829)) (lf 132507057823917)) (node (node (lf 5167751181) (lf 138548666662936) (lf 5167751181) (lf 5167751181)) (node (lf 105015642742935) (lf 116010289250342) (lf 105015642742935) (lf 105015642742935)) (node (lf 729159) (lf 936853187104063524) (lf 729159) (lf 729159)) (lf 9224480056519836713138)) (node (node (lf 10268893321) (lf 113261912113206) (lf 10268893321) (lf 10268893321)) (node (lf 1423205656064114732) (lf 129756533751916) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 8389402717) (lf 130853293113386) (lf 8389402717) (lf 8389402717)) (lf 8523833451)) (node (node (lf 57727112241161) (lf 136350717116456) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026937276964864197) (lf 127552476479496) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 66528037642343) (lf 107764890763326) (lf 66528037642343) (lf 66528037642343)) (lf 3277077))) (node (node (node (lf 13221798021) (lf 3244397) (lf 13221798021) (lf 13221798021)) (node (lf 7449436175) (lf 9298239990318203011150) (lf 7449436175) (lf 7449436175)) (node (lf 12322920488879339913230) (lf 936856484162600974) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8523751535)) (node (node (lf 113259295359110) (lf 131951596797976) (lf 113259295359110) (lf 113259295359110)) (node (lf 66524816023577) (lf 116011228856382) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827015) (lf 7010528451209908797478) (lf 1827015) (lf 1827015)) (lf 1135043461982863588)) (node (node (lf 1269899) (lf 109964048269376) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 15973736558) (lf 4362592311) (lf 4362592311)) (node (lf 15101272273) (lf 114361961414718) (lf 15101272273) (lf 15101272273)) (lf 68727329235005)) (node (node (lf 97318121808009) (lf 8855337969871575646252) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259970569) (lf 8707601870102859120652) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 15570960488) (lf 128108608430249) (lf 128108608430249)) (lf 3457327))) (node (node (node (lf 2751668233) (lf 3424633) (lf 2751668233) (lf 2751668233)) (node (lf 1466419) (lf 950350790235832332) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 1098992668220751892) (lf 114912858317001) (lf 114912858317001)) (lf 1144046262788374734)) (node (node (lf 1243006692703223812) (lf 9150539907251877609496) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9150449853405433495704) (lf 14161428530) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 5973286937) (lf 1044949473900167206) (lf 5973286937) (lf 5973286937)) (lf 16577880247)) (node (node (lf 1351717) (lf 123158993305676) (lf 1351717) (lf 1351717)) (node (lf 139650796044470) (lf 792724803009429512) (lf 139650796044470) (lf 139650796044470)) (node (lf 7047258181) (lf 103366038880306) (lf 7047258181) (lf 7047258181)) (lf 139104597409980)) (node (node (lf 3959791659) (lf 139650460008506) (lf 3959791659) (lf 3959791659)) (node (lf 128106595131529) (lf 11812306956) (lf 128106595131529) (lf 128106595131529)) (lf 9150666052578913616040) (lf 3440961)))) (node (node (node (node (lf 1161938600137375748) (lf 3457359) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 59927477723149) (lf 138552693194836) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679437) (lf 127552744914956) (lf 1679437) (lf 1679437)) (lf 110016824881924623630630988)) (node (node (lf 2885804043) (lf 92369177608216) (lf 2885804043) (lf 2885804043)) (node (lf 101717107957927) (lf 14161182740) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135043605) (lf 855780697230000164) (lf 64327135043605) (lf 64327135043605)) (lf 1085498367919587504)) (node (node (lf 1253401) (lf 1671244) (lf 1253401) (lf 1253401)) (node (lf 138001260109995) (lf 116012436930622) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827019) (lf 8707709972986590625834) (lf 1827019) (lf 1827019)) (lf 1121531563521933528)) (node (node (lf 127005875298439) (lf 138555109113976) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734143692805) (lf 7010609499510527197192) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047274535) (lf 104466221613116) (lf 7047274535) (lf 7047274535)) (lf 3293449))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 9298077849736501100602) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 114361021612046) (lf 130306155323589) (lf 130306155323589)) (lf 139104127590605)) (node (node (lf 112711552835723) (lf 7084306412609045069848) (lf 112711552835723) (lf 112711552835723)) (node (lf 9076653869361651925142) (lf 950367284655325222) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974919) (lf 104464611000356) (lf 974919) (lf 974919)) (lf 68727597867109)) (node (node (lf 12416393365) (lf 138550679928886) (lf 12416393365) (lf 12416393365)) (node (lf 12685107373) (lf 1827024) (lf 12685107373) (lf 12685107373)) (node (lf 794719) (lf 846777896827060280) (lf 794719) (lf 794719)) (lf 16980599019)) (node (node (lf 57728185999369) (lf 9150404808059149271080) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026937276964839556) (lf 78074720927756) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 66528037642281) (lf 127556100358206) (lf 66528037642281) (lf 66528037642281)) (lf 3293467))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 7449600015) (lf 9298276022413756923988) (lf 7449600015) (lf 7449600015)) (node (lf 114912858300559) (lf 13959806990) (lf 114912858300559) (lf 114912858300559)) (lf 8523735119)) (node (node (lf 18253709320) (lf 8264961083723387158552) (lf 18253709320) (lf 18253709320)) (node (lf 136902151184567) (lf 14966980784) (lf 136902151184567) (lf 136902151184567)) (node (lf 1630359) (lf 855780697364217894) (lf 1630359) (lf 1630359)) (lf 1135043461982748884)) (node (node (lf 1269909) (lf 123158187999296) (lf 1269909) (lf 1269909)) (node (lf 69823216705591) (lf 936825697433911304) (lf 69823216705591) (lf 69823216705591)) (node (lf 942187) (lf 12752126014) (lf 942187) (lf 942187)) (lf 14020088513050675216444)) (node (node (lf 128104447385737) (lf 9150666019036560490540) (lf 128104447385737) (lf 128104447385737)) (node (lf 12101532535098123534344) (lf 91268860657676) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 136904835899593) (lf 16376266868) (lf 136904835899593) (lf 136904835899593)) (lf 3326259))) (node (node (node (lf 79791760605869319544422404) (lf 3539321) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1378164162030886930) (lf 950360685840629772) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 132505178595529) (lf 130851816718356) (lf 132505178595529) (lf 132505178595529)) (lf 62129856946281)) (node (node (lf 10268876947) (lf 102265856147496) (lf 10268876947) (lf 10268876947)) (node (lf 34638710399019) (lf 1062965522885083192) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711885013) (lf 130853024677926) (lf 16711885013) (lf 16711885013)) (lf 9372063017957968363702)) (node (node (lf 1315106069458231300) (lf 116562057658446) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 1441187619047702584) (lf 936842190108573704) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 13960101938) (lf 7852564549) (lf 7852564549)) (lf 14093884496544365527102)) (node (node (lf 129204227498123) (lf 136352327729216) (lf 129204227498123) (lf 129204227498123)) (node (lf 8560262142083443769540) (lf 8781478918390379118604) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449960491) (lf 3547567)))) (node (node (node (node (lf 1138823) (lf 3490133) (lf 1138823) (lf 1138823)) (node (lf 130304007577771) (lf 138553498501216) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551661581) (lf 7010501416418004992014) (lf 59928551661581) (lf 59928551661581)) (lf 139104396091627)) (node (node (lf 13624254603) (lf 105563317338136) (lf 13624254603) (lf 13624254603)) (node (lf 105015777091735) (lf 1004406082002976804) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704738771141) (lf 11812503588) (lf 134704738771141) (lf 134704738771141)) (lf 1085497268139327664)) (node (node (lf 10330428896601853558792) (lf 1966192) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227824150619963546) (lf 14966833214) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056403) (lf 104465013653546) (lf 2056403) (lf 2056403)) (lf 1121531562716496056)) (node (node (lf 1035927981128999046) (lf 9150359772062875484200) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 117111747322053) (lf 936853185225015304) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257831) (lf 1062963873886076988) (lf 15638257831) (lf 15638257831)) (lf 3293453))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 9150512907644345892928) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027697860) (lf 101164599672846) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 9298240007368016167116)) (node (node (lf 918828891447050372) (lf 9150359763266782461976) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1515577) (lf 14161330214) (lf 1515577) (lf 1515577)) (node (lf 1777875) (lf 1062963872275464228) (lf 1777875) (lf 1777875)) (lf 139104933028083)) (node (node (lf 12416393353) (lf 112162668904506) (lf 12416393353) (lf 12416393353)) (node (lf 139101174472877) (lf 15570108499) (lf 139101174472877) (lf 139101174472877)) (node (lf 1827023) (lf 1062950678941237304) (lf 1827023) (lf 1827023)) (lf 17114816699)) (node (node (lf 92919941079177) (lf 100067101294636) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503794375) (lf 81373255860236) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487820840) (lf 13960249412) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309861))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (node (lf 132503030833321) (lf 950362884595482632) (lf 132503030833321) (lf 132503030833321)) (node (lf 113813078204559) (lf 134149948997646) (lf 113813078204559) (lf 113813078204559)) (lf 140203907735783)) (node (node (lf 1812127763) (lf 7600923333064909127704) (lf 1812127763) (lf 1812127763)) (node (lf 106115288604825) (lf 129757338796140) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510288981) (lf 936849888703348774) (lf 6510288981) (lf 6510288981)) (lf 8523800691)) (node (node (lf 1220749) (lf 139650862661696) (lf 1220749) (lf 1220749)) (node (lf 140200686117051) (lf 6124958618387998687240) (lf 140200686117051) (lf 140200686117051)) (node (lf 1990885) (lf 129756332163180) (lf 1990885) (lf 1990885)) (lf 139105067245805)) (node (node (lf 128105521160329) (lf 123157516910646) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 7010528436916257636364) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803241) (lf 130857722298476) (lf 136905372803241) (lf 136905372803241)) (lf 3359035))) (node (node (node (lf 92919001325701) (lf 3391869) (lf 92919001325701) (lf 92919001325701)) (node (lf 102266796662930) (lf 1062965519932293132) (lf 102266796662930) (lf 102266796662930)) (node (lf 132506252353741) (lf 936839992964333604) (lf 132506252353741) (lf 132506252353741)) (lf 202317723697256)) (node (node (lf 14295441557) (lf 113260972589096) (lf 14295441557) (lf 14295441557)) (node (lf 67624059232299) (lf 950367286131720252) (lf 67624059232299) (lf 67624059232299)) (node (lf 15101272217) (lf 114361021841450) (lf 15101272217) (lf 15101272217)) (lf 13872496543863466164312)) (node (node (lf 94569275629700) (lf 138552290541646) (lf 94569275629700) (lf 94569275629700)) (node (lf 175926223011896) (lf 846773496096194568) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443580645) (lf 104465953177656) (lf 16443580645) (lf 16443580645)) (lf 140204310388927)) (node (node (lf 1053944578930204810) (lf 123158724870216) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8560262142083443769480) (lf 8707709956493916209164) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906726059) (lf 3260741)))) (node (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 103915728511141) (lf 139654620758136) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124504285601153036) (lf 936839991487938574) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 139104127639725)) (node (node (lf 11476885643) (lf 116558433779736) (lf 11476885643) (lf 11476885643)) (node (lf 105015642841255) (lf 1062972118612672548) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098997070630109380) (lf 936852087592419364) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 16443662515)) (node (node (lf 10330573028832560988168) (lf 102266795671606) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 68723839311931) (lf 1098994320709419076) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056347) (lf 1062963872678117418) (lf 2056347) (lf 2056347)) (lf 8389615731)) (node (node (lf 22542605918217) (lf 109962437656616) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111478853765) (lf 104462731952136) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 129754989428796) (lf 16577781927) (lf 16577781927)) (lf 3440913))) (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (node (lf 2886000655) (lf 9298167931624653324364) (lf 2886000655) (lf 2886000655)) (node (lf 1062963875027648652) (lf 103363622961166) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 9298226494919463764140)) (node (node (lf 113259295359110) (lf 112160387203096) (lf 113259295359110) (lf 113259295359110)) (node (lf 31339772715033) (lf 14966669354) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777815) (lf 9003083054849314373668) (lf 1777815) (lf 1777815)) (lf 139104933028053)) (node (node (lf 7969822186296669536392) (lf 131953878499386) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564735) (lf 1099008065611399276) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 114361827196988) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2072701)) (node (node (lf 128104984289447) (lf 116559775957036) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503777927) (lf 6936714439023520940044) (lf 15503777927) (lf 15503777927)) (node (lf 132506789404873) (lf 130855037943876) (lf 132506789404873) (lf 132506789404873)) (lf 3326247))) (node (node (node (lf 11208417415) (lf 3277173) (lf 11208417415) (lf 11208417415)) (node (lf 131953275011240) (lf 1098994316682887176) (lf 131953275011240) (lf 131953275011240)) (node (lf 8191291231262545068174) (lf 11812372500) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140203773452495)) (node (node (lf 12013723795) (lf 7822320290746845429784) (lf 12013723795) (lf 12013723795)) (node (lf 864792845495894168) (lf 1826992) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510288969) (lf 8781496947082539794470) (lf 6510288969) (lf 6510288969)) (lf 17114800375)) (node (node (lf 1581209) (lf 136352864600136) (lf 1581209) (lf 1581209)) (node (lf 1144019871287689398) (lf 81372987424776) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 133056612319460) (lf 15570698344) (lf 133056612319460) (lf 133056612319460)) (lf 139105000128748)) (node (node (lf 8560118005452542083208) (lf 139650191573046) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035269) (lf 846773496364630028) (lf 128107132035269) (lf 128107132035269)) (lf 9150666052579048063144) (lf 3277117))) (node (node (node (lf 900803497552822404) (lf 3539325) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1089973376620322962) (lf 14161117196) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1080987069898670284) (lf 6936741473815424745508) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 132507192074449)) (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 1062965523153518652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761939) (lf 97867943788586) (lf 761939) (lf 761939)) (lf 13872496542763149099064)) (node (node (lf 125355869642884) (lf 139652204838996) (lf 125355869642884) (lf 125355869642884)) (node (lf 12953575609) (lf 1062946278210371592) (lf 12953575609) (lf 12953575609)) (node (lf 15906676933) (lf 1071971072872398904) (lf 15906676933) (lf 15906676933)) (lf 1148553160883421374)) (node (node (lf 24741897609229) (lf 139651399532616) (lf 24741897609229) (lf 24741897609229)) (node (lf 7181279307) (lf 8781505939988143390732) (lf 7181279307) (lf 7181279307)) (lf 16846250155) (lf 3424585))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 155653) (lf 155653)) (node (lf 33538124849165) (lf 123159530176596) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893197963) (lf 1062963870664851468) (lf 13893197963) (lf 13893197963)) (lf 68727060930605)) (node (node (lf 1006739467) (lf 3473791) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407855638) (lf 116010289102868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990867) (lf 801737501701455908) (lf 1990867) (lf 1990867)) (lf 132507057660081)) (node (node (lf 12282159251) (lf 1523770) (lf 12282159251) (lf 12282159251)) (node (lf 138001528610995) (lf 14161510460) (lf 138001528610995) (lf 138001528610995)) (node (lf 614427) (lf 7010609518202224869418) (lf 614427) (lf 614427)) (lf 136905641238713)) (node (node (lf 100616656707719) (lf 136355548954736) (lf 100616656707719) (lf 100616656707719)) (node (lf 869299194305118384) (lf 936849886690082824) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9003074085041038983332) (lf 130854232637496) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3482023))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577741) (lf 9298077847537477845046) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 93468018163726) (lf 130305886871749) (lf 130305886871749)) (lf 139104396091597)) (node (node (lf 9887797121270128132100) (lf 139648178307096) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802505322663) (lf 122607359016998) (lf 135802505322663) (lf 135802505322663)) (node (lf 974937) (lf 8560145024297365651492) (lf 974937) (lf 974937)) (lf 2007157)) (node (node (lf 12416393367) (lf 116560447045686) (lf 12416393367) (lf 12416393367)) (node (lf 106115557187757) (lf 129756331606111) (lf 106115557187757) (lf 106115557187757)) (node (lf 6241820749) (lf 134151828045866) (lf 6241820749) (lf 6241820749)) (lf 8523833403)) (node (node (lf 31338833158153) (lf 138549740404776) (lf 31338833158153) (lf 31338833158153)) (node (lf 954875284611965060) (lf 129751499767816) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 66528037642341) (lf 1044949475510779966) (lf 66528037642341) (lf 66528037642341)) (lf 3408153))) (node (node (node (lf 7231862348606289805445) (lf 3309933) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4228177935) (lf 9372081009808703979598) (lf 4228177935) (lf 4228177935)) (node (lf 100949364644899552838074382) (lf 1044949472289554446) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7584211023)) (node (node (lf 1006739465) (lf 136349643374616) (lf 1006739465) (lf 1006739465)) (node (lf 66524279021593) (lf 122608298623038) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023647) (lf 93469628776486) (lf 2023647) (lf 2023647)) (lf 1135043461982863572)) (node (node (lf 1532059) (lf 112163071557696) (lf 1532059) (lf 1532059)) (node (lf 69823350956087) (lf 16376291444) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709958062288) (lf 1044939578966605886) (lf 123709958062288) (lf 123709958062288)) (lf 68726792364093)) (node (node (lf 128104984289445) (lf 9150485875051465343020) (lf 128104984289445) (lf 128104984289445)) (node (lf 12101532535098123534404) (lf 90169349013516) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 136905372803301) (lf 1099008065410072684) (lf 136905372803301) (lf 136905372803301)) (lf 3506479))) (node (node (node (lf 4899151881) (lf 3449251) (lf 4899151881) (lf 4899151881)) (node (lf 1378133375436873746) (lf 116010289037324) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 123709085573325) (lf 13959856148) (lf 123709085573325) (lf 123709085573325)) (lf 1144046262788341966)) (node (node (lf 10182981044251920580612) (lf 9150593950447406153752) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1116998273120665752) (lf 950362887816708152) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 8120901657) (lf 13960003622) (lf 8120901657) (lf 8120901657)) (lf 17114783975)) (node (node (lf 1315075283132653572) (lf 136353133035596) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1581121) (lf 8707610875103090622472) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 104465550524466) (lf 7047258149) (lf 7047258149)) (lf 2089087)) (node (node (lf 10994736881380184383498) (lf 112163071557696) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 128107668971721) (lf 97865930522636) (lf 128107668971721) (lf 128107668971721)) (lf 1925227) (lf 3473729)))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 1106053) (lf 1106053)) (node (lf 97318390292645) (lf 139652204838996) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 129751768203276) (lf 42336231399437) (lf 42336231399437)) (lf 110016824881924623630630956)) (node (node (lf 9597722763) (lf 1245208) (lf 9597722763) (lf 9597722763)) (node (lf 101717107957911) (lf 1004393987374891044) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632900) (lf 114361021792292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8892402629997261095088)) (node (node (lf 31337759301653) (lf 1687630) (lf 31337759301653) (lf 31337759301653)) (node (lf 7010609527555859234970) (lf 12751364158) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056415) (lf 103365502009386) (lf 2056415) (lf 2056415)) (lf 1121531563521933496)) (node (node (lf 100066833784966) (lf 139654620758136) (lf 100066833784966) (lf 100066833784966)) (node (lf 11953940561512800755716) (lf 936852085713371144) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16040927463) (lf 936856487249608764) (lf 16040927463) (lf 16040927463)) (lf 3326217))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 9298113878533520130106) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 11812323342) (lf 114912724033677) (lf 114912724033677)) (lf 139104127590573)) (node (node (lf 11610988677) (lf 8264898033328603856920) (lf 11610988677) (lf 11610988677)) (node (lf 9076626847213796245654) (lf 1062965521677123622) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 581655) (lf 936856485638996004) (lf 581655) (lf 581655)) (lf 68727597867093)) (node (node (lf 14563877013) (lf 139650191573046) (lf 14563877013) (lf 14563877013)) (node (lf 139100906021037) (lf 1062977069569114216) (lf 139100906021037) (lf 139100906021037)) (node (lf 778319) (lf 855785096081817656) (lf 778319) (lf 778319)) (lf 16980598971)) (node (node (lf 10920940896786378440712) (lf 9150449844055423057960) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1630279) (lf 6051198665889813790732) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 129755123646526) (lf 62129453998121) (lf 62129453998121)) (lf 3178789))) (node (node (node (lf 9597689991) (lf 3375473) (lf 9597689991) (lf 9597689991)) (node (lf 1360147564766511142) (lf 9298240000213807661152) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 131405666967751) (lf 127552879132686) (lf 131405666967751) (lf 131405666967751)) (lf 110621361578709332567834702)) (node (node (lf 1204243) (lf 9150404799263056248856) (lf 1204243) (lf 1204243)) (node (lf 101717107875993) (lf 127557510234216) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023575) (lf 114361021808678) (lf 2023575) (lf 2023575)) (lf 2023543)) (node (node (lf 1269901) (lf 131954281152576) (lf 1269901) (lf 1269901)) (node (lf 8523341883) (lf 8781280757807751200776) (lf 8523341883) (lf 8523341883)) (node (lf 1594336947366314084) (lf 114362364067908) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 14020088513050138345532)) (node (node (lf 101716705222793) (lf 102266795671606) (lf 101716705222793) (lf 101716705222793)) (node (lf 12101532535098123517960) (lf 792727002301153292) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 136904835899561) (lf 129757942218856) (lf 136904835899561) (lf 136904835899561)) (lf 3359031))) (node (node (node (lf 92919001325703) (lf 3187075) (lf 92919001325703) (lf 92919001325703)) (node (lf 102816619585683) (lf 950362884863918092) (lf 102816619585683) (lf 102816619585683)) (node (lf 132506252353743) (lf 134150351650836) (lf 132506252353743) (lf 132506252353743)) (lf 1657386792662171752)) (node (node (lf 117108257235091) (lf 105564391079976) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638710399003) (lf 1071979319209607224) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564368537) (lf 134151559610406) (lf 14564368537) (lf 14564368537)) (lf 2039929)) (node (node (lf 1315106069726666756) (lf 123159127523406) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1441187619047702584) (lf 8560054936911655288840) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564517) (lf 8781496956978144444472) (lf 7852564517) (lf 7852564517)) (lf 14093884494345342271550)) (node (node (lf 102266125508746) (lf 138551351017536) (lf 102266125508746) (lf 102266125508746)) (node (lf 7969930299079227113608) (lf 101164465455116) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040960235) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 136355548954736) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124504285601153092) (lf 936838891976294414) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 132507057873101)) (node (node (lf 10403045515) (lf 109961363914776) (lf 10403045515) (lf 10403045515)) (node (lf 135802505339063) (lf 1004407181514620964) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311307415701) (lf 97867541135396) (lf 119311307415701) (lf 119311307415701)) (lf 7852679219)) (node (node (lf 10330573011789929414664) (lf 2031736) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224218816401005428890) (lf 116012436979780) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728667) (lf 936856486041649194) (lf 1728667) (lf 1728667)) (lf 1121530463204868280)) (node (node (lf 126456052375686) (lf 100066832859176) (lf 126456052375686) (lf 126456052375686)) (node (lf 125907840344261) (lf 8560145008904202862600) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577847527) (lf 13960183868) (lf 16577847527) (lf 16577847527)) (lf 3326221))) (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 9371873836529263165504) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 936861435992506508) (lf 7010609502809062080526) (lf 936861435992506508) (lf 936861435992506508)) (lf 9298240007368016167084)) (node (node (lf 1171471) (lf 100065759117336) (lf 1171471) (lf 1171471)) (node (lf 35737953558569) (lf 122607359049770) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827033) (lf 13959987236) (lf 1827033) (lf 1827033)) (lf 136905641320661)) (node (node (lf 14563877001) (lf 113262180548666) (lf 14563877001) (lf 14563877001)) (node (lf 16980123837) (lf 15570985064) (lf 16980123837) (lf 16980123837)) (node (lf 2089183) (lf 12349472824) (lf 2089183) (lf 2089183)) (lf 16846315707)) (node (node (lf 128104447402149) (lf 105564659515436) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490512007) (lf 6272631652368769122316) (lf 13490512007) (lf 13490512007)) (node (lf 108807456308923179341512744) (lf 9003056050843736145988) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326245))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (node (lf 132504104607917) (lf 1044957718224109576) (lf 132504104607917) (lf 132504104607917)) (node (lf 131405532717199) (lf 7231862348601457147924) (lf 131405532717199) (lf 131405532717199)) (lf 132507192058063)) (node (node (lf 3422773267) (lf 8265006119719660945432) (lf 3422773267) (lf 3422773267)) (node (lf 136902151184553) (lf 130856850423918) (lf 136902151184553) (lf 136902151184553)) (node (lf 5973385289) (lf 8707691956389057855526) (lf 5973385289) (lf 5973385289)) (lf 8523800679)) (node (node (lf 1548437) (lf 112163608428616) (lf 1548437) (lf 1548437)) (node (lf 140200686117047) (lf 936826796945555464) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925351) (lf 130855843790958) (lf 1925351) (lf 1925351)) (lf 139105067245757)) (node (node (lf 6789194545579406164104) (lf 131953610063926) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912455614601) (lf 936842190377009164) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789159081) (lf 134156257230956) (lf 132506789159081) (lf 132506789159081)) (lf 3391803))) (node (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (node (lf 133053390700723) (lf 1062972117002059788) (lf 133053390700723) (lf 133053390700723)) (node (lf 132506252353737) (lf 91270471270436) (lf 132506252353737) (lf 132506252353737)) (lf 132507192107241)) (node (node (lf 117108257235077) (lf 116559507521576) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576115755) (lf 116012436914236) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885001) (lf 1062946280492073002) (lf 16711885001) (lf 16711885001)) (lf 13872496543863466164280)) (node (node (lf 125355869667493) (lf 139651802185806) (lf 125355869667493) (lf 125355869667493)) (node (lf 106115691421881) (lf 855780695350951944) (lf 106115691421881) (lf 106115691421881)) (node (lf 15638241477) (lf 936856486981173304) (lf 15638241477) (lf 15638241477)) (lf 1148555360443678942)) (node (node (lf 128655344099466) (lf 131954818023496) (lf 128655344099466) (lf 128655344099466)) (node (lf 8560262142083443753096) (lf 103363488743436) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16846282987) (lf 3293509)))) (node (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 139654889193596) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124504285601103884) (lf 91268994875406) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 130307900154029)) (node (node (lf 13624500363) (lf 123155503644696) (lf 13624500363) (lf 13624500363)) (node (lf 105015642841239) (lf 1071979317867429924) (lf 105015642841239) (lf 105015642841239)) (node (lf 972894631594852500) (lf 8707709969688055742500) (lf 972894631594852500) (lf 972894631594852500)) (lf 16846348531)) (node (node (lf 10330573028832560971784) (lf 105565330604086) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 68723570860077) (lf 14161576004) (lf 68723570860077) (lf 68723570860077)) (node (lf 1126021966727823514) (lf 13960036394) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 8389615723)) (node (node (lf 57727112241189) (lf 112161460944936) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377247941) (lf 107761266884616) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 130854501072956) (lf 15503777959) (lf 15503777959)) (lf 3457297))) (node (node (node (lf 13221601413) (lf 3342697) (lf 13221601413) (lf 13221601413)) (node (lf 7449436199) (lf 8855392031758801862734) (lf 7449436199) (lf 7449436199)) (node (lf 1695823) (lf 936853185627668494) (lf 1695823) (lf 1695823)) (lf 9298240007367613317292)) (node (node (lf 113259295359110) (lf 113259898847256) (lf 113259295359110) (lf 113259295359110)) (node (lf 66524279136281) (lf 122607895969848) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728711) (lf 130852890460196) (lf 1728711) (lf 1728711)) (lf 136905641205973)) (node (node (lf 1269787) (lf 136351925076026) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 15839420524) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457348696) (lf 1044938479454978108) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 68727732084845)) (node (node (lf 101716168335497) (lf 136350985551916) (lf 101716168335497) (lf 101716168335497)) (node (lf 1035941177416278150) (lf 7010501415318493364236) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 132506789404841) (lf 134153572876356) (lf 132506789404841) (lf 132506789404841)) (lf 3424553))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 131954281685164) (lf 14161084424) (lf 131954281685164) (lf 131954281685164)) (node (lf 8781650092566125297806) (lf 103364025614356) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9372026984762366017742)) (node (node (lf 7748434236364146507923) (lf 8265042148516679974936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116998273120780456) (lf 950362887414054962) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8120967257) (lf 103365233573926) (lf 8120967257) (lf 8120967257)) (lf 16712130791)) (node (node (lf 1843353) (lf 138551887888456) (lf 1843353) (lf 1843353)) (node (lf 1144019871287689398) (lf 792723703497785352) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1876069) (lf 15839133804) (lf 1876069) (lf 1876069)) (lf 139105000128700)) (node (node (lf 8560118009301034123400) (lf 105565599039546) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455598217) (lf 855780695619387404) (lf 114912455598217) (lf 114912455598217)) (lf 8855486620552901755048) (lf 3350935))) (node (node (node (lf 900812293645844612) (lf 3359103) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1499191) (lf 14966423564) (lf 1499191) (lf 1499191)) (node (lf 1080987069898670280) (lf 7010528450110397169700) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507192074417)) (node (node (lf 3691192343) (lf 139649252048936) (lf 3691192343) (lf 3691192343)) (node (lf 105016045559987) (lf 1062972120223285308) (lf 105016045559987) (lf 105016045559987)) (node (lf 761931) (lf 7010591503803715354666) (lf 761931) (lf 761931)) (lf 136905775554793)) (node (node (lf 1368103) (lf 131956428636256) (lf 1368103) (lf 1368103)) (node (lf 12953575601) (lf 1098975075229401096) (lf 12953575601) (lf 12953575601)) (node (lf 15906676901) (lf 1098992670636671032) (lf 15906676901) (lf 15906676901)) (lf 9408965512754617893054)) (node (node (lf 59926403964965) (lf 116561923440716) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893214411) (lf 104463000387596) (lf 13893214411) (lf 13893214411)) (lf 15772246187) (lf 3457353))))) (node (node (node (node (node (lf 90119) (lf 3539277) (lf 90119) (lf 90119)) (node (lf 59927477723173) (lf 131955623329876) (lf 59927477723173) (lf 59927477723173)) (node (lf 15772246155) (lf 1071971069919608844) (lf 15772246155) (lf 15772246155)) (lf 62129722466349)) (node (node (lf 1812045835) (lf 3506559) (lf 1812045835) (lf 1812045835)) (node (lf 93696104730989123407757334) (lf 950362885400789012) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728659) (lf 828759099465728036) (lf 1728659) (lf 1728659)) (lf 132506789224625)) (node (node (lf 12282159239) (lf 1572928) (lf 12282159239) (lf 12282159239)) (node (lf 105015911211163) (lf 12617244732) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007643) (lf 936852087995072554) (lf 1007643) (lf 1007643)) (lf 136905641107641)) (node (node (lf 127005875314855) (lf 138554572243056) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613893) (lf 8707691939896383438856) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 134152767569976) (lf 1892455) (lf 1892455)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 103915460010125) (lf 9298276005921082507318) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 846773496498847758) (lf 112713566560397) (lf 112713566560397)) (lf 139104396091565)) (node (node (lf 11610988683) (lf 92369177608216) (lf 11610988683) (lf 11610988683)) (node (lf 7010591510958326464662) (lf 950362886608748582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729111) (lf 8707718976887310499876) (lf 729111) (lf 729111)) (lf 68727597867123)) (node (node (lf 101715094462601) (lf 123157516910646) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559227) (lf 134154580263028) (lf 12953559227) (lf 12953559227)) (node (lf 8389369941) (lf 1044932981896839218) (lf 8389369941) (lf 8389369941)) (lf 17114833147)) (node (node (lf 57728185999397) (lf 139649252048936) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026932878649892996) (lf 130851011411976) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454227529) (lf 1062963874020294718) (lf 62129454227529) (lf 62129454227529)) (lf 3424537))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (node (lf 7449600039) (lf 9150593983432754987092) (lf 7449600039) (lf 7449600039)) (node (lf 114912858300615) (lf 1062963870799069198) (lf 114912858300615) (lf 114912858300615)) (lf 8523735147)) (node (node (lf 18253725708) (lf 138548666662936) (lf 18253725708) (lf 18253725708)) (node (lf 106115288719529) (lf 116011631509572) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826967) (lf 828759099599945766) (lf 1826967) (lf 1826967)) (lf 1117027414004498644)) (node (node (lf 12550627475) (lf 113262583201856) (lf 12550627475) (lf 12550627475)) (node (lf 8523358271) (lf 16376389748) (lf 8523358271) (lf 8523358271)) (node (lf 876647) (lf 1062953977476120638) (lf 876647) (lf 876647)) (lf 14020088513050675347548)) (node (node (lf 101716168319113) (lf 8265060173910305767468) (lf 101716168319113) (lf 101716168319113)) (node (lf 12101460469257547055112) (lf 7010510422517748121612) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 132506789388489) (lf 15839395948) (lf 132506789388489) (lf 132506789388489)) (lf 3162419))) (node (node (node (lf 4899282953) (lf 3473785) (lf 4899282953) (lf 4899282953)) (node (lf 1378164162030911539) (lf 122607358803980) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 132505178595533) (lf 127553281785876) (lf 132505178595533) (lf 132505178595533)) (lf 1144045712696983758)) (node (node (lf 1243039678052057092) (lf 1376296) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1531963) (lf 1004407182856798264) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 127554489745446) (lf 15101272277) (lf 15101272277)) (lf 17114783927)) (node (node (lf 1315106069726691365) (lf 138552156323916) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 35738356260921) (lf 91268592222216) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315693637) (lf 1062963873214988338) (lf 7315693637) (lf 7315693637)) (lf 14093884496544902529118)) (node (node (lf 102815948431499) (lf 116561118134336) (lf 102815948431499) (lf 102815948431499)) (node (lf 119311039013001) (lf 936849886958518284) (lf 119311039013001) (lf 119311039013001)) (lf 7449976939) (lf 3506497)))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 1138821) (lf 1138821)) (node (lf 103915728511147) (lf 131956428636256) (lf 103915728511147) (lf 103915728511147)) (node (lf 59928551710733) (lf 134149814779916) (lf 59928551710733) (lf 59928551710733)) (lf 110016382146554406048989228)) (node (node (lf 10403029131) (lf 100065759117336) (lf 10403029131) (lf 10403029131)) (node (lf 135802102669491) (lf 116010289233956) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762089264516544363790356) (lf 1044931881579905060) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1085498367919390896)) (node (node (lf 31337759301641) (lf 1736788) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150620029098) (lf 14161526846) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826971) (lf 936853187506716714) (lf 1826971) (lf 1826971)) (lf 1121531563521802424)) (node (node (lf 126456052383911) (lf 139654889193596) (lf 126456052383911) (lf 126456052383911)) (node (lf 11953940565910847266820) (lf 8560136001704948105224) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16577798375) (lf 107764756545596) (lf 16577798375) (lf 16577798375)) (lf 3178765))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 9372080998813587701818) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 97866064740366) (lf 130306155323533) (lf 130306155323533)) (lf 130307497500845)) (node (node (lf 13758472325) (lf 9150341748868272947224) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651826838) (lf 1071979318001647654) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974871) (lf 107763145932836) (lf 974871) (lf 974871)) (lf 68727329300565)) (node (node (lf 101715094446217) (lf 105565599039546) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091067) (lf 1062977070374420584) (lf 16980091067) (lf 16980091067)) (node (lf 1040479) (lf 114361558761528) (lf 1040479) (lf 1040479)) (lf 17114816755)) (node (node (lf 97318121824421) (lf 8265042157312772997160) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302198343) (lf 7231790286609372577804) (lf 5302198343) (lf 5302198343)) (node (lf 66527500509225) (lf 130854635290686) (lf 66527500509225) (lf 66527500509225)) (lf 3227941))) (node (node (node (lf 10134560903) (lf 3408241) (lf 10134560903) (lf 10134560903)) (node (lf 1360147564766511118) (lf 9372081028500401651824) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 114912858267791) (lf 129751902421006) (lf 114912858267791) (lf 114912858267791)) (lf 140203907735787)) (node (node (lf 1543675923) (lf 9371783742546483036184) (lf 1543675923) (lf 1543675923)) (node (lf 136901614297257) (lf 127558315540584) (lf 136901614297257) (lf 136901614297257)) (node (lf 9076798002143725928598) (lf 1044931881714122790) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523817079)) (node (node (lf 1548443) (lf 136352327729216) (lf 1548443) (lf 1548443)) (node (lf 8523341879) (lf 76974940848136) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 13154779204) (lf 1892581) (lf 1892581)) (lf 114852565098911132447113276)) (node (node (lf 128105521225897) (lf 105565330604086) (lf 128105521225897) (lf 128105521225897)) (node (lf 114912455614661) (lf 6789167508031340363788) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108474212521) (lf 130857453863016) (lf 128108474212521) (lf 128108474212521)) (lf 3506487))) (node (node (node (lf 110511187370119) (lf 3219847) (lf 110511187370119) (lf 110511187370119)) (node (lf 133603213631667) (lf 1004406080392364044) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085556937) (lf 792724804888477732) (lf 123709085556937) (lf 123709085556937)) (lf 202317723713644)) (node (node (lf 14295408787) (lf 109962437656616) (lf 14295408787) (lf 14295408787)) (node (lf 33539064487979) (lf 14161477688) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272265) (lf 846773498377895978) (lf 15101272265) (lf 15101272265)) (lf 66528440393833)) (node (node (lf 95119098552453) (lf 131955220676686) (lf 95119098552453) (lf 95119098552453)) (node (lf 175926223028284) (lf 93467615510536) (lf 175926223028284) (lf 175926223028284)) (node (lf 6778560549) (lf 103366441533496) (lf 6778560549) (lf 6778560549)) (lf 140204578889919)) (node (node (lf 128655344107691) (lf 139650862661696) (lf 128655344107691) (lf 128655344107691)) (node (lf 8560226109437932765320) (lf 7010609501709550452748) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16846266603) (lf 3195205)))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 130303739125925) (lf 138554572243056) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249052438445024641036) (lf 90169483231246) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 132507057873069)) (node (node (lf 11476787339) (lf 112160387203096) (lf 11476787339) (lf 11476787339)) (node (lf 101717107859607) (lf 116012436717604) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771093) (lf 8707691955289546227748) (lf 134704738771093) (lf 134704738771093)) (lf 16577896691)) (node (node (lf 10330573028832560988180) (lf 2064508) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548349) (lf 1044951125180874820) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 107763548586026) (lf 2056395) (lf 2056395)) (lf 2056315)) (node (node (lf 1384489) (lf 102265856147496) (lf 1384489) (lf 1384489)) (node (lf 112713432342661) (lf 8707718961494147710984) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911047) (lf 8781695117560772362300) (lf 16040911047) (lf 16040911047)) (lf 3375377))) (node (node (node (lf 13221568645) (lf 3211625) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 9372062987713613070400) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027697804) (lf 936852086116024334) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8855504637150434525356)) (node (node (lf 647183) (lf 105563317338136) (lf 647183) (lf 647183)) (node (lf 35737953558553) (lf 122609506533418) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777863) (lf 127554355527716) (lf 1777863) (lf 1777863)) (lf 139104664576213)) (node (node (lf 14564139161) (lf 116560715481146) (lf 14564139161) (lf 14564139161)) (node (lf 16980091053) (lf 15570108511) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 855787295105073212) (lf 1843297) (lf 1843297)) (lf 16846250171)) (node (node (lf 101716705222823) (lf 109962706092076) (lf 101716705222823) (lf 101716705222823)) (node (lf 15503843527) (lf 792723703766220812) (lf 15503843527) (lf 15503843527)) (node (lf 108807751456828358694338600) (lf 127556503011396) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162407))) (node (node (node (lf 11208351879) (lf 3506545) (lf 11208351879) (lf 11208351879)) (node (lf 132504104607913) (lf 1062965519663857672) (lf 132504104607913) (lf 132504104607913)) (node (lf 131405532684431) (lf 7010528441314304147476) (lf 131405532684431) (lf 131405532684431)) (lf 140203907735759)) (node (node (lf 10134659219) (lf 9150449835259330035736) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184537) (lf 134154580000884) (lf 136902151184537) (lf 136902151184537)) (node (lf 8120901717) (lf 101166210285606) (lf 8120901717) (lf 8120901717)) (lf 8523800631)) (node (node (lf 1548429) (lf 113263120072776) (lf 1548429) (lf 1548429)) (node (lf 140200551866551) (lf 8559928836122088685576) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990887) (lf 134154378674292) (lf 1990887) (lf 1990887)) (lf 139105067180221)) (node (node (lf 8560118009301034123428) (lf 136351656640566) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595147913) (lf 8707628891700623392780) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835670185) (lf 134156391448686) (lf 136904835670185) (lf 136904835670185)) (lf 3178813))) (node (node (node (lf 110512261243017) (lf 3473789) (lf 110512261243017) (lf 110512261243017)) (node (lf 133053122240658) (lf 1071972719187050508) (lf 133053122240658) (lf 133053122240658)) (node (lf 1008921229322191048) (lf 792727003911766052) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 132507192107217)) (node (node (lf 14295408773) (lf 123156577386536) (lf 14295408773) (lf 14295408773)) (node (lf 94902964506261946789871642) (lf 122609506680892) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564270233) (lf 11812552746) (lf 14564270233) (lf 14564270233)) (lf 13872496543863466033208)) (node (node (lf 1026915284316102788) (lf 123159530176596) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 106115691421873) (lf 114361021562888) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638241445) (lf 107764488110136) (lf 15638241445) (lf 15638241445)) (lf 1148555360443547838)) (node (node (lf 1417261) (lf 136352864600136) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 936853185493450764) (lf 1663051) (lf 1663051)) (lf 16040943819) (lf 3342661)))) (node (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577765) (lf 9297996782744185028662) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 792727002435371022) (lf 114912724082885) (lf 114912724082885)) (lf 139104396091621)) (node (node (lf 7453250302387237781643) (lf 131951596797976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802505322675) (lf 14161313828) (lf 135802505322675) (lf 135802505322675)) (node (lf 1098997070630109332) (lf 8781496945983028166692) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16577880243)) (node (node (lf 10268893333) (lf 109963377180726) (lf 10268893333) (lf 10268893333)) (node (lf 68723839311917) (lf 14966882372) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510321749) (lf 127554758180906) (lf 6510321749) (lf 6510321749)) (lf 8389615675)) (node (node (lf 31338833174537) (lf 116559507521576) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111747289221) (lf 1044949471886901256) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266164902) (lf 134153036005436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522833))) (node (node (node (lf 11074183301) (lf 3178861) (lf 11074183301) (lf 11074183301)) (node (lf 4228210703) (lf 9371900865823608832078) (lf 4228210703) (lf 4228210703)) (node (lf 12322920488879339946054) (lf 8781505941087655018510) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 1957999)) (node (node (lf 13825597578) (lf 116558433779736) (lf 13825597578) (lf 13825597578)) (node (lf 35737953443865) (lf 116011094638652) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023635) (lf 134151425392676) (lf 2023635) (lf 2023635)) (lf 139104664461525)) (node (node (lf 1270046982567772170) (lf 138550948364346) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4362592315) (lf 15839518828) (lf 4362592315) (lf 4362592315)) (node (lf 193520556818524) (lf 1062952877964492860) (lf 193520556818524) (lf 193520556818524)) (lf 68727732084797)) (node (node (lf 128104447402121) (lf 138550008840236) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 7231862344203410636812) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 1062977069367787624) (lf 136904835915977) (lf 136904835915977)) (lf 3162411))) (node (node (node (lf 7305658333200028598407) (lf 3375481) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131954281685160) (lf 14966390792) (lf 131954281685160) (lf 131954281685160)) (node (lf 8781650092566125265038) (lf 107762072190996) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1144046262788374758)) (node (node (lf 1220629) (lf 9298086838244058185752) (lf 1220629) (lf 1220629)) (node (lf 1116998273120780440) (lf 950367285460631602) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6510288921) (lf 104464745218086) (lf 6510288921) (lf 6510288921)) (lf 16712130743)) (node (node (lf 1843393) (lf 139651399532616) (lf 1843393) (lf 1843393)) (node (lf 139650863194298) (lf 90169080578056) (lf 139650863194298) (lf 139650863194298)) (node (lf 7315726437) (lf 15973351534) (lf 7315726437) (lf 7315726437)) (lf 139105000063164)) (node (node (lf 8560118009301034107016) (lf 123157785346106) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668906181) (lf 114361021595660) (lf 128107668906181) (lf 128107668906181)) (lf 9150634525732254580904) (lf 3375425))) (node (node (node (lf 900812294652502150) (lf 3383707) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 31339772796967) (lf 1071972719321268238) (lf 31339772796967) (lf 31339772796967)) (node (lf 1080987069898653896) (lf 936842191987621924) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 132507191877809)) (node (node (lf 10268893331) (lf 1409068) (lf 10268893331) (lf 10268893331)) (node (lf 138001528627387) (lf 1071972722408276028) (lf 138001528627387) (lf 138001528627387)) (node (lf 1007709) (lf 936849888971784234) (lf 1007709) (lf 1007709)) (lf 136905775554745)) (node (node (lf 3691323431) (lf 136354475212896) (lf 3691323431) (lf 3691323431)) (node (lf 12953559225) (lf 11812274184) (lf 12953559225) (lf 12953559225)) (node (lf 16443547845) (lf 13960151096) (lf 16443547845) (lf 16443547845)) (lf 3162371)) (node (node (lf 33538124898317) (lf 136353133035596) (lf 33538124898317) (lf 33538124898317)) (node (lf 15772262603) (lf 936856484028383244) (lf 15772262603) (lf 15772262603)) (lf 9224444023324234301610) (lf 3490121))))) (node (node (node (node (node (lf 155659) (lf 3359055) (lf 155659) (lf 155659)) (node (lf 59926403915789) (lf 136353669906516) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053955576194228362) (lf 13959790604) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 68726792233005)) (node (node (lf 2885787659) (lf 3539327) (lf 2885787659) (lf 2885787659)) (node (lf 105015777091763) (lf 1062965520469164052) (lf 105015777091763) (lf 105015777091763)) (node (lf 1744981) (lf 846773497975242788) (lf 1744981) (lf 1744981)) (lf 1085498367919587536)) (node (node (lf 819738705199775878) (lf 1638472) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 138001528610987) (lf 14966816828) (lf 138001528610987) (lf 138001528610987)) (node (lf 104576584825608356753915930) (lf 8560136020396645777450) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136904835801273)) (node (node (lf 127004935774343) (lf 139654083887216) (lf 127004935774343) (lf 127004935774343)) (node (lf 46734412161093) (lf 101164197019656) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 8707718990081450033212) (lf 7449944167) (lf 7449944167)) (lf 3211529))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884133) (lf 9298059835337991585850) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871693) (lf 855780695753605134) (lf 130305886871693) (lf 130305886871693)) (lf 132507057627309)) (node (node (lf 13758472331) (lf 6715371531134182948888) (lf 13758472331) (lf 13758472331)) (node (lf 9076653869361651925158) (lf 1004407181648838694) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 679959) (lf 8781505953182282924068) (lf 679959) (lf 679959)) (lf 68727329415253)) (node (node (lf 10268876937) (lf 136351656640566) (lf 10268876937) (lf 10268876937)) (node (lf 139101174472891) (lf 1728720) (lf 139101174472891) (lf 139101174472891)) (node (lf 8389369933) (lf 11946819634) (lf 8389369933) (lf 8389369933)) (lf 16980599027)) (node (node (lf 57727112224777) (lf 7084369471799921393704) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026937276696404100) (lf 134149546344456) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 66528037642313) (lf 13960200254) (lf 66528037642313) (lf 66528037642313)) (lf 3490073))) (node (node (node (lf 1006706695) (lf 3162479) (lf 1006706695) (lf 1006706695)) (node (lf 7449403407) (lf 9372026969911710318676) (lf 7449403407) (lf 7449403407)) (node (lf 131405666967755) (lf 1071971070053826574) (lf 131405666967755) (lf 131405666967755)) (lf 8523735143)) (node (node (lf 18253725704) (lf 139648178307096) (lf 18253725704) (lf 18253725704)) (node (lf 106115288719513) (lf 14161674416) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023623) (lf 846773498109460518) (lf 2023623) (lf 2023623)) (lf 1135041812513980628)) (node (node (lf 12550627467) (lf 116561118134336) (lf 12550627467) (lf 12550627467)) (node (lf 4228341815) (lf 6272523563778688778248) (lf 4228341815) (lf 4228341815)) (node (lf 942183) (lf 1071961176730878014) (lf 942183) (lf 942183)) (lf 14020088513050675347516)) (node (node (lf 128105521160357) (lf 8855446056262632734764) (lf 128105521160357) (lf 128105521160357)) (node (lf 12101532526851584983048) (lf 936839991353720844) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 132506789388457) (lf 15973613678) (lf 132506789388457) (lf 132506789388457)) (lf 3227955))) (node (node (node (lf 40134926082057) (lf 3506553) (lf 40134926082057) (lf 40134926082057)) (node (lf 1378164161762451474) (lf 950357387305697292) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 123709085573321) (lf 129752305074196) (lf 123709085573321) (lf 123709085573321)) (lf 1974385)) (node (node (lf 1243039678253408260) (lf 100066832859176) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 34638710399027) (lf 950367285863284792) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564368585) (lf 129753513033766) (lf 14564368585) (lf 14564368585)) (lf 16577781943)) (node (node (lf 10773348923201055662084) (lf 139651667968076) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1441187619047702584) (lf 7010528434717234380808) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 1098992670234017842) (lf 7315693605) (lf 7315693605)) (lf 14093884496544902398014)) (node (node (lf 129205167038635) (lf 123158187999296) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035209) (lf 8707691942095406694412) (lf 128107132035209) (lf 128107132035209)) (lf 7315742763) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 136354475212896) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132458639373) (lf 6936714440123032567822) (lf 51132458639373) (lf 51132458639373)) (lf 110016824868412175078228012)) (node (node (lf 11476770955) (lf 102264782405656) (lf 11476770955) (lf 11476770955)) (node (lf 105015777091751) (lf 122607359000612) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632852) (lf 1062946280089419812) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1085498367650955440)) (node (node (lf 31337759285257) (lf 1835104) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029082) (lf 12751462462) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728715) (lf 8707718980185845383210) (lf 1728715) (lf 1728715)) (lf 9187586568371679461560)) (node (node (lf 126455112851590) (lf 94569274638376) (lf 126455112851590) (lf 126455112851590)) (node (lf 11953940565911115702276) (lf 103363220307976) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15638257863) (lf 1044949475376562236) (lf 15638257863) (lf 15638257863)) (lf 3244301))) (node (node (node (lf 9463472261) (lf 3228003) (lf 9463472261) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 8855365002464456196160) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 936849887092736014) (lf 130305886822541) (lf 130305886822541)) (lf 139104127393965)) (node (node (lf 13758734477) (lf 6715389545532692463640) (lf 13758734477) (lf 13758734477)) (node (lf 9076653868811560468630) (lf 1098994318696153126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038938879508502) (lf 1044949473765949476) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 13724918087124272316500)) (node (node (lf 119309428007061) (lf 109963645616186) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559213) (lf 1099005866588143720) (lf 12953559213) (lf 12953559213)) (node (lf 1843423) (lf 1044936280431722552) (lf 1843423) (lf 1843423)) (lf 17114816747)) (node (node (lf 101716168335525) (lf 9150503887250951602216) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893181639) (lf 8781316788803793485836) (lf 13893181639) (lf 13893181639)) (node (lf 108807751488355205487820872) (lf 1062963874422947908) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3260709))) (node (node (node (lf 11208302727) (lf 3441009) (lf 11208302727) (lf 11208302727)) (node (lf 106114751766697) (lf 122607358771208) (lf 106114751766697) (lf 106114751766697)) (node (lf 131405666967695) (lf 130851414065166) (lf 131405666967695) (lf 131405666967695)) (lf 132507192090831)) (node (node (lf 3422724115) (lf 7379562404179991855128) (lf 3422724115) (lf 3422724115)) (node (lf 136901614297241) (lf 129756533489772) (lf 136901614297241) (lf 136901614297241)) (node (lf 1777753) (lf 11812519974) (lf 1777753) (lf 1777753)) (lf 8121147447)) (node (node (lf 12684845205) (lf 138551351017536) (lf 12684845205) (lf 12684845205)) (node (lf 106115691405495) (lf 6051171642093026263048) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925349) (lf 127557308907624) (lf 1925349) (lf 1925349)) (lf 14020088509751603462204)) (node (node (lf 128104984289417) (lf 112162400469046) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147973) (lf 6936741460621285212172) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803273) (lf 134155988795496) (lf 136905372803273) (lf 136905372803273)) (lf 3522871))) (node (node (node (lf 110512261111943) (lf 3375485) (lf 110512261111943) (lf 110512261111943)) (node (lf 133602945163411) (lf 950367282910494732) (lf 133602945163411) (lf 133602945163411)) (node (lf 132505178579145) (lf 7010510435711887654948) (lf 132505178579145) (lf 132505178579145)) (lf 202317723713640)) (node (node (lf 10268876933) (lf 112161460944936) (lf 10268876933) (lf 10268876933)) (node (lf 33539064422427) (lf 14966784056) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711950553) (lf 855780697632653354) (lf 16711950553) (lf 16711950553)) (lf 66528306077753)) (node (node (lf 125905692598437) (lf 136353267253326) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223028280) (lf 801737499822407688) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906709733) (lf 936853188446240824) (lf 15906709733) (lf 15906709733)) (lf 140204578824383)) (node (node (lf 128654404575370) (lf 112163608428616) (lf 128654404575370) (lf 128654404575370)) (node (lf 8560262138234951729288) (lf 936852085981806604) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726091) (lf 3227973)))) (node (node (node (node (lf 80273610948740) (lf 3359067) (lf 80273610948740) (lf 80273610948740)) (node (lf 130303739125901) (lf 138555109113976) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124496039062568972) (lf 6936723447322287325198) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 139104127639757)) (node (node (lf 13624270987) (lf 113259898847256) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669479) (lf 122609506484260) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 101166076067876) (lf 134704470204565) (lf 134704470204565)) (lf 16846332147)) (node (node (lf 84628054252196339615170568) (lf 2080894) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738222026797) (lf 1062965523690389572) (lf 35738222026797) (lf 35738222026797)) (node (lf 1663131) (lf 1044949474168602666) (lf 1663131) (lf 1663131)) (lf 8523849851)) (node (node (lf 31338833174565) (lf 105564391079976) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377215173) (lf 8781505937789120135176) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 127555966140476) (lf 16040911015) (lf 16040911015)) (lf 3408145))) (node (node (node (lf 10000375941) (lf 3228009) (lf 10000375941) (lf 10000375941)) (node (lf 4228210727) (lf 8855446073854818779212) (lf 4228210727) (lf 4228210727)) (node (lf 1062962225558880396) (lf 8560136005003482988558) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 9298240007368015970476)) (node (node (lf 9597698182) (lf 109961363914776) (lf 9597698182) (lf 9597698182)) (node (lf 66524816023607) (lf 14161362986) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023641) (lf 129753378816036) (lf 2023641) (lf 2023641)) (lf 139104933028069)) (node (node (lf 119309428007049) (lf 123157785346106) (lf 119309428007049) (lf 119309428007049)) (node (lf 1135012671898730668) (lf 15571083368) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1585320401457348696) (lf 882808892869345340) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9372081034555501134010)) (node (node (lf 97318121824393) (lf 112161729380396) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893165191) (lf 6789140486433576091660) (lf 13893165191) (lf 13893165191)) (node (lf 136905372803303) (lf 129755526299716) (lf 136905372803303) (lf 136905372803303)) (lf 3211559))) (node (node (node (lf 13355835527) (lf 3539313) (lf 13355835527) (lf 13355835527)) (node (lf 105564995944616) (lf 1071972718918615048) (lf 105564995944616) (lf 105564995944616)) (node (lf 8781650092566125297862) (lf 93468420816916) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140203773485263)) (node (node (lf 12013707411) (lf 9371810764144247308312) (lf 12013707411) (lf 12013707411)) (node (lf 136901614182553) (lf 1728688) (lf 136901614182553) (lf 136901614182553)) (node (lf 5973385241) (lf 7010609516003201613862) (lf 5973385241) (lf 5973385241)) (lf 16712130803)) (node (node (lf 103364428988556) (lf 123158724870216) (lf 103364428988556) (lf 103364428988556)) (node (lf 105565935583414) (lf 78074452492296) (lf 105565935583414) (lf 105565935583414)) (node (lf 1990891) (lf 1704112) (lf 1990891) (lf 1990891)) (lf 139104664527037)) (node (node (lf 8560081976655523119240) (lf 138550679928886) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119311039013061) (lf 93467883945996) (lf 119311039013061) (lf 119311039013061)) (lf 9150666052579048063176) (lf 3244349))) (node (node (node (lf 756688309476966532) (lf 3506557) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 133053390676114) (lf 1098994316951322636) (lf 133053390676114) (lf 133053390676114)) (node (lf 1080978823360118984) (lf 6789167521225479897124) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 132507192107185)) (node (node (lf 954846693886673028) (lf 131952670539816) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94905178124558541550665770) (lf 1044951124644003900) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711884953) (lf 7010564482205951082538) (lf 16711884953) (lf 16711884953)) (lf 13872496543862660726840)) (node (node (lf 125355601207428) (lf 136353669906516) (lf 125355601207428) (lf 125355601207428)) (node (lf 106115691389105) (lf 1044931879700856840) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443613413) (lf 1062963873617641528) (lf 16443613413) (lf 16443613413)) (lf 1148555359906676926)) (node (node (lf 33538124898341) (lf 138551887888456) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302231115) (lf 8707718963693170966540) (lf 5302231115) (lf 5302231115)) (lf 16040943787) (lf 3408201)))) (node (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511117) (lf 8265006136212335362102) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323595) (lf 6936741461720796839950) (lf 130306155323595) (lf 130306155323595)) (lf 132507057823949)) (node (node (lf 1155085) (lf 136349643374616) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 14966620196) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098995421161226388) (lf 103365099356196) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16846315699)) (node (node (lf 101715094462613) (lf 112162400469046) (lf 101715094462613) (lf 101715094462613)) (node (lf 1423172670715281452) (lf 129756331606099) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 6510321741) (lf 129753781469226) (lf 6510321741) (lf 6510321741)) (lf 8523833459)) (node (node (lf 57728185999399) (lf 131952670539816) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377182341) (lf 13959757832) (lf 125908377182341) (lf 125908377182341)) (node (lf 1908841) (lf 936856487383826494) (lf 1908841) (lf 1908841)) (lf 3178773))) (node (node (node (lf 13221666949) (lf 3195245) (lf 13221666949) (lf 13221666949)) (node (lf 7449600043) (lf 9371954909019137376334) (lf 7449600043) (lf 7449600043)) (node (lf 12322920488879339945998) (lf 104463134605326) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 69826572574799)) (node (node (lf 13825597574) (lf 123155503644696) (lf 13825597574) (lf 13825597574)) (node (lf 66524816023593) (lf 122608164405308) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728663) (lf 6936741474914936373286) (lf 1728663) (lf 1728663)) (lf 9298276040563618513108)) (node (node (lf 1269907) (lf 139650460008506) (lf 1269907) (lf 1269907)) (node (lf 69823350956091) (lf 15973638254) (lf 69823350956091) (lf 69823350956091)) (node (lf 193520556818520) (lf 12617908284) (lf 193520556818520) (lf 193520556818520)) (lf 68727329366077)) (node (node (lf 101716705222821) (lf 9150404810258172526636) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729259986953) (lf 936838891842076684) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915945) (lf 1071984268622545000) (lf 136904835915945) (lf 136904835915945)) (lf 3244331))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 1080969475564863656) (lf 1004392886252634124) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8781650092016033906830) (lf 1062963871201722388) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1080995317913796814)) (node (node (lf 46730922074131) (lf 8265096191712208519192) (lf 46730922074131) (lf 46730922074131)) (node (lf 1116994424628641944) (lf 1098994319501459506) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 8120901705) (lf 107763280150566) (lf 8120901705) (lf 8120901705)) (lf 17114783987)) (node (node (lf 15033958552) (lf 113263388508236) (lf 15033958552) (lf 15033958552)) (node (lf 139650863194294) (lf 6272640657369000624136) (lf 139650863194294) (lf 139650863194294)) (node (lf 7852597349) (lf 16376004724) (lf 7852597349) (lf 7852597349)) (lf 1139548161054703804)) (node (node (lf 1400875) (lf 138550948364346) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 1062946278478807052) (lf 119310502109321) (lf 119310502109321)) (lf 9150666052579047833768) (lf 3408193))) (node (node (node (lf 900812294652502148) (lf 3408255) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 34638441930791) (lf 14161133582) (lf 34638441930791) (lf 34638441930791)) (node (lf 696403) (lf 8707628904894762926116) (lf 696403) (lf 696403)) (lf 132507057856721)) (node (node (lf 10268893319) (lf 139649520484396) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393259) (lf 1098994320172548156) (lf 138001394393259) (lf 138001394393259)) (node (lf 761883) (lf 8707691958588081111082) (lf 761883) (lf 761883)) (lf 136905775456441)) (node (node (lf 6912663591) (lf 138553498501216) (lf 6912663591) (lf 6912663591)) (node (lf 12953559217) (lf 8560090965708674318344) (lf 12953559217) (lf 12953559217)) (node (lf 16443547813) (lf 127555697705016) (lf 16443547813) (lf 16443547813)) (lf 3252619)) (node (node (lf 59927477723179) (lf 138552156323916) (lf 59927477723179) (lf 59927477723179)) (node (lf 13758980235) (lf 107761535320076) (lf 13758980235) (lf 13758980235)) (lf 1941613) (lf 3375437))))))
set_option maxRecDepth 524288 in
private def p32560 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11c42a14f5d864e3d727b5c4ab02253da603181128a73136429c4f67822a3d964108f6390c61e927b0c6db0dae15627afc72b065a1d6a7aec72b0eb53cc61a18f311e693c46788887a9eb71cbc39685589eb3120c39686a09eaf120424e4f55872212627a9c56f0c653d4624084989e9f209c412407f8766133203ec07d001601fa7a6c7310e4a0cda78cc5c31e313a862c5856f1d413d2e31e866e9e93167c15887109e8b1b6429986b10d6e1c947a24f478e3a0c643a44f458ee6194632686510ab121fe296887e901b135c23f880c8f9f1fa43e74f439bca0dac7a0c825104e1f9279fc4f30b9e1c4279ec81d1e7721f443d4f398e563cde311875c9e6b14b436a83430ecd3cce3b38f3190f621f43ee836a90ff1484787887f10e2128c439881f0a753cbe36a834310fd3cb607780e9002d3cae1d783f09e5338343a44f2790e621c2792c8730fed3c8e23f84d1091e38446f2487f8a5a1c5c787876710e221cc43f480d891e04543d1c80d10e61e8a790c7310db23c7e29983510ee93c762c587729e371d2429d8e0d9c1a21c278cc6d90a6616dc2ac872f0c9a1dca78bc4810d7617cc2ac4f158d621adc2ac4f13904a209c4334f1190fa1f72787c7170e913c36274870c9e170eb41e24f09805a059a783c4e709353c161c8849a9c03100c7004f03811e18ea2cdc59b0b321332780c5f70cb93bfe39886e50ee93a6e2cd8e9a9c3b387414b8ed7899a166c76b4e1d831a0b6c36d8e1c9dfb154c77dc04f031d3be643387a7904e1e9a77bc7c50f553bd62b786348007098c001816a9de7125c3624ef18be2023c10b81f09d2f164474b40998132146a777c58b03b13bb600580b09dd713cc2664ee98bda3b22773c5f103d93b96340856f0b2206e42ec4ee3853216440dc818c9dc317ac1194edf8b2206e47404edd80a613323c1c4b5096e1e0a3ecc8490fb13b6e2c5865c9db31e8442487ae9daf016c0c74ed5812a07ba769c12901ed3b4634c82749d9f1a7c13a47f390361fca766c7b50f553b2e2a882748f5b1eb442d87d706413b26213851a9d8f0ec41f84ec5884a146a761c5890b693b061078ebf811e07aa75ec5e70c1d3aee2c6855886ef0ddc12e4eb9841e07c2756c6691d5920f6334883c9d6f0ecc00b4eb5810e028a759c48907193ac600982749d5f15ac0b24ead8bca182a755c7ad10b61f5c18f4ea98cce18c2753c6670bb13a9627384cc9d4715c42ed4ea18ce6176a74fc0251d3b158c0b54e9b80b6064270ec59b09991c4e01f8e1c8e171c2c25b8712906f216c41b4e99828e051400b4e9780aa064a74ac76f0cb91df62ab865c80131df40044e93885e0ea2748c56909120e3a747c4230a351f1643587c49d1b145421a483d8bca161c305882b8a9620f4435882a9d1715d40bb4e898af605da743c05709993a1602d84cc9d07162c2ed48598fe2212442c4e8180aa063a73fc57f02e5211606b8e528f031e0442247b590d61ed231bc087082218dc0f14e7d808216040bb48338a961e044194e7b8c6239e62f685ef0a3539de2ac80170312156400b86e7020a0ab273ac3b9002d39ce2bf869902f2003c13a4e718d321b02730c1ad1ce205d42a6854f1cc139c6005800d031e39be2a981ee9cdb17c40f74e6b801a05e2734c143061d1f563de87d49ccf01042c083a49ccb01042c083a69cc715d40b947bd90d61ef2730c18f002207ba72fc4b9055939761d4801707fe10d272dc4f507e1396670981568f23206c3c84e5789ce127272ac78f0fdf216c3f74e538d3209da728c0870402028a727c0410b0205d2726c8411c97216c3d64e498ace00a40b54e478bf6026c0f8482f8afe1a6413b800f02f11dfe3bf882f0a9518ee2fb81ee8c6f18343de886b107902fe31b854f0c7502f605e8011017d391634c86c4914f0afc15b82c1114d390e09f814304ed39067208dce9387230c03189f4932326442d589c29c83374c3348dd49c7f175c0e1856f046538f60a08e3b8136146a71cc6990ae21afa71bc4b30962024c04b851a9c6b17ac21385590cb2101a719c0951c6317c40f947fb8d9a1bdc3c2c36f10c2218c3f047838a5e15043b9851508ad045e43288670f061e143fd87a7079212ac08b4e2f90a61fea716c893113a169c44f45e1920e244c2d389108bbf17842a685de9c5714bc24084e5099938a6297846307f61162701c5311c05389e1ee83cf099938962fb865e9c4717e40f74e218be6196a70fc31307e71cd4399855887db0fcc25a83ec9c3b125c2be83a89c3716040bc45f38bea17cc28d4e198802146c2f9845e9c2f13d409c4e15816a225a709c13f0282005a708c81f1c1f21cc4064e0d90e6207a705c3f70829382629984cd0eda146a405c7851015381e276852f08ce150a702c531075e0fec23084589c070ebc22e4e01875e14bc23384589bff1cc43bb4dfd8a5e11b42a14dfb8e561d7a6fcc3fb086137de3988df58d3e09da331c5f703e5198633185530cc137ce372835c861b07ac0f781430bf217ec28d430b861a14641854df18bce182a6f7c5710bad37b630b86290ab137ae30c862b0ab137a603a83ee9bcf138c15d86f49bcb14a4268851d0a75378e28f853c93ab230c4f482b513a9378628f84149bbf14a426e853e9bbb147c6edc5290a6f137429b408d811a024428d4dd9807a05e26ebc0d704e9) (ReplayFast.packedGroup 6 0xd403c507b8baa172c1d2507582860cb43959074a0f3012c03c506d8d9a41b283bc7310ee940be0a18731205d01fe029807ea0eb1d743ad851b0aee17bc31a50738c821da2838c7170ec941be25686f4a0db18fc3b2506b8a2a10d4834c43100760e9a833c3fd0ab141962808764a0c70234058506189ca150a82fc5590802193c22b481b903620d282ec809087d416e38b90598d9a1d9277cd0411df23f6a82bc03100f141560539042a0a7025431d505189561bbc08c504f805e02c40088078a09b17fc336504b8e464126366852c9fdb1a8c7f650478be6114c2034fdb85763f6a822c3af08b13ed67da8feb0eb5410e1ff8432a08303ec15d8118a07f1b347bf48158b62205441a503d806a0e8a7b8c5a71ee140ee35586c31b9140e62bb8632a06f0ff428d4863820a218a81ac4ef0a8540ce28e86ab1c233794708848a8eab1d5428d50319e7a14ea817c773088e146a816c4411f0e1da2246c48d1c1e207c29d502b90162152814c6cd204f1c5c29650258c0219b2811c57d07491b261fd84568d871b242a886c2a043158c0b3501f8a3a1aac29d8e1108fd40762f9865ea0371c943bb50198dca1dd2409c3bf1025405e2b983a48f471e8c08943c387861bc280ac6ab1bcd400680081189c37010470d50019ec63fe21e1c4a907853fe6410848e9f5b19547c0c7250ee53c8e7fc87729e2f0fdc21e4f09807e0e92756c641069a1daa72ec41f0a3538fe2b983a09c6b054c3ad4e19875e0fa26f1c2b9200121f60188035093521ce082886d80a21332435c39b1ea1218e081801690c300fc72e48538d663c5a424ce3f0bbd126624084988c6f159431b48478a52378a41fc0911c69045e270811690771b547d648318a3a3c8a416c4db1f01209e2988e188ecf15b4784453f8aba3ab2247c5290a7d11fe23f848e891711fc245453d8a5214f2296c52d0ecd1da629687688ecb14b43b244438a56110a220c52b088110f6295843c887f14ac21f4507904e141a3fec8270ff9205643688148fdb21b43f6481b90da20fa3cdc8530f3512be43184ae8f77218c3dd481990c62182400c87310011ea643e87a88fa321f43e847db8fb620ea3fac7db0fe904f640d813c8f13206c3c447a190921e82004c86b0011205e43588468a9720c42a54815905a152a283c8190a0d1ea640b8506895f2054257413d8f5204f2809c589030114e62948538a023005413b500f8d32036414582749eab139c7aa476b8a5a1daa6f3c6cf1bcd3c762998f1c9fbf13dc7ef4f0789023c1a748c02b1d2140362cb8e249bff14cc6ff46a189061a8206dc48501b5150e2978542893f120424f449b8902126a22cc53108b1116e298845a88af14c422b445d8a62117222fc53108bd1dee299877a8ee714cc3b947778a661dda3bac5330ee91de62998778a0171c947d8500986a63e827acc6df1eb139861058e609bfb13b46fe500787621332802c6011b89400e00980f6a00303ec29bc4dd0a5204647b285369fff0fec21a4ffd8b9e1c227fdc02f00ed3ece24086bd1f653c763718f1c9ff31af435a86509fef18447c74ff58a620ebc26643d587aa13327f9c48915a9200e43b882710053f5e3f488769edb14bc7b64f25875a382c1e28f25100120962ba85da8f4b05f466d40678a5214dc4128821104e218c43387a509c60b0c03385ad1fad14ee294853a9fe30a9c3a44fef9e220dba7f6c0dd1ead3fae39487270ab11fe643187f89fd33d940884f9b8c3a3e6a7f3c7a510c63f963f0836a9faf3f5c08c4f9b8c22156243dc52d0e463e6a42ec6f710ba216e43e852d10f61d9a3e3c85b0f8d3f8e78986f69fc31c8c29683490daa1d9a7efc6dd059e1c427eec48509993f6e36786f6891b11fc246449989323d541cb86349fb301945be4fd7895a1bda7eac5eb1f1d3f4e15f836e938316a42d689c09fa3201c3ca449d89d212727e7c7110b1e13327e6c6d90e193e2e2408f8a9f97051c1ff851a9f93018408c4eff8a663bfa408c1a916b91fa641388108f3b1fa43ce4fc79ec61e62403c87d100d3f162c5865a823714b43668fc48223046c25281109f5b0d347d64fc58c8219bc3b58fc39e76212a7e0c7091eb23c627dfc7cb0fb91276240849c9f7b129425182849eab12047aa4f0589023c127ddc8291f731f9c1b8485190a621427dbc4b909961c327dac6db0b6e1c227d9c39709313ec629986d90ee93ebe1a2836e893b1ae424e4fad82fa0a12701c4691c053eae44187c190a61f02438c6f5054f0a9c4384fa99e4e1f7a7d1c4e31f453e567ca86f49e6714b47994fa787f6146a7d2c0eb002d02b605681569eff14a429087171efd3e8e08a8ef90de90a9e439885e854b0a9426582a69ee33dc43784fa18dca3e162998f849f3f11fc355848e9f3b0c641b54eff86aa3bfa7cdc6cd067e3cca7ccc44f01793e5e788836c9f2b383c42f4f1b8a52136c2908f1a9caf120472b47d390e61f4a7c9c47f070e122a3e5c87d0f953e4679d885c902721f440984ae9f1f1b7c37185589f1b3d041b74f8b89d612727c4c52f08e613b42a147e78fd21f9a7c3c8831013214c4044f858e4a1dd27c1c06302313e0629486cf0e460d247bfc7671e7a14ea7bec4df0b4e1bda7bdc4830a353de62c885da9eef023400b4f75890a120407b4f738e4e1d6a7b8c4a907913dbe36e870c9edb)) (q (ReplayFast.packedGroup 6 0x2f3c0fe81f717852f3e8f48c9e97732f545f88bcf03f62ee25f8c20123c92f565f88c9b03f234225e0cbc103fa080c63f4bc197aa07dc5e051fd833605928fdc093016d361e392875c97db2fb46c38d0f03fa2fda6c3c1ff04122f425f6cd871a0608045f651f9885a11e28fbccef191207dc69a51f5991235141028d34a3e715ec0ba4bad805200b40128baca3e30bb468851ef8f3a20a28f6c15923c147ae2318542a3d32fcc0fc8d0aa3cf169c6cb51e5840e31e28f1c82d05bd478616882dea3bf17dc0f651dd834231b28edc4db0b5247667f1853aa3af07040b84dd98af637628eac57b02e5377626d853a85a30b446ee888aa34b46943ae51d3887e13ec29d51d18eee1de43718f5aa39f174c8a151cd8a3e14ea6eec2c512020b4c489815d121e20b415891cb1bba241a8e5c4dd00c6123c7b290409bbb03ec2738f051bce24244108ddca39300f424f51c7807a010424d51c58a9e197a8e1c63d1bfd470626d848e9f471d748d2875a9bcf20647b18de69e0b139c7aa8f050d4603747d151bf90a219b24dbd1bf0c0626da8dfc9ff237b18144de51058a4214ea7f6c4e32209379e2718fed1bcd46ee280843c9fdb3fb408a4fa38d9e3e8a8dcc5770d8146de6f5875ca36b1b042be849aa3673fac86151b188f611e48d7c4e71e0946b606d8016a35707bc2fb85f10d1946a62b6838d21b205a28d3c0370076126a8d2c7251fee3c8a847c311211e0c2a8d1cf8f0ef1454e01c9152905b0574416890ea3431c743a448bf811602ea416c2d3122620b448a890d117e0b148cfc6ab233e240278fc7311e3d46762d991138fb61eca45fc2d3105a057416882c50562230c45f88bd1166231446f86cf0d56444c37a482d85a2222c0ae882d121d448e28a8430905b0b4c489890d058a24048ce86a305a643bc48b851d105a448c481519da33a467e8898de6a33b0b14480519b8aae1b128ccc6d51efd465e86c838aa2470c941bc81430e56448a8cac62f0eb9464e2278478a3230fdc21f518f8c4a1d728c6c14504e9462e07d8900a313135426f88d8947b190c51e51398bfe44e27cac6ab1f29461e300871d0e953e567ca848aa30b155c31a5183827e101c28d45078a0e21da8c0c34703c234428bfc72f0ef545f60f59170a2f7392c3c751798c0e1d2a8bbc22b1c6608d28bac625046945ce1a48902a2e345c48b98ced04062f2a8b9c1f703f22f628b8cc87176a07f463a516f83ee07ec69e516d81aa041a8b5d1250bae45a62aa86c4a007002c8015167807a45962bf8178a2c70d2c48c51618b4e046a8afc00d002a03da46fc4db11bd457601f83a8a2b713f429d48df89aa138c46f51598b1e163426648e191c2137452251258ae244928abc1f719e9216e42d853aa2a715ec8a951558a4620328a9c22902f1454607d8114a29f093c7114f138dea3c4c29d514d89c620647b186f7095a04528a5c6991bad45261878e230615451e00681eea28b085c736488783ce15623e7c7cf110d3e8e07d8fa2906720cc3d95143875e11a41f851418286439289fc39901ea3c1a89ec327224d41ae7c484710c4641ac79b513b8c4637e289cc63d0d1144de16486dd1e7d216e42d881ca26b0b0c0308110a0973cec82551338d561bd2898c591032544be13686c6a25b003403c4f6f85923dba895c6410ed544a6320866ea24f0d3c1c151258ade1d82891cf5f0eba0c3c722c5771c893f261618fc8a243023c0f7511f88ca116a88ec04f1ff5446e6eb827502ae005400780b0a23343bc19987250eba15dc1a88dff1faa3e1288bc2c5222b09541c15015a02a444e7898de4a2230194063510f90521e74063510d8daa0d347bf510b875a02d422051098caa1de287fc72321fd441e2c58f5aa20b018c2d38ef8a2071dd43bc8fcd0e221cbc39691018b1615c42ac50ff869641ca87ecf5b0ee506ae16185a900c206aa87dc51b062243e62fd809b03dd43de01c8178a1eb1b3437a50f38b8217342ac50f1a1de0ccc392875d0aee3e147ea8776a1df1c94199875aa1db0df41bc87251f0a1ddc37186df0eba1d6c875c57721d317ac2ac50e780c20b0c29b454b8a961fcc1c550e1801a4382872c731061d438e3d38118a1c3029c72c50df8106028a86ec5d50e213ba61fe84330862052c77449b78c0226da6f1c0611bc5436e1c5816b21b31fd43d950d79a9a122462c50d58ba21c2a869c6590cae1562868c5790749433e1dd84cca19b15c46f790cb8aaa1b02864c57d0741431e1ff8436a18b3d3c29d50c38d2e1b02860c7310ef542fe8488156a17b0ebc22b50bb8a021062843c601210e104a85ccf4f0a7942de03580ff21353fde30e8ff6a16b1b5c35050b380760e8a858c517086942be1d68f16a15b13dc2e882d70e2142ae28e84d1070e1232854c3a70af210d26fcc4651bf120ae36c87108c1f20ac30750a78e4a429636c8772a14709b435050a1896a132409c509f8daa409a84ec5cb0ab13d2e0598f4b08bd426e27b82d7027142662c083a8a12f17ac31a50958b16197a849c63d0ec9424601d83a4a11f1a7c6eb4fd79fae1d1282ed05d1105411623490448f471e8c23f508d8ff20f22845c7f907893dae1e583c909123daa844c419210f14043a2505189c21a8c24f8385079641441e2508589560462841c515086d42060c286e70b3941fe36e8710a0fb) (ReplayFast.packedGroup 6 0x2fa98dc54f0aae1afa98cc21d017d040e15282ad020609da967c1d5259e077298bc20f25fd4c562be931380760ea297cd30725f14c4614e829b09994c3e3728778a61b088c05f530b8966146a984c5770af2127a983c5510aae18c21bfc37f1ab54c161d983f0a607139c8e753018af605e297fc08f01614bf60f28310a5f715fc0bb52cd9cae4b3297cc5770d7d4bde7b18fc8a5eb0edc22f52f38c4a361a978d1d7193d4bbe29883af1d4946d68da8f56a5db060c00b52eb86a237fa974c333222d4b9e03180c8a5c31c8c97052e584a60e0a971c35307054b861a5885aa5bb1c7496e52df8c2a156272fc4b71cbd27064e08688a5bb0c6c8bc52db8a2a1dca20cc6070142106296cc57922b94b5e1c38db09c230e1c70852d58afe1b02969c45b08be0ebc23e517fa41e45fc31852d18a661cc471d8310940b1aac50252cf809e064a966ce67093d4a562759294a597088c05852c983c20be224cc4e709311bce46082bb13a50a9e15386f2a4cf21443f15243858222da49fd24324ce24fa963c3451fde40a27d4c3691f521d1a962c643232240ac33652558d9a19041a29254a587100c03f80b6a583190c8c8902b204946463219190a57f3ea41b652bd8016003405b4fbf89da119c795428386de3efc14150bb89fa42ea95dc0ed01ea005a95cc6010e8d4ade19f8fef250d1bde27182c10ded4ad62dd85c71eb54ace647916f19e527964f586ab13c9460e00a848523054ac6302866c8cff356433f8d5aa55f2ddc275902325294ab66ba8d8108222faa955c0fd01b54aa607f805ca54f2e646d481a719514a960a0840301394a8e25e8483254309dc155529f8766017294ec33f12054a6e1f883eb253315cc1d45297809600bc03d46f99a3635a41768d928de71bcc25186f8a4df1354937529581e23d5a8cdc54f23354a4e37286df04e9499e19d833f12554876103921ca30f149c8c34fc989c63f2277cc4e31df147f61699266a20717c4881434986860d22756c6d51d5945ce2b191fc91c3237c4705163a2e6458a819c4d120653f6e2718fdaa083138c82042f78afa0bda948c7171e694a3e0db911c9def0e0477b521180b248428ebc03323ad46262719188a51b02540f5528b89de3f32246c4d10a3a1232944c4e509353ece2738fb2a50f1c8c19f9048a50b11cc32f52838c7e46ec3b452818a7249fe411927d90a219c293dc6e30dbe3d6c32887769d4b120475252798a36411e04b904690e31b344388f0ea4ef018c06352758632461a939c4e91ea14396192814306a24392938c4e51ea149be355847ea4db0b5427b8fcca4d707040ba52698a321d72933c2550ba2076a932c0610a6d498e0b08bb9040a2f02182c3050a354986684822ca28b1b948a24c7f82861cac28d4b7789d631fa5adcb5b16ee32340cc8ccca4bf070c92951f989d2126a8a2c1010999440e10886349faf041c2664eb9811e3ae270cd20f0c6217b43b9447f8a4a3f5c23f450588d2386217bc497074d0bd617b850505e942762df909c8e9f13bc36c91028e8f1d1c27e874ea03f180c3364abf89b6407a559ca8f14ca023c8a28ad0951f2afc54781f715652b4655f8a8f040a2b42749c03b0af23a4a548cab903ee2c1a539c5310a5e47e2536c05f019125c605a897094bf2a445368a5f040a29ca59ecb3d160e081454f525d811e451292dc6a10ab149662fe8558a4af444c2d8525586de3c443b551f3807247ca929c575007205d2928c591031948de3498268a4430d7c1874a6594ca2a3c1018abe9def14bc098815e95f715d40e4803302e92a46548820704062bea76cc0e11db24892572cae516212bae3c487b09533154c31a4a919522082454c4ae595de0d945834abb87ce01ea551cabb151e065c5514a93a46e2412131c2631dee05aa529c19515ca2a4c0cb81a50346294a3eac1e30faa0c82520c64914812ab62cb818c95372ab4575819715352a9e02a818a8c1b17943064a5394a62a9a527ca8f1576065c0d1819524422a8c9268a4e94a706340c58591009e294a927c04f03154936027924b8b22063a924c50b231d239e47d834d11cd491e2989245816a23c2921c343067e2462132c7c504c94906299835ea47f06241554349869224b291ec54f03e548ee0db804f0b2e063a91cc53306b948de2999235868a0cf449f523380920602918c5310a661982917c5870b6548b6333920ea457186c2ac5229812a198a913c5310a66199c3305225804a058a060c09500aa0302910d2211575488e27b8710a4432b340d28a8ea43f007c0b34ed58be2084476a521d8ace486c726860ca33b161c2b1919d243700940b352199cce0e9401a81dca42f0f6c73352158c921da2909c643087d484626587730eea165c1508192a41f17ac318520d88fa115a905c4e90d723d42904c653076a115a903c3fb08ca187c1cd8430a40b0eac31e845ea40715bc2bb8708a403091c66551ff89b244128f4c4d9091d20f62ae883ca3cb02bc0ab51dd97b2321c1038d3c9a1307b40f9808f0469326e2f8857b042a18d263fc0f109352f5626d8bd5091d2fc6428882297ab46fc4114b61877a175a4cfc5790afa1d824ccc99f0b4e26625adcb5b034e066c5b049c9939234fa5add1dd16b52726648820317c1270632a84750d2126464c789c1132227225e7cbcf19022f5c1018d0a979f))) (q (q (ReplayFast.packedGroup 6 0x4652a3dc5bd0e2151e62bb86c6a7d345949f48178a67f09b499f54778e2e1d2aa3ac485090609d2a39c533086a10cc2bc8f7aa8e30acc1b752838ed612a4941546f86c6057aa36cf4f220951ae1da845890770ae441d52f587f64bd2a34c06128d142e685c8884a8d30ae408c54678afa10c2a32c5c30e15506626e9104a34b050c19687250a664694a0c5393a72622d2a31c51d13f54e4604f9390a8c335d41e08d7e8b8b164c37445b98b8a16e2a2fc039278551760618b98a8b712e415745b98b721562a2cc0ff02714e7e9cf8828a8af0ffc04e545589d646d2a29c62f046551460fe8cf4a89f0ee4840544d8c4e10d2a25c0af27753b1676293aa94db027c53653a1866a4e82a24c5950cbd3c8e3928f22a88b12c42429445002d511e593851aa88b01ac9da544389061b12955c26b25555106a168156a87f050c0ab543d80da385aa1dc3fb08b54eee0a193baa8730c6c30194378e3a14848828e0d0e951fc63d087f09d8b12047628b76a86b0c741b85433910a50c67a7848ea23f0fec88f5207890214c41fd84652412481a7d3c5311f4d0e761ce849a9bf335b46c081ff1a01184e29883fb08ca48246fc861f0c263dea88ac2d12229506e1fd8461283550be6c9873f1b8950b628b814b086d50ae263805ca8531fb441a542790a240928edc2c323b53dc60318f70a84b0fec2309423086a18f4826542387f6118485e542187f619647bd53a187f618bc057875d0ec210d423093a0a83f14c49048f7aa80b145421a846f2743146428a940502ad481e90393a09ef715641f98f7aa83b1b941a98778a2131b941a99108a8370e448d78151086550667af92f30eba505c30e855509061a6471d8e1ea82f1d743ad861d0d894de69bc8432a117422c29c4ce1973a32bc0cc8ce0a503169c9405415897e03fc7bb5413876a1332a08cf590ca1503e391885ca4f749ec3ba540d8af20ea2a05c8b50586265aa04c1711cfa03d424f537d9e3a4df46f78758a80f13ec21e48c9856e0b044645405886e0bde01f82f6a807060c02e5401862e0db29ffc49b20463d5a9fed0c50fc92176366885ca7f700f40b842bf857e0b04452515b89b6456a9efc4f501e64f7a8adc7dd0fca3cec7a7915aa7f32fc433753f783064a7a9fac5a90cdd4fce4cf83a8a7e300f497d53ef8af215dc7a84fb98c863ee29e5c5530c6549f67c784cc9dbb015c76e513389aa44ca843c6ab279528ae29390868e8f49f43a34a27944e28ac514515ba2b64122854d0a908654fb625a8e28a2e745cc7669012a7d714943558f46a7d30e6c24f53e7863a0db29f2c56d02d54f8e0468406a7c3015405b53df873221f48d391c700854f7626d91049f3f14947cf53db87222dda95fc5251e8d1d2618c871d257e1d229eccf4122094f5e0a1851aa117422c4105343a27e4d0c95d53d5866e4f4e31380af086940ae2908f1389b63c4a7dcc66f20561102434cfb910d141be252906ea7a3112c26650bb8c0e028485d9178a79f149c3a5850108254f36428887491670adc16088b2a7930e1c9e453cb8a460e1c2d383c29ae712246b953c989aa148c24553c7a74a146a9aacb77255e03c49aa53c597c22df40618c2aa39f01d48e750078dce401a9e1c21325fd4f060fa9062a77f1c4c7af53bd90fa04e29ddc32902ad4ee6372835521814ede2bc83a08787137c1e153b582020b2c09c53b3866a4bca9d8c3570ee94ebe50186ab14214eb608080750596385a9d5c143065a055a8bcc527063a45e27d5cfab04994ea61ae8da09c6b139471a8f56a74f11ac830480f865a37ea1e1c48b101e383c717885f07851e163c286f4a74b1cc49688311274717ec20353a187e6146a9cfc7e706d94e768af8156a7370a2c26653998a9a197a9cbc4e51ead28165028a14a72b13b41d7846707d542264008f2721114e4e15d89cca72317fc20b538f89ca469c9a553739fd64dca515c38714554e363f0836ea717029443153898caa11ac9c3c7830a854e163288772a7071b943b95381870a1a8c938537f8ba61a2a71dce3b06194df62b785d6a5bb149c96e537b8d561d229bcc51702ad4696395832d234a3d7a9bbc6bd0c561d7a221c80708854dd62d3866ea6e71d743ad86b51bd54dc633193450282146a9b7c51902ad4db601c92faa1971534865534390c64d0a9b5c193076a165c22f53698b360642996c54d26593a5e0e98e9703b94d9e3558a0a9ddb022c77680b6a6cb022c9af5363842202fa9b0c21b23ad4d7e02580b6a133010484c535d8cea1dca9adc99f07413f1e7e380c6a6b300f40bb51038aee440a9abc54f0aa21cda9aac03b02ad4d4e06b8276a17f127c72b9309217d4d4637386e11bd54d3e34a86c10a9a1ba29a6c18b031a01642cd534b89ca3d5c8119288a693063c02c82a8a68f0f6c43e83a4a68b026c0f9534387663a928c2c55123094d062f881f0a67f09ac73b441b86660cbc05f4417882e13ec20d533da2a6055a99dc5a71b814ce625b84b9055549f693e8874a66f4ccc2bc851b0e6a18c298fc667263d405e1ec90169f3f13547cf533582861cc418853338af217bc31853318e5a146a8d4c02d23514cbe2f88630a65b154c318532b807a03da994c73f1b954bb625c84b725da0aaa993c3b300de0fba992c54f0aae1b02991d30723714c860258076a63f16a44cc531d8452) (ReplayFast.packedGroup 6 0x562686c8766a39301048e455878662463a7e6c6d91f9a1c9485386b10e221d742f5909cab0b03c42758138ab0702843038416ab030eb4220502d8c9240b2abfc33504ad10661fb84189f831b647e0557d8db25444384557b8a3a1484504557989b61b3428084fb10b555de15b915b06dd4f6618c93d906d92b5655e873f15a93a3e240849d0d72482c3ac803f1d1e4342abac6d920ed4146384870d213a0b62086d05101ba044408986ef021955ce8ac85daaae3097410581d8aadf17d4203538d9ec64e32ab6c5730e1155ae2a6858b0d8e1c227fac4f31fe90dd61ba8cf4aad3113c33054a791d20d2c47d4ce18ac2529a003c007000a09f41338547030131c66388cb10436300a638c223043a2efa0b0c16118e20684670416182c2069c6704c419882310aab3cba51b9a0f046dc55658d9a1daa620cb5307823102689cd1307822da28ecc6cd23b1558e31294f8aac315bc318555f872210c2aaecd9b1a16556e11d8cdaaab31c5c18e8f972091555ea3a8dd70d3e146aa02c0af2809555619e94009fd33fa429d55539c8e17c404c81f0aaa30c6450b554f922a0c64481554da2f6028aaa5c9072a930e1c4865547890609daaa2cf9f12193ee605a8fb8aa8754cc48a554182de3d6aa9fc527083154f61a0833d1231351e6a18d470cd2351272ace55014545162999144aa7703fc43655398b5627d2a9bd3e30a3554d61008c74a79715349e549e593ca27a2a99c6ab121928165028a12a89313342f99448aa6304041ab541581fa5052a97c5f3088e101aa96c46b04b554ae0a183071c7545be77f94bd23be1dca775c5db0bb21b747754c87990e45bc67655299ada327c0cb8cdaaa4f19eca885329a652373aa92cd9d0dde365a86dc02d21b5548e0e18e62a5fb005c919ce9925f91f1e32790bc84c719e4a884003826a048c266400180061efc0f18001000e098a001ce4b0f8e000a766c01f24663b340b355218432475a70ece1d2699547e2b382072435417632480b520ba1d9278bc8071e763c5c2548764aa3b0b2436e82a8a8db51b443b551b86624b92a8ccff70cee3e02839c71720e540fe26d903eaa2f4ff41b6551586320cf41b55513aa2640d281bd0370ab1544e39286d926ba3d143ac55119e321cb48524f9d8a4213749fe8f9caa1f0cf41b6550d8906434aa85c5550d8d54267a28f5eaa0f0cfc8ad9400a8631364338943110a954163ad95038e161c342c68fea9e630ad47984f338d9a0b0479955019b32327c0fd8d0aa9ff047406a80f6a9fb02bc11854fb8e4a3e043bb86e506ad519e7c78f80a0d711c4311875d0ec241ac28a9466a9f31cac195875ca11713641d6908aa9ef21f49a554f58ade1c2aa07c34b281d53ce36c8778a4b3120c287851124b153c62b983a690b307d431a46af89123acc42c86ae9d3712e414a8e9a9c3b0a5470e53138ae64c4aa77c5e703c5278617389db93c24a744ed4e9b9d36064402c84cca9db117c23b4bc18022003403d4bb98022003403b4bb397722f0410481ff176553ae014802d18b9038e06780e287c71c1c1f185de82d315ac014816893e709f44f94f9d856a3e728a8c2b522a153a632a8f8f21f93e0e2708f82a9cf13d475b801700da0faa94dc4f52535539640e8f3b21fd038606780e0a9c72e3c1e08d8ca9c30ec41f754df8afa4242a6ec4f309de11f237dc5710df61b02a6dc40108bd536600980150175535600694d4a9af104490e54d5812a52128ecc4db23b14c7e73e81770aea0fba8f7c8471d1347bc06249f38f6a1f14919854704cd2666744823102e116b698f89990b5a27caa69c69904e54f4e1fd846527a553460e5813100ed533e04a81f2a98b003405d51dda3ba5312255c7310a664f1a252c4a509560f22086c4e1095604341e454cd8bf207c2570d47515c1532e8e08f3d250d41964038f3b20c9532627182c10de9519636d86d70ab23c54a3254c78be217b41884c5388ae116c1db80b6977b13dc3864bad8d8e47e43604bab80663a2a011cbad00462eac0158bbc8047008c0138c52a3bb531c5ef820323b9531e102820717b153166478bb504124772a61c48913f553062cd90cea97f1c943ad48b386c622cc4ea54bd8bf207b2a5dc72b065a1d72a5cd36f0eb952de3928758a9671204a5954b59fea4bbca59c4830d8d44ae1a2912aa9630d041b751e1a3c20b72a57c6e50ef54196220843f09524192a56ceff0dca07cc2fc8772a9571cc43b954a98036157420894a787820e2aa52c3010cc5528e10a9300a17342e475654a186863e5c9484f9d86763e72856c6d9215943ee196872b21f5527e02781b7031d4d2615285550dc24d22a4ec143014e02bc8a4549b8b9216f47ad54998a4214f2435c6bb09d221aa8f1d1e305b9411e28b9046a5570c9c79c4145828a4aaa851c6e121454cce2119332a68b17ec9a24de78576379a88dce4322353dae2708f6aa2d745ac866502f8a6240ba782c2bb1e091e8e26b87a2a4eb149c93a50938b7a1c225bdc73f16f50eae2d580c7079202cc1d584a92126117aa4bc0bd1891508629994209d8b1cac0a180f11d8952562cb8f00a92702549f0549181e21272a47c1b904b952360ab842b0935522e2e88710a91315fc3635487859a1c3aa42c2311d1208aaa41c6db0e21520603285ab174151fe40e853ca657035c995547d8e56)) (q (ReplayFast.packedGroup 6 0x217405e853124f20dec12d92bd02be1cc412e81cd039e02f429893bb282a04e474ac4b72955212642492bd06f621746f980bd2c5e589412d91e508fa4b6c629484986f6096c05e85310b1648a43b78849015e052c93c485d86f609740e6825b1dbe4af405e962f016e014c8c484b70a8213bc276885d06ae0d741558783294a114c2c5961f109121768c484ed09ca13bc2a084b7257a58bc0ad837b04b6167c05e833902864eec74a82230a2a114c3ae94ab1116244c42e89170e2e24528c4d2bd2c5e02dc029805702b60dec12e825b0b3e02f42988339099a4564b0b8df302864eec1078e0906be4c4437083131c3e1c5439585cd236a222c489885d82b6462448b885d05822412704ce090892150ab17c011011639620b1c01f02c62bac034562d8a2a10042ac85710ebd58ae2889621ac424e0ab14c51b1cf61cac392835cac4f508c1bd825b0a62115c231815f0256047426691592c2e2122b12c37b0a32050cb0e5623828613dc09584f5275647949968848ac433e642a1561f82963a52b0ec35727060d72b0dc3bd21a137ce6f98356ac3314c4229830524513a562988c530b16146c2f98e94ac2f1b7436c835e860b0c1c1825615801602da75dc6e11d75584e110825aaadb0e84864956cabbf434c853481b88d640d229fc55d0b0e14fc40d85b2abb719f48c94e9b89963a6aa6ac08b29a93e562928f94999b00b466644198a4e1062ac5c09526bd560628f8de2a9ef00b4ac5547d89ca53da8b7c6e522dd384628f8e10a54712149514637840218da1c7c56d071d3ace36c95de8f8f10043e345698ad23aca37dc6950df54fde08293f6a08f143c82354218066576a92fc21b24bd47ce11491f2a747026c9d1540b8cae50827b8c4df1ee14dc62fb9370a58302d49604f9589aa3e52193c32728f94b1605a92c4a5a3051c96852a3897e4a8a31bc5e70c6d0afe15f940aa7ef01bc9fb438f805a0e3a7c3c7651f0e5602b08cbf11bc9583e36d85912445465e2a685550db616fc7e8cfd10d8d428e39990a2a1af071c97d4d2f810e3952666c56d232e1d9a662cdcb196e069c5d14c8d8ace059a642d0d71abd1abe2b486ae98db31b46978c85033e3232636cc6d198a06946664d2f833634bab06cb870332325aacec54f2b39582e2b3921eac1310d423d8395086d581e6038dc5040e32cab02c3bd0775580e4ba897f0d5625f2839c34520e558066e08dc50cd2371aaffcdd31b6e1224633476b8c920d143b5547f8db2197ca555065a0ca51faafec6d9295557ee33a8d56902b158440a55f989e60fbaafbcb7702bd57d679d9290a5c31b3426d92e0abe73d3c8e055f18e460cfc8a6c63f2ba914ae160914c8a0f1c7429583f70a0d57be0318b8eabdb123caf5c8290fce5552964c33d259157a6944916724e1498e05a80c6a1bb13cc16990dc9c2313447084bb3a4c62ecaaf3c6d9276157962778f6c9ecf030c5c74e4d9ece441242fd1330d56217c79392be975707245d54be78a22142c2664bcd8bca159c3058e4d243d2ede5db8bcd03f62f9a744ce890a75578e192830a9467190c51952df8c424b7aaf0c55f07823acaaefc4ef0e115776105926aabb7071497d55d987ea18f496955d7a5f61c22a45cf4f2931409e88284a3204d3ed62748fb4a71b45240f7855704e944c60e9913103b94df615a94b09e2f18fc78b4f338e463cca404c883101242ba08cc0fb023122c615a82b71161499e933866ca3771ae43ad411980c6138415a938d023138be392937c90cf0eb431f91bb20b1219603185a71efa21944338e2f0f4e1292697c1971a5d495628d842120c51c7e36e82cd0e3d458636e85d1059a1c42820c34522c13f6e1609254902703ec3678fdb10264102390c4eb01e246d238fc4ef2915183e336871f0e42183a941cf3b100e18fc94145078a0e461aaeacf970ed13da62708f68a73317ac9cc9096a983471c8b24e859d0a5302ae9c3e708f9574621a808b18a5573e36d85b70e21573636d86d72b99332e6968c8b032e332aae6c69121d61a3a41dc0fb1075542613b82a899c3008467051a5aa1246927e8c4e90e21110603183ad016a031c7e88440ab971b64279949b0e21441e36c94f3220e1dd2a88c6d92a22488a663ccc7184a08e467655c9870e3c92ae3c03101ed571601f83a2ab8704b438983eeab831374a34c0fb28d13ed690586b9133e3ed2a04c4692179474e8ea8e7f0ec13f1e73f94088f2b137403080b5018e1e543cd88071046474a7c1c0631f8e3e0a7d1c7251f4553eea7d835cab7f17ac33b86348127024cadecc53017956ee2159016ab73116433255b78ae64242adac10f003a01a2004c089008e0022ad9c4eb1ea156c63ed85b2ab5f00e4ad6c1f502e13ace0158eb2ab5707d470d49f3819e27ca0c0c0490b1206840c055a983ea00cc0b855a783ea475a3f8ce91005612243f855a5809a049403b4f7983723de291bc0cf246d1e2e3fa878b00d11e1e03487870f161fb43ed838b0c0a16caad1c57300760e9472b83a89deb1a0477a526b806649aaad0c03521a1567e2638708ab3b155c363559b837e4752accc1bf0e15565e2ab86388fe31fc40735595877a01e2ac9c1cb00f9564603182c10b4e0dbc3f087f91ec612962528f829bcf03ec6f352c9862e4b22ac7d2af0745563627986dd059a4372ac5c56d071a) (q (ReplayFast.packedGroup 6 0x26e49af9365024e025c9dd851b04ae12f40db82aa9373050c08085310272054c18980951daa4f8415584bd1f4e49e418686872ae126d60ec825c90930dec1ae835f0126133c067810100463f7c95e80bd0a2a0bf42a3815101e2049c79587fba1521b0cac787839b620e141f68d7d173e37246e083c10dde27d22adcdc50822301a2a3d2bd027258bc9af44cf82024af425b812b05564f8471b82fd2c5d024e1bd835f06ba0a1c14882930126057c09a82cb0252095c02bc3292896050c95e93bb2c5e4c5c05b831300ae2f9a049c37b06be0a1c1ae8543019e13b404940cf82861caca5d832d1daa0c4a049c37b02b6150c25a903506ba050c830835f050e0ac442e92bd017a0ce4049825b065203dc0ab944b262e0c4c1b787150a2a1f7422b8f3b0c7a1da40678a1881270dec0ad8543096a12c481a90610046024c05e426786de3c443b4409386ba050c1af8287056214c419c82e304a254ac04986870c7a244c067c9171fde5592049c5ff0cee115c36483f50a2a0c4c18a83670fbe200404982671212033c4dc953f1411099e4da89f92ab227da067c523070e104a049c9bb13ea27f450b8a07070e560a011c0bd0f0619ec34280230a8612d422b840326be133c95e837b0d0231ac8308e0707464e2481a815b1626167c42e833913e2212407b890d0126278c50089fd11720b043fd40938126552c62e409385c62e7c4e182bf1ae635ea011c0bd06f61e0c34086850cf631ac58992bd02be008c201845126be2d6494d837b0f0619ec01185152c3a02f43408685162631ac0598b5913e2095c1948909121a243c0498de501ba20a49dd879d013e0312049c48d106250bc5014023817a1e0c33d868508ae12ec298809306f6057c28d8c53012a022c26484b50d0231ac95e94092b1e4abc90481091626199c42e843b067227c44248e8b04ae2f0411983150652054c1ab835d027209ec3b195271eb637dc158855b004627944868f432c05008e01181f518c2359c07080cf0f3e1e843e288170f5e099c0b585490a8e192c65c4c6b87f65742424c0bd06f61e0c3408b130d86549c1ae884906bd2d6695e8531090241840af92af252a13d4a0486fb25852c4ea5d835d1be63eb2424c7830cf61a143408edf06f602f42e185b72c2e40d4424815f225e1c0c08082aa93e317442dd85c70d8621241ab835d256a4e0a424c9f118a6100442449f1812a025c1f985fd109353a42ac90a306bd1e0e1bd825b10920ca43c1485d8026005405b478386f6096c424821f044209740e681cf1dbe4af405e835706ba21744f88783096258aa3c1c0bd06f64af476f825b04ba073c0e688490442087c42e89f106ba0834298814d066a054c0ad851b0ede1cbc39687831c0e150c8f593ff202e4274866891311162c4c6358b4d17462d645cd8ba70822530a635cc6b19aa08ec6c14c6b8582043c4f28c6a9627315c5b6810f1a0127c61ae83570a62057c0a68153214254c49d69585254653c428d84370ede483242ec37b06ba0d5c05e851508a64e0a424c37b04ba070c0e6825b1dbe02f4424815110ba27c41ab835d162608cc70b85152705385e2b7835d06ae05242988e1702be1e0c71c8511270538e629891eb2c51385e0a4812b023a4a8c28d91591eb52c4e0a48531012a07cc9a285f92546146a4f8c84902920dec12e81cd04b63b7c95e80bd0a6227c41af8e1704220254183830103ce02dc009805325da0aac25e858d1d76146c22485431625385e1bd89f106be2174424814902a209740e181cd04b63b7c95e80bd0a6208cc2b78e171c72057c08e8ee10a3658a41819627098e0aaa770cb3f156e08ec5584e39829205440ad8f7506f609740e1825b046615bc298851b2c52589c1da83f29c2f0dec1af8149257a02f4298850f0a2a100c20084510626218c75d80d7262204ac0af8e2b01ed27c6424814902a20dec12e81c304b602f41aa873113e208cc189914b1c2e0fec2008f5f2ac1385e0a485312aad27c63988f1d012a02dc029805706f6096c0f38211017a14c4424814910ba09744f8850f0892283c0af812b24fa2c4e1fd85510b9615cc2b885cd2c5a57dc4848dc9140a40145018db0941f014c02b87831c1127c629887310a3612f4a55485d909205240a8837b04ba070c12d80bd0a623e64229858b10ba28343b786570a3651cc7bd85730b9a27c44844a0d8cba3c04770485d817a114c424814902a20dec12e81c304b614c41ae92290ede08cc28d856f2a1921261bd825d039a073c42484b1097e144409c815f10ba0d5cb10835c90bb2124288851306f6096c0ab820f062612c412e81cd039e12fc09c815f0446479405e885d0b7e172c92c8f992069280e504838713ed27c6240954b16252176241848110ba37ec2b886c490bb057c2898157090212c471c85432b46119c484954b163521261bd825d038607340e7825b1dbe4af4059885d02be280c424835d06be512c08093b5275a4abc25b916b05563d7c1808a0d013e24248f789f0941b588c1194a0386f609740e681cf02be42840e1825b017a172c2ea90b7213647ec05b953123ca022c04a809708fa4eac119920f08ad21261bd885d02be09740e181cd039e096c42485cd1c2e132ca988053289602dc04580952756386411949f1941a27c45018a0f210e2842424c8490e620dec12d944b0286) (ReplayFast.packedGroup 6 0x1b023c1c1cf04b91db6542810f14a119ae258930a8bc317843358bcb03fe2f62335c209040233b22f0cbdf19e607f469e4547a7e23d4209ac6412049033e2bb94b281270af44d040578a9a153c32e402386f6008c1af80931f320d5ca5584bd0e6202f4224853127ad008e1bd80931f32008cb0e80570dd602f4224853102860bf409a8f5f019e3914a5d42fd8902146a09ac0572a860dec02b80931f32008cb0e81430dd602f422485310a361b0c5a1402380ae02f40498449089a3e64298837b0a220bf412b825d08d611a40af810100460c141aa872b026a04a4093812b17ce0a8c2a3402386f602f404982fd04ba11ac0af8465257a11a495787150a22015c2268f99004614c41ae8df329f64514397872d000604ac2f094e90b3a4f84b1783152a86243c78d89148bc3057c080885d0a9a3a0495042fd90ba0bf40df81ad0bc212dc25c82ab060637d22f0c2fd0046024c7cc80bd089a4204288837b0bc20d748a28f5b02be05bca9645e185fa06b40df81c10046024c7cc80bd089a42042888057089214c41bd83050e560fcc0b7825b08d6057c08085478dd6057cac286c32a863754691823b19d50bf605e8093089a008c17e85470bc2076415082a317cd151e17e802301263e6405e844d21021c5402b8449257a0dec19c84b7097215040af82cb09ea13ac09581d913724f841ae94fb011658bc7ad83150a8e1194b098437070a2434335836d0fbe1f947938f4f238228449d789dd0a4a4682335c9eb2066279a2a3c15f2b1e11f434185830d46151c4a48f1b129d151e1b685470fca3d3c8e089568a8f0db43ef87e51c1e3d3c8e08961279225d217ec093257a0dec05e804b0cd604cc05e837b257a024c025866b024e0404a688511089a45141ae82fd0a8d19ae0af846700f1133ea55835680af02f4049844d1f32008c95e837b0672015c335877329563e04288851906ae133c235815b08ce15047048a0f04b609742f082a100f24204aa081d8899f14440af8fdf228a13ac49d894d12fa262418c939f099d19ae02b80bd01261124298837b097a37cc3b693d6899f52646f28a4888a7134c7c9405780460dec05e833901660d741af80570d96585c14e898b019e262438b852d110622143cd8f4f018e526402f897d1f7e056c4e1405786f60d740a1835f017a024c22480230a62133c335815f08d6150412d825d0a3612fc240845300ae4eec14c828726ca086c0ec466b86f60d7c0118fdf1225133e1bd835f06ba02f4049844d1f32008c95e85310a220c0c33581010006133c5f3466b8a220d7c298815f08d6119c2a085e1099a1c44082898b113e260c4ac807900c619045d245e185220a4c5f3413586f60d7c080835d028602f4298825127764a5c09a8139096212dc4dc851a826b0dec1af810106ba0a1c149813500ad114e42e92bd01ed024e1bd890500460dec05e809308a64e1c0af85e1217a13d4795840326bd17861bd80230126114c2f0885d257a02f433584c71be61b943b6929310921b240a180cf08024abcac78f8f0d861e0c12d825d065205bc4dd85828f0702f4049866b1092100c1bd8df310ba4a4c0118453257a131c36492af08023e3c9f0935f02861db436f86e302b61a1c76a92df0af60c4c12b831503b20ac419c890d1e86243a335c37b0046024c22985e110ba4af405e8f810ee652ac28a872d1bee0d5ca98845718a60ed40458f5b0cd61a1c96f85790aee095c19b82cb26de049c3c1466b84ba0b2c15581b72b0a1fea2f0d617206a52ac0af8fdf06ad114e049802306f602f432a877104ba17840af866b08a60b5c911466b89ea01d4795445386f617840af80bd0126195412d8455257a114c24092af01e213aca25914506ad114e1bd80bd0126195412d8453257a19ac05790a88cd7024c335835506f602f432a825b0bc2057c12e86570ede19642298023257a14c4ac789b493773b549838275062526d619481430a363deca3a816f019e0c4c3618ed50b0519ae1bd85e102be02f4049865504ba1dbc22992bd0a620d5c4dd90a9017a14c495e845301261dbc1bd865504ba17840af8357059654c44dd84550cb219ac914825b0046563c4da85ff13c612c49518139035a054c11949e38a36053493486c30f0526ee04581510296511428d49b586f617840af8093017a115432c876f06ae195412e82cb0cd6096c22980230a62371410e81d900aa47eca23466b8266527c95191448bc30dec05e80930caa097412d876f08a618f442e92bd0a6241840ad903501ee150c71b84b109da4d7c28d9619029a052c2f08d7d173e318c087888a8bc30ce415881bf046617fc488836f0fc621442f0866a9093131c3b884568127008c1bd80bd06ba0d7c049884902be418481a854309da12e425b84b50962050c42e92bd0a6203dc4da86c3214626e471b851b1f4e49e49f0840107461674155855905f6055c83182230436160a4dcd2bd06060bf4155962f27c126d625881430e5652ec9d58e371f4e4b2a2adc55b1b6121261bd835f06ba02f4298814310920c0c4da812b08a22c9c98844518a6212ec228851a936b0dec1af8101012602f41ae802310920bec4dc83030532050c95e8531027212c4b1781571f4e49e4058822304361a1c4da49b9a57a012c9b281271cb121261bd835d02860d7c0808093004602f429884cf1092))))) (q (q (q (ReplayFast.packedGroup 6 0x3e9c39a83f31ec2504a788cead1e2252c2404c649101248529f7c48127de39ea4e5c9cb02fa2652ae6ce790c65571e1c38d8ca47f079c0f28559002e1b9c91f55b1867e24ea8e7c4f5239d568e3518e10a5bf1b6c36b92deab3f07ec6055589868a0db23b5cf970ed53ebe15e8faeab070b3486a5571859a1c32aacced7055538862ca8e20aaaf24bc1c38930aa8f552c484436b856a0daaaa0d22b087210d41c990669ed7167c7b546c988c61b22751c70d1d461c42a9fc345125554d632083450e2e5752a96c641068a575260ec25b22de078460e550d8caa380a8dfc63d237d54262d583caa45718b491554fb870e25622e3c54d0b8e4b3aa74c4631ffd0a161288284a9cb3e0430c8f8ea19f0b3c27b86d90a66173c3818f191f82120c86782709d1708b47458230a19f004c07e90cea9bf08b49b682309e533ca488254d1a40648de35b87588f9315543e452139eb642928a8c6a328cd3f9e78e851122b11f2e05a92128f93155c32f46f786820db2367c2b51fce4542142c6210b8e1a42141d56311f905fe27182c1068203ec367811906de0a0c3c287dd0fc21f2c40c8f63050a1bdc8a8946902fe157c3e49236a89b11c4a2647c9ab621f22a61c2b7296142362d48fc9095a1bda7dcc3ad1f71291e20085fc947b12a4846411b8b52046a51dca3d0c92190451d4a3d947a291aa60c6d91c33480c70c54519ec651a2873c4ad21cd496e28a8517061d483628a875aa277119489d899f241940b692d868d205a0feca28527b8b161c42816c691086240b421a50eba1d649eaa4fcd3f06f63622a39d4bd21493e3626d8f8ca8e30af41b85467859e1b745de539fa73e14f2a32c515086551461fe8664a88f0cc4a22c62f1b0d3ef61a0817d056651c43ee87e50f963d3c7de853aa87b2724a08d25d190d4dfe237937ea3b757343854fef9f9212b48ed4f31885608d21b5c34309ba0dac7f78f30a7fb53946ef4fef89fa4ff27c6cf8d091d3e1e6a683c116f93cd63248f8690073cd415a8fee883310644019178a7af4e8c1824a438c82190c52153c9a746146a1c7d589071d3a2e01c8e8a9fd32e3c64f81a71b2d33fe5f98d990402342a64acf150ec131de26e8fe8976f31dc67f8bb703f2325215fc2bf13a9024e15f88c3012627a29d7d41128cd4e1ea6f8b76a6cb33c464581f71a714c7698091650ec14c2e25a84b70b394ace3958312a2af34fca288be0991f03640834c879a7e455c6484c75990e4acc64781ff18e94ace643820525654bb60e39252a5b7023c77892cba99a1d72961c5f70cc94ad639594bca5474a6c22b52a1896a567a94dd05321f2116293ed14702e9114e2918452a4f3003497d52699dce52f43ae525b8d1a162c34852598e4e1ad43ad524d926e0d2c4c0520d8a2a48247f546a18dc2005c13786a0a26713dcae78f1528ca2ef2887c4eb1cd52bee0198afb22ca1c2a735ce1b221d07b60f681eb0a9e39aa887d4c11ea13b6e36e8fb705592f2e8878c90977717ac3398eda976b2eec5da82072a692ed65da81fb179517768ac85dca21f33d40fc8be0a203356c1038be0a02316dc78a41f1a02207c2842c57f21ed40b601d94f0a053050c18848ed80c623b280cd10f1bbd2f5631e8bd49e7b3cf47564ffd8a3246523bec5550ef93b3e1858ecf06213fc6880901899e73c8416f4bf781fe50f25efc5150ede117a5e8c0b520592eee6478cf303f22f7a4dfc5250e2e0b0436686ab1fe244ca465c36d0fba1f9479d8f4f204d0a0e1a0828291630d147cb90288677249c19d893a828f07bc87c81ed028e146a1a3d53d12360d1c49648a9915222c463d8201177522c610381fb17a122a65fb8ca503f2343a453c8a9114e232a457c8af116226fa63bcbb70402081c63b48cb857a0acc46549ab89e61b647fe49a9a4e23c249cb49a789c21fe47b1908507891836334860c915b1594013838a9153269c45488a71159269e4d489a7057626aa4d4c2b5114e26a28f7c34512b947062bd821d24d610a410e8e651c9e070c1f841678ac6069c0b351a38f1e392c74e4a998a9a2a62713c9bb08ad175e2b98e27099a175c27483a6a313529492d516b89d21332471c291099923862ba81c30bb5237e47088df09a2135c471512f868e2402880c72d0e621b94081941d0b2e063c00981052a110bce6c482f31ac143ae396872f0ca2468a179c2f31a1538269f88e08a1d3061415650cd82023a14157503d89d240f2843c3b1000540f681e86bb0e1141a67068744a0c70b2478d8f6ea07b15cc2b88f50a00b003c03d4f93858223127bac33d12053cae36c84ef25163c6e2b887109dc306d469a4e45867a24ea71cc4e5236938de35d93969c2f0cf44474e099cfa15fc5d6493d867a24f26bdc4852a8d35ce23183fb20d23ffa6b3c2e51c6534f6098807c99db0f6c81e4b39950e2ce42448b16915f0b0445888ae965f1cfc5974cb989064402635c73f16852c960ea8c6d131d2c86590873f1649318e33a920e82d715ac0b54c61890643aa62ec73f14a12f06333931c96b312fc2588b2782a204e2589c1c71d15284601a940c941f158c0cd85890b65281e1de807c9377162c4dd49f7825a571a4f8c3bd039604b403e49e3890612042b887030d89277628981569377120c2b790e8937319dc4dac5eb0cbd21260db924c819f1d5c06747fb8ae2) (ReplayFast.packedGroup 6 0x3634b168bf28e3719043218a3e827704ec38d8749127a254c0ad892c929b23b44498065111124b67c4892d1b2611ac4a64953927a1d247c4815b271202f461c8939129b02f461c8e15129a1c7c03e8b8f11db0184476494d817a30e470a955f058235b405a80bd187238544aa80631a7e564c5c74939816a25123a4c7492c6a057c49e8fdf2a4e34fa3a4d63502be252449b8961127a1b943a5833d0caa3eb46c48d3f270625fc01185150a32149c82293550e911c6e0ae924d02ba1c6a499c2411a1524be03189ac91b70e0469f47a580ca236a38dc13b0e361e940ac889b12c21b6437a85d105a6437412a882b1382255c27493b72b8e25d238dc15d0276056444d897d0e361e96a0e86550e9725ac05e892e8e37249415d8d6d05a21bd647a8061171e23d4492924f0f4904ee09d871b12a6057c37a89051266245c3a589029267241427787250db2402c8538d87297e534431e86b110de577c05e896d125f02d461c486f8672253237ac13b0e36254c0af886f125a1bd4b1e8987113a24e479989828deb1bd44c595b123791bd64bb82c109c6245c366887b10ca0dc437a892f0fba1a8c7038f3b0eb624cc38a906c92ef223c451833f1f2e4a1a4a5c96329f625da49ad557126924b64a8892d06ba0d2c6c4486f82761c6c4a9815f10de252c392875d16062c1c49e8a391f424e0c685863d1c32260c1608d3f1ada008c147904d987238be11c8cda9c330ce4392875d129b0db43f188512099252e392875d0bfe252c4a1894d1c0e4b144a2494d9296253471791e7128121be392875d0bfe22744478891127a21bc9c1495382ba254a4aec96712f20e1c4ae495392a64932525d23b19b528e62f889c5a68a262604c81f292a704ec8788339293d1c6e0ad871b02b258d238dc15902761c9448784f10a861d74581893d270645142ca871a927b0d1cafd486f8c7a499ca87413b827620ce0ad890e8e970cfc8de471b8bd658aa09dc13b02ba25fc49b897b12c2292c4e388751b32214469f949f204a4d8c11f8d0a8a0f02fc4e28d988a0311f46c9433b912a22641c38892854f1aac153413b947204ec488815f0a0e140449e86011b32386419d86011b3202fc0fa8d3f2632327c70b85270c020b041b887df0fc21f8c4008f2710323d8c42893cf25721d2c84686710ada1d9c352871b0b4220ca19dc33912760cec93a930f10ea18f4a1345018a0e057c6c48501114234fc6c980230a8230e443789892b22256c703897090df34fc6c483570db20974166958d0e22256c0e795ee8a0318042938d991c320db43ef8f2724ea4ae43a5893b0d561404b1189348a0f24c419e8d3f112a057c6c480231872141c4b1959112a6381caea45079b1234fc1ab815f09de1b6412e82cd2b1a1c44b1f81cf171d04ee0af8b01160a252cb208943129e24b44488d990a4e1c748c38d9310de1504b22813b0296141c3d48bf3128a102c2338d8d128215e41d28063006a2e3ab22c94b2c8236645818b071cf239ec9f795610aee367475989e4aa6b11dc6c94e198db213bc70c4a39947254d469f56438a4e51dab20c9430c02253aa9ad5351b3202fc996822326324d8c685835d141a362411f8d9aaa6b54d4b1e91bcaa6b0d746c49535145a253aa9ac601128654d44b3563f92a6018c44a563d9296261c19f8938a37b0d746c44a3982ba28e2525c97f230e258251cd24d2c6928de6b68c9f2a52068c91d8b8e938f25ec3008960938b271452591bd1471271651b89c70c022712b1ac35d2c6958ee2a885570c6558e60fa825a946f180c3038a36949f293c76b55978aa2565a926d24d293d58de3038c0aa0bf13ac82f8f56ac6b49346c44a2f8c821924517488787e6221a893c323224d131e23484c725dd43a637390e891ff0d1447f5633868a245ab18c345130158be1ad8d709f1b05bc11a474992fe580c3a44aeb803e01a45758166984b2dc40618c248e8f00343a342b7856e3e32b16c4111b3158ae225865eabf70d5c6c4540584220c42433c5a710cd44ae90881d890d337aca7c474787fe42a21e1c6ab0b4e0f0c1c284310bfe1d1a37ac8690de9219e31f866f1096201c79d88669f5744ac3208faa910f221c188453f8cd214fa357c627280900ae01586ae9d9b0664766552f8a1e54baaddd54312254e9628b93a48c1b157430648a786c6229a831c6dd20c53a6e25f8e9a82cf007c0b348ad882222b2acdc21d2b35438600890e0873b13ac1ce5047807656ea3e3c4690f8d204e284904689bf138c409410d89be043287dc14321f5570e33b95fa825f04bcae15577868a55daa0ac4c528294e9628793a493e706744f9416180be0582b14cfb9112d5156160888aa0bf1a64a2a4a2d868a0cf451644c7898e1b8482f55e9856e2402aeac0b512bd562670d95e8aabf02d44b7476b857a26ba0a2c0eb0289110e32483452b121dacaea87dd09521404221510b8c92442aa73c62308de539caaf54138a621b9ca095627889a1332a73c3ff235e0e4423780eb29cd092e7d3901c82f705ec1255625872210e2b11c60110023c9c2099381a7024ae2b10c679105555ce1489572ac3f3d14a3345c389d21aec2e18708aa7f0d04a9f439d81e60e728c6c30b231a0c42401c3431005232e1a288caac331d243518708abef19f46c955d18caa4292a58c48110d640de1f99036a42b)) (q (ReplayFast.packedGroup 6 0x366c2a48b03160e08ec66d823f036e3a045538d890542166a2a4cd9b0a0f090461c4501abb648ec826440d842210349b1438b804e39541c544af993e009c1de817d115a081c3fa879301460204041935f18710c0e69f8b8f17e6009c04280010a6a2c0c5838303095e08742bd95bf0a021a0c98c863520ea17b42f78e790eb611e40a081492b3620bc9698c5b27c235b46b08cdb021e27cc3cf80e08a03087428044af86062e3c5f98027010a0ef46cc8565082222b43f987f510721e4c25781f50402342c7308cdb0a02141c6cb81a10b12030c2d98c390cd2414c6cd45078d0a070c12c4501870a548c1f644af800214d406180a31872021c6c98d0b2bb6008c7308d9b1b12091466d4303971e2fcc04283bd060636641dfc3bf1b25103683a8ee6877f000429a80c31872576c76a8d9b1a16008c11f8d888607327c5c78411040e33347f4819919b60a8e0618edf187102160428d3e827b07d498040d18b16072441240858546141c1518667010a2fcc00085351b32364c342867d08ea365c6cd85e5027a327c10380d11b1a00d4ac7902300fa41e483e825104aa072c3a589b31ada4354457413d838200cc03e807b00a2012c22f8517024e055a068cbf329ae06940ca8d3d1ad902165f982a30a92199c00085351b261a1433e8d9b010a10ec23a40858bca365c2c3855d171e00045808b05060636347338c9f1fd2081cb05921d179a46743d587b10f66147c20691ff09b20efc40b87db103a208432585b10d9a1c5c97084af0f520344042813c860717942c3855d003610441e094a90fd61fcc2a58817108620e432586090b6616bc366852103521a9478942a3800214d4280427f8af242420bec4111b260f6c6c6413b971e327c7f481990ade3de466d408984fe404a000c17d0002022469f815d04ad02260be800102760a8c69f850704a6056c7c4807d0cce0b946cc80890606342c31b8b8f02b6327c7f481a30d0a35b481a82e28607082c3df8fe8811336640ad8f8900fa2e3c33382e50606342c04486378436399c5f986371b1902266cc8d0b03ea056c7c4807d171e0b9464f82332c1602943d587bd29de022461c802327c2362411b8cda8607366412981f51f12050c5818b070416083c64f8bf302ae582c3d887f30f7e365ca548d8d2b8a418423593d71b120c0c45847bf8d0a364a379c15118b50a8e69f815d04b900060be813b05460002222c08b18710a8e1518d3e860758cc9c4830285473e240a182e516062c1c128825510de1bcc87d84451b321a0ca63863920c240d42bb82a2888b26cc3df8d0b088a080461c8eed17e51efe4d98b03160e0c340478bf3040e1efc4a0486f84a23e2437985491b12050c4378d0b06221cc48f788ff03f61efa437cd8916062c1c18692d1011e47bc5f988ff040e1efe64f8e6712791bce12882e516062c1c011952b1872342c22285499b32141e3418d92888b141c0fd8445193d141e044819529de08e43df8cdb1c9606e40d681b71b2e327c5c7855d243d0c0e39893c684cb515448940019a7e0004132817c854727946ce426582ba2412000c13b02fa05743798eff0002381c33080bd1b3630e41328b03160e4f5c49940019dfe0004132d6331b1100060ae825b03ea09ec0ca814305ca2c0c583802318720a8c28d83050e560c0c6858d61088a327c1328d8d12ae4cdc6cb8d990ac6179c0004445835a38ba132c56d0ece00043d5854904c90a8e0118c392a6a096c0fa827b0a0e35b40ad82a310de13bc36e8711291e252466d42a384b607d4a9a80230e9630e413d850702b62c0c58389531cce255c83e81d905460a846c98541088a13324abc5732b6e3c240ab49539292336ca4781b7125924f60e081c3125921be92189f48e9709ec0ca8045020a060c1db8cdb00ba073c0e08d9722e6327a379c13b02fa1d2c43786f31c0e22c605e8939187121be1af8d8912360d344a846f3aa6a04ec0be874b02b6050c5818b070e62146c379873112a51bce43782dd1ada2754379894111223fb448d474b82b6050c5818b07127a1cc428d88b11c0e4e949eb83130e9642942ea8eb32ade005476848b196062c1c0a1893d0e62146ca9a88b112a71ddc83b8447096e150a458d535127a0d8c0ad8b03116125261238d9b088e364a49ec36306be54fc6c448b18e9621be81a9617205d1d2e1b182dd116635b2283c1cb037e07340da8b8f193e365c66d85630b123b320bec13b02fa141a37ac02f02ad05f669f86f510de008c0be8eff18720ce40af814316062c1c4b0894913020db43ef8f270e9625fc39594bb2ac638ec33b8d0b0482366a3a5c52711623c3c8a8897c82fb21bc1af91a50672057c0a189610e9625240be950d06da42b49aa89570fbe25d4b0187a59c1e114a37ac25502b20e043d28d6d0dea44dc47a889b058625f237ac6f5113524be2278e2482fb23d45818b0706be24940be8cdb155a3a549a64507827634fc497886f0046141c61c486f9b122524b1883411dfe2492283c92f0a0e25ec4a4886f1b3252ec4e3897e925f34fc0ac8507049e0e046b6892f257a4c845c788f5033a06a466d8edf1b2d24be1c0949f0a0e093c61c88f5047a09246858d9b041628da283cb03160e41d428348ab83ea02c23d2c7a500fa2e3c030892e8f4b01f445587a5171d24b6a718d9690df21bc10889328e93) (q (ReplayFast.packedGroup 6 0xdc61c8ed501bd00de01b8cdb048e366a01bcc9f010a00a400080df193e00dc0148d3f1daa30e492e8bf31ece06dc09bcd930d06096206fcd0b03f201a45f94085993e00a40008409010a365c2b180df1a1604dc66d819b00d22fcc0bec3e322f6486a09bc02902fa2e3c6cd80371a7e06dc4c781a51ada090461c823f026e2a9a0bec0010812059c3d887910fe60f8c670817c81bf327c042803701be00a20becd8d085e2fca06fcc9f1b2e0004204925d1cda2fcc04080252346028a042cc9f006e00a469f8681010a037c0ca825881bf263c0dc955c810b34fc0148681193e00dc0428849039e263ca94838104bd02160148d3f1daa30e45c7840d00520004034c42d1b2500de0148d9b1a7e000420481f5044608443138bf31a160f8c3c78e4b0482557411f8c391b123b7c6cb8563243606540d283771ad900a669f8d99005207d401b80691a1607ec978406983ea475c0fa8d9916062c1c64f820700d22fca01bc02903ea366c6cc8d3f0002102406f80851a1608045f9803924be365c2ae83d302fa00da1e9ce4f035a556a042cb8f010a2fcc2d78d3f16062c1c2a440df993e366401481fb1a16081c5f981f5010b2c1c5818068806f2e3c01b8d8c8053366c6cc8d3f0002102406f8d970c1a21043f78029010a2e3c1e9955d03825774105857f0b0236746c68e9127f6316a1e9c03303822c0c5838e61009e342c1208c391d024c8403d924f020213d42cd40858052366c00084090c1a210c3c888410fde34fc5818b0719c236341e98cdb048e364caae82451872107410580851b110f4e69f8001081206b47308e4f1a16086c5f980870036028a014cd9b0002102430688430f2221047258d3f193e059c5c780291a16090461c83e317e60f4caad43e3804a3ad21e9c1b7009622fca11929680530004204860d1082392c64f8167171e20dc33483d319b6066c507951f191a091c3b383bd17e600a461c8d8d011e316c0258f2d20f90f4e64f8167171e34fc0db8efd05463a7c5f942a3841e448206fc0df1a7e366c1f181c30416398a06fcd9b1a7e0f8c64f80011a7e366c6cc82a3171e037c5f98025039e1024424958b1872020c0518d930f1e0f9c725807d2a3e54a40968e4918b5037e0e783d31a16141c02580df1b250f4e5818b07041e01a2151cc9f1b360f4c5f984450546336a222cd3f048e091461c80231b110a8e1518d3e87a7366c69f83d307c7342caae8edf0a0d0f4e69f8b03160e083c1e98cdb048e091461c8d8921f202121e9c08f1a7e083c00081b9131e07ac92881a31ada0a3c144949c81a339f46c6400987ce0022058ce050cbd0216182928c806f538c6709429077d007e1ec8e66801319e40684001800202140048d931a7e088c00f802f0162022c61c8091262e342c29a868308f24b4c91d8e2e803f34fc111801f23e615ec0d695bf00724f0caae401f9b26327c69f82230a6a1a0c00f8479261a2a6401b85eb2b7e15dc3ad87250cb900de5c7930d07c6365c11183d30aee267c6ce875b1b1a1454969808b016200dc62d816921b257821e9c22316062c1c1e9863487c7088c5818b071dea0f4e0a58e78860719d484b4137851e3622004c0850002002469f93610a6a327c1f18d93032a00bc5818b070606365c0d2819b1ada336cad2928f009e04dc03d936907a60a5e14b84cc87c7366429a8d93005e4c5c68581fb0ace0c0c6cb83e3077a0f6c6c685010ece366c3d987db077d0f8e01793171a1611f41f1929700f630e40278e2e87c700bc98b8d0b036e094466d80b104721112181c6852ba5037e0178aba8013021400480df1a7d05f60ca817081bf086c01c93170162342c0458c391c5e086c01c80b1002206b40ba854d031d002604280011a7e327c6cc8b03160e00240fa81fb1a1601a6047830c8013327c2b38b8f0a6a2c0c5838d93003e582c00487ab0f66411c01d88170f021f6c6cb93171a1601a41de83cd077e366c33e95db08f230e42238239047a336c6c485970296209c28d8bdf0cb901a62f38d930a6a408c23e84751b3a199c33e843b1be2366c290873b0b0e0efc2d8864b09b208fc376885a803f327c5c78b03160e06547f4819903461a1466d8d6d08f211f42c883e31d360ebc0be84cc801336346c98567171e007c29a87670f561ec43d987890fb60c0c23e83bd29ee01a400680ab006e263c62d80df1b2e0efc6cd95db0c7630e40048d0a877f19a491740df8372073466d8d6d009256d2034cd8d1b2614d45c785670ece1ecc3ed830308fa0ef4a7b87b10f121eac00f8d93262e342c6f288290f3a14d423e83bd013e0314004c047001201a406f86f28607199c342867d1b2e366c1e0922e82fb0a5c9a6408582fa3634181854b01090c0e1818d3f17e60efc5c745af818630e2181c17d1b1a0214181854b87b6364a181cd991a7e05f46c68bf3010a0c0c5c780010a6a2c0c5838d93081a30e4aed8d9b0a92342c11d8cdb035a39f22a4c20b012a0c32206c0c317e50c0e69f8c9f040e2e3c1de80010a6a364c1ec8d971fd2030c61c95db1b3619a48ce417d9a7e1034181817d1b3212be2bd821d24d505f62068303010a0ef45f9817d1b260f9c6cb95a7115a1fcc4218565000214d41c5860d0106366caed8c38881b34fc5f98085060612bc6cc80010a6a2c0c5838d930d060f942068d0b0a02) (ReplayFast.packedGroup 6 0x11c483087390d8656ec6e44349927e0d22454cc33115227b40aa8471062a286458389eb866a2f62454c155115230dc19a89ea986f11c419b8bd991fa188c21c8e1b2c0d22a60aa831511520cd45838a16915311c418a833711fa188c4548bd92b612d3e3218440887b0db43ee87e3100e214421e866f09f6167cb0c4a3d80c62e7a432c37110ca169c51e87e08a4b14945a74c33865a2452612c4e510fa28bc03c4b51a22616d2454c4350872391c4544b058ec658ca471c8e3142928ce5a887de945f01340288e2a90bf138c16093eb10be21dc25690e293ab4e4c4ea42a7854e2c1248dca2f14650d261a48950822f169c03181171ef90d261a4891a878714941e14c218c023c9c9c08c20981f0cfc38b8c0e9843200479393ce85ff0bfc9e44c1f8c02590a31fc71711fa242c301863f203e212c42688071e763c9c3b294770952501a60bc5530aaa1cda607d14d112d2fb61b686010fbe3c9cb2149df83ea0cda471c9df0e4654b2454ce1b11510a4e14988e2894b0b042d3806309492f661608bd390f6240a263c397098d02a61ff80a928992d7e29195c896ab4a1c7c894c896a33c9c8bc44198e2e23f4484841912152d3e29389fa960f3e4c4c6887b13bd2c16292937a88873854221889690e321c45aa4b018482091c5af487196a2066c5a744d58a4a1aac26a88709577311c0618c0492af2f4c0618c2091ff3bec2cc804f2496493c164895711fd2ab60528e1302a246b2542c54d15090a5e24b936e852b0a5414b4a858aa618e2525cc9d181e090463c4a3f92ea484a51bc4830e5a27d43ba4a1f827e146a469c8d30576287a4fac5330ede192a4e3c0d904e127066c78b8b0782362a4d9c03302ed051e2f881471dcd26b6008912c828f1cac0a34989a6de1d6a1f3cf8f07cd261e7fb8f8092eb15dca7a496d8c565392103c20717e524ce499925092d71a5496a496182624472499c5912496016c49949579fbe583c0c940b1834e02c24a9c1f503dd132e265942a90db0dec5f646ff877a11f21eac04d10d901ee37f87072b4a0f5403d4949a1061d7249ec17302e2153c8a3493380b23baa47fc71109e601f2470c5751d0522fe5528ae304fa2b6a3b6c76d15c508f62c0804102ee09440bc411f917e047c60b8237183d047e121823d197d035606a811f01ed22fe6198cd70472340a40bc8171b2122c66ca8d07048230da420c587108122be24084e91c3a1c42437c18b031a004473748499bfe52f43bb4843abfa51ca420c563034e495c0b348398dba0a3c388407f80fe22fa41bc48122d5209666c8cbf0482305a40bcd0503f632623fac5f72129179601c80af0bca1dbc3a792ed22ca3aca3f7c14b0be618da3dfc41107151e3e7838def093d1e266128bd88ecf1a6c374474b8e02133239dc6b31e191bce9d193d713111bb68af86628d9315542c9956a8cf74384a2581f28cf3465c385464b860a4dc231dc15129662eb434b80288c6f4f8c0144635a45217dc9a295b88c1b07542cb92ce8c1305449c745e5807202bc0a592548b630b3483f440d8ec24db420645af90c60aaa2b3c0af24a5152e36484b523d5141e01c8041086d140636e82d8827702e409d8e86888b12f42888772881b1d849f894b887cf167487e43e3a1320f6483043e18a62112418294ce87a71c2c85286d90e5a3f4203dc07b00fa13dca9d413b80a602e2070caff15e2122454240d1877a11da058c3c1199902161de83a48053052c28d4009821e0382000cd3f00520024000821d0cee034466d8b07160600dc6858237293e096a000c0291a7e00240008c9f010a06540588b8f2476336c0cd8d971d420f9c6c940df83f20f8a058cc9f0bd619dc02f81991fd204ec66d858b1dbe02c2042cc9f1b2600240148d3f000210245818b07085210b46c68bf3006e342c0fc83e322f61d9a01bc5eb0cee084477381470e561cc402b86328013021469f802900122e3c6c9923b19b6070433e8f99187200dc11c8d0a806f082c12c40099b2600246cb80011a7e00a46cc803717e616bc7cc8028810b00246cb80291a7e327c0428fe90336292a042c0011a7e00a46cc80091b2e00dc5f98025040e1024a8f87b10f22028c0418c391f32364a01bc037193e086c068808519b503460d695f704b100de0348d0b03f600dc5c7923b19b601a468582391872012c45f844f1b2500de20481670f621fcc6708d8d0856364a004cd99005234fc000867b0b1600dc66d808517e60f4c06f88e1001234fc01481950aea1114685858b0cf623841de80010812006c728878f0fde22b406840df87a634fc0148a37032a19ec06f43d3800234fc014803719b602145f9858b0cf636641e98c9f0aea070c47084451a161034004cb8f00120f8421c440d8002102400d840d0f1e3942222c20b0bee49f2206c3bd0fde22b46c683d91b250f4e0008d3f005200dc66d808517e6162c33d8d990812081c012951f0f621e441f180a31a16020c7128c39089e3ffa042c0691a16021411c8c38810b01a40428d0a826f073406fc38104b9021601182371b1101a62fb82a2806f00a42c58d3f0cf600045818b0703722ab40c7801100b60164775857500ae3bfc3318259015e08ca014cd3f000200a401b84af171e02140348bf3018630e476a955c810b34fc0148037043a06b409b4037805234fc0008c9f010a)))) (q (q (ReplayFast.packedGroup 6 0x5543ab86b905fa391c5da8303270619f412d430385ba22cc5db42a7854e056c44542a7845e0cd447e801d0e4a0a9c18a8337075a13bc36c9035214e534418187590d62544caef8476875b0eb4488891310ca241a1d6c90901424e244848913121a242c483954709c6148c0318f24866f08bc19a88fd054e3e2448480a102aa24443028c0b2c262f82117c4d7075a0a9c81a843d09aa11dc277801d298205540a986d9090240f424d9397205e399c359833721a64294a7992130a2a1cbc1da845f07c2008c11744d7854e0eb427784d5122a007436c956d087a530448489110c02552c6db44d5887a0eb42778e07017a2454153801d2982055436c8909122218046ad8c0b189a097406185d51746110e0e58710887b241400e93891f120eb40a984ef0db2056c153852f062a110c240903d09364e5c9a5947d070a399c359800b001a003c78c9385027643ac3888f4d06720ac421e88af129a13544448e1510e1135626a8955134e3f9226ac3670fc61e6c931444382b6222c00e90351f120a9c484938912162434483954700c6098c26b8f0b1d661fdc35187a4875b0eb400e82a70a5e120483084e5029a054c8da85550aae1b7c39687730a36111ca97800d250a4ffa1d6c3ad09aa1b0c0ad801d1dfe110c1538329017e056c00e8eff05ba22cc4f589b71b01135615389150d860cdc48495bb122218046af82211ba5110e4f28b4e875b00740ad83ad05ba241445986c310cd0eb67c4815b1dfe241c489890d1116241448a83ad120510ee2a691688833477c42443ad80c6217a00ec15d00390cee8648e3f0e15089e71f93b70d2107ee3ff8412803b24140fd833511fa0eb4050815302aa0cb40ad8227127e1062004c01d0011089e47e80a1067613bc15386dd044e199c3028be11816097c3ab9570844f23f424e903508762434050891108d61c7c22188a51176089c45b44438a46135c4a6890b2a8e3c94483443b9f12244217fcb1b1676104453c422789a601945af41fb83f60eb40ad88a3044e110c21d82fe8887056c448443b867613bc0ad8315113a307c30094a110ea21e444688510fce1b743388f4906e10bfe0ad88c4844f0cec0ad88a302b6224481a846b02b60c5422141fb875a241448b81fb062a089c471929d17da2442113c2a7065202fc0aa8227087623f2113c8fd0142302c3028a1483f7245c482833b206a11ac7c484ef02aa054c08482a70a5e0c540fd8337044e12049cb92891c6e51f49a586a31cce002c006800f017210f417f85271e1e21e43f3836da53a0db221ece6722c2174412881d7020e486437e8e8485ff4f143428a2d06ba4a9c4d14227866e0cec113835b127e0bfc1288d4885ff042403e88ed1731089e08484ef0dd60a9c36e871f2ada01f4476822717362d342088ba2844f07d433385ff0442089c33a867f16fa35744208c9083f740d423584ef02aa054c0a682a70a5e0c5419481fb090256249cb82ff0d4610f44de85271e1e3cbc43c87e709aa45844d844d5a8e2263a21ec0a117962f0c5eb86832b3d07ee0fd88fd014210ec3418be083f711ac7c482a70a5e23f40508a7917c20bfc3418bd7181607ec5e18e6714062ffa21dc0a12c6d10661ad8bfa8787066c5b243ad854e242219dc15d02b62414489888b06760c541608bd3122d0cee482891306520eb4153831518660cec44582c106e21f7c79383c314024ae4610936687870b041b887df1e4e219420c8c1f1c0e27ba19dc3c3122e23043668f89117611ac830833b113209947ca43c3922e0b044df8419078611ac48843c38e2e41844fd88fd146650d21d6c329054e30cc48b843b08310a9e0ad815d054e22a445a42a791520c5426a8667054e0cb43aa83ad0786402c19a88fd0eaa0cb444780bd06ae385460e43c39146225caf8888e875b13546fe88a9054e1d5433388931c5a58a2153c2a7115213541e1863f11421b64277903508c637f418a8893112e223c1d6833d0c8610f231fc8a909aa0a9c62d83c3a06a118c18a83c3118a228c607888e878740d423188a10c7e231a153c8a9118637f445484d5078622dc2d389771142223c1538b0711310a9e38e831504ca0a9a4bbceff14321b0c45982dd10cf56ec6c243c389aa22a46fe831510ce224c44f88a1112e118c1fd906107862262433cdfd1126228c433889e89ab25dc26a88a9113a0cd447e8725140a37f4238862302aa10e4732960692ef22a461b897698b7053481a84630db25794277852f06521cc4a55825b140a1b2456b901c92ef22a4450889f113a11c4830903b11311356454831509aa0cb461b8977113d135645484d5186f579446044d5915213525ecc471292d135618a889f1142228c44e847120c2226413284d48eab14bc1fd91eb096205540a6875529d12d3e8f189d51b0922a64548904943328140a987331c7122a650c88a913da40d42318b4f121518fe19483150c7d28664f68a1911512c1e50281530e5a38e250cc3151226219603184e105822192502c52f20c213940a6815305fa107424d49ed9bfa241a4f5c32d1dfe1b0c50282dd11663612454c911120a22a4af2847102aa37f47b684b713da4184132890700c627ac9ea83370d8656ec28a83ff0c4e2e9c6c287730cc601f40e581c5045d27b677f82dd116635f2454c8a92bca2442454c91113da22a4619835c93db) (ReplayFast.packedGroup 6 0x17dca7e411592021f4436c8115126e137416f80670a7620847b1946912763cfc486890911ca241cad190d49277239412790dd057311f46ab411582b21f4436c8f2112760374445891501f6137488288211ec6045415c8f6911ca4374483493b815e0cbc29991e526de144c3ba877306f618f49b882312af617fc313888b09ba14ec41188510cda2442498ccd516ca068c63948f9815e24c48f247d19226243c48088f9126e1f4426d91cb12b6139c6f38ff88fa3136c8e5910510421f44483493782b2222a498c627216123e60ac890f12262454445919f121923de30090692399236e2df948291032d0c58d84891511216e037930481b703ac06d47cf9f1a2f4a3e6c913207e245a3b2c46f2c491d5603391268e471b6c279947a8c43065c5ae43a595862b0476b434d996a35fc0d18ba08647303c45142eb80ae117a169c32306a21cc45f6406785a20cbc03382d32b0e18943b0872904a60d3467642df8a3e518a169c15900ce0cbc1a6862105d60b24169815d0f9a0b7c27486b92416127492c8761133e00fc25383a485bf243c16f87230eca240426e8755110214744794765911e225444c888d0a3e13443aa47239256228c3e788fa894f18646f58f6121250bae168815d0c4205641a682b105d624dc4c0897d12f6226c47a85a909c6503a175c6210f9a0564197834d05d623ec47488f727fa2222175c529056223e44c5893b12c6260c44f88470e46147c41d84dd137e207425384ad11b602cc79d8f1710b60bac3b2896f2bb21ea247cc9110b5232fc44a88a30a3e47623e6c15d00ce0cbc057862f070246549d08c990a2a5822310d0ed00cd0b7e47482df111d019e31082d300ce2392310c06723da0b1447242d58a9e05bc3104067922a019c0ae890f05920b5444585211bc6240216fc937123256044984067922a1f3416f891302ba056448782b127ba20847b18909111620ec89a80dd00cd0b7e0ca832f0c4e094c0578231046a05641a682df1cfa10dca1683ff11f24792033c4dd220a208440c852100ce307a3e6c9850f9a0b4c47249858f9a057416482b1183a240448780fb09ba018480047cd8f9a244a47cc2c5247a4d623e6c15d19e61f348f682c5056225fc4c288f9197f377c65f8821095a4bda679c7cd23da0b1c45047cda3da1f3415882c5121e1484472891121ce32fa3e6c7cd23d933b6a6f81f324f2342266cd1f11ac532fe26d85a91fc6123a440cfe128a22202434cddf1eca3fba1a6c379070232fc1a6872b02860c8c5f68311061e1a6480794bb10d218ac10b93ab1bae0b249a886c509024aec24a83b915b2133265fcf5f069932761d883b508ed32663b092fb04690d360ae834c98f337f423886272059316e2148f30986f535405b434d869a243a0c5c18d031615547584c21815e4794a42803d04552636605873f18190d3648a898d069a0b4447282c912260ac429084dd00c244140338c771042037440c8f631f92307e83786a32a66395c483498d869a1f36163888a869b0d343e689289077147c93247cd983e0d341688c2111f2263441d87cd0f4e5702610cc1f02120b446794c1f869a0564450434d9202307c8f68f2105a20ac407d84dd064630841a688e7233223ea610c4dd0286479406e8e4c869b0d343e74c1fa3da307616a888a8f9f56044b3434d90760d343e7909e981f227485c888c97db00440069232942709b49a445ad8b5a2684a9c8a1297a708c411a81e503ce05b42ac886321d114e61fd8538979710c492e8432969f21147298b4f02712ede40e8f3b160f2c1c4814a2d945a228a5dac469120d2d7e48189010eaa245a5a7c013200929364888a4d122d2c1e87f891695f7223c45190ff113914e603285ab0a7248141e443ab80ca0eaa50fc469143d29b612992e2949b42e44804a41859244f2519c911120e245c47286410a7128b644e8ead1119287e79f85cf23b5286616b9132942b0194a844a0580ca498a2d1c0b50b4514e629c85ab27f1280e019801693fb19a46a949ef969a2fac0d48c0893d7321c96d89c893ab13cc7bc4193a1aa174412a92cf0afe05e457d800b032647f24dfc0612031183e23483ec8b47192483245a1a25219042d185a10c1e41624ded38d1d9d18863109260936330245f586ef1819246ea928d6c8f2b19243ca48d38cce246a464c8c911a519e62df8678934f0d147d54977a2763cda4aad34719d9238e00e8d6c916722cc4ea48c1890a287a1dfc55d077d0f8e1f18e6691770414a01439f8d7a0e7a39dc6d70e7522de00e906a916b00748c7427f885e09fa457c01d297d22a629892148b6f16dc86748798bee462243ac39d29cd21c636d8fce90cf0d4c7f84865840234ba424c01d1b11210e27794d09083470484c47ff803a34fa3fbd19721951f462738de68f4b19bc336859f0bfe077453682348eb3290c5208a4c883345bc1ab8418873f0e7c24f44418c9211023aad0311fc11d368808c908d1f165c347467f867e241231fc5211e51135e29084d68a47477c42144ff89d21c2226bd46d234113560388042887b545c3ee84ff09fa1f4496443e18a3e028474443ad908e3834423881f100242ea19bc6070a4e1d32181c06302190a9e03188190ff23d8c0868f70845f27ec35589fc803b0574482822f066a23f4196801d0e4a056c29782a720c2139471a8e6b029a)) (q (ReplayFast.packedGroup 6 0x1c8c46d859100fa0aac082848b186e4f1214dc6b115b20a6a1a5c11b022a0a9c198806706c2511c9d990ef1b0e1ac435c834b09e6537419d95471b610d2e392882b1e3a37aa14dc29b1af621c40d543278a22142c8ac8fea85a71adc3948feb20221c8c344865308e90a9e15381150e56046c193833100ce05747af94bb2ac61ac46f582d30e460dec15c42a7822a1cac08d833114820d3ca5d81432809046e0ae811a83573fac8db411b9226243c08a82a72012019c08d951b2b0e0ce438a8917209257cc442411b822a0a9c804811b069e06aa08dc115054e402408d81ab9222136c5db848e82370454153811b049e0cc4033872b02862fb4187831103ce06ac1a5891109b6123c41488230f3a214432087a4869705bc0b6933e835704541539009122d046e4878159022a0a9c804833103560d2c1bd89170236244431295870ec21ca4676434b8356056408a82a72012019ca8d834b1222046e26d848f02362074a53904b11d106ae0ac81150e56561c488888b035623921a5c159022a0a9c80488a3122206ac47d432f89d639f48e392fb2b650c8e8e391a704690a9e0ae832f124e0cbc0ac8115111a2494191892b0e7207d415389d31bbe20744118f3b10a2168428f8a4c8647249419893b31b0e24442ff8322865f0574197811506960a9c1e2898312fa262c26e83aa878b243c08a832f054e2444197834b122e138c1d5cf3d091d0d2e1978159022a227c44d84db054e50cc516432f82ba0454878837b02b20cc49d98d870bfe0cbc1a5898312fa1374247896d237e208a1a5c067057634ca197c5ff2766226c44f889d06472f544b642d380ce0e0c108918c854f019ca8d956306c1046e08d81ab0696223a0d5cddf1046214441087bb27ea26fc12381aa822b057448a890f00ce045419782d304a60a9c972833902b244dc29092e31116137429d881d103e3cec79383230ba2435435189170e2e1da489c8744864701f44768b7c85a7243c16983230756244448b84dd0a4214ec4118851026a24221d5c2d306460a9c48884dd0a4214ec40e8f3b160e1374290853b1046214408a832f02860eac127864514650eaea258143015e0424197891700ce0d3c36e86410cda17fc118823503ce079401e8863055a5474a4a80d704da4cfc56980f70a9a52c2191c32305a60eac0ac889d1146225432081351096215479d8f4f20e2128c8e643ab822a056444e88a30c821c5c0578521065e019ca4c85a3103a20844148823112e3cec3fc879d10a20feca128afb20e219b4449834f2896128c2ff83ab086e222417b824f07890a9e15389128c8b019c1a78755049e284c279872320c6221a245c0ab27150b4e08a832f00ce0d4c1c1824f10cd0a9e48a890f054e0b4c37589170f9a0d2c48143c99cae0c0e181890685a70a9c19781f506c60b4c129893705ca136c88288290f3a207479d85210dd60f2435486a5122e1f3482d85a30c8e1914124890b0efe49dc3eb8907063e11a469c43c989b64414414879d1042206440f8f27103a3cec29086eb122e1f3438b86cd20b6168c3a286f10c7a092448585ff0b3e1a2c93b8bb485a704540ac82d3054e136c882882310a214844888755049e0f2443488e48793228c09a8894854f243c08a82d3065e122c29084db220a207c79386d302b21cec445882310a220847b183530a66019c3b2871d121224441e482a70c023fbc31e84e70ce21d1447294af0dde093c28c93ef1a611d9636989028e77136c882881f1e4e1484aa189030e3a1d14484860112211b4e26d910510462144197811509160b4c9dc863d07932424812891085a70b4c48743c5a1461f3a169c0af09b6441440e88071e760b4c1e283c90a72189c9e987650da514e6583891087930f1416984db220a20a43ce88211ec620744038521015e0454197944b0792094c31393d3046a08c405e81e5257614e4369c907122e442c48545399eaa4fdc9f843c980ce04541a780af28961d541278a13146603d407680dd02b21bac7aa84e70722506c8dc87fb218e3adc1f7805f018e385489a924485a7136c882882102b20454197848b05a60f1444582a7920e0a9c48843c5865e02bc1e284db220a207c707944b01ba5512169c1150dca14cc05786eb05a612047aa8391235e05249a190cb07fe431c998922a85a7045416983c88917019c53643c9865e02bc1e2c9030e3a243426d9105103e3c9c70785210d563e7c245874501ba0e142ff944085a71b9429984db220a207c70782d3289603749a19544822b057408a8929022a274429081150fa21bac19780670e761c5c49d84dd0a76207479d891913a64b9419c8f7f0ed21b2c25486d30da23cfc26e853b10421fe408486450a72247403183c9102a0f1248cc52109ba14ec411885110423d8c40e8f3b27fa19042d1902520e22464490891f095a02bca25942501ba3da448e493b82b2223208ac115121d0c8e0ac889a822b245439d811509ba443208ac521022a1f4419780670e760c8c12992e5067205648cc84d90b46224c50f88968e77045448b43238a4205641914539911a2474031853b10521e7441087f9032a281403e8b7d24ee24845cf8253016611f429c89d2822b243c48080670fa21b6408a84e90e221cec81e8937122a1374033832f0db244144108f6328d2239478c824f0cf2427449d922b2426) (q (ReplayFast.packedGroup 6 0x4bc10894f8825f0c4414392b281c7056406d80eb01c6443c12b818500ea17040ec40e381e6038c07580db090213ac08090070a1605140ac812f0a1a0ec437385550a9a0cac12d8299249248c42ce85c104b904be373810121d20ab40c4825706564bf2079c15901b60ec424084eb0202401c37385550aa603cc2dc8875252a059c9a9812f24720aa20b3c0f301b612042758101200e03ac9d681670c4a095a0b3c50b2afe1d72079c48109d6040406d90070a1603ac2a980f302ce1d6c110849882cf03cc06d80eb0eae12042758101200e1434078815727b6088c54c40f3890213ac08080db200e142c075875d066a03c49d6825e81b7155407180db041a087c07982770026059a13fcba103323392079c21f041a036c0ac80f3065e03ac37380e3020213ac240872b028a09fc180825d0c4a492411984cd011a39d213fc72b0dce4bf41dc84cd2492097210fc0eb02b203cc12b420d82b203ccabf80ea81b7056407980eb09d6120408094130dce038c13f90cd055e14242868189017a036c12b8017054e087c106809c854f03cc075815902021b9c13f82af04ae0624071816684ff056407980eb04ae056407980eb0dce154c2a6827f065609741ae8f23275d09fe0718101090213ac37380eb02b203cc12e9249054d096e195923f256503ce0758101059643a41bd80e301e6096c035833502cd096e16581012b0903ce13f80eb04b60b2c3738101030a0aac87480f305f63e2c791835c84ff03ac12d82cb020243a427580e301e24ffc13f850b1e6d09fe12d8fa31d8a0d720f8ca9f166e069c52e40f38dce155415682ab05f64d4a075d2950202120427586e715b213342ca9159200e03ac00e94130eae1a2423d8d5681d71b9c2aa855301c60404275848101e6443c16382d3055a0aac191900722b2133459283b901d60c040f840eb89d612048b88c7504fe56cc24d875101d63dda191c6e70202120427582d305560ab4a09852f15460c8c4c78b250b76170423d8b28864729945688a8f06023bc2169c6e70b3606145278ab3131d0b1e373810109d6120416382cb05a6166c14782890a1614341878a9307490b4e56c82cb01e6443c37380e3020213ac2409159099a0ee4169832323ba263c5ad812d1cb10c8e16980f3059e0b2c24084eb0202401c8ac86e7099a165488783230e564b6c3448c7513223562191c0e3090213ac08090070dce13341dc9295011a4e1c00b80eb0936109446042d381c612042758101200e1b9c26683b9252a1d44169827f011a3e9424d42d381c603cc165848109d604048ac86e7099a0ee48878e59025a2d6c4e4898e81e70b4c079850b0eb90b4e071848109d6040480386e7054f13341dc816781e24abc70991e4829b353c4fe8d5081e718bc071810109d6120456c9007255d038e08084eb01e64f7c15391a7238e1274165814d08ea128c071917505a5038e0718101090213ac20386e7099a165425182a701e60e7c16382cb08ea12749ef85dd04ba189434340e3894612042758101001a0e748d391c701e60e7c7c586b5029a11d41e28407001615647f58deb0a3608cc2fb80e323f6116a071c0f31f161ad423a84eb029a37ac1918101054e0b2c163825d090213ac00593df001e03cc7c58475073e1ad42ac91c7029a469c6f5823303ce394c2fb85e30946138c08082a70596101c00681f5093a177443e80190212121c39c86670176038c5ce8dbd195e2f346df40e3973e038c5df80c31825038e2b181670f5e1ecc3d087810c1635940718c5e894711d40a680f31f161ad41cf81ab090213ac08091a7238e053423a93df073a003425144e3890213ac08082a7234e471c079839f058e0b2c7c586b5080e053423a8e1d093a4f7c2ee887d073a00340b081ab0947504c23b86250aa608cca7c81f282c305845cf43c5878a15646f585fb046511d60a680f3073e12749ef8481020213ac15382cb080e17747c586b5238e469c43e839d26aa390c251898f08ea4eac16582c71fd2095c5ad828f09c62dcc4f08b6e89c7138c69289e11a85138e0d38c8913c2320a251c0f3029a13ac8d393ab02020a9c16582c7238e003412b917c88eb1ad439286e50ee6194486993990eb9053619a80f31f161d5c3a9801d073e12749ef8481020213ac15382cb080e177435a82c7073a00340a682fd078a15642fa840108ea1a1c12f8d56880f4f7c1ce85310a5e11d459443c58aa6504c20343ab87fa10d21a5c20303fa3202198c2091ab50a9e27582a685a7177c2d68dc08573019c12c42a781e64ef214dc7170c7d094ea698f7304e5093e36d927a823702bc31791951ffa479484187610e4e267c77941158aca1efa081c8b709ca3db2033c29b04a604541bd824f02b2046c0ae82a70662019c15c86dd06961ac435b8103035623fc39183ab05a50d2e3858edb1ede44944ea42b98536094c08a824f02b2046c0ae82a70662019c15c86b10d6e06ac39183ab00fa0b4e23e894d173d0ae638587610eb64494928862f04221c9c139950329ba338c37c89ca8537046c08a833100ce057414d834b0e020ae431295870d5e0b4c34842b982360a6c08a84f30662057415c83ab815e18bc8ca93a108f63a321a5c11b053613cc08a833102ba1d84312862f05710a6e08d81150662019c1c1834b1ede1ac483186dd0e220564153829b0356) (ReplayFast.packedGroup 6 0x18f4196891506fa0acc15a88e5215a222a1bec3151f520da435187dd1356201c857890686e72414484801d121e0be419bc3ad12290be64828913003a243c26d89090a3e0c54196953d2a2d0bd6481801d121e242428f8333122a0bd448984db25ba431443b42f592060ccc48a871d06fe007448789090a3e0c5436c912f03c20bd440f82f90d460cdc43b87e906e62434229890706fa3cfa1b9c6d90b861acc87586511e320dcc1e942f9803a243c9368ddb11150bd638e8607003a243c29083150fa6200479382f905ea0cdc28182610d463f044d584e92a96104a1b8c4df120d0c0e26d86eb062a0c0c4828915220a20a43f3826506e10c0e192806709b61bac18a888b122a240c9ee9437078a208430386a32b761fe47b189091eaa0c0a339c6730fe92d8e395832d20512c962ae8589034216ca580cc2901862f7257dc57b0c5d1a9669a86a51a892b4e2b28ebc906f3d8441b4ac58ff610e2561d5ab08611d5e68a8bff03f232b236bc6d70db63fac31c875e8e9b3f7c167810128ce13dc17d875702aa054c09c8bab2c721d3239dd1eb017a30aa0fac1f50e751aa60fa86a891fb07d495a432b865623f213bc1f504ed2b060fa95968b4307d42d0417183ea05c2559c1f51f8d2ab69bb88fc8917122c47e4aa399da23f254cd37311f92a5eaa088fc8237046c47e42d585aa23f247cc8f911f92a168bb88fc9507308447e4a6d98f223f2527cc5b11f929365f688fc80cf019c47e4a4183ea2a120c9c1f5032510660fa84188a4707d429149eb83ea27aa4dec1f5137928ce0fa93ca945b2ab447e40a9815223f249ec1f51279051e0fa814690df07d44374a1fa88a23f2509c1f52c7519ee33d88fc941b07d4ac44a05a5be23f24fed22b11f927860fa95cc92db25b447e49d583ea39b24e9d44d11f9274674588fc850b0a1447e49cba32a23f24dfc1f5263926e60fa92ec936f07d494d499583ea4b6a4c8c1f524d1263e0fa92a2930b07d454c498383ea42120f6c1f503d926060fa955292fb07d47a9497b83ea3afa4b1ca0d11f9256e0fa934092a307d49fd493b83ea398a498c1f5212d24ae0fa95be925307d4935492598e223f2357c6af11f924760fa9522923307d473f48ff83ea43da47dd4f911f923de0fa8f4c91db07d4a6648e983ea52f2460d3d311f922de0fa90f8916b07d49f4489f83ea459244ec1f52071226e0fa9148911f512c47e488da77623f2443c8b511f921f697988fc90eb07d471d487183ea3762434c1f51dcd20be0fa92fe902b479447e481183ea26da3fdc1f523a91f5e0fa91aa8fa307d494647cf83ea459a3e6c1f522351efe0fa904e8f7707d478147a583ea393a3bfc1f5105d1d960fa8e728eab07d471146399bd623f230dc61b11f9186630c88fc845308a447e421d843a23f20b6c16d11f905e60fa81788433086447e4225844a23f2109c21311f9086e10d88fc8447088c47e4217842e23f2057c0af11f902ae05588fc842b085447e420b841623f2108c21111f9083e10788fc83cf079c47e41e983d223f2052c0a511f905ce0fa817282eb07d40ba425783ea095a12cc1f504b107ae0fa81ea8c2b185447e425184a223f2313c62711f902fe0fa80be8c6707d431c4235846a23f2316c62d11f918ae31588fc82df05bc47e422b845623f2317c1f50c650c360fa830c83cb079447e44a78c5e23f224cd06109ca007424e86b9241649643a984d70ec200fc394842921a2129c24c41ab835623f23a9c01d133e1af4938473ba5b652ec7af8a99230a17c42bb855881d703ac47e47239ec21c3a380cab7157a07dc54646f1a3ea2f6c77891f68da72e3c5b681fd16991aa69a092ca8d4b07fc677468b8666019c8e941ef80ce4bac32681ee8cff17dc2ac4647863626520ccc20503322e140cb8b628333068c0cc8cd2869b019c8eb41a5869a191c0d281a7170d191e4088c968bb70ef42ed46458cfe2542312cccd1b75188627b870e8c172b147f98a828bf730345ff8489176117d66918c57091234522f0c59713711776498960d033a18822d6c53108f22ca22d0d3cb0c6617ac9094207840e327c5e18209196d081e2d082071b3116861028203181513f603381ec8837155c99291f90d8d0dfe20d891100ce0ccc4db837e89f72a5454b851a89c7146c33582fd097a52cc78d86c289af00743ad44a98c4a23f219ad3b311f9053e24e825f029e0cd2251c2cd04b911d67fe88fc88b71a0c119422d845a31d447e42779c8e52f413b81ea843f087c41444258a9a471219ac5330e4a120412f86b9296e3a3c73c8335093105c68ea8171007208c2194c32911f9101e3b0897509de54121e2c31b09ad0e961a29048873f2c04133439d86721dd4372834686570cd46c34323840a324217dc33511f908c62f0823111f90b4e69f8cf503fe356a165c2df0a790b1e6778cc90472309a154c42d0a8508ce1198bb311f90a9e1fe8e79086109de17e915e84bf1c948dd425b8b824202110c2dd03b5087e3f3937c821b137403191e9104220643fc8f63021a43d2106d3ab272237ea0b3c4d10a3a23da0a2cc510e7e3132097c3450b4613f427d8bd109524172079d13f1d6e3a92075c0af28a5038ea8080e3196e07fc64040e383ee081468f405b80b60a5206dc10109d6120407580db200e142c28680f302b2038c16582570656)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c400e852f04ae0c243a3855b061a45c2184c15d04ae11c418491f30ace1a42184c01d02ba095c1848c868c7f16443474635833645ca2dbc6950d81156e3d28ac48a932a34281cabd040a2b3a22ecaab155e1cfc55244038a22143c2db8b2f15ed0afe29782bf011e0c342588f6c861314bc0478471116e2f2c01d830d12a6153caf28481074e05740ad87bb24ba4dfc04982e31a650afe45b8471086a27547b684ed09ca1d1a142cb8f174e1cfc5d1426796022e7a0bdc17b012a11ac29782bf1182099c4098309050a4974346428584ce4d14297846b02f6025415f888d016e056c142430988d6150c40d836308d6056c297817b012a0afc128826700460b8c287854929264d7c9c48e5f114e35bc2ee88e684cf14bc235817b012a0afc0ad801d2b7a48a41338143041e055c05b8285a0c2400a133c4030a5e11ac0bd8095057e206c0ad93892926314c2fb922902860c14a0f851b0612150c142850304cd100e23584b10a850afe45b830d0976263a0bdc46b02f622dc31f845882f705ec25a846b0a85099eb1982be82f711ac0bd8542844f02ac0b6823482f711ac9c4817b122e0d146d3417b88d6117422c8403294a0d8c9c4835f067218d4278863d03be089c45188a10e2e1da4133888305621f040bd9338844f0ce400e938908d618d4714845908ba40d427684e50c7a145c1138677041e09440ab95c50ab6280432882c10ed51946133871712c9089e19c84e509da089c36a86511a9a0dbc4ae87dd1e76559236ac2c10ca3252c6a6463588d64e242a18651096a194c31a89b705051b3e86c85688cff19fc6a84079a0ae1bd403c467f840a322a30fc3fb0c3e507a33cc3b50b7716ec84042bf80ce0b6c15f8d2a8ca3117431fc4b50a85181e0458055002d170e74c83128b6f2cb4595851a8a532b2c566851a8a0712dca2d44f98b1619fa26fc1c52b51136e26d86ef24fe4732229c4472add10f633194ac87a74d7c05e8403281226b21e2c2d70c410eb634f873686ff0b642e882dc86fb3e3ca55412d85b60b7409681d686eb06546368b5b025a0b621b5c4a9140a0daa1b9c705092a1b0a1b8ca9316210dae34a91b886d314cc14382911eb23f9c4fe432d8f7a078a194c53127a10c5634c8bac86070a3c16c42f58006057a164d5ab086d0ace164886683270b4433c819283c3134426e88bc829f007448782b3120a0c0c19686a3252a2434268814f03c20ca44ef89150a420c5417a432d829e0c0c08083690566078419489df059e13dc4828143003a243c48a8521075a2424196890d09022ddc9ed886b2b0a0e1448388a900be422c485432d803a243c0a782b303c20ca44ef8915062a134431f871706590da6159801d029e078419489df062a243c48a891306060cdc14d832d9dfe245a14dc4db05350ca6194832c866f1a8c94a95ba86671b942998101215a13dc167951110561934a338f3f19722d3caac432d803a243c15989051206078448a8521062a0cf49cf43038566241400e890f03c2245418a888b283220a43f383030652543c4814303856600740f08915120a243c44584dd0a42053c18a89df05eb545c77f96328567053c00e890f03c20564181891305921b7444584dd064a240c03389150a4250e429d83c5122220843518f3f0ff23d8c4838f0d0e16018c7b5890c83c30ccc482832d0566245c94e81e11116240c17d801d121e5004a8387e512263d3ca4882f88567241417d88f703c2222c1968903029e007448783150566587c1ce89132aaa136c21e42b383c2222c482832d12060bec0a782b30e9a244a159c01d121e136caf641e1920a0cb448182fb2bd600746ef890e829f00744878529062a2404159888b09ba078448282b506d6245c0a782f5122a0cb41b9953d0fba1f843f286cf1e8620647b18f4f01ba243429d849d235e13e41b8891285eb240418a801d121e0acc44581e1120a0ad47dd941883c3007448783330566078448a85211116137419b41e186662454159888b12020074487814f03c2244c8e59015120e3c1448641e19e42240c17a89010a4607841ba91808567240400e890f062a05644828369029e0acc9ed890723d220a43f386f685670da40ac890505ea240400e890f121a379441488230fce21441b9891513be4f9ca1a8339056657a447289130db242b486089110c7a407a1b9c90505ea0cb4481953d28010da60ac89051202007448789170daa0d0c1b4890d09a214747bf8c3316bd0da64808159120a0d0c00e890f062a4a54351887f122a0cb4a488903122657a443d4337864a2d7a17ac901003a243c033890505f60ca448a89031f3a222c17a8909066e20a43f383152a1d0cde00e890f066e24349ed91e9120d0cde00e8de5121d0be66f2890c85eb019c48282fb122a240420482f5029e2074afa8916829f007448789090a3e240418a814f00ce241417d8329122a240c7ce888b05ea207c79391a1230e1a8c48892952b761b6427b87092afa2ef432a85b685eb0074423890e829f053c19282f4829f242447b814f06e6181c48a832d2bce0be20a7c905003a243c28f83151222053c48984db2bd214ec41488230fce21441b492b10672470ca9e414f803a243c4888605066e429c0a7863d121a58443364337803a243c19b890486e7241447b890912020dcc36c8fb12ba242949d883391216) (ReplayFast.packedGroup 6 0x207479d87690a5a1b4441e427784ee05fc1b1814f06b624fc6c48317120509de0a7817f06c6050c3958f391ebe1ac43e6922084c713dc89995cf0a9e155c235421f8b9e52d42be850480f3243c0bf8079122d07b61168ad106a505fe10f815b111607b40ad8f8904c624540a7890712260994031817f1206553c42f8d6d171e24348f086e5184905fe0f689130cce0b9477f817f1201098e9c480a903da14cc1b1814f0e4a21f48d28d871f461844a0b84192a32120c31b915683db053c0f68503122907b60f682b104c6087e10f890e84c71b64277903504c61c420f6c2d51dfe240c10f82d506663bfc48784ef206a098c415814f1d660dfc148828f050e3dd438f8f8900fa4e2405e827b0e720d8c18c81ed214a1cb4704827704ae1a0c1b387e11ec6148c4588a4b04660d0c02286351049148e0a78ec126de0374445894d022109de0a78689198e09dc10b878883db193433a867d05f62a8c0f68cc686ff1b6487594f30a9e480c2bf867d05f50b5610f88330db20d8c0a782d52956148c1bf815f0db252ac32695750e6257440a18533015240d475991830cfa3b441898ad70de5148e1b1815f09de588481a42d586c6053c7ba835729e6195405e82d50e9e057a16ad0eb06c60b6416a8523063a3b8408f45038e4a3d143ad41038e02454c0814353a4ba023c4a9830d0a9e140c47f8a8c84ef07ac0a081ed12f621a452f815b04ee055a159c353222e0aca2dccf4521dd0cd60a7875a843f0cd448a85b91226087c77f833312063dd444584dd27b1087e2908901043e1924445421f843e5062324d0ad1f7a23922dcc335122a16e477f93dd10521f9ca6189008b730cd448a93dd10521f9c40f8f270dd614844818f47066e5154a8a4335829e469419a87250eba3fdc9ae8903062e364a263d3dd1e82530a0fcc7c70902139c97794130dc2131c2dc850482fb07e40be43339dfe0cca20dc54f08350b5612882d48c3f266427842fb9a1208b2044c19f011103ae17d80ea8c27019c9204609805a4f922ddc1bb12c1159e4a9806689e345c411543ad8d3215621cfce130a35092e918824a868702ac51641d18dbe28da03dc1d100f50b768fc878e831b1ac435b846a82f7194c33c41198e4e3e6a03ccf89120e056c445839f075a3e240ad80a9003a14bc031811906860b740c6935b0b76221c3ae875b0d4613c403c8b8f14b6159c63f817b274501e60a187bf00f2400c9d544f189e22c6c5cd8d4d13021efc25787568b773e2400e80a9073e0eb403182dd031a4d6c08c834302b61464393872b0c1212a42dd8b8f17360c5c49a45bb895226b403c87bf12b601448ab8f9b0cee16ea304c7290e561c9c28c8511003a4d6c031815b0a5e1d8435184f11b1a2e6c6db8079008a060c66f8db10a8221cc3738559224a15fc6da8cad040a18d2278c94b126a1b345aa418d9f12056c054801d090249643048753031a26a423586e7184a2e3c5a684f10ea22e8c104825116f913c600e8b8f015214bc443875d1302159a235cf9b1fd61d7216ec3ad073e04641a1815b0ec60d8c49382c108d6063416e83492c5d11ae054839f0232247c1d68343124e0b040318f89003a4d6c4918387173635d40e58d4c868713bc8b0890082330d0c08c439f873e24520c6cf890152182483093a7090200742978283297631fc9d58683274606321d6c3ad02b63e2403e8889112625347ec8b9f0cfa11ac5d28649112d0eb6472815b1f122534278890b00fa0eb45cf867d0c922e922b3cb6d003a14bc36981f7278200e45ae44f182b63e244a683630ace095c278456788d6418440d815b1f1201f41b180a9003a159c5cd894b05820b8c5c344f180fa25345be439f89e23e24483881b02b602a41cf88950882257a1cfcb051f1213c4483881b0e2e056c1cf8809112d0e7e27887171f12241c81a84ef1036056c054852f00c602f43b183631012200c490916100fa23c452d8b7d17322d5c15e868506ba20e49eb839e8acf4edc84c95c5074642cc1d08233001a223491e44f182b6244c13292c6846b477411a447186be423a1d6c06116f9040e55b8abd03fe2b3a054c15d015237f41fd84710a5e41842a184b1096a230471492bd10ba42a40a580290c0e11c41fd8543096a263c2a5864f097212dc8308dfd0ace040c00e84f106ba4d5c1d68d73055e19dc1a48d4889e30feca0f861f0c26160407142bf863a2302054c103015225c45ec418d846221c48b840a9817a159caf28471003a150c6fe84f101520634aaf815d12b230e418e8a351462110446a418d815211c42a184f11bfa159c0c682bf1c2a057446b88d1119e1c5c3668f34815311c42a184f120c2159c536825101510afe15f818d08e2150c2788dfd017a00740ae80a91272194403189408ca330ac6118b57038230540fb8c38831b11c42a184f11bfa418400e80a90cca06322b3c471020600749c48f891eda41842788567015206343288665863a364a328c971292d159e238938902ba159c49c8c488acf4e2405e455b80ba005a0c6c0af0c4e06341288e6504690c2673e95af158906360578627087102a67b684ed00fa13940ae95e508e2199c00e8309118202bc4e98627015223e41fe8439007e3994a7883a704661a1c2a681f30cca0b9477f82e1031a17744cb89a1114a05fc4c943099eda139427684b102ba)) (q (ReplayFast.packedGroup 6 0x15c49842b39c4a4034777429b87823384010878a851f335c0fe8cc0850722dc08582c884ef153c47f4263897e12ec242855a8493205c12481ff040a31f2124cd1903ee32c2113c57b007a05d210fcd6b03fa2fa20fcc0b512e507b605f85ef241a15dc42c41eb916e0c1404c419988b613c20c5c1ff1815041e1a58066813322dc474809903d501e62f8856680ef02d4485406180f2019c0a7810702f60664083814f043e0c2c030869f2051018603c838100c2053c0cc8107043e0c2c13a800f0026019c12a81730316056447280770bb905cead68173001e3b2a0bdc17b190d06660a7800103da01841b081f90332041c03c8067029e14cc11389872a32188c30887250caa13c40818636844f01e4033820792060c6c48a41f9829e041c03c806703321fec12a817a83db066403c8067029e07b488a87fa83db053c0fc81ed1b1107e6030812e83db041c03c8067029e47dc12a8079020e053c03391f7033219dc03081f9040607b20fcc199020e018403c8067029e1bc433b81ed03ee34420f6cc7b194e090411d8c11154e31ba0ccc10700c201e4033814f033207b409786a504aa56bc6c481f903fe07dc65241f998f6081468741ed820e01e4033814f043e0b4a0ccc10700c201e4033814f046221b4097d12f120504362a88dd68217275400694a2820f043403c8067021604bc43485f113aa01840088015020e06645dc807900ce003409e81ed07021a040d288e483db01e4033800d027a07760a7943c833301e4033800d027a0044030814f04aa0b442e38a65226226b42e992cf03aa15542cc83b11e7e3a94362915f1ebe4384319412f821601e4033812f127a095403c80670327053c0b8cd3f06622f82097c10b00f2019c08cc14f040d044e47e875c821701e403388b700c2053c92e814b011e1eec4bd875512a6153c47f81ed04aa0e041bd886f113626f4a3a801300523fec00088e50332294c54d8245151503e60b884f080c30184089890e80c3046407c810b11ca01e403089368233042c472810d111604bc1618912821b056403c40f980f224dc08588e500f2053c0978913021a245480489170f2a242c07c897710762422086c4dd0a42441463b882101ba3d8c0868fc8821701e4089890f021624da089c15d00f1042e26e812f0216244c4868079029e0b4412a92e3122e019c0898915227a26440bd89ea822701e403386cd0a424f7481f92e10b462074481890b1e76050c9039071121209241f0410b829e01e4168825525c6245c09789131bca20847b1851d090e137408c92e10b46240c48580f9069e042c08992e903261224361890708d2355208cc07905a2095428e903325c2245489e8902821701e4033805f00c6018448388e50ba6183c12a82d12b56077207cc0f91216042c0fc890c8217244c113810b157e20c448a86a3023104be03c9137120e04bc48b84410325043607c8913044e2434086890b03f3064c0fc8906821b01e413b89152012098c48b851f021a24248d7890684ef12b49ee902b10421a8c3fc83c8844f244c25684870a3a089c13189152b7640aa131c0792012168c48b42278a3a121c03c891309ba242c88489171bba208440c90f50d4656ec08cc14f241a242c0c9890708d2482408c421f86f601e20c9c07900ce242c8f488290f3a087c97380a1121104be0a78079025e16e40c982b31201064e03c8067029e09ec0c98001044e378c2908914844f191c4d1407980f2241210fc46524ee4b9c059809f223e570c7ff41ef899e1de20bfc8631fba005a0bdc2d322a6455a097c1430e620d448728f1f06224a4c00a81ee81f7069c54e407982fe245c10f8079029e04bc485897702fe245c03c812f121658cc113821f01f6053c4848847014220a43f3879d06de0324158827712261b740bd82631e7e253213bc22700f22424050884710521e74064805f02fe58cc3f3836f0562207c4008917025e242c07d8fd32af251544728de1020256148e79546844f05fc48b821f00f2053c2549633025e242c4608909108e20744148f3b0fce0dbc1588227122609941d28fd329961c5447289030ebe473c0a1829a844f24240bf963301f60d8c0a786dd1f6a0a0c79f954b06764ea210fc915043e24240bf891700f204bc46582bf1215087e0bf8917122a1c5c03c80fb044e1b741b18535108e20744148f3b0fce09dc14781432c661da431e821f0ba20b540af83c505371a8c14d42d58ba213cc8a18e03239e0f4a10fc14302fe245c07d86dd00f223947d7888b09ee0404a3386a3043e0a6e204814f120e4d54708890c851f553c1b6427780f205fc48b812f1215089e489822704ee01e40bf8917122a0cdc81f83650535089e03c817f044e245a0c6c3651a8104663ad81190ec105eeac1817b0319089e1a2836f0fba1f948ad8f3b1e9e409c50b40fb920203ec0bf8079122e55dc48940fb920205fc48b80fb044d09de03c853528dd089e48a80792522522c44241e1811e254a07dc14f01f615342a7861d192903ee0a7836302fe09dc14184a90ec21d741ac87292a7a404407d8a1904c610344728131254d03ee0a78fb500f20d8c13b84a90ec21d7435782df0e524044141953d1fd61c54351817f06b21ce40f0828f13b2282c50088c72b02384415a80fb0a6e26944fc805f04a2089c27983a929c10a3e6d48dab0a76) (q (ReplayFast.packedGroup 6 0x6e1b18153033e0d8c25e84bf04ae0aac28784810206399419284370a26144413e820b156e0c4c08a875f0036087e5378a6b14ce087c1768a26822b019c01e8103090212142bf93f101ee52cc128815b06560d5c1a4847d1611006e288851304160c4c55b84bd097e095c155850f0902040c73284370ebe006c08a8af106a22b9a08ac4bd097e0aac013841106ce22fc511401b8a22144c10583130902040c7328257156e1d7c08a822708ba0b0c112823b0036144c1058ab702060f041b3840315e62bf40e1868511c109f61b184bd097e095c155850f0902040c7328325086e14441a5835306b61f3c13e875f066208245788411139d0cc624081031cca29bc10f8a23070e28820cfc3630a1e12040818e65064a10dc288952103824fc43af895104ae54840e0833127e212040818e650a2614441058ab7062604541c48387033e0d9c533821f05da28a20cfd3f10902040c7328bab033d0d9e0438e510f1a1e4c3de878129de2b4c176873f15bd0cc69f88481020639945788bab06610d8e1928361829e27721adca6904122b8a1a9cadb0412299a1a5caa504122982192c5130a2200e41929361029e0c4c1878e61011e008c131432582a20d2c55b821b007212040818e65064a227c59c43258436053c0ff83248697086c01c8e61011e3ae43e8854f1252098a192c21b007212040818e65113e038212bc325043606fc1c08256868b144c28882a306250c960a78481090a277401e8ed2843314442bf875d2965040e1a28739020612042c08483097612c456b884104321b1c0008c6b167508061928af9040229aa10cd5ab04310d160a7848102061604241834506961b1c0818481213214444e5434f8902040c84c846d08de11841ed842b069e1a8c2c08483096239f43628fcd06a603744888661017a0d841ad8a7486c31c6c4188a3a86b7295c0618a7c86a7040cad584812132144c40a434f8206010424090990b02144425d84b12842435c1f894b308521d721a2c1032b56040c1a280410902426428984851da620521a2c34f097a12c438783450a221d7c5768b3316861bbc50b4345820656ac25d84b1069e040c240909908520fc47498345008212141a980751af603dc44643539cfa040a1a7c10307b2120484c84832b5639f42e080af152d0d2ead58102868b040cad585110a262b5c10583130206019c25e84bf1cfa06b4155834706ae2c32161cc5d14b104561618af1022a29aa161c4bd097e0aac1a2834b0e7e0d441618a67069e29821a8cadd15520d3e176827d14390d2e58c82c314ed0d1653482c315cd0cc625e84bf055612c43878b1915ce2b745548b150e7e09f43778a24833f12f4258870f15e22bfc5718af714d62a9420886ef033e26ba192c1ff03fa29c2161c02708222194456428f814a005a113c21f0822089658c873f15e1087e535873f14ed06ce04e801682eb053c0ab410395ae12042428103007a03dc0938103007a12ec25883ef03864c7a081c4bb0962040c1f783eb0d0a24740e1806704b9045604381148207040c289952102ad040e25d84b102a2040c92f821b2b4e0fba081d153007214442878483097612c408183ef07d64c7c2ba90f3036623fc10985fd1f320294131410382ea12c45d58103044a454c01c8485014a005c993936d0c1614443af8481159e2b545044103a8be05540814175890a12c40ba821f007256bc47f8575264e0b0a10fc1750a1e12ec2588437027a00cc1f7891d15ad07b655b8a6303fa2af20bac5130a1e02bc21b814f042a186c10e8815007a144c40a84830902121425d84b1150603dc8798de8820f070c388407980ce21a45e7400980ce002403c8061017e440c10f40798012019c03c832510d101e600481ed00ce041c0ba80790022003472c87cf043f3d7c434417580ce07b44e441078662019a004c00903da053c8ab80668013053c0f6806707020dec0048107148202fc12a8bcf0d061a0433b857b095e089c0ba90eb26de002c95e9029031e0d1410f89ef294d087e5fc823b1789041e00481ed00020dec1c0815900ce43c45b1828f0bda17ac30881070eb60d2c25787cf0efe06b41528bd717f6458c174823f119a2d2c5d7810f043d0d2e5e78066851f07b41478066820f019c0f6834a801307b40338009020e1d6c394828f979e019c2bd868b04aa2162083c00100ce07f405f86831a3500261bd80670aee00240a18b63298e18ca004c0670aee07b400081fd001209643418107095e05d495e895716d10026033837b03da00041c080090efe2f3a004c577125647440fe8bcf095e1f3c0d682a50012458c050896680130a3c62a8cfb16ce33dc4f9879f00110d2e05f868b179d0d164ab8b4686772a7454f851a866f246c4d882030667325c65e86ef19690c5e69c820319150b46168868a83db07b41c083168663018405f4317a4ba454c0338155190d07b60f6806700c202fc8778985029e3d7c3ad8feb02ba05640a889752612237c48782df0a76207479d853883eb053c1c141ed862e1d440a78067029601840fa915303da0cc428d8b03156e07dc54e43318a1a14245398af509f607dc55a431782a215dc03386330bda02fc56091b90d8e52cc20d84e9234e424479f84c327810a2e38384cd0516271a16ac03900ae05e2164c13d1585022e04580a725a50b0e0538016857f) (ReplayFast.packedGroup 6 0x74611986ed26dd038636c80e11f61055e299863b21a6074411940e18d4614cc1ab8143205e138ca3a82b1068a055c06e80e105fe22e2070d18b01c228248aa89fe81c3149440680e0843f01ec36c903d0d66434a083c1bf020d01fe0e78442801f003c03e807b09de00742a18ad700fe08d4116808f043e095c364822508a627d4aba819e84af089c11682350db214cc81e86b321a60becaba93d708420c12112c21f001e007403f822d09de01848f58e24843f003c00e807f045a08d404786d92956429439781f28403429428a80610db213bc79587112b96484c2c794ec80ff13bc2a1800f00fa01ec03086d9003a15fc100871100fe429490985150a321cb439786c71c1228340d783e7193a055424b948c80ff01ec277857f0a86003c03e801d0a6601fc8f5846721a6111c73381d10c7608c203fc07b09de1b64100871115ae150c007807d02ba018400e8533043e11dc112823126da0b340d7807f0fde1cc43b78347058d089636c8711284215fc2fb945f27461f2432f89f50d8e538414b8fb0843f01ec27786d904021c44a108ad7043e2df45f080c30e75087e27785430a661792100c07b0afe2b5c2778543001e01f4030801d0a66441c10085bf0baa484c10f8231208e08942f28476844b111c31d421f8fea111c4fa420180f615fc38184ef001e01f403086d9003a382448c89d10aaa484c7518e070fe901f600e8d86801f057403d80610db213bc00e85332406003c2a181ed00fa08a415494c108ee1c9424c90a70d6206ac98a883f1e3a165c1278c9d07de00bc0988029090a029400b8045264e0b6413d85130a522a8431a8a8c83db13bc36c920300f601848f594c10d62577a03ec15b09de01840f6801d001e080411582251bfa087c0ae825700fa0b6477f8e332789095e277854300c201ec0f6801d001e08041158225083e37f410f8703059a0574030825729e655d48068663135a075a12bc533060a0d5a112c5f10a66530439286f32015087e00e800f040208ac0f684ef0a861b6403087110e9e02f410f8477083e27d451f85bf02b601f49e2421f8e9e13bc36c87110a6637f4a4d93a30c964292100c4ef0db201ec00e82010e22087c396872f213a4fc49b7421f840213bc36c871100c2429478e89b4840301ec007821503da13bc0ae8061003a14cc2a1820104be1acca608e090852107c16681af23f2052428d873106ae0d1c05e82c6840313bc2a1807b001e1b649018061003a0804a6094790c36155432f9212840350843818a1f214e1ac431c909908ee16541f741ed801e13bc36c920300f6018400e8481090611142a190d303da52241a78a1f08ed07b622284ef00f6318412785970bd626ec2898481090a003c00e822b03da075c4fb815683db144c240815d003a056c16c8eff273a07ca007c4ef0db2480c03d8061003a14cc2d090a70d6224c46f682a9049e16540078147021603e65318abd04062a32007c0f909e20b3416b89bf0016003c0f68fd6833f089c17d407ba5163acc45780610db213bc00e853300f6067c10081c70b7e172c16691071eb6484c113909d044a120c7ac82710516004c00a83bb10f247ac10f42278bee17ac11642259d6608042df85cb2426441c94581c7033e22bc03084ef003a427432f8f5923d60c0410fd4c1045908060ad819f00f63acc03086d909de080485282251d063c8477f854f0aa24142100c19f00f63acc030801d0e621cbc10084ef0e5e1cc428c8511033e01ec9458eb3115e018400e853306f2087c1bc8533298215bc4f0836906ad0896030801d214a3a0c75088e10a9e0bea10fc2fb06ae15d4ab94201a9e63a8447082fa833f4a2c759813780c204da0aac0af086d01ee9458eb300c217242ea910706ee1b640308eb30b9216f4a4d91072426055427788af1bfa530400e807b046105567128879012a380203dc0611d66526c2ea928b0b92441c1bc825d0b7a484c27788af1bfa530436c801d0a66055411683e30072040c03d93950fdd0556047887882a7053c6854115829e34fa067d4bb2556002200dc0cf02b2053c06782570a2614442418485097a12fc1bd801b06220c3c73082ad04e9006e28980cf00ce13f400d8ab702ae21c4100401b84ae0454240801b02a2067c44c4115869a033e08a821b2b4e04540aa811504ae2d6400d8481022a086c92f8039013e095c25e84bf096205440a980cf03fe2adc730808f28be098c0598023018a0ab4b1c879b01521c4441188df091e2bb44648a44819f04540a8925f019e006c12b84810206399458b8ae91656295454383c1021e23620a9c01b04ae12040818e6515e229443b68af70782236208ac10309023994067801b0902143c21b80e185fe27ea067c14f0a26038499e401b82a6006c08a80cf0902040c7328880833f2a24576810f14b5054e08a801b0a264cf208ac01b01c321c410e401b84ae120c2408485097a12fc00d80e1007a03dc9a9827502a6054409381151cc20c0415641158a26144428790290532008c04e826281c3053c59d8481020639941b0821b004e23fc070854f03fe0a8c55b40279306086a00dcb3b0a1e12040818e65064a10dc2898511003606b47308ab7029e0c4c100836127e21d7c08a8087004e179c5788add044a0bb43ea4027835a4fc47308ab7004e10441b38b02822b12040818e65043d)))) (q (q (ReplayFast.packedGroup 6 0x14b60a78e588a53053c70f4525829e3632291c14f1a6d14860a787608a3b053c61a4513829e366a282c14f193d08ce0a78232845b053c1164311829e0c42281c14f171114060a78b8c89fb053c69d44fb829e34e2271c14f17dd13760a78b8a899f053c5b84313829e0c4a185c14f0615127e0a78d2888d3053c6c94421829e365a1c4c14f19b50c6e0a78b8e82f3053c61c4173829e3622086c0672b561d940b9882d2392127c086817882e3053c0338001028602b40b842d1829e50fa056c14f00ce002443880ad027900060a78067000226440a7800105a200a4004838885a3053c18d800100ce26fc1bd868b035a0b4401c803d13121dfc15289032302240218dc067063605ee0a7817a8833053c116802900110c6e0a7800100ce1aa44ca800d137e2722000c14f122a019c481831b000101de0a7807683ff053c033800116da07fc5d142099aa2053c69c820917b90266286809885a7053c169806683db053c6fc407780ee07b46fc4347829e108467f433b9a26345a075c71b1221038e1fd946a80f3053c278842d045900a60a780eb00520184b1c8c868053053c07580e300521cac03c842d08ca03aa03cc14f00f100a601482bb829e1d72014c029029e13c40fb8078805303ac2138029056b053c2868a91067507de0a7837b205100a607584270052053c2168ab7160607dc54a429b88d22ada0e8c14f179d06a60a0945683370ee426680590b3906060a7833906160d1a050c2b51e2101f62b1819b1d8501a60a7942d1029008603d80670042398420c40218702019c0e8802113de08240d48ba28043019c03e802104122464034407b80ce06540e181ad037e01ec0e8807d004208245d18db71b96339c02480a1053500865ff8c0b18122d345e485650782008402485890f0d01f6033818104122ffc6048b4d1792012403e808906f62fea0c0cba300d2043c3e78c6680f7019c00484090506053c3698bd71a2a340466184bf19c2012403d87eb05361ed415d818089872ffc0fe8d14897f34740fe8c08895f053c000419f829e08d4116819f011e52b2256c14f1b0d128e0129020891f0b947294487877a0bda23ec14f139111ae0a787cf08d6272212bc14f04ad11de0a78c8688d7053c3e7941088d3053c54e81f7160511960a78cb31b2607dc68d445d8c060c3a22dc14f05a5110e0a78b3c8883053c3af40998a26050c04c443f829e038a210c18b0833347c1048bd6831707f40c5440d89d6469ca0a42bf857e3e9c33044038cae291a1f3c3c11a3901a65d18db71b96302c673806900f506a60d48dca87c7102414d41c5838a26ca1e9c3d31ab10f86210845287a7356c3348d5c879300f458943c598ce31a43348c64803b00741668205224a0a621ddc91712264adc48143b5a97608445b143a58b96160a102c2cd04090e2607180668707236c78a437f8be218ba1bcc1c32b310dde0a6891086db030c62443699722367c1e08da286cf023c18643638d6a1af42ac435b9a7207fc678435399e207f45ee4351811e410a1a7c54915a20c321a6c03302790d2e2749486868b14c4b1343319c2e224203dc56100f50cae6018c010cd23012192c48128850c5e0a19036861f018448842ff829e366217dc14f17e50b1e0e3893a80f70f042c4807b0b690b0e35e86b501b61562157c863055d0ab61af914b1cd10aae27b82d711b50aa64e584a721050a66277801d11b6101c35881aa852f1acc35d883707721562145c339295e0d1a115c22b147208d213ec56b0ada36ca13dc73f0eb1098e5cb853f1729097e33f8d3884af0c5c5ee424d9b0e17ac78a42258e5623b210fce791d9218da101ccb30406301a102c6dd09de1c420f6c1ff1a46347437781ec84034dbc73441ef96062a741028b3a83db07fc39f85f5149107466c0820917d50686a5d86a882af03243cd8823108d047e65a8c7303422d72070c7090a021c2a03ec7b90fb61edc3f683c119c21814592407b906a1fb40508ce080ef37e4034cdd30dde372a007c15d001e01ec03086d909de00742998069207a1acc03b85592426214c12e8657136a38940a58107046501de034800f0db201dc10f83b50ef242940118bde80ef0184277800f00fa154c03d80690db240f400e8481206a003c030853304ba0b340708f990b2a58e441b900f023e055caba834700ee30fa0abc5330ede0d5c0a18313111e4f5a08fc6d900d240f42a9853301c2165441b807b09de003c81a8f990c7a01840ad825d059a06d4083807f0e06007412f848102a2052424b916d29c2004423b811f1f620bf472e833907ea08cc0ef8077049a1f0c405843f1215047e398876f0cc6047a070c061001e097416686d903dd01f646d825c80d301a4070807b2b3a01f2070d03509de003c03d80610db2007439288432016429cb1c8d870d62287c0d5825d1e3a093c2ca822308ee01fc16683ef06ae4b649d5407d80f601f42a6950a80fb01a403e80e103a20ac40ab890483a30d5c3a74157aa7a01ec351836f0fbe3c9c48a8903257e2432070c06128fd01f6034800f00c2097432f82cd1e56484a034d03509de003c03086d923d601a43bc94ab00460804251835680d31b6427791eb1c0e55b40f6807d206a056c007807b00c2007432b8f99088e112c12e810702ae3cac16681b501c21cc45ef81d100d2047e08f954f1209) (ReplayFast.packedGroup 6 0x24a096c00102590dd6000837488e30004238437180020dc2181c00106050bd600082f48a530004322439d80020e72289c00113b5130e00088b2897f000446944b380025872258c0011be511ae0009616888b0004a9844438002279221fc00127610b6e00082da84bb000412e44278002250a20cc00111a10fde000894487c7000447542e380020b8a1aec00106b90f160008946870300044a7437b800224121afc00106bd0886000804d00b203fc110426d80020c4c188826d06bd0de636186a086cf16246e44359ab5608d21abc76f21d5040e24081031cc90d4609f81431ca50d26408830e866f0fb448343258a2a0aea03ac075120d0c8e85e890685c316940be42d9846213c416ac57b0c610ad6395867b04da0b348748f1505690b4e30082fe858f0b3c0ae42c58bfe08ca15fc00106b10ae618c84ae856b18e440742a78bfe1102151c0dd111d0a6e839830e851f1454220428981560a3a13bc0012c71057e000815e84b700044f4425996f6133a0c4c001030e06241704255875a14a20c8c2891d620642127cce50782337a070c00101c1093670991ac83ff460c7eb41fd828614a20fbc00113cd07d60008fb10cf60d220f7c001139907ae00082d883bb11f4141817a83a304740ba41b98a6611143b98e791f1d05763928335214e13dc127824c82b30044006915f0a59043628b8174819f3fac19a408b80020d5a033c1b9036a1c42024c3f70f9500867128232801307740f6400180020e04010806708fa00041c0802100ce07b492e80210002019c1c08476800300840338001087e00240108001011e019c22181ef06190026024800182ba022c000810d00120084033814302ea056488c872b019e3d7c3148617005211ac1bd867b01ae452c34c83ad064a1b147d380f5092e39dc1a88fcb04b20afc23d84c104b50566086808b0042019c0e885f100c225f444e833712250436004802100ce4974014800102960184519810d03d60562086c00900ce25f40f5810c83db04541918d5a83d707ac010806703ea09640538067229e10fc216846483d700040108067060e0dec23b410d8002050c0108067021a018412c8ad715b221d423b41d580c20962086c0a700ce04342a981eb04aa07544a980790c7d07ae2a980671466254c21f410d8002050c03381ed03d60a8c21f8427021907ae03381f515ae2b640f5847683db00040a1806702b30ff42ab854f021a17c422181ef206d043614d82b50a35022e045810d03da019c12a8159146600044ba83f306fe07da045c06103da056400080210286022a0f6c02100ce062e21f8119088607bc1b34171854609220acc10d00020084a5d80670012185c0148f5d070612c42598146821b00040108067021a056420c81131ebe497423593aa82b30004086814300c2008403381f5011615242ad81eb0459022e033815900124974216842f0116195c2b082a682b313c411a897506fd043603082b8811725d4317404980ce0464010c049004101ee03d82fe8043019cad78020809301240458067021a2b6456b81ea821b043404582d2821b454c010408b86f6012203dc4210cd2144a024c00100ce012412a81f5058e05c48a986890f760434af14077981631340618ba28093008448880670002062c03d803902ba01dc41788ab297618ecaf1810d012207d40a88159038207b4045804883db0b54033418ba4ba19445b1873515f501ee033925f137207d203bc00100ce02b4185807b021a07d40e084af02a2056401c86510a2a2d8cad58983116a0b241bc807708c2270c0ff410d858a043203dc06700f602b6047827712a501ee000865116c61cc433083d3038206fc0ac8151009302f403381ff009207b41e28603021e3854626404992e2290c6274021804201245598066809305c403395a7095e56ac024807b10e2062a010c17100ce569c257891d2b5600040a180ad03fa077c010404982e2019cad384af123a56ac02441fd83fa0dec32885a102b24caa0fec37b2bc501260df81ad032a019c03d81df03fa062c32684c3097e2f245f58bb10012012408783e2829f053c4e0468b829e4de2343c14f0e911a160a78948869f053c1a74199829e06621adc14f06b508660a782188343053c0d0422b829e08aa07cc14f01f115260a7854883df053c0f7467f829e4fca19bc14f066d0aa60a782a8844f053c113424d829e0932100c14f04010ab60a782ac8cf7053c7344113829e044a142c14f050909260a7824888e3053c23845c3829e170a23ac14f08e919e60a788148237053c08d4665829e26fa32bc14f0e0119560a789948ca7053c496425f829e097a328c14f2051193e0a786d68c9b053c3694407829e101a106c14f041919260a78aac84a7053c1294647829e2a620d5c14f035518ee0a793348c67053c5424623829e293a30fc14f149918760a7891a8c23053c3c4460f829e2622255c14f0955182e0a7867a8c0b053c8c645fd829e496a2f3c14f22ad17960a792588bbb053c30f45d1829e258a179c14f05e508c60a782308b9f053c9b245cb829e3ed22e3c14f29c516e60a794c68b47053ca5c4235829e08d22d0c14f26dd16260a7942e8ad7053c85f4567829e1be22b2c14f14c915860a78a8e8ab7053c568453f829e2b9229dc14f133d14e60a7912489e3053c2784537829e450229ac14f21c1)) (q (ReplayFast.packedGroup 6 0xed208dc00902350e761ce85128ba7002432342f788ea0bda2e5c03b0da5100e0048688869300241a4437f8e5e100a0d4c0a703510076004801c86e300241bf427d8ac609f2154c0090551000600083708933172c24c45cd80122bea2e4c0090c5d081e004820688eb002423a42bb894e0aea05fc009017d171600486488b83002451945bd8012284a2d6c0090c31129e00484a689530024254447b801218aa1dec3bd08f50e861de83a0874f0ef41d343a3877a0e8a2ccc3bd0bbd0fc61f8890687d30fa448343eb87d6241a1ccc399120d1186230890687b30f6448343db87b6241a1c8c391120d0e561ca890687bb0f7448343d187a2241a1e7c3cf120d0f361e689068acb174c48344f38b82241a1cbc397120d0e4e1c9890689cf173448344c58b7a241a24ec5c9120d0f5e1eb890687cb0f9448343df87be241a036c06d120d01ce03989068923139c48343b38766241a1d8c3b1120d11ce279890688db2c1c18743c3a46240720d5c00903550c7618e855a85ef002405784a70d0a37f433c82f70a410e7e004896d09590dde31d852906aa375a1a9c1270a5909ee65e8cbb04f632da13fc6d5173d047e08f827f034e0f0a197c5d5120d0afe2398906804326d401042918012129ca5b41af88da241a0c2cbfb28ba30fa0c0cc3b17ea030c5c840f3a13203cc2e58499035e057a079c1af02be03cc2978181213201042c08e7d037e2c4c73384e70206044c1488ec710b6099c7f5852d030a4aea148c52f2132399c2738181001206bc8f08103079a044c020858116263efc7c48e7d0c8e4204373900705223e1433040f38226160484c8e67008206bc0c08b131cfa06fc15f8009045212b47df8f890a5e478427381030916029407984cd027e0f347108376857f00248f086e70c8d06060c085811cce42640048e7d0b82191a112ccd119fa08ec6bc4185812e0e7a0c0c225035e42642c081130012191c0c083350a1642649668e6709ce040c73e81db030a061c8b6859a8303399c2c090990012191c02084e7065e08940d781130e2639f40ed81850b32061c2cb84c3030208a429641819f02179400488fb04e60afc2d18213030235c2197c0090d72193c38742258012087411287130a410896004821b043a168a0d7d0991cce0104004832f044a06bc10d81bf17ee14b20d7c1130082040c84c8e670b0208941a992cd0d6a127419784e7001206bc09c8bf7098a03f400b8491051208c2248c0091c7a07a48d990f303b6165c35741af8226010408190991cce160411281af0922143628681748923044c020858102064264733832f044a4b341a981af095a08c435a84e7276a12742b285f70b8a12422b2c1130082040c84c8e67044a4b341a990d70d5d12468438362835f0cbc96690d706a606bc0ad80090922244432385ad07a60ec42c9800289234c0c05e41af8012084c091832f035e4b3435a84e7276a4a7c32384e700120ec41a683430aca09ca1a9d2cd0d6a002431c83b1065e18648798751042a08742738ad919ea0d4c0e8859a86a72b640ed8ccf000608ec2c98d5c869b14cc37184cc844b03c484c41138226049c01a867f0012044c01a958f252a3ecc35a82250aa606aa112c113252a1ad401a958f044a0024036852d02420d0c16188fb04e508960048113006a563c036852d07b6088c6ab4113806a19fc112857d092225540894225844a1482146c28d27350896ad083db1422044e830815e81f314bc0af40098d4e002415d872b01f2195422d40f982260026004834d01f106861a984fa81f31a9c07c925d0d4e11dc1a6800983421a9c00441dd8a1e040c21841a18cca077404789d50341077633280610d4e077464d82bb09c608920eec6a703b9199635385e700721992271c09527890fb61f6890709c62dd2370d0991cca10a472d46d788525032101c20308d11b566e083c11b611b4e21583a888cf372c1adcba3078236da195c0c30655051e5fe8b4918020fb40a3434786b63542137c467120d00563708033002a09bc0e285ae85170a2c2894119817e0462085c10b0429044e08983468da3260c0c944f589ea241a294c14306250da61b483368a2748d429485128d9f57e448346cd8632268a352c5330d491abe1e9830e849f093c5b246a9a8c22e1a271cd4b0782353a1f0c4e91dba4aea048c09107c105a6367816889bb1374271851c8d4f018413b455b80c2156a271c0c309c5156e13b811487df0fbc48345498a92156c35342c98a120b22353c30d04591a9639881431cb911be23789068a47381c48344fd899e148c27e46a19cfa08d2302c72b0c091a7e5b98bdb0186309a348c2350aee195a347d0d308bd1a3604584b10b5d148e1e08522829f0fb40a78906829b0534187426384c62e4a1ddc3bb06f515961af8b62828f0f0448340f989e2159407c8146841b379440f88012156037470883870d4608320e8c0ff1c2650540e84689815e129c11a4657846a4cbc278406f80de241a326c0dd02e9191610e843882cf1c643538166875f0ebc483463f9fea241a276c4ed120d18a625685ff115e1a8c3c2836f0d961f8c8df8f808c2f079c0f2933e891b030c61e40eb81d6123451d4603a9d202f22c4c4ad115e15dc7c28fd5203500060009238830300040c0433180020cc2145c00105150ab600082ac8ac300043c140938002) (q (ReplayFast.packedGroup 6 0x264833843487c302f49e243cb868614b21e3c5f30b2615621bbc0a904b90dd62d5806516fe14041768b6a86af12cc12d4355878e12841e5433b8a321c641f8814d1eb60ebc3154337841648a41e94325817a1002151c2a301d50c2612e93c484b309645bc42f386aa240a079c02901e507f60fe890285d30d5c60b92c2857714142928687199907d60fa84ae84bf240c12dc17b05e5092612e827b077a065466680eb1b7107d60c282e7185a2f8c0618b8082f705ec37641e184fe0cda0eec061260d05ee0bd8cd88313158c0be417b85d20b9c67c414fa3c204b62618d2c81eb36046bf86691b05029e6b882e91a0100de01b849301e2013e2a1815e806f029c078848101321554014843324e64154a328f510a120fec95d849101ea013c985814f061e1984096803706ee4cec481846902e3554412d412d82e2042c21e812d06ea1834472417186ee240c9a98566829f026431386770fae05ea027c1870312013c04986a881eb02642a9854d0b22162c6ab80d98d0217241088ce31a3608ec6e340a781ea02642aa85530a9a00a48dc849708664154a3285090a2e4aec14b80d910c6029c2c581b903ea0d7c6d340a7892e415407a85530866142401480990aaa46e495d829710c6036424086db092a0f541f083fb28ca066c133814f006e19dc294808b0676198204cc5550a9a00a404c86c7014e42c421c849702e9029e2a9854d015e23fc0b8825e8133029c21c91230a9a02bc21888ff0a1e142404c8248814f0774053858f0aaa0c242a9909d0b1a13cc2a682bb039a073c0f080af216208cc21a8175268a07942878509007e0e9c94a92bb09263b7445d84c3064a2f920f0c55304920784b0342bb846a097c05741dd814e15541848553213a13cc2a695ab03ba070c0e3816d1a5a0e9c0579295216210d426186790a120ffc249886322b1029e05395ab061205b40ee854d015e42c474684351ffe19e428482bb0b261654283849303a20e9c07b932b07be1674a6c82668b3b082c2bfc5290ace240a283c543099a13fe08e815e8577029c18481dd2b5605b405790b1086a14241ff86790a9a05340d681c126161c6428383a7252a0aea053c0a7007600fc8588174814f00a42a680a7074e4a5415d830f09fe4cec1b38a168a9308d40f680ae8577154c2a68f610dce47842618d7c814f029c184854d0a920aec0af454983a2057a053c54d014e02bc8588175007e11d613b85428773056c95d8187077228bc0ec88bb23c109de27684e5074d029e0308277014e1a9c2a4427784ee08d2184c0610612097423a43dd807e16641ee9159072253fa283c03f0a9a16740cd8506861302bc18480a703aa1522283c3b125760e9a23ac6a10871100e6238c430cd23112192cb83018630ba014c029094e0024057832508690aee03a871880e3097411a4029805201c406ac1af02bd01c615d872f001202bc25384870b4500a639780710afe0aec02081d1005203520e8c4f509d60e9a014c009015e01c415d8e7d00d600a410584e281ab00240578071057639f403580410052082c25380d5111e16849da81d10272071c187828f811604bc3318d46823702f434f40d580e20aec73e80410e5e15fc24b848701a901c600480af0552100c397857d00e211d424b8487007e0f5c06a4071801202bc25385a30e5e121c237825c8053129c004802900e2046c35c828f0a0e1b140b783a702a91b1625380290d720a3c004872c8d7300a425380090d724fc473e80688d7300a42bf811b00e200240b683a705770024253832502a9046e25385210d72046a038c2bb00e2046a1c1c3b109e60fba15dc4a70a420e0c23980290afe10ec7f582ba870711d4014803d0e5e15fc9f880d585761ca43938feb0d8a0e0c1d886db01a91cbe25385208e5b39f40aa40d581aa2f9a23ac00908ea19e206cc0d910c63b4238fc07300da005a321c66704b917862a18a3d09d9156e07f855a88332aec03184190632190c46e44198c861062200c28b096606121b4c251136a178477740fd81fe03f21b1c2fd08020d8a144d0b7213603f607e828886770cdc1b4870106750b06aa7837a83df0b040f7471d80c24c3238dc3a70e330ec41f847118cce09da387c2e50c651c1e2bd837104291c0619c82e90c7718ec48146f983c60c842f187390c611bde1d983d507e11bd6030825c8de7009476c46f1875e197e030865e817f018405f46efa772240a0c8c5510a9a0642376c30b12051b8e36e8edd11751b56300830e8da709bc32646b587d2044c1f845479cfa151c24d417f8dca14cc0bf46298c520c3a038c391241501ae038806b06a51a2607881748c430c3c423882310a213dc85588310d4618842cf849d064e0a9c338468587820fba2adc3b30999081e103855a8cff02bc04246658cd20c3a323c06b214222ea088c7e10fc63d8c3cd81110c8e032232ac527059e1b7418786011fbe2ef42cf86a30ce24f343a243e189020f82327c4730c9b0ebc1f8464987e24a641f5429d853a1a7413a4647813e193231cc3af08b118be29390888c2f0c0430b41f5867207d21a7c9d5069d0a6600482988c571304710421f8296087a04cc09910e9088662083368233002408c4105820a0882136c73304d9067e77f819e8c33069c57545df931a0bea2eace4504b510f677f843c86971b741a543b58012) (ReplayFast.packedGroup 6 0xd740c240a19812312c0618ba0802300442be848700a2223400884870afa01442d185a106c2004c119852f26e20a2c25980a081832e5c2468bf881430b040b94051807619fa008c05102b614bc0098011009e08cc0ac852101420b940a1888d007e03dc80183a707461214aca80b70a9a15cc20e80a908c6146c1e18305061e0974398807b1c8206540c2827b1d5e58cc75540a181360d7428982c11091026e331843d03e6022c2a791d0809f00ec05783a28023014400984e51eae00fc030804f083a0e6c00884630b3e0c3c029cfb91215004623184e51eae14bc0a482fd015e08cc2fc8029061e13947ab848102b6180c12e8053001e3d6c7c7873107720044aca82c100f6165c4fa818502f2090c1c4405380a60c1c1ae4053861e198403d82c103ca0fcc029944f2575014e1878e4100f607941f992bb030e026a027c05100c20c3c2728f57007e056c0098085202e1534029800f0932013c1198f0104ba0d2c385807b1c820d7c0da809b813a1cfc04d8dd1048a339a04ec8c50702286c05089d681371cfc6d5404f89ca013a029c4e51eae0544009823309ca3d5c01f80850a9e01440309017061e120429d805302b614bc037837b120607cc16094cf002238f403d82fb02f20cf4aca876f0186140a029c23303be034418784e51eae03b4240815b03ca097495d83b700de10f481784c32526056c29780530a6e1dc407a406f86f6245c820891280a70dec4f891e1052606d445d8eff055e02cc48b86cb134d01460098623046a00ec1d184e5010a15f4027c1511ead01062be80290109004e030804f00a20c3c009821b045216040208015010a4264029800f00de09bc06a406f8922150a029c0152132160402080850922014c90b854280a714bc0288013043608a400a90990b02010404284910206014c0a6833b07e20ebc3f74053820616040798041002a426404280130452086c187805104de14bc1e981510fde430c9664051802616040208015010a0f6410d8d568027004c027c0c102bd013670981b28027004c10e80f3002a01042c09099010a39f4081852f009a01842978491260e483c73d85190286384c0a4828b076601bc71c83f10dc609bc045811a809b16040208085213203cc73e810320f615949918e7b02924b3200fc533011627d445d817f21023d6c71e40138182057c73e801f0386013400a90990b020104042849100261b4c05e4013802a01042c08e7d21320214026801f041606fc0e181ad047a004c02780110a5a1c4c0a0852f092203cc04e92a5080a1c8c02882c10c3a557c0bc4051828202742028515254a00540208581002214b438990990026021424880c10206187c2e1829d00a213241d883cd2892156485184c30449014698881fe8027004c076852c809f14bc248801707660fc413780bd1176132c0278143111a11c439887732ade0bf2027c90304e2022c12d401f809a005484c85810082021424880c11cfa08c402783b300a20c3c0af805304ce007c13783d3201a0174082800f0cc1014e00a90990b0201040428491017a09bc2a140518aca0fc415f815e809f08c402680152132010429684e32575013600a90990b0201040428491018203cc73e8103038207240d881c5242e01bc1e88231029a14b42fb8713257603b407c87230136079404a8e3d1bea116469682e90cc2130c3b782a4802b03040798e7d00821604057801500220c3c027888f00a607040e4806f00a201340af83a71c564e5c4b58f610c360f4c331823080a702bc029812d043a10a4133412d8b0201040278679015e03040af827700a6145c4478061002a004c0798e7d086a06bc1d38f571ca604b400880af0b42223c1ce860b046206fc0d6868d030904b6a749325001e053c083812c829f0c3c26586fb035a035633083d280a7013c057850d002a160402080c101e6040c029815f04ee3b744f683a71eae1a5496a82970c36180a027c0150182400c249815f0a8603040af80f902920054801849300c20c3c2c080411cfa040c214841d08c6146c02781c1039228bc1e9869b078d013e0098011015e0f8410581bf038606b430184cb009e1cc46fb809992061a3412d404f802619840cd83f3120637d41ae825a802b010405785810a5a00541d384930182013c02080150182565402080af0b0214b400a83a7257610a4060809901a904b6289835d0d3d035602080af0b0214b400a83a72576138c1184099815e082c0d4860302bd005606080d5002a08746ab4015808202bc2c0852d072253fc03080c101ee05640798e7d020610d404c8fff1d1a14241fe812d038206c41e88015029e3d841ef84cc825b03dc10981c3065e2c4c1bc812c84270c3c3e494d9173e0cac20140c18b0201040e880f31cfa040c0609099010a03c494a8075276a10c410980a501fa0a24257905f12d609340bd86130ab510c6286852d0ab642dc4b540c18b0201040e880f31cfa040c057806b01820e9c07892950a1a14b40ed90b7037e25ac19bcedd2789030673e80af00d6160402081d10722030410e820b037e070c0d681db01d210c47968861066e06a2218c3b325520fc419bc4610179076ea2c852c81830e4473e80af00d60c3c2c0804103a20304447852d01fe0ecc09c81c7278a1b8419b8230818339f40358129278a355c21483d908c208c406081da8133))))) (q (q (q (ReplayFast.packedGroup 6 0x57c05b93b508be4dac2fb81d90182000c36f877c80af004400f80bb07b60e1423c80bd00ae14cc285923108020a8c5a04057803e02ec23c841d00220004009809b04660f341ed83d700ae05d428d84ff0bf22f9c34d80c080af14640a193710649007e03080110726153c0098001046611e4298801f0b420d8444689c4803f004c000823504ba08cc00883d907b6007c04a80b700aa057c09481d8803f15440098001046a0974119801f00220f641e683db00ae07940af80a101d23cb407c88bb04e9015e2a88011072611e40098001046a09749a980568183004c0008233018245741d4800d111a07ca060c0110002007c05d8013013608cc1ec83db07ae1184305872f017a0c3c25780a100ee024433489711502313c0a484ff078e512204dc3db025a118405e80d4803f15f42e580c1003e120c04d40c1802600042be85cb046602ec00883cd0aae17dc0f480c108f20ea4b0a94da818315f4082401f802600042be85cb046602ec00883db070a063c2aa86970d2a007c0c194cf03e600340a083a908c219e412580dd05161dec07580c0803f1a6434b857d0176004c00085cb046a097433d801f0289063e00980010afa172c119818f020a1c4c9d586c6831f15f40f9800d020a0ea20c1c1450afa172c05d8013000208d400f825c82cb0a840ec409b8afa0414096401f80260004119857d00220f641e683db07ae05949a2809b001a025400f41658a66004c00082330afa00441ec83cd07b60f5c0f3830706fa3e3c7cc80d5099a484417a81d8828b004c000857d0b9602ec11a825d00220f641eb835d06be52ec2d886c281f3000400883d9079a0f6c1eb801301f205140b28441101e1c941ae4165861e060c0c78903095e324c0b282ed1901063e18787310a52059665b8669197632447cc8164830712bc1af8a9f153a32dc65e82930e7e1c2c1998a16828b03e4030830f000200441ed8013028a0c2c29b8cb70cd232ec648956902cb083c0764145920632a425782e7192503e62b180f9028a0594107802302ff0c2c12f4165802202f4230806101f2097400083d907b6004c1198095016e002c02a83a903b2153c0f98023040204a40af414580c203e412e800101f600441ec83cd07b60f5c0a28479072a10ac20e8393030605940fa82e506ba007e06a801e828b018407c825d000200441e683db07ae004c0a2890300ae00ec052820f04b6022c1ae88bb02fd015e481846107b20f341ed83d704664d1422f8663001a0ea402b81f50a6212c40458bdf01aa0ca4149912a828b018407c800101f600441ed82e5028605140b2c4af01221eb40b2414580220f342e5820f06260c2c28a8bdf05d503e600080fb00220f6c009822d046a00ec2e580a50a9e07cc172815102ca1ebc3ec815f021203f4126804502c6133c12c8320817700445da846f0cce000407d83d907b6004c2e583a9046a002c00680190cfa094405d80a101da40843d987db141e03e42b185b30b0e374207cc55d0b660efc2c2818f19d103b660a8b5d01862f0a048c2850bbe030c0a24001802200045da84290af20f341ed83d701223a4c36b92d90016003405b93c501da097431885a10236057c1ce93b501160612076c5eb29b5024607680910446000400883cd07b610a42bc80d10a2e14640a1845f073a061c0c285e50d1e0d72076c091044600440008bb504ba08441cc848107b612bc298842907b20f341eb80132bb603b40ec80d10282040c0a1813f016e05ec76e869d051a09e2076c22300aa384c068c68902bd02460088399090200045da8531085215e41e683d70026034410b8091089206a40cc8607027e03b473d82fd0ea23d5a048c217090214c40a58151104e39ec7ab875105fa024407c819999ea333c11d8d5c81f312040cc815e81a300440008bb5085215e41ed8013278a18cc08d8656800310a400883db08f21a0c0d986d7090200441ed842908f21a0c0d986d70af20f641e683d7002602f49e282170c2a12a40a581510ad6074429980d1000203e413686c1055615620e8d3c506d606c426641b38016003401d80bb278906c607e815e8353464caed8675045906966d48dad0cd236aa0cdc51722ba172c0ba41998d124a54206859b099a1a542ac41878af2318a07dc01107b20f6c009811f00220f641e683db07ae004c07d4183802602bc214823281f706540d281f103062ccc07d8a5a83070a549a641718d9a0f8a0a7c0e105c504b6240915d06c1046e9df888c820b00a4363401180c20042081c519028612ca068c1f1248e2a02008c01100260ef437f84290c46004c057823304ba03440a181e5111a00fc081810502be3cb43448129074e15442b981d900aa060c97a8dd70a6e015a082c3fb0a62008c06a830481a3034412e40d594f2296c0618a7e81a302bc08180d106ba144c06a800b001a02dc0c240d5802602bc119810301a214c40af80d506c21684305852d26e2153c85b92f5074e074476e9295276a168c9a740d5815e03c401480d5074d040e057806b02bd034600980af0466034401f8487052203541d380f781e2057a06ac48712060c3c2a78573299e057c094870b095e02842d3817081a314d404d4011802600442bc842900a202141d0800b001a00d401f888d0b4238c405b819901a2035407b920f09661dda07bc5d30cb20e7a06ac5a1073a) (ReplayFast.packedGroup 6 0x70c0d940b38072000403480dd081209242a440618aea139c12e854880ab000c27a805d009a00e400083b307de1024316861b00aa3d8419784c502ee27f4241855b0a1a297458e8a9f025233340d18aee80ab000c27a805d01fe00e400083b307de12bc1548b770d8603040a4812900aa018453d8a5d168a030c2218ad91502008c29f40558906035452d8aed13fa01542798ab1033a2392030c0390c3618b42668e5d22b23aec7c78766809b00e4000852d1e5a431c1ff80e9000611840308211017a0132030c00308c206ca02ec06d00e60d4a001c061077a057c02e8003029204ac09380ef01d2047401c800107f610dc316861b1f1e02cc9e280d504220ca497a804c816711342278be70371000e03083bd02be00e400083fb086e0174316861b1f1e16841b08003024204cc1948772800700e42d08061077a057c00083fb086e0174316861b1f1e000c2258772800700e444783610b4200041fd84370c5a186c7c78531000602cc2278309020a14b4323843e820b05b402140b3807200041fd84370c5a186c7c785a10ee50176030803900020ef41fd8437016612bc02e844f089a057c5bb830f03b2167c30d862d094e17fc1fd853103ae05240958129023a0b047bd85550b1a4564082870d168650c4b0141d9894e12bc30d862d07f614c4187948103ae052409482c11ef6239484084710422085474b41d7894e030644782c0816701740598039000201841de83fb086e129c0af8b770212186c316830f0812049c090813306c20d1403581831ec21b0c47285ab0182373c3f88c6480bb00e40008061077a0fec21b815f061e075c0938535111e38c401c815f00c20c3c1de800107f610dc02e81d7024e223c4818361026614c412d81d925ea0f542c9869d13f9076601c8061077a057c18781d7024e19e409f853500d609740ec41d7807200041fd8437278a087410880ed254a07440eb8f2d008614b20ebcbbb25e9017601c800100c20ef41fd843702be186c316853106ba223c0a181d70256049c07780e9023a4a9406a80171ef60edc2cd805c83b34f14501807883af084456b830483a31024050813d0b4a16ac0be8bff07822d320d9c12707c100e63538038827b34541f38b6c807306cc09e81b30072179c0d98039050506ce0d9842d08f906ce03c8235011e06ca09ec13d015a0a0a09ec13d08b506ce1a78078835335345be83c11ab1068630b85ae833f050c115419b802619120ccc1e71205061621287c90b1613e44da81850871063e12b87070341061e2878432825f04bc21c4185802608ca0c1cf610b1a17620bdcf610b7e427419790b52c0a1d2a0b2c3590871058e17282c0828b0794481412f802608d2096c357120503ee4f6800101f602cca1d811a822f018c2d38ef903de045a08dc30f02b6385481a955f0bc24cec2b08d5681f70c3c4f680af02b6000408d90610a960bdc1d380bd006a00fc28e8b5305a203ea08dc5790ae6180c201410f815e186c1d540fb8832240a068c3d52b290306888879900ca16ac3fc8354814b0144068409b9576255c11d8c1901862f1a02cc4e509d6057a02bc57909023a4c096401180b20a7c64740018022000415f830f04de0f641ed80bd0136015c2408b3b01aa2ccc2e58669084a2cfa02bc09b00ae0004008826f057e06bc29783d9079a0f6c1eb80130182029404584b1033e0a4c266816504b90296000801300220f5c1ed83cd07b214bc0d782bf04de015c04d80c1001e02940a193d70e6208cca9b851b02a2153c2ab91b5033503e60878162818302f4330835f06ba1abc149931127ae09740ec823311760a841a140a5a97612b41ae409b80ae0044000826f017a0afc0d7852f079a0f6c1eb8013013602949e2825d0182046c1ae808b09621c9414983690ee503062bc8187020639ea02bc011000209bc05e82bf035e14bc1ec83cd07b60f5c02b8579013602940c293c5018204bc28986e51f0a45fa060c3b502864cda052ce9302a2052c10f8f570ea24fba04dc4811d26035202bc30f00ae12f42888b3b16661dd43348661167d015e05280bd061e02ec060842501f6240c07c8c3f2baa25c402b809a81f7050c25540f9873a04bc7ad834d09160b04075c31b02f2030c17d40c1834a37fc987812e81770c3c33081a5017658cc25f40bb817a374462795d50c0225c2052c30f297612b428986610349026e4b8842725820fda02bc31905a5000600080fb11c9007e078958501fa076a000c011003e0e44009800107ae0f6c1e683d901f60e5c1cc815f02124a5407893b500ae08cc344888d0282384c0f98663011604bc1878045216e4c9439c826302c6329465386691945015e02b80fd2b09015e07893b5252a120416b8057041e09448d8853100061a548da809b06fe3e3a04dc35f0c0a12bc139817a80af03f407893b505ae029494a8481045a075c030830f08f20a3c29881e70006166c34a8f8f0dd1007e02b801f02be0424057809f01f600441e68013070a23d416f82cb103e20a441188010f3a214447784151c160fd447984d111e22ed474480c9061e09747a580470c32324202bc30f003e172c057801107b60e140af8151051214ec48782cb103e200479395bb122a28ac484401f800200441ec83cd07b60f5c00982350466007c05d825d0136015c298846122ba0ea40cd800b001a)) (q (ReplayFast.packedGroup 6 0x4be001812f048a3ffc05e8c0706da2e7a01cc4ed07d1000e01c80af000509561d983ee80e3199c03841a18342240a010c667004106163338184831f199c0c741838cce060a096c2e5025903ee33380fa8237199c08d40bb8cce02ea129c6670dfd09463338478849b199c37c424b8cce0f72103c2e5040d09263338b60848f199c2cc42458cce1582121c6670d2108f61728512841b0834481422b9ebe240a114c2e50775089618b89028233199c08c421f8cce0b62109c2551205082e15a8902840b199c16a420185ca0cc20ffc3b5120507d6333837083e70b9414541ef8cce18aa0f5c667084907a6168890283cf19ec48141e58cce17320efc6511205076633389b483af2d8c48141d185ca094a0e4c66707850706172846c8373187c48141b78cce24ca0d9c6670b8106be33382dc835b199c2de41a38cce53020cec667125d05ee33393ee82f30b942ea41778cce175a0b9c6670ba105c617284b282df0b94914416d8cce39ea0aac3051205054e333956082870b9422241178b72240a081c2e50fa103d6407890281df52ec48140eba816240a074c88f12050386446890281ab3dec48140d18cce4cb2060d3ab120502e63339332816b240c33393368167199c99140a98cce4be2050c5371205026677f890281270b94422408b87e6240a041c6671c4901fe172866280f71ccc48140798e56240a03bc2e503e501a6333865a80cf199c32e40658622240a030c313120501760a1890280a70c04481404d84d6240a022c2e506b900ce172808a80334ca421040038072000400180330c360ff40aa4003800606bc231815b00320174503819500be014c054830f00720004204862d02de1094034823501ba27c401881cf036e56542c1807b008a1a8c07a80431c2a25c40268dd1197633a46dc8dcd0e8618d414087a3071d01360268669048e339a026c24719c9010e6268c4b0cd2313a019c0030a82006400181af02b6281c01981b708c601740298039008600c4447860b058205e40a982390711010e00181af02b600645038033039e07040ca80530a5e00e400084092b2a010c108804d00fe03445178483156e1afc54e8a7904fa05f2026c003035e118c0ad801900ba014c7c7804d1206144c2588c3f003605ca026c0030152118c7c7866100a63d8425e80330072010c10885ff003206bc0ad8a07036e070402e81950a5e0004204888f028603742db8e5d1ea21c5402687591476134c937847f2abe1ab45d48c1502fa308a021c019000606bc0ad959500a614bc01c800100d2055428780d11ec216dc7a890028067000c0d7846302b6006450380a9061e14bc56b803300c203440218f8f046a19840e483d280c315040014043803200cc001846301520c3c0d7815b00ba2b5c297803901a21b2c7b08f8f0cc2010c06e81491cba1a6c4fe86e71856385408b955e808719e444785a102060a2c6a44033807200c4019804280bb012ca6295948033000c23180bd00310156041954c8033000c029801901520c22029c2f7000501366278d21047233a200dc971063202d41fb40198036000c054830f02b6118c0d780390002015405e801900ba013411980610cc201dc02995670cd20282030ceff29564784159404d8072000c026821108c6006c05e830f035e0004076805303a1017602a804d028600e444780030a5e12f402e841f0c5a186c10886a51ef61b9c238405d8072006c00c805d0006118c05e81af015200040aa83fd00c23e3c33080eb01221d644b88c4e80c30c3c2c180538b3e014a02ec00308c602f4054830f035e00e400085b70df618b42129567014219a4233401980aa013400d81430072223c001800100ba05541fe801908d63d8436e85fd22960e9200cc039000205541fe90c72106000c007804d0a82223c0ca806700c2073484e870d0d320ab42d780190006118c05e801b02b606bc01c840901da01dc64687ab0f621ed43e2879100ca385403190df169901966188ba9183630b400380a280c3003c10282ad0e110176007852f0072107c316861b04223dec23885bf040901560018463120602f40b180ea8087182c03c401b800602a40d7852f007200042a082f7003601a444783610c5a186c10e804302da14b402a8f61066d0156297805516c24f142c68edc80ab240c0b184fc808700e400d888f12060004034821d00060bdc0ad81af0086024c171849f170e01940b840438072000400d8069043a0854316800306c2223c29a82f70a82056c23181af015214bc00780550bb6010c2aa858f1c123edc2ee81eb00160a4c05c85130d3d015601c8001003601a430d862d1ec2223c481821d042a14d400182f70a820c3c23181af2bae1c24005831501720dd40b886108037000c17b854102b6118c0d780a90a5e00e4000804d043a055484183fd0036015402e93f101c101760b78f61020d0156001815b05ee013401c8001043a420c863820b029200f41bb816f037e06b402a932b1ce249c202ac3130131006e00d81c30b3215d41e4803d1ec21c349f887f7213a0eb435994ff200605ea026c00308c60f82021d1590bb5000e0af804d0006017401c84610002002c00680ef008602e4034821d27890136001805d09ea00e40008b7708c211bc02683b301fe0fbc15484af00aa01a40aa850f0a120ff426686fb00c2060c7c78fc50166) (q (ReplayFast.packedGroup 6 0x2fc417c407180e20c3a021c043061d0816a40830e8307060c1874057ac020c3a001c00300ad02ee1878003017506960d2830e813b0274187406f80de0c3a100c003262507d60018253061d07be00188aa83d70c3c001825083cb000c126830e8093012418741dd80060e8a0ecc0030741075600186b483a7092418741cf80061922089c00302250726122830e8387000c94c41bd861e000c121416782ce0c3a08cc00302320c3a0dbc003043e0c3a0d9c30f000608120d7c1ef061d06b626d830e817f000c05f41a380060d220d0c1c9061d04d609a830e833f2854187419d800608ba0cdc4a5061d065e0d7830e831f000c0d1830e831306741874187800618da0c2d375061d05ee187800302f505de0bb830e82e705cc187416d861e000c0b6417d800642620b2d283061d0586820830e82a7000c0a9830e829b000c229414780065032097d281061d0346187800301a104ae0019314817302e418740b5800602d4187411b80060772059c30f000602ca054c00301520c3a087c30f00062f02081c0030e3903ee960830e81d7464418740e9a04a0c3a071d275061d036618780032459035e894830e81ab000c8ae40c3a1fe0c3a05ece41061d02be00187128107020c18740a58b520c3a051c641061d026e0018ea9061d01a6034830e811719b418740899d4e0c3a042c5ab061d02062d3830e80f7000c4cd406b80062252033c00312110186337830e80b319c4187403d9fb60c3a01bc003084d00d6033830e806314e435884c5035500be248849a805312ec52d8b1b0d0a2cca010c0312006565200dc0b70c710056001803b074602142be9396800f000cb0d40058b421102001c30f0006190c02c4003800a0654030802f002a000c2048d572c02301c6e0819b042232cc0c48d1a800b000c6ab8003002a37040308c07003600bc204819b0c8648ec0e58cb3032a338c6be80250ac6128c0be87ab0f62346c3da87c50f22028c0408005000e01fc0448d6900a6369a00dc021003601840018cb3002a00bc2048c071b822e7c2b181a702fa346c2fb860a804300bc00a80030026078200dc003002a00a400d8061006e008401a8718806f000c00a83af07e200d627a815e8053018400a80030052078401f83a70af23ffc0f54029802a000c0148035090e09fa01ac4e910d600bc00a8003021e3d843844029802a000c0f0933b173e125c03192951185006e030802f000601ac0458035005200f4009807b004200dc00d4029806a022c01e803f003701840458003006a1374035802903d2006c624403d80c200540018221028e030c5cf403580c2000c04d80350079026e0018015013601ac030843903b2165401c808b0236312204dc06b03d6000c23a408b80d602f203dc06b03d6018401780130042005400182770e3501ae001806107f610cc01794e90c5a01ac01a847480d7022c035807b005e000c03083fb086653a431680e9007e073a03dc00300d61964017806107f610cc00980150b2e058407194e90e1e359c011823d00f501ae017806129d2186c913806700d60844052809b0c750296001854300464fb204dc06102b6489c01794e90c36019c0358643032a0844045800300f62e7c03182008117005400184ed0c9901ee017800300c20fec2198013002a060403d845509da0fc203dc061002a000c2048da317ea34341708ca080d700bc001806107f610cc00994e90c5a27f47ad8483033e3e9a030c0af005f1a9c1878003005e0d1c0178003002a05343dd8060805f018492e847700c2000c00a842f07da00bc0f282c9158e3ba2030c003031e000c0b24015861e0054030805880cb04c45034061839a190a02acd5f022a1cfc6ad403d80621a2a00ac059007a0c3c00a80031afa32cc0308c490d4e01540ca864280ab000c20480af180e009402a922480c3000c01e8cb308123b7c671819700c202bc0878c07004a48943d8879101be028c68d808100ed0186081846480b3000c6ab403d8006497c0e181d5033500561878003002a1c445648ac7007a173c1a38575035a06cc112403d802a1c440018059007a082202cc56f03e900f6047801500061c445638ac906190056057812f007a084400a806b00ba000c03d806500c2008c771805908660fec04d40598ade186c7b0821100c2108c33580590d321c3202cc61b00b101ee30d807b00b34274321403d825e005403580e100ba15bc00184f1007a519403d808b007e13e426280fb014a0e9a01ec12f002a13c402e800301c200f45638fa70ce62c0402c8423000610246a98c8b1a962dd4614856d21b6049c50381bd2401016602e80031592146a01ec003017a0fec7d384511c4d0056070805d0006085410e8015007a10cc0c3946520aa142403280611756035c1338017053a3b740958059265501ae02e812f00060354219946507f601ac1088ee500ca008c04dc003048a061404d8b9e80d7000c06a84330a12061c097856f00d6091c0db8ccb01b101ae278800301aa4154070812f0ade03ac124858d0b22074c03580311a5a068426140eb832a03660018409191633346a540d581c204bc30d856f0846092c06c80d501d5092e01f80030492073e01b83a681ab017400184f315920352075c56f00063a9c5648ac704950366321805d025e15bc0e780d906d203ac5dd40d99dca186c2b7800301b1) (ReplayFast.packedGroup 6 0xc641bd406b8e82157c15881e303ca0c7c2a283f90bd215e404586f5109a215c0ca81cb036a20043f3841306de053411b824e806b373c2108cb516622cd46048d1d1b82016439e8741004a021c000884b10ae05ac6da87e70f561ebc3d887bd0fb21e4406f840b0f520bbc0f1831f0bc617a41b78dcd0e0200d2010c0191ba632dc2af8367000201446db802d0c121ec43d987f30fb601ac633812900420e34355807d19ce06d437a402180420d6a035cdb7091215a4042835b0396267202ac02700aa009c02181250052015c03582b11abe3534648802d0c121ebc3d887b30f421fcc3ed8077042e05442dd8cf518b23214667856901ce039411c80cd1f0501de6488115026235346ab805100ee008464281e906320f1203bc02d022a357c39e8d590abe15a41c6806924de06ec03e8cce80d7010c09280d100ae009c1f68d591abe35345be8f871922157c01681a7243e05a43d887b318b21fcc3ed8151029a13c42c38d5d03124f1202bc04300ae3564013805700d6043c02a406b804e015c009806b0af6042c0d981c50bc6355c56c8f87022a357c5f08ad719ea35340438051012a31646428569078a1fac18c832c80d7015c02a406982620f940a7405b8716021403d4029804e17fc02a802900af06fc37a4029804e010c01485ff00aa015c02d86f50bfe11741b3800100aa06540e582bb0e7e02447cc80bc80b711742ff801906ce000402a866503ea056c0a781cb0ca6559c7cc80908053009c2ff804306ce015436a8057005207d40ad814f03960a14031806a8053009c02185ff08ba015c05580550dea17fc1b3845d0002014402a86d503960e0c12a83ef0052384c95083af033a068405e40578bfe0d9c22e800100a21b5402b84f508e60b8c0ce81950c4a32f202bc5ff06ce15040fa40519ea249c40fa84908087010c013813700a9010e257816302a617b42f8856f01a201740fe81df04c20a1c570816d0a660d7a01cc3af04de00e2013c0430ae2009c02881cd21960222028c0430ae2009c05986c321961bec99289e3218602240e981c7092206f411691a7011e0144297815b23c2218c26683af030d014601386c3008615c486581d3092202240e381bd234e02cc116808f03de278c37d8151032e00bc1e78b29036205da021c057004e010c83086c2808701a4021811900020142021c0690086009ca1081bf0166432c99281b7278a0624357405180ae01a4013805100b64a240f4931b015201dc119405b80a2010c03481bd0396015c0ad802706e602cc36191e1257608cc21e806f04a901460218069037a072c02b852f032a009c0a08051046606a40b1814480af01a403f85a1021a0d84286802701661b0c17e805d027e123c0af8b77095e081c009800100b608cc325805680ff009c07b86c280d3054401380b300d2260c0c54069804e1b0c0348043005e355c0e581e10afa39c4861807e805f07d4000802e80ff355c107857e80d3009c297815b0d86478471c848109ca126c8d386990d2a1a5c00a808d03de06ac43186f70685016e6d382e71ad101462bb80a9090205b2021c043004e02cc17186c305b603c424084eb16ee1c842a381010d32239466281f1023e08140d1805b07320f2a021c13105c6009e04e8069004e02fc2bb810302360364108809b0bda17bc286947905fa0174721812c804f009c3818069013a0524028959d0dfa1c1403f86c9016204641198043010615f40ec80010c9d01fe04e802700d20524028959d0dfa1c1403f80b1820e1bd203fc7030232010c0008056808708cc08c870300a202ec0ad81e902b201da013c70300d202740a480512b3a1c14375802702561a9c10780bb001e010c3648034808701fca7580431b96119c6628dd10b0e158c5a88e9c808702c46e68d1d047e09040d28023008502c63328db9174a02c436a891480ff32d465d8665196d0146381870523f201442d08175028201741038013046601fc0f981710349014635d86a702960004028871900ae2ca4429414980d2072c37a409d80d21c0c38280af013a3bdc59b8b1d09821a1452e409d80d21a9c04e40bb8276078204ec0af00d21c0c38281af03960b5c16681e10276003c1af809d029208bc05d826f08ce1b5403341af8dea01a20d4c653057501a603480bf1aae000456c8577013652cc20d8095829205b2034c09503da01a4092c0011aad01a66ab87050e06025411a86af044e06a40d7812500d2003c0f54125846a02ac37e87050e062b5c357853106520f54092959504de06c20d7c6c902a247e20d4c3ed00521abc0a581a907de08941d7800f035d025636880130e06508404a87050d5e126c364841b03521c0c35787050de20fba04ac21928421c0c37e8705015e1f3c1f686af012a04ee0fa8224812b14bc81a8151278a08c404a844f027508be0bd811b28f106ae000803b03dd05361c686ab0b69033e3b789f51c7a0532051c0a3045d00c60d58031093a131406741ab83560fba117c0e91f860a6a05cc5790172036419141aba5420ec435b86b1035508ae31483390b110636696818d09f508960f58001075e1b3a110c4ad073e17fc31e808a843f0d0415b8912842b0ebc1f7421380ba002411580ef0d4610ec8cd847b1062084c06e82170181036e94a80db0d7a174a104c7250dca12b47c083350bfe16b431e82c30116)))) (q (q (ReplayFast.packedGroup 6 0x17c59340318e3e00c2024c2f105de1ea4425823b0115011e35380bf0346356a021c21f06f501060248066807b055c033403b8c42019a01cd2ad00cd00d60d68066805709941bd4029aa7e0dea013d63306f5009601e837a804303ac033401f8822019a00dc40b00cd00662078066802f147c0334013857a0dea005c33d06f5002619f837a800f0dbc1bd400580ce36ac5fd84111b41000e001815f000a148a001c005075e13d400183eb024e00141d784f500060fac039806d0a5a019c0ad805f013e055c48740038006019c00284f502b60ebc0038009013e00ec100802b03aa017c0ab897e8013001c0be8203000a13d41d7800903aa010c05c8070801300142b981c301aa002c006810d0035001e002848101e200640098009021a168407083230c7205bc00382328013000c033809f000a0e6494a84f502b600244bf802702ae017c00f4009800a0e5c94a848109ea0ebc29881d501fa052c8ac832706c500160128023001200140558017009e010494a401780ce00945bb92d7121900160338025004600240ad890f002e03cc5bb890d070e42ac7088d4b01ba1a8c10e8004802f019c012802302b6243c28f853d1046214441087f909b20024084802116ee24341c390ab041a32ac5fe819f01ba1bcc472810d02ea032c26a802902820edc00b4021804600940108035018100860788020806b019c1bd80250046056c487851f0a7a20843fc84d9070a067c4728113104621440868029096a13249da909b043e2402014c45708b218f40b782c5011500561bd800903ae00a4a9f8d410422083c00a402986f600240eb819902020b3c10586f503190096011815f06f640d4132888b09c200941158912804b0dec81a891302c2245a00cc6a70031008e0018914803302fc0d18d50802b019c6cf8da508222fd2003c5310af2005405b800b076e012c0a38007092202e40188edd0b5a060c2798050802b00340a0809705fa051a001c37b00ce1ce436a831d004a14bc001806900ba00540008d51158e02d200ac0031aae019c07d890b00ce01a402e8025000614bc36a873904de15046ad817b1a9a2b5c1c38e7902a63564040806706f6028c00a897880070dec03380230daa0c7400c82230436000c01280fb0dea065402d815100524a248d4896904de36ba014c37b00ce0c7400c820f0446027c00186d500ae054401486a30c5e1e5c023402386f6019c012800300320544944831d0446552403240198046019c012806903d2037436a800f0032016442a87a70ffa00d41bd802502b600540cd888a806b019c36a8059109e00940ad80fb000613b401a803904de0ebc0e483ea806b0dec44b852b12dd0066033802501f6000c2cf80190072242a00cc081002b0094007891280070dec012852f063a1ce41c28013000201a437a805d032a005403580190af2000c0b6401980ce0dec03480250a5e0c7429386d50e720bfc1198b211b862c8c58f80550e7a1eac00c87c51aee0d946d2805302aa35941fa8693006a034c134406b86f6019c1c2831d0daa027c111820f082e015c40288010f3a011e42680c5048203a200ac37b00ce1bd40ca802500d20c7400086d50e721a8c01380af01c2027c1118015124a18bc6bb8c5f0f2e0324062804701f101a615c837a80cb019c36a8db680b7019c36a8cb680af019c36a8d1e8053019c36a95fe8047008c1bd4025895e00a41bd8067004a1b6418e86d50e72057c27b80192446063c6ad8dc50dea072402b402980ce0dec18c80250e72017400c805b00ce0dec36a873906be54fc6d581170051016e033815f004a195438b891680af07d4197813a80ab300c9128cb080a317142e9404389ea01d4018403f88f648da01bc1f50c7e07aa01ac0670f5207ea018c3f100020fba016c05f00c600c2015c4f5039d00a64ba809a804b243c48985271bba208c428881f1e4e04d41bd80e3098e245c04c89008047019c0518916804300fc0ee4019804e010c0148021017e062c05f8019037e116c0568192803356ac05f84df08ce36dc18e80370032374c01283e312a22acc0fb80a518ce0f140b3802a80430ac401380430052015c02a802101a20844081803500b60004028802d036a12bc0118d2319d608ec11c8dd518a217ac227865e80b7009c6e4802308d101460138051039606d40f0824f0b8e07d40ad805b23c2058c04c806e80b704f400781730476559a028c02503ea01940f0402582b6053c27782e280470ac401380430052015c02a802101a2084408180350abe00946408bc31966021c0008051195a008c016805b010a0e1c4ce402d80d200b40ad84f5042a07aa011c1cb036a03b46398023046e32a2016c069029e0b8c25a86ce804b0ac401380430052015c02a802101a2084408180350abe009453d8c0714f200045ff802d0c121ec43d987f30fb601ac1c686ab0bf601f404a812900ee2f22035c1f50782056c2a08b4d0396053a012c02700ae010c014805500420844012816b0f621ecc3f987db00d6346c000807b03ea04f40ad81cb140d01ee02a8027008600a402b80210422040c68d80011a2a2adc55c82b101a200d42af838d0d5617d403e80950252330c03bc1b503220c0c0bf406b804a05ac3d987db0f621fcc3c887af0fb21eac3de82b1004e010c014805700aa00840688211020600d404380df00d6) (ReplayFast.packedGroup 4 0x2c00984070d6e0a6447240158a5e0036001815e8017222c001c15b121e011c01180170a7a2074403804102b60034005949101e200bc02180031241002e01180170a7a208c4288221008e008c006800b00f2005c29e88290fce056c014835f006a001c0eb81e709ee00fc158819928ea012c7b080e1023a035401b8014801b008c02380170a7a207440380410016208c428815b02020034018803509ee0b3c36e804b01c20374093803b12d225e400180d70b3e04ea01ac02304262432018c023008e003402e8079002e14f4411885102b60b1c17980a10c761bbc0dc804d0c7a0184045859f0bfe03d421d80830006112c22381f50cd600c2006c0db0045002e011800d01e2037402780170a7a20a43f3881d1e76002c00381c1121a1c940ae883112261a8c1538034801b008c0ad804f002e14f4414879d10421fe440e8f3b001a017c099803d018e012c0ba8141027e1c7c0fa800300a2557c0ae80c303f1014600b8081025e007c1aa400d8046056c027800d002e14f44118851027212dc27b84f500a2014c02282090065014e0fa8da680a3008c19c823d02f21c943bd863d0309013e00b853d10521f9c158800b000d003602384b9020203fc0918121023a050c897804b03b6003405b869f03021bd400081048097011c04f80fd007a)) (q (ReplayFast.packedGroup 3 0x1140118015073e355c56b80cf19e90006011800d004e0024023800d000600540118027002e00a44248da716162c3458780010a8205446d0800517f6007c00c801b08f608440bf8d110092024c66e84d70022166c7f54029804600342c4823d004f008c0ff800d004616240138d48802f011c01180290046003400b80099a9200242c48916802f00bc00b402d800200b2017c04700460844111817f02ea0d443074017808e008c0068589002e0ac42d1820f02fe0744114801d0de9005e0068047005e005c69988e31afa029c0008211041e00e2017c047004600a60eb81e9042e03ba00bc013000600aa009c023001a) (q (ReplayFast.packedGroup 2 0x46006800b000a000419c80070fc62144004805d0222018c29187dd100e00444b981f900410046012800a801f25bc0b2898a801308840114005801a008c001800500020ce401986f5008a007411088570fce00ac0034005804600340018001000a074414380451a66003c0154005801a1ffc0008d2705da) (ReplayFast.packedGroup 1 0x180010562004c0154001801a002c0118047000a01740008339000e1f743f1811110a2018c29184ed00120044007802d2069)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32560 : (runProg 6 (evenMask 217) (s32560,get4 s32560 0) p32560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6627 := (m.poolC false [30, 63] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h23 h24 h26 h40 h64 h78 h79 h80 h87 h90 h110 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4201 u15 15) u26 26) u79 79) u90 90)
  have u81 := (R (R (R (R Z4202 u15 15) u26 26) u79 79) u90 90)
  have u33 := (R (R (R (R Z4203 u15 15) u26 26) u79 79) u90 90)
  have u97 := (R (R (R (R Z4204 u15 15) u26 26) u79 79) u90 90)
  have good : Claims4 f s32560 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1105,(R (R Z5631 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u109 Z1930 109),(R Z7022 u40 40),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2748⟩,⟨⟨Z194,Z3883,Z194,Z194⟩,⟨Z1368,(R (R Z6168 u64 64) u128 128),Z1368,Z1368⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7422 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2879⟩,⟨⟨(R u107 Z548 107),(R (R (R (R Z5235 u15 15) u26 26) u79 79) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1503,(R (R Z6597 u64 64) u128 128),Z1503,Z1503⟩,⟨(R u45 Z2309 45),(R (R Z7596 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3092⟩,⟨⟨(R Z960 u17 17),(R (R Z5306 u15 15) u79 79),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u80 Z1668 80),(R (R Z6838 u64 64) u128 128),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2558 113),(R (R Z7765 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1136,Z5678,Z1136,Z1136⟩,⟨Z1973,(R Z7101 u40 40),Z1973,Z1973⟩,Z2773⟩,⟨⟨(R u8 Z263 8),(R (R Z4935 u15 15) u79 79),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1403,(R Z6354 u24 24),Z1403,Z1403⟩,⟨(R u43 Z2212 43),(R Z7462 u40 40),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2942⟩,⟨⟨(R u80 Z596 80),(R (R Z5251 u15 15) u79 79),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z6658 u40 40),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 Z2332 45),(R (R Z7631 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u45 Z3119 45)⟩,⟨⟨Z999,(R (R Z5349 u26 26) u90 90),Z999,Z999⟩,⟨(R Z1778 u97 97),(R (R Z6877 u64 64) u128 128),(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨Z2633,(R (R Z7802 u64 64) u128 128),Z2633,Z2633⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1164 23),Z5848,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R Z2021 u40 40),(R Z7152 u40 40),(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R u23 Z2796 23)⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z4987 u26 26) u90 90),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1432,(R Z6462 u24 24),Z1432,Z1432⟩,⟨(R u107 Z2235 107),Z7493,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z2994 u90 90)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5268 u15 15) u79 79),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u23 Z1577 23),(R (R Z6708 u64 64) u128 128),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u80 Z2479 80),(R (R Z7661 u24 24) u40 40),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3177⟩,⟨⟨Z1027,Z5477,Z1027,Z1027⟩,⟨Z1853,Z6942,Z1853,Z1853⟩,⟨Z2664,(R (R (R Z7836 u40 40) u64 64) u128 128),Z2664,Z2664⟩,Z3540⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3860,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1254,Z6046,Z1254,Z1254⟩,⟨Z2076,(R Z7281 u40 40),Z2076,Z2076⟩,(R Z2837 u87 87)⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z5044,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1464,(R (R Z6530 u64 64) u128 128),Z1464,Z1464⟩,⟨(R u43 Z2251 43),(R Z7552 u40 40),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u107 Z3041 107)⟩,⟨⟨Z883,(R (R Z5287 u15 15) u79 79),Z883,Z883⟩,⟨(R (R Z1624 u79 79) u87 87),(R Z6794 u24 24),(R (R Z1624 u79 79) u87 87),(R (R Z1624 u79 79) u87 87)⟩,⟨(R u49 Z2525 49),(R (R Z7704 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R u23 Z1044 23),(R (R Z5607 u26 26) u90 90),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1879,(R (R (R Z6981 u24 24) u64 64) u128 128),Z1879,Z1879⟩,Z2680,Z3616⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3684,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1115,(R (R Z5641 u26 26) u90 90),Z1115,Z1115⟩,⟨Z1943,(R (R Z7030 u64 64) u128 128),Z1943,Z1943⟩,Z2755⟩,⟨⟨(R u1 Z206 1),(R (R Z4921 u15 15) u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1388,(R (R Z6230 u64 64) u128 128),Z1388,Z1388⟩,⟨Z2175,(R Z7426 u24 24),Z2175,Z2175⟩,(R Z2888 u128 128)⟩,⟨⟨Z565,(R (R (R (R Z5239 u15 15) u26 26) u79 79) u90 90),Z565,Z565⟩,⟨Z1510,(R Z6606 u40 40),Z1510,Z1510⟩,⟨(R u109 Z2319 109),Z7601,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3099 u128 128)⟩,⟨⟨Z982,(R (R Z5310 u15 15) u79 79),Z982,Z982⟩,⟨Z1746,Z6848,Z1746,Z1746⟩,⟨(R u49 Z2579 49),(R (R Z7775 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,Z5730,Z1140,Z1140⟩,⟨Z1981,(R (R Z7112 u24 24) u40 40),Z1981,Z1981⟩,Z2777⟩,⟨⟨Z283,Z4942,Z283,Z283⟩,⟨Z1409,Z6374,Z1409,Z1409⟩,⟨(R u43 Z2222 43),(R (R Z7467 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2957⟩,⟨⟨(R u80 Z603 80),(R (R Z5256 u15 15) u79 79),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u78 Z1553 78),(R (R (R Z6672 u40 40) u64 64) u128 128),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7643 u24 24),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z1009,Z5360,Z1009,Z1009⟩,⟨(R Z1782 u97 97),(R (R Z6900 u64 64) u128 128),(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨Z2646,(R (R Z7811 u64 64) u128 128),Z2646,Z2646⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1168 23),Z5860,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2026,(R (R (R Z7162 u40 40) u64 64) u128 128),Z2026,Z2026⟩,(R u23 Z2807 23)⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z4997,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1446,(R (R Z6472 u24 24) u40 40),Z1446,Z1446⟩,⟨(R u107 Z2239 107),(R Z7504 u24 24),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z2998 u90 90)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z5272 u15 15) u79 79),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1585,(R Z6725 u40 40),Z1585,Z1585⟩,⟨(R u49 Z2499 49),(R (R (R Z7666 u24 24) u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R Z3181 u64 64)⟩,⟨⟨Z1031,Z5503,Z1031,Z1031⟩,⟨(R Z1862 u40 40),(R (R Z6958 u64 64) u128 128),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2668,(R (R (R Z7842 u40 40) u64 64) u128 128),Z2668,Z2668⟩,Z3561⟩⟩,⟨⟨⟨Z165,Z3864,Z165,Z165⟩,⟨(R (R Z1279 u17 17) u26 26),Z6062,(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,⟨Z2081,(R (R Z7291 u64 64) u128 128),Z2081,Z2081⟩,Z2841⟩,⟨⟨(R u78 Z486 78),(R (R Z5197 u15 15) u79 79),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1468,Z6554,Z1468,Z1468⟩,⟨(R u107 Z2271 107),(R (R Z7565 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3047⟩,⟨⟨(R (R Z907 u17 17) u26 26),(R (R Z5292 u15 15) u79 79),(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,⟨(R (R Z1647 u24 24) u64 64),(R Z6812 u40 40),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u49 Z2530 49),(R (R (R Z7722 u40 40) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1078,(R (R Z5614 u26 26) u90 90),Z1078,Z1078⟩,⟨Z1884,Z6998,Z1884,Z1884⟩,(R u49 Z2694 49),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3713,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1125,(R (R Z5645 u26 26) u90 90),Z1125,Z1125⟩,⟨Z1962,Z7074,Z1962,Z1962⟩,Z2762⟩,⟨⟨(R u65 Z227 65),(R (R Z4927 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1392,Z6316,Z1392,Z1392⟩,⟨Z2195,(R (R (R Z7433 u24 24) u64 64) u128 128),Z2195,Z2195⟩,(R Z2892 u128 128)⟩,⟨⟨(R Z586 u16 16),(R (R (R (R Z5243 u15 15) u26 26) u79 79) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1516,(R (R Z6628 u64 64) u128 128),Z1516,Z1516⟩,⟨(R u109 Z2323 109),(R (R Z7611 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z986 u81 81),Z5324,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1768,(R Z6857 u40 40),Z1768,Z1768⟩,⟨(R u113 Z2605 113),(R Z7783 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1145,Z5771,Z1145,Z1145⟩,⟨(R Z1990 u110 110),(R (R Z7136 u64 64) u128 128),(R Z1990 u110 110),(R Z1990 u110 110)⟩,Z2781⟩,⟨⟨(R Z296 u72 72),Z4963,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1413,(R (R Z6398 u64 64) u128 128),Z1413,Z1413⟩,⟨(R u107 Z2226 107),(R Z7475 u40 40),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2973⟩,⟨⟨(R u80 Z608 80),(R (R Z5260 u15 15) u79 79),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1560,(R (R Z6685 u64 64) u128 128),Z1560,Z1560⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7648 u24 24),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 Z3147 109)⟩,⟨⟨Z1018,(R (R Z5431 u26 26) u90 90),Z1018,Z1018⟩,⟨(R u107 Z1818 107),(R (R Z6916 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2650,(R (R (R Z7822 u40 40) u64 64) u128 128),Z2650,Z2650⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1240,Z5994,Z1240,Z1240⟩,⟨Z2035,(R (R Z7172 u64 64) u128 128),Z2035,Z2035⟩,Z2818⟩,⟨⟨(R u1 Z417 1),Z5014,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1456,(R Z6480 u24 24),Z1456,Z1456⟩,⟨(R u43 Z2243 43),(R Z7525 u40 40),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z5276 u15 15) u79 79),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1602,Z6734,Z1602,Z1602⟩,⟨(R u113 Z2508 113),(R (R Z7674 u24 24) u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3189⟩,⟨⟨Z1035,(R (R Z5593 u26 26) u90 90),Z1035,Z1035⟩,⟨Z1867,Z6963,Z1867,Z1867⟩,⟨Z2672,(R (R Z7850 u64 64) u128 128),Z2672,Z2672⟩,Z3589⟩⟩,⟨⟨⟨Z181,Z3874,Z181,Z181⟩,⟨(R (R Z1301 u81 81) u90 90),Z6086,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2089,(R Z7405 u40 40),Z2089,Z2089⟩,(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,⟨⟨(R u78 Z498 78),(R (R Z5201 u15 15) u79 79),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1475,Z6574,Z1475,Z1475⟩,⟨(R u107 Z2275 107),(R (R Z7572 u24 24) u40 40),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R Z5296 u15 15) u79 79),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R Z6820 u24 24),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z7747 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3255⟩,⟨⟨(R Z1093 u81 81),(R (R Z5620 u26 26) u90 90),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1888,Z7005,Z1888,Z1888⟩,(R u113 Z2714 113),Z3637⟩⟩⟩,⟨⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨Z1132,(R (R Z5651 u26 26) u90 90),Z1132,Z1132⟩,⟨(R Z1967 u40 40),(R Z7089 u40 40),(R Z1967 u40 40),(R Z1967 u40 40)⟩,Z2769⟩,⟨⟨(R u65 Z237 65),(R (R Z4931 u15 15) u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1397,Z6336,Z1397,Z1397⟩,⟨(R Z2202 u110 110),(R Z7455 u40 40),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z590 u16 16),(R (R Z5247 u15 15) u79 79),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1523,Z6646,Z1523,Z1523⟩,⟨(R u109 Z2327 109),(R Z7619 u40 40),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u45 Z3111 45)⟩,⟨⟨Z992,(R (R Z5343 u26 26) u90 90),Z992,Z992⟩,⟨Z1772,(R (R Z6862 u64 64) u128 128),Z1772,Z1772⟩,⟨(R u113 Z2616 113),(R (R Z7793 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1160 23),Z5830,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R Z1995 u110 110),(R (R Z7144 u64 64) u128 128),(R Z1995 u110 110),(R Z1995 u110 110)⟩,Z2785⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R Z4983 u26 26) u90 90),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1421,(R (R Z6448 u64 64) u128 128),Z1421,Z1421⟩,⟨(R u107 Z2230 107),Z7486,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2984⟩,⟨⟨Z615,(R (R Z5264 u15 15) u79 79),Z615,Z615⟩,⟨Z1572,Z6694,Z1572,Z1572⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7654 u24 24) u40 40),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3158⟩,⟨⟨Z1022,(R (R Z5437 u26 26) u90 90),Z1022,Z1022⟩,⟨(R u107 Z1830 107),Z6937,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2660,(R (R Z7831 u64 64) u128 128),Z2660,Z2660⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1250 u72 72) u87 87),Z6022,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2044,(R (R (R Z7237 u24 24) u64 64) u128 128),Z2044,Z2044⟩,Z2830⟩,⟨⟨(R u65 Z446 65),Z5023,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1460 u90 90),(R (R (R Z6492 u24 24) u64 64) u128 128),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2247 43),Z7536,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R Z5282 u15 15) u79 79),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R Z1620 u87 87),(R (R Z6763 u64 64) u128 128),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R (R Z7681 u24 24) u64 64) u128 128),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z1039,(R (R Z5597 u26 26) u90 90),Z1039,Z1039⟩,⟨Z1875,(R Z6973 u24 24),Z1875,Z1875⟩,Z2676,Z3602⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3879,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1306 u81 81),(R (R Z6098 u64 64) u128 128),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R Z2099 u72 72),Z7414,(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2872⟩,⟨⟨Z512,(R (R Z5206 u15 15) u79 79),Z512,Z512⟩,⟨Z1490,Z6586,Z1490,Z1490⟩,⟨(R u45 Z2298 45),(R (R Z7587 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R Z5302 u15 15) u79 79),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R u80 Z1657 80),(R Z6825 u24 24),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u113 Z2554 113),(R Z7756 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z3262 u128 128)⟩,⟨⟨Z1101,(R (R Z5624 u26 26) u90 90),Z1101,Z1101⟩,⟨(R u45 Z1898 45),Z7013,(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u113 Z2725 113),Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1112,(R (R Z5638 u26 26) u90 90),Z1112,Z1112⟩,⟨(R u109 Z1931 109),(R Z7023 u40 40),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2749⟩,⟨⟨(R u1 Z195 1),Z3884,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1383,(R Z6186 u24 24),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7423 u24 24),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2882⟩,⟨⟨(R u107 Z554 107),(R (R (R (R Z5236 u15 15) u26 26) u79 79) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1505,(R (R Z6598 u64 64) u128 128),Z1505,Z1505⟩,⟨(R u45 Z2310 45),Z7597,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3093⟩,⟨⟨Z970,(R (R Z5307 u15 15) u79 79),Z970,Z970⟩,⟨(R Z1673 u128 128),(R Z6842 u40 40),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨Z2574,(R (R Z7767 u64 64) u128 128),Z2574,Z2574⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1137,Z5685,Z1137,Z1137⟩,⟨Z1975,(R (R Z7106 u64 64) u128 128),Z1975,Z1975⟩,Z2774⟩,⟨⟨(R Z272 u14 14),(R (R Z4936 u15 15) u79 79),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1404,(R Z6356 u24 24),Z1404,Z1404⟩,⟨(R u43 Z2213 43),Z7463,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2946⟩,⟨⟨(R u80 Z597 80),(R (R Z5252 u15 15) u79 79),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1547,(R Z6659 u40 40),Z1547,Z1547⟩,⟨(R u45 Z2334 45),(R (R Z7632 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u45 Z3121 45)⟩,⟨⟨Z1003,(R (R Z5350 u26 26) u90 90),Z1003,Z1003⟩,⟨(R Z1779 u97 97),(R (R Z6880 u64 64) u128 128),(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨Z2639,(R Z7803 u40 40),Z2639,Z2639⟩,Z3433⟩⟩,⟨⟨⟨Z87,Z3816,Z87,Z87⟩,⟨(R u23 Z1165 23),Z5852,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2022,(R Z7158 u40 40),Z2022,Z2022⟩,(R u23 Z2797 23)⟩,⟨⟨(R u8 Z354 8),(R (R Z4988 u26 26) u90 90),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1433,(R Z6464 u24 24),Z1433,Z1433⟩,⟨(R u107 Z2236 107),(R (R Z7500 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z2995 u90 90)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5269 u15 15) u79 79),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1579,(R (R Z6710 u64 64) u128 128),Z1579,Z1579⟩,⟨(R (R Z2482 u110 110) u128 128),(R Z7662 u24 24),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,Z3178⟩,⟨⟨Z1028,Z5478,Z1028,Z1028⟩,⟨(R Z1858 u40 40),(R (R Z6945 u64 64) u128 128),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2665,(R Z7838 u40 40),Z2665,Z2665⟩,Z3542⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3861,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R (R Z1275 u17 17) u26 26),(R Z6054 u24 24),(R (R Z1275 u17 17) u26 26),(R (R Z1275 u17 17) u26 26)⟩,⟨Z2077,(R (R (R Z7282 u40 40) u64 64) u128 128),Z2077,Z2077⟩,(R Z2838 u87 87)⟩,⟨⟨(R Z483 u26 26),Z5048,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1465 u90 90),Z6534,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u43 Z2252 43),(R (R (R Z7556 u40 40) u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z904 u17 17) u26 26),(R (R Z5289 u15 15) u79 79),(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,⟨Z1625,Z6802,Z1625,Z1625⟩,⟨(R u49 Z2526 49),(R (R Z7711 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3211⟩,⟨⟨(R Z1067 u17 17),(R (R Z5609 u26 26) u90 90),(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1880,(R (R Z6991 u64 64) u128 128),Z1880,Z1880⟩,Z2681,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1122,(R (R Z5642 u26 26) u90 90),Z1122,Z1122⟩,⟨Z1950,(R (R Z7033 u64 64) u128 128),Z1950,Z1950⟩,Z2756⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z4924 u15 15) u26 26) u79 79) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1389,Z6296,Z1389,Z1389⟩,⟨Z2176,(R (R Z7428 u24 24) u40 40),Z2176,Z2176⟩,Z2889⟩,⟨⟨Z568,(R (R (R (R Z5240 u15 15) u26 26) u79 79) u90 90),Z568,Z568⟩,⟨Z1513,(R (R Z6625 u64 64) u128 128),Z1513,Z1513⟩,⟨(R u109 Z2320 109),(R (R Z7604 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z5311 u15 15) u79 79),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R Z1754 u33 33),(R Z6850 u40 40),(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u113 Z2602 113),(R Z7776 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1142,Z5741,Z1142,Z1142⟩,⟨Z1982,(R (R (R Z7117 u24 24) u64 64) u128 128),Z1982,Z1982⟩,Z2778⟩,⟨⟨(R u78 Z290 78),Z4947,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1410,Z6386,Z1410,Z1410⟩,⟨(R u43 Z2223 43),(R Z7468 u40 40),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2958⟩,⟨⟨(R u80 Z604 80),(R (R Z5257 u15 15) u79 79),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1554,Z6674,Z1554,Z1554⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7644 u24 24),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R Z1014 u24 24),Z5379,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1784,Z6902,Z1784,Z1784⟩,⟨Z2647,(R (R Z7814 u64 64) u128 128),Z2647,Z2647⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u23 Z1170 23) u24 24),Z5864,(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨Z2028,(R (R Z7166 u64 64) u128 128),Z2028,Z2028⟩,Z2808⟩,⟨⟨Z406,Z4999,Z406,Z406⟩,⟨Z1447,(R Z6474 u24 24),Z1447,Z1447⟩,⟨(R u107 Z2240 107),(R (R Z7506 u24 24) u40 40),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2999⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R (R Z5273 u15 15) u79 79),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R u23 Z1587 23),Z6728,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7667 u24 24) u40 40),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,(R Z3182 u64 64)⟩,⟨⟨Z1032,(R (R Z5587 u26 26) u90 90),Z1032,Z1032⟩,⟨(R Z1863 u40 40),(R Z6959 u24 24),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2669,(R (R Z7845 u64 64) u128 128),Z2669,Z2669⟩,Z3572⟩⟩,⟨⟨⟨Z175,Z3866,Z175,Z175⟩,⟨Z1292,Z6066,Z1292,Z1292⟩,⟨Z2083,(R (R Z7292 u64 64) u128 128),Z2083,Z2083⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z489,(R (R Z5198 u15 15) u79 79),Z489,Z489⟩,⟨Z1469,Z6560,Z1469,Z1469⟩,⟨(R u107 Z2272 107),(R (R Z7566 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3052⟩,⟨⟨(R (R Z908 u17 17) u26 26),(R (R Z5293 u15 15) u79 79),(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6813,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),Z7738,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R Z1089 u81 81) u87 87),(R (R Z5615 u26 26) u90 90),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1885,(R (R Z7000 u64 64) u128 128),Z1885,Z1885⟩,(R u113 Z2708 113),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1127,(R (R Z5647 u26 26) u90 90),Z1127,Z1127⟩,⟨(R Z1964 u40 40),(R Z7076 u40 40),(R Z1964 u40 40),(R Z1964 u40 40)⟩,Z2763⟩,⟨⟨(R u65 Z231 65),(R (R Z4928 u15 15) u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1393,Z6320,Z1393,Z1393⟩,⟨Z2196,(R (R Z7443 u64 64) u128 128),Z2196,Z2196⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z587 u16 16),(R (R (R (R Z5244 u15 15) u26 26) u79 79) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1517,(R Z6630 u40 40),Z1517,Z1517⟩,⟨(R u109 Z2324 109),(R Z7612 u40 40),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3104 u128 128)⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R Z5340 u26 26) u90 90),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1769,Z6858,Z1769,Z1769⟩,⟨(R u113 Z2612 113),(R (R (R Z7786 u40 40) u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1146,Z5773,Z1146,Z1146⟩,⟨(R Z1991 u110 110),Z7137,(R Z1991 u110 110),(R Z1991 u110 110)⟩,Z2782⟩,⟨⟨Z300,(R (R Z4979 u26 26) u90 90),Z300,Z300⟩,⟨Z1418,(R Z6404 u24 24),Z1418,Z1418⟩,⟨(R u107 Z2227 107),(R (R (R Z7478 u40 40) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2975⟩,⟨⟨(R u80 Z609 80),(R (R Z5261 u15 15) u79 79),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u78 Z1561 78),(R (R Z6686 u64 64) u128 128),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7651 u24 24) u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u109 Z3150 109)⟩,⟨⟨Z1019,(R (R Z5433 u26 26) u90 90),Z1019,Z1019⟩,⟨(R u107 Z1819 107),Z6933,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2651,Z7825,Z2651,Z2651⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1242,Z6012,Z1242,Z1242⟩,⟨Z2038,Z7195,Z2038,Z2038⟩,Z2819⟩,⟨⟨(R u1 Z423 1),Z5016,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1457,(R Z6484 u24 24),Z1457,Z1457⟩,⟨(R u43 Z2244 43),Z7527,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z5277 u15 15) u79 79),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1605,(R Z6742 u40 40),Z1605,Z1605⟩,⟨(R u113 Z2511 113),(R (R Z7675 u24 24) u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3191⟩,⟨⟨Z1036,(R (R Z5594 u26 26) u90 90),Z1036,Z1036⟩,⟨Z1870,(R Z6965 u40 40),Z1870,Z1870⟩,⟨Z2673,(R (R Z7851 u64 64) u128 128),Z2673,Z2673⟩,Z3591⟩⟩,⟨⟨⟨Z182,Z3875,Z182,Z182⟩,⟨(R (R Z1302 u81 81) u90 90),Z6088,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2092,(R (R Z7410 u64 64) u128 128),Z2092,Z2092⟩,Z2867⟩,⟨⟨Z500,(R (R Z5202 u15 15) u79 79),Z500,Z500⟩,⟨Z1477,(R Z6578 u40 40),Z1477,Z1477⟩,⟨(R u107 Z2276 107),(R Z7574 u24 24),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R Z5297 u15 15) u79 79),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1652,(R Z6821 u24 24),Z1652,Z1652⟩,⟨(R u113 Z2551 113),(R Z7748 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R Z1094 u81 81) u87 87),(R (R Z5621 u26 26) u90 90),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1889,(R (R Z7008 u64 64) u128 128),Z1889,Z1889⟩,(R u113 Z2718 113),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1133,(R (R Z5652 u26 26) u90 90),Z1133,Z1133⟩,⟨(R Z1969 u40 40),(R (R Z7094 u64 64) u128 128),(R Z1969 u40 40),(R Z1969 u40 40)⟩,Z2770⟩,⟨⟨(R u65 Z239 65),(R (R Z4932 u15 15) u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1398,Z6340,Z1398,Z1398⟩,⟨(R Z2203 u110 110),Z7457,(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R u113 Z2930 113)⟩,⟨⟨(R Z591 u16 16),(R (R Z5248 u15 15) u79 79),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1528,(R (R Z6650 u64 64) u128 128),Z1528,Z1528⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R (R Z7622 u40 40) u64 64) u128 128),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,(R u45 Z3113 45)⟩,⟨⟨Z993,(R (R Z5344 u26 26) u90 90),Z993,Z993⟩,⟨Z1774,(R (R Z6868 u64 64) u128 128),Z1774,Z1774⟩,⟨(R u113 Z2617 113),(R (R Z7795 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1161 23),Z5839,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1996,(R Z7146 u40 40),Z1996,Z1996⟩,Z2786⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4984 u26 26) u90 90),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1423,(R Z6456 u24 24),Z1423,Z1423⟩,⟨(R u107 Z2232 107),(R (R Z7487 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2986⟩,⟨⟨Z618,(R (R Z5265 u15 15) u79 79),Z618,Z618⟩,⟨Z1573,(R (R Z6698 u64 64) u128 128),Z1573,Z1573⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7655 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3163⟩,⟨⟨Z1023,(R (R Z5440 u26 26) u90 90),Z1023,Z1023⟩,⟨(R Z1833 u97 97),Z6938,(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨Z2661,(R (R Z7832 u64 64) u128 128),Z2661,Z2661⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z6026 u64 64) u128 128),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2046,(R (R Z7264 u64 64) u128 128),Z2046,Z2046⟩,Z2834⟩,⟨⟨Z455,Z5024,Z455,Z455⟩,⟨(R Z1461 u90 90),Z6498,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u43 Z2248 43),(R (R Z7538 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R Z5283 u15 15) u79 79),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R Z1621 u79 79),(R Z6781 u24 24),(R Z1621 u79 79),(R Z1621 u79 79)⟩,⟨Z2522,(R (R (R Z7684 u24 24) u64 64) u128 128),Z2522,Z2522⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z1040,(R (R Z5598 u26 26) u90 90),Z1040,Z1040⟩,⟨Z1876,(R Z6974 u24 24),Z1876,Z1876⟩,Z2677,Z3613⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3880,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1360,(R (R Z6100 u64 64) u128 128),Z1360,Z1360⟩,⟨(R Z2100 u72 72),Z7415,(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2873⟩,⟨⟨(R u43 Z522 43),(R (R Z5207 u15 15) u79 79),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1493,Z6588,Z1493,Z1493⟩,⟨(R u45 Z2299 45),Z7589,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3080⟩,⟨⟨Z936,(R (R Z5303 u15 15) u79 79),Z936,Z936⟩,⟨(R u80 Z1659 80),(R Z6827 u24 24),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2555 113),(R Z7757 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3263⟩,⟨⟨Z1102,(R (R Z5626 u26 26) u90 90),Z1102,Z1102⟩,⟨(R u109 Z1918 109),(R (R Z7015 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2726 113),Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3679,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1113,(R (R Z5639 u26 26) u90 90),Z1113,Z1113⟩,⟨(R u109 Z1936 109),(R Z7024 u40 40),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2750⟩,⟨⟨(R u1 Z199 1),Z3885,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1385,Z6198,Z1385,Z1385⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7424 u24 24),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2885⟩,⟨⟨(R u107 Z558 107),(R (R (R (R Z5237 u15 15) u26 26) u79 79) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1506,(R (R Z6599 u64 64) u128 128),Z1506,Z1506⟩,⟨(R u45 Z2311 45),(R Z7599 u40 40),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3094⟩,⟨⟨Z971,(R (R Z5308 u15 15) u79 79),Z971,Z971⟩,⟨Z1731,Z6844,Z1731,Z1731⟩,⟨Z2575,(R (R Z7768 u64 64) u128 128),Z2575,Z2575⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1138,Z5705,Z1138,Z1138⟩,⟨Z1976,(R Z7109 u24 24),Z1976,Z1976⟩,Z2775⟩,⟨⟨(R u78 Z281 78),(R (R Z4939 u26 26) u90 90),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1407,Z6366,Z1407,Z1407⟩,⟨(R u43 Z2214 43),Z7464,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2947⟩,⟨⟨Z599,(R (R Z5253 u15 15) u79 79),Z599,Z599⟩,⟨(R u78 Z1548 78),(R Z6666 u40 40),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2335 45),(R Z7638 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 Z3134 109)⟩,⟨⟨Z1004,(R (R Z5351 u26 26) u90 90),Z1004,Z1004⟩,⟨(R Z1780 u97 97),(R (R Z6882 u64 64) u128 128),(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨Z2640,(R Z7804 u40 40),Z2640,Z2640⟩,Z3434⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,⟨(R u23 Z1166 23),Z5854,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2023,(R Z7159 u40 40),Z2023,Z2023⟩,(R u23 Z2802 23)⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R Z4989 u26 26) u90 90),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1444,(R Z6466 u24 24),Z1444,Z1444⟩,⟨(R u107 Z2237 107),(R Z7502 u24 24),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z2996 u90 90)⟩,⟨⟨(R u109 Z663 109),(R (R Z5270 u15 15) u79 79),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u23 Z1581 23),(R (R Z6712 u64 64) u128 128),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u49 Z2495 49),(R Z7663 u24 24),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3179 u64 64)⟩,⟨⟨Z1029,Z5483,Z1029,Z1029⟩,⟨(R Z1859 u40 40),Z6951,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2666,(R (R (R Z7839 u40 40) u64 64) u128 128),Z2666,Z2666⟩,Z3553⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3862,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R (R Z1276 u17 17) u26 26),(R Z6056 u24 24),(R (R Z1276 u17 17) u26 26),(R (R Z1276 u17 17) u26 26)⟩,⟨Z2078,(R (R Z7286 u64 64) u128 128),Z2078,Z2078⟩,(R Z2839 u87 87)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (R (R Z5195 u15 15) u26 26) u79 79) u90 90),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1466,Z6540,Z1466,Z1466⟩,⟨(R u107 Z2269 107),(R (R Z7560 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R Z905 u17 17) u26 26),(R (R Z5290 u15 15) u79 79),(R (R Z905 u17 17) u26 26),(R (R Z905 u17 17) u26 26)⟩,⟨Z1626,(R (R Z6805 u64 64) u128 128),Z1626,Z1626⟩,⟨(R u49 Z2528 49),(R Z7719 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1076,(R (R Z5611 u26 26) u90 90),Z1076,Z1076⟩,⟨Z1881,(R Z6995 u40 40),Z1881,Z1881⟩,(R u49 Z2682 49),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1123,(R (R Z5643 u26 26) u90 90),Z1123,Z1123⟩,⟨Z1953,(R (R Z7036 u64 64) u128 128),Z1953,Z1953⟩,Z2757⟩,⟨⟨(R u65 Z225 65),(R (R Z4925 u15 15) u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1390,(R Z6302 u24 24),Z1390,Z1390⟩,⟨Z2177,(R Z7429 u24 24),Z2177,Z2177⟩,(R Z2890 u128 128)⟩,⟨⟨Z573,(R (R (R (R Z5241 u15 15) u26 26) u79 79) u90 90),Z573,Z573⟩,⟨Z1514,(R (R Z6626 u64 64) u128 128),Z1514,Z1514⟩,⟨(R u109 Z2321 109),(R Z7606 u40 40),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3101 u128 128)⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z5312 u15 15) u79 79),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R Z1755 u33 33),Z6851,(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u113 Z2603 113),(R (R Z7781 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1143,Z5752,Z1143,Z1143⟩,⟨Z1985,(R (R Z7127 u64 64) u128 128),Z1985,Z1985⟩,Z2779⟩,⟨⟨(R u78 Z291 78),Z4949,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1411,Z6392,Z1411,Z1411⟩,⟨(R u43 Z2224 43),(R (R Z7473 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2963⟩,⟨⟨Z605,(R (R Z5258 u15 15) u79 79),Z605,Z605⟩,⟨(R u78 Z1555 78),Z6676,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7646 u24 24) u40 40),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z1016,Z5385,Z1016,Z1016⟩,⟨(R u43 Z1789 43),Z6910,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2648,(R (R Z7816 u64 64) u128 128),Z2648,Z2648⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3827,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u23 Z1172 23) u24 24),Z5871,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z2029,(R (R Z7169 u64 64) u128 128),Z2029,Z2029⟩,Z2815⟩,⟨⟨(R u1 Z408 1),Z5011,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1448,(R Z6476 u24 24),Z1448,Z1448⟩,⟨(R u107 Z2241 107),(R Z7507 u24 24),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R (R Z5274 u15 15) u79 79),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R u23 Z1590 23),(R (R Z6730 u64 64) u128 128),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2506 113),(R (R (R Z7672 u24 24) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3183⟩,⟨⟨Z1033,(R (R Z5588 u26 26) u90 90),Z1033,Z1033⟩,⟨Z1864,Z6961,Z1864,Z1864⟩,⟨Z2670,(R (R Z7847 u64 64) u128 128),Z2670,Z2670⟩,Z3578⟩⟩,⟨⟨⟨Z176,Z3868,Z176,Z176⟩,⟨Z1293,Z6068,Z1293,Z1293⟩,⟨Z2086,(R Z7399 u24 24),Z2086,Z2086⟩,(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,⟨⟨(R u78 Z492 78),(R (R Z5199 u15 15) u79 79),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1471,(R (R Z6566 u64 64) u128 128),Z1471,Z1471⟩,⟨(R u107 Z2273 107),(R Z7569 u24 24),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3054⟩,⟨⟨Z921,(R (R Z5294 u15 15) u79 79),Z921,Z921⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R Z6817 u64 64) u128 128),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z7740 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3250⟩,⟨⟨(R (R Z1090 u81 81) u87 87),(R (R Z5616 u26 26) u90 90),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1886,Z7001,Z1886,Z1886⟩,(R u113 Z2712 113),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1128,(R (R Z5648 u26 26) u90 90),Z1128,Z1128⟩,⟨(R Z1965 u40 40),(R (R Z7081 u64 64) u128 128),(R Z1965 u40 40),(R Z1965 u40 40)⟩,Z2764⟩,⟨⟨(R u65 Z232 65),(R (R Z4929 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1394,(R Z6326 u40 40),Z1394,Z1394⟩,⟨Z2197,Z7449,Z2197,Z2197⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z588 u16 16),(R (R (R (R Z5245 u15 15) u26 26) u79 79) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1519,Z6634,Z1519,Z1519⟩,⟨(R u109 Z2325 109),(R (R Z7617 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3105⟩,⟨⟨Z989,(R (R Z5341 u26 26) u90 90),Z989,Z989⟩,⟨Z1770,Z6859,Z1770,Z1770⟩,⟨(R u113 Z2613 113),Z7788,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1147,Z5787,Z1147,Z1147⟩,⟨(R Z1993 u110 110),(R Z7139 u40 40),(R Z1993 u110 110),(R Z1993 u110 110)⟩,Z2783⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R (R Z4981 u26 26) u90 90),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1419,(R Z6428 u40 40),Z1419,Z1419⟩,⟨(R u107 Z2228 107),(R (R Z7482 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2978⟩,⟨⟨(R u80 Z610 80),(R (R Z5262 u15 15) u79 79),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u78 Z1565 78),(R (R Z6687 u64 64) u128 128),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨Z2435,(R Z7652 u24 24),Z2435,Z2435⟩,(R u109 Z3151 109)⟩,⟨⟨Z1020,(R (R Z5434 u26 26) u90 90),Z1020,Z1020⟩,⟨(R u107 Z1827 107),(R Z6934 u24 24),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2652,(R (R Z7826 u64 64) u128 128),Z2652,Z2652⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3831,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1245,Z6014,Z1245,Z1245⟩,⟨Z2041,Z7219,Z2041,Z2041⟩,Z2821⟩,⟨⟨(R u65 Z434 65),Z5018,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1458,(R Z6486 u24 24),Z1458,Z1458⟩,⟨(R u43 Z2245 43),(R (R Z7530 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z5278 u15 15) u79 79),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1611,Z6743,Z1611,Z1611⟩,⟨(R u113 Z2512 113),(R (R Z7676 u24 24) u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3193⟩,⟨⟨Z1037,(R (R Z5595 u26 26) u90 90),Z1037,Z1037⟩,⟨Z1873,Z6967,Z1873,Z1873⟩,⟨Z2674,(R (R Z7852 u64 64) u128 128),Z2674,Z2674⟩,Z3598⟩⟩,⟨⟨⟨Z187,Z3877,Z187,Z187⟩,⟨(R (R Z1304 u81 81) u90 90),Z6090,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R Z2097 u72 72),(R Z7411 u24 24),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2869⟩,⟨⟨(R u78 Z503 78),(R (R Z5203 u15 15) u79 79),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1487,(R Z6580 u40 40),Z1487,Z1487⟩,⟨(R u107 Z2277 107),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z932 u81 81),(R (R Z5298 u15 15) u79 79),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1653,(R (R Z6823 u24 24) u40 40),Z1653,Z1653⟩,⟨(R u113 Z2552 113),(R (R Z7753 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1095,(R (R Z5622 u26 26) u90 90),Z1095,Z1095⟩,⟨Z1890,(R Z7010 u40 40),Z1890,Z1890⟩,(R u113 Z2719 113),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1134,Z5661,Z1134,Z1134⟩,⟨Z1970,(R Z7095 u24 24),Z1970,Z1970⟩,Z2771⟩,⟨⟨Z244,(R (R Z4933 u15 15) u79 79),Z244,Z244⟩,⟨Z1399,(R (R Z6346 u64 64) u128 128),Z1399,Z1399⟩,⟨(R Z2204 u110 110),Z7458,(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u80 Z592 80),(R (R Z5249 u15 15) u79 79),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1534,(R (R Z6652 u64 64) u128 128),Z1534,Z1534⟩,⟨(R u45 Z2330 45),(R (R Z7626 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u45 Z3115 45)⟩,⟨⟨Z997,(R (R Z5346 u26 26) u90 90),Z997,Z997⟩,⟨Z1775,(R Z6869 u40 40),Z1775,Z1775⟩,⟨Z2626,(R (R Z7796 u64 64) u128 128),Z2626,Z2626⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1162 23),Z5842,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R Z2017 u40 40),Z7149,(R Z2017 u40 40),(R Z2017 u40 40)⟩,Z2787⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R (R Z4985 u26 26) u90 90),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1430,(R Z6458 u24 24),Z1430,Z1430⟩,⟨(R u107 Z2233 107),(R (R Z7488 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2989⟩,⟨⟨(R (R Z639 u14 14) u15 15),(R (R Z5266 u15 15) u79 79),(R (R Z639 u14 14) u15 15),(R (R Z639 u14 14) u15 15)⟩,⟨(R u23 Z1574 23),(R (R Z6700 u64 64) u128 128),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7656 u24 24),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3165⟩,⟨⟨Z1025,(R (R Z5441 u26 26) u90 90),Z1025,Z1025⟩,⟨Z1837,Z6939,Z1837,Z1837⟩,⟨Z2662,(R Z7833 u40 40),Z2662,Z2662⟩,Z3517⟩⟩,⟨⟨⟨Z139,Z3858,Z139,Z139⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z6028 u64 64) u128 128),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2047,(R (R Z7277 u64 64) u128 128),Z2047,Z2047⟩,(R Z2835 u87 87)⟩,⟨⟨Z459,Z5040,Z459,Z459⟩,⟨(R Z1462 u90 90),Z6506,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u43 Z2249 43),(R (R Z7545 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z5284 u15 15) u79 79),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R (R Z1622 u79 79) u87 87),(R (R Z6792 u64 64) u128 128),(R (R Z1622 u79 79) u87 87),(R (R Z1622 u79 79) u87 87)⟩,⟨(R u49 Z2523 49),(R (R (R Z7686 u24 24) u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z1041,(R (R Z5603 u26 26) u90 90),Z1041,Z1041⟩,⟨Z1877,(R (R Z6976 u24 24) u40 40),Z1877,Z1877⟩,Z2678,Z3614⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3881,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1362,Z6158,Z1362,Z1362⟩,⟨(R Z2101 u72 72),(R Z7417 u40 40),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2876⟩,⟨⟨(R u107 Z542 107),(R (R (R (R Z5209 u15 15) u26 26) u79 79) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1496,Z6590,Z1496,Z1496⟩,⟨(R u45 Z2300 45),(R Z7591 u40 40),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3082⟩,⟨⟨(R u23 Z941 23),(R (R Z5304 u15 15) u79 79),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u80 Z1663 80),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u113 Z2556 113),(R (R (R Z7758 u40 40) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3317⟩,⟨⟨Z1103,(R (R Z5629 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u109 Z1924 109),(R Z7016 u40 40),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2731,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3680,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1114,(R (R Z5640 u26 26) u90 90),Z1114,Z1114⟩,⟨(R Z1939 u97 97),(R (R (R Z7026 u40 40) u64 64) u128 128),(R Z1939 u97 97),(R Z1939 u97 97)⟩,Z2754⟩,⟨⟨(R u1 Z200 1),Z3886,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1387,Z6218,Z1387,Z1387⟩,⟨Z2155,(R Z7425 u24 24),Z2155,Z2155⟩,(R Z2887 u128 128)⟩,⟨⟨(R Z559 u79 79),(R (R (R (R Z5238 u15 15) u26 26) u79 79) u90 90),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1507,(R (R Z6600 u64 64) u128 128),Z1507,Z1507⟩,⟨(R u45 Z2312 45),Z7600,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3098⟩,⟨⟨Z972,(R (R Z5309 u15 15) u79 79),Z972,Z972⟩,⟨Z1742,(R (R Z6847 u64 64) u128 128),Z1742,Z1742⟩,⟨(R u49 Z2576 49),Z7772,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1139,Z5723,Z1139,Z1139⟩,⟨Z1979,(R Z7110 u24 24),Z1979,Z1979⟩,Z2776⟩,⟨⟨(R u78 Z282 78),Z4940,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1408,Z6372,Z1408,Z1408⟩,⟨(R u43 Z2218 43),Z7465,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2952⟩,⟨⟨(R u80 Z602 80),(R (R Z5255 u15 15) u79 79),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1549,(R (R (R Z6670 u40 40) u64 64) u128 128),Z1549,Z1549⟩,⟨(R u45 Z2337 45),(R (R (R Z7642 u24 24) u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z1005,Z5353,Z1005,Z1005⟩,⟨(R Z1781 u97 97),(R (R Z6883 u64 64) u128 128),(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨Z2645,(R (R (R Z7807 u40 40) u64 64) u128 128),Z2645,Z2645⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3818,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1167 23),Z5859,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2025,(R Z7160 u40 40),Z2025,Z2025⟩,(R u23 Z2805 23)⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R Z4990 u26 26) u90 90),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1445,(R (R Z6470 u24 24) u40 40),Z1445,Z1445⟩,⟨(R u107 Z2238 107),(R Z7503 u24 24),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z2997 u90 90)⟩,⟨⟨(R u109 Z664 109),(R (R Z5271 u15 15) u79 79),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u23 Z1583 23),Z6718,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u49 Z2496 49),(R Z7664 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3180 u64 64)⟩,⟨⟨Z1030,Z5499,Z1030,Z1030⟩,⟨(R Z1860 u40 40),(R Z6953 u40 40),(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨Z2667,(R (R (R Z7841 u40 40) u64 64) u128 128),Z2667,Z2667⟩,Z3557⟩⟩,⟨⟨⟨Z161,Z3863,Z161,Z161⟩,⟨(R (R Z1278 u17 17) u26 26),Z6058,(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,⟨Z2080,(R (R Z7289 u64 64) u128 128),Z2080,Z2080⟩,Z2840⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z5196 u15 15) u79 79),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1467,Z6542,Z1467,Z1467⟩,⟨(R u107 Z2270 107),(R (R Z7563 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z906 u17 17),(R (R Z5291 u15 15) u79 79),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R (R Z1646 u16 16) u24 24),Z6810,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u49 Z2529 49),(R Z7721 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1077,(R (R Z5612 u26 26) u90 90),Z1077,Z1077⟩,⟨Z1882,Z6997,Z1882,Z1882⟩,(R u49 Z2688 49),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1124,(R (R Z5644 u26 26) u90 90),Z1124,Z1124⟩,⟨Z1961,Z7073,Z1961,Z1961⟩,Z2759⟩,⟨⟨(R u65 Z226 65),(R (R Z4926 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1391,(R Z6304 u24 24),Z1391,Z1391⟩,⟨Z2178,(R Z7430 u24 24),Z2178,Z2178⟩,(R Z2891 u128 128)⟩,⟨⟨Z579,(R (R (R (R Z5242 u15 15) u26 26) u79 79) u90 90),Z579,Z579⟩,⟨Z1515,(R (R Z6627 u64 64) u128 128),Z1515,Z1515⟩,⟨(R u109 Z2322 109),Z7608,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3102⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z5314 u26 26) u90 90),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R Z1756 u33 33),(R (R Z6855 u64 64) u128 128),(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u113 Z2604 113),(R Z7782 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1144,Z5770,Z1144,Z1144⟩,⟨Z1988,(R Z7131 u40 40),Z1988,Z1988⟩,Z2780⟩,⟨⟨(R u78 Z293 78),Z4954,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1412,Z6394,Z1412,Z1412⟩,⟨(R u43 Z2225 43),(R Z7474 u40 40),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z2970 u26 26)⟩,⟨⟨Z607,(R (R Z5259 u15 15) u79 79),Z607,Z607⟩,⟨(R u78 Z1559 78),Z6682,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7647 u24 24),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z1017,Z5394,Z1017,Z1017⟩,⟨(R u107 Z1815 107),Z6914,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2649,(R Z7819 u40 40),Z2649,Z2649⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3828,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1238,(R Z5984 u24 24),Z1238,Z1238⟩,⟨Z2032,(R (R Z7171 u64 64) u128 128),Z2032,Z2032⟩,Z2816⟩,⟨⟨(R u1 Z414 1),Z5012,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1449,(R Z6478 u24 24),Z1449,Z1449⟩,⟨Z2242,(R (R (R Z7511 u24 24) u64 64) u128 128),Z2242,Z2242⟩,(R u43 Z3009 43)⟩,⟨⟨(R u78 Z703 78),(R (R Z5275 u15 15) u79 79),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1599,Z6733,Z1599,Z1599⟩,⟨(R u113 Z2507 113),(R (R Z7673 u24 24) u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3184 u64 64)⟩,⟨⟨Z1034,(R (R Z5590 u26 26) u90 90),Z1034,Z1034⟩,⟨Z1866,Z6962,Z1866,Z1866⟩,⟨Z2671,(R (R Z7848 u64 64) u128 128),Z2671,Z2671⟩,Z3579⟩⟩,⟨⟨⟨Z177,Z3873,Z177,Z177⟩,⟨Z1296,Z6074,Z1296,Z1296⟩,⟨Z2087,Z7403,Z2087,Z2087⟩,(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,⟨⟨(R u78 Z496 78),(R (R Z5200 u15 15) u79 79),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1474,(R (R Z6568 u64 64) u128 128),Z1474,Z1474⟩,⟨(R u107 Z2274 107),(R Z7570 u24 24),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3067⟩,⟨⟨Z922,(R (R Z5295 u15 15) u79 79),Z922,Z922⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z6818 u24 24),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2549 113),(R Z7742 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3252⟩,⟨⟨(R (R Z1091 u81 81) u87 87),(R (R Z5617 u26 26) u90 90),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1887,(R Z7003 u40 40),Z1887,Z1887⟩,(R u113 Z2713 113),Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3733,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1131,(R (R Z5650 u26 26) u90 90),Z1131,Z1131⟩,⟨(R Z1966 u40 40),Z7086,(R Z1966 u40 40),(R Z1966 u40 40)⟩,Z2768⟩,⟨⟨(R u65 Z233 65),(R (R Z4930 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1395,(R Z6328 u40 40),Z1395,Z1395⟩,⟨Z2201,(R (R Z7452 u64 64) u128 128),Z2201,Z2201⟩,(R u113 Z2924 113)⟩,⟨⟨Z589,(R (R (R (R Z5246 u15 15) u26 26) u79 79) u90 90),Z589,Z589⟩,⟨Z1521,Z6638,Z1521,Z1521⟩,⟨(R u109 Z2326 109),(R Z7618 u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z991,(R (R Z5342 u26 26) u90 90),Z991,Z991⟩,⟨Z1771,Z6860,Z1771,Z1771⟩,⟨(R u113 Z2614 113),(R (R Z7790 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1159 23),Z5828,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R Z1994 u110 110),Z7140,(R Z1994 u110 110),(R Z1994 u110 110)⟩,Z2784⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R (R Z4982 u26 26) u90 90),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1420,(R (R Z6446 u64 64) u128 128),Z1420,Z1420⟩,⟨(R u107 Z2229 107),(R (R Z7485 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2983⟩,⟨⟨Z611,(R (R Z5263 u15 15) u79 79),Z611,Z611⟩,⟨(R Z1567 u90 90),(R (R Z6688 u64 64) u128 128),(R Z1567 u90 90),(R Z1567 u90 90)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7653 u24 24),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3153⟩,⟨⟨Z1021,(R (R Z5435 u26 26) u90 90),Z1021,Z1021⟩,⟨(R u107 Z1828 107),Z6936,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2659,(R (R Z7829 u64 64) u128 128),Z2659,Z2659⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3832,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1248 u72 72) u87 87),Z6018,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2043,(R (R Z7226 u64 64) u128 128),Z2043,Z2043⟩,Z2827⟩,⟨⟨(R u65 Z440 65),Z5020,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1459,(R (R (R Z6490 u24 24) u64 64) u128 128),Z1459,Z1459⟩,⟨(R u43 Z2246 43),Z7531,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R (R u78 Z722 78) u110 110),(R (R Z5280 u15 15) u79 79),(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨(R (R Z1619 u79 79) u87 87),(R (R Z6747 u64 64) u128 128),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u113 Z2515 113),(R (R (R (R Z7677 u24 24) u40 40) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3202⟩,⟨⟨Z1038,(R (R Z5596 u26 26) u90 90),Z1038,Z1038⟩,⟨Z1874,(R (R Z6970 u64 64) u128 128),Z1874,Z1874⟩,Z2675,Z3601⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3878,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1305 u81 81) u90 90),Z6094,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R Z2098 u72 72),Z7413,(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2870⟩,⟨⟨(R Z509 u90 90),(R (R Z5204 u15 15) u79 79),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1488,Z6582,Z1488,Z1488⟩,⟨(R u107 Z2278 107),Z7580,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R Z5300 u15 15) u79 79),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1656,(R Z6824 u24 24),Z1656,Z1656⟩,⟨(R u113 Z2553 113),(R Z7755 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z3261 u128 128)⟩,⟨⟨Z1100,(R (R Z5623 u26 26) u90 90),Z1100,Z1100⟩,⟨(R u45 Z1892 45),Z7012,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2720 113),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1135,Z5667,Z1135,Z1135⟩,⟨Z1972,Z7098,Z1972,Z1972⟩,Z2772⟩,⟨⟨Z247,(R (R Z4934 u15 15) u79 79),Z247,Z247⟩,⟨Z1400,(R (R Z6348 u64 64) u128 128),Z1400,Z1400⟩,⟨(R Z2206 u110 110),(R (R Z7460 u64 64) u128 128),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R u113 Z2937 113)⟩,⟨⟨Z594,(R (R Z5250 u15 15) u79 79),Z594,Z594⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z6657 u40 40),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2331 45),(R (R Z7629 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u45 Z3117 45)⟩,⟨⟨Z998,(R (R Z5348 u26 26) u90 90),Z998,Z998⟩,⟨Z1777,(R (R (R Z6873 u40 40) u64 64) u128 128),Z1777,Z1777⟩,⟨Z2628,(R Z7797 u40 40),Z2628,Z2628⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3811,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1163 23),Z5846,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R Z2020 u40 40),(R (R Z7151 u64 64) u128 128),(R Z2020 u40 40),(R Z2020 u40 40)⟩,Z2795⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R (R Z4986 u26 26) u90 90),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1431,(R Z6460 u24 24),Z1431,Z1431⟩,⟨(R u107 Z2234 107),Z7492,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2993⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5267 u15 15) u79 79),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1576,(R (R Z6706 u64 64) u128 128),Z1576,Z1576⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z7659 u24 24) u64 64) u128 128),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3176⟩,⟨⟨Z1026,Z5451,Z1026,Z1026⟩,⟨Z1847,(R Z6940 u40 40),Z1847,Z1847⟩,⟨Z2663,(R Z7834 u40 40),Z2663,Z2663⟩,Z3521⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨(R Z1253 u72 72),Z6044,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2048,(R Z7279 u40 40),Z2048,Z2048⟩,(R Z2836 u87 87)⟩,⟨⟨Z463,Z5042,Z463,Z463⟩,⟨(R Z1463 u90 90),Z6526,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u43 Z2250 43),(R (R Z7551 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u79 79) 80),(R (R Z5285 u15 15) u79 79),(R u80 (R (R Z828 u72 72) u79 79) 80),(R u80 (R (R Z828 u72 72) u79 79) 80)⟩,⟨(R (R Z1623 u79 79) u87 87),Z6793,(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R u49 Z2524 49),(R (R (R Z7687 u24 24) u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3209 u110 110)⟩,⟨⟨Z1042,(R (R Z5606 u26 26) u90 90),Z1042,Z1042⟩,⟨Z1878,(R Z6978 u24 24),Z1878,Z1878⟩,Z2679,Z3615⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3882,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1365,(R (R Z6166 u64 64) u128 128),Z1365,Z1365⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7419,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2878⟩,⟨⟨(R u107 Z547 107),(R (R Z5221 u15 15) u79 79),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1501,Z6594,Z1501,Z1501⟩,⟨(R u45 Z2301 45),Z7593,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3087⟩,⟨⟨(R u23 Z954 23),(R (R Z5305 u15 15) u79 79),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u80 Z1665 80),Z6834,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u113 Z2557 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3322⟩,⟨⟨Z1104,(R (R Z5630 u26 26) u90 90),Z1104,Z1104⟩,⟨(R u109 Z1925 109),(R (R Z7021 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2734,Z3671⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32560 ok32560)
