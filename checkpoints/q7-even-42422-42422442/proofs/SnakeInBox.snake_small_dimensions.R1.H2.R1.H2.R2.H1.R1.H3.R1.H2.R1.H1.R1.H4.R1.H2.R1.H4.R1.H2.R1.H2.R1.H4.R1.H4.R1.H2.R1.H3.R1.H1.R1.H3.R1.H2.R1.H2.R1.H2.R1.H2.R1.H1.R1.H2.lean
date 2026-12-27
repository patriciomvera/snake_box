import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s28883 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 1008911876090232860) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 6494019602851450667020) (lf 1646665) (lf 1646665)) (lf 15906676933)) (node (node (lf 900803497552822404) (lf 123156241842204) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1062946280693858444) (lf 105565196386356) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854107422429315212) (lf 15839002732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449747505)) (node (node (lf 14026907785) (lf 900822190994817082) (lf 14026907785) (lf 14026907785)) (node (lf 134702591025331) (lf 8265006138411358617658) (lf 134702591025331) (lf 134702591025331)) (node (lf 974919) (lf 104465550524466) (lf 974919) (lf 974919)) (lf 14093884496544902398014)) (node (node (lf 10330428896601853558792) (lf 7527082313574408159256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581247) (lf 122609506451536) (lf 1581247) (lf 1581247)) (lf 6241755165) (lf 3211559))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 161630826807302) (lf 105563719991326) (lf 161630826807302) (lf 161630826807302)) (node (lf 119311039013061) (lf 8781587004781436207116) (lf 119311039013061) (lf 119311039013061)) (lf 15503777959)) (node (node (lf 13624500363) (lf 1008913529518686238) (lf 13624500363) (lf 13624500363)) (node (lf 16040419471) (lf 113262583201856) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125265038) (lf 93469494558756) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13724904574675183108148)) (node (node (lf 10134659219) (lf 1008916274136809507) (lf 10134659219) (lf 10134659219)) (node (lf 12819308695) (lf 7822338327135587500096) (lf 12819308695) (lf 12819308695)) (node (lf 2023575) (lf 127556100358206) (lf 2023575) (lf 2023575)) (lf 3187075)) (node (node (lf 7969822186296669536392) (lf 9371810764144247308312) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 175926223028272) (lf 1062972118746890278) (lf 175926223028272) (lf 175926223028272)) (lf 1843297) (lf 3391797))) (node (node (node (lf 11074084997) (lf 810737553325326360) (lf 11074084997) (lf 11074084997)) (node (lf 15772000427) (lf 8264952079822667284510) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 96766955749396) (lf 13758980235) (lf 13758980235)) (lf 16846266603)) (node (node (lf 11610988677) (lf 12886237248) (lf 11610988677) (lf 11610988677)) (node (lf 12953460909) (lf 139652204838996) (lf 12953460909) (lf 12953460909)) (node (lf 14027448525) (lf 17181229094) (lf 14027448525) (lf 14027448525)) (lf 1693418338862825560)) (node (node (lf 46732801187861) (lf 810731499300290584) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288703129) (lf 9371954912317672259668) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101272265) (lf 17181818990) (lf 15101272265) (lf 15101272265)) (lf 3293453)) (node (node (lf 1279072873654468628) (lf 954849988058529820) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1153027620231053472) (lf 14966980688) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 106994141370981130044981282) (lf 3178821))) (node (node (node (lf 13356032135) (lf 107212987154460) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 7822320294045380313118) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 1062942981286101034) (lf 130305886871749) (lf 130305886871749)) (lf 15906480301)) (node (node (lf 13892837519) (lf 837768490630152227) (lf 13892837519) (lf 13892837519)) (node (lf 31339638579237) (lf 7600923348458071916596) (lf 31339638579237) (lf 31339638579237)) (node (lf 51132995510293) (lf 97868346441776) (lf 51132995510293) (lf 51132995510293)) (lf 16846315707)) (node (node (lf 2080579607) (lf 7822131139562495524888) (lf 2080579607) (lf 2080579607)) (node (lf 138001260109995) (lf 14966439950) (lf 138001260109995) (lf 138001260109995)) (lf 1810587) (lf 3440925)) (node (node (lf 106113677910169) (lf 918833285130780700) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111747289221) (lf 81372987424776) (lf 117111747289221) (lf 117111747289221)) (lf 8929278100447367282850) (lf 3375445)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927599370608674) (lf 954873077803057180) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57729796874309) (lf 8707655913298387664908) (lf 57729796874309) (lf 57729796874309)) (lf 15369543845)) (node (node (lf 2885804043) (lf 13087522846) (lf 2885804043) (lf 2885804043)) (node (lf 16040468651) (lf 116560312827956) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644900102929465414) (lf 1044939577892864062) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7047094321)) (node (node (lf 11879587977) (lf 954870335869190202) (lf 11879587977) (lf 11879587977)) (node (lf 101716973625493) (lf 8265042167208377647162) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777875) (lf 104465953177656) (lf 1777875) (lf 1777875)) (lf 141304358887615)) (node (node (lf 10330573028832560971784) (lf 7084387477402337886232) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140200686117023) (lf 134154579869812) (lf 140200686117023) (lf 140200686117023)) (lf 14832804045) (lf 3162411))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 1324114368157466630) (lf 116558836432926) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 128106595131529) (lf 93468018163726) (lf 128106595131529) (lf 128106595131529)) (lf 860261)) (node (node (lf 42333143932939) (lf 1144021518340046878) (lf 42333143932939) (lf 42333143932939)) (node (lf 855780697633505422) (lf 112163608428616) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 53331750412365) (lf 97867541135396) (lf 53331750412365) (lf 53331750412365)) (lf 16443547829)) (node (node (lf 7748434236364146507923) (lf 1008918479804039244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986675349635222) (lf 8265069192104676802624) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 5973385289) (lf 129755526299716) (lf 5973385289) (lf 5973385289)) (lf 3293443)) (node (node (lf 2080612379) (lf 7600977376260437671960) (lf 2080612379) (lf 2080612379)) (node (lf 106115691389089) (lf 1004410480452206634) (lf 106115691389089) (lf 106115691389089)) (lf 1585320401457348688) (lf 3359035))) (node (node (node (lf 13221601413) (lf 878304192119652376) (lf 13221601413) (lf 13221601413)) (node (lf 15772115115) (lf 7527109338470707314718) (lf 15772115115) (lf 15772115115)) (node (lf 1679437) (lf 107762072190996) (lf 1679437) (lf 1679437)) (lf 16040943819)) (node (node (lf 918828891447050372) (lf 13691805772) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11289920815357025861650) (lf 8264952087519248678956) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085556937) (lf 97867943788586) (lf 123709085556937) (lf 123709085556937)) (lf 1693417238545760312)) (node (node (lf 117110136283283) (lf 918817891967795224) (lf 117110136283283) (lf 117110136283283)) (node (lf 67624193450027) (lf 1004417075240370184) (lf 67624193450027) (lf 67624193450027)) (node (lf 761931) (lf 1153035866970128452) (lf 761931) (lf 761931)) (lf 3326223)) (node (node (lf 1302559) (lf 12482723868) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 15973736558) (lf 1630403) (lf 1630403)) (lf 1876163) (lf 3293509))) (node (node (node (lf 9740205143286557491204) (lf 98960543219740) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 95119232770189) (lf 9371900839435329765406) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 1071953479075741744) (lf 114912724033677) (lf 114912724033677)) (lf 140203773485263)) (node (node (lf 9597722761) (lf 878307492533633076) (lf 9597722761) (lf 9597722761)) (node (lf 64324987412517) (lf 7600959377255090946100) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 8560118009296671146032) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16846332141)) (node (node (lf 10268893331) (lf 98966247473176) (lf 10268893331) (lf 10268893331)) (node (lf 1126004372998013082) (lf 140752454795278) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 2056403) (lf 3359007)) (node (node (lf 123708011454623) (lf 1144013269854748700) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412634141899923931268) (lf 96766150443016) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047258181) (lf 3539285)))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 1144026463994478620) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527527676485877828) (lf 107761535320076) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7449927719)) (node (node (lf 9597722763) (lf 900809546275553310) (lf 9597722763) (lf 9597722763)) (node (lf 12819243151) (lf 109963645616186) (lf 12819243151) (lf 12819243151)) (node (lf 131405666967751) (lf 1044949473497514064) (lf 131405666967751) (lf 131405666967751)) (lf 1657384043480219696)) (node (node (lf 792721504878035080) (lf 900827140743299136) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 1098979476296319140) (lf 8265096210403906191418) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777815) (lf 130854232637496) (lf 1777815) (lf 1777815)) (lf 9445881518900173848766)) (node (node (lf 101715631349909) (lf 7822257240352062128152) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819325087) (lf 14161313828) (lf 12819325087) (lf 12819325087)) (lf 794719) (lf 3326251))) (node (node (node (lf 1409392645) (lf 3441023) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 7822194193255813709854) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 10738630676) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 128108541542600)) (node (node (lf 9887652997285959254020) (lf 13087637548) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176731336846) (lf 139651399532616) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 6510223439) (lf 114360215797796) (lf 6510223439) (lf 6510223439)) (lf 2023543)) (node (node (lf 29139004465171) (lf 1008922871206674499) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953542169) (lf 7600977402648716738632) (lf 35737953542169) (lf 35737953542169)) (node (lf 794713) (lf 130855843250256) (lf 794713) (lf 794713)) (lf 3178761)) (node (node (lf 10671579283) (lf 8265096191712208519192) (lf 10671579283) (lf 10671579283)) (node (lf 141300197744801) (lf 140752455024682) (lf 141300197744801) (lf 141300197744801)) (lf 9445746397716005191888) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 918841536568459288) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 9371783745845017919518) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162573) (lf 17181081620) (lf 59928820162573) (lf 59928820162573)) (lf 1941613)) (node (node (lf 1215988393071165446) (lf 15033172003) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 102816485367955) (lf 8265042159511796252716) (lf 102816485367955) (lf 102816485367955)) (node (lf 1008921229322191048) (lf 114360618450986) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8523833403)) (node (node (lf 117110136283269) (lf 1143997876691763224) (lf 117110136283269) (lf 117110136283269)) (node (lf 11585104751532957843482) (lf 1004393985764278284) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1007699) (lf 1153049061915164752) (lf 1007699) (lf 1007699)) (lf 3277077)) (node (node (lf 88521357615247) (lf 13825064988) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681079912863791333380) (lf 1062972120760156228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1892547) (lf 3457353))) (node (node (node (lf 1188989885655097348) (lf 107215269134364) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 130304007577765) (lf 105564659515436) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629957) (lf 882806692772347960) (lf 130306960629957) (lf 130306960629957)) (lf 16040911055)) (node (node (lf 10805698697) (lf 1008905279020367907) (lf 10805698697) (lf 10805698697)) (node (lf 64325255864341) (lf 9371864822732938641460) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406036) (lf 127555160834096) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1153058959936815324)) (node (node (lf 10671546515) (lf 112160387203096) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244511) (lf 1044957719029415956) (lf 35738356244511) (lf 35738356244511)) (lf 2056347) (lf 3522847)) (node (node (lf 15101075617) (lf 927843783054671900) (lf 15101075617) (lf 15101075617)) (node (lf 5302198343) (lf 78074720927756) (lf 5302198343) (lf 5302198343)) (lf 7852564549) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 1144030862041055260) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485861384) (lf 130851279847436) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15638257831)) (node (node (lf 10403045515) (lf 954852741804097566) (lf 10403045515) (lf 10403045515)) (node (lf 11476983951) (lf 123157785346106) (lf 11476983951) (lf 11476983951)) (node (lf 131405532684431) (lf 140753058922600) (lf 131405532684431) (lf 131405532684431)) (lf 2007157)) (node (node (lf 936845490254889096) (lf 1008913531800387648) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 12819308723) (lf 7600959383852160712768) (lf 12819308723) (lf 12819308723)) (node (lf 2023647) (lf 8560226100085774745656) (lf 2023647) (lf 2023647)) (lf 141304358772929)) (node (node (lf 119309428007049) (lf 7527136356769936703512) (lf 119309428007049) (lf 119309428007049)) (node (lf 17114325151) (lf 1004399485067329574) (lf 17114325151) (lf 17114325151)) (lf 1843423) (lf 3309873))) (node (node (node (lf 4630683653) (lf 734173610880778264) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 7379508364282998194206) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1663051) (lf 140748226986004) (lf 1663051) (lf 1663051)) (lf 7315742763)) (node (node (lf 81000834017453136196747268) (lf 12482723875) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 167130062790700) (lf 116562057658446) (lf 167130062790700) (lf 167130062790700)) (node (lf 6510223433) (lf 134151425392676) (lf 6510223433) (lf 6510223433)) (lf 17114783975)) (node (node (lf 46731190542357) (lf 1144037461594194016) (lf 46731190542357) (lf 46731190542357)) (node (lf 1405158271937314840) (lf 9371900862525073948744) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 729113) (lf 17181769832) (lf 729113) (lf 729113)) (lf 3326217)) (node (node (lf 12550627467) (lf 837756396002066460) (lf 12550627467) (lf 12550627467)) (node (lf 141300197630113) (lf 1071979318672736304) (lf 141300197630113) (lf 141300197630113)) (lf 9445746397715736690848) (lf 3473729))) (node (node (node (lf 2617368583) (lf 1143997876691820568) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964941) (lf 7822284265248361283614) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947084) (lf 11007164452) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906726061)) (node (node (lf 10671480967) (lf 17046683683) (lf 10671480967) (lf 10671480967)) (node (lf 16308920467) (lf 7822257255745224917044) (lf 16308920467) (lf 16308920467)) (node (lf 1728707) (lf 134151828045866) (lf 1728707) (lf 1728707)) (lf 2056379)) (node (node (lf 954862087049461892) (lf 7084261376612771282968) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 138001528610995) (lf 1071979316256817164) (lf 138001528610995) (lf 138001528610995)) (lf 104576584825608356753915930) (lf 3490073)) (node (node (lf 8191210140627843104910) (lf 900814488306286620) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 112713432342661) (lf 1099005867393450088) (lf 112713432342661) (lf 112713432342661)) (lf 1925283) (lf 3440975))) (node (node (node (lf 10268778629) (lf 112163272884252) (lf 10268778629) (lf 10268778629)) (node (lf 1062946280693907620) (lf 116559775957036) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132676) (lf 12751994942) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449976913)) (node (node (lf 14027071631) (lf 1144013272338382900) (lf 14027071631) (lf 14027071631)) (node (lf 11363716796102272647188) (lf 7379562422871689527354) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 729111) (lf 17181311024) (lf 729111) (lf 729111)) (lf 137455329968348)) (node (node (lf 1237127) (lf 139648178307096) (lf 1237127) (lf 1237127)) (node (lf 1432213954964701214) (lf 122606956314666) (lf 1432213954964701214) (lf 1432213954964701214)) (lf 6510321741) (lf 3260709)) (node (node (lf 352291) (lf 900825483422728220) (lf 352291) (lf 352291)) (node (lf 15503843527) (lf 6272631652368769122316) (lf 15503843527) (lf 15503843527)) (lf 16443580645) (lf 3440993))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 90117) (lf 90117)) (node (lf 1466531) (lf 1144019866924613660) (lf 1466531) (lf 1466531)) (node (lf 44535120453701) (lf 93467883945996) (lf 44535120453701) (lf 44535120453701)) (lf 15906676901)) (node (node (lf 1138699) (lf 123158389325852) (lf 1138699) (lf 1138699)) (node (lf 11879669927) (lf 109963242962996) (lf 11879669927) (lf 11879669927)) (node (lf 8707854109071898083468) (lf 15973220462) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7315726417)) (node (node (lf 11879587981) (lf 900822184887869498) (lf 11879587981) (lf 11879587981)) (node (lf 99517816152213) (lf 7527172404258653405242) (lf 99517816152213) (lf 99517816152213)) (node (lf 581655) (lf 129754318340146) (lf 581655) (lf 581655)) (lf 14093884496544365527102)) (node (node (lf 10330573011789929414664) (lf 7600869289869380583448) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575583) (lf 127557510103144) (lf 12953575583) (lf 12953575583)) (lf 15101305045) (lf 3227943))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 161635054706722) (lf 109961766567966) (lf 161635054706722) (lf 161635054706722)) (node (lf 128107132035269) (lf 1153035863212032012) (lf 128107132035269) (lf 128107132035269)) (lf 9076870068535266164902)) (node (node (lf 7453250302387237781643) (lf 1144001175226703902) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819161231) (lf 116561118134336) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092016033906830) (lf 8707628904894762926116) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443662549)) (node (node (lf 10403094675) (lf 1008916274136809539) (lf 10403094675) (lf 10403094675)) (node (lf 855785096216887446) (lf 8265060184905422045248) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9076798002143725928598) (lf 129755123646526) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3195139)) (node (node (lf 7969822190145161576584) (lf 7527172385566955733016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1441187619047669808) (lf 140752454991910) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 12986944728738600517712) (lf 3506485))) (node (node (node (lf 13221568645) (lf 810731500307120152) (lf 13221568645) (lf 13221568645)) (node (lf 102815948431499) (lf 9371756724247253647390) (lf 102815948431499) (lf 102815948431499)) (node (lf 15772278987) (lf 97866467393556) (lf 15772278987) (lf 15772278987)) (lf 15906726091)) (node (node (lf 13758472325) (lf 13087801408) (lf 13758472325) (lf 13758472325)) (node (lf 1466419) (lf 139653010145376) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 1153035864956862502) (lf 123709085573321) (lf 123709085573321)) (lf 1693418338862825528)) (node (node (lf 83418980840614172431630340) (lf 837753097467166744) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105565532881048) (lf 1004384089891045384) (lf 105565532881048) (lf 105565532881048)) (node (lf 15101272217) (lf 17181868148) (lf 15101272217) (lf 15101272217)) (lf 3162383)) (node (node (lf 1279072873654468620) (lf 1144001175226662940) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1153027619828400288) (lf 15571083368) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 1892581) (lf 3195205))) (node (node (node (lf 7305658333200028598407) (lf 1335324) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390292645) (lf 9371846796239801221150) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 11812470832) (lf 112713566560397) (lf 112713566560397)) (lf 1067481769849749676)) (node (node (lf 1695887) (lf 837768497676632116) (lf 1695887) (lf 1695887)) (node (lf 31339638579221) (lf 7822284277342989189172) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 101166881374256) (lf 64327135043605) (lf 64327135043605)) (lf 16846250171)) (node (node (lf 1677910023) (lf 8264852997332330070040) (lf 1677910023) (lf 1677910023)) (node (lf 855786745484361882) (lf 1004417075643023374) (lf 855786745484361882) (lf 855786745484361882)) (lf 1827019) (lf 3473693)) (node (node (lf 123705863954585) (lf 927840484519739420) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377182341) (lf 10738532360) (lf 125908377182341) (lf 125908377182341)) (lf 1876069) (lf 3391829)))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 1106053) (lf 1106053)) (node (lf 10773348923200854310916) (lf 1008916274136809500) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120437257) (lf 97865930522636) (lf 44535120437257) (lf 44535120437257)) (lf 1892455)) (node (node (lf 5033287691) (lf 810737553727979550) (lf 5033287691) (lf 5033287691)) (node (lf 12819243175) (lf 123157382692916) (lf 12819243175) (lf 12819243175)) (node (lf 100948774286038799349235726) (lf 140750240350270) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1657385143260479568)) (node (node (lf 14027071625) (lf 1008908582051905594) (lf 14027071625) (lf 14027071625)) (node (lf 134702591025317) (lf 9371846811632964010042) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827033) (lf 114361557975096) (lf 1827033) (lf 1827033)) (lf 9445881521099734106334)) (node (node (lf 101715631349911) (lf 7379535382582227583000) (lf 101715631349911) (lf 101715631349911)) (node (lf 1564859) (lf 17181179987) (lf 1564859) (lf 1564859)) (lf 1810645) (lf 3195179))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 1368199) (lf 123155906297886) (lf 1368199) (lf 1368199)) (node (lf 128107132035209) (lf 96766553096206) (lf 128107132035209) (lf 128107132035209)) (lf 860233)) (node (node (lf 24740957888517) (lf 11543085091) (lf 24740957888517) (lf 24740957888517)) (node (lf 1071961176731369638) (lf 113263120072776) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 5436465229) (lf 101166076067876) (lf 5436465229) (lf 5436465229)) (lf 16443416757)) (node (node (lf 1220629) (lf 1144026468625399884) (lf 1220629) (lf 1220629)) (node (lf 1107989974287171734) (lf 8265096213702441074752) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 729173) (lf 17181474884) (lf 729173) (lf 729173)) (lf 3350935)) (node (node (lf 1946378251) (lf 9371864807339775852568) (lf 1946378251) (lf 1946378251)) (node (lf 141300197744825) (lf 1004417077522071594) (lf 141300197744825) (lf 141300197744825)) (lf 1585320401457315920) (lf 3391803))) (node (node (node (lf 11074183301) (lf 864780748853870616) (lf 11074183301) (lf 11074183301)) (node (lf 8633913990596238000266) (lf 7600896314765679738910) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388921869) (lf 127553281785876) (lf 44535388921869) (lf 44535388921869)) (lf 16040943787)) (node (node (lf 1171471) (lf 13826023502) (lf 1171471) (lf 1171471)) (node (lf 12550840499) (lf 9371756731943835041836) (lf 12550840499) (lf 12550840499)) (node (lf 14027432137) (lf 101166478721066) (lf 14027432137) (lf 14027432137)) (lf 2056315)) (node (node (lf 99516071190661) (lf 927825091356753944) (lf 99516071190661) (lf 99516071190661)) (node (lf 11584834533905444192282) (lf 1062972116733624328) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1007709) (lf 1153049061109858372) (lf 1007709) (lf 1007709)) (lf 3358995)) (node (node (lf 10551960965571011592206) (lf 12885426204) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663171) (lf 16376389748) (lf 1663171) (lf 1663171)) (lf 1876131) (lf 3342661))) (node (node (node (lf 1188989884648439812) (lf 107214463729692) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 130303739125925) (lf 9371954882630858309662) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960662733) (lf 11946688562) (lf 130306960662733) (lf 130306960662733)) (lf 17114718443)) (node (node (lf 10805698701) (lf 900818886352863267) (lf 10805698701) (lf 10805698701)) (node (lf 64324987412501) (lf 8265042163909842763828) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 8707691961886615994416) (lf 134704470204565) (lf 134704470204565)) (lf 17248985325)) (node (node (lf 10671562903) (lf 102264782405656) (lf 10671562903) (lf 10671562903)) (node (lf 1126002723126591642) (lf 116009215361044) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1728667) (lf 3408159)) (node (node (lf 12953329817) (lf 864793387331960860) (lf 12953329817) (lf 12953329817)) (node (lf 8412670170696942895236) (lf 114358336749576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047258149) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 1597573) (lf 1597573)) (node (lf 125906229436549) (lf 954876376337989660) (lf 125906229436549) (lf 125906229436549)) (node (lf 99135164195684672269221896) (lf 114358605185036) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040927463)) (node (node (lf 10403029131) (lf 900827138461597726) (lf 10403029131) (lf 10403029131)) (node (lf 16040583345) (lf 112162668904506) (lf 16040583345) (lf 16040583345)) (node (lf 131405666967695) (lf 140751448309840) (lf 131405666967695) (lf 131405666967695)) (lf 7852679219)) (node (node (lf 936836692953890952) (lf 927847087293972544) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 1098979476296319124) (lf 9371900854828492554298) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1728711) (lf 134152767569976) (lf 1728711) (lf 1728711)) (lf 9408965512754617893054)) (node (node (lf 101715094446217) (lf 8264979098121896673304) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325179) (lf 14966620196) (lf 17114325179) (lf 17114325179)) (lf 778319) (lf 3178801))) (node (node (node (lf 2483134469) (lf 3473791) (lf 2483134469) (lf 2483134469)) (node (lf 10994520700901422022666) (lf 8264916051025648255006) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8560262138234951729288) (lf 855771900063236116) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15638249672)) (node (node (lf 9887797112474035109892) (lf 12080021539) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1071961176328683662) (lf 116561923440716) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750395977) (lf 127554355527716) (lf 53331750395977) (lf 53331750395977)) (lf 1040503)) (node (node (lf 46731190509587) (lf 1008922877850550356) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362543157) (lf 8265060189303468556360) (lf 4362543157) (lf 4362543157)) (node (lf 6510288921) (lf 17181573200) (lf 6510288921) (lf 6510288921)) (lf 3211529)) (node (node (lf 10671579275) (lf 9371900836136794882072) (lf 10671579275) (lf 10671579275)) (node (lf 106115288670369) (lf 14161412144) (lf 106115288670369) (lf 106115288670369)) (lf 8302034753247350751392) (lf 3375425))) (node (node (node (lf 1006706695) (lf 954870333587488792) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416811) (lf 7379562407478526738462) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551661581) (lf 8560226080294565445652) (lf 59928551661581) (lf 59928551661581)) (lf 7315497005)) (node (node (lf 1216014781350232070) (lf 15033720928) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 133603213615283) (lf 8265069181109560524844) (lf 133603213615283) (lf 133603213615283)) (node (lf 696403) (lf 127554758180906) (lf 696403) (lf 696403)) (lf 2089211)) (node (node (lf 810731505810817156) (lf 86871619387416) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104749883086422042) (lf 14161117196) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1007691) (lf 8781713142954398154832) (lf 1007691) (lf 1007691)) (lf 3375385)) (node (node (lf 105014166282395) (lf 14227767324) (lf 105014166282395) (lf 105014166282395)) (node (lf 97926681115941660810297348) (lf 1062972121565462608) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1892515) (lf 3375437))) (node (node (node (lf 10268778631) (lf 109962102112284) (lf 10268778631) (lf 10268778631)) (node (lf 130304007577741) (lf 109962706092076) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 936849888300892216) (lf 121509793800333) (lf 121509793800333)) (lf 17114718415)) (node (node (lf 11879440521) (lf 1008905283517022260) (lf 11879440521) (lf 11879440521)) (node (lf 64324987297813) (lf 8265069185507607035956) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 129754184122416) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140754267570412)) (node (node (lf 1237139) (lf 113259898847256) (lf 1237139) (lf 1237139)) (node (lf 69823350956091) (lf 1062972117538930708) (lf 69823350956091) (lf 69823350956091)) (lf 9224371956932425629850) (lf 3178789)) (node (node (lf 1008911880453079192) (lf 954865381221548060) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13893181639) (lf 81373255860236) (lf 13893181639) (lf 13893181639)) (lf 7852564517) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 1026919682161262724) (lf 94568603549726) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912455614661) (lf 134149814779916) (lf 114912455614661) (lf 114912455614661)) (lf 16040911047)) (node (node (lf 11476787339) (lf 954849988058832926) (lf 11476787339) (lf 11476787339)) (node (lf 16040419495) (lf 139650460008506) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092566125297862) (lf 1071986464424575084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7852679253)) (node (node (lf 936845490254872712) (lf 1144021520621748288) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 12416606375) (lf 7822320312737077985344) (lf 12416606375) (lf 12416606375)) (node (lf 1826967) (lf 8707800052675719594040) (lf 1826967) (lf 1826967)) (lf 17248821441)) (node (node (lf 6789122479188201341064) (lf 7600923333064909127704) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17114325151) (lf 14966636582) (lf 17114325151) (lf 17114325151)) (lf 1827023) (lf 3162419))) (node (node (node (lf 4630814725) (lf 878288798956634136) (lf 4630814725) (lf 4630814725)) (node (lf 10994736881380117200906) (lf 7527082316872943042590) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302231115) (lf 90169885884436) (lf 5302231115) (lf 5302231115)) (lf 7449960491)) (node (node (lf 9887797121271134789636) (lf 12483584058) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 12953460909) (lf 123159127523406) (lf 12953460909) (lf 12953460909)) (node (lf 12396644407632502292552) (lf 17181212708) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 2089207)) (node (node (lf 46732801155093) (lf 1144037463741677664) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526453) (lf 9371954905720602493000) (lf 12953526453) (lf 12953526453)) (node (lf 15101272277) (lf 130857722298476) (lf 15101272277) (lf 15101272277)) (lf 3178765)) (node (node (lf 837756402512576650) (lf 864777994168942620) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 869299194036617376) (lf 14161477688) (lf 869299194036617376) (lf 869299194036617376)) (lf 843877) (lf 3506497))) (node (node (node (lf 9597689991) (lf 1144003925751349272) (lf 9597689991) (lf 9597689991)) (node (lf 26941055082509) (lf 9371810767442782191646) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 936838893184614436) (lf 114912724082885) (lf 114912724082885)) (lf 130307900154029)) (node (node (lf 1171591) (lf 17046683715) (lf 1171591) (lf 1171591)) (node (lf 133603213598867) (lf 8264979113515059462196) (lf 133603213598867) (lf 133603213598867)) (node (lf 1990867) (lf 17181261866) (lf 1990867) (lf 1990867)) (lf 17114816755)) (node (node (lf 954862087250813060) (lf 7379409281792660979736) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015911211163) (lf 140752454778892) (lf 105015911211163) (lf 105015911211163)) (lf 1827037) (lf 3522841)) (node (node (lf 8191210140627843072142) (lf 837768490630152220) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377215173) (lf 1099008066416705644) (lf 125908377215173) (lf 125908377215173)) (lf 1990851) (lf 3457359))) (node (node (node (lf 13490004101) (lf 113260637044764) (lf 13490004101) (lf 13490004101)) (node (lf 8707655931444491223180) (lf 123156845821996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 13154648132) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449976881)) (node (node (lf 14027202703) (lf 1144021519816441908) (lf 14027202703) (lf 14027202703)) (node (lf 11363716797751741415444) (lf 7527136375461634375738) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 680007) (lf 8560145030894435418160) (lf 680007) (lf 680007)) (lf 140753864851676)) (node (node (lf 1253401) (lf 6862999526919656341528) (lf 1253401) (lf 1253401)) (node (lf 12953575611) (lf 1728672) (lf 12953575611) (lf 12953575611)) (lf 6510321693) (lf 3309861)) (node (node (lf 417827) (lf 918839882200645660) (lf 417827) (lf 417827)) (node (lf 13893165191) (lf 6493992581253686394892) (lf 13893165191) (lf 13893165191)) (lf 15638241477) (lf 3473761))))) (node (node (node (node (node (lf 90119) (lf 3342701) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 918844280247222300) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 8707628891700623392780) (lf 40136939708425) (lf 40136939708425)) (lf 16443547845)) (node (node (lf 1006739467) (lf 139651063988252) (lf 1006739467) (lf 1006739467)) (node (lf 12819243179) (lf 112162266251316) (lf 12819243179) (lf 12819243179)) (node (lf 1695823) (lf 16375873652) (lf 1695823) (lf 1695823)) (lf 7315726385)) (node (node (lf 14027071629) (lf 900827140340645946) (lf 14027071629) (lf 14027071629)) (node (lf 134702322573477) (lf 7600959380553625829434) (lf 134702322573477) (lf 134702322573477)) (node (lf 974871) (lf 134152364916786) (lf 974871) (lf 974871)) (lf 14093884494345342271550)) (node (node (lf 10330573028832560988180) (lf 8264952076524132401176) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 17114341567) (lf 127558315409512) (lf 17114341567) (lf 17114341567)) (lf 15101305037) (lf 3260711))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1324114368157466630) (lf 112160789856286) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 114912455598217) (lf 8707908114877520871436) (lf 114912455598217) (lf 114912455598217)) (lf 1908841)) (node (node (lf 1155085) (lf 1144003926154002462) (lf 1155085) (lf 1155085)) (node (lf 16040583335) (lf 123158187999296) (lf 16040583335) (lf 16040583335)) (node (lf 1712209) (lf 96768029491236) (lf 1712209) (lf 1712209)) (lf 16443662517)) (node (node (lf 12013707411) (lf 1008916280780783688) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287270054) (lf 9371864829330008408128) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1777753) (lf 134153170223166) (lf 1777753) (lf 1777753)) (lf 3227907)) (node (node (lf 7969822190145161560200) (lf 8265042148516679974936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 175926222979120) (lf 14161362986) (lf 175926222979120) (lf 175926222979120)) (lf 12986944728738600517712) (lf 3522869))) (node (node (node (lf 10000375941) (lf 878300893584719896) (lf 10000375941) (lf 10000375941)) (node (lf 129205167038635) (lf 7084387480700872769566) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893197963) (lf 101165002326036) (lf 13893197963) (lf 13893197963)) (lf 15906726059)) (node (node (lf 13758734477) (lf 13423108168) (lf 13758734477) (lf 13758734477)) (node (lf 11289920815357093109794) (lf 6862999537914772619308) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 14027448521) (lf 96768432144426) (lf 14027448521) (lf 14027448521)) (lf 1693418338862694456)) (node (node (lf 99516071190675) (lf 864774695634042904) (lf 99516071190675) (lf 99516071190675)) (node (lf 1531963) (lf 1004396184519131144) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 1153052359242137662) (lf 14564270233) (lf 14564270233)) (lf 3244303)) (node (node (lf 10478164980977407000588) (lf 11543085084) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 565315) (lf 15839420524) (lf 565315) (lf 565315)) (lf 1925349) (lf 3227973))) (node (node (node (lf 1122313) (lf 1597468) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 7822347315643144585246) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871693) (lf 1044931881311469616) (lf 130305886871693) (lf 130305886871693)) (lf 1957999)) (node (node (lf 10671480967) (lf 837768491234181172) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864371) (lf 8265006135112823734324) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632900) (lf 7010591507102250238000) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17249034485)) (node (node (lf 2080563219) (lf 9371657641756916432920) (lf 2080563219) (lf 2080563219)) (node (lf 1126004372998078634) (lf 1044957718626762766) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 2056415) (lf 3490077)) (node (node (lf 12953329823) (lf 954862082686615580) (lf 12953329823) (lf 12953329823)) (node (lf 8412670172896167502018) (lf 90169080578056) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7315726437) (lf 3424597)))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 10773348927598900822020) (lf 1144024264971190300) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259970569) (lf 101164465455116) (lf 57729259970569) (lf 57729259970569)) (lf 7449944167)) (node (node (lf 2885902347) (lf 837759151492251678) (lf 2885902347) (lf 2885902347)) (node (lf 11879637135) (lf 139650057355316) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929465358) (lf 936856485370658884) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1657385143260282928)) (node (node (lf 14027202697) (lf 1008913531397734458) (lf 14027202697) (lf 14027202697)) (node (lf 134702322458773) (lf 7822338323837052616762) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777863) (lf 127555697705016) (lf 1777863) (lf 1777863)) (lf 9445881521099733975230)) (node (node (lf 101715094462601) (lf 7527109335172172431384) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819325087) (lf 17181696160) (lf 12819325087) (lf 12819325087)) (lf 1810637) (lf 3244331))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 1892519) (lf 139648580960286) (lf 1892519) (lf 1892519)) (node (lf 8560262142083443769540) (lf 129751902421006) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 128108541542600)) (node (node (lf 42333143932933) (lf 11544059948) (lf 42333143932933) (lf 42333143932933)) (node (lf 1071953479747289230) (lf 116561655005256) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53331750412361) (lf 104464611000356) (lf 53331750412361) (lf 53331750412361)) (lf 134705544077493)) (node (node (lf 15944596496403) (lf 1008919579315667022) (lf 15944596496403) (lf 15944596496403)) (node (lf 1107989973884518550) (lf 9371900858127027437632) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 5973385241) (lf 127557308317776) (lf 5973385241) (lf 5973385241)) (lf 3514795)) (node (node (lf 3959660571) (lf 7822347312344609701912) (lf 3959660571) (lf 3959660571)) (node (lf 106115691323553) (lf 1044957720505810986) (lf 106115691323553) (lf 106115691323553)) (lf 141302345441441) (lf 3506491))) (node (node (node (lf 13221666949) (lf 878307490654584856) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 7822257243650597011486) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 129752305074196) (lf 59928820162629) (lf 59928820162629)) (lf 16846250155)) (node (node (lf 43432789794827) (lf 14228414548) (lf 43432789794827) (lf 43432789794827)) (node (lf 12148170899) (lf 7822257251347178405932) (lf 12148170899) (lf 12148170899)) (node (lf 15101206733) (lf 104465013653546) (lf 15101206733) (lf 15101206733)) (lf 8523833459)) (node (node (lf 117108257235077) (lf 954846689523630104) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104751532957909034) (lf 1099000913752653832) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 761883) (lf 8707908152260916215888) (lf 761883) (lf 761883)) (lf 3391763)) (node (node (lf 10551960982613777399830) (lf 13422362652) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1613893) (lf 2097363) (lf 1613893) (lf 1613893)) (lf 1925351) (lf 3408201))) (node (node (node (lf 9740205143286557491204) (lf 102265520603164) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130303739125901) (lf 98967589650476) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510062301325) (lf 12349341752) (lf 121510062301325) (lf 121510062301325)) (lf 140203773452495)) (node (node (lf 11879440525) (lf 900818886352986164) (lf 11879440525) (lf 11879440525)) (node (lf 31339638464533) (lf 9371846808334429126708) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 107763951239216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17248919773)) (node (node (lf 10268893319) (lf 105563317338136) (lf 10268893319) (lf 10268893319)) (node (lf 9224227823600260169882) (lf 1004396185324437524) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2056395) (lf 3440927)) (node (node (lf 15100813465) (lf 900822184887795740) (lf 15100813465) (lf 15100813465)) (node (lf 8412670172895966150788) (lf 129751499767816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7315693637) (lf 3424599)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 810742502000967812) (lf 1008919572671741980) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99135754527523827993837576) (lf 127552744914956) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16577798375)) (node (node (lf 11476770955) (lf 918841536971112478) (lf 11476770955) (lf 11476770955)) (node (lf 16040468623) (lf 113262180548666) (lf 16040468623) (lf 16040468623)) (node (lf 131405532717255) (lf 1062977066146562152) (lf 131405532717255) (lf 131405532717255)) (lf 16443662515)) (node (node (lf 936845489046913160) (lf 954870336271843392) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1098977826827436180) (lf 9371954898024021098554) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728663) (lf 17181376568) (lf 1728663) (lf 1728663)) (lf 17249067233)) (node (node (lf 119307280490633) (lf 9371783742546483036184) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564831) (lf 1004407181514620964) (lf 1564831) (lf 1564831)) (lf 1040479) (lf 3211569))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 10994736881380184383522) (lf 6862999530218191224862) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8560262142083443769480) (lf 936836693356052500) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15638233288)) (node (node (lf 9887797121270128132100) (lf 12080144436) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1450033) (lf 123158993305676) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 129753378816036) (lf 5436448841) (lf 5436448841)) (lf 17114783987)) (node (node (lf 15944596496389) (lf 1144030864524427348) (lf 15944596496389) (lf 15944596496389)) (node (lf 3825639449) (lf 7822347338732888768584) (lf 3825639449) (lf 3825639449)) (node (lf 729161) (lf 129757942218856) (lf 729161) (lf 729161)) (lf 3227913)) (node (node (lf 12550660251) (lf 9371954879332323426328) (lf 12550660251) (lf 12550660251)) (node (lf 141300197695665) (lf 14966718512) (lf 141300197695665) (lf 141300197695665)) (lf 9445746397716005191840) (lf 3408193))) (node (node (node (lf 2617319431) (lf 1008895936929988632) (lf 2617319431) (lf 2617319431)) (node (lf 24741897609229) (lf 7527136360068471586846) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 1153049057888632852) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13429720636300764741676)) (node (node (lf 10671480971) (lf 15033172035) (lf 10671480971) (lf 10671480971)) (node (lf 12550824083) (lf 9371954890327439704108) (lf 12550824083) (lf 12550824083)) (node (lf 679955) (lf 129753781469226) (lf 679955) (lf 679955)) (lf 2056435)) (node (node (lf 954846693886673028) (lf 6641539518842936737816) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911276715) (lf 14966423564) (lf 105015911276715) (lf 105015911276715)) (node (lf 614427) (lf 1153052360450097232) (lf 614427) (lf 614427)) (lf 3408153)) (node (node (lf 8191075032088930599054) (lf 15033171996) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681115943859833552900) (lf 1062977070374420584) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1990891) (lf 3457357))) (node (node (node (lf 13490004103) (lf 109964249595932) (lf 13490004103) (lf 13490004103)) (node (lf 130303739076749) (lf 112161729380396) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1044936279357980728) (lf 130305886822541) (lf 130305886822541)) (lf 1144045712696983758)) (node (node (lf 14026924169) (lf 1008905279020490804) (lf 14026924169) (lf 14026924169)) (node (lf 11363446580124630417428) (lf 9371900851529957670964) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 729159) (lf 130853695766576) (lf 729159) (lf 729159)) (lf 140754267570396)) (node (node (lf 10671546503) (lf 116558433779736) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956063) (lf 122606553661476) (lf 69823350956063) (lf 69823350956063)) (lf 1810525) (lf 3195173)) (node (node (lf 303139) (lf 1008908577555300380) (lf 303139) (lf 303139)) (node (lf 15503794375) (lf 10738565132) (lf 15503794375) (lf 15503794375)) (lf 6778560549) (lf 3375457)))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 98966650126366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595147973) (lf 17181016076) (lf 128106595147973) (lf 128106595147973)) (lf 16040911015)) (node (node (lf 13624270987) (lf 954870333990141982) (lf 13624270987) (lf 13624270987)) (node (lf 12819193999) (lf 109964048269376) (lf 12819193999) (lf 12819193999)) (node (lf 8191291231262545068174) (lf 140753461575790) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7852679221)) (node (node (lf 3422724115) (lf 918844288233209928) (lf 3422724115) (lf 3422724115)) (node (lf 12416606359) (lf 8265042170506912530496) (lf 12416606359) (lf 12416606359)) (node (lf 2023623) (lf 8707908139066776682552) (lf 2023623) (lf 2023623)) (lf 141304291655872)) (node (node (lf 7969714099905612644488) (lf 7822284261949826400280) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1581121) (lf 1004417077253636134) (lf 1581121) (lf 1581121)) (lf 2089183) (lf 3227955))) (node (node (node (lf 9463472261) (lf 13087473688) (lf 9463472261) (lf 9463472261)) (node (lf 12550774955) (lf 7600869293167915466782) (lf 12550774955) (lf 12550774955)) (node (lf 13893214411) (lf 91269397528596) (lf 13893214411) (lf 13893214411)) (lf 7181262891)) (node (node (lf 11610988683) (lf 12482797626) (lf 11610988683) (lf 11610988683)) (node (lf 1450157) (lf 139651802185806) (lf 1450157) (lf 1450157)) (node (lf 114912858317001) (lf 8707800041680603316260) (lf 114912858317001) (lf 114912858317001)) (lf 2023655)) (node (node (lf 29139004465157) (lf 711652306021744664) (lf 29139004465157) (lf 29139004465157)) (node (lf 12416622745) (lf 8265069198701746569292) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 134156257230956) (lf 14564368585) (lf 14564368585)) (lf 3195149)) (node (node (lf 1279038238836817932) (lf 900806791724777500) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1153027620231119024) (lf 14966833214) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 876645) (lf 3522881))) (node (node (node (lf 13355786375) (lf 1143997876692082712) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416805) (lf 7527172388865490616350) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323595) (lf 1062939682751217700) (lf 130306155323595) (lf 130306155323595)) (lf 15906676941)) (node (node (lf 13892706439) (lf 17047249022) (lf 13892706439) (lf 13892706439)) (node (lf 8929061900174174208146) (lf 9371783757939645825076) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728659) (lf 1153035865225297962) (lf 1728659) (lf 1728659)) (lf 17114816747)) (node (node (lf 1237015) (lf 7526983234382605828120) (lf 1237015) (lf 1237015)) (node (lf 138001528610987) (lf 122606285078542) (lf 138001528610987) (lf 138001528610987)) (lf 1810635) (lf 3375389)) (node (node (lf 8191210140077751713934) (lf 864790088797028380) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111478853765) (lf 140753462091886) (lf 117111478853765) (lf 117111478853765)) (lf 1990819) (lf 3490127))) (node (node (node (lf 110511187370117) (lf 116559171977244) (lf 110511187370117) (lf 110511187370117)) (node (lf 1062946280693907596) (lf 139649520484396) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707800064226900869260) (lf 13959954512) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7449944145)) (node (node (lf 10805682313) (lf 878307492936286266) (lf 10805682313) (lf 10805682313)) (node (lf 101716973740197) (lf 7600923351756606799930) (lf 101716973740197) (lf 101716973740197)) (node (lf 679959) (lf 1153025970023153712) (lf 679959) (lf 679959)) (lf 2089087)) (node (node (lf 31337759301641) (lf 7084360455804573614104) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953575611) (lf 1826976) (lf 12953575611) (lf 12953575611)) (lf 6241820749) (lf 3326245)) (node (node (lf 1351843) (lf 927847081589604380) (lf 1351843) (lf 1351843)) (node (lf 15503777927) (lf 90169349013516) (lf 15503777927) (lf 15503777927)) (lf 15638241445) (lf 3490145))))) (node (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 10773132750418740527108) (lf 927851479636181020) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259986953) (lf 96766418878476) (lf 57729259986953) (lf 57729259986953)) (lf 16443547813)) (node (node (lf 2885787659) (lf 10603749406) (lf 2885787659) (lf 2885787659)) (node (lf 11879669903) (lf 113261777895476) (lf 11879669903) (lf 11879669903)) (node (lf 61028331806735) (lf 2097312) (lf 61028331806735) (lf 61028331806735)) (lf 7315529777)) (node (node (lf 14027202701) (lf 954865386523361338) (lf 14027202701) (lf 14027202701)) (node (lf 134702322573461) (lf 7822320309438543102010) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038938879508502) (lf 17181327410) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 141304358985967)) (node (node (lf 10330573028832560988168) (lf 9371756720948718764056) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953575583) (lf 130856850292846) (lf 12953575583) (lf 12953575583)) (lf 1843421) (lf 3309863))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 1324114368157466630) (lf 113260301500446) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 128107668906181) (lf 90169483231246) (lf 128107668906181) (lf 128107668906181)) (lf 860263)) (node (node (lf 24740957888523) (lf 1144001175226966046) (lf 24740957888523) (lf 24740957888523)) (node (lf 16040386703) (lf 139650862661696) (lf 16040386703) (lf 16040386703)) (node (lf 44535523156041) (lf 8707655926492527198244) (lf 44535523156041) (lf 44535523156041)) (lf 16443547861)) (node (node (lf 12013756563) (lf 1144024269602144328) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974287270038) (lf 7822347334334842257472) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6510288981) (lf 17181425726) (lf 6510288981) (lf 6510288981)) (lf 3252619)) (node (node (lf 1269787) (lf 9371846792941266337816) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 14966669354) (lf 106115691389105) (lf 106115691389105)) (lf 1585320401457348696) (lf 3277113))) (node (node (node (lf 11074117765) (lf 837759151089598488) (lf 11074117765) (lf 11074117765)) (node (lf 12550758539) (lf 7379535385880762466334) (lf 12550758539) (lf 12550758539)) (node (lf 8634004080183119200394) (lf 104463537258516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846282987)) (node (node (lf 112711552835717) (lf 13423370312) (lf 112711552835717) (lf 112711552835717)) (node (lf 11289920812058490978322) (lf 7379508371979579588652) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 15101206735) (lf 8707655929791062081578) (lf 15101206735) (lf 15101206735)) (lf 1693418338057388088)) (node (node (lf 117108257235091) (lf 900803493189877784) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576115755) (lf 14966390792) (lf 34638576115755) (lf 34638576115755)) (node (lf 1008925627771322520) (lf 8560226106682844512324) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3293455)) (node (node (lf 1279072873654419468) (lf 12080021532) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1614019) (lf 15839518828) (lf 1614019) (lf 1614019)) (lf 1990885) (lf 3260741))) (node (node (node (lf 1188963496369373188) (lf 98959536447516) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130304007577771) (lf 9371873817837565493278) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323589) (lf 1062946279820984368) (lf 130306155323589) (lf 130306155323589)) (lf 8523735119)) (node (node (lf 13892837519) (lf 878304193998700596) (lf 13892837519) (lf 13892837519)) (node (lf 29140480991253) (lf 9371810779537410097204) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 7674674293757002055728) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17249034477)) (node (node (lf 2080563207) (lf 94568200896536) (lf 2080563207) (lf 2080563207)) (node (lf 1126004372998078618) (lf 1062972117136277518) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1826971) (lf 3522845)) (node (node (lf 15100813471) (lf 1008905279020367900) (lf 15100813471) (lf 15100813471)) (node (lf 7822338331541218279556) (lf 93467615510536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7852597349) (lf 3473749)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 927853678659469340) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 104463000387596) (lf 57729796874249) (lf 57729796874249)) (lf 7047274535)) (node (node (lf 5033517067) (lf 878307491057238046) (lf 5033517067) (lf 5033517067)) (node (lf 16040468647) (lf 105565599039546) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644900102929432590) (lf 1062957274937262148) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1657385142991847472)) (node (node (lf 14027202721) (lf 900825489529700416) (lf 14027202721) (lf 14027202721)) (node (lf 828761849185206420) (lf 8265060181606887161914) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 2023641) (lf 129754720993336) (lf 2023641) (lf 2023641)) (lf 9445881521099197104318)) (node (node (lf 88520954912905) (lf 7600896311467144855576) (lf 88520954912905) (lf 88520954912905)) (node (lf 17114325179) (lf 1004399484933111844) (lf 17114325179) (lf 17114325179)) (lf 1826911) (lf 3309867))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 15503515783) (lf 6641602572536254922782) (lf 15503515783) (lf 15503515783)) (node (lf 7969930299079227113608) (lf 17181032462) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15638249700)) (node (node (lf 42334217805837) (lf 11543273516) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176731369614) (lf 123158724870216) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 5436465225) (lf 107763145932836) (lf 5436465225) (lf 5436465225)) (lf 1103514964915290292)) (node (node (lf 46730922074131) (lf 1008922871206674467) (lf 46730922074131) (lf 46730922074131)) (node (lf 1515577) (lf 9371954901322555981888) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 129756331606096) (lf 6510288969) (lf 6510288969)) (lf 3547567)) (node (node (lf 3959676955) (lf 9371873814539030609944) (lf 3959676955) (lf 3959676955)) (node (lf 141300197744817) (lf 1099000916034355242) (lf 141300197744817) (lf 141300197744817)) (lf 141302345375905) (lf 3244351))) (node (node (node (lf 13221798021) (lf 900827138058944536) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 8264979101420431556638) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 134150351650836) (lf 44535388872717) (lf 44535388872717)) (lf 15772246187)) (node (node (lf 43432789794823) (lf 14228676692) (lf 43432789794823) (lf 43432789794823)) (node (lf 16308936883) (lf 8264979109117012951084) (lf 16308936883) (lf 16308936883)) (node (lf 15101206729) (lf 107763548586026) (lf 15101206729) (lf 15101206729)) (lf 8523833451)) (node (node (lf 117110136316053) (lf 1008889885857382424) (lf 117110136316053) (lf 117110136316053)) (node (lf 11585104751532957909018) (lf 1004380791624548364) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 680011) (lf 8781695128555888640080) (lf 680011) (lf 680011)) (lf 3227925)) (node (node (lf 10551960982613777399822) (lf 13690830876) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412161093) (lf 2097375) (lf 46734412161093) (lf 46734412161093)) (lf 1990887) (lf 3424585))) (node (node (node (lf 1188989885655097350) (lf 107214866432028) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 97318390243469) (lf 102266124582956) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 855785095008075832) (lf 130306155323533) (lf 130306155323533)) (lf 17114718439)) (node (node (lf 14026924173) (lf 900827139937992756) (lf 14026924173) (lf 14026924173)) (node (lf 64325255864357) (lf 8265060178308352278580) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117540287063797563540) (lf 114361021104176) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443613405)) (node (node (lf 1253527) (lf 109961363914776) (lf 1253527) (lf 1253527)) (node (lf 1564735) (lf 14966489108) (lf 1564735) (lf 1564735)) (lf 1663131) (lf 3490079)) (node (node (lf 123708011454617) (lf 918836583665713180) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 17180983304) (lf 1630279) (lf 1630279)) (lf 7315693605) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 1026919682631049378) (lf 1144027563506122780) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 99135754527527676485877768) (lf 129751768203276) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15638257863)) (node (node (lf 13624254603) (lf 954849988058570782) (lf 13624254603) (lf 13624254603)) (node (lf 12819194023) (lf 116560715481146) (lf 12819194023) (lf 12819194023)) (node (lf 131405532717199) (lf 1071984265401319528) (lf 131405532717199) (lf 131405532717199)) (lf 9224480056519836713138)) (node (node (lf 936845490254889100) (lf 1008911880586788928) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 1098979476296204436) (lf 7527172407557188288576) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1827015) (lf 1153025970560024632) (lf 1827015) (lf 1827015)) (lf 17249067201)) (node (node (lf 119309428072601) (lf 7379562404179991855128) (lf 119309428072601) (lf 119309428072601)) (node (lf 2089151) (lf 140752454975524) (lf 2089151) (lf 2089151)) (lf 778271) (lf 3244337))) (node (node (node (lf 2483200005) (lf 107212584484888) (lf 2483200005) (lf 2483200005)) (node (lf 10994736873683535806474) (lf 7084360459103108497438) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262142083443753096) (lf 1044923084413141012) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1925227)) (node (node (lf 9887797121271134789642) (lf 13087703092) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 4362477613) (lf 139651667968076) (lf 4362477613) (lf 4362477613)) (node (lf 6510223437) (lf 130852890460196) (lf 6510223437) (lf 6510223437)) (lf 2023667)) (node (node (lf 29139004497941) (lf 1144030866671910996) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543129) (lf 8265096218100487585864) (lf 4362543129) (lf 4362543129)) (node (lf 5973286937) (lf 130857453863016) (lf 5973286937) (lf 5973286937)) (lf 3293449)) (node (node (lf 12550627475) (lf 10603446300) (lf 12550627475) (lf 12550627475)) (node (lf 141300197695649) (lf 1004407182319927344) (lf 141300197695649) (lf 141300197695649)) (lf 9445746397716005126304) (lf 3440961))) (node (node (node (lf 4764803079) (lf 1008913529116033048) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964965) (lf 7600923336363444011038) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344237589254090412032012) (lf 1153052356423565332) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15906726093)) (node (node (lf 1171595) (lf 15033983072) (lf 1171595) (lf 1171595)) (node (lf 16308986035) (lf 7379535397975390371892) (lf 16308986035) (lf 16308986035)) (node (lf 1745107) (lf 130853293113386) (lf 1745107) (lf 1745107)) (lf 2056427)) (node (node (lf 954862087250813074) (lf 6862900447727854010392) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015911276699) (lf 1044957718492545036) (lf 105015911276699) (lf 105015911276699)) (node (lf 1007643) (lf 1153052362060709992) (lf 1007643) (lf 1007643)) (lf 3424537)) (node (node (lf 8191210140627843104918) (lf 17046683676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747322053) (lf 1071984262045827155) (lf 117111747322053) (lf 117111747322053)) (lf 1925315) (lf 3359055))) (node (node (node (lf 110511187370119) (lf 112161125400604) (lf 110511187370119) (lf 110511187370119)) (node (lf 792728653582860428) (lf 113261241024556) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306960629901) (lf 140749837697080) (lf 130306960629901) (lf 130306960629901)) (lf 7449976937)) (node (node (lf 11879587983) (lf 1008913530995081268) (lf 11879587983) (lf 11879587983)) (node (lf 11363716797751741530132) (lf 9371954894725486215220) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 974937) (lf 134152230699056) (lf 974937) (lf 974937)) (lf 140754267504860)) (node (node (lf 1302679) (lf 123155503644696) (lf 1302679) (lf 1302679)) (node (lf 69823216705567) (lf 122606687879206) (lf 69823216705567) (lf 69823216705567)) (lf 6510321749) (lf 3227941)) (node (node (lf 319523) (lf 1144016568389681180) (lf 319523) (lf 319523)) (node (lf 13490512007) (lf 1062937482385784844) (lf 13490512007) (lf 13490512007)) (lf 15906709733) (lf 3408225)))) (node (node (node (node (lf 1597579) (lf 3473785) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 102265185058846) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 8560226075896518934540) (lf 110514274869385) (lf 110514274869385)) (lf 16577781927)) (node (node (lf 11476885643) (lf 1008895937332641822) (lf 11476885643) (lf 11476885643)) (node (lf 16040583339) (lf 112163071557696) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092566125297806) (lf 6494019616045590200356) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7852433461)) (node (node (lf 82814444134824463330082835) (lf 954873085252239432) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16577405107) (lf 7600977398250670227520) (lf 16577405107) (lf 16577405107)) (node (lf 1630359) (lf 114361960628286) (lf 1630359) (lf 1630359)) (lf 3162371)) (node (node (lf 7969822190145161576596) (lf 8265006119719660945432) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 175926223028280) (lf 1044957720237375526) (lf 175926223028280) (lf 175926223028280)) (lf 1826975) (lf 3309875))) (node (node (node (lf 10000343173) (lf 810731499300347928) (lf 10000343173) (lf 10000343173)) (node (lf 11611234443) (lf 7822230222052832739358) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 93468420816916) (lf 15772262603) (lf 15772262603)) (lf 16040960235)) (node (node (lf 13758472331) (lf 13087752250) (lf 13758472331) (lf 13758472331)) (node (lf 1581233) (lf 123159530176596) (lf 1581233) (lf 1581233)) (node (lf 123709085573325) (lf 129753513033766) (lf 123709085573325) (lf 123709085573325)) (lf 7852597305)) (node (node (lf 46731190509573) (lf 10200776728) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953526425) (lf 9371954907919625748556) (lf 12953526425) (lf 12953526425)) (node (lf 14564368537) (lf 17181802604) (lf 14564368537) (lf 14564368537)) (lf 3244301)) (node (node (lf 10478164980977407000588) (lf 927828389891653660) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1153027620231119008) (lf 14966882372) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 876647) (lf 3547567))) (node (node (node (lf 13355835527) (lf 1144021517937393688) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416781) (lf 7600959365160463040542) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082829) (lf 11409817642) (lf 114912724082829) (lf 114912724082829)) (lf 15906676909)) (node (node (lf 1302671) (lf 1144021519279570988) (lf 1302671) (lf 1302671)) (node (lf 1482805) (lf 7379562419573154644020) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 9003056036550084984874) (lf 1744981) (lf 1744981)) (lf 17114816699)) (node (node (lf 1677910035) (lf 7600770210677578252312) (lf 1677910035) (lf 1677910035)) (node (lf 102816351084699) (lf 1004399483456716814) (lf 102816351084699) (lf 102816351084699)) (lf 2056413) (lf 3391773)) (node (node (lf 10805829785) (lf 900818886352863260) (lf 10805829785) (lf 10805829785)) (node (lf 125908377247941) (lf 76974940848136) (lf 125908377247941) (lf 125908377247941)) (lf 1597603) (lf 3342673))) (node (node (node (lf 13490135177) (lf 116561319460892) (lf 13490135177) (lf 13490135177)) (node (lf 1062944631225090188) (lf 102266661453876) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132620) (lf 15570567272) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7449944113)) (node (node (lf 11879424137) (lf 900822184887795747) (lf 11879424137) (lf 11879424137)) (node (lf 101716973740181) (lf 7822284280641524072506) (lf 101716973740181) (lf 101716973740181)) (node (lf 778263) (lf 101167015591986) (lf 778263) (lf 778263)) (lf 14093884496544902529118)) (node (node (lf 31337759285257) (lf 7379508360984463310872) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115691405471) (lf 116011631378500) (lf 106115691405471) (lf 106115691405471)) (lf 6241820701) (lf 3162407)) (node (node (lf 1368227) (lf 954868679756480540) (lf 1368227) (lf 1368227)) (node (lf 8486430125394151096454) (lf 8707601870102859120652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16443613413) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p28883 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14d4763c62b0d8d39066cb8e409c530ddc0d78e288b4714bc25c85a29d8b03846c14e4187160d9c1b482d71c813b0e30c86309d83025c0124ebf872a075a75ec13703813aae37f86671d553aee15f83bc9d7317f410b4eb7833e068c01f8e0e9ac3167c6b04e0f8b3e0e0c707805b03b5383e2cf83831ca6383c0d880249ac30dfc6b04eb581c6360a71dc57b1c753ace33282ae9ccb1ecc3dd882d0ffe1da43fe8e65039937ce26b8df28ee338ec0b08801039a1efc3b84eb187160c9a757cc6d190a0bbc62c4ead8b0a13342d94eab81ce29da754c5710de93a9e2bd85331c760614752c7f91d4720743ab4ea18b0e3a7e36c86f49d3b1ecc3dd882d0ffe1da43fe81cd0a9a169a70dce1b0399385e70b882a9d37167c74cc3911ac138461c88e109d2f16741c481d70ae21c3272ace550ed13a5636e86db0bc13a4e022815300360322748c4db0db61a5a744c4d71d113a3e0da81771d1b037c0ee4e8b87de148a744c58909e13a1e26b84f09d0b0f5c2764e8388721202740c0a5038539fe0658e7d838602940884e7b89ae13b273cc7ff0ff937fe31f8dfe9cef06b40e04e75830a39ce0e08e719c421d52709c1a902c2384c0e64d719ae20612737c1611c6139b63b4882d1cd71ecc1d04e698c26399e2fb86309ccb13e42d34e63872e29f2730c66b0cde178272fc3970e19397614d83629cb704e43f2c4d30fc9396616583629ae7032c6b9848f034e140c0e54e5785960d9a727c5951c9d395641687f49c5316547144e538b3e0e0c728c17703ad393e2d387f5105a38a63b4882b1c511d963ff8765038138ae29684d31c5539361cf8e4b8ffa1ffc3dd4e498fea391e416882a9c8b0b2c1934e3f871a167c71f4e43845a390612485e09c7f05dc6b04e3d845a0cb271dc5330b4d38e6380882b105a38de3d9839e9c6b0fcc21a4e339b1e13a2718c59706e206bc0e64e2f88321f363f188290f9938b6269852709d2363c6ae4e2b89d206143f188290ea938a60e685050e011f9627487e5103a1d840e04e278c261c2a712c16f033d1dbe3ff876e9c47361c0e04e2190521d7a70fc6c51c3b1ff43ff88209c370e7c70cc7691c2f20b43d94e1582de1aec1934e1383821da4416875c9c2305ac6b04daf8b3236ba707c1b303ad082e01d820a9c1b16241eb84ee8eff0cdc29c81868c4301ac3bf88250e61187e310861f0a45382e36f8e098d761c32703c5d50bb2049c16e4e05808a0322701c2410bc1380641087598ffe1d626ffc5f70cc537f6322809504da092a6d8c2b91b621dd26fdc09f0ae537e62fb8df78c3218ba183c203060d1e2e31d8df4844b01640fa878b044a16ec2df82091bde37d23c5c1f50efe1e0441288270ee61e2c10485bd1be90c1e09283071b6d37d604482369be7160c2784df18ae6025c23180c89bdf36f43b947c98fe61f226f6cdcb0ee537ae0648de988ca11dc2b94de7824a379602281528cab18e432a4de387ee00926f0c0870171377e1e284e307a5377604280b09bb7185c3174dd98a7a148a6ebc5f70c5d192602686489bab06e40db80249ba70df41b1473d904e1cf26e8c78d0e4e36b26e7c71f001137360db836690271dfc41287c18f260ae2391c72300110fb61e3847507d90f561e285f109c60f523cdc53d09e111c623884610ae51d6e412879a8e5f1cbc3ad46fb8ada11fa379c6f30abe1bea390c3c707d91a861e283d50d421f1c4038812858f1a4c0fd87c10e421e6c16347898f1220943e04db1904e1e52402c1fd1b611cae39588049b9720943bf4dc983fa013c304821a8f07184c31747278e4e1e0a24cc3c900be126430d83fe8c8719043218572845f1784012822f0bc2009435e81790655371e3c08dc5904e1e2a6e1cdbd0e7537061e3804f0c120fa2384c7090e3936fe1e3804f0c120faa111c1f7044536f641287889b77191433144838a220caa23ec4830aba11f23a0c7f30e8136e639f87c5902a1f126dbc69505b908a60fb82289b6b07f4027860904311dde40a87769b67193c050824a9b63181c34a82dd001e08726d7c5830a7616ca6d6c1f900b208926d5c82d0ed136a62fd862c9b4f18043784da58d2a0c143574d4d896a18ac6a6422780aa089a6d1c5fd0c59368640d881d0f6d367e3158a228fa3203c3e84d9d8b32150426785b29b3718ac4ad46358c5628e2319c6350b8618ca6bec599097e10f424e4d1d8b3635f2675c427083a148a674cce90d121a1c68e4ce999d21a0c6754d998c8e19d26cbc6e30dc217826cacd6b03ba10de0d98024844f183c1134431886e14342184649878e13ac30283ec8c8f192432385729b2715140d04d918a8a068a6c7c7f71b1b20a43f14d8b8fca20743b04d898af606fc2d28d878ebe20a43fb47dd906a1224396c72d0fb9361628284ff0e01360e2cd83f3087a12f424e4d818db235fe11e83689afb0fcc2504d7b87e61664261849c9af31b7c3874d778b3213242c285b09aeb1b6437c4d738b3a1aec36f871305420da26b8c769105a1d4a6b7c597035e1b440e78d6d8e021dbc3ff883486cb193c2b941a5834a14440cd436386ca15c41b14d6b82e206c40ee4d698bf218b26b3c333073d359632b865d0bc1358e32c865f0bc135860da81d69abf19f433c8d349abb164429385770b4d025e04980970ae5356e2ec85c5009608726acc1f50415) (ReplayFast.packedGroup 6 0x1d2e538833305be13c408b838b0e9634241ba81e714351d2e278811703da0d0a278c4f10e9638a2457c36305360c8a455c151029200923cec59f02ee06d40ee474b94f613c42988591138a15ec2d387f5105a045c3a58a6f1c2e079450d4757835a3af23a5ca7b09e214c42c889c50af6169c3fa882d10561d2c3b486b3073a22b445588b1115e0d141bd86d91cc6259c3ab8a6d06760b2c1b183670646091c0d385670ade06dc0da822b05360a641418a1b004a058401381cb1a42128c53b8667019a033c37f85510d9a1e7440a8797057233d23cec7250f3a0024162812d023d348628f851d064d1d5e53d85310b2215ec2d387f9103a1d5c19a8137030a05846908a1a9d1f162c37c4e6389e207ac08b4d2189e2079408b4d1f887a15ca539c147004913c64e284f114de29c453d857b0b223b443fb88290ebe39dc09587fd0ffe1eec77886bb0b3a398c45686d30e2619cc3358a77096229cc1b88a1b02ee347c4b38337026e04e406f83a514da29e40ee82b509ae162c35581b309e6092c6da82a9062e0c6c18a4d1f94e213c45378a7b1cc63bc42c88ed10ffa1ffc3dd857b0fee20a43af8e7702561aec2ce86d30e2619cc53b84b114e60dc450d81df022d29ce08b839f1a3e0cbc19b8967021605bc6c98a730c6618ac69044f19de21aec2ce8e630dbe1c4c45888ad022e3bd45368a7b0b22271476887f710521d7c2bd866b0cde13c474781f289e3045c45688b103be286c0d481c10256050453c84d70b1614fc27886a70d461782778ca7b14e2164453e86b31dee29bc36883731de1387e2988d5d0d3e387a77bca7d14e2398c36c8ef706ea286c77cc59f1d1d3bde53d859114e2271476887fd0ffe1eec7318117115a22c46b38a6d1deb0b2c1b381b7037206d40f98ef382de0cf419183270a1e3b9c11581a102960092731ce6306de29ec2c886b3071629bc3688ef18e0220ac41687f51da2271276cc769105607342ab87009d7f061470086c49d5705042bf869f0fc90efe3338c82822f0efc08b8e998e36321a73aca6d059635b61b1832585060c8e191852106490efe1df89c48fc735b40e643bf822e29ec29885910af6169c3fa882d0fc629bc1df8a1b1c2e38a653e83858d760e147144e5382de14fc0cf4e298b3a1c5c76c4e178da238a21dfc1171ca615c42cf838302ee076c0d685310b2215ec2d387f710521d7c3fa882d1056385c1df89671dae07021dfc11707060cfc1df4e178b221c5c53e86b30da23aaa53ac55f0ac20d9a3f1ce3f1436045c1bd8a7b0fc6259c0b08a751c2e04dc6448a6d0a1e144419d8e449c2f045c2c88e3f143605841bd8ea7065e1f72644c12b027204dc53c8a6d09ae1aac2784a758db216442b0858b06ce29e4165813914da0cd475347e3822e0dec19f87dd857e0eea38fc62b0d1d066e1c78e0a82671acc1b98e38822f29c438f8967022e27140998a1b09fe29e429d819a8aeb073470c83a289ff05840d483370a7215fc09c8e748337165c2cc85750fb904ce08b859902ee3a645378a710e3e259c19b8539138a066c29d8a790afe04e473b875f10521d54417818509fe04ca38fc71f1436165c08b85990aea150c3eec5b314e23b3c53e83750d6612946ce84cd098e29cc53a8a7707e210ec33387dd0e091c7e08b85990a8605bc74c819a8827385c1d0419b94e229bc08b85750b32367453986330c563b3c53e8373072a322208bc9c50aea29c453d85910a623b443fa87f9105a20743b4882b0eae045c4b383370266286c0b081851c6204ac09c813714de29e453682cb09ae1aac18a8db509e504ce2cf81771d321f8c5374117938a29ec75f8a1b035205bc2c88a711da21fe440e87cf0ffa1ffc3dd87f710521d7c3fa882d0ed215ec29888ad115622bc77881c1038602940188ef50336067c032807f00f214fc5398a79028204cc5368ef314de0dc471881cf0742140c0b380cb010a0ad400481170e3e129441284130e760f3c05a4ef385960c4c779830e9deb164476887f710521d7c0d4857b038205bc3fe87ff0f7622c4197833d073e29b41b78375028229f453c859d0d761b4c38984d70a7e19cc337819d0a4601fc03983fe9de71aa410c4ef18b223b44777c7f710521d7c2bd8eed8256070275fc9c50b3e05bc74c8a6f0b223b443fa882d10561f8e3f18e7f81be076a3f1c36f073229f435986d10e0115d62c389c514f616445388ed10ff220743ab87fd0ffe1eec3fb88290ebe1fd441687690aea1f8c4b383371d7e1dfc03283a5073e0ad41b78e51143606a473f81ca9ca315842ad8e509d7f05740b08ebf14351f8e4e287e314f531c61c78e448fc71644768816f1d7e286c0d487f9103a1f3c3fb88290fc614c42ba88b10b1a162c53a8a7909a63bb4095814114da0cf40cf81a50a8a019403c8a7307ce12cc1e78c7108321afc2724eed8b22388c7684eeb80fe364275fc5610ab63afa774cd8d10313b9e03c807300493b96199869f0d893ade19f8eb68f5720a43d54ee38cd63b7a719c4d30aee357434f8e329dc3391c40b47eb905a1fac2834edf8d6a1ae42f04edd8a7e13c263ac6330c5631d23dec7bf0f793b6e41987db901e1f6a76cc6d30e193b5e09b813914da29e476ac6ab0b161bd2769c13903093b46298857b0b4d3b3638d8ecc9d9f1c54766c5870b693b2e0a784f09d93)) (q (ReplayFast.packedGroup 6 0x17ec1f24e1380121cfa097c02b025e383e0358df58e461cca6e7c03f008613ba6cac17900ba148a6c4c5830b6135ce0b980249adf0e2c6b9482d8b263a0a414c53f1e6513b626b84ec904f0cc478447e58afe1f92412c1771c1d20762c88ea69037164474e48158b2e384a407c57f1cb51a862c88e648be317c435048078b3e3652401c5911b111fce0d78f108fe315dc71647ef86ee35ba105c5f504151fb62c88ed08f7f07dc6fa41cf8b2e073a110c1f7044116ae2c885aa859307ec16442c583f60b1211bc1f9046d08ce0fc8232847307e411c423583f208d211dc1f904750f461e283d087a70f141e9420983ea0822245c593091513a626984e889cb134c27245a98b2216a2380c5950e01072e2cb81ca8e07165438146ff8b2a1bfa247c593091d12262c98488891b164c246420d83ea0832103c1f5040d1e963df87a480132054004474f902a1d3a39ac8150e691c8e41387228f87209c3e14775904e1dd23eac80f0fa9141e40e85068fbf207440d472590521c9208fc829023d1e8641487a08ab320b42ac47a9905a1ea23d8c7b10fbd1f2e3d887ca8e8f1fcc3a347378fe61cda3d3c8070f4d1d4640387508e9b20946e74743904a1d0a2e0c8030b8115663f785588e4b1fc42ac45078fda141a08fc74d023d002639280089e831acc53cc6d1035e29e279fc60f0451168e2c885a2839b165c0e645a58b221692798c01b05b9385e29e85891c2d1c162ca87049a2f162c68b4e278b3a389a756c5991d593b3e2ce8ece9d9b166476643d580720f523c5c1f90f1536963038da49b6f080c6db4805860a20126bcc59d1af108760fe821c843707f410d43e5878e0f921f5c3c707d51a5e26d869682531374094421783fa085a10cc1fd043108560fe82148b6f16642db45b58b3216d22d9c5990b6516c62cc85b089e7135c27944ef89ae13ba223c3cb088d0f9e1e383e687d30f1c1f4449d8b3612722dcc5990b710ffe1e483fe84970804125449f8b36127a24dc59b093512862cd84a08947166c25147138b3a1c4a385c59d0e151c3e2ce870e85bb080c16e41db8b3e076a0eac59f03a9075e2cf81d683b3167c0ec470d8b3a1c32388c59d0e213a462a08f308f3b0e343ce46b58d6a3a426fec2011bf936ce1008db29aef15046bb4d6b8b3e35aa79ec169033935f60718d7c83bb167c0ee4f3b87ea148a79cc6eb08f9345e26b86a71a2d389e35c8e269e6f166c1f985229e6b0bc41798caa9e67067c0d181471dcd3cc62cc8585099216ca797c1a903813cb63e684109c77164471d40d581aa03640124ddb886210bc2fc8dda8b4f16442d34f2b8b0a12fc23c4f2985960c3a793c59702c20732792c57f027239da791c4ad1e013c8625c868e9d7307f475c46d78dae1b542f04f1f8ac215c437c47cf903a1f3a752cea503013c764008e770ecf1efc3b34e8d8b3e158474641338b2a1b440994f1b8d8e205c415c82d0b2a20ac3804e4f8af61b440d683771c9e3c6627c8f1789ee1f8a78ac10508f13c4e35d859d0cca0e5c3894e838d1612243288e829cbf1b4c2ce86bb1cbd3c4629886d106ee393a73fc16b03be167c1cc8e7e9e1b167c7864f0f8da63822536c53f14d938262cf83991c113c361cd81d69e17030c01244e789a6139a276c4ed1c2e0f6c3314f09826e38a41d24f07826e15fc34f8e2a8aeb165c2ba47698b2e0e8c3d987b7105a20743b4881b039a14143634f059c421ed2781c3cf1a953c061f884169dff07b46ce4efd83fa0c4277dc04b02a93b2e1888ecb06251f960a087e48e5300243f987289c170e3c7054ef98af606a43b8c5970ee13bce165838b031206dc0dc8ef294db1aac5364ef782c2061276ec4d70b163b7277ac38f0311066e2ce819a9de30e2c0c44ed98d821a6437c4ed789a604ac274475f8fee20a43af81c29da73bb40ce4ecb8096086275fc16f0a453a1603f85451ceb05bc0ce4e638a3e067267ac81b103a33d2725c63319311f5e41687d683131b6472b4181831213e40c04e118b32078c7084e398aae152c0e04e29830a386e75187b69c33134c29581410d3e15fc2744e1789ae3a12706c4d71c1938562c88ed11c96359a406c80f1019382e165874a9a2f0f6c2764cf58f6e0e923cdc4d70b161aac3cd4c89871a3be253ec1a7038129c62cf8e8c94df14b47694a6d89ae162c76547ff85320caa3fec7fd0ffe1eec1d24a1b827207024b3c5971c351d2e19e8e14822f1d2c53e838514da29bc5388c8912ce0cdc08b8a1b09e30dc40b0839f1c3238c208bc4f103ce045a644c4f103da045a536c74b14fa13c44e2c599071e1c54705474b89e2045c359874b03de07a44e28967143605840d48a6d14de29ee3688a7986ee1f8e2ca87e294db1d2c1bd84f1022e27140f48a1b03de259c0b086b30e36161c36c86f51dae1a64456832f066a39d41de48ad8a723afa3a5ca710e9629bc2ca86d109e2045c099833703da259a3a5c9c514e21d2c4568a6c94ef3ba436248b18b2a38e2456c2cb0d66165427881170b0e1b641c58367036a286c1ba8a79115a259c29c833702c2345c76c85ad14ed22b616583230db20d9c0dc81b70ad60d8c2788599115a22c40b78543064e187c35b82490456178401286a902960c4a53cc4f10b0e1acc2ca832f067a259c29c84ff02c229e476c853b14ef20b464487530309) (ReplayFast.packedGroup 6 0x12bc4964f5d8a4e3d72855c34719b542a625f85b0a14f307412a8cdaa14b18ac69c41ef83de3b32851c607042d405680a862ea14309846504da7808e08526c3c58b0d4e369c73d47a39c4206f23b2cd870ead0bde34c82f70eca1e8a84fc603042d42760228158a137160405781c4a133413c6ac41c78b0614ec2da41bd837a15340e350978a62169a84ac5790b490e261c49078a12715e425b85a4a1231a6470b508f809613ca7a5c04b009e13ba763c53109723d2c763508d8a720612845c553091142263ef8ec8a10f14ec2c190839cf6420c74350859d0e39ec0929083809a054a770c55f0ac20da26b5c62b18fd11163628ee10dfd0fee369857282eb35ac0ba81dd100e15bc1fd849c82eb147c0ba849d088a0092840c4a1093e147c2b781dc9c1b14f4706507f8a7a10d283ec045009213ba83dc62b1aad41e683680d5086f41b40ed81d902ea10da388cedf0e2140d606b8ee381b6009274ac04720691c3e74a870d8e1a3b8c38750778a66169a82ec1e520b941d62b68478a0e706d40ec50718a22147c21940dd87f6037424e5033875240ca837cc6b18620b9c62c506d836205c40eb4f718aee3dc2336c66d07a13d6e0d88f5aa0d708f413e50698b1a419e33086f6a0cb10ec2464f9b8a563e6a755c52b1d55418e11e8362a0c31b641b34f698cce1c127aac1751ed1396e25a843b07e2396a22ac4b508763d5422a50538b0a414a82fc4c70b6d3a5e38c8e96a0bb0e1c7d7c0df03b53a5e7d785b50a1e144474b4faf8ac2157c1c48faf07121c3282dc38703b516e62a084cf0b7141663158aeca0af18ac64c50558fbe1b1a829c4cd0b6d413e3bb873ea09b4134828904f19894146127825b1805413e12a8c06a09b3294823d0471941412e127825d19a9412612b8cf2a08f09445fe50458096410e303821ca07b14c481e4d7182c235c47935041809a1c8281fc54b0b4d40f62958539136140ee2be84e8a073185c30a85229c5f12d47174f6f8afa11647b784e8a02b17e480a50379a86341c1748cbaa05740ac64250358c0609d410e50338756321a818c3cf09cd40be3628e1d0b4940b629c87df1d461b1c2828184a05731ac1748c58a0530df46bf5027847a09da122c2450bc140966e287949e5f15ec79750118af640443f6500da01a10b2811c137103940860d681c29b1f0dec1658a7494f71acc0b081a914f5056e6c78e1882af056c0078156a03f1fa43d282f6a03b3e642f0501b8272207280cc57f202235726b6c37b067635b280bc137066a2072721c6a91c8540562fb86f29c4704e42bf8e229b0f361c71d5013827215fc71d90118fee38847974e239c4638ea807c3351c3d40360218720a0170f2c2b9500986fa0ef2803c5770b49401611580249c8b1444287837b1c89400e0da81889df70b2c0c483130622048c77d50018c063ffe023821c9ffb1acc3624d6d859635b41de4ffb9b720f427fcc6730e253fde12483689f6706bc7d9477d87020ef2336c7cb0ef919a633686690bc13fd630083e89fe718ac29a86b30b2a10ec1f8866709121f643ed8fe71066154437f4ff1835207327f7c3ff0a453fb60a08c509fd713947f4cee90d813e5e3ec88311f2d3f9e3ef87cf0a0e1b1c20b815d1fb70cbc7ed4fc19f82072a7f2cf2f1fc7361c2d34fe1904239e42d34fdf8fbe1b127eec6df0e253f6e03281a29fb305bc0d14fd787e6126a290c521033d3f562b7847e9fa70fc47884fd18aee149c25983cf1ed53dc67b884e89f9f0fac300847e9f9b3eac37c4fcb871e1c4a7e4c2d70d2d3f1e30487209f8b14840d14fc38fb61fea7e0c50309153efe2548f109f7b18fc3314fbb879a1a6473d4f0f8e2a3c3a7dcc56d0df13ede3ed88330e0938be1e7857d1c5e139a53bca7709d13ed633286fe9f670ddc7934fb180920fa276dc4891db61bfa7d7c52103ad3eb60bb86bb07320c9a7d5c56d09013ea605284808fab1aec1cc87128ec71f543b14f9d8d663e727d3c01702a53e9636b85729daf1a6476b4fa38a6604ec7b64fa1866a06147cfc5050d893e7633386fe9f37386434f8a769f331adc16786969f2f12247cac5530dfd3e4e2ab87009f23091c1b44e5f8e2a397a6c4c53b1b113e3e35986fe9f1b006c0a947cd8f9a13927b1c1731ec53e2e27186c09f131b447c3c6b30e013e161e6847c892f191c24b84469f070fcc24e4f818da61c727bfc44108f53df621f8572812302440644d7382f235ca79cce1707ae3ce27bdc0e302313de60b081a903953dde6c784e49eeb15ec2d381a90fea36ac0e54f739c92169a7b8cd8d0fee169a22ac3cf09ce11547b7c7d50fcd3db62bb869f1eb93dae2738d8d0fee1692796c57d079e3cb4273472d89121a2c39688109ed305c40124f678c5632427b2c507080a139a7b1c2cd02513d8630283e89ebf17ac6ac4f5d8b4a363c2744f5b82e204a27acc4f31b820c5a2e0c7290b813d3e38a8f4e9eaf17ec1f44f558cee12227a9c09501913d267a486c09e8b1f7c7a28f47079a1a642794f51809e182410e4f4f8d763d36369870c9e9738742d54f498a0210427a3c62b0d913d163e787df0c56104428086c69e8714e42d54f338da61c2a788c43b09113c2616583229da339ec743815107d13a9e02683e89c27384c05a4e9d887a1272741c45d0ae5399624485550381396e33384889c5b))) (q (q (ReplayFast.packedGroup 6 0x167428589d513ae1fcc2bc8577139e274c3558e88800f098c1358007176a19ec5e347798ace3d8c0fe8003014a158c2cc851b0b3e142c4448b7d03e60cf40d080f11dce08fc05142a38b3e000c052820f0b1e07f42b385630a32166428d830906060ca41518297045a08ac14580a304fa1de444487948ef314642b28303061a1a5c10781fd0b3a16642cf877911ba1e56012814516991de62cc877911ae358a3bcce4f10ca358a3a8c5770fe5163e1f589c90b3a2a6c2cd8a950b3e287c2cc8a991df206a44b58a6d152e35743fa8dab1c8e07342828f6887d716742cf8bd10b3a167c1f58a2108b30ddc55343eb8b3a167c1b8837314590a8e28c851b05460ca21e9c727044503a62ce851b0a1625e446e8ee70341023e02a90f8806f022411b4003a1fe2af412682df17b60ad40018037005a081c3b98dcb011e03a41408b5921fa0f4c5ab40e9957a43fc5ed8003006e0b7c126802d040e1dcc6e587750f2a023c13680e88693015411442258b3a166438e40e98b3a166415c839d06921c745ee408f856a07d413c827701d22f24112863f21fa166c2ce86750c16023c1138689173a04145bb4225a1fa01942cd85170b32142c06280eb01de10d45c0820996622ccc55d40e984122f2201bc00317b60ad487f8abd05be00dc13c8277049a2f2407490fd178503a65a38209020203a43448bab16c608945ce42098c7e166c2ce861d0ce900de00190ff049a0b7c01b826d16b243f45ab85eb04121dcc6e583d387a60a6c5a843d38c1e08a402c82a1169d00de001803717b50d262cd859d0c960a6c33a82a10c16184c047868516ce440c5d0408f973e440c5b240378b3616745e38bc90d0a192c33a86131785001e5e4829f1779000e87f8bdb16aa000c1368007006d02365cd8297177900de01b867b169500de0808036800f09b400380378d0219ec5e9400785be093401682070ef61cdc1368007080203bc035867b00a62d9a003c0c5011d000e16f90ff17b62d541f582b5157a093413c80070ee61dec6e58dbd0f921cdc0018bbf0bea00ec01b808d0692102c5e0846f011d0d261e88449011e01ac3408005175608d631d8236811f166c2cc84d0811b019428b850b080210bc08280ef00d6014c5ae4037849a2efc01d85f50ca200dc12680c50b36166434084d117562d243c580e916c500de5df840107a60f44269857d0b1e2e9c31d878b046a08dc002808f011a43e434084590fa615641a48bbd16c20a8c5cd4003800e012423a860107d22db433f8002800f0b7c10380370411000e300804908ea0fa45b8863b07da0b7c2cc859f0ee61de46de8751046e000c0038b43029e0ae41ce868103e62e1468d842316912db616f867f16e218ec0168b6d1bde081a5b6c2df005a081c3bd87370cfe2db45b8cbad08461a045d54b6d880208dc5a2c00500d5001e024847507da0fa426f8007168a10a45d640078b32167c11b8007028605ec15c839d169b07cc5be40378be617ac2fa85e3004e00b401b8bbf08ea0fa45a1864917b2346c5a64b43968610a45b843eb83ea09343cb87930eee36f410582070412000c01680370bc616f42f585f30bde0fac136823717522db45d7847509d641021f5c3eb17a92d7e3b98dcb053a0a5c14f8b5f17322ee4883c05921f1441602c822097b70af45da4bd1951e287c5b9c37515350fae5a58b7317b62f4427583eaa207016411451019b96088287fcabd172543f6309859b0b3a18fc33a50fb867a068a87cc61104513cfe02c8f3e957b2af41348b54a1ef0cec1954abd957a2d525e5c1a90af606fa5b7c1a103e52af61378bb516fa166c5b78bcb21f22af435987ef21c6041406280eb15262d8c2548a94957b166c2ce8abd020a031407590f7156d43e62cd859f144e041406280eb144a43de2548b6297972dbc2ce859915861acc2cf85991456167456185670aca1fbc5e550f58a6216aa803c527200d2f2e5e58a98a1c7159c2b28bcb85960daa5b7cb7d01fa2df45d38b6f04ea0e74044824d204a18e45e34b6f84ea084410785990b3e156c2858105018a07cc87a830b06123a1c3908bc7168e2f045e58bbf16de014c22690e2a1eb145c28d850b0342053c820842f178e2d1c5e08bbf0816113455450f38112409681282b8a1e300cc10345b58a8616d2877c2ed197143b601a83d11b7202ca875c24f21d300b46ac50e780663562872c4251b8140968128236a1c700ac20583d521c301ac3e58738a1bf021c11b50dd8a8607b475650db857e07ac1dd4b31896e2cc2599c4ab095e2cca598c4b109722cc286cc3df08f13e962c68fa487d710a42fd804307d5026609180990049435e29785aaa1ab13d428185a51caa0732869c53f00f205340ce50d18af639342d350cf980e32941308cf29a37010c2fd842907d1339e68d8ce70d0a3462866c6450c0609ac3314c9b8c562aba634cc9b18d21a1464b50cb84d2011c06450c98c5621d2863c26b213d11163598444a18b180430286f2a18718ac54150c199f232ec12d8c1ca17f334c659824f19e142f66598c1504b633c285dc03f0101429e8538cbaa17332c412a8c12a14342e48508c0304ae2ff2850c259214142e660b8cb504aa335285bc6030de542d6006801b02a942ce00f8013019142c63158924a15f06ec2b950ad8c060862496c92d097212dc48e492d924a) (ReplayFast.packedGroup 6 0x120a7c4c3771f11448e1c083baa24314c42d387f90fbe3a8c7d04f7789660f3c7bb85a4a23f0d8c18d82aaa23b15cc3238673088d3d66743853d1eb1446e34f84e8a2331be4276c53d09d941de2bc9076a22f373c0ce511586660cdc4bf511382c229e2888c62b1fcd443e2a084c31c6944367308712a2170adc08b482b86ea20ac87fcdab1c8e43fa884c37512ce155c4584e37a1ee3202415c3371c6d15d63598375074615d43d98557105543fe1ba90fd9f0e155c79350fb98c633e42d78ceea1ef34fc2d78d2ea1df36ac72381cf0aae3e1a871c38b1e113d3638a8f4c9a4710ec1f88f6c9a07348c66a83471a05432e12585c5043942e6329868ca15b15e42d150a98b3a135c2c586d3012d413e05e80c100493cf629f81471e7941266eb85f716910a2e147828b0e25411e06d822b17450a161428283065504a60b481288a43143c290504582da018a820d09f042e181c3785025840607fc1944e6399da33dc2718c40976f14347314ba387ee018a43fc37506e628d243ec07f176e2e8a3e6c87d10fe0092038c62b139901be3e68410800301bc0008070a01f05bc87d46c38d8613dc3645005872241ca801c0e31f0713147c14f6d8d661b443338eda9ed705dc1ca81da8943038c33984a09ebb131c2d9850d0a2212742b781d49e8f174c0ff82010bb219d41554ce98c5625ba673cce919cd38be2948e2e9e5b14c47b64f2b8a523cb2786c52f1e8d2dc63228b709d7f094486f4b3389622cca74bc5f90f053a262bb8f5c9caf0bc48774e55849e412226ad051208d047e26a811e9c8b184c6eb4def8b0a42a26ecc0952195358602082149a2f0cec722438d82ee3c32105c38d200507d60fa820a98e3149c2bb8f6a978f05ac5e3434d8a760d320f7c54303dd2f760f48e9697b70c348224bd98a7a345a5eac6d106e63e1a5e9c6d91da92f4616986b4973f050480c47ad869e1eb43d5876f105e2e7a5e4ce6d039d1a462d184b90ff620343484bc783c235825e1c4d71bb1125e25683f1091102762b9809d092d107e35d8c7080bb017420f83fe978306d42cf86d90b1a15ca5dfc71b038d2ef615f811a97570f1c1e485d10b9214f45d54bb986fa0eea5dbc5d10b9218ba5dac3c707963caa5d8c53b0b0639ea5d7c3cb0792131c071849c975b0f1c1e485d10b9215042678bab8c5e10b25d4c5710ded2e9e315884e97470f1c1e4854508652e8685c8cd08efb0aec3be4b9f835e2e761bb8b9b8e022e6628281cc972b0b041e14b9384320c5a1adc35b0ae52e3e28c83c0971b1b6437b4b878b3a13641e48b818d763afa5bcc6d90ae52dde1e383c900fe1514217475f8aee1d7c8034b7582ee0caa5b8c2670cc52db64958927079e24da55ec3372119203e359900e88ab0fc42c08537079e04e42738f2d0fc21f5c22a434d8b0613ba1a5c34d0aae0d2a3b8c52d101d156e2a18ece87d70cec1dd40e98b5239540e7408d8a96155c3b840038006045c07483eb16aa2d9c28d8519011a37f228dcbb516da2e9a28cc37d1bf90fb6024860107d90fae0748bb507d62e4c0748003022e0fac5aa824f16ce2e9c6fe838b01190fae55e80030a320fac10c45198c06181c2ad43eb8096010428d8b7c81d303a45b183ad16f903a65de80e906de02341f540e98a3203a41418b7907722ec2074c36f01d1146628c85670aca0dbc118836907d5089e181836683ef07dc1134b6f8402092c2eb802496db093c5c94b69802203225b3cbc7176a09745c94b65873a2d8e1128bce96c3089437b4b5f808e42b25aec5fd16b7011c10c4b5986ea0dc44ca478d976209545ad43d387a61e3255ec5990b3e2af25aacb5516af2e4c12d8bb496a317f45a7451b8b32146c2cf850b16dd2d3e0208218969b1cdc3bd4b4b8c622d262e686628ab715942ad86f8968f1d0c0694b438ace15946bf4abd867a2d323e9c23f20091f2638e86f48f2b184402c872704511de63b98dbd0f15158e31c82368a332f3c1dc8b7c81d3146428d90f6811b159c2b28e56800f014c03340038f2a000c052808d0576001c13b8211041e07f42b2856720520e741268bb5177a2e9c19d80870ace158c81286370ef203a23cac08d179e0ec45be477981ae028a003c795011a001c5de83a907562e32003c795011a0aec001824d05be001c3bc8b8f176e2d7c8784779873a0b7c3e987c90ef11f4e5ca8db121e11f261ce829d052e0a7c1d887c88ef30eec5ba829d052e0a7c8788b5d16ee1de45c340078f2a001a3e4cbdd16d22e8c40991068f2b08fc12085650ace023481482bb000602943e4879505011f26046836f0676080428c851b0b3e1f4c44487c88fa71f4c046836f0676080428c859d0a360ddc46e87c88fa702341b785650ace40a419d82010a32146c45f87c9864e0cac167822d1ac51e56100808d041e084419d80e986de146428d859f0f2a1f2444480e88f930dbc28c859d0a360ddc46e80e88f2b0dbc28c851b117e03a619382cd059e08ba046c5670aca02341b78d7f07d5023615e80e90006029412682df04ee2ef414f829d17922e4c5b0808d21e21de66f691068b1f413c05840e981d2438c11e80e885471d0405840e987d62ef400180a5041e163c1f581fd0ace158c2cc851b0b3e142c1518f630ef2001c3ca8b7d03e605ec19e81a100e603c4051802501d2393c46b47958b32)) (q (ReplayFast.packedGroup 6 0x4b64d283e9222a178c36c816110e606a43f69023103a1fd43fc88eb11da04b409a8dab1d46072c0c391590ce6014c57480cd1c1d21ce4d283e9222a178c36c86bb071e1c4c43985ab096219cc50348738d761b641c787130cca05842cb87f50ff220046d587d71d461ef40c380650ce6281c258887307ba276415e80c51ade0442439c4d118e5178e0b0920923aa408c56b43e9934a0fa43198ce918fd0fa60b08337237e178c36c83e92036283416586bb071e0d8c38991c9051218cc03891c687d3178c8df833702c221cc0d487ed1df220743fa87f906de04ac6d58ea30396061c065806507d21c745e98b3887d31b641f482cb22b20d8c8e48633233e442c1448c6487d31b64355858b09e635d474386010a1e1c4c1f4846708ea044a1f4c3c717a247041f448738db2282443a8873141a1aac2c58d7517a223fc6b2865d0d720e3c88648ff8b161aac50290770ff23a8c77b812b09e6370490345e3866e05842f18d5d20361fd46d58e3113d9178e19b84f1237e0cdc0b082df160e27b4482890311fe240458586ab0b1606a43f6881d0da61fd43fc812b025a04d46d58ea309e6072c0c38f9922b2014c3398e6123de2c142f183df0c1203342688c5b0e521dec106513382c244ca4d2c5310a722692905c33712dd482627889eca40f0b2c18a4feb825602945e54ed38af606a403f8ed2880714ac26986c11fd6205c41087eb1cf2100c2d25205888247a2901d1f709e548067108f2ea3ff035c08c51fd8d760e3c7ee832d05360db28fdc247056547e630085ff1cf547de0958f2e9ecb43f479387530fc21db47b28182a3eb01140aa51f3857a045a8f8ce711ded39761c782cb1fba39741964e9d89823a728f7c4b909622c1259ac4b909622cd28f6c7df0d8147ae1f0847aa3d3132c1eb847aa06312d481851e787423c140e151e5805a08328f1c3750827104c5ea51e1a07e3e1a8efc0d702213f3e7e7847aa3bb3c148ec51db899a36ba8ecc581015e070a8ebc2c3069d47561b890d08f5b06bc3d65191a3220e7a8e9c7df0d323e7a899c1cb030e032c89946ad8d5a47461ef84f2a39f10f4260847ea39b04ac81651cb8256389619e8e24a3930e4c8314e4b8c56392a8e3d10b18c947161c5906287bb0adc1d2405187ba373c83e8f4b00a139b673681cc9fa7129c7e951c3866e25c23b1ce6122b1115e21d876308ad3bd61658ef506c608046ea51c1802239828dfc53106ea1acc0b090ff011a46ae3fa91ab0fc5457e0e181cb074a02948af4c77868631da8dec0c508f946ee1eb853d1bc601d421751b98c562aa28dbc0c5023546d60959010a36712fc2d951b1899e36ba8d7c5430b6531ce1a18c72a35b0f7c5d851ab8a9a169a817c531205d3e7e27c8f9ea32346444b344918b3a1aec0b78fdd0922148a8d4c67322b141562829054a3231edc27c9190a34f18ac29a87df0d92140476451a5872e31e23f3c4b50fcd1f96295869f03521f928d1c3711acd46867f98b26a33f18ac556519d8c562a723f3c57d079e18ac3f3519b82da0fda8ccc50303993cee35e8f3aa32f373c0d051958d7646361c78fdc87cb18041f247e78a6a1f9a8afc0cb2319443e35486a50bc1139629a857d079e139435f8410a01b0ccc0d783710c0a13e44b3460586e206bc1998d6712ce46443db44c387e6130c2a0900d085a18148c586f89fd714ac7f54fdf8d6606bc1bb86d122be3e1c41788310f561f7c36082e5069d3d261998132991b32344ce4a798d662f5453c883109f23f7a40ccdc1221e0fa23f3c4e50fce36343e888191e91464e3278446a3231f7c7cf518f879a1042646c3cf1919463615a81109be714ec6f94de38792378a203c4070a0d443e3008278a06315f431590311e56363428088191d91403626183f30a824034887518b8c0217dc2164fbb8e7a1cca364c7df0f9e1b247dd8410a2b31aec1cb87129c5b0cdc29c86b306ea4562646cc8d1c5a324227dc4fb0e49462635d870aa30f1c943b55185898e03728c1c4c71b5d3cce35d8f32a303093c65d462183ee0154310517f8df23e646b1517d8d521a94730517b8d4e3a1a87ecdab1c8e43f28bcc4c51a3944068808730901740b440551779e822cba8bac4fb1e2145ce31583f10ca61cb28b8d17116020dd458a517186e20ddc597516f808e44ba8b6c33709e1267e1998335133d45ae6558cff05ce31128b4c5c90ba218b28b3d0390c5945962e585d30c5d29de2958a76a2c705bc195516186560c8c35b82dc9f8f013c7e350c5a18a0f928afc6b30da20ddc78d50159c4e40528aec30922b7012c10d51598d8a205c6d58e471f263c9a8abc42b0c6545560259130a2a7049416e51518d7a1adc6b145d98b961764331514f8a7637cc7b0834ca29b35cc291514b8db20dac1b3851907561bda1fbc3f717854526322824aa28f07f41008276845f080c16a822e9eb31aac7ac4f5788463d5a8a2c12506cd450e15d9122a283143c2888326915b0584456513f82c20cd435988aca27b181c1378b5aa25b44b44bb513b84560caa89cc50b0ae544de2ff860109e544d615d83ba966f14ac29a8b36a267019408c51318c060872121c24306d144be303821aa25b0cd4545512b847a0aba894c3811a4d449e3599112a24b166c1f98bc2855708f41554f778a6215e434f8f76841f083c14044838a1e) (ReplayFast.packedGroup 6 0x39e48f0449580ae018403980790c0a382c24c816f0d760e3c2488fdd0b3a1b6426b858b0a7e2e1c2918dd50c360ffc24a857280c301843a886690ffa2a0c70a87e506ea2ce23feca0913be283419986b31c3d19a602b816f0a7e19a40ce475180ae05bc302900f067a0b2c2878eb080c3181402b8e0b00c21262334c12b2022273224cc9cd15061f94556448b88a61a2a030c16f071e1aec24885310a7e3cf4869848b170e068c19780608923080c0ff832c80c30e3c35d8fdd09ae1674291849900c2044c08884a5056a1ff42d54061871e1aec7ee84d70b3a148c30d858b0db242a40128061065a0b5c6b286f90d4e3982245c38f0d763f7426b816f0b3a14fc2918499033a04ac5c390d30b161b6424581130232029485480c904e6099437c836906c6069c24886a30d4e080c3348b30892318cc298880300e23242245c53f09ae0e3c24884d08237044408d80cb094a122a302c0570c0a21b44738371035e151403f816f033a1d4409589d5073e1ecc3da8dab1c42073c73b81bd01961604052811309962ad2473c54500fe27d40b7900f11ce06743a88adb22e22c540958d670d6622c4476c7b51c4238e2473c59d0352242c2a2807f02de1aec807819d0ea22b6c09587e51622162c79e90d31786378c85488e70f6a38840e08581240a2c3a473c3a5056a477a436c0570c0a21b447385310a8a01fc0b7900f1dd60cbc8ea88ed0aee15e4480900d02661a6450c8e17142124064f489e513c2424453c48ed86e206bc3f986a1234627a2473c54500fe05bc0ce812b20222722436c86d06e206bc29880570a8a01fc0b7900f1dd60cbc8ea89c7201a468c4b386990f661edc3dd86a10a0a1ea43ef8e790a961b1c2d5834f0c4a129416184311b9240aa436c0570a62151403f816f033a04ac473901110da38cc4f9486d90da15145c386bb02de1b4c2ce807f09ae162c79e90d317860fdc79b83ef004a42a4476920513dd23b64f885790b4e1fd43eb8f131f7d239e03f854502de0674095900f2022276a433c29522b11d46197816f1dd51816302875106662a0a3a8ca91155e14c48ea89cc8c0b015c536860515222abc3a88e4f15611d4650687511411211e350839e8c0b46941b88a9080af211c02b85871b3a239c30289a706ea219a473c5871b3a262c72f89a7241604ca423c33702c2015c2c38d9d108e2734471c1a912cd21a63558df290ab0b2c8e2460587261812423c5871b3a0dbc1ba8ab10c0b3b3c2878f4c825b1a646f940cd835204dc6b8405780ae04b406686d90c0a21a442b8855130a267c4a787e513622f641c5884706ea26d435d91591cc221ee3518fc890d3181419b868c8c0b0334302887690cf0e2c63c46058c0a0e4c36c82cb22b20d8c1448c628c0b0b2c8e4910a819b015c4bb833709e22a6202bc0cd00ae1812423c34318dd1816302868d868631b20e5d10b074903360668057025a21dc1c986d905961aec8ac83631cba0a241508179039620f477a41cb80f6044402280470092481c74b9070819b015c09681cb108e033434687ed12823d244a840cd819a18161998968819b1b4c1b881af0a6247544a08d670c0a1eec350869f1cf215e44a680cd0b55211e4bd88491286211c70a87e520220dbc5ac89910d7604ac3698bd90b1614f447687128d1b1fd44008e470f7a2f548d189868397072c3fa8e470d1a25ac5ea89788d1b25ac1b891a48943442c1d041cb8a621fb46ae85a7129a15e43558e17129104d6369813522b1061e1f984a0825f01d40bc904680af04b40e5868d00ae0cdc38e8c7680af14c436c805720ee1fb46ae85ab019a12c447340cd894a2eac258915917b219cc335866f141e21ec2f086a31c2d015e19b853102c21fd43fb87f9100236ac7108ea30f7a061c03288e30a620cdc3fc87df1d463bdc09589010db2274c09d886710d24564332867313c612c402b89e1099631ca02bc4b10a6205843fc8ea3030e3bdc3fa87d71f7e419402b80cd025d24061c986d917b2162c29e8e8709de1a6435183c70d8a1ac43898e6111ff080c10083628d1b04b40e5868d10ef1c74643468d8a621b6434690770fda35742d584a5096221dc473d1a9142521de36c86ab17b22eac70b8bd110ee283c334915891c706a42bd915e8d1b14c419b81610ff23a8c0c380651dee04ac3fa8dab07261b6416586bb031245648e48363034e06e472e82890542144428f91330222132c0648dd90092481c74b843283970cdc27881cb237e0cdc0b0868d15ba408c4fb468d83961b4c19b81610a62238c811886d10de456433989f1096216ac7d187f913e63a8c5ec858b0a7a3bdc730812b0d19238e369816113b6238c473881d203604ac56c915917b2162c29e88ed9cc21a363518e8687d31a8c3b141cb866e13c48df833702c214c41f487f91d463bdc095879b039627dc80d8b1287d341dc3f68d5d13de27cc3558e1683970cdc0b085310fea1fdc3fc88010ff636ac7108ea30f7a203477b8187025601943cd833702c223b415e81cb07d227bc80d8b0c87d3132c8db41cb866e05842bc84b7139206a480d81cb01960fa434648ed8f360cdc0b089c9203623ae1ee8acc8d1b1b4c8ac86650d1a194454b88738d563a3a2f1c58b1eb10fa615a8e7c826b19ac33786ab17b24072096caaf12de0fa488a8161237e04b4506902315d9)))) (q (q (q (ReplayFast.packedGroup 6 0x162c29f816f09ae14c42ce86bb0a460fbc31584b313f615ec2d387f90972200a259c531096615e42d287f910071f3c29f86c91fb6105a3cdc6671f6e3c423bfc057154a2f4409a85450a62015c0b7877f13f615ec2d387f71c423b4a3bfc13500fe15140b7819d025614c402b85791fca272a20cc57b1fc90fde1fb899f0d950fde02b83f71549100e2878fc487ef1e6c2bd86cb0a6a169c3fc87cf03521b4c2ce8401026a29b402b859702de1aec40180650c660fdc59091b9160a105c20c8b8307de140c2808523080606542718c3687ef10043198535096618ac20b83f70efe4352401c135067a15ec29a85a70fee38848fb81a48f371b2c09a8057067a29b43cd81a500ca14d42008b050c5627ec84a87f90f9e10641e789fe8f3704ac4fd8fd113fd1b2e3658bd08e5b37547c880248d9721b409a4187871638f209acb87026a16345668057030e36742668ead1b5e143436581570e5a2a8c09c868d186a12bc6be8ae08e5b2b7c3468b1a8d971cb41658acd00ae06a40c3813520a61c542668daf0b1a367454e8aa3027215fc75685110a1e18cc55386cb06de0d8c196862b053208ac1418c3721760462396c057030e04d4829871502c22aa20c3c057030e2a92365c6b309a614e40b085971ec9061e36586d9159a38ec3fb8d8d0af61cb40c38539026a163402b871d0dea1a64551813909d11cb60c38acd026a015c396879b10062b9459786b313b1207605281bc9007058480b8a808f3705843cd8b1d15ca2cbc70b8335026e1acc456479ba02e2b7c706812b15562072396c18702c2015c5b988af0d97015c56681870f351a360b0868c830f061c56680570d951bc609c8f2e8d9706a4552857b1c761fdc5518e211435061e02b8135159a061c20086cb15560d0c63a46cb954a1b4c3558f990d76163471d8ef90fee0dbc46088c31c421c4c3658e608d1b0cd4783418780ae2b343468b59026a1bc42658aa30e5a061c550472d827205843968aa5203612c435f8e888e5b04e41b786d30d761c4c29c81a9154a12c44018c71192202941e68e4508f91bc60d48b1d1c462c6a346cacd026a015c3788e170d562aac346470b802200840a946f182c22c7471d90170fee2b7c71086ab121e2444369858d22b219bc3358f990bc21b2e1ef9202826b015c09a85871b3a316c4cc8997096a18ac37889a10d96266c2638daf19191b2e35985350c5612d421d83f10cce396c3968edb0fb2194436587df1db11bc62c38d9d132e18ac25a86d30e2a3b3c0e385b70a1e2674263870b0fce266c332869908760fc437886510e59316e02b8a9f00ae04d42c38d9d1cbe2a740b085970a7218cc62d84b50c56131c64849d98a720cd409b89d91ded316e5538aa10d662c5a5e8c05715392e1e02b896c826b015c09a896c96e71c745e94a09812e0322457d17716011e6e5478e4f154d04d609a887689171a647fe4135959a06a402b8135154a122c54f8aa302723f42245c58b0a7238ec25c879b0ff23d141978f59155504d609a8acd00ae122c5ac836f154a05845c386d3065e2aac50482cb115d122e0b081a9154a1e6c80b848a8f373bbc71d448b8f362a7209ac057026a1b4c3158aa5080218cc8d483f6826b015c5668b730da604d45ac8aa506de14e40d48e3b0fee1fec6c6880d17a21aec54f8aa30e2612dc09c903b0cca200c63886bf09152f460b08b87a0362a8a5b9c53902c20cd409b90231dee2c8c58087550b0238843ab413596e6246448b8b1d026a2b925b9c161153a1e6c095881d1556230c46081348f371e6c5404b599df22a9258bc4b51cb6199c21d83f10fb23b6c2a88506961b3a1c279853d1b812c1e2bb813b0d3e4482582c4b9096e2c5a574c6010e412b3602b89ca915b1a644564ab592da2aae19a8a8095532a9c7a08a8e94f3095c62f4a13916223b6476839e94230f3c4944a0d9c4e399c6b486f094131aec7e549f5856e0e824f9c3fd00c527c6827827c93cb12e429a858b1e89276e25c85aa93b338047644499902e126441049b186e22dca4d2c5a1133f1004319871d20ad26463158f20930b04ac73b496789de3d84743494d896613924a0c38b22552416482839e92173724140490592ce41543db49038d662404363854b1fc124063598f1a91cf0dc41ba89f6918b16340628661239d1f8e02582148eff0dbc7fc476d8f7a1282203c33702c214d42cb86b321fe0dd43f188170ea63c9c2a886c70efe101c3b6405780ae10043198d6a8c8f3e64302cd650df10fde2688b3119210186199833712d1015e030858700ae150c2d984c7094a36742ad90dd139a06a45588aab15521acc1ba86670e0a20cc41a87db0ede466478840618c0a191c030838b0e3a322c1ba8ac280c3015c03086470c0a231470583f715161f9455f48c593aa191e030860500ae191c462854500fe05bc8da819c918b0e2c38e8c8b06ea275a436c54500fe403a3fec2bd047a0aa2323c0570c0a191c03047518a8a053402846478a8a01fc0b7900f033a04ac1fb90110a62271c71989d2892b0af481343f782de0e3c35d84911fba15145c3859d0db2135c5ec858b17860fdc86983f51baa191c8fe82d70bc1018603084948cd33bb474344958c66326c63f4061892a2734334860500ae018403c8073118a231c6ea8ef08cd319a470a8a828cd30dd455844999c8e) (ReplayFast.packedGroup 6 0x313a173c2f305ce3412767c02f1d9e01aa77ac00d047e0862778c177091e3bbe2b881dc9ddb133c2a085b08b6b07b42da40778a8a378c0128077085d115e2c08df3176204ac1e6845703791576263855c8d2701fc2a2858907ae38342658751085e051c6f180bf1efd195612b86548be31a4c2f84eeb997631441738d069dd32fbc2068d2a8f3712ac3cd4ee3824606ea76cc37d22693b4e3fa86670919383e0b781eb1c1d3b3e5a681f49d6338843fb85a89c3b14c47ba40e9835203a21e9c1e71b39068e1e98232833f14c431585a31c3a1b0202dc1a3033e016c01f80989d1f176c00982dd02b214841934e8b82d6078482d4e898a7e053488b4e8182d6417273ec30d22b539760298e5b805201aa71ec5e903ee30de1e887c30f01204661b8810882f13e428184168a6f14dc281817d082d014629e80509c6719341254e2f9a0a32e41708d129c4f43d458dce4917a90d3e3fa88010f521ef41a7839f05862c6a246c7d71c8e1232712c539066e1b12096c12b025930de61b90cf04b6305a61bc26104ba301a408ccb5186e433a2a4c61f1fdd13d636985870e2a1bd2244c80910221f5c73c85a90b56152427a84889c3f048c0a94c8b873a015a247c6bb0e251236247848d0a023e522aec0e11916079c2ae8561093a147c0ea4e0f867e3baa700c16b03c6076a2f2c0290bca114c6edc40d07a136460a08bf29afb058480b407d83c205bc19f8d9100fa20926b7c57b0b4d35ae0d78371039d347e0d786d11e3216aa646c33109e1322e0f38f5c825306dc0944c778d6e3f2259bc531166d31d629a8fe698e7164c6b74c7189563fca637c5351e89316e29c8fa088ab12ac22a4b9d87de14047da84a2973306bc7238dab0da22e7240dc3750cce1c166d58e470e061c142ab8b988f770dd43d987bb1036391c73c903f1b0930de12f8bfc97a3012c10e4bc397b6455437c4b5996b233e25c3d04323a208725c1c23d057a09f25b9c3cb078e1202117c2d7045d2d6612e8cba965719cc55540a3848e028a201cd83052a100a3f3c4b90fcd269629889a4964b1edc1ee4b238d760e5c2488762893314c424c4b2186660cdc4c3408d811a058429886b321fa46aa58fc6d322b245f4337917e850b14c41424b1b865e0c9a354c4410145191e32386a50bc21aa43234b1989b2402a582c62b0d152b3669e8cd904a633da094c2d5025120b68c7882c9557038c4edc4c1093f10f424f49d98cc21be24d2c5772235267e23e847f09d63ee2457c33307b921b60b08abc9007166c68f45538fae36ac2ab85531f811dfe1f084ee896714c431589db09721fe48e68f44883308441404403887a12f47eb43f787261c32142c3351ded05161f78bc280af015c09a83f721ba051455241958d3e386477486c2828b0a1420c840300ca0514259853508020fdc02b86330c5612e43bf89cb0af6056c2d181950fea1fe43fd84c10fae1f3c40689d88eff2b8c6ae81950ff213043e78f0115c10a1620181010509106626b8135096614d420083f70b1a43740b786330c562b3425c857b0b4a267c5c287f90d761dfa201c13500ae100c1fb90dd1549100e02b84b30c56100431981450a6a0fdc2c6813521ba05bc14284a5080615ec2d2899f170a2e0c3fc86bb08321dfe29a853f1d16200a201c3f7050a130425281450966163409a8057080610665518a810d3e401c79687f902561f7c0d2832f1e19100e0b7853f03460cbc4fe91a70fb21fe42d18549115e125a142c4b30c5610043198195897232420a2c13507ee437402b8aa5026a0514032833d02de29b4259853508020fdc2c690dd00ae2b342bd85a70ff21f3c4cf86bb204a0a140ca84a5098218ac7808aa0832b01e47e783cb0ade11043bf8ee7032a3d8a142c57b0b4e1fdc71081a91d01051609a833d02de12cc1fb8057201e100c0d2850d204a05140a58419134a21b4259813507ee437402b891902de100c812903502220a1436580250882028c2b8899f15530e5c145832a90db437448c886c934b437448c833d034a052c0a2816f0806409453684010b1a26940898fcf08823b8a4d2d0dd12320cf40d2814b028a05bc2019025201e14344d24419959a04d419e81a5025612cc29a841893f718ac34849d98a6a1634593862b07e210441e6882d0cca199c4568b2c934b02fc01280db0d95243e2bd8fe3179522be3328667140622b6369915890db02fc07780250d9708ac82244e99fd213a2259c13507ee437402b8aa50d9612cc02b89cb1546056c54047e789622c623bfd00f1c4a01e40398145004a110405f8fce89670fdc02b84b309962a72259c1350a7e0fdc5e8807f1c2e0f5c6ed43f7826a015c2cb84b3115a1dfc29a83f716462c842c385430ab616cc2698b25094a131c3598b1f07e2199c8888f9687ef1dfc456813500ae0fdc2c385430ab616cc25284c710da1f9c8d08b2c90db2a9c3158ff315c22c9c8078e2500ca04ac71743f78efe22b4259805707ee2b9459587e78d3e1f9a3bfc0570efe161c43648ad80ae2a7c02b8135096614fc4568aa51b5e131c25288af1fe62a82457c8af00ae2a9a1fcc3f90a4522be09a80570966156c55248ad80ae162c3bf886d9b3a2a72259c4b30b420fdc02b8a8110da2c844fd815b82b63572436c0570b420fdc3bf84b315023ddc55144b380ae04d42d0877f134a)) (q (ReplayFast.packedGroup 6 0x224c46591d1095a2cdc2d287f51c8e2f542c6834507961364011801f110a06ec5b283faa3a3224c44149fb9186224c4fd514f8bae1744465893b0cea1c746abc6671aad27ee46b857f035a163446584ad0ebe02945b986510cc2442c4fd4faf83be3eba777c33711ee12cc4774893912616641a28eee9a6f0f1c00980231a6d3bbe2c386d30e2a3bba69bc34d1762320e35581529127175c2e8867522d2230c4658c8323a2199c4498f45174e34da449c1ed20ae453c44951d1915245b482b885e9907175c2e886751196474433381e7190547468b489270c5647440f38c98a3a3249c31588cb095e45a469685af18fd473e3699116a39b079c82951c799b633e41298d3ea38b0e6c06f82aea38313641e4853f170146fe2c584eea37715145c051b783ce476a8dac34d17b62ec28d9c5a103e53bc61cc8ef09ddf382488b4e2f873238240bb8eee85d30ba47174455910a24dc22a89268ac7370c2b151ab86e646828d2cb77124d468636886670e0539ce0d48e731ded466636c859f036a2c6284ad09518b145fe0f2903a8ad315a42b285229e4714bc7914ba98ac22ea23d7c6d922fd002600487aea31f47c40de517f94ea1bda8bbc58b1cf545c62c285b0a2bf161c2d84f9185de3e427c3c263169d39263688f871c92425a85bc30b216e0862765cefd1d9539c67388ecc941b1b4c5064e1b826e386a1ecc43508620f646f1508b87e212bc333908b1f1d3f0609b857f1f81456e09b913c9cd71b443b58f410fde38843d5872502ca059c73b8351011604fc31ec63d1cd53e5616a83668d4b1a947ca47ad8da21eb28a7c62b192d44f63598333142544d6146832aa0bb15bc23c4fd9867e3f62554c6bb15513a6e0b581df1d353db62d384f91c6137b66f6808e89f7199c7c78f6d09f620ba209c373082537b66f690e89eeb0b2c19d8f749ce3144482e486d9e96410a294c1c11ce221b2253c36f1e9d01be29483cf094e0fc4037501f80221c2c8a7436d8d3e407a1b2c36506d939ae7358236a26709241b6512b8b9e1af416e8326a03f38640a0901ea23b3c94537ce7114dd376e0178ddaa237132c23f5117803e008c0dd8b18934b04ec4d25111a13e428c379505f83e2417a886c1e91c7d43fe851903f042943f60d48d70a1ab388479250d388d23d5a6f8c0491be129e62fd8fb080db05fc015806c807300e453c824d18b236d463d406980a600bc2f6840b00d23c62832c4010c65377e2c584f297c709345ae42c78a7e39ea01cc65114f2316482d804718be094c631824d042a2d7489e82df18fe32146ef8c3120ca31b417e8c6b023a17b45f182c700712f8e20680ff17c5377e1298c63227a3214126804716ba31fc10a83090d7e31b201cc0391bbd433e1268db4a0b7416c5fa509594f23202848c1930685423e0218ff4a103317c12a8c58a0ef0c2c84f50718e62372c0fb4c8f992a103464750658d7e321282dcc8104b2317a82bc1ed00ad15261158548a0ab079c81d504b81aa201a823c331204541160ef903a9b0b079c71f470586ea1c123b5c82f0ed61b446c28e30869f06b41a7481d8256207281fc04f211d0e361c685710fa940ee06f8f6a891b12348034f99835239b41d085050f661ed47238e211c721c027cac6d51f31125e7ca849689cf04e4273413583e604d2813c3751df140762bd8e76a02b079471f500f80a6058c0c1500b83ca0eea55ec3371f3e2af270dc3a51c3606027b7c5551edd3fe6073866521013fce0a880509fd304ac0284fe78afe04e40df4fe58e3616da7f1c12506c53b360f48ecc9fc3162c2b94fdd80121d14069457582c20cdc2ba4fdb857e0f02349cfd70ade15842658e0d23d21a4c0918e1f017e46ec4554fd78ade158426583d9018611ea7e6c58d0cc23f3202dc16b00b539f63038e7c9fa3080c0ff83229bb717a46ed47bf9b9636f46d685bf0f7d3f3e2c483d708f13f2e1cd80e70e2615b42b884a30a3e07727e4d04d1f8b09dc08b4ea59d4a169a7e0c69f066a29da7bac37b1e123dd41b14fb99b6619146fd824a9f6f393471d4fb5825637ca7d0c0331f2f18e404380b91f27370c11b40698f961ce40344b818b3a2e0264fc259193d3e462f991e49abf1674383911c9a6334c46af8d2d0cee34ba698cd311a6e1a0c69d4e55820603b40ea4ca5994a412c72a8cc4994b329465a82531941344e369901499ff344c62242e985d20b941778ca885d332ac1748cfe9e6b395c689cf351a25090e0128dd504850636039807f031a3fba0c5c1970316148a7bfc5ef04c2439a7bec58523653dde1db8c629eeb0a0c1dd436b9e5a0daa480c53912013d960da8f649ee73df42f04f658722360225fc4bf093d016e0f1854300b638027b1c66707ba1ecc3da8e471c4238e47c74f6185960d0a02dc05b03ad123624687f49ebb14c47b98bd48f771ecc3dd86a11c8e13dc7c94f598d660cdc4584f4d84ae336a68fcd1f17321fd27a2c337026539ae394878e93e30dd43828e6a859b0b344f84f3d82ee29c2796c37d049537466e887be9e3744dc2798e8708ea14f47d842f1986232141788c6c806f18e401b4f19889a102c1e84f0d8c6617e418e83010d2a18bc81c853d0d5d3c1e12686629e0311d45b842398c7208e26fbc5fd1bed34162148da885d709ac5a842e785ce30ec65c82eb19510b9e1738c4305d2) (ReplayFast.packedGroup 6 0x21f6116832a909f261c09c89e8907b1b8463b466d8bea19b40fa483580960c2410a482980920fb423a907f1fe9206e2f78d588eff16243bf41d78b3e15cc28a81d68f37085c10a85c5001a092a3b7c5ef21d116ae63485ab0cf619fc64a45ab98ce19dc63245938e4e0882283cd590b76440a074c57b01d10dfe1bf80e120e513663398fca819f02140678e1282db0564012816d1051123642a821887f70df47ed43bf877e0e141fd805711390efe46583fb0bae174433a83bf11b90fee1fd889d091a141c26c819b03921c5444181f31c16470447b87e5126513662eb85d10cea164c283848d07f6227446584d90cce24ec2d585af175a22741e39169124e18ac6a59057099a34dc5b645ab919622741fd848d0a0e164c2eb85d10cea1364333893b110a004c0118bad22d2249c257862b20ae34dc42f8155126e04e462944d989b224ec3b785af0b562eb4493476f975a45a483d892689b31acc1ba8f69106a1dbc26c838b1a891366359871d0b5e13642d581a7039a3c9c281879b175a213c86e891c8b27141c24683fb1196175c2e88919138a246c33a86670b2616bc2d58bad122116ae20084af0c5645a46a74593975a24448b4907a8a0f219444e848d0b42072428391b30e3a0fec44e8e0b238222dc3f288ce8a0f141c1fd819b11b9141e246889d039246cc29888cb096216ac3fa87d71c8e206c845887d1221123646585d70ba20e1433a848d0a0e22742c9848d07f60e1444281eb10be05841be82bf202e0ef419d88fa8b2712342eb85d1070a19d42c981f11275164e46585078cce3502246c71b11ae175c2e883fb070a19d444e88cb091a07ac41e448d8a620ee41db838502f60584246868b108a141c6b790170fea1f5c72385931a2e23ea2c9d08b1a2e23ba283d1690b26432444288750cce1acc1f887d917ae141a246c17b0026008c00f801902aa24ac44287cd0cce12c44078925091924ae0b08e1d202e249606580130b92250410c8f29116d1f663ec88312115247e75986fe861b39ec18684ee86070c0c18284f291bf204408b48c9826e4482463c1391ee1227644e8888918705ac7d7489d99120fee1fd88be912b07c42dc44d98b320f2c26c858716f1073e0d481ce90a701fc6c9452f8a5e1d7a24bc667092d1a460628661170511562718c4c87f70fec46584550d2212c442987f521e9214e72384e1070a2212348c8cb07f6115429881ad0af612c42d287f50fee391c71084e10d2222543ab88950af60f1c44981c110a604ac2c5838509e61aac47d4895870a217a449c57b1435214e1c289368d230fec70788cb07f611542bd8531096216943fa8e4709c20e144938455119615ec1a283fb0a6212c42d287f90f9e18ac79186910b4213442c6916903d60f1c2eb85d10cea0afc7408c99192e2e1463291170cf61b9c647469187f607ac46584550af614c425885a50fea391c2708b7722d23d9c0f591a50e2e324a270c6d11f390e361c682a703b5115646b88cb07f611540f784e10bae1744348867510a624dc38d86b30cce444c64e81e91139214e1fd885183de34da348c3fb068a231a270cd3710a511561fd88cb118606b400984df0046224c0aa83fb068a232c2eb85d10e36231c33a845509c215046bb8ecd10a21a4444a44e1a2d2138409c885f174e355a270cc5518ae18ac333892688ab0d14463801309be008c0aa84e1087612ac27d8bad08aa217a463c5870b322f748e748c38e36230c43c8bad078e45a443a90c91e05230e6bb916910ea432425784cd1aa113861e3857d0afe21e438d8d7722d2432462a84e11a95224e0f783fa89f7164c36884fa908b14f4345c58b078e004c011868b09dd1a4643c8a7b12550fee1fd884510ca1fb43fb8e210d223c9443e883c8d23233c2bd81ad0fda1fdc71081c102560f1c348484587f62eb446b46918a7a46fa345cc831cf50fee46588c307f6162c1e3868b0a7e29b473d86990d2214c42588845112618ac8e08e27124d224e36186c106661acc8e088fa908b205c4108e471cf22f543f691c111091a461fd868b112645a485891c1229d1a2e461889307f6235c4658531096216ac46584b10fee3884345812b0d22407441b46918b160cdc259901d10e91a2e3fc858b078e13cc34c86ab0d220cdc63787f91d461f7c2c58abd0d1621d2348c58b078e13cc355884f108a0ccc4f2468b826e3bba1fdc89307f61a2c3698f13125a134459b916911960f1c463862b1a8e1a44464875fa1263f0c7e94691942224ca345c92d09a2232c1e385d70ba219d438e8d551a92199c5b643fb912645a446585d70ba20fec48f862b0d1619d438e8d57126d1a2e46188930b1a0fec4998b350d22167c48f862b068a0f1c00983cb0046007c00c86fd0da62c643e681a70fda15ec3fb87fb1c4220340e1868b1f511a464998345113a0dc468f89370b3a473a1fdc58d1186224c1a288cb07f6249425890070fea391c5ea89270b3a1b4c88b90070fea391c5ea89270b3a16343698b19034e1fdc6c68e210aee004c2e488751e4a38643af8e77109e23bc052812b16e6382419e86610dd62e4a1fdc89311862cdc46589fb23a215dc25685a50fea1fec40683fb1c8e2f5446584ad0b1a0d141e383cb0c561a2c2408479020a40ea345c5d7003e194433086910d16092c15a82b70cca471446f43fb9186))) (q (q (ReplayFast.packedGroup 6 0x45c1258c5708fe10845d68a1b17ed1c0e0048c3312ea38ec3fa8dab154639bc514470192ea38ec3fa8e47001230cc5598c790e020e540bb834f165a1b447c78f9d0cca2aac593434f869e2b02380ca6914b21b441b991ab18721c0a1a7c7f51c8e1b441b987010d620d3a6e9ca691e8a296263cce3b0fea36ac7278e6f165930ce0048ab3070a30cc71d87f51c8e45fc56086d11c9e3e3c7ce8c398cca2aac5324c339366393c8bf89608627475c1894a1b821e286a220c3b718f100264e98009152d083e1c080d7867e436a051c0bf088206e406b80a2818f031c10748eb86660e92004c8eb00122acc0b7838b18660cf47e888cf120d30ce551890915b31a4408b49098fda200454487bd115d241e36c838b0596061c1b182490c8d23ae004889b867e196e1bd90da86f3128c1df400993a62acc4ba8e5700120de456c865b15fe1fb440087bd0ff21f7c19b8909120e14cc2d0858d072a3cf42b8889b163e23aa44dc58d16263ff444bc6990f91196e2d081f300ae29321bcce5700122bfc3f687f71c4225d42bd81371c2a405c80881c106de05746e98a4c830b0dbc6e981c08013322472b85a1156607cc0048877232a0e3c72c864b11fe1b641c68673077e191a004c5a11cae07cc4ba8157030a0de437e838f0012015c51f4379830a168438e865b1cf906165718d7d14b1002671d87f91d461fdc71085330af604dc1988c33037a06147528ef703820de4014815f02c6226c44b81ab0011196e81385511871090632d824104f9395e4ba8ab31cae405454b4e57952e39e472b4e7d94d235f457a4e7986f623fc36c82cb067639641918249045a0a6c3238aab077d395e5148161202e2a22713cda504f138761ba8c789c2702fc785437f83ca0dfa6f5cf7719f1126624c8e249ba7069c5384551826e28fa2a7c5510a9d371e2c38fe4977f07c45df454f8a9e3b6a4d1c6b31352268c29a862b23da1f62401c377234116162c2880297af08041018dd285cf080c0fe82e693ff2f5c4ff89449aab2fcc6268259187d037606e843d1aa9364e2998ea496330efc2cd8b189b1732e467b825b1835334626b907d141106666688cb0831b06640c64d57a262410c3794d55801600540644d4f881a18826a5ccf91807300c66d479981a61d1c3cc4cd199a2093c6774d4998b2351662f824f18c5349666d918119f1126e1e483cb09360efa691cce3181a097c68742d185a2373268fc0951bfa340671986f699ff02546474cc7812a092a662c5e10dab162c36a86a30de9329e5da801b001a162c8418ddf0a7a3fd25b4ce931e3529be0d4816114de3f9a00ec01d16d1328e67b8c1b04a2336264ecc9d19c5327e30c82b0993b31041718ce09807094460e4a7b94f6300c64e8251182d327666a8c0384be094c6014c998036003c06446b789ae3f8234bc5dd0d6e009416c869682b300440108158992f050470c8d8b213521b629f886c991f00f40644bfb991e2a3250dca1b17f5325607383be98131c6c829486d8b163d444368e7a9803049c0dd4bfb98122fec1308c9e97f72fec12b8c009927003c0938dea991f393c50e4c838b8a171c63bcf31049531be3038ffe98d70cd409b8539231d276633a85aa8d730c2c851438d8cde1ae48c643078d7605dc1c6832a843731ac10d8eaf060e276210dc21b18d731b463582e105ca0b8c6428c591cfa30c2623c5710ac2419a4eccc6d18b20bb4618494f8db20bc62c689d88437086c1788db7001e253a10dc04b22a6171c10d41a59a1232b40d282ef05da34941838c46834b342465682e11a0101e60f58079034931a6165822b0645319e36c872c98cb0cbc8174c099436329c6638255181131862bd8f1d1ab9240e0ab89030621317604e81dc98af197424048478b1645ea0d7c1af06e2211a62acbb11d4e37ca4a7c305225d17b62f6803507a11cae25b894e8cab1cac32a4c5380aa01aa603c25517212d262e18b48980b021c12a835c88ff163423f4621805218825fbc03917ee318412a8c5c8e23163423d470f877e1c3c33a46dd8af63ac40de46db8ada157c86c45478db61b747308710884310842a34bff8a76420a5fccd272156341a5eec00b1f4d2f5e0a0813713392ed60068f8c975f05bc2a4832c975b07f43048dbf1e7617825d3c62b172718cc69c49ff827627fa5c3c5fb0bf239ea5c2c33521191d962bd876496f307cc6434b778c360ffa5b6c2a719812d960ab8fec96bf1bac18b47858f4e1e12574c27d022d010e0218ae8918f10344634b3780aa088258bc05300d514262849138956b016424391070f0e1d1c0694a7b99e6301c12c8cc49437286c12d825f04a2328a50dca1b17fe093c6024a1b84a609745fc4a1199fe395c61d82ef189d0d7631d808f1b8e08da1adc35d06b5240e09281548f770dd43dd43f78dbe0fda1c4c1e50711231e0178e3c8cdb14c4481457d807619b2003c029000d14b629388c680df15f403744e78a5a139a4fdc5ed1e3119562f7865490f7096c873403784a600da370c6e110f5267e5d783be84df09bc5ae493784ea2d7a050c0a1232524ce5da83be8d9314d436446478b1a191a496c58b223124ae2ca8b168987161c26149278b16267a274c52b09d124962959030923b0e2c88f48fb8956348a477c589170d21ee35b887a830f1af40c348cb80c22ad244ecd6322a2) (ReplayFast.packedGroup 6 0x384c8f58dd48b371c541f743f98b361af41fc44a9895216a47df427ba0fa3d2c13d437987920f2c1bc470d8da6162c42383e91d0d151e2a3870c87271b842c591950ce60efc35d838d072623fc52686a717b235d46b28b3109a231f2556cd6310e5061e41e838b030e0d921fdc38b1fa20fea1b2cd9706ca17822d7c5af1a592a5e1b784f69513160c6f98bff210a048419443fb907a0e2c8718c69045a37541fd4a7d8f661ed43eb8e211cc929a60f6918293b32ec426384cf099a31547fa8f570b8617144ec43fb8596438c1c581ff07f529963328704834303c481a814d03411dfe0a6877e94c30e5c8ac8fd10a512936294918c947f05848234a318d6a14a2476cd971ee519a62b081a70cd113de47688b1073e141427b8e288b533f0c2d4449d893a0efa514c1ff04020aa2484c331056e0f743338909104d28661df903492eb43144ba49db8ac215c43e44935926a0c42189c1ad0da20dcc1898e76938339dc528431382560c4a4bac3cf1a5525861ba8f98926b3b5c18749098a0a1ecc3da8e471c4238e437f48cf836a0e446bf48cd850e336a427c141109d226626691bc90670e5479e44179e5e105c1d244198d4a1b4c35d9025072e45645548529113a1062166c6a50da605bc19e86bb204a0e5c8ac8aa90e960cac44e82cc8ebf442c790471386a209440e146dd856e318a350c6bb07322dd22bacc3118f6138c642445f8da61c4a0b4c45f08da15ca00bc01702d23fba2a8c27922de09f2294c673077e398227dc0e113b510860708e9c87df13348b840cd86620332155c3311c3506be1c987151af245f475041438556050c0d78e11050a150c86e81ed20ae2acc2c38eff0b66397c53084c714d231c453241af82860aac142854321ba07b482b904515661b7452685810b0e16cc72f84a5098e29a427d8a6482870aac0a190451451050e15589610842050c0d78abf15820dd446788cd1c2a3bcc54441af82862afc5938a968287050c1c991951c1619943398abf096e14c43f689090fea2ae408b87d70ebe36047888aad0ad60fbc8dd4143952e05bc1cb86bb092206a42c08371157e38540d78143119e2a2419782bd0da61d2c352832b113a4564166c22b05360b3220bc32f0d410d3e78281bc855725d41a788331b0a20cc4b0834f050a267c2a88ab3138a0cdc2c3838b0a5222641558541025e133c2ba90631b0208f415e88ff05aa0b5c20b8dd5209e358c03d849507ea3f1c2174575866e045c15b83dd015e15d43da8a3f1c4204dc0de42ab866e15445598899138a14a41c58587126a045c831823d057a23fc16b84171ac608b415586130686467c68649358d660cdc15b83dd0aea1edc8448a6091330e2c42a8189022e069c3ed45298b020cdc53481a90fb6045c42a8af5026e14a23edd1dd07b915464e28539066e0e2c3488117056e0f743d987b50f6e391c71087df13823ad409789350aea226453287db1f3a06242a88e38926b29a449a81610fb6209c0c48af493830cdc56086b30aea3b24530483392c20d3c4198a971e1e3d14560483392c20d3c14283371cbe20cc526882b162520ce2788dd2869f0d3c64489c0869f25d44e0817712c240f44198a19152e38ec19b90d106de0d3a50ccb111e8a2d02419c96113822afc54b83371c7620043de8765074a2a2436987d50ce60efc0bb86bb07321244419910a93830a140f9828500ae28a24d9c1771e7a037c0978fd7100d26b63a987551c8e388471c8f9c92c30a145514833873205dc7468b1e90070a9c1a1832a8fb73f5c6ea47018682196a20bce271ae90fee6cb91330bc10a161078284815b02b42e0428593a6105c142871b03e20fea20bc7db0e0105f63ec892b0fbe1f3c20b817d1d911f6e73882848e031b7454b82850b0e1c6c50c8ab30b021c044b087db20be26b23edc597087612ac1c289b30da2199c401882f10661c943ed91748e030a1450c8701156513ee21d84fa8e03161c38d81f10b72417c38089c1224e29924e0c6d10b2a160421d89c11f662e2c8c349c191f62982380c1f10e3616e41c28e4b16711b760d481ad14990a164e989750e02405455f870114322acc4e08e3b0ff23a8c3fb8e210db2160425b8a89026e1b741428a7d20510a161428a308dbb02bc36e49c197ae0df4165833b1cb23c2469087031df6092411682990536128c1df910e8e0715b42b783668e032a5c55f903d14322acc38090930fea391c1c2870322fe2702380cabf070a45fc3804bf7835a47625d6c56d0ade40a259acd0f04ba32aa596c38307d52c162578b049433286474c81f114311f761c087dc94370ddc8944a19889210862108abe8e073e2450c44218012274a074c38121b5002600484210e0603a473f8aa30af6286a3a7d06d01aa076a0cfc699033d1a86095885281d3002438181ad0af603a45518a2902870dc435084a081d300242108703154628a4126816f02f606b42bd8ab3035e0dc4596832f1cee070c0958031118a214c59a85a901d21fd40428dab016a38c439f81650e9e0ccc0a14b2d8eba38846d587f71ed92c9e7278ac094373d745604703870a00242108e810e032b047278a28884300240d6857b068a168455989750eca38ec3fb8e210e02167435d83970e0605dc79e84d9092215842b5856f0ae206cc1df848f0cd619bc0e180a515121a9458f87631aca)) (q (ReplayFast.packedGroup 6 0x48419b80a910d205442c1853b0d5639ec26b859917a635d438a80cd156e3fd40c3811709da1f6c0d38642830f215405440cd819a02a45e9871502420cdc434812b0d56385c4a7859b030d09160f38a9720f104861228121015221a4095827b12d606b45ea882f1c4207042c0897084f7091409080a910d204ac8db827b0cc21334062892684f7045c15b89610826255a122c5830a7602a43558e7b1aea180443481511a6e091419783fa848b04845ba80a9048a033469b88390b5109160668121015221a409586ab1a6e253c08b82b712c220e4096c6a510d20544355853b0b06135c2cc8d7515ea35940dc8dd50d7a0ff48a6412181522c4c4bc40cd8152160c29d86ab1cf621a40a884d70b3206d436c8d75019a190c7fa88cf09d903360da8af4815334dc29d85830242033405483d71dda04b419b82451e8a238c51a888b147604bc1c5841102560d3c0c0c2bd047a0602122c12d066e160c06683d71dda1c5405481211a6e14ec5a08a4315e223e40d487db022e04bc1c582bd047a10440c0d0631b02421470f86eb04f504b60548968815b09141b440a9819a04842c183d71dda1c5417b80a9015a20ac7a28a1e815b04dc29c8333156e16047398a2c81530bdc09b858307ae0ccc090853b0152456c1b784a710562892054c0cd099e0bdc09b85390b060f5c776871506662f640908d370a76135c2cc84c9156e1f7c751812d157a3bdc0c0908d0c4a189c31486990d3a229445188a700ca05740af81630dc238d479d8a670bc212ac22b8637015202b217bc583019a0f5c77687150666048417b8c690b0214042458f4912ad14064b286c313290bde2c180cd02420f5c1998d370a760bdc245883912ba16041c5812f082204ac526441187161b640288dd51f2a1cb217bc6d90b06033409083d71dda1c541998d370a76259442d8ab7035216043ed8117047a0e2c097836905ee3fa46ea43d7819a160c1e940cd87ae0cdc0669055082214047a288e3146914061eb80cd20aa104472f8b408823415406683d7066e10444718a1c882303344e28a8c819b0f5c82a80cd10563d1450f83d7019a456c1b7882b20aa04dc19b81210a76160c2088a5d094f16045264411819a1acc1eb81370a720cdc090901f1a6e14ec2c184d70b3218ac764812d103e20843db876110621f443ac83dd11d638e45c281170dfe057428186810cf6104471b83cd0cb247e48bb86e10bc21bac81c8d38819b41541eb81210a76160c31a87150da616c46c384a7094a131c62a8699138a1da42c086d30e2a04dc29c833723123d3c332836f019a319c1cf8a5f0a0229f23b4cb0322da297231ad05507ae04dc19b8121156e16042cd876109921d5c0e081a914a1166e29c8ea3025a3bdc3158a628993048455b8581026e0cdc29d85830f6e0f746b38ac1022d0f5e4b4905507ae122c4a943d7a0aa048480f8d370a7625e438a86d31b0e315434c83d7094e256c806898a894f14ec2c187150b62129419991a70f6e129c6b343d78e2a0fda0c3cb25022d048669b853b0b06135c2cc81871aee13245ec8e0d1c2e0f5c79c8bb517ba1c2c35186eb08f241f4012843f024231e20c3c53b236e166c31a8333066e2e1c88a8b210352061c55c897a830f18ac3598535108234dc36c858513061f643ef86c10d32061a31ac53b236e166c69b876910462bb44488f4511c628d431a888b0db204b42c287d914792246521905909e204b456e87b707ba2b62411c7690a7246dc69b8137099a208c4158f45164e224452386d90d22161408b890914bd2c9e35981370a7218ac764812d103e20843db876110621f443ac83dd11d606f471c8b85022e029437f85030cc21a047c28410904714ec3b48539236e166c4118a6302c232344138b0b056e2b62411c53b0b3618ac09687b707ba359c08b8691136228b23b4c53b236e166c3b4895516ea261a3b4c53b0b361da44d38b7512b51da63b486b316ea04cc764895710461a443de81ca8ed314ec2cd862b0a6a34dc4b2885b03522c9c4d788c5022e0adc3b48b390db21612593cb270f6e468c1ee8ad9132931e62f083f5207210b2576ca3911c62bb256bcad702662bb2634cab702662632633c39f1b42389262bd0b704290c1e1cc8306987300b47af45ed88a617b2604c1f1181130ce138907689cf15fc27349fb805e27ea43dc5eb10f51dfe29f877e97af01248694b8b80463a3a396c8ff0e591dae1bb876a970f0ccc19b895496eb0dd4359910914260e7c09587b723a637ca5a0cadd22da290a59cc99506e22592471c539035238b41ba86991f6a35c20c3c58317fe06dc0b9818689170dd4199913d1ace238c09587b709f237cc3ef848a882b18ac29a84148b5f16bc69c4985970e459a361d1a3201a1ed434c8e21130a37ca096c7df205a04b436146858d0a34e2598cf5123692c9e2c1853b095e469a589c6ab09e92c461cd854695eb1b6426b85990d5621cc2388bb095830dbc17b481d9aee132440e41878b0614ec26b8599235a42140c3481d9c1a207479c4ab986e21b443b591e30f560ad415b8351022e08c433080c504f9066e0cd8d5f23292ace35d84d88253051c0944a4d85ee0d3e08b80af069e0f7217bd0631b020b0c84281a705ed16a61c585830d5621a40a4815118ce2ec46ba812f1fe91616266858309ae10f42c29185036e) (q (ReplayFast.packedGroup 6 0x152c36786cd0f661ed427c816502ce04ac34c870521de3884482860d0386179c01880851dba0c9c3f288f511e21702193c92f126217020d0cee30ae5063e1eb83270da60184033839d22b219cc1df8057031e050c2bf87e503422a2c166910a834306a40d0839702de019c20887b51c4207040958413065e2aa44298a990c66326c1b88cfa88270e5c0b78a8b15320cf41b88aa919c906860338e0b1515063e36991590ce60efc35d816f072e12442ce84d70a7e1c345c08147029a06440c781a115520cac1158549004a2f648548a61022a1a8c209445780ce28aa209c41b22ed067608180ff033910461d0837115310f5e033836d14550e4e1998a8a86db4114030434f80ce2a62193c06715850c4e126824f04a231648008bf4835f1afc67840cd9fea0a02030c39d00ce01840f9805712a501860308c89019a15ec7ae896a80c3018415b8833072a069c2b880cd0fda1fdc40087fb1c421ef440691d907ba0cbc7e8897922b22acc33283bf12e6470c25889b319d21a3a09fc53d21050186030811681531b4c8d44061819a01842bd8f5d015225aa030c067073a01840f98c8b12a5018606689790d7605dc1cc849110662acc2b083bf163e0e7441981a70fda1fdc710857b038204ac55983bf036215841cc86bb02ee12443fc806106861a84193822b058625a4825836d02862794028896e82670e6435d81771006076a066c06712ed02a60548855071e23fc8ca80cd0dbe0e348e4823d0ce60b5c77083bf0ec6358c6ba86a702861f944b440cd9eca033442a8954819b019c4b187ed0fee36341ce81f31c320e4c0a140a980ce0e747b2807b83e621da033c1af01520e7403d9057028615fc0d4834f06ea019c0668117056e04844f88bc923ce199433380cb015e263c25f898c819b161c0668eed00f60e7482b8ce91725033612680cd00ce01ec1a7839d20ae0af44b5807b06ea02a40a1857f03521b443b581331c421eac197902106a20c4c05282310dd609f2066c06700f60d3c1ba86b301520e7482b81430afe134c0d48597019a25ec41f88431cd5019e03d80a9073a415c0a1834f06ea15fc0d480cd027e045c15b806713e2479c26384cd0cce02bc4d4413f873a415c208406780f60d3c1ba86b3191602a40a1857f035216842098117056e27d44f88961179239b48f387b70cce04fc2818167014e02bc3ef87cf01a61d143a487350f62019c1eb84bb17d6042487d441380f60e7482b80cd082321544b4434f9cbe0d3a1fdca0d21490d3e1ce807b20ae25e20d7c0a900f613fc0a1412186ea06a4368876b082638843d5871280f706bc82a807b0a860d3c2c38eff21ba07b42d984c707f62f5441887df105e1eac71080cd024202a40a1857f0a561acc099832f144618ac360869906250fee5238411149104862a185b31dfe4374263812114710d3e03d854320aa161c06690dd03da16cc50e8a2510aa045c36e80af020e2fd203dd05508ae06bc82a807b0266287a03dd05508ae0d3c08b807b0152050c2bf81af20aa0f743da8e2112a604e427b81c106de069c0c4434f90aa01ee4cf80a9028641542c380cd12aa222c5c3813905ee1a641fd8a390a82133c2458a3b069e04bc1c5883d20c636046ba82d51baa358c827807b07ea1254027842e891706bc82a80cd07f628e43488eb5022e3d8c51e43fb8152050c0d79055019a0fec49281170d2228ea22bc33712a51056197805b872a3f4402d4245895e18ac12243fb8d663b246d083dc835f161c06680a9028606bc2a18eff21ba07b42d9855b094a131c55b90451486298c533862b07e2472c79541af835e06b41fd80a90286115c20a877088af0fec2c387151dda283482a8d9b1a7106be82a83fb0152050c06681af05ee105634c84f4835f20ec4ab8955107206ba1fdd0551459016e7008c9500b50bde2bf82f687af14ac3158f8b08290bde09c83371c56141453b419599ea1b12066c0a9019a1f940a140cd866602a40668143028238640ca8f9b0fd218ac282872f170a0bdc0f685870ab63bfc55842f78b0e0bdc4b2895b0e2a3bb217bc58703ce367478789a6819b0ccc05486b31f36050a054c39d0152415c05485831dfe02a453683fb019a41541eb40cd87f6122c066412d82d604b2066c58301523bfc17b83fb019a02a429d8f4920aa29245238a6903da10466388a4a87f70e7405490570152160c82a8a2d0e2a16d217bd0dd015104b61ca874e819b02a42c18eff025a02a40668a6d073a0bdc82b83d78a7628e486e8a6903da04860908a3a85ef04b424580a9019a04b45348a2306661acc76487df0fb2289a13dc53b078e0efc49991770dd637ba122c6670d1e20243eb8e47211504b61ce80a9019a415c4e28a2c824331c451e40cd9c2202a60968121019a3d1419b88e3143e160c1e980a8830f1b5c55640a98242033419b80a910d2054409586ab1a6e46dc62a85cb048904b609080cd066e02a4434812b0d56160c6ba812d10aa13b427b864506de3962096c5830a7602a43558e7b1aea18040908337019a21a40958d371da213dc1b788ff0259033609083370152061c58980cd09e228b2066c0cd01522c4c54d4187819a048419b80a910d2054409586ab1a6e14ec2c18b13236e2adc2c083d303ce3b446d785cb094a276483c82b506de0e8c3da87b71c42469c73b8b0a819b) (ReplayFast.packedGroup 6 0x1fdc710857b02361a940188337039e1b4c8ac86730cde0efc0c28f2520420e940a180a5056a451c5564185839e1b4c8ac8673077e19bc332811b0362061417888550af61a940288031066e22345248a4b155a12a40a185032035073e08d8855036215ec02883928237019c018817b073a01440f980570362046c0288a1c8363019c018817b073a01440f9805700a2115a08dc7ed10021ef43fb8e210fea1f5c2bd8067006205ec1ce805103e60cdc8118a3f1c2a04dc3b2818f11d6140c1b78d93037a069c2aa82b500ca02946c0811b0222038c525413394d63d14527412186de0482030c0310a72019c28286b3104e2bda028c031066e05ec0bb883319120e542b085710362018409987ed01161fdc71080510d76136424883bf14fe3c940a184b306a2420c29e8a8280a3018409987ed0fee38843fc808b0af600c40bd8833034e15841ca8c8902ee0cdc15e80df1452224c0e081430256279456b8845025e01444034061906615841ca817700c21aec26c8491027f0efc58f4061873a019c01888330ae21c7403089da82670e54033817700620cdc0bd839d039a1aec45684d9092219941df8133069604fc0e7814302720bdc34f8f25223a2bcc3ae87610a0614143eb87df205a3b243448aeb1e2226cc57741cf90661aec26c83bf02ee0e5424881b10ae215840e78351210614f4268834319362abc55d8633095e34621a8c6a707d104fe033803102f6073409988330362069c2b08c8915b604fc09b8eab0ec207040a18581039e2c3a1a5c39d006205ec19b8343057a338a0e7c1d10d7613641df8177072a12440d8856f0ac21984062848108fe0f84085904b1c3e08ac031850d0e1904fe75187df00620cdc0bd806715b604dc7558c5b205a050c34c862b027d04ce1ce88ad006205ec09941cd80ce00c40e68f45158507360338c891531066e2cf8c5c831f1fb43fb8e210af63af4018417182e206c453841858062059634c86ab0a5a050a09fc13f1611022e3f687f71c4215ec01883372046385409b815d0309018676a869905ee050a018c061011615ec3f687f50fee20043d48e210f7a063c018819b20420e5c3a582c3039a045c0e7837102c9073e018806106da022c3f6818f03361fdc710857b1cee04ac0e686d322b2199419e816f10a61fec4068d9f0ebe288a0e6c18f006201841cb874b059e0cf40b7808b0fda1fdc710857b0336408405281cc833700c41a8818f01161fb43fd880d0fee3884030819b0352073c0b7833d069647648088a9302562cac4298a95152212b436991590cca442c38f434b822e073e0cd81a900620d440c7808b0fda1fdc710857b00c205bc19e81c3014a22fc20c41cd8da610642e48a6083370d440cd41678b1a43320b2c3a104a20d2a018c35101161fb440087bd073e26c4250808b0fda1fd46d5839f06a226c40e7857b00623d7438288b9117a199c0b3403180c2063c5368143049a0e7c04581a90fda1fd46d58351074626c40e681650a0605740e7832f0ff21f3c3fb8d8d1c4215ec54d88d911b6408473b8167006204ac25880cf10a6139455843a381160e7c29891d50fda1fd41a888010f7a2a6c1ba87050cda19fc1d1439f86a2022c2bd836d072728b47ae8a1e86a30d441b7818f00c20e4c1ba88ff02de0cf420f88dd1de50e4e1a8836f031e0db403088ff11123bca1a8c35101161fb43b6880086a321540c7c08b0fda20043de87f71c421fd43eb8dab0af60d441c9818f1c9e0dc48108e771c6235ac018850302ca2a3436991590cca22d445989f502ce3efc067418f86a2063c53f416783521fb43fa8dab039a059c0b287f71c4215ec80881c3006202147ee439386a20db450e4351831e01840b7808b0fda20043de87f90fbe1fdc6c685310666385470c836f06a2468c80883750256050c29f8edd0b161a6427786c5078e1ac4248870d15350d460458e1506de1fb43fb8d8d1c320ccc0c7806102de1fe43ef8e210fea391c2bd853106da050c29f819b17aa39dc095858b1dba13bc34c83c70d8a1ac4248870d1459066e1b68a1e831f0e2c36c819b031e01840b7808b0fda1fec40688010f7a1fdc710835107260dd454691950d760e34332867309220efc1938117056e264420b8a8287270e2c3f688010f7a1fd46d581cf019628a41c99195071a19cc1df832709410e4e3f687f51b56073c065838b00ce0e7438e8cfd221625045328a8c86a31fb440087bd056a0e841d28375065e2aa45464327871608f48318d8105ae358c2a88f1e8337063c0d4806101161fb43fb8e210af61f9480881c3025602940a1853f0b1613bc6e4808b0fda20043de88eb092a442a0c7c36d031e2872090c6990241063e030816f01161fb43fb8d8d1c4215ec70a8e1906de063c8ca86bb0286124426b853f0dc2162c5c0861b0a5219cc3538bd922ee19a41ff83df002a066a0c7c08b0fda20043de88eb0fee363470c83330ff21f7c71087f51c8e14c40308143031e1acc7fe86c70d323b740958e390cfe1bfa0c7c36d145904864ed8d8081170c9c0c783d706ea06a4359859500c2019c53688d111aa2afc269857f07262a643688b991e821fbc3b581210e4a1d740b281670f56022c0e181c106a200c431e4393864e018403388d311ae3bca193c3d7031e0184033839306ea06a4359806711620e7c8848a132322)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16e02d8af7130e00c40f78ae680b7014402d8031165e29ac4da8bc7162a06b40f0816b127624e409982850afe050434f8e1907060cfc03e812d0fd2076c83691612256450459d87a50ece0a6416182dd1b6e0be40e285c704aa18ac3168cde8267014402d89b500622cbc535893b127214fc096c1e102d63ada090cbdb1975016e02d812d02420a140f78995035a325c60489aa824304b40f7812d0a763b344b2405b825a07bc886896480a3045c02d805102422a2c5df871b0269016e02d8051024206ac09981cb057604dc0b081a918d6449c89f8b85014a1a643aa8e2103821604587866112163f320e5c13702c21acc5c2837b05761d4c3aa8dab1c8e38847bc8e39047a032c48f41ab951a016c0288121026604dc0b081a9066a31ac5c280a50eaa38843d082bb0382160459f86610502081417d86991b923f32099cbbf0d1a0a12090c05b00a204b4099803115ca04dc0188335224e44fc0d58121160106ae0b081a9102a43f42a58f16826704cc0c04195857a0e2c3fe822d064d04ce099868d028504ce099813702c206a40188335224e42343aa89ad1c422bf40e088c50b022bea099c17b0a76160c09b838b20c6421434c913e80a3045c099805100b6065414287e515150656099805100b606540d5833f03562a2c0f5821a835726d44c98377035644b40e641958266072c1bd833f11fe14fc15d823d032a1df41e39177039f1bac2a841aba06606aa0cac37b067e0aec0ca41cd98da34541d88d08839701444bb4133830a014602d811702661c6c0f781cb039a2efc0288a1b12f507360f7897883971c6c2c3837b171a3a7c32f8bbf0d5e1a548314133a0ae04ca0b1c4d70b3210040b14133806225b202dc05b0266072c515917f0265072e38d81cb026a14ec7668a1c826b05ec09a41cb8e3605ec0d8cbbf00a104ce099818180622a02099c05b030a05ec1a18031022e161c09b817b20aa296c2ca8539066a04cc68a8c4514b22ed429d8181148a3b8c36881cb118a131c52a85b31a16160425a81b114a610e42258d7b01d630320e5c0310a762eec52d859914ae199c68884451b321a6435e861d1511060629d8587071606020d8c1ad026e1d5c3ae87610ab23a8c27e908c8357110469340ad9b2e02b20c7c3b50766321a09ac28502ae04e462841338d663f0202dc05b0266063c09a8a2a832b162c0b786e1047a22748358d7522de09e209acbc702d607840ca82850afe0e0c19f8fd1171601f48a18ad515922b443598134832b07840b5853f0b163a241c1833f1fb2076c7e88c951049063e02d818580622a92099c97700b7045c099805b006207bc51041638c5626142d7405b81ca050c0f78031025a1acc02d832f1f362a02096c031154d03960f1816b0b0e3a240f7803101ca078c0b58e89006212141df81e3118204b2072c3951ed641b407380e5077e244c825415f8d66199c0af83f10a9d057e35985950c561f641f88c74826b050434f862b09d104ce099871b0576254c1c381e9078104ce018905512b1046e0f48c86814f14d4764862b05ca1b02033c3ab075e338a028cb65050900c60188051073a019c03dc17b00c3072409a405180620cdc02887ed10021ef41ee813280a301ec36980670062046c0308051066e28cc450889f0d4a45643b186650ce645f41ee82b70f6a38840af8a4f035a3c94053814282bf01ec3699159072e019c018817b073a046c0f980611cb20a2436e413380a2045a03dc067006205ec1ce807b0237018408d87ed10021ef40288031066e072a08dc031106615c40d3839502ee32240288337039a1aec55987d509220efc352866522fa2c8c1a7910b074a029c3da90d50285029e5ec8051022e00c419b8067074a1ed43db87b91c4220348ec8c9b205a1a3c0958ddf07be2ccc59e408b981a338c12d8caa80c30144018833700c21fb440087bd0266022c08d80610266029c045c6d30fda20043de87f71c4215ec0288031066e022c1cd8c89074a1aec8ac8ab302ee20cc248866b077e15840d381b3112607040e1824b028604ac05283511bbe24b47a884d509662b1a099c06100620cdc099815f1f6e058c43f8a4282c70184099815f014f00c43b280a682bf1fb440087bd00620cdc04583dd00a200c45628f45159504ce03087ed10021ef40288031066e0d1464480a702370f7451740a7806201843f688010f7a1fdc3d08e210af6014419b9023026e063c89088eb02be058c6c981bd03561a74014811704b60bd40fd82c90f3e221c394406180a200c419b80670236018436980a7148223dc4798ac915b6456455988330cca19ac579856107ba1ed43dc8e21101a3c940a183510df224b43288b0515d5029e03086d3073a0144018817b00ce04dc8ac86730cd60efc09981f31466227c61882b702ae029c1a8892c8267456433983bf0cd619941cb86bb006204dc028833700ce05dc41984910ac2069c755814306a21be4496865102660adc053c031026e14e419b8067074a0aac41387b50f6e14140af81631c421f7c0de8029014e3b240358921124637d2099cad315a218ac4058b0480c3046c030803100ce04ca030c185106615842b882b700c10616028803100ce2b547a28ace80c300c429c833700ce0e7403088970329046e0338c8914550146018817b00ce0e7402881f300ae06c43f688010f7a) (ReplayFast.packedGroup 6 0x4d609a8109021a161c2db4135826a071e2c38eec826b058c09a85870db21bd408b85b50dee17fc5b88cdb038e32ec12a8c1d0206041c2db41c796922fbc6198dc117b6368c68a8c511a7205fc7748946826b2fbc0b18345049a04d460e8103020e03b4060826504e6071c6998c2f07ce336c69f8d2b011227ec3c48238826b04d415ac10f190d04d609a89ce80870ad42278d3f008634aa178c23d014a08cc13b803521ca34aa177c1f519750b2633f8d38846709341a2823d19b6021c1198dc301610b0e4668c2e856b11442298d33084a34aa13dcc2f051a3302122cf0d1a29081618f8522826b362409a8d3283f735041508c2e839b370469541cb821634ca09ac451089e04d20b1c16313aa079c6434163839607345bc85871dda07ec72f820502c609148b689f713da3d642ab8406848b250c4a48951128e23ec25a894b098e34ca102c93d1372270c10283730da20cdc48042058c5626f20fdc5871dda25144dd89eb03f6449c50141fb8b0e0fec4fc41cd870a26dc1c08d2713ae0ddc4e441cb93aa161c2da416391ce27ac1bb8a02826b34fc1f28d2a824326dc5cc89c88237370c11a407d92ba3e244c6405b9762119c6d7405180620144126805b02f601f45e78bcd024204d40ab8bdd0e16137c2c5816315ca23dc08d8e93008a11247098d571c3e049465d8d07035611d46f48d2b0dd200ec2f88d42835709345c68d3f1a3e3d3209ac12100fa016c0288c51027204d40b18a8a830b0afc6924135806204d4571412180fa016c0bd8051049a04dc62881570b16048408d804502a6355c70f81251976341c1708d152296347c69281438206321a08dc24d183a046c8aa82bf21810486028807d00b605ec09b8c5102ae058c0c2411b849a34fc3798261024101f603e8a8b0e360602055c24d1aea1be47198ca480fb014402d807d028602ac0bd81570b16093438e81ab0dce1bac08d8b69008a11d42328e1f0a1245da08dc14300a2093402d807d01561c740d591550dd61b9c0bd81570b162ed45aa904d0c8a4524796892d037a003c01f90830a1e14440e581cd09a22d240718e67022242f41db91b9015e046c60641cd8dd61b9c22e86b706be0ba41db902a839741345de8115076e1ffa0dec1531c3e45120d5c05b02f6055c2c58bb500a2093413d8e93008a054c70f812503562f0c5e886d90db6432c08281b1807232020d5c24d16ce32940d582450d6d06ae21f8db31e5a1c0a0a1c05100b601f409b81ab0362310409b814303f631340e6825d04be094c2c68c3b039636420d8c05100b601f405541ab849a162c0558c41040a093412e825f18762fcc7a88c6f1bbd02ae15f871c80fb05ec12685870e3602ac0ab8bb500fa06c413d80a51d2646dc09b81bd0ec23a8c3ef8031066a31ac8168c5b0c561a640d541b182f6055c15a81b102f60cd41a18c0c836305ec0ab824d16620cd40d88261068632aa0d8c3431a1d02ae2c38137015631040d8814303f607361268c4d04ba097c1298c3b1b2230fc0238c6f012a35d486541b1849a2cc46f98c3b0dd6097462640ab826e07340a181b103f602aa0d8c137020630c2055c24d1b2206c46aa80ab015e3d4475c8d61050631246258be1187a103471e41cd849a2cc40e682b5820e040c6d742ab98c62fd412d8c5884f7093453d88111786091636c8e328437303465582551995081662686eb1bbe3c6c7a88bf304b630ea0fdc6eb0d3e313a03ec53b09ae161c2cc86e70dd647e45d88bff024611c403e41cd9be61bac0d84163849a2cc429d85831b12071c1f78105021e058a0e5cdd9187d06c661d8c4d04c22fca0d5ce1714a5029e1c1900a80b7029c107805a82c709340d541338dd62da208dcc1d17fa0ee417788110dd6362a072c6bd10f9016e02d8976814f061402dc05b00a2029c072858703de1c6c08d8c09177e26041428eed12ea25fa08dc71b03de161c0d48c09177e0a14776905f192e1a7c4d140e58e3607bc072811b12a9039638d81ef0361029e02d805101ca06a405381330286415c018897d192e2662099d057049a14ec26b85870352166401889990ca6160405781c30eba2e644c486d919a2307460b86eb23f2198c32181b717fd029e053814320ae06a40188eab12f9029e1268031166243744be8133018602fc05389890db2058a053c6b300620ddc5cc87ad102e1d74053881d132d058e29d8ead00624374425827b09ae161c2cc858513361b846b98163132e2f643498f3b11d9058e29d84af02c504ce86e884b099a14ec1f7827b1e72265c29a862b1fbe262436c8585133609142578c1304b632c2096c1252139039602d8051006204b42a180e50b0e07b42d98143094a04cc0e58a3714aa0504295869f015e325c3298f6e8397014402d9045025904ce2c3854301ca07b42d984a5028600c47488f7d0266150c7be80310b0e16cc2528e9103962b840af8ade83971acc20a8f9a81cb150c01881ed1b5e129453491b101c9071665b8c1904aa335a0d5c811209a47e46dd40e581ca04ce52b815f14a504b6018895912fa1acc096899d02ae27fc2bf869f1c3213a43f08e4703ce38fc4c48c51189e1b4437586ff0cee3132096c5870062079c6d784a50aba46dc1e9899b1332265c333843b22e501f6321866280b7016c561807d03de261c03e871b036101f601890571341)) (q (ReplayFast.packedGroup 6 0x19ec6a087731b7a372c07a8c2f00a600dc0588cda81eb32ec67c825d17de00b440d87731b960a9c59b8cc081630a6c1108cc0808702c40b18042816333e40588d3901ea1a2469940f58696010a058c0b1008607341758b511a36336c12682751a56307407a8d3307ce100409a40f5839a02c40218b5104ea307468d8d2b006a10ac13240b199f202c4699841f016234cc67c81c7039902c665d8cf90086040460e90c1006602c421580f51a7102c602181cd0202423c1a78d2a808707345f780b1008609c41028c1d040e34cc15183a31b6a34aa102c60304e23ef46a0826f020e34e40dcc67d1a65010e0588bef039a32ec1038d330086307416181b91a720814200840d1a5617d41cf41b997de081c6998043183a02c40e682c319760bd40dc8d2b0c021042102c5f71d862dc46608cdb180a0912021c2071a6602c40e6827301da08140218d39086218047de847e808730bc69981cd008637fc6a08d1d090e12dc5074207856a02c20dcc02d0b1e30e2058ccf904f634cc20f827b1a6633e40e6820717de06e41198c1d04f634cc1518cf9005207340fe824d04d602c41d28cdb0e7634ac0438dbd078e3f1c11a8d410c261b546b142a39b8234ac227840b140909ee5f78233183a06e40e6827b080243346a582f884f72fbc67c8233183a00a40e681b90c0637041328d391dd20f5c39f80b11f7a0fa2058c24d04d602c40438cda84cb30740e690cd19b6352c04380b10e7636f411a82459cd23502119c1b919f2073413a8e95216608141328d33040e10c44148fc707ea08cc3208ed48467180c0fe8cc4840f37fc22b420597de010c13282331a6506e667c8bef179a2f3c65d827b080206e460e90c10546101c695877b10f6439c8788d390be6109c20e8d430c92314477582ed1a2a0c7410241b997de09ec1fd84011976081c69c8431009206e41268f531a4906e601681b91871081e0e685f705ee100465d802d179a2f3c2298d2b037243a410385f31a8619246288eeb05da09120dcc77b0e6e06e21fdc40119f232ec01681cd0812307486082a31a56108c69c887b07ae1dec39f83fa881333e465d802d01de30bc58b87310e66372c3ba84091a7230e479f867f08963492204ccbb17ae1114695824d03e909ee13d8d330086102425c8042846708cc204c4b7140909ee5f78cf9197600b40e680430b4209ec60e90c10c6634e4250887a84f72fbc11c80ef185e09ec2268d3884f7014c11c8d2b19761114268824d04da12140fa8cdb0ee602245a341cd839a058c69f84a71a66106413d8409094e34cc69f85fd0cf21e0c6a0445181ee321a13dcd3f04f630742538d3308a2010c25c8a04894f0ad40e6440984f630742048d3e839b34fc67c8441039a0d2c5f741cd894a09ec60e8d3f19f2097c25381cd08020be62458413185d073613d8c1d1a7e0be40e644a7983a00a469f8cf904be32ec7bf84a18ef61d046ee8c2f091703e4643427b9a7e122c08380ff1a6609ec137841884f732ec13d825719b60a24249c6791a81122e67c8d3f04ca11020dccb17037111fe33e8d40838f1a040e344578d023502229cecf00a606e2226ccbb17de014c67c802d1a563ba458b8ecf0e6234946e58f3f0cfe112e660829b1a81111665d8cf90bee2f5c3318fbd1a5619146a085f519b634943bc90ea85ef093417b44418d0e34ca21dc6831a65109614c8cc0883f1a2469c4417863629d213dccbb082e34ac5f7802d0ede1dec39b827b0bf610663418d3884f72fbc7d8840100d6014c02a827a882f32ec5f7840b089a15f220ac28f1a81101e0148406882700a46ee8fbb162d103660e8bef0c0210042068411997609545b88cda881b3074161802901621cfc39a840d185e0a346298cc0881b397460e440997de00a42008cbb04c21dbc3bd84078e820fee39b8b4501610fa633f8d4087cf307469983df219a352a1efc44f006a0f7c05d85bd0bd21cec69c8dbd05d60f9686f8cda87c3180c1388b4e81eb21ec3bd87411bba03d461743df806a113c7fd80ba87af1cd433f806b162e35041e6c05516da30ba1d2c401074a34fc01a8d33089e02ec39f873b0f8a36f41e885bd21be433466d43a5806a097c22985ed1b7202ea151cc1d006a32ec86081f51d9e1dec00282a2874709c41e6904908610e8639f877721d10e7e22790ec872710241e8436d99b6021c11a4135810e00d409a82f50e7634e46de8327046a35021a7cc1d006a32ec86081f50ef61d046ee8c2f026a03d46994135826a02ea1a5c10b190d0c9e3098da285f730740148cbb218217d484c80ba85f334cc01480430b42097c22980bb0e761d0c33d8d4109a212142498c2f00a6021406942f58812113c178c5e921d90b0e0438085058508e63008fb08467103c2058d3914f234aa0e3ce451a8106e661780eb190d010e02189d482c70424643413588a2113c69f908f1a55010e0e3813504663bb42dc84cf0b0603f46998c1d0086273a09ac1c7026a33e40b18bcd179e161c36c86f5022e1bdc2ff86630c8619140dc8c8f180508ce0e38233183a03f46434233838e04d467c816305e208e20e3c1c704660bd460e42f78cc6191469242f5826a33e411c8265820a321a11ccd330d121a043438d391a8239a469f4233826a058c05282330b0e1b6437a86f7022e17fc6dd8d4a84672fbc014823302c5) (ReplayFast.packedGroup 6 0xdc69f80b11a7202ec60e828f1982183c1478cc1052a30bc1448cdb0c7209646e840bb84460a3c660843b089211a405cc8c71a5502c669f8037000a010c309803b198202c460e81b91b4602ec00280370512336c12c80870086112401480b88373010c0028037007633040588c1d1a7e112465d8261023a3e8466d411d800a0a2401b40bb97de081c214847c816334fc1378cbb0512336c12b8613052a30bc3df87730ede07d45f78d051a5500ee01b828f000900de01d8d39000a02c401b83e104e2010c22489371b6a30746958ee905860bc201dc005016200dc1f08bef0c0609c46a08043089209bc60e82191b6a0b0c014804b1a56314401d8cdb0c7602ec66080550237046c3c0808e823707e41e28dc50f861c8c11d83d5023a0d146a188051a0d02ee6fc80b0807700dc058800504de30741f08bef008611241438c2f0c6610041194037816235040028043197602ec08d8d39006e30bc14381b8806f32ec08d8d39006e33040588d41000a010c22491070f021cf43e1803b183a0b0c01980b2807717ac224846f08ea34cc695803b072500de6a0811b1a7232ec05d80b1008600dc0dcccdb04aa307423781b8823702ec65d80b11a82001402184491bf2330408d8cdb04aa307423784751a6634ac0e3822381fe2fba0e3c5f5007601542058c3721f1046e0218005016232ec6fc8cc10bee35042248287185e071c60e82c30066046a0e3c0430b1a00140588287185e08046a08bcd179e11bc2328dfd1a66126c24f8bc107ee0d6c36c84871a4e37a41af8a17137e0dd464389fd07660c8a05dccbb022e02c46a0800500861124126827304ce307466d82c30c763e4c05b40b19a82001405880bb049a34fc0d58b51038d06ae69f8cbb04c203fc60e40bb8162350469f8005017606ac66d8259183a09bc0e341ab97de34fc0e3800505063304021844904de30740148287185e021408dc0b30f2a1cfa05dccbb1a8202c40218d3f04c2307433c8d3308da06aa058cd411a7e02c40e340b780663782058cd3f1a8200140218449016209bc2fe8c1d01762fbc7c38cdb010e08d43c78741016d02ee002826f183a010c22480290176098c08b40bb9f2e336a05cc563017102c66a08d3f01622fbc8ab86791a6502c665d85ef1a82001402180bb19b602c4224828d185e1e2c32a8790817717bc01b80b19bda330201bc283000b33e40028d33083e02ec08d80051a6602c401b8b51049a09d47348c1d080210a41ef8d2a817700146998cf9083e32ec058811b0c7e010c5e68bcf0bee184c05d90c11a4a0a8423284771bfa08041ad86d90e1e1bd46c18d68817733e402180b1023611241118cdb048a307401980bb0e7e1cec3bb8dbd1ab216f475f42458c26112423a8d2b0afa10047334223823602c402184490446307401980bb0e7e1ddc39382a1185e0a6c2838cc08447080430985f70c7e2f345e7846508ee37f41ad82a10e1e360c734411b800a34cc22b8cf8800b02c401b80050082180c08d81cd849a086208dc0b1000a180c021846f183a119c69580350892046c6a0863f039a336c04380b90e7e1cec3938dbd046e16fc1228223198109160fe861d054a130438741cd806e00140588603008209ac10c411b8162001401b804308de30742338d2b006a33e4224811b19b60bac164411b810e046c05c40058162010c23784671a564304002873f0eee0bba002c0051a8202c4021846f218230742338d2b006a11246ee80b9185e021c0e640058162010c23790c1183a119c695803508920bbc3b9877b1b961d046ee80b9185e00140438cdb053243e466040b199f234fc0588684839b0a8466d40b1806e02c469f8cf9039a1104103c42b064d073667c8d3f02c719ec6a040b19a7e33e42208d3f01620a0465d8cf904ba045a058c101006f33e4021844917de00dc0b180b1039a34cc49b8c1d1806081c69c840f046630bc14c8621198108ce01480851cba3eec059420797de010c67c803702c602c412681cd1a6624dc60e8029180611241038cc100aa1a046a082a1185e021405985930e7d081e322860303fa18641198eb91dea36d424d9149052e1784169870314ea11ea0e6c60303fa010c224846708de34ac60e8c03005e19140e68d41054230bc029808501661cfc39d87c50e86376c69c861301a6121414f870e839b010c2338d2b005e19fc69c8df91982015404787870e6e419403540b182c600dc5f78043089202c46998937183a00a405d873f0e761c9c39a8dbd039a081c69c840f1cb6104c1e64207808600dc0b18bef016224dc60e8029089202ec39f87270e7636f40e6820719b6437c2df823306923302119c6130c7e180c0fe82a71cd2360c110c2a50e1d081e0b1803704d6045a0e6cc1d17de35040478cc106da0a6408a40b180861124233846f1a56307401780bb0e7e1cec39387c51b7a376c69c8df9198201540478d410162336c86f85bf045102c61508c2f00a602c20e3c6771a71058e69f8cf90d0a00dc67c81358cf6350407ac5fd0f0500de5f78cf90086112465d802d006e03d460e90c105f634ac05d84670e7e1cec69987770e4e36f487485bb0b7a1a046a083e505420a6c6179103198103d665d802d089211bc23a8d331a5617d4205857d07a234943e58739162e01ac6178055084900de67c8d3f197609745f7802d1036))) (q (q (ReplayFast.packedGroup 6 0x38607084210a3e076a0fbc5890d59059e3398f3282c70e5c2a3411b94a600c44de40d38da21acc27086ff1ff2266a05cca2108b22a3a05ac1771005022606f8112800b0224228808917de30bc0698d33000a34e423f828f0512330405c8cda800b034c6998c2f0236350424380b501120af40b1800500620154550411b811202d415e86131cd218fc6ff84031a2619d2069c2b5011102e6207860f00a602d46d68621052e1e1c60e82050e6e32ec016806a811f07240f9408980aa00140188aa50112122c69984b101c62a82044ccf917de001401880b5185e014c044808f1a7219fc6a0863f0536187405c8603126e088460e8c030cea1214138408f811e02265f78c2f00a633e40028031016a33040448d391e7e1a2433f860f0f0e34cc6a082290e6e0934151846f126e3ef465d8601005a3ba40354089816a391467c8c2f1a8202d42fb8bef00a601540028031179e2f3466091070d0218443c38d3304521cdc3a3824d04f6022432286630b1a11bc22e8c1d05620214003836f06b6034c0688ef91f72199c3698b2e811302d466d81fb011211bc08d40b9997633e4002803119b6349487982b90b7a088a02ac2bf19f2015405c8d39050e33e45f780b91a72015461783e919f2014c00280310c3a0a6c1528cdb011207dc67c8005006202d4301893704e6059c2428264850f0a9c1f44271810a09963cc82b883ef349465d8db1187102e602a808f9bf202d202accc117de09940478d3903ee350402a8c2f050e336c05c80ed183902e600282c3180a0d7465d824d015e36d405c405580aa441c15a87871a661cdc20782ea83ef0a545f78055185e07dc699840f20e20baa0fbc107183a0b0c5f78055016a07dc310878708023ba43a384670237034c24284d0811f09945f78cc100aa02d42fb828d050e336c14a8d410c76023c69980ed183a0b0c0148c05197609c410c8db5009634ac628844f0235023e05a828719b617dc0028031020e30746028cbb04e23ae410c82df0096314464383b31a2a05fc047878506710a3605a85f704ca33045f78c2f051a350415a8d33090e015405a808f0f0e1cdc3a382eb01a6102c04482c31a56336c7808c1c851b02d42fb82651cd20a346c182bb1f790a36309863f070a19d2132ccc117de33e4169828d1a8218443408d33059233e402a8005006202d42fb822901de059e05a8d4b2182059c132428d99820b4c5f78cf9016a0a7c69c860f051a015400280310453204c11442eb816a396c0358c1d005a24dc65d42d397de33e40028031016a30bc1698d390bee0a7c6a0808f0d021e1c6e58d330e6e1e4c13d82b90c6209345a4846f08d6352c13290c085a733e40028031016a3cfc34487871b9634cc39b879305720a8c49b8105171e3492151c24d17de30748608e5d1b6a3ba214fce4501690a5e224840f00aa02d40fb88c70f0e34ac39b84751cb63072146c2a11a4a24dc601427b8802108c58b802f1a5507ee002803119b6300c0fd425598520954613426f84de2f7a110c61d03fe19cc110426b84d6220213acccf187e138c66c42738c7e07f4301870e84df2f9c12a8be484d700c448b426787920f2c24e426584d619148638219001a3cb48a483bd06163a7a131cb911766096c5a9426197e630442718c1a84b32fcc1718c0a848b2e946038b52847732cc60a825519a508de6568ccd04aa303a11ad08117e9058e2fb8aab22f22d2a05acd3f046e33e411a80b50536058a11bc235050602d211ac005006234fc05a8cdb0c7208d467c91c70cf6350415390f3185d08d611a8cdb1a7e02d420a86390cee19e469c8d330c320a341378da3185e307420084230112096469582370f1217b211accdb1a7e32ec12b823504f2045a11accdb1a7e32ec12b80b5022e09fc20a8679020e34ca111c7970eee43aa103c1f3190107ee3df87c083f303dc6404143821e320209ac103190102d605a8d3f19f21a1405a8cc11a7e33e409a8bef22ae110209ac633080234fc67c8143022e04d469f8cbb04f200b43b787730ef6372c39b808f162e07ea0a1c24d04be097460e8b5d197503ee2b0905c816b050c60e8cc11a7e081c15f80b517de07e4086843b1a7102d6014800500622a9411182350e621ccc39e87c30bda34ac6da824d04c6336c04387bf016a30bc25b80fb1a6508d602a8e5a844710045d342079982050c60e8d3f1976098408b827f1efe1dcc6e58287040e01646174207851243e46a041f9a2ae03d42498d3283eb15d414241c78abe1bea0dcc55f1f5504762b08fd48177332c6878257195502ce0598d34816f02dc65482e3187502de17082ed188502ce659825719a5020600a800d010102c67aa81dc8087097469a403b98b2097464040378802102c53c8d28806704146404005800a00dc058803301ea34e41f08bef0086112449b8c1d058600a41478cc100aa00ec2338d33081e02cc7dd806a8077010c2248005006e02c401983e117de03d469c828f01723302019ccbb016200dc0028043089200ec5f7811d19b603fc60e803304aa02dc39f87771ab207d42f58d2b1a7210a4734403b997602c402184490076330405d8d33023a336c0dc8c1d04aa02dc39f8727166d06e602a802d089211d469585f5081643841e840bb997602c4021844908ce11bc6958c1d0bea047466d8255074202da058c043000a) (ReplayFast.packedGroup 6 0x1acc17682df015a032c19a8ec710ea1a440ca8a0501f212dc68540cb906e251c25c90d70fea1f5c72384971296038c0ca40ad8db20dec0c088ff0582021c5dc900906060bb416f80cb160e0a142c5884517b214f40c186eb05de35cc072812f0159032e298883706f623fc2d08691175a06544a482212006032c8498ed31295060e2c586d90dea0ec40c14303870a275a176c1eb05d90bee2c482c685f312dc4f742f781c6286217ac4c517550bc629f8dc91e9644bc163412182421fd2177cf4b20fa0a02176c08722850bae5868a1085b730ec65784e3197102b66cb8dd5004a0d9c16d80ac85a70c5c0928310858b021c76c42438e362252069c2c107020812043c087070a0b1419d8050810f0e1416280d3010e0cfc169824304210b4e4b5833b04810b26521876512c90b160438385067e09ce4e489d722fe09c649f9127136d090e19d8087070a014400482410eca2fea120ca7f1afa287a108c9791c9e254a0d1c38500a103c601a805081b70024028408785820e141a2824d01b60cfc80a837b067608140d484d7168608f483186910aa22474786831b0dd6196415483c101d603c407c80e3092a19d46e4860b0862082466e8c231986021c0d141c38a621fb43fc87df1ffa3e7c0e142058e3607c41e040db86fa1b6416088ff1b0208f48318561036e0b241db833b06360aa407180db077e413c39684951b9240fc02581f483f703040a98f1a83c324fc4ea84b31399077602680cc83530a140d4803514562a2c34689768387408c4bc41a9927e275c4e3880f13a900fe01f81bc8303007c00a800d003606020c1d0851b9a420a0c0c8ff048505ae36c902882970a0413e82111c05047e2c6860481af18cc8618c7e806b0a1408f8b9f006a226c142811f01ae406409c8968823f0a1406b815b0012287206bc03506f60cec7848fd11cb20a6c3808efb045a092414c8379221d02d615f9008806b0e1401a406780ce345203ec1eb172900d6142807d016a047c01a815b15b900d60ad86b311c223941c0803501ae25ea01ac15b04e635743fc8ea30fee363471087f51b5606a429381390a5a05847bc8fe7006a139a08fc16b050a01f408f80b4806b1a6c0c1900f010a00d472e411f9aba1fdc71086f112d500d601a87310eb61d34162811e816b01f40048a1e80fb0a1403e820f016a357472787f7109e480205ac1ad09a600242bd859102961b440c080b51aba1fd4723855909c210e48018a3c83031acc00480b512aa09cc51c407d80fa05ae0f583410fb901f603e8285202605aa063c0c5018d05ae7278978818f1a943308241018e0a0413e8211047e17846b980e482cf1e9c19c41658dce3ee203ec1ad050a002403e8e2312c901f60d6857b0da2164414284d31aba1fd42ac84390ff21f3c3ef87f71b1a38847238009040a1b4435984e11f1e257c33290031556038c4ad807d173a2534764414b801202d452140e18e1203820a0c2031df90026822800881cf0e1c83c40d380120cfc0fd80e7001207841c18e5102d6059c74480d281cf00240f0816b0706076c728906d067e3f440738e8901a9039e004814b050a35743fa8e4703c205ac1c181db178e039c0a08a8c829700240b581e1067e0e0c0ed906d1fa203540f0816b0706076c596814b02c9059e0f0816b0706076c836833f1fa203520b2c33f0a4244d20a2cd251a3e43020a0ca7f09c22a1a069c15b050902d60a08c608013322406986d30faa199435d817702ca45fc0188009026e38ec3b287f50fee1fe43eb8d8d0fbe3a8c19a9017134a316c2818aff0d32135c2c5827109662be470b853d1e6e2bec7888afc8013034c8bf8031131206b40048ab3133500268bf803102ca14c42bd80d302ce1fdc6c68e19133a162c3fd880d0ff21f3c71087f50fae002436987d50cca0e640bb86bb0922167c25880b503ba070c0528181133214bc7888145132d06064268693132e0fc4315882c82cb00248bf8180827f042c21640d3a2fe20cc0d380d31c761fdc710857b1d7a00240c040d381be00c48bf89a1001225f42bd8c8910660e544c48561034e15bc36890971d561fd43fc899d1c8e034c7c784e1094a19944cd900309462e744658997233a1434364400982ee00240b283990d7612444198ab30ac204fa0b2c6a502ee00248bf857b0b4200c438e839510660b246238ba90d3205944cc884d13420a8c35984b718c903366e080cc82cf168c0b342c98ac23aa2004d17f022e05dc4198561034e15c416486a50af616847118e3b0fee38840e091d9025600243558ed510e6377c38e9137078e2c8a164c03122fe25b2161cdb506050aee14d82991de10ad60c78dea854f0ee402a417584ce05d213dc6a704f50a96536886c847311d411c416d82da054a151cfd111390a7e00d8c92802f137400b4297872a26ca14ac5db0d2d09ce71d87f91d461f3c3ef87f71b1a1fd42998591097218ac764853704e5035607383bf01a90a3e3718ff6851b12c425b89af118a26aa143c10f0206047213dc3e31bbd09c613884b915f109ce269813909ce1fac202818284e312c425b8afd1d8a2bea0b3d09302cd088e1ba822284cb220c0188918845311cc6f842238f661eec6d58e470a9a152c5cd41679332059c4cb42218e5625220b3c5a509623b144cd416382c6059c1df4205835a224a0fdc1e1060d)) (q (ReplayFast.packedGroup 6 0x5bc2c58e890ea21dfc1fc81ed09a1002e0a6858b02de02b476e833f1d12004c008800b03da1b941a8871c80171dfc0a68edd0b1605bc29f80ad067e3d2c83e800f14da002c6db8eeb022e034c4e3400b822e29b40a6858b02de02b419f86d90dee09ec29f80cf1e9641f4744877f002243047de80d3138e3bac18c831b00160d7c07b82b281a700c460e80af153d033e2c5816f015a0cfc5b1400b8b161d443bf800d001614fc27783c7108e1b8436c816f09ae1adc06785e106ca110c18f8fee819f17341fc8446819701f408b807901960cec19f838504e6063c01a858b00fa43fc06780d3027600ec06b82b518b21bac05a8e1716d24142069c0350b1601f487f8144819f01f41d983b70289032e8bf80d3019e01e407480ca81a70c0c067c0cf070201f408b80e9006a162c03c807d0fba0ee406981330d5604f4169812b028202d440841338b1643fc0958db3016a204408280bf1f9e092c319864b1a6102d62c584d70dce37f405a412b8b16135c8268ca50a3602fc37586e708ca068478d40d38b161fb43fb8e2101a643fc0958c99028204cc65241419b6602546fe81bb1c662d9c35b412b902241343758ca72291034e2c584d7027a178c001812b01a6029440881652099034e2bd8bcb037e06b450f40b596aa3ee203cc38506f623fc03e80b500f20cec3808d171cb23c246c786a501a60a6c14c8efb06f2390a03cc0b506f601f488890a31ac2085484f8eb9008e35d477082bf00f20edc08882a10b5501e605a807d0fc6085410b827b202a168403c81a8816b02d419d82cb061e0c4409586990d561fc414240b580fa045c0a580b506f616847ed83b30281052e03e8117016a40540a5833f0b4206a20a5c0b5076a0cfc1bd814b02a60dec19f83b502961b642d0858b067e0cbc03e803b0dd605440f04153876e1b6403e813b00761bac06b81518c8a24b201dc3b7007504ee1db832f056a316412d87ed03861fdc17987a2816b02d432d8151006a0a140ab89c714221a643f8813b127d054632d807d02a6045c3ee82bf0dc2162c1bd88ff0db201f40a582470492054449686f9030618cc28891410906039416a835f04562c64720872d226e011403890bc82a7196c03e81170fba0afc370858b09ae0dec47f86d9202a01f40a5824704920544055892d0c66054c0c190c30a16450485e835f1bd22da20a9c6330af60ba48428a111e6a0b5429281530b4e01143fb90bd1c423cbc6cf41518b161bac3538811020a03ac13385e101ca144483e8d728297162c1b1904d194a0b543758de51e35050686080fd000904fe03e8116815b14fc056413d81a60b0c8a041378532120a01dc03b056904c659a8ce2824304fc21940d39b6a0c32067c3811d7502b60a69196810f01444f3407d85da0b0404380a7070a02b4069807d158625dc54c9127145502b642a80ac819b1bac18840ad870a02b403e8050818f1c5c02840ad81a6275403ec0ad0af6033c09b80c700fa392409e407d818e04dc04382c100fa033c1c280a7015a0bb409085311ade393c04687f71c420e0406640c7810e0b040678385014e02b401a82ed00fa048409b836f0fda1fd47238131027a1b442708f8f0cca1aac0a08889144e031c07185e3055e0ac40a881490fa504f604382c1014e287a066c087006a1aac0a086a505822124063813d0bc614440bc817302a245dc455904f206a03341ed823f030e08b41544137810e0b041c280a7145a04dc05682c1010e029c1c282ed0fda1fdc71087f51b5601f406781211df23fc442f815d027b021c01a86ab02821a941608381018e0a8c07285e31fd6052a09bc2c1010e029c1c28a2d026302b41608087014e0e14176807d019e04843f682c1010e1fdc710803502620dbc35581410b1603143308b73018d04c68fb85e282432a3450e8e4f048225ea056c30305da0b0404380a7019e04c4056830305da0b0404380a7019e02341388942815b0c0c05682ed0582021c05380cf024204c613889b882430dbc7e8837710de031c17c812121e9033e42a807d019e00d4160808717720dec47f90090b1605ac0db813101d60bdc24a8b830dd640fa098c8b70329033e42a80ad938e01f606782ed00fa02b40048131026e1d9450f41378dfa00241088956826301f406782ed015a393c6be896a819f021c05a80ad006a0bb416f82c1010e0dec0c0407d815a01f404380cf172a06f42d08385039e1d9402a828d0395033e0de807d015a00d42c5857b00120b7c16080870e2e1fb409b81cf0fea1fdc3fc81ad0eca0b2471081c1025604f409880cf05d61a640b640cf82560a3442e88590f52029412684490cc22314706827d135e269c11880cf13ca154c1718352839f00244ca8d7d14a104de3f687f71c4215ec0e78137204226520e7c7ed0fee3884298857b0012243c4e041bd810e02d416280ad006a01f416f82c1010e0ec40c0c69102d608f40db81cf0db2162c16f8d7505d607ec0de903f092905b62bd88c912f101f605680350b160b7c160808703d601f438b8e0f044205b418381dd058e1bac0c043078a7e021c03c896682db14fc0608967028e05b2110c2c10b160314330818185e20a020b6c12b0012029405e816d0a62243a0b6c8a5115205b2056c0ad06060b0404380a705da032e49f89b7224e2722056c37b11fe0b040438bb90606) (ReplayFast.packedGroup 6 0x329423a801904062fe437582e70e160bec0ac4019840207fc00c8385057e3d1c07182a8803300641c288f880330064420836f006a1c6c479808d0706222a01ac07d022e08040fe81848047157c83a401fa13e085402380a88033032c00c89e7003200c40d18ae48033161c0f7854303da156c86e85b31dfe1294263809f006227a44ef89e318e22782009c0350046007c01a80cb002600d40118019121a016c5368d170d15016e0d18034803300d401180191142004c1c2893b224e215c53680508033006401ac013078e016c01a8031111e0024132834d1a6e078c2ad814f01b500d602d80130b160efc1e4887110c2466443784210aba00d443c826510ea42b43fa8e4717aa0354442405b8026016c0568d3700c102b68e0801280b72194018805b0d660724009858b078e00d402b899f122207cc13282c70af6067a02dc91b0062221201ac01305ea0efa011c85100272194018899f00b6035c00985c900460994447891b122a15ec3f68e4f0a62056c3fb80cf11fa23a46c682cb067a123449a402390ca267c00980230bbe01f408b8035015a0efc2eb85d10b92130426289290cc642cc31690b10ca602bc612405b8032016a00fc0cb1105006603e83bf0026175c01183c9003e172400c842106fe42cc33182bf16de02a202dc05b04ca15741df405b81ae004c011801f0032002444287cd0aee002429888711aba3d743fc886f0fbe016c105886a81ab176c2ef85c90a52004c01185df01aa0de206bc6d323520efa069c33d14c1033e01882650012018444740ad85ee099a054ca7b15d102761368f52807300e46408c5f0626318a04cc27f2142045a02fc38b1cb1017611183751acd016e3598ee4802f094c6698cd90d7e332a00ad1c102de1b4c05683970da6123c35d859d002a466c0b7912517b214fc8e0805b0016162c26b8b810e1a0d4429482c71c2e0a5402e841b2152017c04e801680bf002c35d859d002a466c36991c100b605bc892835117b2123c29482952152135c29f8b810b160b1c20d805d0e1a026400bc0171552045200bc19102250056054805b14da135c29f8b810d7616740b7801707fe152402f80150f3a0e6435081db175e06446db8edc802b135c29f8b8100b60ffc02f86bb0b3a365400a816f0a92005c06791c10b161b4c3868351072e4564163832b0322034c0dd86b71abe118c22d811281a71b4c2c586e1164647e437c40cf8da614fc6c38162815b17742e58b22813f2b7c573815f15c1025e460803110c5016e005805b012e027c09485d30ba208b41c580ad0c2604bc81a91fb004902b61fa838b045a135c29f816f1e76159c2b286bd0c460a241b4409f80b605bc536809f067e02b40a38381225502b619f816f1ca60eb4072409f89ae14fc0b780971e76089426b853f02de2f3c79d409780b60afc2c585d30ba214fc005809f12ce437404b870d0e39025e536853f00b6027c056800b0b16259c17886bd02de135c04b86330cc208b406785230c462e5c144878d022d033e005858b0a7e027c277816f0d7a016c4b38a6d015a025c330822d09ae437476e86e90c660bc42e985d10a2e186c1fe84711baa3ee4002810901e6394c15983191dd6430c69c40978dee15a404b81c6815b040c07f8e74813f29b42c5816f0d7a173c29f84d7013e16d405686f70aca1b6430f80ce815b162c04f85b5028e29b40b785d30ba21af42e7800b015a08b481a80cf0db20e2c051872d1dce27ca067c16f22a60ca48488004815b016c15e8b48813f016c15e85d10b9e170c0b7809f0dce2d2459190dd0e39027e02d8a6d0b160bc42e1800b015a166408b81ed23b636bc62a81070dca027c85040ad8ba2173c2e1816f0b1602b43728b230e3902b67c086f88143288401889b6812f04340878bb680b71af42e785cd001605bc29f8a6d09ae0284152805b045a0cac19480971e76148c08b83fd015a0d5463b40ad8ba6174429f858b09ae41346528239058e13bc37481471d81025e35e816f045a0ca4195811716aa2d9c28d83551bf9016e19f8b6301420a9405688df015a028419f84d70a7e05bc79d86bd0a460ff402d82a50b16025c36c86e51a3e02d204bc0ad0016028426b853f02de1af429183fd054a174c2e885cd0b16025c0128129049602d66528116815b002c050833f09ae14fc0b78f3b0d7a148c1fe805b0ba617442c586e9015a08e404b8a7309dd02b6050833f09ae14fc0b78f3b0d7a148c1fe805b0dd60a94860811680b70a942e1858b1dba0b1c0a381911d4e045c056805b08ea3f2486080b5071a1c72056c5d30ba2384c40840a1814201f42c580ad0aca2d82056c00b09ae14fc0b78f3b0d7a148c1fe80a10ba617442c580ad050209e404a8025028e03144b340ad94da162c17840a194da162c178866100fa002c0b7853f0b16135c050826d019e0b1c0568818819f028433086bd0ba61744005816f0a7e162c26b86eb179e3cec291896707fa051c82740a18cc209dc050866100fa05bc29f858b09ae3b7416381dd015b3cec2b282250de90286005858b0dd61ba45e7809f8a7e135c0b783f901421af42e985d11e76148c2b9896707fa027c539400b8a7e162c0a68dcf1dba002c05680cf05de1bac8af8004819f0af400540ad8016053476e86a30b1605bc7448013002214fc0568d63021e0bba056c4d70a7e)))) (q (q (q (ReplayFast.packedGroup 6 0x4f42b78219039e0c140ea8f5b01b2058a08bc1a1022d09066df91b70e3905062e6843f028106ce05f81b30d51013e0fe802502c6013c23d401f849a007a04dc24d013508fe12686b8847b093466340ad849a02b211cc24d1b4d045e44c8116845309341144145849a0512118c24d19fd08be1268b5a845b093466841838306045a0b6c16d022d08ae8348116844f09345044091849a0242112c24d1aad088e1268c98803b093400e40dd849a0372110c24d190508761268b48843309346374217849a0a7a10ac24d1f7108461269148841b09345a7420b849a3d420ffc24d1e5907ee1268e3283e3093447741ef849a410a0a6c14d022d07ae40c811683c7093486541e1849a2d420eec24d1ac1076e126909e839f09345ed41cb849a3a4a0e3c24d1c09070e1268db2838309346ad41bf849a08720dec269022d06be12682148193093406441ad849a092a0d2c281022d02f605e81168183030408b41a18cc2045a062c0c5022d067e1bd8e58832b0eb4692419190aa045a0c7c38b02b60e2c89d4167974a2ecc1278b90815702ac04a8034827b161c37c41319cc609d412984551a5101f65e78de880f301f408b8013014a4304009813100fa045c0528263102241345ab871b0dd61bb43738fb9070a004c03c82b513aa01441658310826301f408b80a50026098c826881116ae04f438d86ed0dce04c47dc835f06aa0e140c480790322005a09ec07d022e029400990c0826301f408b825b014a004c408871b0dd604f400b813105d104f6009831102630edc62c401781962a2a009c07d022e06840098bdb0c0e428c5a78b5b05be005c38d86eb0262348c0c7816704be313409e8bec82cf01f408b8d231b6a0e746208ced17d205fc0ca81670f8d065667985e50bda4194678418f8342004c00b86eb00fa181c5ad81170262348c38d8b4f17b62fcc5ef813d82fe083c0c741318026005c375807d0c0e2d6c85186ab1b4a068408b83b9075e0c9482d4017857e005a04dd1491a01005e00b807d0026181c10c800d16b6045c04d91491a95026e00b807d0026181c10c800d16b62d3c0548e330dee161c02a401783424022009c01700fa36d400986030432012c6ef800d034204c47658937022e0a140d282cb2291005e00b8081870a035200bc07d0026180c5a78db50432012c6ef8285054e15d2009c1fd00fa1bcc78f808116b6170c2e285c7002e0ee41d7809b0db2004c6ec8368813701f408b8cc70361005e03e811701022d6c2e285c30b8e026c6638b5d0342065456680171a1e1afc69a409b8de607f403e81170db235d40098dd903620ec477040819e3e1bcc098807d1b6a045c15f80810762026c36c8873044e067a04dc2bf00fa36d408b809b009604f204dc2bf00fa36d408b809b027b377c0cf409b80fa0afc05482190b8a092c3798081076204c40d0820f216a162c09e4081857e02a40d0807d1b6a0eec0d6804b04321714796809b010106b66ef81f4826301f410a87e3042e09ec84f8da71b6a045c14282bf0261068e36c807d06d641820d0c07d1b6a20d435c81a1213e369c0d141a180fa20d46da86b91bbe068414282fd06fa29d474f83b70ae9068603e88351b6a1ae46ef81170342003402381a322920a140d283b30ae906966518e6304c2094461f84e3199d068e6ef807d022e1bcc1da819e834301f441a8db50d72377c08b821918ae171430183b5076e06c4663819f82620a120cacacd035e338a040c01b041e04440aa8bd90101064604689d4815b36d484f8da70159063e06589768263398c130825f189a34a42718d3c80db01f40c3811680d334bc658825d19dd009e03e8117194a204404a8cff1c0a03240138049030e03ac082806d026201f408b80551962309c5f28c3b195e0edc0344131997a2a1425b8a8a80db01f408b8187031e01f408b805517da31346168d2f1a520edc029840b0bea04c41068b4d00d9063e03e811704ba30ac6208ced17d233bc15a806980d205fc09841879902316412e8c62830b2f7485d411f8c96035a009c013023d039e00980e68163004c0584183802606520c0c013162105b600982cc82d7004c14b416580263bca0b1c0131c25057e009890682bb004c7aa415b80261cb20acc013071101de009807682a7004c3b1415180262c8a0a7c0130c8d05360098b1e8297004c1174147802635ca0a0c0131f4904ee0098dd48267004c83c410d802610da083c0131dcd03ce00988aa81e3004c76f40e98026365a072c0131ac9035e00985e0804b004c01240d581ae275c06b80d5065e090c4e686b303e23b243ef87d913a2131c6e340d781aa2efc19d80f081ab07c43ee40cf8196275205ac481020e11e2056c1b92081010e659804319e1007e3cd801e813f0a7408c408d85be0142033c7e7163a12bc59440198032025a02dc6bb03fe080c1cc8177065900d613c80b4803300d400c8067075e016a033c07d022e08040fe8ca51a4a07f410183ab013d016e03e8117040207f41018cbb1a0e336c69282e1049e0e9c0334035806a08041018363117500d600c807d022e08040fe8203006a016c0468ca904ae340c5fc83b5013f1bac174408d80b60064100820306c607f41a381a5076a349a02dc019040207f41018cc919420b8466583b517f100d603e8117040207f465285d9040201f408b81fd209a) (ReplayFast.packedGroup 6 0x747ba81571c2e0612058c2bf027e02b40c3802720de07fc3758315002d02b6052806d057e04fc49b80ad075602dc0ee82fd0b8a182411e870314ea37640808478815b04fc04a83bb0302078449b864b0b55029603682bf027e06c46a2893718b10276880806a80db04fc15f8013055501a62e281be80470564011403f8026009e15f8027007e1bac08f403f804e1bac01f40438d061a24679403f857e01b409f803f057e007401a80950192012407581050762009c34a80430bf202c464f862e807f0ec4013869504060afc09f803f006a2d9c06d809d06c20d7c11481690282010c2fc80b102ba186407582b0808704fc15f804300d20edc05281ff041e079407e80b50862103c4e68aaf12de288c673853302fe243a04ec2bf007e00d404a813f01b62d9c0138203047a07ec0a081a7024e06ec0e88e071d1607a4065869910e60a144ea877112ed00fe3758026807737f41b08de8804f02740f2803b004e00e401f813f033600742c484d7057e11d42308b550dce15ca01fc0270dce00ec013801d0b1239ec28584f3027e00e40cd820f013a0edc1d884d7057e02b46f48215026e0454165803e813b009c00e803b041e0afc09f80c7013a448a063c475055502762c484f3024a0bfc6f282aa8077009c15f803b013a031c1dd8519070600e2063c027003a027423a846508ee00ec142820f027e031c01c8dfd06c2066c5be813d0ae647d40ed40c78756009c00e809d08ca11dc01d820f057e04fc836812b033637f41b081d6813b00ec15f809c8077083c38d8027027e0edc0fe80c700760c5a063c1571422032c06389e683fb079401c419b8ae2159c2b5856106be085201dd0b505960842013c13f00760afc01a811f012a04fc38d80ab0b1a071c5088317004d007e81f84d702ee1f5400f819b1c3e2c3200fc01f091e008a0d4c4cb01dd06561998335128904e61078156822f307412f8d3e81df015c6cf4021954a00c44ea401184060044010811681cf12bc64840d599c60b9467040cf83fa080401a40b9817226c4050409b81362a9205bc22f027d029e05b916a8123192c31f8034811720cc0f9401d80260afc00e8fc90122191400e813f219a3c1c2fb85ff057e04fc6c590bd0d7e43041db808a812304fc04890cd003a0afc155409d855604fa048c01d057e004c7e4401d827e0074048803d01fa039c09f8091046203fc49b820c812324dc15f8091013a0ef41e1851903290276048813f014e0e1406a820f0072191404e8f07008a09ec5af81a881230afc09f820f0122041407780cf0a3219146fe809d070a40141028f07008a09ec19d81a8819f0afc49b8091020a352409f4091827e08746eb82bf019e08140488055076e3dea048c091019f0afc49b813f075214646a44091857e04fc1078205042e0edc375811923fe02440e380491bbe10c41428209019e324461a813919d1085e09f8385043a24dc1e080eb1a4a19146fe8f070cea1b642ff82b1082e1bd2106cd25007308343758038833f1bb43218f070dce37a2095cfc923ea085a01cc03902560cec18b412b8072067c1d58311057e3f24022813f02ce146c106821902560d641ab8de88257083c15f8fc9008a067c1d58903027e083428d81670255067e15f803907d6083c15f8fc9008a0edc481813f02ce146c106819f025704ac10cc6ed0dce089a0cfc19f0073083c15f8fc9027e00e41d882191bca3f8c1124219841a0afc3768218844b3f240e5812b02ad08667e48f1b042f3f2409f828507da398c13a824f05b5084e16f82e91bce2842106c2bf006907fe38c80d483b72dfc5b584e31711043628a851309ba0432031c50d0a22018a0ecc25517e107560d289dc839b19140c041b5836a34920cac13f076206520dcc1a500a227720dad1c71d2a352a043c0cb010d06ce14d8034834b00c44e341418b8a05020c1c20f20ad02c610080b0830307fc09f40e9871623fc0748367051e0b5c06b415d84061a5406b41558322060a09ec4dd042d047e40881a4822f055418a40d981b2070a086c0630049037e50882e902ae049484340db97222f1412e8bb281b30b2c38140b597da2fa412e8be48163184c08f40ad88d63a0a044c6bb06590106033803101b1007e020802301be19ac3378e2f191220cc38385610ade07f40a7801f1b9203140d084808083008c1cd80df03fa47cc14481b3219e010404481810a5208bc05686eb059e28c2056c47d021e07642b0856f01690226011839b01be07f41098603021a0a1c0584041a3e6433c0ed823908fa043c81d4023804647340118041027a045a020c58d004602b406d82b7004633e4011804101120f8400240898b1a07f437b86f31752471c0448e55017e030c0ae4117834203141158dc90371036e8bf81171402036c01181cd0de6180c0da81a0839b008c30381b5018a022411541b5841a001209ec1a1018a08ac04486f2822f45fc04dc009139501060208571106502262b6858d0dd21aac240911b1b7d0106011858d01be0104044859f0dee1bd4182809b179a085204dc1b507224182044c225001a1e7404d4041804606845d48832804745fc011804700821c740f384cd0111036606c8a15095e282a06cc4b90962281a011c58d00460f4c38e402384821c7408b80230c060732011c11703ce13342c685b30a2207f423e84790046)) (q (ReplayFast.packedGroup 6 0xce00480050dce197400080370d4a018c38e803300a5018e000805f1f9200ec01b823b0012001437584cd09ea41545d0867d038a0a4c05c823680b73f2401d8009000a1b9c37586570002132c70b805b21ba3a442a08011021210d41fa814e80b7002400286eb1c2e000401b805b002205ac029405b800a1c7400486e70cba000435280d280a707cc11a403b801239140048dd700c600140048001006e174c319805b007600dc0008009000a018c2e9863300b609143758e170996185430b8df90dce000c02980f700ca01ac159856f0e2233ac0b790b506422d7a029c4cb1d22044c029871c80d700dc0008009000a018c319805b048a132c373800300ca15bc3888ceb1fae051a032c24508e210bc2a285410115016e2658df90cba000c06180bf01fe03b402d810d033d018e00480050dce000400180371f92059c03180931bd218cc02dc6eb01864594373805902c611d46f18075085e150438e8e45115901660018123027a0c52004c0350132040c0044001800a016401c8001006e016c2d090dd011a065403280bb0dd6037a032d0dd00720d0a02dc05b000b00dc8538d250206414c00240639f9211bc01a405b8072018a02cc03900b60164031c0010e39016601b805900b700e400085a1037100e601c8081006e01660028d248013425401b4001870a00640008fc9006e00d436980930186051c00486570cba03c423a81670b3a37a42378059071e46541b181b705ae052c072861b0c2642fc1a18077031603ba02cc0350da6300469286eb0d6a0542004c0011f9200d43698f0f1c12002437590450686084a002c00501fe429a029c29108bd00ee084823480031aec3698037072e0a2c01d88c3072e1aec369828b006e00ec0b7808922c645643378e5f2352219c2ce801900b2026405880e509b60b640c68001025e08d408780411741000611d817b0032016c087819703162e845bb826f03b210041ec805300020084041873109622d1a02dc1a9022501661cb86bb0da60a2c01b803b02de02242ce801902060054096819d1d0a018c31980ef02c604f4059403b80320d0c465832b043605e40b98162806f068406280988067016c0a9402f951e00c44e4402d9b5e46bc8fa400983aa06940048ae48057066c01d4029a06e01147754007814a30b4014802d0132001c1418cbf051234ec60b8085156a00aa016c0070056001c0168bed057e12940148c17000e029461691f3219e34a423e844f08162a7c0188232805b0244003402b828634ba014c135000f00a469d8cf3000e047c34080331a5d001e0528029005632fc15680a5185a016467980291a76441c3c387370e8e1a0404f8d2f005a02ac003402d97c606f2003cbed014a30b460b8111010a001c02190f701a205ec047402b805237dc04f4029805232fc0158df71a6a33cc0148cbf19020a6c06380a8805700a40d98cbe805332040528c2d00b24404032802b020a047c60b810b17da00a40528c2d162e1004193402b80ca00ac07a811e805734bc03280a5185a33cc10f80cf01fa2fb403c80c5018202f401b802d196a06f42fe8cd50f7e1cc43c98001162e0ae4017802b1a5231340f5872122ba343c19881a501e605e45d1402d80b200b403587310e66372c3ba850680f334bc03c80fd17da32d401680650c26029461680590196027206bc5f902b9032e200840b1b5234a203ccbe300cb320469a806517da33cc08580ca80cb33cc0528c2d1e7e1e1c3a3873700b2019464080c7182e045408f80851cba353c00380d1080234a40bd81c91b82133403c40cb8d1234ba052c0cb03f2320407580a91a5e33cc15080a4819703e464040ab82163202048c109190101e610380439a7e1c5c69f8023057e04fc0558079053602a401a81051a5e010c5f18d3480f302ac0488d3f057e008c1d880b51a1e32fc03c810501d603f46978c2d17da010c8828d350f021dd40658cb51f223a5c69e40cb9bb20aa2055cd3f057e33cc0118d3b0d0234bc08280788123024403cc2bf00f2305a048cd3f057e33cc01180911a761a0405540919a7e0afc6798023012234d4063c689015704146974091857e04fc30980ab0cea2f8c04840ab8c260afc09f80c708da12f46b483270155031e3098d3f0b1a10f401184790bf603ac7c1862c814b1a0469d407d814a34f2022c1cf008a1bac8604045839e17fc02286e90dde01f410e8f07018e191428d822681270254049851b02ce37a203ec6ef0dd21bac0e78d25040202fc06584dd024601f2065c0cb0b6a041c00240cb9bca3b548fa40c789b6059c100864501ad00e601c81e50045018e07680ff00c502d61db80228163375c04c40ad822e33e2052ccf704be306a04fccf31a6a19fc69d406d88ee11d473d850d0841008e03680a5057e008c01f8519126e0eec04f906f06761c6c00b409f857e029403680230a3200fc00e846f04020114056811905ee048c8308dfc804702b403680a5012a080415f813f030e2dec0238dd9041e008c5be80b5018e0eec0c080b10c9a193c06591f5024605a404f40cb8b1205241ad90ae818f04fc04a820f008e0c2470f81c103c6379c0d140b580da029415f813f030e376402387dd016e433c0d7823f03ee07d2058c13f039a06040e08186815b0afc09f80ad030e1bac09f806d014a0afc05681870a320eec05881931bfa) (ReplayFast.packedGroup 5 0x28842ae81e707a62a8454e8633233a039a004c001000e001401884cd0dfa43744b685870b42025c8938a8f01462b640468a8102be017c1c582cb0a2205cc0bc814701b206241f7804f02c61c4408e804d0dd60c52003c001000e00240028031154e4674319800d0b061c543698ed50b6a0d0c4658d0c801b000454e8a9f096a2a8c1e7871509ea431434c8d4700de131c5504009800200140188aa70a82133c38a915e800f00040028031154e001c38a8d76800f00040028031154e000431980050062467454e8b2b099a2a842578d2c800b397c4eb800520aa26da002c001139620ac0c1893e800737e472282b08003004c04082bf001200040028007000635b2003c001000a1b64168820f023e21cc8fa8007077a1ebc18086f2800f02d4013830e800b00041be83850002021c003800d041e04fc05a802714ea1c0c00282e9014e047c0ab84eb1e2a072a003c13f1a4a001c5e68bcf218200a4015801c801b008c1e0400799f2001c65d400986fa0002003c25d000d0006009800d016a00240008027001e0c3c00b400f857e00d409f811f047a02545b380db019e008c0e381e51dc60502006c2bf0002003409f8b5900850036000813f057e471c056823d0b8a02da004c001027e0b7c021800900aa00340ee81aa801b06d467c80ad04ba08f401e80691975002616f8019027e0afc05a8023001200d408f80db16ce009c05382e9012a08f40e381390282041427580fa801302d415f804305be04fc1058009037e07bc2e3800d22a60b74110801b01522b34064813103e20a12006c2df001206fc2e281ef001a08f456680d504a6332c1728cc8801b348c03e80d505ca097c605400985be00340078047009602a469181ad0baa0b7464e825f04b10016053804505d1000600e813f0b1a001415f86e7002600046fe82110386098c5aa8dfa800b00742c6813f057e004c0a2400180720002001c0b5007e0332000c0090cba000401b80050dd61b9c01d803308de11d406180bf000600b470b843100fe01d40088024805b00dc00080090cba001437586e70066000c016846f00b6018c63e806502c6037402040038006137402c819e80cb09ac02b84b90235018e2378c7d0082038427d405b817e030c2378003020603ac0b38199033e016402d81df03a60104237806d002205d202dc71d03e6382c0dd402d806602fc061800908ea119423780050dce1bac32e8001000600dc2c690dd176200b408181e702ce067c02c81bb00a747d4903402d802216cc2848059005a2d7c18a8f6103760c64099403380b600ec01b823b1f92001401990dd0e3a2cac73f80ef021e2e84033803100e1))) (q (q (ReplayFast.packedGroup 4 0x144b68097002a4564551866b0cde3864540814f02da2fdc54f4007800200144b68003013628840108aa713961fb43fb8d8d0af61fcc5478097000e2a8c70c81651501001e00080030136288401089cb0af62a9c3f98a8f0db21fb43fc87df0d6614c4002896d0252162c00587c90d321b1419780010db200144b6816f012e0e2c0c7815b0a3a0bdc03986ca800b0004001809b00f62882001c001000e0014018858700122a7c001896d0a863bfc0f685b3153a131c6388aa080070004003800500620034510817b00122a7c02b9127151e000c26380e3001e2a74319919d096a35442d68001000e1bf4002803100122a7c25a8d510db2161c2cc85a1012e055432980af011a353460f8a810dd608b4111893700a5003e07184c70db200242c3854120060fcc8bc856f088619c4074838b17b2462c38184c301ae35d2001c001000e1bf40028031001a28843599127151e015c29c816102f6002454f85870b42025c5508667095624ac54e8541099e04bc001805100020e2c0188191031202bc09d8a6f1fe62a8a001c001025e0e2c19788cb21c6064402f82cb03120a6414d82830ca602bc690813b1aa6000c61080490241003600080050062002454f8587000e15741e98aa1153a46743598539095605f2004c0010b0e001401884cd0012) (ReplayFast.packedGroup 3 0x2464489c8801300040028031000e24fc1cd83370da60d140018171004220cc5598177115a15844e886650cd619bc258848921ea20043de903b0012271c1a18fa307ba342c3508fad1552274c08282bb1b6e007c7e2400980021b4c0028031012e05340a782b72172273a003ce7f0002001401886d30006008404b80a1235200548ac89d113a619942588d5d0fea20046d587d70f7a001c4e4816518e6271c4578154800f0dc48d189f502da0692002c001000e00144b68009002a2a8a004c001000e002454789cb000600843f687f71b1a00144b68e191c162a02004c001000e1b4c4e5800300421fb43fb8d8d1c42)) (q (ReplayFast.packedGroup 2 0xc0108533000a00c400389d7001200bc1b98d5d1e86169c4e98579139e002c4e68e170d321acc24c400b8002000c25c8020801300040028031000e275c001838b0012322405081f31c39002600080050062001c4eb80030042025c74d80a100ba05940d240078002000c003800900c20282004c0050062) (q (ReplayFast.packedGroup 1 0x2c6c00080050062002c004802f000e275c00180211aba3d244e98a6d0349002e0028031127e0cdc0008005006224fc00389d7001200bc1b98e4d0002) (ReplayFast.packedGroup 0 0x80050062001c4eb8009005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28883 : (runProg 6 (evenMask 217) (s28883,get4 s28883 0) p28883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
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
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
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
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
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
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h30 h56 h60 h64 h72 h78 h84 h87 h91 h94 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s28883 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5152 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1837,Z6959,Z1837,Z1837⟩,(R u113 Z2554 113)⟩,⟨⟨(R Z191 u84 84),(R Z4170 u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1147 u94 94),(R (R Z5342 u20 20) u84 84),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1994,(R (R (R Z7366 u16 16) u30 30) u94 94),Z1994,Z1994⟩,(R u56 Z2850 56)⟩,⟨⟨(R u72 Z392 72),Z4518,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1337,Z5712,Z1337,Z1337⟩,⟨(R u43 Z2222 43),(R (R Z7697 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z586 u16 16),Z4983,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 (R u87 Z1603 87) 91),(R Z6272 u16 16),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,(R u45 Z2338 45),Z3500⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R (R Z5198 u20 20) u84 84),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨Z1874,Z7024,Z1874,Z1874⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z239 65),Z4236,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1190 87),(R (R Z5375 u20 20) u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2047,(R (R Z7414 u30 30) u94 94),Z2047,Z2047⟩,(R Z2971 u62 62)⟩,⟨⟨(R u65 Z434 65),Z4601,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1392 91),Z5762,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u107 Z2240 107),(R (R Z7771 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3318⟩,⟨⟨Z615,Z5020,Z615,Z615⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6388,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,Z2435,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4070,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1072 87),Z5242,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 Z1925 109),(R (R Z7229 u30 30) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2712 113)⟩,⟨⟨(R u72 Z285 72),(R (R Z4274 u20 20) u84 84),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u72 Z1241 72),(R (R Z5407 u20 20) u84 84),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u72 Z2079 72),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u72 Z2079 72),(R u72 Z2079 72)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z478,(R Z4908 u78 78),Z478,Z478⟩,⟨Z1451,Z5856,Z1451,Z1451⟩,⟨(R u107 Z2273 107),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3378⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5067 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1675 u94 94),(R (R Z6580 u30 30) u94 94),(R Z1675 u94 94),(R Z1675 u94 94)⟩,(R u49 Z2505 49),Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4124 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,Z5279,Z1114,Z1114⟩,⟨Z1975,(R Z7328 u16 16),Z1975,Z1975⟩,(R u126 Z2780 126)⟩,⟨⟨(R u72 Z335 72),Z4425,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1309,Z5610,Z1309,Z1309⟩,⟨Z2173,(R (R Z7634 u30 30) u94 94),Z2173,Z2173⟩,(R u109 Z3150 109)⟩,⟨⟨(R u43 Z519 43),Z4931,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1510,(R (R Z6136 u30 30) u94 94),Z1510,Z1510⟩,(R u109 Z2317 109),Z3454⟩,⟨⟨Z809,(R Z5119 u78 78),Z809,Z809⟩,⟨Z1775,(R (R Z6755 u30 30) u94 94),Z1775,Z1775⟩,(R u113 Z2521 113),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z905 u20 20),(R Z5159 u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1849,Z6978,Z1849,Z1849⟩,(R u113 Z2558 113)⟩,⟨⟨(R u1 Z206 1),(R (R Z4192 u20 20) u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1178 87),(R (R Z5346 u20 20) u84 84),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2017,(R Z7372 u16 16),Z2017,Z2017⟩,(R u56 Z2859 56)⟩,⟨⟨(R u72 Z396 72),Z4532,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1347,Z5720,Z1347,Z1347⟩,⟨(R u107 Z2226 107),(R (R Z7733 u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3246⟩,⟨⟨(R Z591 u16 16),Z5002,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1608,(R Z6286 u16 16),Z1608,Z1608⟩,(R u109 Z2360 109),Z3517⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z962 u23 23) u27 27),(R (R Z5202 u20 20) u84 84),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1879,(R (R Z7098 u30 30) u94 94),Z1879,Z1879⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨Z256,Z4252,Z256,Z256⟩,⟨(R u87 Z1195 87),(R (R Z5382 u20 20) u84 84),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2051,(R (R Z7435 u30 30) u94 94),Z2051,Z2051⟩,(R u126 Z2990 126)⟩,⟨⟨Z455,Z4632,Z455,Z455⟩,⟨(R u91 Z1410 91),Z5769,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u43 Z2244 43),(R (R Z7778 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3325⟩,⟨⟨(R u45 Z622 45),Z5029,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1657,Z6424,Z1657,Z1657⟩,(R (R Z2459 u16 16) u64 64),Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4080,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1083 87),Z5260,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1943,(R (R Z7258 u30 30) u94 94),Z1943,Z1943⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z298 u78 78),(R (R Z4284 u20 20) u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1280 u27 27),Z5438,(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨Z2086,(R (R Z7579 u30 30) u94 94),Z2086,Z2086⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z495,(R Z4913 u78 78),Z495,Z495⟩,⟨Z1481,Z6008,Z1481,Z1481⟩,⟨(R u45 Z2299 45),(R Z7822 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3390⟩,⟨⟨Z724,(R (R (R Z5077 u20 20) u78 78) u84 84),Z724,Z724⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6592 u30 30) u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2509 113),Z3639⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4139 u78 78),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1127,Z5302,Z1127,Z1127⟩,⟨Z1982,(R Z7340 u16 16),Z1982,Z1982⟩,Z2827⟩,⟨⟨(R u72 Z380 72),Z4432,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1316,Z5618,Z1316,Z1316⟩,⟨Z2178,Z7647,Z2178,Z2178⟩,(R u126 Z3189 126)⟩,⟨⟨(R u107 Z542 107),(R (R Z4939 u20 20) u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1516 u94 94),(R Z6168 u64 64),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u109 Z2323 109),Z3460⟩,⟨⟨Z813,(R Z5126 u78 78),Z813,Z813⟩,⟨Z1780,(R (R Z6820 u30 30) u94 94),Z1780,Z1780⟩,(R u49 Z2525 49),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z927,(R Z5171 u78 78),Z927,Z927⟩,⟨Z1858,(R (R Z7002 u30 30) u94 94),Z1858,Z1858⟩,(R u49 Z2588 49)⟩,⟨⟨(R u65 Z221 65),Z4218,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1182 87),(R (R Z5364 u20 20) u84 84),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2028,(R Z7383 u16 16),Z2028,Z2028⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨(R u72 Z400 72),Z4556,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R Z1355 u94 94),Z5738,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2230 107),(R (R Z7738 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3262⟩,⟨⟨Z603,Z5006,Z603,Z603⟩,⟨(R u87 Z1612 87),(R (R Z6314 u30 30) u94 94),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u45 (R u43 Z2383 43) 45),Z3525⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1042,Z5216,Z1042,Z1042⟩,⟨Z1886,(R (R (R Z7179 u16 16) u30 30) u94 94),Z1886,Z1886⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨(R Z268 u8 8),(R (R Z4256 u20 20) u84 84),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u87 Z1199 87),(R (R Z5389 u20 20) u84 84),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u56 Z2057 56),(R (R Z7455 u30 30) u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z2999⟩,⟨⟨Z465,Z4675,Z465,Z465⟩,⟨Z1425,Z5789,Z1425,Z1425⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7784 u30 30) u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3351⟩,⟨⟨(R u109 Z657 109),Z5042,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1661,(R Z6448 u64 64),Z1661,Z1661⟩,Z2482,Z3613⟩⟩,⟨⟨⟨Z87,Z4092,Z87,Z87⟩,⟨Z1098,Z5267,Z1098,Z1098⟩,⟨Z1959,(R (R (R Z7264 u30 30) u64 64) u94 94),Z1959,Z1959⟩,Z2734⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R (R Z4293 u20 20) u84 84),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1286,Z5476,Z1286,Z1286⟩,⟨(R Z2096 u120 120),(R (R Z7599 u30 30) u94 94),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u45 Z3121 45)⟩,⟨⟨Z505,(R Z4920 u78 78),Z505,Z505⟩,⟨(R Z1490 u30 30),Z6048,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2307 45),(R Z7836 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3417⟩,⟨⟨Z752,(R (R (R Z5081 u20 20) u78 78) u84 84),Z752,Z752⟩,⟨Z1754,Z6640,Z1754,Z1754⟩,(R u113 Z2513 113),Z3656⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R Z4152 u78 78),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1134,(R (R Z5317 u20 20) u84 84),Z1134,Z1134⟩,⟨Z1986,(R Z7355 u16 16),Z1986,Z1986⟩,(R u87 Z2832 87)⟩,⟨⟨(R u72 Z384 72),Z4449,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1323,Z5631,Z1323,Z1323⟩,⟨Z2204,(R (R Z7655 u30 30) u94 94),Z2204,Z2204⟩,(R u126 Z3205 126)⟩,⟨⟨(R u107 Z551 107),(R (R Z4944 u20 20) u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1575,Z6216,Z1575,Z1575⟩,(R u109 Z2327 109),Z3467⟩,⟨⟨(R u72 Z823 72),(R Z5141 u78 78),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u43 Z1789 43),(R (R Z6892 u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2530 49),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z932 u84 84),(R Z5182 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1863,(R (R Z7006 u30 30) u94 94),Z1863,Z1863⟩,(R u113 Z2605 113)⟩,⟨⟨(R u65 Z231 65),Z4230,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1186 87),(R (R Z5368 u20 20) u84 84),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2041,(R (R Z7391 u16 16) u64 64),Z2041,Z2041⟩,Z2946⟩,⟨⟨(R u72 Z404 72),Z4572,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨(R u91 Z1387 91),Z5754,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u107 Z2236 107),Z7754,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3300⟩,⟨⟨Z611,Z5013,Z611,Z611⟩,⟨(R u91 Z1617 91),Z6356,(R u91 Z1617 91),(R u91 Z1617 91)⟩,(R u109 (R u107 Z2409 107) 109),Z3550⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4054,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1067,Z5238,Z1067,Z1067⟩,⟨Z1890,(R (R Z7187 u16 16) u64 64),Z1890,Z1890⟩,(R u49 Z2688 49)⟩,⟨⟨Z272,(R (R Z4269 u20 20) u84 84),Z272,Z272⟩,⟨(R (R (R Z1222 u8 8) u20 20) u23 23),(R (R Z5397 u20 20) u84 84),(R (R (R Z1222 u8 8) u20 20) u23 23),(R (R (R Z1222 u8 8) u20 20) u23 23)⟩,⟨(R u56 Z2066 56),(R (R Z7459 u30 30) u94 94),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u107 Z3042 107)⟩,⟨⟨Z472,Z4706,Z472,Z472⟩,⟨(R (R Z1434 u20 20) u27 27),Z5806,(R (R Z1434 u20 20) u27 27),(R (R Z1434 u20 20) u27 27)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3359⟩,⟨⟨(R u109 Z664 109),(R Z5062 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1671,Z6484,Z1671,Z1671⟩,Z2486,Z3617⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4117,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1105,Z5271,Z1105,Z1105⟩,⟨Z1967,(R (R (R Z7298 u16 16) u30 30) u94 94),Z1967,Z1967⟩,(R u126 Z2769 126)⟩,⟨⟨(R u72 Z331 72),(R (R Z4309 u20 20) u84 84),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u91 Z1296 91),Z5602,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7603 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R Z510 u78 78),Z4927,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1505,Z6092,Z1505,Z1505⟩,(R u45 Z2312 45),Z3437⟩,⟨⟨Z774,(R Z5093 u78 78),Z774,Z774⟩,⟨Z1770,Z6684,Z1770,Z1770⟩,(R u113 Z2517 113),Z3683⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z4160 u78 78),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1143 u94 94),(R (R Z5321 u20 20) u84 84),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1990,(R (R (R Z7362 u16 16) u30 30) u94 94),Z1990,Z1990⟩,(R u56 Z2843 56)⟩,⟨⟨(R u72 Z388 72),Z4466,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R Z1332 u30 30),Z5708,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u43 Z2214 43),(R (R (R Z7659 u30 30) u64 64) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u126 (R Z3209 u94 94) 126)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z4951 u20 20) u84 84),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R (R Z1598 u23 23) u27 27),(R Z6244 u16 16),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,(R u45 Z2331 45),Z3493⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5148 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1827 107),Z6933,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2550 113),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5156 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1838,(R (R Z6962 u30 30) u94 94),Z1838,Z1838⟩,(R u113 Z2555 113)⟩,⟨⟨Z194,(R Z4172 u78 78),Z194,Z194⟩,⟨(R u87 Z1175 87),(R (R Z5343 u20 20) u84 84),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1995,(R (R (R Z7367 u16 16) u30 30) u94 94),Z1995,Z1995⟩,(R u56 Z2852 56)⟩,⟨⟨(R u72 Z393 72),Z4519,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1341,Z5717,Z1341,Z1341⟩,⟨(R u43 Z2223 43),(R (R Z7701 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z587 u16 16),Z4984,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u91 Z1604 91),(R Z6274 u16 16),(R u91 Z1604 91),(R u91 Z1604 91)⟩,(R u109 Z2356 109),Z3501⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z958 u20 20) u23 23) u27 27),(R (R Z5199 u20 20) u84 84),(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨Z1875,(R Z7026 u64 64),Z1875,Z1875⟩,Z2626⟩,⟨⟨Z244,Z4249,Z244,Z244⟩,⟨(R u87 Z1191 87),(R (R Z5376 u20 20) u84 84),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2048,Z7419,Z2048,Z2048⟩,(R u126 Z2978 126)⟩,⟨⟨(R u65 Z437 65),Z4603,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1407 91),Z5763,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u107 Z2241 107),(R (R Z7772 u30 30) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3319⟩,⟨⟨Z616,Z5021,Z616,Z616⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6400 u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R Z2456 u64 64),Z3569⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4071,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,Z5246,Z1076,Z1076⟩,⟨(R u109 Z1930 109),(R (R Z7239 u30 30) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u72 Z286 72),(R (R Z4276 u20 20) u84 84),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1254,(R (R Z5411 u20 20) u84 84),Z1254,Z1254⟩,⟨Z2080,(R Z7556 u64 64),Z2080,Z2080⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z483,(R Z4910 u78 78),Z483,Z483⟩,⟨(R (R Z1465 u84 84) u124 124),Z5964,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u107 Z2275 107),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3382⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5072 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1677 u94 94),(R (R Z6584 u30 30) u94 94),(R Z1677 u94 94),(R Z1677 u94 94)⟩,(R u113 Z2506 113),Z3633⟩⟩,⟨⟨⟨Z139,(R (R (R Z4126 u20 20) u78 78) u84 84),Z139,Z139⟩,⟨Z1122,Z5284,Z1122,Z1122⟩,⟨Z1976,(R (R (R Z7334 u16 16) u30 30) u94 94),Z1976,Z1976⟩,(R Z2783 u120 120)⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z4426,(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨Z1310,Z5611,Z1310,Z1310⟩,⟨Z2175,(R (R Z7643 u30 30) u94 94),Z2175,Z2175⟩,(R u109 Z3151 109)⟩,⟨⟨(R u43 Z521 43),Z4932,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1513 u94 94),Z6148,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u109 Z2319 109),Z3455⟩,⟨⟨Z810,(R Z5120 u78 78),Z810,Z810⟩,⟨Z1777,(R (R (R Z6770 u16 16) u30 30) u94 94),Z1777,Z1777⟩,Z2522,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z906 u20 20),(R Z5160 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1850,(R (R Z6983 u30 30) u94 94),Z1850,Z1850⟩,Z2575⟩,⟨⟨(R u1 Z207 1),Z4202,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1179 87),(R (R Z5347 u20 20) u84 84),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2018,(R (R Z7376 u16 16) u64 64),Z2018,Z2018⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R u72 Z397 72),Z4534,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1348,Z5724,Z1348,Z1348⟩,⟨(R u107 Z2227 107),(R (R Z7735 u30 30) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3258⟩,⟨⟨Z597,Z5003,Z597,Z597⟩,⟨(R u91 (R u87 Z1609 87) 91),(R (R Z6289 u16 16) u64 64),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,(R u126 (R u109 Z2361 109) 126),Z3519⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 (R u87 Z979 87) 91),(R (R Z5203 u20 20) u84 84),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1882,(R (R Z7109 u30 30) u94 94),Z1882,Z1882⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨Z264,(R (R Z4253 u20 20) u84 84),Z264,Z264⟩,⟨(R u87 Z1196 87),(R (R Z5383 u20 20) u84 84),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u56 Z2052 56),(R (R Z7444 u30 30) u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u126 Z2991 126)⟩,⟨⟨Z459,Z4648,Z459,Z459⟩,⟨(R u91 Z1411 91),Z5774,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3328⟩,⟨⟨(R u45 Z627 45),Z5035,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1658,Z6428,Z1658,Z1658⟩,(R (R Z2460 u16 16) u64 64),Z3591⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4082,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1093,Z5261,Z1093,Z1093⟩,⟨Z1947,(R (R Z7260 u30 30) u94 94),Z1947,Z1947⟩,(R u113 Z2720 113)⟩,⟨⟨Z300,(R (R Z4288 u20 20) u84 84),Z300,Z300⟩,⟨(R u91 Z1281 91),Z5442,(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u72 Z2088 72),(R (R Z7588 u30 30) u94 94),(R u72 Z2088 72),(R u72 Z2088 72)⟩,Z3105⟩,⟨⟨Z499,(R Z4914 u78 78),Z499,Z499⟩,⟨(R Z1487 u30 30),Z6016,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2300 45),(R Z7826 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3401⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5078 u20 20) u78 78) u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6596 u30 30) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2510 113),Z3641⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4140 u78 78),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1128,Z5306,Z1128,Z1128⟩,⟨Z1983,(R (R (R Z7344 u16 16) u30 30) u94 94),Z1983,Z1983⟩,(R u87 Z2828 87)⟩,⟨⟨(R u72 Z381 72),Z4433,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1317,Z5620,Z1317,Z1317⟩,⟨Z2201,Z7648,Z2201,Z2201⟩,(R u126 Z3195 126)⟩,⟨⟨(R u107 Z545 107),(R (R Z4941 u20 20) u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1517 u94 94),(R Z6170 u16 16),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u109 Z2324 109),Z3462⟩,⟨⟨(R u72 Z820 72),(R Z5138 u78 78),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1781,(R (R Z6850 u30 30) u94 94),Z1781,Z1781⟩,(R u49 Z2526 49),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,(R Z5172 u78 78),Z929,Z929⟩,⟨Z1859,(R (R Z7003 u30 30) u94 94),Z1859,Z1859⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z225 65),Z4220,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1183 87),(R (R Z5365 u20 20) u84 84),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2032,(R (R Z7387 u16 16) u64 64),Z2032,Z2032⟩,(R u49 Z2902 49)⟩,⟨⟨(R u72 Z401 72),Z4562,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R Z1356 u94 94),Z5742,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2232 107),(R (R Z7739 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3263⟩,⟨⟨Z605,Z5007,Z605,Z605⟩,⟨(R u87 Z1613 87),(R (R Z6316 u30 30) u94 94),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u45 (R u43 Z2393 43) 45),Z3545⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1063 u23 23),Z5217,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1887,(R Z7180 u16 16),Z1887,Z1887⟩,(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨⟨(R Z269 u8 8),(R (R Z4261 u20 20) u84 84),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u87 Z1200 87),(R (R Z5391 u20 20) u84 84),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2060,(R (R Z7456 u30 30) u94 94),Z2060,Z2060⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z466,Z4676,Z466,Z466⟩,⟨(R u60 Z1426 60),Z5791,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u43 Z2249 43),(R (R (R Z7786 u30 30) u64 64) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3352⟩,⟨⟨(R u109 Z659 109),Z5046,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1668,(R (R Z6458 u30 30) u94 94),Z1668,Z1668⟩,Z2483,Z3614⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4100,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1099,Z5268,Z1099,Z1099⟩,⟨Z1962,Z7278,Z1962,Z1962⟩,(R u56 Z2750 56)⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R Z4294 u20 20) u84 84),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1287,Z5489,Z1287,Z1287⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7600 u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R Z506 u78 78),(R (R Z4921 u20 20) u84 84),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1491 u30 30),(R (R Z6066 u30 30) u94 94),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2309 45),Z7837,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3432⟩,⟨⟨Z753,(R (R (R Z5082 u20 20) u78 78) u84 84),Z753,Z753⟩,⟨Z1755,Z6660,Z1755,Z1755⟩,(R u113 Z2514 113),Z3671⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4154 u78 78),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1137,(R (R Z5318 u20 20) u84 84),Z1137,Z1137⟩,⟨Z1987,(R Z7356 u16 16),Z1987,Z1987⟩,(R u87 Z2833 87)⟩,⟨⟨(R u72 Z385 72),Z4450,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1327,Z5633,Z1327,Z1327⟩,⟨Z2206,(R (R Z7656 u30 30) u94 94),Z2206,Z2206⟩,(R u126 (R Z3206 u94 94) 126)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z4945 u20 20) u84 84),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1576,Z6220,Z1576,Z1576⟩,(R u109 Z2328 109),Z3488⟩,⟨⟨(R Z826 u78 78),(R Z5142 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1815 107),(R (R Z6908 u30 30) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2531 49),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z933 u84 84),(R (R Z5193 u20 20) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1864,(R (R Z7007 u30 30) u94 94),Z1864,Z1864⟩,(R u113 Z2613 113)⟩,⟨⟨(R u65 Z232 65),Z4231,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1187 87),(R (R Z5372 u20 20) u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2043,(R Z7392 u16 16),Z2043,Z2043⟩,(R u60 Z2949 60)⟩,⟨⟨(R u72 Z405 72),Z4588,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨(R u91 Z1388 91),Z5755,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u107 Z2237 107),Z7755,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u126 Z3306 126)⟩,⟨⟨Z612,Z5014,Z612,Z612⟩,⟨(R u87 Z1618 87),(R (R Z6368 u30 30) u94 94),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u109 (R u107 Z2419 107) 109),Z3553⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4056,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1068 u23 23),Z5239,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u45 Z1892 45),(R (R Z7193 u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2694 49)⟩,⟨⟨(R Z273 u8 8),(R (R Z4270 u20 20) u84 84),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u87 Z1229 87),(R (R Z5398 u20 20) u84 84),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R Z2071 u8 8),(R (R (R Z7460 u30 30) u64 64) u94 94),(R Z2071 u8 8),(R Z2071 u8 8)⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨Z475,Z4708,Z475,Z475⟩,⟨(R u91 Z1440 91),Z5810,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u107 Z2269 107),(R (R Z7791 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3372⟩,⟨⟨(R Z665 u78 78),(R Z5063 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1672 u94 94),(R (R Z6534 u30 30) u94 94),(R Z1672 u94 94),(R Z1672 u94 94)⟩,(R u49 Z2490 49),Z3618⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4118,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1107,Z5276,Z1107,Z1107⟩,⟨Z1970,(R Z7301 u16 16),Z1970,Z1970⟩,Z2770⟩,⟨⟨(R u87 (R u72 Z332 72) 87),(R (R Z4311 u20 20) u84 84),(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨Z1299,Z5603,Z1299,Z1299⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z511 u78 78),Z4928,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1506,(R Z6100 u64 64),Z1506,Z1506⟩,(R u109 Z2313 109),Z3439⟩,⟨⟨Z775,(R Z5116 u78 78),Z775,Z775⟩,⟨Z1771,Z6696,Z1771,Z1771⟩,(R u113 Z2518 113),Z3684⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4162 u78 78),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1144,(R (R Z5322 u20 20) u84 84),Z1144,Z1144⟩,⟨Z1991,(R (R (R Z7363 u16 16) u30 30) u94 94),Z1991,Z1991⟩,(R u56 Z2844 56)⟩,⟨⟨(R u72 Z389 72),Z4468,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R Z1333 u30 30),Z5709,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2216 43),Z7662,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z565,Z4980,Z565,Z565⟩,⟨(R u91 Z1599 91),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u91 Z1599 91),(R u91 Z1599 91)⟩,(R u45 Z2333 45),Z3495⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5149 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1828 107),Z6934,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2551 113),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3817,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z883,(R Z5157 u78 78),Z883,Z883⟩,⟨Z1841,Z6967,Z1841,Z1841⟩,(R u113 Z2556 113)⟩,⟨⟨(R u1 Z195 1),(R Z4188 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1176 87),(R (R Z5344 u20 20) u84 84),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1996,(R (R (R Z7368 u16 16) u30 30) u94 94),Z1996,Z1996⟩,(R u56 Z2853 56)⟩,⟨⟨(R u72 Z394 72),Z4520,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1342,Z5718,Z1342,Z1342⟩,⟨(R u43 Z2224 43),(R (R Z7703 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z588 u16 16),Z4986,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u91 Z1605 91),(R Z6276 u16 16),(R u91 Z1605 91),(R u91 Z1605 91)⟩,(R u109 Z2357 109),Z3503⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R (R Z5200 u20 20) u84 84),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1876,Z7027,Z1876,Z1876⟩,Z2628⟩,⟨⟨Z247,Z4250,Z247,Z247⟩,⟨(R u87 Z1192 87),(R (R Z5377 u20 20) u84 84),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2049,(R (R Z7425 u30 30) u94 94),Z2049,Z2049⟩,(R u126 Z2979 126)⟩,⟨⟨(R u65 Z440 65),Z4604,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1408 91),Z5767,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2242,(R (R Z7774 u30 30) u94 94),Z2242,Z2242⟩,Z3321⟩,⟨⟨Z617,Z5024,Z617,Z617⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z6414 u30 30) u94 94),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R Z2457 u16 16),Z3570⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4072,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,Z5258,Z1077,Z1077⟩,⟨(R u109 Z1931 109),(R (R Z7248 u30 30) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u72 Z289 72),(R (R Z4278 u20 20) u84 84),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1276 u27 27),Z5432,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u72 Z2082 72),(R (R Z7569 u30 30) u94 94),(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z488,(R Z4911 u78 78),Z488,Z488⟩,⟨Z1466,Z5980,Z1466,Z1466⟩,⟨(R u107 Z2277 107),(R Z7816 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3385⟩,⟨⟨(R Z696 u30 30),(R (R (R Z5073 u20 20) u78 78) u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6586 u30 30) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2507 113),Z3635⟩⟩,⟨⟨⟨Z141,(R (R (R Z4128 u20 20) u78 78) u84 84),Z141,Z141⟩,⟨Z1124,Z5292,Z1124,Z1124⟩,⟨Z1979,(R Z7338 u16 16),Z1979,Z1979⟩,Z2787⟩,⟨⟨(R u87 Z343 87),Z4427,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1311,Z5612,Z1311,Z1311⟩,⟨Z2176,Z7644,Z2176,Z2176⟩,(R u126 Z3185 126)⟩,⟨⟨(R u43 Z525 43),Z4936,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1514 u94 94),Z6152,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u109 Z2320 109),Z3456⟩,⟨⟨(R u72 Z811 72),(R Z5121 u78 78),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1778,(R (R Z6784 u30 30) u94 94),Z1778,Z1778⟩,(R u49 Z2523 49),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z907 u20 20),(R Z5164 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1853,(R (R Z6992 u30 30) u94 94),Z1853,Z1853⟩,(R u49 Z2576 49)⟩,⟨⟨(R u1 Z211 1),Z4210,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 Z1180 87),(R (R Z5351 u20 20) u84 84),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2020,(R Z7377 u16 16),Z2020,Z2020⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨(R u72 Z398 72),Z4536,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1353,Z5726,Z1353,Z1353⟩,⟨(R u107 Z2228 107),(R (R Z7736 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3260⟩,⟨⟨Z599,Z5004,Z599,Z599⟩,⟨(R u91 Z1610 91),(R (R Z6292 u16 16) u64 64),(R u91 Z1610 91),(R u91 Z1610 91)⟩,(R u126 (R u109 Z2363 109) 126),Z3521⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 (R u87 Z980 87) 91),(R (R Z5207 u20 20) u84 84),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1884,(R (R Z7141 u30 30) u94 94),Z1884,Z1884⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z265,(R (R Z4254 u20 20) u84 84),Z265,Z265⟩,⟨(R u87 Z1197 87),(R (R Z5384 u20 20) u84 84),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2054,(R (R Z7453 u30 30) u94 94),Z2054,Z2054⟩,Z2992⟩,⟨⟨Z460,Z4656,Z460,Z460⟩,⟨(R u91 Z1412 91),Z5778,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u43 Z2246 43),(R (R Z7782 u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3337⟩,⟨⟨(R u45 Z628 45),Z5036,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1659,Z6432,Z1659,Z1659⟩,Z2480,Z3595⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,Z5262,Z1095,Z1095⟩,⟨Z1955,(R (R Z7261 u30 30) u94 94),Z1955,Z1955⟩,(R u113 Z2725 113)⟩,⟨⟨Z315,(R (R Z4290 u20 20) u84 84),Z315,Z315⟩,⟨(R u91 Z1283 91),Z5458,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u72 Z2090 72),(R (R Z7597 u30 30) u94 94),(R u72 Z2090 72),(R u72 Z2090 72)⟩,(R u45 Z3117 45)⟩,⟨⟨Z500,(R Z4915 u78 78),Z500,Z500⟩,⟨(R Z1488 u30 30),Z6024,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2301 45),Z7833,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3403⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5079 u20 20) u78 78) u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1731,(R (R (R Z6598 u30 30) u64 64) u94 94),Z1731,Z1731⟩,(R u113 Z2511 113),Z3653⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4146 u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1131,(R (R Z5314 u20 20) u84 84),Z1131,Z1131⟩,⟨Z1984,(R (R (R Z7353 u16 16) u30 30) u94 94),Z1984,Z1984⟩,Z2830⟩,⟨⟨(R u72 Z382 72),Z4435,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1321,Z5624,Z1321,Z1321⟩,⟨Z2202,(R (R Z7653 u30 30) u94 94),Z2202,Z2202⟩,(R u126 Z3198 126)⟩,⟨⟨(R u107 Z547 107),(R (R Z4942 u20 20) u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1518,Z6184,Z1518,Z1518⟩,(R u109 Z2325 109),Z3463⟩,⟨⟨(R u72 Z821 72),(R Z5139 u78 78),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1782,(R (R Z6852 u30 30) u94 94),Z1782,Z1782⟩,(R u49 Z2528 49),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z930 u84 84),(R Z5173 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1861,(R (R Z7004 u30 30) u94 94),Z1861,Z1861⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z226 65),Z4224,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1184 87),(R (R Z5366 u20 20) u84 84),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2034,(R Z7388 u16 16),Z2034,Z2034⟩,(R u113 Z2928 113)⟩,⟨⟨(R u72 Z402 72),Z4568,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R Z1358 u94 94),Z5746,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2234 107),(R (R (R Z7740 u30 30) u64 64) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 Z3293 126)⟩,⟨⟨Z606,Z5011,Z606,Z606⟩,⟨(R u91 (R u87 Z1615 87) 91),Z6320,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,(R u45 (R u43 Z2394 43) 45),Z3546⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1064 u23 23),Z5236,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1888,(R Z7182 u16 16),Z1888,Z1888⟩,(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨⟨(R Z270 u8 8),(R (R Z4263 u20 20) u84 84),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1201,(R (R Z5392 u20 20) u84 84),Z1201,Z1201⟩,⟨(R u56 Z2061 56),(R (R Z7457 u30 30) u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u107 Z3037 107)⟩,⟨⟨Z470,Z4690,Z470,Z470⟩,⟨(R u60 Z1429 60),Z5796,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7787 u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3353⟩,⟨⟨(R u109 Z660 109),Z5050,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1669,(R (R Z6460 u30 30) u94 94),Z1669,Z1669⟩,Z2484,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4102,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1101,Z5269,Z1101,Z1101⟩,⟨Z1964,(R Z7286 u64 64),Z1964,Z1964⟩,(R Z2759 u62 62)⟩,⟨⟨(R u72 Z328 72),(R (R Z4295 u20 20) u84 84),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u91 Z1292 91),Z5502,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7601 u30 30) u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R Z507 u78 78),Z4924,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1503,(R (R Z6068 u30 30) u94 94),Z1503,Z1503⟩,⟨(R u45 Z2310 45),(R Z7841 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3433⟩,⟨⟨Z772,(R (R (R Z5083 u20 20) u78 78) u84 84),Z772,Z772⟩,⟨Z1756,Z6676,Z1756,Z1756⟩,(R u113 Z2515 113),Z3675⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4156 u78 78),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1140,(R (R Z5319 u20 20) u84 84),Z1140,Z1140⟩,⟨Z1988,(R Z7357 u16 16),Z1988,Z1988⟩,(R Z2834 u120 120)⟩,⟨⟨(R u72 Z386 72),Z4451,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1328 u30 30),Z5642,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u43 Z2212 43),(R (R Z7657 u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u126 (R Z3207 u94 94) 126)⟩,⟨⟨(R u107 Z556 107),(R (R Z4946 u20 20) u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1582,(R Z6236 u16 16),Z1582,Z1582⟩,Z2329,Z3489⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5143 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1818 107),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2532 49),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z934,(R (R Z5195 u20 20) u84 84),Z934,Z934⟩,⟨Z1866,(R (R (R Z7008 u30 30) u64 64) u94 94),Z1866,Z1866⟩,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z233 65),Z4232,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1188 87),(R (R Z5373 u20 20) u84 84),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2044,(R (R Z7396 u16 16) u64 64),Z2044,Z2044⟩,(R u60 Z2950 60)⟩,⟨⟨(R u1 Z414 1),Z4592,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1389 91),Z5756,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u107 Z2238 107),Z7759,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨Z613,Z5015,Z613,Z613⟩,⟨Z1625,Z6380,Z1625,Z1625⟩,(R u109 (R u107 Z2420 107) 109),Z3557⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4060 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1070 87),Z5240,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u109 Z1918 109),(R (R Z7206 u30 30) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u49 Z2700 49)⟩,⟨⟨(R u72 Z276 72),(R (R Z4271 u20 20) u84 84),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u87 (R u72 Z1230 72) 87),(R (R Z5402 u20 20) u84 84),(R u87 (R u72 Z1230 72) 87),(R u87 (R u72 Z1230 72) 87)⟩,⟨Z2076,Z7475,Z2076,Z2076⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨Z476,(R Z4904 u78 78),Z476,Z476⟩,⟨(R u91 Z1442 91),Z5818,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u107 Z2270 107),(R (R Z7792 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3373⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5064 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1673 u94 94),(R (R Z6572 u30 30) u94 94),(R Z1673 u94 94),(R Z1673 u94 94)⟩,(R u49 Z2491 49),Z3619⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4119,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1108,Z5277,Z1108,Z1108⟩,⟨Z1972,(R Z7303 u16 16),Z1972,Z1972⟩,(R u126 Z2777 126)⟩,⟨⟨(R u72 Z333 72),(R (R Z4312 u20 20) u84 84),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1305,Z5607,Z1305,Z1305⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7622 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z512,Z4929,Z512,Z512⟩,⟨Z1507,(R Z6108 u16 16),Z1507,Z1507⟩,(R u109 Z2315 109),Z3451⟩,⟨⟨Z776,(R Z5117 u78 78),Z776,Z776⟩,⟨Z1772,(R Z6708 u64 64),Z1772,Z1772⟩,(R u113 Z2519 113),Z3686⟩⟩,⟨⟨⟨Z182,(R Z4166 u78 78),Z182,Z182⟩,⟨(R Z1145 u94 94),(R (R Z5326 u20 20) u84 84),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1992,(R (R (R Z7364 u16 16) u30 30) u94 94),Z1992,Z1992⟩,(R u56 Z2846 56)⟩,⟨⟨(R u72 Z390 72),Z4516,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1335,Z5710,Z1335,Z1335⟩,⟨(R u43 Z2218 43),(R Z7666 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3211⟩,⟨⟨Z573,Z4981,Z573,Z573⟩,⟨(R u87 Z1600 87),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u45 Z2334 45),Z3496⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5150 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1830 107),(R (R Z6937 u30 30) u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2552 113),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z904 u20 20),(R Z5158 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1847,(R (R Z6973 u30 30) u94 94),Z1847,Z1847⟩,(R u113 Z2557 113)⟩,⟨⟨(R u1 Z200 1),(R (R Z4191 u20 20) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1177 87),(R (R Z5345 u20 20) u84 84),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2006,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),Z2006,Z2006⟩,(R u56 Z2856 56)⟩,⟨⟨(R u72 Z395 72),Z4530,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1343,Z5719,Z1343,Z1343⟩,⟨(R u43 Z2225 43),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3239⟩,⟨⟨(R Z590 u16 16),Z4990,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u87 Z1606 87),(R Z6284 u16 16),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u126 (R u109 Z2358 109) 126),Z3505⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨(R (R Z960 u20 20) u27 27),(R (R Z5201 u20 20) u84 84),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1877,(R (R Z7073 u30 30) u94 94),Z1877,Z1877⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨Z255,Z4251,Z255,Z255⟩,⟨(R u87 Z1193 87),(R (R Z5381 u20 20) u84 84),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2050,Z7430,Z2050,Z2050⟩,(R u126 Z2989 126)⟩,⟨⟨(R u65 Z449 65),Z4620,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u91 Z1409 91),Z5768,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u43 Z2243 43),(R (R (R Z7775 u30 30) u64 64) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3322⟩,⟨⟨Z618,Z5028,Z618,Z618⟩,⟨Z1656,(R (R Z6416 u30 30) u94 94),Z1656,Z1656⟩,(R (R Z2458 u16 16) u64 64),Z3585⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4078,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1082 87),Z5259,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1939,(R (R Z7257 u30 30) u94 94),Z1939,Z1939⟩,(R u113 Z2718 113)⟩,⟨⟨Z292,(R (R Z4280 u20 20) u84 84),Z292,Z292⟩,⟨(R Z1278 u27 27),Z5434,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u72 Z2084 72),Z7574,(R u72 Z2084 72),(R u72 Z2084 72)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z489,(R Z4912 u78 78),Z489,Z489⟩,⟨Z1477,(R (R Z5996 u30 30) u94 94),Z1477,Z1477⟩,⟨(R Z2294 u124 124),Z7818,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3388⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R Z5075 u20 20) u78 78) u84 84),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6588 u30 30) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2508 113),Z3637⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z4137 u78 78),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1125,Z5297,Z1125,Z1125⟩,⟨Z1981,(R Z7339 u16 16),Z1981,Z1981⟩,(R u56 Z2795 56)⟩,⟨⟨(R u87 Z346 87),Z4428,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1315,Z5616,Z1315,Z1315⟩,⟨Z2177,Z7646,Z2177,Z2177⟩,(R u126 Z3186 126)⟩,⟨⟨(R u43 Z530 43),(R (R Z4937 u20 20) u84 84),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1515 u94 94),Z6156,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u109 Z2321 109),Z3458⟩,⟨⟨(R u72 Z812 72),(R Z5122 u78 78),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1779,(R (R Z6809 u30 30) u94 94),Z1779,Z1779⟩,(R u49 Z2524 49),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,(R Z5165 u78 78),Z926,Z926⟩,⟨Z1856,(R (R Z7001 u30 30) u94 94),Z1856,Z1856⟩,(R u49 Z2579 49)⟩,⟨⟨(R u1 Z213 1),Z4216,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1181 87),(R (R Z5363 u20 20) u84 84),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2021,(R Z7379 u16 16),Z2021,Z2021⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R u72 Z399 72),Z4554,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R Z1354 u94 94),Z5727,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2229 107),(R (R Z7737 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3261⟩,⟨⟨Z602,Z5005,Z602,Z602⟩,⟨(R u91 Z1611 91),Z6304,(R u91 Z1611 91),(R u91 Z1611 91)⟩,Z2382,Z3524⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z982 91),Z5209,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1885,(R (R (R Z7144 u30 30) u64 64) u94 94),Z1885,Z1885⟩,(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨⟨Z267,(R (R Z4255 u20 20) u84 84),Z267,Z267⟩,⟨(R u87 Z1198 87),(R (R Z5385 u20 20) u84 84),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u56 Z2055 56),(R (R Z7454 u30 30) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R Z2996 u124 124)⟩,⟨⟨Z463,Z4673,Z463,Z463⟩,⟨Z1413,Z5782,Z1413,Z1413⟩,⟨(R u43 Z2247 43),(R (R Z7783 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3339⟩,⟨⟨(R u45 Z634 45),Z5041,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1660,Z6444,Z1660,Z1660⟩,Z2481,Z3609⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4088,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1096,Z5263,Z1096,Z1096⟩,⟨Z1956,(R (R Z7263 u30 30) u94 94),Z1956,Z1956⟩,(R u113 Z2726 113)⟩,⟨⟨Z318,(R (R Z4292 u20 20) u84 84),Z318,Z318⟩,⟨(R u91 Z1284 91),Z5459,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u72 Z2093 72),(R (R Z7598 u30 30) u94 94),(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R u45 Z3119 45)⟩,⟨⟨Z501,(R Z4916 u78 78),Z501,Z501⟩,⟨(R Z1489 u30 30),Z6032,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2306 45),Z7834,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3415⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5080 u20 20) u78 78) u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1742,(R (R (R Z6600 u30 30) u64 64) u94 94),Z1742,Z1742⟩,(R u113 Z2512 113),Z3654⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z4148 u78 78),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1133,(R (R Z5316 u20 20) u84 84),Z1133,Z1133⟩,⟨Z1985,(R Z7354 u16 16),Z1985,Z1985⟩,(R u87 Z2831 87)⟩,⟨⟨(R u72 Z383 72),Z4436,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1322,Z5627,Z1322,Z1322⟩,⟨Z2203,(R (R Z7654 u30 30) u94 94),Z2203,Z2203⟩,(R u126 Z3201 126)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R Z4943 u20 20) u84 84),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1572,(R (R Z6200 u30 30) u94 94),Z1572,Z1572⟩,(R u109 Z2326 109),Z3465⟩,⟨⟨Z822,(R Z5140 u78 78),Z822,Z822⟩,⟨Z1784,(R (R (R Z6855 u30 30) u64 64) u94 94),Z1784,Z1784⟩,(R u49 Z2529 49),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z931 u84 84),(R Z5177 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1862,(R (R Z7005 u30 30) u94 94),Z1862,Z1862⟩,(R u113 Z2604 113)⟩,⟨⟨(R u65 Z227 65),Z4229,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1185 87),(R (R Z5367 u20 20) u84 84),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2038,(R Z7389 u16 16),Z2038,Z2038⟩,Z2942⟩,⟨⟨(R u72 Z403 72),Z4570,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R Z1359 u94 94),Z5753,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2235 107),(R Z7747 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u126 Z3294 126)⟩,⟨⟨Z610,Z5012,Z610,Z610⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z6348 u64 64),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,(R u45 (R u43 Z2395 43) 45),Z3547⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4052 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1065 u23 23),Z5237,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1889,(R Z7183 u16 16),Z1889,Z1889⟩,Z2681⟩,⟨⟨(R Z271 u8 8),(R (R Z4264 u20 20) u84 84),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u56 Z1216 56),(R (R Z5396 u20 20) u84 84),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2063 56),(R (R Z7458 u30 30) u94 94),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨Z471,Z4692,Z471,Z471⟩,⟨(R u60 Z1432 60),Z5802,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u43 Z2251 43),(R (R Z7788 u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3357⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5057 u20 20) u78 78) u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1670,Z6464,Z1670,Z1670⟩,Z2485,Z3616⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4104,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1102,Z5270,Z1102,Z1102⟩,⟨Z1965,(R Z7291 u64 64),Z1965,Z1965⟩,(R u126 Z2768 126)⟩,⟨⟨(R u87 (R u72 Z329 72) 87),(R (R Z4296 u20 20) u84 84),(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨(R u91 Z1293 91),Z5599,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7602 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R Z508 u78 78),Z4926,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1504,Z6084,Z1504,Z1504⟩,⟨(R u45 Z2311 45),(R Z7847 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3434⟩,⟨⟨Z773,(R (R (R Z5087 u20 20) u78 78) u84 84),Z773,Z773⟩,⟨Z1768,Z6677,Z1768,Z1768⟩,(R u113 Z2516 113),Z3680⟩⟩,⟨⟨⟨Z176,(R Z4158 u78 78),Z176,Z176⟩,⟨(R Z1142 u94 94),(R (R Z5320 u20 20) u84 84),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1989,(R (R Z7361 u16 16) u64 64),Z1989,Z1989⟩,(R u56 Z2841 56)⟩,⟨⟨(R u72 Z387 72),Z4452,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R Z1330 u30 30),Z5646,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2213 43),(R (R Z7658 u30 30) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u126 (R Z3208 u94 94) 126)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R Z4947 u20 20) u84 84),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1588,(R Z6240 u16 16),Z1588,Z1588⟩,(R u45 Z2330 45),Z3491⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5147 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1819 107),(R Z6928 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2549 113),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3862,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z936,(R (R Z5197 u20 20) u84 84),Z936,Z936⟩,⟨Z1867,Z7022,Z1867,Z1867⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z237 65),Z4234,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1189 87),(R (R Z5374 u20 20) u84 84),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2046,Z7411,Z2046,Z2046⟩,(R u60 Z2962 60)⟩,⟨⟨Z429,Z4600,Z429,Z429⟩,⟨(R u91 Z1390 91),Z5761,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u107 Z2239 107),(R (R Z7770 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3317⟩,⟨⟨Z614,Z5016,Z614,Z614⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6384,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u109 (R u107 Z2421 107) 109),Z3560⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4069,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1071 87),Z5241,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 Z1924 109),(R (R Z7218 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u72 Z277 72),(R (R Z4272 u20 20) u84 84),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u87 (R u72 Z1235 72) 87),(R (R Z5403 u20 20) u84 84),(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,⟨Z2077,(R (R Z7535 u30 30) u94 94),Z2077,Z2077⟩,(R u60 Z3067 60)⟩,⟨⟨Z477,(R (R (R Z4905 u20 20) u78 78) u84 84),Z477,Z477⟩,⟨(R u91 Z1445 91),Z5831,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u107 Z2272 107),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3375⟩,⟨⟨(R Z693 u16 16),(R Z5066 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1674 u94 94),(R (R Z6576 u30 30) u94 94),(R Z1674 u94 94),(R Z1674 u94 94)⟩,(R u49 Z2495 49),Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4120,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1111,Z5278,Z1111,Z1111⟩,⟨Z1973,(R (R (R Z7323 u16 16) u30 30) u94 94),Z1973,Z1973⟩,(R u126 Z2778 126)⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z4368,(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨Z1307,Z5608,Z1307,Z1307⟩,⟨Z2155,Z7625,Z2155,Z2155⟩,(R u109 Z3147 109)⟩,⟨⟨(R u43 Z516 43),Z4930,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1509,Z6124,Z1509,Z1509⟩,(R u109 Z2316 109),Z3452⟩,⟨⟨(R u72 Z808 72),(R Z5118 u78 78),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1774,(R (R Z6722 u30 30) u94 94),Z1774,Z1774⟩,(R u113 Z2520 113),Z3696⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z4168 u78 78),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1146 u94 94),(R (R Z5341 u20 20) u84 84),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1993,(R (R (R Z7365 u16 16) u30 30) u94 94),Z1993,Z1993⟩,(R u56 Z2847 56)⟩,⟨⟨(R u72 Z391 72),Z4517,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1336,Z5711,Z1336,Z1336⟩,⟨(R u43 Z2221 43),(R (R Z7688 u30 30) u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z3232 u64 64)⟩,⟨⟨Z579,Z4982,Z579,Z579⟩,⟨Z1601,(R Z6266 u16 16),Z1601,Z1601⟩,(R u45 Z2336 45),Z3498⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5151 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1833,Z6942,Z1833,Z1833⟩,(R u113 Z2553 113),Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28883 ok28883)
