import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s26046 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116553870213155) (lf 57349) (lf 57349)) (node (lf 123156108132504) (lf 113254932512808) (lf 123156108132504) (lf 123156108132504)) (node (lf 123709085573265) (lf 720654015100207116) (lf 123709085573265) (lf 123709085573265)) (node (lf 2105565) (lf 1062950678538584106) (lf 2105565) (lf 2105565))) (node (node (lf 84122371432583) (lf 1143993478645350416) (lf 84122371432583) (lf 84122371432583)) (node (lf 16040386703) (lf 1144024264971190324) (lf 16040386703) (lf 16040386703)) (node (lf 14564270233) (lf 1153035863212032012) (lf 14564270233) (lf 14564270233)) (node (lf 3227941) (lf 1153052362329145452) (lf 3227941) (lf 3227941))) (node (node (lf 13892837519) (lf 83567179104280) (lf 13892837519) (lf 13892837519)) (node (lf 125908377247941) (lf 1004392886789505044) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 1153049057888632852) (lf 1892515) (lf 1892515)) (lf 3473761)) (node (node (lf 1237015) (lf 139646432968732) (lf 1237015) (lf 1237015)) (node (lf 100344827939109294114897932) (lf 134155385372788) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315497005) (lf 140753058922600) (lf 7315497005) (lf 7315497005)) (lf 13086654492))) (node (node (node (lf 1335435) (lf 954876383787122766) (lf 1335435) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 918844280247222312) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 102762089264516544363790356) (lf 882793497290637324) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17249067233) (lf 1044936280431722544) (lf 17249067233) (lf 17249067233))) (node (node (lf 10403029131) (lf 918813493921579024) (lf 10403029131) (lf 10403029131)) (node (lf 11289920812058490978322) (lf 1008918473160097856) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1663131) (lf 1071944681774759950) (lf 1663131) (lf 1663131)) (lf 3195187)) (node (node (lf 97316511015053) (lf 7600977376260437671960) (lf 97316511015053) (lf 97316511015053)) (node (lf 57729259987013) (lf 116012436684880) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778560549) (lf 140748495519780) (lf 6778560549) (lf 6778560549)) (lf 3539313)) (node (node (lf 1261021641035644936) (lf 86864371712030) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8707800064226900869260) (lf 6124985639985762959368) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144045712696983758) (lf 9002776810074652622884) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 89620801290270))) (node (node (node (lf 9463472261) (lf 684626312492679184) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128487) (lf 123151745187884) (lf 57727649128487) (lf 57727649128487)) (node (lf 581655) (lf 828753600296828940) (lf 581655) (lf 581655)) (node (lf 3293449) (lf 1153052358302613552) (lf 3293449) (lf 3293449))) (node (node (lf 42333143932933) (lf 9371954874934276915216) (lf 42333143932933) (lf 42333143932933)) (node (lf 16577405095) (lf 7822347340931912024140) (lf 16577405095) (lf 16577405095)) (node (lf 778319) (lf 1062937482922655764) (lf 778319) (lf 778319)) (lf 3522881)) (node (node (lf 7674566190327676371080) (lf 954849988058529820) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 114912455614601) (lf 122607895871524) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798631) (lf 101166882226224) (lf 7986798631) (lf 7986798631)) (lf 3473791)) (node (node (lf 7969822186296669536392) (lf 1144001175226777630) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8781650092566125297862) (lf 8560027915313891016712) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577896691) (lf 140749837729828) (lf 16577896691) (lf 16577896691)) (lf 1144021518340046878))) (node (node (node (lf 11208302727) (lf 1143993478645252112) (lf 11208302727) (lf 11208302727)) (node (lf 24741897609229) (lf 1144026463994478636) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777753) (lf 8707655913298387664908) (lf 1777753) (lf 1777753)) (node (lf 3473689) (lf 1099008063799459948) (lf 3473689) (lf 3473689))) (node (node (lf 9961593089371192508422) (lf 7526983234382605828120) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 175926223028272) (lf 1004417075240370184) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345375905) (lf 7231916391796985692180) (lf 141302345375905) (lf 141302345375905)) (lf 3457359)) (node (node (lf 15944596496389) (lf 113254932512796) (lf 15944596496389) (lf 15944596496389)) (node (lf 13893214411) (lf 1044951123436044330) (lf 13893214411) (lf 13893214411)) (node (lf 128108541542600) (lf 114361558630480) (lf 128108541542600) (lf 128108541542600)) (lf 89620398735384)) (node (node (lf 1279072873654419468) (lf 7822320294045380313118) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 53331750395977) (lf 7674647250169005228040) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783987) (lf 8707655927592038826022) (lf 17114783987) (lf 17114783987)) (lf 10939269172)))) (node (node (node (node (lf 155655) (lf 123158389325888) (lf 155655) (lf 155655)) (node (lf 319523) (lf 4295393320) (lf 319523) (lf 319523)) (node (lf 123709085524113) (lf 6272559594774731063308) (lf 123709085524113) (lf 123709085524113)) (node (lf 140753864851676) (lf 8707908131370195288106) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 110510650499205) (lf 927820693310373904) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288703017) (lf 954876376337989684) (lf 3288703017) (lf 3288703017)) (node (lf 761883) (lf 9003074034455920082956) (lf 761883) (lf 761883)) (lf 3211559)) (node (node (lf 26939175854093) (lf 1143997876691959832) (lf 26939175854093) (lf 26939175854093)) (node (lf 8412670170696942895236) (lf 950373880517230612) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 1153055654958497812) (lf 1990819) (lf 1990819)) (lf 3162467)) (node (node (lf 2080563219) (lf 1008916274136809500) (lf 2080563219) (lf 2080563219)) (node (lf 130305886871749) (lf 140753327874156) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307833233612) (lf 140753461575790) (lf 130307833233612) (lf 130307833233612)) (lf 112161125400604))) (node (node (node (lf 7158066364012550996100) (lf 1008922875703066708) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 954875276826345512) (lf 125355399856260) (lf 125355399856260)) (node (lf 134705007206549) (lf 1098966279404814348) (lf 134705007206549) (lf 134705007206549)) (node (lf 3195139) (lf 140749837828144) (lf 3195139) (lf 3195139))) (node (node (lf 11476885643) (lf 1143993478645547024) (lf 11476885643) (lf 11476885643)) (node (lf 29140480991253) (lf 1008922871206674496) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510321741) (lf 8781451897892126474254) (lf 6510321741) (lf 6510321741)) (lf 3391797)) (node (node (lf 97317584773263) (lf 8265069170114444247064) (lf 97317584773263) (lf 97317584773263)) (node (lf 44535120437257) (lf 129756533358700) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 1062940782262845478) (lf 15638241445) (lf 15638241445)) (lf 3408249)) (node (node (lf 1261056275853262856) (lf 918821190502776862) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1695823) (lf 1153002877594271752) (lf 1695823) (lf 1695823)) (node (lf 7449944145) (lf 7231916400593078714404) (lf 7449944145) (lf 7449944145)) (lf 900809546275553310))) (node (node (node (lf 10000375941) (lf 7822104113566684741648) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 113254932676652) (lf 57727112224777) (lf 57727112224777)) (node (lf 1777863) (lf 828755799320117260) (lf 1777863) (lf 1777863)) (node (lf 3293453) (lf 140749837844530) (lf 3293453) (lf 3293453))) (node (node (lf 81000834017453136196747268) (lf 83567178907672) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 135252279607446) (lf 9371900864724097204300) (lf 135252279607446) (lf 135252279607446)) (node (lf 1827023) (lf 6493992585651732906004) (lf 1827023) (lf 1827023)) (lf 3227973)) (node (node (lf 7674638256168252833928) (lf 3489988636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 128106595131529) (lf 1062972118612672548) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 1044931881311469616) (lf 15638257831) (lf 15638257831)) (lf 107212047613968)) (node (node (lf 2080612379) (lf 927828389891833886) (lf 2080612379) (lf 2080612379)) (node (lf 8781650092016033906830) (lf 7674593206973476683784) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679221) (lf 8560226089090658467876) (lf 7852679221) (lf 7852679221)) (lf 10939269160))) (node (node (node (lf 7305658333200028598407) (lf 711647910256951312) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416805) (lf 1144030862041055276) (lf 59926672416805) (lf 59926672416805)) (node (lf 5973385241) (lf 8707664920497642422284) (lf 5973385241) (lf 5973385241)) (node (lf 3391773) (lf 1071971067906097214) (lf 3391773) (lf 3391773))) (node (node (lf 87420906365063) (lf 83565836828696) (lf 87420906365063) (lf 87420906365063)) (node (lf 1630403) (lf 950349690724188172) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005126304) (lf 1153018271562596372) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3375445)) (node (node (lf 29139004465157) (lf 4295393308) (lf 29139004465157) (lf 29139004465157)) (node (lf 13893197963) (lf 140752455024682) (lf 13893197963) (lf 13893197963)) (node (lf 15638249672) (lf 17181376672) (lf 15638249672) (lf 15638249672)) (lf 1008895936929988632)) (node (node (lf 10551960982613777399822) (lf 7822338308443889827870) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 53331750395921) (lf 1062950676256882696) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023655) (lf 8560226090190170095654) (lf 2023655) (lf 2023655)) (lf 112163272884276)))) (node (node (node (node (lf 1204357) (lf 1144024267454660680) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 123151745187880) (lf 1368227) (lf 1368227)) (node (lf 1008921229322158224) (lf 8707529812508821061644) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 14093884496544365527102) (lf 1153055656434892842) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7379382255801213173892) (lf 79169132593168) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737416572945) (lf 1144037459110920244) (lf 35737416572945) (lf 35737416572945)) (node (lf 1007643) (lf 738678309348737038) (lf 1007643) (lf 1007643)) (lf 3424553)) (node (node (lf 44533509398541) (lf 954846689523925016) (lf 44533509398541) (lf 44533509398541)) (node (lf 13893181639) (lf 122606553661476) (lf 13893181639) (lf 13893181639)) (node (lf 7315726437) (lf 801730904363253796) (lf 7315726437) (lf 7315726437)) (lf 3244397)) (node (node (lf 10268893319) (lf 1008918473160097820) (lf 10268893319) (lf 10268893319)) (node (lf 114912724033677) (lf 720652915320127496) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735119) (lf 8560036937906308562980) (lf 8523735119) (lf 8523735119)) (lf 116559171977244))) (node (node (node (lf 2483101701) (lf 1144030866671910996) (lf 2483101701) (lf 2483101701)) (node (lf 10847144904496058220550) (lf 1008919572671741992) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 9003002018649834406036) (lf 6567779557548658819084) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326211) (lf 8560226095687728234544) (lf 3326211) (lf 3326211))) (node (node (lf 15944059559947) (lf 9371846788543219826704) (lf 15944059559947) (lf 15944059559947)) (node (lf 1387137825643986964) (lf 7822338331533634011208) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6241755165) (lf 1153049057485979662) (lf 6241755165) (lf 6241755165)) (lf 3162431)) (node (node (lf 114908697043081) (lf 9371954879332323426328) (lf 114908697043081) (lf 114908697043081)) (node (lf 99135164195684672269221896) (lf 17181597856) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547845) (lf 882798996190953514) (lf 16443547845) (lf 16443547845)) (lf 3506553)) (node (node (lf 88520954912905) (lf 1144001175226744862) (lf 88520954912905) (lf 88520954912905)) (node (lf 100949364644900102929432590) (lf 87970057535496) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315726385) (lf 9002803831672416895012) (lf 7315726385) (lf 7315726385)) (lf 927848736225869854))) (node (node (node (lf 13221666949) (lf 79167790219280) (lf 13221666949) (lf 13221666949)) (node (lf 1342130966025822242) (lf 918844280247222316) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 2023635) (lf 8707628891700623392780) (lf 2023635) (lf 2023635)) (node (lf 3408145) (lf 1153051258925187122) (lf 3408145) (lf 3408145))) (node (node (lf 918813498284261508) (lf 954846689523630104) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466523) (lf 9371954909019137376334) (lf 1466523) (lf 1466523)) (node (lf 12986944728738600517712) (lf 6494001592850987663380) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3539273)) (node (node (lf 10403094675) (lf 113254932480028) (lf 10403094675) (lf 10403094675)) (node (lf 7969930299079227113608) (lf 140752454975524) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 140749300826160) (lf 15503777959) (lf 15503777959)) (lf 107212047810576)) (node (node (lf 1302683) (lf 900806791725056030) (lf 1302683) (lf 1302683)) (node (lf 5436465229) (lf 7674611221371986198536) (lf 5436465229) (lf 5436465229)) (node (lf 13724904574675183108148) (lf 9003074047650059616292) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 113262784528424))) (node (node (node (lf 22541666230281) (lf 7822131135164449013776) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879669903) (lf 113254932676660) (lf 11879669903) (lf 11879669903)) (node (lf 729161) (lf 1044936278015803404) (lf 729161) (lf 729161)) (node (lf 3522845) (lf 8707908152260916215888) (lf 3522845) (lf 3522845))) (node (node (lf 113810124972175) (lf 954846689523728408) (lf 113810124972175) (lf 113810124972175)) (node (lf 97926681079912863791333380) (lf 116010825908236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 1062950677062189076) (lf 1892581) (lf 1892581)) (lf 3539285)) (node (node (lf 117108257235091) (lf 116553870114844) (lf 117108257235091) (lf 117108257235091)) (node (lf 59928820162629) (lf 1098994319367241776) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 130852622024766) (lf 7449960491) (lf 7449960491)) (lf 89620801110044)) (node (node (lf 999887088878043278) (lf 9371873817837565493278) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 5436416017) (lf 8560226073697495678984) (lf 5436416017) (lf 5436416017)) (node (lf 1693418338862825560) (lf 8560081977201117233194) (lf 1693418338862825560) (lf 1693418338862825560)) (lf 123158389325876)))) (node (node (node (node (lf 1204359) (lf 1144026463994478627) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 113254932676648) (lf 29140078370853) (lf 29140078370853)) (node (lf 1990867) (lf 765699906978791436) (lf 1990867) (lf 1990867)) (node (lf 140754603131102) (lf 8707664940288851722288) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 1006739467) (lf 954842291477315600) (lf 1006739467) (lf 1006739467)) (node (lf 1450128) (lf 1008916274136809536) (lf 1450128) (lf 1450128)) (node (lf 1810587) (lf 101165808336910) (lf 1810587) (lf 1810587)) (lf 3260715)) (node (node (lf 10035389090457605750792) (lf 7600959361861928157208) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 13893165191) (lf 116010289201200) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 1044925284241702948) (lf 7315693637) (lf 7315693637)) (lf 3441009)) (node (node (lf 10671546503) (lf 1144027563506122780) (lf 10671546503) (lf 10671546503)) (node (lf 130305886822541) (lf 7674476113383164837896) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773452495) (lf 828755800930730020) (lf 140203773452495) (lf 140203773452495)) (lf 139648916504604))) (node (node (node (lf 4630618117) (lf 5829855753602429288464) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 1144037459110920232) (lf 26940786663461) (lf 26940786663461)) (node (lf 974937) (lf 9002749775282748817420) (lf 974937) (lf 974937)) (node (lf 3547567) (lf 9003056039848619868208) (lf 3547567) (lf 3547567))) (node (node (lf 24740957921293) (lf 8265069165716397735952) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416606375) (lf 9371873840927309676616) (lf 12416606375) (lf 12416606375)) (node (lf 14832804045) (lf 801728704534691860) (lf 14832804045) (lf 14832804045)) (lf 3408193)) (node (node (lf 97317584773257) (lf 86865713807388) (lf 97317584773257) (lf 97317584773257)) (node (lf 114912455614661) (lf 950356289404665892) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 1071950180540858410) (lf 1892455) (lf 1892455)) (lf 3416479)) (node (node (lf 119309428072601) (lf 918821190502809630) (lf 119309428072601) (lf 119309428072601)) (node (lf 131405666967751) (lf 6125057697579801018376) (lf 131405666967751) (lf 131405666967751)) (node (lf 1657385143260282928) (lf 1153019372147982372) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 1008913529518686238))) (node (node (node (lf 2617319431) (lf 918813493921284112) (lf 2617319431) (lf 2617319431)) (node (lf 1925291) (lf 1144024264971190316) (lf 1925291) (lf 1925291)) (node (lf 2023623) (lf 828759097855049740) (lf 2023623) (lf 2023623)) (node (lf 3293461) (lf 1044949475108126800) (lf 3293461) (lf 3293461))) (node (node (lf 112159850864772) (lf 711652306961285144) (lf 112159850864772) (lf 112159850864772)) (node (lf 174830805057599) (lf 122606285029384) (lf 174830805057599) (lf 174830805057599)) (node (lf 1585320401457315920) (lf 8707628896098669903892) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3539277)) (node (node (lf 15944596496403) (lf 3490021404) (lf 15944596496403) (lf 15944596496403)) (node (lf 8560262142083443753096) (lf 950357389318963242) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 860261) (lf 1098976176351641650) (lf 860261) (lf 860261)) (lf 1008913528579162128)) (node (node (lf 10478164980977407000588) (lf 1008893184392560670) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535523123217) (lf 7674638242969750470664) (lf 44535523123217) (lf 44535523123217)) (node (lf 2023543) (lf 828755801064947750) (lf 2023543) (lf 2023543)) (lf 10939269164))) (node (node (node (lf 79790579942186610048679940) (lf 79168327188496) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040468623) (lf 918844280247222324) (lf 16040468623) (lf 16040468623)) (node (lf 14564368585) (lf 140749837533196) (lf 14564368585) (lf 14564368585)) (node (lf 3473695) (lf 1153052360450097232) (lf 3473695) (lf 3473695))) (node (node (lf 13892706443) (lf 918817891967926296) (lf 13892706443) (lf 13892706443)) (node (lf 125907840344261) (lf 140751649472524) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 8560226080294565445652) (lf 1876131) (lf 1876131)) (lf 3318163)) (node (node (lf 116558434312338) (lf 112155286831132) (lf 116558434312338) (lf 116558434312338)) (node (lf 100344237589254090412032012) (lf 140751649783858) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 1044949473497514064) (lf 16040943819) (lf 16040943819)) (lf 10939105308)) (node (node (lf 123705863954585) (lf 3490021416) (lf 123705863954585) (lf 123705863954585)) (node (lf 123709085573325) (lf 1153035862943596552) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523833451) (lf 8707664936990316838954) (lf 8523833451) (lf 8523833451)) (lf 112161125400640))))) (node (node (node (node (node (lf 90117) (lf 116559171977280) (lf 90117) (lf 90117)) (node (lf 123156108132496) (lf 116553870049320) (lf 123156108132496) (lf 123156108132496)) (node (lf 123709085556937) (lf 828740406157099020) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007277) (lf 140749837778986) (lf 2007277) (lf 2007277))) (node (node (lf 110510650499207) (lf 79168327221264) (lf 110510650499207) (lf 110510650499207)) (node (lf 96768433111182) (lf 954875276826345524) (lf 96768433111182) (lf 96768433111182)) (node (lf 778333) (lf 8707908114877520871436) (lf 778333) (lf 778333)) (node (lf 3260709) (lf 1153055660864077932) (lf 3260709) (lf 3260709))) (node (node (lf 7600770206283894702214) (lf 900803493190074392) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 117111747289221) (lf 950352989795991572) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 9003074038853966594068) (lf 1990891) (lf 1990891)) (lf 3490145)) (node (node (lf 1677910035) (lf 918844280247222300) (lf 1677910035) (lf 1677910035)) (node (lf 114912724082885) (lf 17181696184) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429720636300764741676) (lf 1071986464424575084) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 10939269148))) (node (node (node (lf 1597579) (lf 1008919579315667022) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 954873077803057192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 102762974726248130400632852) (lf 1044923083876270092) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17249059040) (lf 1062950678941237296) (lf 17249059040) (lf 17249059040))) (node (node (lf 11476770955) (lf 927820693310537744) (lf 11476770955) (lf 11476770955)) (node (lf 1378164161560985618) (lf 1144026463994478656) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 999920077649821850) (lf 140748226936846) (lf 999920077649821850) (lf 999920077649821850)) (lf 3227955)) (node (node (lf 88520417992841) (lf 7822338305145354944536) (lf 88520417992841) (lf 88520417992841)) (node (lf 40136939708425) (lf 127554087092307) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 765703206855852070) (lf 15906709733) (lf 15906709733)) (lf 3309941)) (node (node (lf 10330573011789929414664) (lf 86864908582942) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8707854109071898132620) (lf 6493920521460625080328) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976937) (lf 1153014974101405732) (lf 7449976937) (lf 7449976937)) (lf 107212987334686))) (node (node (node (lf 10000343173) (lf 7379382255796850196496) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 139646432870444) (lf 57727112241161) (lf 57727112241161)) (node (lf 974871) (lf 8707610877302113878028) (lf 974871) (lf 974871)) (node (lf 3326217) (lf 1153055656837546032) (lf 3326217) (lf 3326217))) (node (node (lf 42334217805837) (lf 711652306021744664) (lf 42334217805837) (lf 42334217805837)) (node (lf 101167016493206) (lf 8265069198701746569292) (lf 101167016493206) (lf 101167016493206)) (node (lf 1040479) (lf 1098966279941685268) (lf 1040479) (lf 1040479)) (lf 3547567)) (node (node (lf 7674638247921714299016) (lf 1008893184392282140) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 128106595147913) (lf 1044951123033391140) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 96767761170480) (lf 16040927463) (lf 16040927463)) (lf 3506559)) (node (node (lf 7969822190145161576584) (lf 86865713987614) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8191291231262545068174) (lf 1153011673687425032) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662515) (lf 140748494716964) (lf 16443662515) (lf 16443662515)) (lf 10939105320))) (node (node (node (lf 13355786375) (lf 711647908646338576) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964965) (lf 1008919572671741996) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510288981) (lf 9002803818478277361676) (lf 6510288981) (lf 6510288981)) (node (lf 3490073) (lf 140753327554668) (lf 3490073) (lf 3490073))) (node (node (lf 87420906365067) (lf 7822131139562495524888) (lf 87420906365067) (lf 87420906365067)) (node (lf 21475369008) (lf 1044951121154342920) (lf 21475369008) (lf 21475369008)) (node (lf 9445746397716005191888) (lf 8560081965106489327636) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3490127)) (node (node (lf 29139004497941) (lf 116553870049308) (lf 29139004497941) (lf 29139004497941)) (node (lf 15772262603) (lf 1062965521945559082) (lf 15772262603) (lf 15772262603)) (node (lf 15638249700) (lf 127555698163816) (lf 15638249700) (lf 15638249700)) (lf 107212584779800)) (node (node (lf 1302559) (lf 8265042151815214858270) (lf 1302559) (lf 1302559)) (node (lf 5436448841) (lf 8560090965708674318344) (lf 5436448841) (lf 5436448841)) (node (lf 2023667) (lf 9002803832771928522790) (lf 2023667) (lf 2023667)) (lf 13086752820)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139648916504640) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352291) (lf 109955995041832) (lf 352291) (lf 352291)) (node (lf 1008921229322191048) (lf 6493920523659648335884) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2089087) (lf 1153049059365027882) (lf 2089087) (lf 2089087))) (node (node (lf 110511187370117) (lf 954842291477250064) (lf 110511187370117) (lf 110511187370117)) (node (lf 35737416605713) (lf 1008919572671742004) (lf 35737416605713) (lf 35737416605713)) (node (lf 1007699) (lf 1153051256375050252) (lf 1007699) (lf 1007699)) (lf 3227943)) (node (node (lf 44531361898505) (lf 900803493190172696) (lf 44531361898505) (lf 44531361898505)) (node (lf 8412670172895966150788) (lf 140751649538068) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1597603) (lf 747687708834709540) (lf 1597603) (lf 1597603)) (lf 3309923)) (node (node (lf 2080563207) (lf 1144024264971190300) (lf 2080563207) (lf 2080563207)) (node (lf 112713566560397) (lf 140753462091886) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 140753864228980) (lf 1957999) (lf 1957999)) (lf 112163272884252))) (node (node (node (lf 1089541) (lf 1008922871206674499) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 1008918473160097832) (lf 1368103) (lf 1368103)) (node (lf 134704470204565) (lf 140748226920460) (lf 134704470204565) (lf 134704470204565)) (node (lf 3252619) (lf 936845484885524528) (lf 3252619) (lf 3252619))) (node (node (lf 13624500363) (lf 7600959357463881646096) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412517) (lf 1144030862041055296) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510321693) (lf 1062950676659535886) (lf 6510321693) (lf 6510321693)) (lf 3424565)) (node (node (lf 114909770817679) (lf 9371873814539030609944) (lf 114909770817679) (lf 114909770817679)) (node (lf 57729259970569) (lf 129757338665068) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 792727003643379754) (lf 16443613413) (lf 16443613413)) (lf 3424633)) (node (node (lf 1261056275853246472) (lf 927828389891735582) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 100949364644900102929465414) (lf 738678308946083848) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449944113) (lf 7674638258362913259556) (lf 7449944113) (lf 7449944113)) (lf 900827138461597726))) (node (node (node (lf 11074117765) (lf 8264825971336519286800) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128457) (lf 116553870213164) (lf 57727649128457) (lf 57727649128457)) (node (lf 2023641) (lf 7231889365801174908940) (lf 2023641) (lf 2023641)) (node (lf 3244303) (lf 8707746006181656166450) (lf 3244303) (lf 3244303))) (node (node (lf 112709673787531) (lf 900803493189877784) (lf 112709673787531) (lf 112709673787531)) (node (lf 135251876954262) (lf 9371954907919625748556) (lf 135251876954262) (lf 135251876954262)) (node (lf 2089183) (lf 828752501322055700) (lf 2089183) (lf 2089183)) (lf 3342661)) (node (node (lf 1204243) (lf 4295295004) (lf 1204243) (lf 1204243)) (node (lf 128107668971721) (lf 1098994318561935396) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911047) (lf 1062946279820984368) (lf 16040911047) (lf 16040911047)) (lf 734173610343907344)) (node (node (lf 1946378251) (lf 954849988058710046) (lf 1946378251) (lf 1946378251)) (node (lf 1712209) (lf 8560036922513145774088) (lf 1712209) (lf 1712209)) (node (lf 7852564565) (lf 8707800041680603316260) (lf 7852564565) (lf 7852564565)) (lf 109955994943523))) (node (node (node (lf 1122313) (lf 7379409277394614468624) (lf 1122313) (lf 1122313)) (node (lf 59926672416781) (lf 1144037459110920236) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510288969) (lf 1153019370537369612) (lf 6510288969) (lf 6510288969)) (node (lf 3440925) (lf 140753461166142) (lf 3440925) (lf 3440925))) (node (node (lf 9731956871) (lf 83566373699608) (lf 9731956871) (lf 9731956871)) (node (lf 1663171) (lf 950350790235832332) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 828760197903564820) (lf 876647) (lf 876647)) (lf 3391829)) (node (node (lf 46731190509573) (lf 109955995041820) (lf 46731190509573) (lf 46731190509573)) (node (lf 15772246155) (lf 116010826203184) (lf 15772246155) (lf 15772246155)) (node (lf 15638233288) (lf 114359947362366) (lf 15638233288) (lf 15638233288)) (lf 1008913529116033048)) (node (node (lf 10551960982613777367054) (lf 9371864810638310735902) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5436448785) (lf 140749837500424) (lf 5436448785) (lf 5436448785)) (node (lf 1693418338862825560) (lf 6567833617236861780010) (lf 1693418338862825560) (lf 1693418338862825560)) (lf 113262784528436)))) (node (node (node (node (lf 1335429) (lf 1144024269602144328) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 139646432870440) (lf 1400995) (lf 1400995)) (node (lf 696403) (lf 1153002877862707212) (lf 696403) (lf 696403)) (node (lf 14093884494345342271550) (lf 828760199782613040) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 900799099506311300) (lf 900799095143563280) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362477609) (lf 918844280247222336) (lf 4362477609) (lf 4362477609)) (node (lf 1827037) (lf 747685508603494414) (lf 1827037) (lf 1827037)) (lf 3162411)) (node (node (lf 44533509398537) (lf 1008889885857677336) (lf 44533509398537) (lf 44533509398537)) (node (lf 15503794375) (lf 122606687879206) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 101166076919844) (lf 7852597349) (lf 7852597349)) (lf 3342701)) (node (node (lf 1253527) (lf 1144026463994478620) (lf 1253527) (lf 1253527)) (node (lf 121510062301325) (lf 6272523563778688778248) (lf 121510062301325) (lf 121510062301325)) (node (lf 140203773485263) (lf 1153012775078117412) (lf 140203773485263) (lf 140203773485263)) (lf 116561319460892))) (node (node (node (lf 4630585349) (lf 1144037461594194016) (lf 4630585349) (lf 4630585349)) (node (lf 1324114368157466630) (lf 1144027563506122792) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 9003002017000365523092) (lf 828752500785184780) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3350935) (lf 8707800048277673082928) (lf 3350935) (lf 3350935))) (node (node (lf 24740957888523) (lf 8265060158517142978576) (lf 24740957888523) (lf 24740957888523)) (node (lf 1387172460461703204) (lf 8265060189303468556360) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101305045) (lf 738678309751390228) (lf 15101305045) (lf 15101305045)) (lf 3326271)) (node (node (lf 97317584773261) (lf 86864103194652) (lf 97317584773261) (lf 97317584773261)) (node (lf 99135754527523827993837576) (lf 17181696160) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443547813) (lf 936842191719497770) (lf 16443547813) (lf 16443547813)) (lf 3539321)) (node (node (lf 101715631349909) (lf 86864908615710) (lf 101715631349909) (lf 101715631349909)) (node (lf 100949364644899552838074382) (lf 936836692550746120) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315529777) (lf 1153018272636338212) (lf 7315529777) (lf 7315529777)) (lf 954852741804097566))) (node (node (node (lf 13221798021) (lf 79168327090192) (lf 13221798021) (lf 13221798021)) (node (lf 10994736873683535806474) (lf 927851479636181036) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1728663) (lf 9002776796880513089548) (lf 1728663) (lf 1728663)) (node (lf 3457297) (lf 1153055656971763762) (lf 3457297) (lf 3457297))) (node (node (lf 918813498284261508) (lf 1008889885857382424) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1400987) (lf 9371954912317672259668) (lf 1400987) (lf 1400987)) (node (lf 12986944728738600517712) (lf 8560036929110215540756) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391821)) (node (node (lf 12013707411) (lf 116553870016540) (lf 12013707411) (lf 12013707411)) (node (lf 8560226109437932765320) (lf 950352991003951142) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 101167016443954) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 89619861864464)) (node (node (lf 1269907) (lf 918821190502973470) (lf 1269907) (lf 1269907)) (node (lf 44535523155985) (lf 8707628889501600137224) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443662549) (lf 1153051257985663012) (lf 16443662549) (lf 16443662549)) (lf 116561319460904))) (node (node (node (lf 40133852274697) (lf 8264852992934283558928) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040468651) (lf 116553870213172) (lf 16040468651) (lf 16040468651)) (node (lf 5973286937) (lf 1062950676525318156) (lf 5973286937) (lf 5973286937)) (node (lf 3359007) (lf 8781695128555888640080) (lf 3359007) (lf 3359007))) (node (node (lf 13892722831) (lf 1143997876691861528) (lf 13892722831) (lf 13892722831)) (node (lf 97926681115941660810297348) (lf 950367282910494732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 1098979474081218580) (lf 1925349) (lf 1925349)) (lf 3359063)) (node (node (lf 117108257235077) (lf 123151745187868) (lf 117108257235077) (lf 117108257235077)) (node (lf 44535388872717) (lf 140751649767472) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 17181179966) (lf 16040960235) (lf 16040960235)) (lf 107212987154460)) (node (node (lf 999887088878010510) (lf 8265096195010743402526) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 6510223377) (lf 8707800026287440527368) (lf 6510223377) (lf 6510223377)) (node (lf 206716105719896) (lf 8707655929791062081578) (lf 206716105719896) (lf 206716105719896)) (lf 139646432870435)))) (node (node (node (node (lf 1335431) (lf 1144026466477916236) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 116553870213160) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728659) (lf 792721504743063564) (lf 1728659) (lf 1728659)) (node (lf 140754603065566) (lf 9002812845468741419056) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 2885787659) (lf 1008885487811067920) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 1144024264971190336) (lf 1466419) (lf 1466419)) (node (lf 1827019) (lf 882793497424855054) (lf 1827019) (lf 1827019)) (lf 3309867)) (node (node (lf 10035389090457605734408) (lf 7822320290746845429784) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 15503777927) (lf 122607358967856) (lf 15503777927) (lf 15503777927)) (node (lf 7315693605) (lf 1062939682751217700) (lf 7315693605) (lf 7315693605)) (lf 3457393)) (node (node (lf 1302679) (lf 1008922871206674460) (lf 1302679) (lf 1302679)) (node (lf 130306960629901) (lf 8707493781512778776584) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718439) (lf 7231889378995314442276) (lf 17114718439) (lf 17114718439)) (lf 139651063988252))) (node (node (node (lf 2483200005) (lf 684626310882066448) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 4295393324) (lf 22542605918217) (lf 22542605918217)) (node (lf 729111) (lf 1153011673955860492) (lf 729111) (lf 729111)) (node (lf 3178761) (lf 1153049059767681072) (lf 3178761) (lf 3178761))) (node (node (lf 42333143965709) (lf 9371873810140984098832) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416606359) (lf 8265096218100487585864) (lf 12416606359) (lf 12416606359)) (node (lf 1810645) (lf 101165808386068) (lf 1810645) (lf 1810645)) (lf 3440961)) (node (node (lf 114910844559497) (lf 900806791724777500) (lf 114910844559497) (lf 114910844559497)) (node (lf 128106595147973) (lf 1004399484933111844) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 1098971778305130538) (lf 7449944167) (lf 7449944167)) (lf 3359103)) (node (node (lf 119309428007049) (lf 927828389891768350) (lf 119309428007049) (lf 119309428007049)) (node (lf 131405532717255) (lf 6493992579054663139336) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657385142991847472) (lf 1044936279626416164) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 1144001175226703902))) (node (node (node (lf 4764803079) (lf 927820693310242832) (lf 4764803079) (lf 4764803079)) (node (lf 26941055131685) (lf 927853678659469356) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630359) (lf 7231916387398939181068) (lf 1630359) (lf 1630359)) (node (lf 3375385) (lf 1062977067757174888) (lf 3375385) (lf 3375385))) (node (node (lf 1171471) (lf 711652307498156056) (lf 1171471) (lf 1171471)) (node (lf 175926223028272) (lf 950349690455752712) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345474209) (lf 1153014973027663892) (lf 141302345474209) (lf 141302345474209)) (lf 3359055)) (node (node (lf 46730922074131) (lf 4295327772) (lf 46730922074131) (lf 46730922074131)) (node (lf 1663051) (lf 116010826154026) (lf 1663051) (lf 1663051)) (node (lf 860233) (lf 140749435043890) (lf 860233) (lf 860233)) (lf 1144003925214478352)) (node (node (lf 1279072873654468628) (lf 1144001175226941470) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 6510223439) (lf 8560081958509419560968) (lf 6510223439) (lf 6510223439)) (node (lf 974963) (lf 8707628905994274553894) (lf 974963) (lf 974963)) (lf 4496818220))) (node (node (node (lf 79791760533807327459983364) (lf 79169132494864) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11476983951) (lf 927851479636181044) (lf 11476983951) (lf 11476983951)) (node (lf 14564368537) (lf 140746884104204) (lf 14564368537) (lf 14564368537)) (node (lf 3490079) (lf 1153055658985029712) (lf 3490079) (lf 3490079))) (node (node (lf 10671480967) (lf 927825091356885016) (lf 10671480967) (lf 10671480967)) (node (lf 112713432342661) (lf 140752454778892) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 8781587009179482718228) (lf 1925351) (lf 1925351)) (lf 3375457)) (node (node (lf 954846693886673028) (lf 113254932676636) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 100344827885064449117683724) (lf 140752455090226) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15772246187) (lf 140751448309840) (lf 15772246187) (lf 15772246187)) (lf 3489947676)) (node (node (lf 123705863954577) (lf 4295327784) (lf 123705863954577) (lf 123705863954577)) (node (lf 114912858316945) (lf 9003074032256896827400) (lf 114912858316945) (lf 114912858316945)) (node (lf 17248985325) (lf 1153019372550635562) (lf 17248985325) (lf 17248985325)) (lf 112163272884288))))) (node (node (node (node (node (lf 155653) (lf 116561319460928) (lf 155653) (lf 155653)) (node (lf 123156108083344) (lf 123151745122344) (lf 123156108083344) (lf 123156108083344)) (node (lf 114912724066449) (lf 720657313635139596) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007261) (lf 8707746001783609655338) (lf 2007261) (lf 2007261))) (node (node (lf 110511187370119) (lf 79169132527632) (lf 110511187370119) (lf 110511187370119)) (node (lf 1450033) (lf 1008918473160097844) (lf 1450033) (lf 1450033)) (node (lf 761931) (lf 1153049057351761932) (lf 761931) (lf 761931)) (lf 3309861)) (node (node (lf 1187857) (lf 927825091356950552) (lf 1187857) (lf 1187857)) (node (lf 8412670172896167502018) (lf 950356288330924052) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 1153051256911921172) (lf 1925315) (lf 1925315)) (lf 3514795)) (node (node (lf 2080579607) (lf 927851479636181020) (lf 2080579607) (lf 2080579607)) (node (lf 130306155323595) (lf 1099005866588143720) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726093) (lf 1099008062188847212) (lf 15906726093) (lf 15906726093)) (lf 13086752796))) (node (node (node (lf 1335443) (lf 1144027568137027662) (lf 1335443) (lf 1335443)) (node (lf 11074289796) (lf 1008916274136809512) (lf 11074289796) (lf 11074289796)) (node (lf 102762974708232082422267924) (lf 1062937482385784844) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3162371) (lf 1071957878195994672) (lf 3162371) (lf 3162371))) (node (node (lf 13624254603) (lf 954842291477413904) (lf 13624254603) (lf 13624254603)) (node (lf 1466515) (lf 954876376337989696) (lf 1466515) (lf 1466515)) (node (lf 1810525) (lf 1153011674090078222) (lf 1810525) (lf 1810525)) (lf 3277107)) (node (node (lf 97316511015049) (lf 9371864807339775852568) (lf 97316511015049) (lf 97316511015049)) (node (lf 57729259986953) (lf 127557510103144) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 101166211137574) (lf 16443580645) (lf 16443580645)) (lf 3252619)) (node (node (lf 1261056275853262868) (lf 86865713889310) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 8707854107422429315212) (lf 7674512142180183867400) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976913) (lf 6567833613938326896676) (lf 7449976913) (lf 7449976913)) (lf 89620801388574))) (node (node (node (lf 11074084997) (lf 7526956208386795044880) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 109955995140140) (lf 26940786647049) (lf 26940786647049)) (node (lf 103367511432038938879508502) (lf 6494019602851450667020) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3178765) (lf 1062950679075455026) (lf 3178765) (lf 3178765))) (node (node (lf 81000833945388945089052676) (lf 83565836730392) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135252279705766) (lf 9371873843126332932172) (lf 135252279705766) (lf 135252279705766)) (node (lf 778271) (lf 140748226986004) (lf 778271) (lf 778271)) (lf 3178821)) (node (node (lf 7674638256168252850316) (lf 1144001175226662940) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 114912455598217) (lf 1044957720103157796) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 882802294725836848) (lf 16577798375) (lf 16577798375)) (lf 3539327)) (node (node (lf 7969822190145161560200) (lf 900806791724957726) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8781650092566125297806) (lf 6494001586253917896712) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1108019665060905138) (lf 8707745998485074772004) (lf 1108019665060905138) (lf 1108019665060905138)) (lf 13086588968))) (node (node (node (lf 13355835527) (lf 711647908914774032) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964941) (lf 1144027563506122796) (lf 59926403964941) (lf 59926403964941)) (node (lf 5973385289) (lf 1153018271025725452) (lf 5973385289) (lf 5973385289)) (node (lf 3522841) (lf 140753864425588) (lf 3522841) (lf 3522841))) (node (node (lf 9731956875) (lf 8264852997332330070040) (lf 9731956875) (lf 9731956875)) (node (lf 565315) (lf 140752454746120) (lf 565315) (lf 565315)) (node (lf 8302034753247350751392) (lf 8707655917696434176020) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3539279)) (node (node (lf 46731190542357) (lf 123151745122332) (lf 46731190542357) (lf 46731190542357)) (node (lf 13758980235) (lf 1098994318964588586) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542600) (lf 129754721419372) (lf 128108541542600) (lf 128108541542600)) (lf 900827138058944536)) (node (node (lf 10551960965571011592206) (lf 9371846796239801221150) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 44535388905489) (lf 8707664918298619166728) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114783975) (lf 8560090982201348735014) (lf 17114783975) (lf 17114783975)) (lf 109955995041827)))) (node (node (node (node (lf 1106053) (lf 139651063988288) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 112155286732840) (lf 417827) (lf 417827)) (node (lf 941365585509941392) (lf 828743704692031500) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 14093884496544902529118) (lf 9003074050948594499626) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 110511187435657) (lf 1008885487811002384) (lf 110511187435657) (lf 110511187435657)) (node (lf 4362477613) (lf 1008922871206674484) (lf 4362477613) (lf 4362477613)) (node (lf 1007691) (lf 1153052355886694412) (lf 1007691) (lf 1007691)) (lf 3260711)) (node (node (lf 26939175837705) (lf 918817891968090136) (lf 26939175837705) (lf 26939175837705)) (node (lf 1630279) (lf 140752454844436) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 765702107344224292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342691)) (node (node (lf 10268893331) (lf 927853678659469340) (lf 10268893331) (lf 10268893331)) (node (lf 130305886871693) (lf 140753864646772) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960527) (lf 6494001601647080685604) (lf 7449960527) (lf 7449960527)) (lf 113260637044764))) (node (node (node (lf 872488965) (lf 1008922877850550356) (lf 872488965) (lf 872488965)) (node (lf 1324080283297005574) (lf 1144026463994478632) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 9003002018649834406084) (lf 6272631652368769122316) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293443) (lf 8707746005082144538672) (lf 3293443) (lf 3293443))) (node (node (lf 7453250302387237781643) (lf 7822320286348798918672) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412501) (lf 1144037459110920256) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241820749) (lf 140749837549582) (lf 6241820749) (lf 6241820749)) (lf 3506485)) (node (node (lf 88520417976457) (lf 8265096191712208519192) (lf 88520417976457) (lf 88520417976457)) (node (lf 57729796874249) (lf 134154579869812) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 801734202898137130) (lf 15906676933) (lf 15906676933)) (lf 3449251)) (node (node (lf 88520954929301) (lf 954849988058611742) (lf 88520954929301) (lf 88520954929301)) (node (lf 100948774286038799349235726) (lf 765699906710355976) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449747505) (lf 8560081973902582349860) (lf 7449747505) (lf 7449747505)) (lf 918823944785068062))) (node (node (node (lf 13221601413) (lf 9371630615761105649680) (lf 13221601413) (lf 13221601413)) (node (lf 10920940892388331929636) (lf 123151745286188) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1777815) (lf 7674611223571009454092) (lf 1777815) (lf 1777815)) (node (lf 3326223) (lf 1153035865762168882) (lf 3326223) (lf 3326223))) (node (node (lf 112709673787525) (lf 918817891967795224) (lf 112709673787525) (lf 112709673787525)) (node (lf 1515672) (lf 8265096221399022469198) (lf 1515672) (lf 1515672)) (node (lf 1826975) (lf 8707601874500905631764) (lf 1826975) (lf 1826975)) (lf 3424585)) (node (node (lf 3422724115) (lf 109955994943516) (lf 3422724115) (lf 3422724115)) (node (lf 128107132035209) (lf 1099000915631702052) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 1071953479075741744) (lf 16040911015) (lf 16040911015)) (lf 878288798419763216)) (node (node (lf 10671579283) (lf 1008893184392462366) (lf 10671579283) (lf 10671579283)) (node (lf 44535523156041) (lf 6494019600652427411464) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852564533) (lf 1153035864822644772) (lf 7852564533) (lf 7852564533)) (lf 109955995164712))) (node (node (node (lf 40134925950983) (lf 7526983229984559317008) (lf 40134925950983) (lf 40134925950983)) (node (lf 59926403915789) (lf 109955995140148) (lf 59926403915789) (lf 59926403915789)) (node (lf 794713) (lf 882806691430170636) (lf 794713) (lf 794713)) (node (lf 3473693) (lf 1153049061109858372) (lf 3473693) (lf 3473693))) (node (node (lf 113809185431687) (lf 83567179005976) (lf 113809185431687) (lf 113809185431687)) (node (lf 1613893) (lf 950352989259120652) (lf 1613893) (lf 1613893)) (node (lf 942187) (lf 8707664924895688933396) (lf 942187) (lf 942187)) (lf 3424597)) (node (node (lf 46732801187861) (lf 112155286732828) (lf 46732801187861) (lf 46732801187861)) (node (lf 8634004080183119200394) (lf 950367285326413872) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 127554087092286) (lf 1925227) (lf 1925227)) (lf 1144003925751349272)) (node (node (lf 8191075032088930599054) (lf 7822347315643144585246) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 6510223433) (lf 140746615668744) (lf 6510223433) (lf 6510223433)) (node (lf 206716105818216) (lf 828759099868315690) (lf 206716105818216) (lf 206716105818216)) (lf 123151745187875)))) (node (node (node (node (lf 1597573) (lf 954875284275494988) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 109955995140136) (lf 1466531) (lf 1466531)) (node (lf 1745107) (lf 738678309214519308) (lf 1745107) (lf 1745107)) (node (lf 115457101795695841518534718) (lf 7231925414389403238448) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 900803498022609030) (lf 918813493921480720) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3288670225) (lf 927851479636181056) (lf 3288670225) (lf 3288670225)) (node (lf 1810643) (lf 765699907113009166) (lf 1810643) (lf 1810643)) (lf 3195179)) (node (node (lf 10035244958226898321416) (lf 1143997876692058136) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 13490512007) (lf 116009886548010) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 882795697656070180) (lf 7047258181) (lf 7047258181)) (lf 3285391)) (node (node (lf 10671546515) (lf 954876376337989660) (lf 10671546515) (lf 10671546515)) (node (lf 130306960629957) (lf 6493884492663606050824) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718443) (lf 6494019616045590200356) (lf 17114718443) (lf 17114718443)) (lf 123156241842204))) (node (node (node (lf 1409392645) (lf 1144037463741677664) (lf 1409392645) (lf 1409392645)) (node (lf 1368199) (lf 1008922871206674472) (lf 1368199) (lf 1368199)) (node (lf 778329) (lf 7674584201973245181964) (lf 778329) (lf 778329)) (node (lf 3482023) (lf 1153035865627951152) (lf 3482023) (lf 3482023))) (node (node (lf 42333143932939) (lf 9371864802941729341456) (lf 42333143932939) (lf 42333143932939)) (node (lf 1387172460461703188) (lf 9371864833728054919240) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101305037) (lf 765699907515662356) (lf 15101305037) (lf 15101305037)) (lf 3350935)) (node (node (lf 114909770817677) (lf 86864371630108) (lf 114909770817677) (lf 114909770817677)) (node (lf 99135754527527676485877768) (lf 950352990869733412) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 1044928582776586282) (lf 15369543845) (lf 15369543845)) (lf 3187075)) (node (node (lf 101715094446217) (lf 86865713922078) (lf 101715094446217) (lf 101715094446217)) (node (lf 131405666967755) (lf 1044923083607834632) (lf 131405666967755) (lf 131405666967755)) (node (lf 1657385143260479568) (lf 828760198977306660) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 954870333990141982))) (node (node (node (lf 7231862348606289805445) (lf 79169132396560) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1342130965958639626) (lf 954873077803057196) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1827015) (lf 1153014972490792972) (lf 1827015) (lf 1827015)) (node (lf 3490065) (lf 17181376574) (lf 3490065) (lf 3490065))) (node (node (lf 112159850864778) (lf 1143997876691763224) (lf 112159850864778) (lf 112159850864778)) (node (lf 11946770586) (lf 950336496316022792) (lf 11946770586) (lf 11946770586)) (node (lf 1585320401457348696) (lf 6494019607249497178132) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457357)) (node (node (lf 7748434236364146507923) (lf 123151745089564) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8560262138234951729288) (lf 140752454991910) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 1044932980823097394) (lf 1908841) (lf 1908841)) (lf 107212047908880)) (node (node (lf 1269899) (lf 927828389891932190) (lf 1269899) (lf 1269899)) (node (lf 53331750412361) (lf 6567833598545164107784) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443547861) (lf 1153055656032239652) (lf 16443547861) (lf 16443547861)) (lf 139651063988264))) (node (node (node (lf 40134926016521) (lf 9371657637358869921808) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879637135) (lf 123151745286196) (lf 11879637135) (lf 11879637135)) (node (lf 729113) (lf 1071957875780075532) (lf 729113) (lf 729113)) (node (lf 3408159) (lf 1153049061915164752) (lf 3408159) (lf 3408159))) (node (node (lf 10671480971) (lf 83567179038744) (lf 10671480971) (lf 10671480971)) (node (lf 97926681115943859833552900) (lf 1044951121422778380) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 140749837598740) (lf 1990885) (lf 1990885)) (lf 3424599)) (node (node (lf 83572884127876) (lf 139646432870428) (lf 83572884127876) (lf 83572884127876)) (node (lf 59928551661581) (lf 140752455073840) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 936856485370658884) (lf 15906726091) (lf 15906726091)) (lf 10939072540)) (node (node (lf 999886538786652302) (lf 9371900839435329765406) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 101553310987325458780586000) (lf 8781587002582412951560) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 206715971502168) (lf 9002803834970951778346) (lf 206715971502168) (lf 206715971502168)) (lf 139651063988276)))) (node (node (node (node (lf 1597575) (lf 1144026463994478659) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044227608610) (lf 123151745286184) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 64327135043605) (lf 801728703997820940) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153061708850118878) (lf 1153019372953288752) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 2885804043) (lf 1143993478645448720) (lf 2885804043) (lf 2885804043)) (node (lf 1378130076700524562) (lf 927853678659469376) (lf 1378130076700524562) (lf 1378130076700524562)) (node (lf 1728715) (lf 936836692953399310) (lf 1728715) (lf 1728715)) (lf 3326251)) (node (node (lf 79724190736521) (lf 8265042148516679974936) (lf 79724190736521) (lf 79724190736521)) (node (lf 8486430125394151096454) (lf 116010423418930) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 1071946882005975076) (lf 7852564549) (lf 7852564549)) (lf 3482023)) (node (node (lf 1237127) (lf 1144030862041055260) (lf 1237127) (lf 1237127)) (node (lf 8707854109071898132676) (lf 1152998479547695112) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911055) (lf 7674611236765148987428) (lf 16040911055) (lf 16040911055)) (lf 86865915215902))) (node (node (node (lf 4630683653) (lf 684626311150501904) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 109955995041836) (lf 57727112241189) (lf 57727112241189)) (node (lf 778263) (lf 6272640659568023879692) (lf 778263) (lf 778263)) (node (lf 3211529) (lf 9003074054247129382960) (lf 3211529) (lf 3211529))) (node (node (lf 42334217707533) (lf 8265096187314162008080) (lf 42334217707533) (lf 42334217707533)) (node (lf 16577405107) (lf 9371900862525073948744) (lf 16577405107) (lf 16577405107)) (node (lf 1810637) (lf 936836693356052500) (lf 1810637) (lf 1810637)) (lf 3473729)) (node (node (lf 114910844690577) (lf 918821190502694940) (lf 114910844690577) (lf 114910844690577)) (node (lf 110514274869385) (lf 950357388916310052) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 140748898172970) (lf 7047274535) (lf 7047274535)) (lf 3383707)) (node (node (lf 6789122479188201341064) (lf 954849988058644510) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 131405532717199) (lf 828752500516749320) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657384043480219696) (lf 1062950678135930916) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 1144003926154002462))) (node (node (node (lf 2617368583) (lf 954842291477118992) (lf 2617368583) (lf 2617368583)) (node (lf 26941055131661) (lf 954875276826345516) (lf 26941055131661) (lf 26941055131661)) (node (lf 2023575) (lf 7674638245168773726220) (lf 2023575) (lf 2023575)) (node (lf 3408153) (lf 140753059119208) (lf 3408153) (lf 3408153))) (node (node (lf 43432789811215) (lf 711652308303462424) (lf 43432789811215) (lf 43432789811215)) (node (lf 21475369022) (lf 950352988990685192) (lf 21475369022) (lf 21475369022)) (node (lf 141302345441489) (lf 6567833605142233874452) (lf 141302345441489) (lf 141302345441489)) (lf 3408207)) (node (node (lf 29139004465171) (lf 109955994976284) (lf 29139004465171) (lf 29139004465171)) (node (lf 5302231115) (lf 950367284923760682) (lf 5302231115) (lf 5302231115)) (node (lf 860201) (lf 12349341758) (lf 860201) (lf 860201)) (lf 1144021517400522768)) (node (node (lf 1279072873654468620) (lf 7527172388865490616350) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 53331750412305) (lf 8707655911099364409352) (lf 53331750412305) (lf 53331750412305)) (node (lf 1040503) (lf 6567833615037838524454) (lf 1040503) (lf 1040503)) (lf 13086752812))) (node (node (node (lf 79791760605864921497911300) (lf 954842291477217296) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040419495) (lf 954873077803057204) (lf 16040419495) (lf 16040419495)) (node (lf 15101272265) (lf 8707745985290935238668) (lf 15101272265) (lf 15101272265)) (node (lf 3522847) (lf 1153051262549065832) (lf 3522847) (lf 3522847))) (node (node (lf 113810124955783) (lf 1008889885857513496) (lf 113810124955783) (lf 113810124955783)) (node (lf 125908377215173) (lf 116009215361044) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 9002947938064399990804) (lf 1990887) (lf 1990887)) (lf 3408225)) (node (node (lf 116558232961156) (lf 116553870213148) (lf 116558232961156) (lf 116558232961156)) (node (lf 100344827939109294114947084) (lf 129756533555308) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1071986469458493610) (lf 1062977066146562152) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 10939170844)) (node (node (lf 123705863905425) (lf 109955994976296) (lf 123705863905425) (lf 123705863905425)) (node (lf 123709085573321) (lf 1153051256106614792) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105589) (lf 882806693443436586) (lf 2105589) (lf 2105589)) (lf 113260637044800))))) (node (node (node (node (node (lf 90119) (lf 123156241842240) (lf 90119) (lf 90119)) (node (lf 303139) (lf 139646432804904) (lf 303139) (lf 303139)) (node (lf 123709085556881) (lf 6051198665889813790732) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941725) (lf 8707800044979138199594) (lf 1941725) (lf 1941725))) (node (node (lf 84122371432581) (lf 900799095143497744) (lf 84122371432581) (lf 84122371432581)) (node (lf 35737416605737) (lf 1144026463994478644) (lf 35737416605737) (lf 35737416605737)) (node (lf 1007709) (lf 8781713105571002810380) (lf 1007709) (lf 1007709)) (lf 3162407)) (node (node (lf 9346855575561) (lf 1008889885857579032) (lf 9346855575561) (lf 9346855575561)) (node (lf 8412634141899923931268) (lf 116010825973780) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 1153052356423565332) (lf 1990851) (lf 1990851)) (lf 3539297)) (node (node (lf 1677910023) (lf 954873077803057180) (lf 1677910023) (lf 1677910023)) (node (lf 114912724082829) (lf 140753059438696) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 140753327358060) (lf 15906676941) (lf 15906676941)) (lf 109964249595932))) (node (node (node (lf 1597587) (lf 1008922871206674467) (lf 1597587) (lf 1597587)) (node (lf 15302172834) (lf 1144024264971190312) (lf 15302172834) (lf 15302172834)) (node (lf 119311307415701) (lf 1071944681640542220) (lf 119311307415701) (lf 119311307415701)) (node (lf 3187075) (lf 1098979475960266800) (lf 3187075) (lf 3187075))) (node (node (lf 13624270987) (lf 1008885487811166224) (lf 13624270987) (lf 13624270987)) (node (lf 1990835) (lf 1008919572671742016) (lf 1990835) (lf 1990835)) (node (lf 6510321749) (lf 828755799454334990) (lf 6510321749) (lf 6510321749)) (lf 3309875)) (node (node (lf 114908697059465) (lf 7822347312344609701912) (lf 114908697059465) (lf 114908697059465)) (node (lf 57729796874309) (lf 127558315409512) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 1044926383753330726) (lf 15638241477) (lf 15638241477)) (lf 3375481)) (node (node (lf 10330573011789929414664) (lf 900806791724859422) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8707854109071898083468) (lf 8707529810309797806088) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976881) (lf 828759099465662500) (lf 7449976881) (lf 7449976881)) (lf 107212987432990))) (node (node (node (lf 13221568645) (lf 7600743184681767469072) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128485) (lf 112155286831148) (lf 57727649128485) (lf 57727649128485)) (node (lf 1777875) (lf 6567806579146423091212) (lf 1777875) (lf 1777875)) (node (lf 3244301) (lf 1098979476094484530) (lf 3244301) (lf 3244301))) (node (node (lf 81000834017446539126980612) (lf 83566373601304) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135252279705750) (lf 8265096220299510841420) (lf 135252279705750) (lf 135252279705750)) (node (lf 1843423) (lf 6272631656766815633428) (lf 1843423) (lf 1843423)) (lf 3195205)) (node (node (lf 7674638256168252850312) (lf 2953117724) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 128107668906181) (lf 1062965521542905892) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 936845490254381104) (lf 15638257863) (lf 15638257863)) (lf 89619861569552)) (node (node (lf 1269787) (lf 918821190502875166) (lf 1269787) (lf 1269787)) (node (lf 8781650092566125265038) (lf 6567788562548890320904) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007157) (lf 1153029267752779812) (lf 2007157) (lf 2007157)) (lf 13086654504))) (node (node (node (lf 13356032135) (lf 711647909451644944) (lf 13356032135) (lf 13356032135)) (node (lf 26941055082509) (lf 1008922871206674476) (lf 26941055082509) (lf 26941055082509)) (node (lf 729173) (lf 828760197366693900) (lf 729173) (lf 729173)) (node (lf 3375389) (lf 1062963868517138494) (lf 3375389) (lf 3375389))) (node (node (lf 113809185431691) (lf 9371657641756916432920) (lf 113809185431691) (lf 113809185431691)) (node (lf 1614019) (lf 950340894631034892) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005191840) (lf 9002803822876323872788) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3342673)) (node (node (lf 46732801155093) (lf 139646432804892) (lf 46732801155093) (lf 46732801155093)) (node (lf 15772278987) (lf 140751649718314) (lf 15772278987) (lf 15772278987)) (node (lf 128108541542600) (lf 134152767930484) (lf 128108541542600) (lf 128108541542600)) (lf 927848735823216664)) (node (node (lf 10551960982613777399830) (lf 7600977379558972555294) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 6510223437) (lf 936849886690279432) (lf 6510223437) (lf 6510223437)) (node (lf 2089207) (lf 1062950678270148646) (lf 2089207) (lf 2089207)) (lf 109955995164724)))) (node (node (node (node (lf 1138821) (lf 918844288233209928) (lf 1138821) (lf 1138821)) (node (lf 1351843) (lf 116553870114856) (lf 1351843) (lf 1351843)) (node (lf 1008921229322190992) (lf 7674512144379207122956) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 14093884496544902398014) (lf 1153051258388316202) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 684626317392527492) (lf 1143993478645383184) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288702993) (lf 1144030862041055284) (lf 3288702993) (lf 3288702993)) (node (lf 614427) (lf 1153055654421626892) (lf 614427) (lf 614427)) (lf 3309863)) (node (node (lf 44531361882121) (lf 927825091357048856) (lf 44531361882121) (lf 44531361882121)) (node (lf 5302198343) (lf 116009483894820) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 792723705108496420) (lf 1876069) (lf 1876069)) (lf 3178861)) (node (node (lf 10671562903) (lf 954875276826345500) (lf 10671562903) (lf 10671562903)) (node (lf 130306155323589) (lf 140753864745076) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927759) (lf 7674593222366639472676) (lf 7449927759) (lf 7449927759)) (lf 113262784528412))) (node (node (node (lf 1409359877) (lf 1144030864524427348) (lf 1409359877) (lf 1409359877)) (node (lf 1324114368224616482) (lf 954876376337989672) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 8117540287063797563540) (lf 6493992581253686394892) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3318163) (lf 9002893910262034235440) (lf 3318163) (lf 3318163))) (node (node (lf 1155085) (lf 8265042144118633463824) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 7600977402648716738632) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241820701) (lf 8560226076996030562318) (lf 6241820701) (lf 6241820701)) (lf 3522869)) (node (node (lf 97316510998665) (lf 9371900836136794882072) (lf 97316510998665) (lf 97316510998665)) (node (lf 99135754527527676485877828) (lf 134155385176180) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676901) (lf 101166479573034) (lf 15906676901) (lf 15906676901)) (lf 3473785)) (node (node (lf 101715094462601) (lf 1008893184392364062) (lf 101715094462601) (lf 101715094462601)) (node (lf 100949364644900102929465358) (lf 792721504474628104) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315726417) (lf 8707655926492527198244) (lf 7315726417) (lf 7315726417)) (lf 918841536971112478))) (node (node (node (lf 11074183301) (lf 711647907975233552) (lf 11074183301) (lf 11074183301)) (node (lf 1342096881098178570) (lf 139646432968748) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 1728711) (lf 8560054939110678544396) (lf 1728711) (lf 1728711)) (node (lf 3375377) (lf 9003074055346641010738) (lf 3375377) (lf 3375377))) (node (node (lf 79174300680324) (lf 927825091356753944) (lf 79174300680324) (lf 79174300680324)) (node (lf 1466539) (lf 9371900865823608832078) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 1153011674492731412) (lf 1843297) (lf 1843297)) (lf 3457353)) (node (node (lf 10134659219) (lf 112155286634524) (lf 10134659219) (lf 10134659219)) (node (lf 8560262142083443769540) (lf 140751649669156) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 1098975076840013872) (lf 16577781927) (lf 16577781927)) (lf 107212047712272)) (node (node (lf 10671579275) (lf 1144001175226843166) (lf 10671579275) (lf 10671579275)) (node (lf 53331750412365) (lf 828755799051681800) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852433461) (lf 1153049058962374692) (lf 7852433461) (lf 7852433461)) (lf 109964249595944))) (node (node (node (lf 40134925950981) (lf 7600770206279531741200) (lf 40134925950981) (lf 40134925950981)) (node (lf 11879669927) (lf 112155286831156) (lf 11879669927) (lf 11879669927)) (node (lf 6510288921) (lf 936849886958714892) (lf 6510288921) (lf 6510288921)) (node (lf 3490077) (lf 9003074065242245660740) (lf 3490077) (lf 3490077))) (node (node (lf 10671497359) (lf 900803493189976088) (lf 10671497359) (lf 10671497359)) (node (lf 46734412161093) (lf 950357387305697292) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 1153019371074240532) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473749)) (node (node (lf 83418980840616371454885892) (lf 113254932578332) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1679437) (lf 1062965522348212272) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 129753110380606) (lf 7315742763) (lf 7315742763)) (lf 1144021517937393688)) (node (node (lf 999887088878043286) (lf 8265069173412979130398) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 53331750363153) (lf 7674728314962298044424) (lf 53331750363153) (lf 53331750363153)) (node (lf 206716105818200) (lf 7231916403891613597738) (lf 206716105818200) (lf 206716105818200)) (lf 123151745310772)))) (node (node (node (node (lf 1138823) (lf 1008918479804039244) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 112155286831144) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 747685508469276684) (lf 1728707) (lf 1728707)) (node (lf 1153061708850118878) (lf 8560090987698906873904) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 900803498022609028) (lf 927820693310439440) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 4362477585) (lf 954873077803057216) (lf 4362477585) (lf 4362477585)) (node (lf 1810635) (lf 792721504877281294) (lf 1810635) (lf 1810635)) (lf 3244331)) (node (node (lf 10035389090457605750796) (lf 7527172385566955733016) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 15503843527) (lf 122606956314666) (lf 15503843527) (lf 15503843527)) (node (lf 7852630117) (lf 936838893184614436) (lf 7852630117) (lf 7852630117)) (lf 3375473)) (node (node (lf 1237139) (lf 1008919572671741980) (lf 1237139) (lf 1237139)) (node (lf 121509793800333) (lf 828739306377019400) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943823) (lf 6567806592340562624548) (lf 16040943823) (lf 16040943823)) (lf 123158389325852))) (node (node (node (lf 2483134469) (lf 684626310076760080) (lf 2483134469) (lf 2483134469)) (node (lf 1892519) (lf 1144030862041055272) (lf 1892519) (lf 1892519)) (node (lf 729159) (lf 8707601870102859120652) (lf 729159) (lf 729159)) (node (lf 3514795) (lf 8707908134668730171440) (lf 3514795) (lf 3514795))) (node (node (lf 15944059559941) (lf 7822347307946563190800) (lf 15944059559941) (lf 15944059559941)) (node (lf 1387172460461588500) (lf 8265069196502723313736) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1843421) (lf 792721505279934484) (lf 1843421) (lf 1843421)) (lf 3375425)) (node (node (lf 114910844559501) (lf 86864908501020) (lf 114910844559501) (lf 114910844559501)) (node (lf 99135754527527676485861384) (lf 1004396186398179364) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9003074085041038983332) (lf 1062942981286101034) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3219847)) (node (node (lf 101715631349897) (lf 900806791724892190) (lf 101715631349897) (lf 101715631349897)) (node (lf 114912858300559) (lf 1062937482117349384) (lf 114912858300559) (lf 114912858300559)) (node (lf 1657385143260479536) (lf 8707664933691781955620) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 1008895937332641822))) (node (node (node (lf 1006706695) (lf 900799095143366672) (lf 1006706695) (lf 1006706695)) (node (lf 1400971) (lf 1008916274136809516) (lf 1400971) (lf 1400971)) (node (lf 1826967) (lf 6567833600744187363340) (lf 1826967) (lf 1826967)) (node (lf 3522833) (lf 1062957276547874884) (lf 3522833) (lf 3522833))) (node (node (lf 112159649513604) (lf 711652306692849688) (lf 112159649513604) (lf 112159649513604)) (node (lf 69823350956063) (lf 1004379691844468744) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348688) (lf 828755799856988180) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490125)) (node (node (lf 1220629) (lf 139646432772124) (lf 1220629) (lf 1220629)) (node (lf 8560262142083443769480) (lf 950356289807319082) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 860263) (lf 1062947379332612146) (lf 860263) (lf 860263)) (lf 900827137522073616)) (node (node (lf 1279038238836817932) (lf 954849988058808350) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5436465225) (lf 828759097586614280) (lf 5436465225) (lf 5436465225)) (node (lf 134706416615636) (lf 6494019617145101828134) (lf 134706416615636) (lf 134706416615636)) (lf 13086654508))) (node (node (node (lf 40134926082057) (lf 79167790317584) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040468647) (lf 139646432968756) (lf 16040468647) (lf 16040468647)) (node (lf 15101272277) (lf 1098979473544347660) (lf 15101272277) (lf 15101272277)) (node (lf 3440927) (lf 1153051260938453072) (lf 3440927) (lf 3440927))) (node (node (lf 113810124955787) (lf 900803493190008856) (lf 113810124955787) (lf 113810124955787)) (node (lf 117111747322053) (lf 1098994316951322636) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 8707745989688981749780) (lf 1876163) (lf 1876163)) (lf 3490135)) (node (node (lf 954846693886673028) (lf 109955995140124) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 100344827939109294114947140) (lf 122607895986226) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 1062957274937262148) (lf 15906726059) (lf 15906726059)) (lf 13086556188)) (node (node (lf 88521357598865) (lf 9371954882630858309662) (lf 88521357598865) (lf 88521357598865)) (node (lf 114912858317001) (lf 9002947931467330224136) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523833459) (lf 1153018273038991402) (lf 8523833459) (lf 8523833459)) (lf 109964249595968)))) (node (node (node (node (lf 1204363) (lf 1144026468625399884) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 139646432968744) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 102762974726248130400632900) (lf 101165808320524) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204243271902) (lf 936849889374634032) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 9597722763) (lf 900799095143661584) (lf 9597722763) (lf 9597722763)) (node (lf 1378164161628233762) (lf 954875276826345536) (lf 1378164161628233762) (lf 1378164161628233762)) (node (lf 1728667) (lf 1044923084010487822) (lf 1728667) (lf 1728667)) (lf 3162419)) (node (node (lf 88520417992845) (lf 9371846792941266337816) (lf 88520417992845) (lf 88520417992845)) (node (lf 1646665) (lf 14161477792) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 1098968479770247204) (lf 7852564517) (lf 7852564517)) (lf 3506545)) (node (node (lf 1253401) (lf 1144037459110920220) (lf 1253401) (lf 1253401)) (node (lf 8117504253868195217548) (lf 7674485120582419595272) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718415) (lf 8707628904894762926116) (lf 17114718415) (lf 17114718415)) (lf 107212987269150))) (node (node (node (lf 4630814725) (lf 684626311687372816) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663433) (lf 113254932578348) (lf 26940786663433) (lf 26940786663433)) (node (lf 974919) (lf 6494001588452941152268) (lf 974919) (lf 974919)) (node (lf 3227913) (lf 1153051258790969392) (lf 3227913) (lf 3227913))) (node (node (lf 24740957888517) (lf 9371900831738748370960) (lf 24740957888517) (lf 24740957888517)) (node (lf 12416508055) (lf 9371954905720602493000) (lf 12416508055) (lf 12416508055)) (node (lf 794719) (lf 1044923084413141012) (lf 794719) (lf 794719)) (lf 3506497)) (node (node (lf 6493974569610265067656) (lf 927828389891653660) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 128107132035271) (lf 1004400584444756004) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 801737501433020464) (lf 7449927719) (lf 7449927719)) (lf 3441023)) (node (node (lf 7969714099905612644488) (lf 1008893184392396830) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 131405532684431) (lf 7674584199774221926408) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679219) (lf 1098979475154960420) (lf 7852679219) (lf 7852679219)) (lf 1144001175226966046))) (node (node (node (lf 9597689991) (lf 1008885487810871312) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416811) (lf 1008918473160097836) (lf 59926672416811) (lf 59926672416811)) (node (lf 9076798002143725928598) (lf 8560081960708442816524) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3424537) (lf 1071986466035187820) (lf 3424537) (lf 3424537))) (node (node (lf 43432789794827) (lf 7379409281792660979736) (lf 43432789794827) (lf 43432789794827)) (node (lf 175926223028272) (lf 950373879711924232) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345441441) (lf 828759098391920660) (lf 141302345441441) (lf 141302345441441)) (lf 3440975)) (node (node (lf 46731190509587) (lf 112155286667292) (lf 46731190509587) (lf 46731190509587)) (node (lf 5302214667) (lf 950373881993625642) (lf 5302214667) (lf 5302214667)) (node (lf 7047028777) (lf 107764488863812) (lf 7047028777) (lf 7047028777)) (lf 107212584484888)) (node (node (lf 10478164980977407000588) (lf 7600959365160463040542) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5436465169) (lf 9002803816279254106120) (lf 5436465169) (lf 5436465169)) (node (lf 974951) (lf 8560081975002093977638) (lf 974951) (lf 974951)) (lf 116561319460908))) (node (node (node (lf 79791760605869319544422404) (lf 1008885487810969616) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040419471) (lf 1008916274136809524) (lf 16040419471) (lf 16040419471)) (node (lf 15101272217) (lf 8707800028486463782924) (lf 15101272217) (lf 15101272217)) (node (lf 3178789) (lf 1153052362060709992) (lf 3178789) (lf 3178789))) (node (node (lf 13892706439) (lf 1143997876691894296) (lf 13892706439) (lf 13892706439)) (node (lf 117111478853765) (lf 950349691261059092) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 1153035863748902932) (lf 1892547) (lf 1892547)) (lf 3440993)) (node (node (lf 116558434312324) (lf 123151745286172) (lf 116558434312324) (lf 116558434312324)) (node (lf 100344827939107644646129676) (lf 129757338861676) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 1071984265401319528) (lf 1941613) (lf 1941613)) (lf 4496719900)) (node (node (lf 88521290481808) (lf 112155286667304) (lf 88521290481808) (lf 88521290481808)) (node (lf 114912858284177) (lf 1153055654153191432) (lf 114912858284177) (lf 114912858284177)) (node (lf 2105581) (lf 1044936280029069354) (lf 2105581) (lf 2105581)) (lf 113262784528448))))))
set_option maxRecDepth 524288 in
private def p26046 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x81c10f8efb000a00dc5d287250cfe053434b87350d3e16ac1508bf509da09f41288bd0843700045f0862704362efa111c00717b22ecc5f3800117c2189c5df824717e2086e10f8efb174a00ec0a6854900022f843138bbf040e2b7c57082bf05820a7410d86a517de1c5429086830445087e0008be10c4e2efc15482cd03662e9210ec2ab043d00160038bd900022f843138bbf040e1a043518037048e2fc42a48ee517ee147c2df8223000a0a8210dc5271dcd026e2918588800f00045f0821b17ee16fc3138bbf0556081c1198bd1000e2f2413a821d173e027412a86970e4a1a8c14f400784662f440008be104362fdc2df8627177e0aac103829f0d4a1c54346869901362e7c13c8bf50ae214fc003409b813a017404d8254846700045f0821b17ee16fc3138bbf0556081c138826f04e62e7c5e48bf500ba14fc14f86a10465087613782771dba2f4210dc5fd17f1036609080ce800f08cc0038254807f180c5fb40378c4e2efc103821b043a00ac01f803b006e146c28f8bef174a2e645f98bf707323aba06ac0d5001e0362127c5490ac5087e2fe8bf6800300045f340c7896610c204dc4eb0465000615c8bc9054a0a9c15e82bb0002189c5df820715be2b8412982cf05a22f441d3824f17e615bc76c86970d3a1c9435a86810e26026c5cc80c7043e012406b817d068f12ec743421f8c4e2efc1038adf15c22e9401d8ecd055e087c5fb823d17e2149477940c786de160a04dc627177e081c5e48ed90d3a1ad4389869b0df2192434b87250d021a4c39a856f15be2b8401b809b1dfa087c775823d17ee2fc41578517174a2fbc14c82e700a20d1c2938105060e0dbc063424f8c4e2efc1038adf15c2199476d8b99006e3c0412786970d361c9437c86810c92087c11e8bf10a460a6408280c706de1624782c6071dad3b6e1cd87228ccb189c5df8ba50c0600ec5fb82af1df90e9e1678bd100020b443138bbf15be2b8476d826317322fcc1cd8665074e0352391c0490e453c0e2518e870716035a76dc627177e098476d4f01813602645e88271173d3bfe386867e87370e341cd84a29dfb189c5df8207044619fc39a869304a2093c2b8809d17ea09e45cf4ef3859a175c25d8ef29df706cc1664ef982a63bde02481749de711ec779842e9deb0e2c25146958a8a1432117c315005100063138bbf17b2000411c8ef480070b9420e82f280030ae45e48bd90c4e2efc103822f0e6a19fc77b8253043e00040018627177e081c167822d17a21a2434a824e84a7189c5df851f04a62fda77bc627177e096c76d42538c4e2efc28d860317e508be5e48bd90d261a1c3138bbf040e08bc11684eb0a7e001c02e8bf5173e3be41298ef69df3189c5df825b1def09fc5e8422f8c4e2efc10382b9179208e41174ef585722f22779c34708be151c2b34eeb9792189c5df867f006e146c742823d17e22f9c56f8ae10a4a0b340c98ef317c20b2c15485e90bc62e9477585d708562fba779c1930a4a170c15e85d708f6117c778c5470ac53bbe23c845e9ddb148c2b14eeb85ca189c5df80370e1e1b142b783750a2e0bc45fb831f1d1d3ba6028842b02f93b9e1a385649dcb14942b14ee380a23aba770c1d51dbf074c0144edd8ae22fd2312c625001518a6314800a8e47035c332c6071d0d0c2e1738399061518e6172851d083a0bd21cac3950712128a317c7350d3d174631c866482df17440b7862f0e451916173830a8c4f189c5ec86450cb10896107804b04491c3639a86868a2f145c1ba85828d17150c2b1462b8c561a2a319ced90ade1a7427786330e190efe1748065077e152c18e46458a5214bc3228bf09db70b3c5e84ed98ade094276bc57509451a5639b86949dab14cc32cc20f044d18be31786588e231cd434946a18d121cdc35043a782662eca1d0c3a7092e0e82323c6470d931c943644627841e3b3c5f78ed1044e013c5d2804b173200ac172850f0a5214bc2998bf117e62fdc1ba841d05ea1b1436486270c561a1c3888ed517a215bc13285829dab09cc138826f17ea2e7c5e4853b00ba3b4e10482329da3083c1124ecf841e014c29a82289d9b146c01d82228c8b16c45f940c98c8a1b14064816d05e93b2e259847709c93b2639e86729d8f14b43044ec58b86175a761c3e30ab639c21acc05906b13b062ee85f31d7f0b84395872d0d7518de2ad855d134d18d639787310c6a18dc3678663066a11040d34ebd882a10c421785c705da17d419b8ebb8e5e3ae638e86ce9d6f131c23e840909c915ae2ad89c48ad315ac27885689783090411c8bc09d6b131c1fc836107853ace6d783711b550d1e1a3833b08bd3ac62bc85a09d233a440fa81cf00510d6629e823086a70d6422483529d5f0b9c2158531061515e62bc84a29d5b12040e04eab8902070a754c6fd1d4f1ce43754ea583b23a8e376872d0cd53a8625581d909a63a7e33487390df90da61b483c89d3b1d0c1d586e38c6e1b8a21ec443087a183a74dc4c906220d841fb83c29d33131c1fe8311078d3a5e2638403096a138a74ac6730e7a196a749c60f0cf61c143a141c58af6128a0dec1c5089a06f2748c195039a07d2747c5250ac116162c285870a193a3614b83eb0176045a745c1d103dd120e0b381a6886b104c21a848308453a2625f8463094e1352743c0a1014a128a742c207043d) (q (ReplayFast.packedGroup 6 0xbf42164f018d760b8a733c1a502c628ea72ac19b140f07444fdc4cd1d163c040fa49a188d23c724a3c7030e0a1afc17148778e7a1adc393865b05c217cc12581a88927124c4a347c382ca076a14fc4c5053d124e4fd87c31e562684262849310ee138431085ff140e177416b82dd0d6e1aec39e872d0e762f443958613087617cc5f6c5a30b52399a43bc9fb0f86131c79589a1039213142498007140e177416b8e5505ba1a6416681b70d6e1ae424381fd17da1cf439c88770ce619a40f4810703b93cae0e889fb0f86131c24981f903f621dc25b82cd1e7a13847954f3d93f61f0c24981fb10ee0a6414b8e289e1b131c757c621000d1a7e261869e9d3b3ce42f7469989861a626a1c4cd033607440fa4a058ab60cd2501c0bb03b127e639d86db0b220374306848d075d1f161b084a28f871f0c5038a05097e27ec4a38f190e061c1435f86fd0e7219a425585e70996124c30f89f905c60a5c6a188768f87281425f89fb128e3c6438187050e621afc2ee846d09261f0c3e282dd05ae2684266819b03a207d44fc80ef01f603d427582050bde280c2e38415097611ec21881731d2705c40144d438b2a166c6a18eaf0401350e24987c30f8a07dc4d081c903b6055c0b68a03082a12ec23d84310baa174c28644eb88da3a242e784ea97a319cc39d81e70922183a4ffc16d095e173c32442c584de0b0e161845d058923a678685ea8d3f3a4c0f3449393f627fc4748f3d098e251c34f89a1098a07240c289fd140611dc78b8493140e21dc16b829714032e940f349fd830a072423a84af02ca2f42249c4c5098e124c4fd84e51e2e281c16b89fc8d3f3cf4263869e93ff3d0c4d084c51e7a131c249847f09ca27ec78b8a0705ae27f443b8299052e350a4fec5dd07963adc203840113fa27fc500830f06ba164474e86129e873cf42638252853b0a7416f4f3d928e281425f846d1e321bfc396865f1e7a23a435289a1030a06940b189f89e7b251c50289fb1d9a268479e88771e8312fc78c8f3f8e061c1435f8f1e9e7b07244fd8f3d097e3c6437e87390cd2072425581db03261c0c38286bf0f8a0b744fc82d702da281c50184cb0bce187c20a847b0b3e166c0df845f011a020418e4f3d897e3c6479dc6fd0e7219a42558bef82ae076a249c4b7128e27ec2528a05097e3c6437e87030dfe1ce4382872d0cd21afc32f849310ee3cf44748f3b045a0b8c08681dd039e07244d04493928e281425f89fb1e321bfc396865f0e061c1435f86fd0e7219a437d873d0ce6129479e88e91e7608b403582e3050a073c4d081c917de07920e7c4990926073a79dc181030a3cec4d04f3d928e28140c98f3b1342072425284bb14063cf40b689f89e7b12fc2908f189d5702347554f3b8932124c0f74f399d4e1ca279bc087010200a279ac5cf0bdd3cce2ca8f2c8d0f104c2538e890b9e1a1a798c6b30e4d3cbe39e86f308893cb62f085e50a193cae14c82971c3e2dac1ef83eb094628041b089fe9e5311ec2184f2788fa138a792c5690ab6358a360c6c30d813c8e3a086e18e3a1b82790c07303513c7e14b82e29e3b05940d24f1b8176309278cc46d0956135278bc6211e2b12dc2734f1388e2156c2f944d188d60fb42684f1181e23a6a787ce8700513c3621f83349e17058c0ed42278a52089a784c0f31d353c1e255869a9e0303bc1024ae18d6e1afc39e87050ce61c0c57081e6818f10540634efd8d36061438381e70cfb1b0c33e4ef3896a101c2724eeb895611bc34d81a51dcf1bfc76ec72d0cbd3b6e35b86bf0e7a1c14339870303ce122426a429f853e079a14ec29d0e753b662668e8a9d9b133412947158e2a19ca2e2c4190b893b2e265861e97f310545fc4eaf83a2066c07781f49d2b0c3422f4bf9897210c25fbc41508612fd617b842c97e70d6c1d24bef81b60774057813e97cf10542164bd98e0a1c0a5e8c1a503b62f2628b865c812f3a540d24095812a003404b4bbf899618625d2c673173f1cf45ccc6b705bd1596291856495c310ec26a4adf8b2a166c28646498826192238ac73d0df5073e0cd81ee81c7073c07181ec8cf711a4209867a8e270b74376c7030e0a1afa359c73d0e751a060b686808d4b133434f46a18df63a2234fc19b1d151a7611b82ca8d3711bc26a46998c1e1cec39e86938d6e0b72346c31106ad1a1e75484228d071cb43764681895e104c23184231d523a2233dc423034a199637587390cb91926211863b8dda1cb4313c66b03b5185e2a186168a9f037408c453f8e0a19ea290ce9f03b5145e39c866889db01ac08c44eb8bde0e9e38187050e610a7e16e8673053b1cf435b4253831e3a2a128c4c71d9508ce25c82f7085d08b623a81a8844701f434387350c7500fe2a8854f08bd001e2f38618800b00045f08627177e081c56f8ae1000e2f64002825b04d2099c5e88bf31732028c169839b043e2e9401d82a9029a088c12982210cfe1cd434f82a10b7e00fa111c00717b2189c5df800504d22fcc1238bf115c22b7c12d8bd10aee0b4c1338b990736026a10fc04901ad087602480ce84371cc401bc7050cc5002616c86cb0d6a1aca002cbf9000a2f2410d800717b2189c5df823900022f8410380370cfe1cd4343869f045a002414e421b80022f84313821d177d00160038bd917ce2ecc111821b17e200045f08627177e) (ReplayFast.packedGroup 6 0xff42b4471b83fa3ada324c47f092629142b48649110a0a641f8829500ea38846a481b31d79192623f84c703fa13945918401088a0c3c52445df895e2192287c16d0c9103262ef8a4d00ca032424984cb0bce187c2cf8a630aba0a4c2c581e314820b8c35d86bd0e5a1c74395871b0b760f5c1e88a5714be12f46af8461090208042874d5f9c4a10e42fa85c70b9e357a712c5f30bda119c2e38d5f97ea299a526c0650192177c5358a4d148121de16b85dd098a061423a887717a1293616b85dd03920b7434c829f0d721aec243843b030a1ce439688fd0cd21bac39581db10ca17bc0ab8a670b8e1f6a316c00b0df218b24dac2031ae518ce2628efc8bbf019406489b50925143e24982cd0b36157428745db830a0692287c5f31ac6177c2ed85630a1e148c29385291aca357c68982e5040e18cc697827d04e6349411c8d40936b131479e47db882a12ec79447d985ae3572358c55d0be90cee03881a885b3223c05d8a60819301940f18493149a1f641008e8b0c4612ac23684c509aa1bec39e86730dfa1ce437587030e0a1cc42ae8e31099607242f985f50bb2110c21f85c703ca079c30f80c9148a26d4240841517ea10c4712842d148e06cc19c833b07ce3962064c58b0c1612ac26284d50dfe1cb436687030e0a1c7c37e87390cd21f6c0e483ed065e0cd42da80330a320b642cf86b114921cd40ed81dd1476037c1ba80c89d1711b42558065098a124c2ae84d50e061c1439885f30bba351c5274e31897626d64da8a4a9a8f132c00347d9949a11b42558065098a124c3ec88851d16135438186ff0e0a1cb4398865f1cce23d4311829909960a541f9855d163235246a38569067e0d2c7184e8b910a124c14c82951aa1270637e87390cd207723ecca4d08da12ac03284c509261f6426a86fb0dfa1c0c37f873d0e721c1439686730cd21bac398865f1382399c47a8e8b0c46132c2ae808d0902072426285f50be6171c22181e501b6064c0df81571476076443280af1496050420a842d0672389276fcbef037d3a2e2498065149a11b425584c509aa1bfc396865f1cce23d44e086cd0e061c1439886fd0e721bac522856907da157c59285f50be6171c21f832f05da28ec4328a4b08f610b24e0c6010fb311b42558065098a124c4e0855d09aa360438186ff0ad21c1439687310cbe1f6447a8e67830a399a3ecc55d1b022cc4599846d09021f6419f8e318be638962ec87dd8326117a3ecc08d09022cc43ec87dd1af60f6c1f38a49148e0c441b08e9b06a2128c07380ed05f63b7a70fc08d09022f5e0c981be938311b42558065098a12ec52584d50dfa1ce437589b594762196209816d0b9e108a0d5c45b037d025619a8eb90cc1019603281ab136a124c04a862113821774149855d10ca236423a85f313771cac4dcc72d1e01219603281ab092602542ae89b5052618844e085dd096e11fc4dd886505322f5c2708e1f13660b8c35c86bb0e721cb4334872b0bda171c2e789bd082a2fd421889b902ae12c47a34e1f892615744db856907e238c25ebc8650926157426384e51a9215a420189b901aa02ec60d49bb88fe177426381fd1d6e13944db83cb080211c44dd8baf8be6164451fcf4d0e5d025603281ab136a12dc2638493147e23645eb81ff10ca139c148807108fa025414c8bae97af01940d584b7147e26d42498bd70526157416684c71c52397409e8f270ad12f5e75b86370ad2360251fc9b5098e124c23f84e703fa219414882990aba38ec2b48e971372035405d8c648caf1b0c32b48898ca61c7435e82e28db71cf436d41ab9d16074424982530d4a07ec6a182cd01f6040444482910356138414c8e1f07be23ec51f807102c62f5c66f8043011d06ae14c81aa91130b3425b84c7092622247ae8621111e0a642ae82930b2238845b58e250af2150c2d04f5d89260a641498e289eb7157476041ab89260a4471441a1835610ec0d04e8b898e124c7458eaf9d5e293a745c55d04a623d423a84c70bba28ec0b185f30e621c143318e67035606040388e8b03f62212129c4c703f2094a032c065137e124c7a189b49eab124424381da9ea70ab40ed4f51834a220e76e86ba80cb01942498d431ea2290425f8f190e061c1435f82e3052203bc4414f518336281c03284931e861a946a181f7111a0a4417186b70d721aec35e873d0e721cb438e873b0cd21b34329871b1ea229ac26185dd0202298c7a98a5709023d542c8860c9eb3104c233816d0b9e12bc2114bf5882a2fd27abc0bb07a6045a7aac491090e076c0ee815702da02ec5338a5f046710541194f538abe11c403a830f07b20cd27a8c88d052213346a180db0bce001c76585ff0c02162c2ae8e8d0b76297c1e583df14c60ef407b83a3073a01340674f4985260b8a389c4bf0e263c62032c1d1099a124c3ee8a4d0fb228ec25f84ab1e9211b46a1819b0bce001c2fe860109aa1c0c37f855d0e0a1cb4398865f0be617d422185cf1cce292c47a841508f610c4251845f02e205cc053806500513d3e17c83a09e932934527819b140e1a9451d849303ee3d244424f4d8b763d2e38e871a9e9312ac25f846d0bba13ac26a8a4b0dfa1c0c20a84bb08f61ce438286690e6217cc2f7855f0b8e2914216843105ee055c5238f47817607827a2c4bd0c113d0e25f8f3d9e323cae14989469e3b))) (q (q (ReplayFast.packedGroup 6 0x82e105825485e30b9417842f385ca0bca17ac2e505e910962098424875b13041d644238826108a20fc413083d135e25f84d68c1f130c30741e5898a07920f5c4c503d5184626186108c1b130c30643b3898618521d8c4c107650ebe26083b0875713041d5422189820eba103c20704411abe36186ae8c631c1431846558e0a1952337c7050cdd18fe392863e8c531cdc31446c78e6e1b1a36ac71d0da9194e38e8652888b1cb422246918e5a1a42373c72d0e551aae39686aa8da71ce436946a98e721aa235ac6b50dcd1b2e35a86ca8c831be432044ef8e6a13ba312c7350c4913be38484ee8deb1c2c27744458dea1112318c6f70889002e318800a8463082411844d1897e13420f3c4c503cd134e25f84d297eb11e425c8bf48c27130c3094eaf89763aba30bc4cb0c2d3b162638ef297c3132c78b4639807a18e21b4c5331d890c262648368860b0b9c182422985ce0c220aac41b02a9083e107822889d3131c27444e7898e139a272c4c709c9138e26384e288671054219442f882a10ba1b6c2eb06d90c1e1738306878713241e1431d85d20c721e2c4c907890f0626483c0878f13241e343c989920f2230dc4cb0c3500060008be083e713340f941ed899a07b20f8c4cd03e11876265861c9cb311f472c4f298bc2171274bc47d1d2d3c9e0c681be9e3b03cc75a41f5899a07d278ac31308bd3c1e0f2848f07593bf618883ff06ad3bc61b083a28aa708dc2a94ee78bf60e8275ec4fd0ac53abe20a85d51e39185e2f286168ce7059c339442d8abe10b2745c4c90622117a071c4cd01c52dc620e8b709cb3131c25a840309c91c0e14a85ba8daf1c1436b46cf8392076a34dc4cd031e074406d81f48cbf12fc34d87030dfe1c1439687310cbe2932331c4bf1e0d10b620a807708ea3964221843f03521984331871d0e0a1b3c39883330bea0bb42e3842c9ccf1c7421f86cf0669293623a80770abe293272ec35306a2149477844d5897e135272cc41508ea157c71885f308821cbc398871d0e0a1b3c331833303420bb40ab842e9c6311d403b855f1c4b06a45f9c21b0be52f4625a83f907392e7e262818503cd089e107822694d3055c5fb4a658abe17ca52fc3fb07391b3639686cc949f3b9c0d046718d8619c2526ca4703511cf61e68a5e8e771cf4261873b0c1d292e2638f148d471c943514a45874e17ca521c5e70c3f132c2c5861e937316d41d5857f17e5223e2ae8669865e10fc2f940c9831e07dc06441ef899a07ba003c4cd000d186606680288843104c2104431899a12dc23f81f909cd0b661f48c808193133407781f280cb0b6403284310192072424986190c4219a447f818508ea0a4c43b8a4285fb10b45fa82fd0b1121de0b188659ea20b8a3e1c1a91372197a334c2d70526280421d8f5a8c33032403281e3096e10c416c86690f86219423e856908ee112c24984c70c3223fc534855d02ca39746808efb1b01219626384e709c607fc09e84090ad21bcc24947c38526124a334c49303c60a4c3e1846108fa19a23e1c4930526131c27384e303fe04f420488648dd7058c25786738b9e19ea334c2d71d8221dc2af88f685b3032423f8065086212dc26381c9098a124c37586210cd20a4c2ae8a450532223c3e182d909ca292c21d843908ce29a420a82e30d6e1aec39e872d0ce61cac0f285ed01ba171c532842d06220bf45264a01898a280216cc4e10806035416c8c1a9497124c149855d0392292439e867303261f0c23f84c7098a0b8c35d872d0e5617cc2ec844303ca036c06e8a6506220f0c24e845e94931adc1714a47888617ca3e1c4930aba15a452c87c31a912916249855d052611fc26381c903fa1c6c2728569080e3524530813b0962064c0df815714770b8c0ed89f98a2e1ae2334c0650862131424982d7052619a421d8439173e2f42442c7170b751bae064847f098e12dc27381fd0532124c218829300ca072437588850876131424982d703ce19cc39e86b711eb0a4c17046eb819211fc26384b709ce07f43758299092610c41498885910a3a5c00380d505b23192442c493052621962b486f28f8701d471081b717b51bce2ae8e3a8dd70194218866989260b5c1498f5b092510c60648065092610c447a81c903c6157423a8e670cba198433187390e3a1c1433486cf0e621bac31085f30bba293a375c8f508ea157425b86eb08ee292c25787c28dd723d426384e709c607fc1e584090802291452480770c930c3c19a45df8db6193a218c0c9098e3abc03280c9096e177c2388a450e3622142338a4b087210ec0e4849305320a54324871b110a11fc0e48bf50862291c06a866701760fac39e89f918b9192624984b70e36221414a8299082a157423f84c7098a171c2ea85ed0e4e1cf433989f903ca094406e8a4d062229222efc0c9098e3abc51d85dd09260194064847f0aba12dc0e484c510ca17cc39387290e5e1cf439c871d0de619a437586cf0bbe292c20a842d05da10c4522864908820ccc1978075079622140fe8250886311fc20a843102ae2fd438d8a47110a280e2588a029abf16f4591c72b0e5a1c62432c49300ca03242ee855d096e171c2f887270e7a17f44324a4d8326117c2f485631c4206dc1ab49f9898a0f2c1fe89f9149121962ee847f098e131424984e709c607f41e58885053227e414a8a491c76) (ReplayFast.packedGroup 6 0x412e4858bf51219412623d808702e606fa183c0470a4e0d2418345778aee3cc629785889bcb15742ad8a249a9b360c6a685b11afd363602580d69a4f17747984645897612f43224bc58aba288a5ddc55d12992ee65dd82470482092c5dc4bbb9776092411e8bc4977736345dd4be3976a349c11d8d18978f2f8c124823d178d2f8e6f2823b17c5411e011801501ad411632b8706a08702ec08d471587f2138a357c5cf0d5d042608481110e2a0792820ce8704393b1e25d85d51d8e2f9a357cf5902da1bc435782b69b4336846e8825f1b6134261558d08a07f36cc61d826b1ba5400680085f2a07b098c6604d8d84863632522c46d0aba291426a4d979b2e40f470c825b1b6d40f612f82631b4940ee00f817c9b2f37e46f582691b2d391e7439017019d33ae7238ceb055e36d281cc7d70f0202e43a850378a5e196281ac04902f9077e25880c303bd0786259847709cd075e0eb848903c140ce23684d4a06312a4269502f89520f9c269502d809a40ae04f80d0a053013c2195027809e014c217462581be18920d2c47503493dce2c8830f1ee5409624683aaa0471b9c7894fd386ba16441be8fd30c19407e5f3901f17ed40865fb8be702a6407e02881749e6317bc798860ca03b1044207823388f208ca62ec3eb0176317280dc57506d940662aa85f2a02f0124026842ea02b156c73f501381ca03ac014501180964022799cbbf1e66186a18cc46f09a907c60e881f081db0c6407683c28a07140c2eb500f839a06540f74edb839a3b6a05bc1850161002e05b800aa01b0d741104f7588ce3dd24ffc46713fd3d362c88612833306647a6430587c60d7418783048be312d42f84ffd88ce11c448d46318c6217ca7eacffd05693cbe0b18cc49d3b156c54046e98ab636022f8c40709d110d605d84b103b9107e74e841e884b12b41778fd48697059c6614325809e0c8e299820e864311b41a541a788260c8437486f11d4e3cbc2e88729034e0c942f84097830a025c5cf4321882610d42128323034e196c2e88f2f0e660c82191c32306563cbc39385f08a8f121c26a434b88ce11d4496433f86960cfc22f45458a8e151422f500b895a108e79c84228ddf12b41be86ef08454026297820ea00f173c2568f9aa00b0bbc21050038bde40061d384d29fff11d43738edd0be6110c0d24ffd8d5e1cca7fdc47d09cd3fe61f984d69fe312ac2368e9e8d9f12ac3674ea989563fc4361417f9d523d620bcc17f002205e237bc3e901761bda7fbc165097d3fd62578ff11d1102c60b184be801702ec05882f10d96002a7f9c04b019d3fc637e85170d9d148629086629fdf0bac2514321864217c27f6c3a71d113fae25384d29fd311740fa4fe78096083a7f2c5dd0bdd3f8e2cf8eca9f4703747d182209fc303740f24fdf848a38a22c9c5990b2614327eecbf717ce18240b9852d060d3f6e2ad84710bba0d74187859107563f3436f4fd98392079a7ebc31d08bd3f5620f86ef07013f4e36b87429fa33ce42f54fcf8dbe1cfc7b94fcd8dce17ca318c6310e613f2e3338ec90db63ea67d481e49f933a1c0674fc7863203fc75a4fc59eae169c1be4fc386ca0e927e0c6cf1d3f3a7c26a4fbf8e622f6426a4fbd813e033a7ddc6e70bdd3ee618883c09f6f16143044fb5889611740df4fb3861e2b827adc4a708c60f841778f5a9f6308a429683a29f5f07d47d6c0f501f600a238ac71509a5171615385c49f571b843804fa988820eb27d3c3cf15c13e962c883af044211047d1c48f03c93e862b985889f3f0bb42e38be69f3b188400347418dc21d043094f9b9d3a108a7ccc04d060d3e5e1d58f230c193e5675384229f271b3419a4f918336179c1634f6985da055c217433188e6171c21982ed1ed20cc27c7c5e71d953e3606d81f481231b54336405f80be02427bfc5dd1efd3e2e0488f89803205d27c3c6e10cf13e1623781671dd53e0e0d28f81888617ba7bfc5910c193df6023804107413dee1ce804d04513de624783789eef0d8c2864f759eb2173c74e4f7387563dc6246860c9edf124430740d39d0e034a392c4770e493db62ee860c9ed707440fa470b803e05d233bc6770dbe1c2a7b4c44103513d9e20e85ea9ecb177430743bd8af20ef41b64f6386ca0e7a474c55b11d13d861b184a29dcf2fd417b8ee69ebf3aa420f46ef8daa1bba775c4a70b9e3baa7aec0db04413d6e2108ea70dfa134a7a8c47717c11b8e1d585b50dc61c7a502c30f14093d360ca80289e8f12841e44f3d815a00a278cc531060d3c5e79c841e9e0f0d841e04ef3891e0eb2775c4d31d52108a76dc19502a9025604a81a88ccb12c40b289a105de199237ac62d0de93a8676e86e708ea291c4d046698dce19a474882ed0b8e10ca748c55b0be919a636686e70ab619a25e0c35d14860eaa570c35d075526e636d83aa92b72f9c39cc051060d1cde0778d428ccb199421043058b220eaa0adc527060900be017815b00fa18a431e473580ca256a396c043008e10ba395c19d00c6117a073c0e700511c9625984e28e3b13044dc470b89823c1a17ec41505f9143e257850e897f12fc7754709897e3b6a382c4bf15c118d623986348df3133474846f7897e3a82379c2930de51b0e25f8f188c2b08fc5e0435984860d6226cc1f9127107a626281e8854712fc26c42a1841a0a8a12ac20d0541)) (q (ReplayFast.packedGroup 6 0x17b2899d109052626ea898c6c10de1435e2f390d6923344c41ef83f1123144c642183d7108d40c620390309f0310ec7c05107a20e0a7a780cf9f052e3c021dcc4cb0bce064c76583b908bd3f362218fcca13f11c425984770bea427a7e5c0dd06ba3f2c0ee51078d7610ec883509fa13e19ac5f7512f93f20b8a87dc1c908ee0b7414f86b90d76110c28b86e70bde43ec0ed4f9f8ab611c437385f5087e3c4a0b4c16908763e7a896c2d71ae505a625881c90bba0b5c7dd8f9f05ba1a642e485cd0312062c35b86b90d7617e435985170dce184c0ed81dd0be614ec0b480b50de9143e23385cf0392143a895c29105c144a62ee8a44a24f3f6c552512586ba448e14989b8a243156c5e2511f8bce3f8a88ec2930aba26e275fc2d71d7d446e39986c105b944660c883149d7f177439d843b1d7d3c562f48f14a22f132418884190bc6117a88ac72d0381441606d91049f770b5c2ee90bf05ba10ec7dd86baa227156c760511186ce3cb2887c5c70bd9443614685b882b7056c48846d987d602f436c837ca21711f41fe84e2a21315742f64ebf9d7e17ba2bdc57b06d9441e3738f8082b70bbc0ad44ed9d32431406d84eca20b0a1409f40c788ee031a881c47d06220ff41a8422f85d208ba36cc1170cae1b62880c64f023143fe2ee8aaa9f3f177485f45f58dce1b342fa8f9f065d438e32981189ccf15548624d7588ea177416b90e281f30c4407c437d87d602f42c0837c82b735d40ad8d788cc338947338660a1fb100407650fb82ae171c06350f9a18a29b21bbc2ed06ed43de20082508447082402c8222a12f171c84b50f5850e0b8a879c5d517ed43c627b84ff0ac143be2a28560a1db13e42808562a1d7119c7cd50e996a22c341548b7aa1cf23c403a8848a017173c0b3900b0d6143962c085bca1c717bc3938ec90d663dbc5cf434d869a15a2870c04f2011437e2b48d62a1bb11dc0638f1920f5436e2c08381851e02f46304315862a3bba1bdc37b090a0e0286cc6b31ec9435e11a82ca85070ae414150d58bba0614718503188020db2295c0dd07590f1e295852d086503fe1e7903081f303e41e380ff00513d7e23684a90b9e3d7a869c46d09aa1bfc3738edd1f053d7e1f082ef1ebe134a868c4a30af2167c1b6450389e6140a17ec47905f90c662548318a19f1cb40df50cd8b76432e7a586bca193156c7e650c78b9e0c22339d0a3088619ca862c47d07fa1a32760c2d70e7610ec7604d5f9abe17ca719ce331c7d430e149828d09251a4e16b8693217b3b2435990bca1830a2c17150bf85ae0a7c24886989c67352c2708e328ce712b4339473b8bba0b5c1708a010d6e124439d50bd85ae3d942488b9ea1773b2435981e909223d9285cc4750be5389623a8e24a16f1b5c38f50b58c422efa2dcc5810b710d1e2658415068d3c9e23d81711e4d42b613b8eca81d703ac11a90ac9b43368485a826904b6383285ace3d04c637d2859cc63083a302a6f7cdef04d609747024def9c5a09946f74155831a0552034c19100d142c681b86590a661822857c59114f506ae22481aaa15b0c54034508d811a423c8464f1788ce3cd23c9c7910f2600a25ddc55b177526e62c88baf0b7610dc4dc8716975f17745d745ed8bda10e42fa4309895a119c1844a3f8b9e119c149855d147e1ac2184c55b05de3c5c2fa40f981f20c2220fc471095a0bbc2e7841ea157112c5df50a9977e3ccc2258ec6a14f0a3416d50a588fa0ff427250a388ea059c80350a181e6167c1e3509f97ee41ec2e382ed0bea3aec197509d8b220f442dc509b88021394224844d078612840f65005895a401284cc2ed1b210cee23a833aa12f11d43584eeb88da3baa748c46b1d212ace1ed8ab2a0a311248284eed8a863bb238ac4b50e2936360518d8ca12b01147684ffd88ea3ff2849c19b03dd41ee23b907a9d5f11e47574ff582da3fd25d2cba503d13bbe20a8eee877b0f5418783aa867b128c05383bc80c7018c19e831ca1230744266834897730b9c17484ff09ee11e45dc508f89fe13dc2b14fd387a23f4a5e8c2e705d62f426c8c47709662f9a5edc2eb05d2100407983c297970b9c17484ff09ee11f42048bb98ac60d3a30acbb917b618546c882451795423617382e909020d52845c60f2113110c0f35087a10a38041348deca10b096c1318e22a107132c20b82e90fbb179c3ee4ddf98b231cc12f8c4897b72ee45ed8dad0476377a840c19b059132e665c82ab196541fe40f881305de20c283ec5dd09d541ee259842e8c6711fc5f04359890e1244319430b809a14b4185420984120d6283cc12f053141de09880ce96372c44595826916352da65b4826115f541d62df8254a0e709b45c4507196ea2bec12e8b68a0df14a4836c045041d41ae1ba8a50a0d306cc100506788aa115c11a80eb00d141962df814d04a9418e36686489c4b0614712506184fa0b2a118c0590461417e26584c70c4507660e484ab03b1417626b82a3090a10dc1d6505b88da0a8a7f5c4631fd5191e26384cd0405139e23f84e6818b00e417886470189416603e86cb0c85415e23f81fd1d89415618783d50759414e0808d42a057010408e902a955f0f9c5574ab387a20f5c5594aaf87b60fb45574349897a128a114c3490a4e011c114505188b60d0c0df442588ca1092827c46b07aa134a826c46b0545) (ReplayFast.packedGroup 6 0xbc03380df05c2020419f84cb090202340c985e71f1e06fc2c5827d02fa012402781490d2e050403283cb226e0bfe865877a829304fc0a4828105fd0cfe508850f14690bfe149861516320cfa170c0df005e019c240808d0326179c04081bf12aa25cc765899b04fa162c0be8a3f00920f2c0a486970281037e033802f01be0b84240808d032645040df42e1890202340c981bf02ae0b8417f83b985ae357218ac46d14f50bfe23687e512ea267437e84a70b9e3e52170c1931d5e412410786231ae6348416b897512ae08644b340df805e037c03342a7890205cc17f40df890202340c985e7037e3b2c0ab80811d5211b406f89490d0e254a06fc46d1e563a2415183db01bd09f60a8815304f902060c985e719323b2c24090830996105475784bb1dde0c5482483131dc215e413e82a70a19019e01782e11312019c55f80811576143c53f408185ae17740e484bb08f60b747dd86990d72171c243851717de2fda033c4cb0326179c53f850f1576105423d904908be0eec51285691bca02040338ed117c50b861dc82e10d861c1c360871305ae289c1718bb1850e0192170c46d1316253416b82e114f71adc35f86b317b2456a170c2e1050e25721dcc02f077202040438a7b0777064c2f38c991d96132c20a84bb08f6420c22f8ee10a960c741dd84a287730ee46928d4117621c4c28782d715792ec66a086c30e0e1b0437f86e708da2a0450585dd05ae2ec26a0c98712d641f44c54d25805e064c1dc847b037e055c754846d131625342ee82d71a4a135424386989a4b177437f87070dce1b045d8c5f305c2092c5d843b9805e0ee453dca7b0d861c1c3608a3d947a143c7a48a22947b44dc51e4a7b930e3fb44c3896b129a173c88443b98326179c64c846d08f63c9c82483b9210629ea64cc21504220b2a53dc5e71d961054265845f077e29ec0a0813f07960a144a382a294f7179c20a84cb08be351c1a3802900ce0b2c48ec4bb082a17f41688ef517cd0ee62f38ecb082a064c265847b08be0efc82483b902820d1c06b43b988f610541dc840a920f0b742ee869912071ae428b8f548ed315742dd469784f23e3a315c2930aba3b022a0c7011e961dea017c02f096e3adc2a0890302b2247c2ee82d711960724287829f0d32246c21d848721f5150601784b71d6e3c3434984751502262c0b1850f0392176c55e865d04a2145c20381db09622ad20d4c1c9053d05665f0844b2169016e2e380c6805f00bc0ac805b0ed61da448388d30a1e24b4757891d05ae24c42f38f8f15be05162e985c480b700bc0ac847500b61a4c0c28a91133e058c0e488770bb60a1432d865d1d92145c0f281db03ae036c25880af159610140a2405b830a351c7c785e7059a430c6a090ad04e609e46928d2f1932027402e84750bfe0b8c6b286bb0ade1b9c76e820b03521a5c31582091da6150485c402f805e056402d8a7b1abb188c6b94a7b85ae235448481c909561b0c28786fd125e3aa428b815703ba08cc49280c311fd24761668d5c80b7016c3f3c7070d821e3202dc46d0d863a2402d84d48f1b430c171477f87b61dea0cec19d21ad016e25488d100b60a8a3bdc55d052616ea314c311214103ae041819d01d500be0ac802f097d16564ba8167133912fe3118630805f11b401783190d863a24151805b07b618a206fc59f1329016e1e58bb907b63e3c757859f0b2a166c4c6878d0a1a174c5fa402f88da061437d86fd0dfe1c1c76485171dba1b040d4806b097e11b437f86e71dba176c0ab87e70e0e1b0408288ef02ce1dec3bf8f8f0b16167c4b783db005e25b4202913a805f0f6c253846d030a1bfc76e81a90bb61bec36d8fa7201a10fc02d80df148a00ba477d13712c51f9e25d847917ee171c2f785d90bfa2efa3f2c6c31d122672314d11f132912fe0e484ab22090d662e9869e82b345f40ac891d030a29fc4c48877052628920acc15911961b0c38386c105c60a4c4774159830a0d640ac898b01622a020acd17d030a04148bf81c90d8602c425f86fb0dfe1f943f3815902c23b2476e81e503523e3c2cf805714f6037c314863d00fa157416690dea2ff45f42f38ecb22fe0a8c1ed859f130945fe38386c1226e25728bec46d08ea247276fc4ab0392023476f5177943a45dc53a516b8ad245aa8bdc0ed1dc109f62f38ecb059609f416a51798aba252a8bbcf591e7244228bac3510a4e158a8b9c1570d9d45c67d3897a8c4f3a8431346e58dca19f40f24bc99792176a8b7caab0bba45b67188a1aa2d736042ae8a14a2d3351c4c05161a2c224328b3c6e70bd545962bf8ddf04ca09ac6f6516386060e7a8b0c65f142d457e2ad88caa2bb0b7c4fc81dca2b7151c7b24fb19f620e7a8acc48503b9455e4fc9152a2ab101c12851538962030c0ee5107a20e0b728a8c36107f60e8a8a7c1571ffd453614582dea297145c8a4c0b903b9451e8618d48a26f0a3417150bda02e034217fc2ff0e5a405c81380549f670a4c51443cd879a3eca34fcadf1f1d0de61ae809106f10d6623682d70bba061485e83590df644dc34f510583ba079417180af220945162af85ec8c630b346b4441388e2156c18784130c61450e5fa82f7011a101472e514182ae3aa289fc3f909c944f62048250a2770b346b0513986023642871d0e30e5d44de24484d4a00711b480151358b9e)))) (q (q (ReplayFast.packedGroup 6 0x11b425385cf0846442217ac97909563f02170c4a9005e0bd424582e0897f1da450d448b801212045eb8157095211b41f384d30dfa145c36783e7001212045eb8157005e122c7758968891700bc4be42e188da29b450a8a9705c2173c26983a722110bd6004819308f62f5c0ab84cb0bce105422f830d095211b40178fc1095211b41f384d30fb21bea107ca97200e05b44bb40818bce2a6417a8eca80cf16444bd4009805e083c03384bd010224040048eb70be245544858ffd0c4224442ad89151eb2173c2ee8fd080130204017890100ce0dbc10781c9122611b425584d50df61bf437f87011d923a9c37386cd1e963d64488848b0ab60fb42f98443087e079c19783350066177448a8f8f0b1616d428c800889170dbc82585c7221223b2040c067097a083c01780811d6e17c42038ec50c4209442248179097e122c0b28095197a0f5c78e8a70897f29b404a8a96891706148b74169815e075a04ac1850dd502060408095041e00bc0bc82cd1976058c0b28a72812b083c033802f012a2fd42fe863082b7004c0128174812b061454c80b114d9019e0178067096e3adc04a890d12160f8c2ad8169122a122c487840104a2056a245c55b07c60d74187859106131b8c2c0873482d312dc75b890b0ab60f8c3108be103c213a4225891108021874184890f0b16171c1ae830f0c1215fc371409580ce12dc75b802f1e1a1f34017820f00ce12dc75b8f0d012a122c0c284c5097e11d42b4816907c6156c2008d78897f11d4718866521fd122e0c28a9b152e177450a821b88ea15745f989a0812b083c0338f0d005e02542458aa30bba29bc23a81630436176a245c09500ce00bc0c28f0d098a11d4128840108ee12dc2168169943e28642ee8304812b019c25b8eb7005e15a450a855d02d1019e0178095121a019c017820f1226122c25f8541121512fe25d8913122a177423684b109aa1bfc37386fd0a2e072423c82cd120217bc2e38f532042354a033c095005e244c486806709172444017846d041e12c426a86fd1d4e3d644804067805e025447685e70916242c2af89131d9615a4033448b8c3e23b2241ce8701ad0cde1f68336812b025425f44458b8e3f9204ac185041e07240178445012a12ac241865f22c2286c0b28f5a812b156c23a8094890712ec23a866307da122c33486fe888b083c0e4802f088a120c0c280b11fee29ca222c1850392111450e8a990c3f157475782cd1ac617662b185e50a863b2a222c6630dfe1b9c24580b10889122e79d8662888b11145364095943a2a84718807707c610fc04a4483943a2a84554855d09620594313444588f212ec5fb909714110bd62b48a150aba019a004c00905e90c161f183050b220d7418786df1f2e122c22243198bb2187a170c3ed07ce2a4a107c02f059a23244b4894b22f2061423a82e1130217742f987270e621b6c5ec8037063225e425e820f1d6e101c4bb825100ee120c4be431988ea00bc805831912fa25fc25d82511d6e10044bb830512f50b860179179129625a416687e512f212f4170897f1ac615a42028d6107b625ec1888f0706c21664776839d05f2158a3f2c8c908ea402c4be8f51119225fc2548319148a1bec21f87d98db63e3c2c5859f22e11f365518a93142e435448647cb85124392374c69912060b7230bc04f02f9159630b85651d1e18221dccfff0d750c561368d4a85c318842f8427d87da0a8a10dc21b1e25021e22483c2805f00bc2ad8315005e0c7c2b483b905c2021c6c08623096e415c23f84e50796100413e81c9142628b4519850f09620c3c84f8a36862b00bc18f85690772156c6c085e71d960c548a34687899e150618f85690c461ba21ddc42f1e322fda1dcc02f05c2021c1dc83ed209a1c1c360913709250ee64aa84b720ae11fc31984e512ae0f2c200894f1fb62542033c59f00cd0b8601784710abe0ee40e4833f05ae0b84017855f07720c7c2b48d810c4612dc043847f09ca0f2c82b8bb11a9204dc611806501860b8c54386bb0a1e3e7c564433f867e0b721dcc02f063e15a4170855f010e360431184b720ae11fc27283cb063e15a42af827d132625d4863899d1f3e1aec89b8966867f0a7c7e686ba85c30b84017855f063e15a46c085e71d962ec46a4831584e6019469a85ff1afa09941318c23044a346217fc04f1da10b860438633005e179c765858b05c2167c4b28997226e0f5c17f42e187da1504826427d85ae35b20b4c2cd1ac5052616b80df862a0b72043c02f01030c7c1668f2480cf102c5578d78805f019c017808720ae18cc25b8eb708fe13941e584010102072451e86b70d763b2435986e701be177416b861303ce42bc21d850f178a17ca06fca810a1e2af2043c02f00ce415c31984b71d6e11fc27283cb080202040e48149010e43740ab81b50fb2037a0a4c02f00ce415c31984b71d6e11fc27283cb080202040e48bd702ae037c0a487cb0f9a28840b48a0a82930b5c2b4855d1ad9037e5138ab509620a4c51d4081931625345dd8983224a2612033c02f00ce037c0408148841f188c6b441498292083c1dc8a910a1e2b4a107ceaf09760a9c10786231ae6348416b8a91147208640324149811a12045eb8157133e25cc2ee82d70292266c23385cf1e2e3e6c393848721b1052675784bb054e083c4b9895512ca188c10c8dc28103) (q (ReplayFast.packedGroup 6 0x18e60428eac8c4b03cc1fd83c586c20f1230ac185034916e603581c08b6b13243e24303860610ba2a0c0dd1f490ef6236855b04fa0fb437f914f0cd10cde82c82f082bb05741ee8fa283b303740ec430d851e4392170c28f0b71083e03988e883b33e8c0aec441075d039e1b083f71f7102061ae806f81ba3ea2036c2f90739018e2ae87ca805f00bc004808120ae018c18f806d00d6039c53a8a1d0abe01bc0da90de80df415c50e855f12fe01bc55481318b9e3d6479c85ec80df415c50e855f100e202425e847b17f210bc2e385d30baa0bb4037830d061e2a9c1fd8f070b261502073c13101ce01b4035806308e20c7c040802f0ad2156c1f6815d03b212ac0bf84d10cbe1bec37f870107f61b6c3668f4b0c29076636e894a82bb29cc744865f0dfe0fec366864914e104c603681310d0d039e004806d01ce06d4031855b063e437a073c0090102018c036847b00d611c425e8bf9085e171c176855b0bda1cbc75c833680df11c42f68ebb066501b601780090102415c0368a750b6a002423d8bd702e600bc036808120ae2874031831f0ad2201c4048f270ab629d40c9806f02ba2a9c1fd8361028203b4073415d805e0204004905700da20244038a7500c6156c23d8f27063e15a450e8bd702e6064c0378471097a0c3c1eb820f0e32404c09f8285175e16ec5218aac80df032c39a8ed1005208645a28dcf0c46247486b406d805e018c2ad831f0ad211c404084bd0012415c1b781930d0e0f2c1fd82e1039212ac2698541164e2ed459286fb0dfe1c042f38ec90db61b9c3668f4b0dc61ac4036806f0dd6327c0ae815703b202bc30a817f077905762388cbf0bda17cc21f832f05ca107431c880114e62a94362815d0c491bae06d8a4703c91b8e238847b1d2a083a170c0810d0e0fec1e58063097a002401782e10d6225a436ec97d0b9e3fac1d391448d63286c50485cf1fd61bfc3738e90877b04fc1428a7114e63fac3808f4b0b76162c2c88f8f14ed0b8623d897b1f3e1b7c37f84d1090a0b841de468780c6156c18f85690cbd19965f88dc9047637a232fc3ed1af1189e85682c88c2b11c425e8aa50ab60c3c19782ed0e3a162c2c88f8f155507662558e9f03b10b862c585911f1e2602034c23500d1018e03180090102415c01782e114ea16d655485cf22ee25fa170c00905c202342408193037e055c040840500c600bc23685b5039212ac26a86fb0dfa3b2428b81d9015e050406d81e50886291450d817f141116d64b4897d0846252a170c02f00c62a5c004808120ae0b8454c448b87b62a52170ca6d02fe25da031c00908f602048a180090102415c0318623005e45aa031c00908f6064c20a8081097a415c01784cb0bce117c17083cb080a0fec54c8a6d142a15a4236855d12ee072425584d31ac61bf437f87010a2e1b9c7a586b11d96171c7a9858b0a962f9c6aa85bb1d9e018c15c82850c290b86004847b01020b840468bf505ee3972170c0090bce020482b802f153228542b4855d1af20f6c7f18a948103002401782e1010211c42458aa1096e11fc31984e515460f2c20085dd153a0c3c2c890c91f9d122e04085b5001200bc24584b708fe18cc27283cb0802189c86391271555189e53b8fdb14e1122e04085b505c200bc53a90c7155102062da8009005e020425b86331d6e2a6c5498a97091625da30fc45303223c3a245c4670bba122c53645b5805e0024170847b0976187c2da8aa10c66094455183cb080217747cf8a9d0dbe1cfc7b945b5801211ec30f84bb03260c7c2da802f05c241241dd81570cbe09441e584010cca07243134665805e26047ed897a8cbf11ec25d897f03920f8c313cf9f0cd60bd218bc31708bd16d625d800908f6187c01782e10c6628742ad83e31f3e1c642da461f801200bc25d80810c663adc1288a9b152628541e584010aba2a541ae89b9079b0a2439a42e185c2133c040802f0c3e0f3454f897902ff05fc74443cd805e133c04082e10c3e11b41f084a91ebe134c37f86e7079a2aac2ee8a6514350f3623684a907c2134c37d86db1ebe179c765858b079a167c552461f88da29bc53983e109520bbc26986ff0dce1b344478a0885c300bc00484cf01021a1c25d847b0326105423684cb0bce117c186855b05c225e425584d50dfe0fb410742e188da0f8425484d30dfe083e23d85f4810300bc040820f15422ab453a897f0bba0b84554846709150c262c8874115c10b86004802f041e2a64757841501022ab4240808d1542064c50e861f086e0b842ae8aa707a216441ae83088c3f0024017820f1532064c50e8eaf082a020455685dd09020234550855d0be61cbc7a582e1154e0f442dac7cb0e690b862648efd0a8a158a107c081041e0024240846d005e064c17089790956135437e85171dbd0b86004808d0902064c0df815708da00bc2548fc1095211b44c091790bba0f9c800420f805e2a6c2ee802f152629b42368009041e177454984a908da12ec23d897709aa1bf437f85170dce17bc2e3917317ed0206017808105c22a62245c16d200d0b86017897f14ea2a841708aa90b9e45da170c02f001202342408193037e055c2f381c9099610547778e8b061a2a9c17086dd0a2e0bd60ef873485c30f445e04081805e0024170808d01010b8601782e1152600bc004848108da2f5c0ab82f48847) (ReplayFast.packedGroup 6 0x145c37386c117ee10bc0ee82e30b8e17b47c08109116a00bc5168ecf0496091c6e081b7178503a61f78925150e11ec25d80e313d6072440c881d147a1c9445a83cb1e3e0a5c35b86b90d761af476485170dce3e7c3298f4b156a0ff456280dd114a01bc7f080e90232045c2c7858d06be06240c58f810ab200b42e486f487df19f407189eb0c2a3b7435d913714c1038e071892509de0fbc56544ef81c624944c984b70cfa298427788b514162ad42ad83b9226d13be53080e3124a264c33e828b017244bc0eb4335866a07b2071c993019222d40718f411595049e7d686f881c707e423f80e3116a0a5c4c984b709ca0f2c40c881d150e3c7c35c86bb0d7a145c75386e71e963d645648f9f156a0ff456280e90aba28b2074c5ed0b7616f42e385c90b9a163c2c680c709de055c38781d70172160a071c99303f212dc23f84e5031e207c40d871b01c6049c55a855b150e04c456487cd1e4e00a407481f087df264c36183ef0e6e22d21f7c6ff1dba1b3437384cf033e0414102888315921d1455a807307de07b40c28f8113d6073c19848838dfe3b74267819f132608140b286150d4a27aa3a2c1050dfe3b7437384cf033e08143a285c71f020cec516474588f21bfc76e86a513d6185425d8a688e7707ec35246e18d823c7a33ec163150d151e16b85468cf319f43a286790dc203742c8822082d3055c0b4405380a640a2382c20517de080a307c7051fd517ae0e48a0105be110c35b86b90d66145c7aa860e884312ac05c8113851617aa088c165084100261008008821f058c08781d70cd6145c76e86b90342044c171410f8222043c171888303411bbe39487310e66145c01b86c102c6075c39d81a0891f123c3774bf38b3e186a198c33102ae06825f8c4bb09452fbe0c78f6a928f251c3614127831e07dc07181271e6d17ae2f584d6942f072405d83d31f951cee08682e28cab061439d40ef81de07c21a1c6550d7d070e22f83430385084610a82110585254e28a89528ccb285c6c782430cc9285e10b82490cc912661ae84990759184e2ee86128abf157c2ee8a1697c707840d980c6949f293c26a4bc58b9e43aa381c55d0e052f060ab80c6977702f41bd4bb5842a084c16a4b9988e2357a45fd0c30e6a0a24147887a818b0cac06247dd89961f7230fc2651b2906360c6861e8af3132c86843b58af20ed41b648bd8bba3c5a45bc0d5097a3a1a452c3df03b108c601882311dfe3a1243ecedd03d921c642488a490bb12d489f452182c61482424c85d109222f443888bf0bba291443e48719f1e162c43887011e96212445e859f116e0f6c3bd887c90e3217442490331179217642488bd09562172424c8491e1a22fa424c84910e218ac43e48999ec21432445c3f907892126129885d10923c3445f889902c6414c45b888b0b2244dc35b86b90d66145c7aa8f6c85030a046a147058cea1bea21ec6b7087a1c1435984391edd246e16b8c7a915b0b5c2a38b988f97066c4fd4077878e10cc5fb839908f23e62038c91b0f9601dc03888ac9237439c48d4bb186e20ca41784b4585520ab468f4b27802e003c049408f802e003c047403b8a3e0abc01d820686a340b48158350964b39a46b884e11cd529ee204847d09c528f60fe84e683db11cc7904085890208bc014808506a1049e09381cd03d9020636d8ec9039202021bcc4b1018e36440ab82ed06f2075a1d9c40107651016046848109720bdc1198405054e0d440b8822f01963d8a51dccf505523922519ccc50552356a512c5ab0b623a02184c3d1061128862c886749433129c25484ab131d285e2369000941707ec75b45eba08a045a268c46708da2a321d3c46d0ab613441d385ea9373106c20a817c9207181c25147cd88f605cc86746898a2a082417886c70d111d060db808e8e3f3d640b686f10ce2075a372c33d1fd10cd621d8441066919d636d86b30441177e23a85ee80b7055c02d448599960ab46df4437807e3f5a037c6db1d9201ba1f4c4a907d2135a1d5c7170e3e1b6c5ec84d70546121421b83aa8933177c7ab43af82a205d2110c3af044210fc7b843b381e2240c0fd849709320f0c22d81ec87630f740ec86fb0f9a1d020f5c1eb03d21104221848f09220ec479183b283cb0d741e980dd096202ec0e481e50dca19d433c86d30ca63f124d0c02d0a220dd44a9c32b05e1254614b89471ff1253625584d49293035478d47d985ae42ea0ecc6db1d9207623a0c4d7054612143ec452b85ae0f743a086fb0a55240e0fd909a8c93074c32445c58bc61712232c4652009069e23981a691db0f447ed48e9882a391a447c4751f05200625d8fdc8fcb0d8c2be461185ae16442a3452b81ba0f7430882a30912121421b81e91f0e14aa3ecc43b0dc91f3624484d68dcb0374372822082bb03741ee84d70df63b2c76486db0b160572384c3ef209918461ee84d70e821bea2a3cec90d6618443098491211110f616b86b70d7e1c243598bd90a8e10f23e5c87d00e6288a312c59f0c491f162028f4e8ed3095c056448b87da122a3a0c6db1d9203740f581e908823bca25fc8a514360a5425f471d8bce326434f43778afe0dda314c3ff0c511bae06d90548dc7105c7f746dd87e60a8a358c89f07ba2a52343cda31ba6099461d466987de0f54451450789ee141c2eb465f8832175a324c2a502a9))) (q (q (ReplayFast.packedGroup 6 0x221e25b84e29107179c311481b8a260cac00148198b223622345c4bd0b69183e1ed85910c1d07a60f4868a85f70d5c1a982fb045d1a2e786868a875b199c33586db1dba0eb422081a483d301940f4473d861e0f5c2c890251ed91cbe039855b07e23c4c39787311d7200dc19a41e983d2206423a895d0e7a1cec42887350ab60fc414b8baf20a6258239ec935103206140f4895d0bba38c424941e990321cf418f81e900ca220c0ff881900ca220c4288735052e414c6a1896101b6206a441c73b126a1a4c39a481d82c612bc5e2481b8b220f7c33a8a4890331cf403288c48e8b05b42e785dd095e43aa39ec73d092618ac39a473d80ca094c49a46a18a8e1a82313c5e70c4d19e647a84928cc30f7c33c4659a256124a0f5c0db1a8507a60f486610e7a019432c874510a239644af873505ae0fac0f5896107fa35aa32cc0650cb11d1625b871a8e7b198423f8be10d1701944b341e581ba0a5c0f28441093119e616b81ea8cb33b3449a41e983d2198432c835f04a626da32cca510e6a257444380d50cb107a63458a590e6a2574330847f096a415c272888707960fe45298ecd136e072416b80dd0cf207a2345c6330cc107ae2c8867901ba07aa330c66111ee1cd43458887052e1a944db81590caa2962387c5910cea1ada345c661005e03bc4db46618e6a11f472c866111f2231425b8be1214a3adc47f88fb01aa20f42c882970176306c6138279180203740f888d88cc311f425b8eb70cc119f614c8e328cc32f8439a806510a2259c14b86550d4a24d232cc0bb0c8b0a648618c1a8c5f06140f245cd82ce176a2dfc0bb180116f681383228adf04144a445678026056c86e453d838a0b52298c0431f150f560198952872f145c21a417b808605ea17eced705f90e2e27e856685830afc160810880a73b540298ed0829712c450b40d981b20f5439e40d994ae0f3c528403b809a3c0a015c02b0296099412f803b01b208947678c2081b303646878c151a2a0e2c2d78d17072203521c5c137024316bc68b40d98716343c60a8d191a2a149c06c8d170b4a1a2c68e40d3809a3bd4069405d809a035406783971d0d00ae0a5826504be00ec015805d02420e2e11382251845048601985190ade343c60a80d91a2e2ec4362871105320484648820b813a082a193c4bb086501760a5826504be00ec1c58d0f182a41e45d5402b8296099412f803b00560c7c195832700ba0e2e1128ed1008a2e42047c47b17cd01766878c1500ba2eac020838a80bb04bc09b8bb28057052c132825f007600ac6878225183500ae0158225029600ac28c82651daa3b4484a8c29009e2e4460280030d8a1c341048c1704ee168c613402b807600ac68582770b463472015c03b0056146c5d5402b805614f401d814b04ca305428c812f0a62324406a836f00ba0bc4362870d1da500ae01d814b04ca30540158033007a2eac659812f019e023c0da867c8a6301040978fbc8a370cac01985810d11052e69785311a62146c01d8d0d1daa34ec28c831f1da2089432c804f008a30642948cb5175a0dd469a841d00061b14386862f0b7a34ec2df82431a460ae40a545bf941a2fd45074003807a000a298c03b1d9e343228dc03b1a1a146c1138d348a3700ec68682ff0a362eb401d8d0d1d9e34c41958cb5044a30641ba89a10d8a1c347688ed51a76107469785310b7b0ab469682b90412348a298ca7d14f212e4029451b80764254686438b964e033a01dc26904c609b46958c19007641e45d6424f8c0a3f2201dc26904c634ac2bf8217007616fc1368c190532093c09b83291a65093e018851b053204dc1278d330476348c13b85a51a71093e0828121026e3254699805720b22ec206cc137053100ee2bf8263049e03642de870f007619820a5d0651a5900ee01d867f0c5e0abc131826d1832013458b857f0b9a419469682d11a7a180478140d98afe1734131826d1832093c06c804d00622c5c28d8645040e19fc0a5838b1a75052e317819f02ea052c0a990751a59093e124823b1a6a348c293824e81b3098c1368c19009a00c41348d2b0a3615fc2988cb50e8a191410386850c82036403c4645809a2c5c2e6838b0cc20aac696815302fa12ec21386091d0e247406b438b809a3b8c2158397071605f40a884a28a63098c1368c1904d234ac58b851b0afe173440c82a9055e34b469d8531009a19141688f029033013401882070d0a190406c80790e8b041402680d51f7a0e4464a810b1a65036602b8c95013e0362387c5fd1a7916fe2df8d148cfb344c1318d2e80ff1b2c321807e8cc334ec1318d848b9b2c541318b288b7f35dc1318d308b7b40f465a458f836a0b322c6c70d0411160e2c180bd018620da2c1c84501722332277c0bd10e105be6be832b1aed053620e803d029a16fc156816e886f10dc13582651a5510de69b825d1a950fbe60d8c2504be30620f6c18508ea156c1f880730cc207b2074c0e3132501be06e81c901720a2c08b864f0ca201bc28b915881c7038c4f580e91592143c54340e987de249407189eb01d20d7c45a8f1f0d72145c2778157086e075a277c0e9018e171c8998a2c886f038c4f583ef124a03a41af88b5017229821afc1fd005d03a631180e8821308d421b40e981c627ac1f7892508f612ec0e480e9159611b425586c31d521bf437f870702ae) (ReplayFast.packedGroup 6 0xa2facbdb01c515ee055857a89872f44071430588e217d2107c471041d0b96261830480170b94005454187be150236cc28f0db11a7623d880088d711c453242e187d60b82186c3eb061909f6235827c828b178c0a246118bd21a722dfc0411f7916ae02080a320ed168673e8dd304922ff229fc26904d63052283c2a9055a3752181c4b9060514166848cce8823353420885a70b5635f2208cd4b0b463522184cc811cee09b46e641e79b1235ec2d28d8683b313d475e41618b3e063c0808ecb03ea11647a34103850e251a07fc4b709d2221c23f81fe81c7141407181e701fe1d9c017810310121d5452183b08207141407180ff03c6079c017801d0046040c3b3850701ba0f7c64e840f08220dbc18f80dd052e325c1738c9b07be3e3c2c582770762076464987970612193c32d87170ed604642dd8185034a058434445078ece1d643a4846d07b625343808f4b1f1e162c3bd874e8a0b038c0f380ff03c61d9c282802309fe00742d08623005e040c651881912a5038e0f3850509fe12dc28385a101c603fc0f18767004600744068591005e040c3aa80dd1941038e07f876701c61e6c01786610e91038e07f850509fe168426781e30ece0054011801d005e040c29f847d0f1e139406883cb0c221d742df80e28c23164416b8b248a7f00bc87889a10ab6204c33087568a0f05640f3c0ff0a0e079c6a381e30c421e5c10083098ffe1fc4287882c83cf141427f85a10c22141c07f876703ce164441a879b06120f2c270853f1d2e2f2c40f81e50eb914fe07f81e30ece0b9c011801d21e2204c2ad8e6d0a7e040c3ae80dd196114fe1af8407136e41fa184c76701fe141c308850509fe16840f38591106a1e6c0f18015004e1bcc878881307ae156c184835f136e1dbc0bb883102ca33e2184c0ff03c61d9c011801d020628343ae41e783c6079c41a879b0612138436f86f310250c260f183091d2e2f2c379881f0eba0f2c0f24309a1e2405440941e78bba0b5c3308f4d0e8614fc73585dd03c6188c2708a610dbe071c0f38b9f08820c2437987650eae415c40746118a0e03fc0f187670a0a13fc4048f0d101a16842c8861109c21b7c3fb86f39796285c0ff46df863e0f5c2ad90f11ce5184630887f721e24052308c785002a008c74b8bcb0ff603443aa80bb1919141e07f81e30ece133c23687b10a0e188c1ed82a30dfa3a9c30887850ffe1f8c7ac88048c23141c2368767099e188c1ed82a30e023d2c3088a2d1f1d184607f84cf03c6141c23687670f62188c1ed82a30e023d2c07f8f8f0ffe162c3bd87c70a1e1f4a283c5071a8e1d9c1ed84cf01fe078c10187b109fe13dc4068611027a285c2b187ce8c2313fc27b85630de61f52283c4cf01fe078c10187b108da1d9c1ed82a30df61b6c35986110e7a42343fb44eb8172045a127c55d051216ea07fc0ff09d6141c3b5824f05d6105c8488113102e20b433987f08a0f208412744eb849e094c1278ecd01fe093c175841703ee1e5c3ac90910226205c41680bb0e3e1fc2252c6df0e7e1cf207fc24f022603fa210c2911ead0f3e10286a4822712ec37140ff8dc6141c23687670f16044c418881f01fe1bf4753879b1eb21fd2089c78b0ece17742528015004e008c00e81130f2613ac3c041138f3e044c40a83cf0fbe350c39b80db08422122089c6c30dfa3a9c7ac87e90d861bf47538f59079e350c06d873720721f5c08987508f3f11b43fd8785100a03fc37e8ea71eb21f8a3c5c2eb082e4242283c6e305d6105c84884bb0a0e1e2c40a86c30dfa3a9c7ac87e88a0f350c3b3846d01fe1bec36d83cf01b6290c806424f8ee61e9c3b3824f0f720f6c23684ab09a61c1c36091370f3d093e78687c114c212dc3b3850509fe093c2d085910a0e138417382eb0bfe0e7453445078bfe0b4c6c1802b0f3d093e26384b705ce005420b8023003a1e8c283907b136e07840d981b1147a2fac3a68103049e32b40838c788f4729840e3877305ce36443da89ff0f4529a63d787730a0a13dc3cf8589208e16040618c8694c3131c1758417096e128a52cc02b1a95295e05e8c7e88730f3c2548439087e134c7d58ae08e0b1c140f845b982ae16e2528c11f1a85292639b8200942f120417382e9142d11e623c84bb05ce00540138175085d28b62c5877b0eed285e847834e81c720d43c780e2941f3c7c43847cf9cea156c2ae87ce941b037465749b785ce0054013817520f526866bf8c9f0b22254e06e875c904b374c64582611c1d208e12e8c2a8fff105c174847b0fb91fae0fd91548fa341ec1928d908f63133c100478f85ce00541758023096a100c067839e890b268467582ab090916fe06e85be8ecf1d9c4128f0d0fd51d9e3f587d10ece1ffc32d88230f6218544a9878e90471fac410c4b70dc51ffe3f584b70ffe1b8c3d847ff9d921f443b387ff030a0b5c7ec878e8fd71f4472a88230f621f443b381850f1e1f443b380b10fd51f464db88250ffe20843d8862b0fa120864108253104526de410882308fe420a410c78f136e1b8c3d887eb05ce143c754882102ae27ae23d842e8dc713340e886e2936f1e3c36186fd1d4e12ec4108f590fd526866758cf3055236fa4a9c2e702ae059483d8820929330cc624826318e524960e38f8c91f32f240eb48f789762f9a47ac4b509c522d606180b91169)) (q (ReplayFast.packedGroup 6 0x43e1cf8ac9021e2a7a3bfd02309490e7e3108a9f073e001c4f4467f83a213345df867f0c350e7e1cf898e8ecb02343b2439f873e2b1c3bf8ac90e270b5c389477f873e2b1c4c786c30e02179c7a58ecb0b16167c514877f15810e7e1cf8f0d15910e7e349839e8e1f00bc438410f821e21c4531870f1245298e0fe8a628e1f043c43886930e7627a2087c10f13d20a5c532410f84a6248c0cd898f1ed6414c06d8a8303d22b04087870f2181299632a839f9246094c1cf89e894c7094c4f4847f17c22b241cfc62b1451011e1fc8361096a046c0578fb1073e011c00242e588e20b92530c4710ab6459a52fc2d30af6128a18fc4b50b6905ee18f817b119129761328be894b7286426a4a4f99be389c1568e12929311bc52746df8dbe38044a482611b79007e00f90348907105480b848280c3018459c4a3b9476392252ac2af1c35294e57f8b3d055a2d2a27acb3f16020ab45a6438b89ea0e2a522cd8b055e331251dcdc105563992516cb95187e316c28d8c5e944732241568c68941b0cac11149b99b823f7c5f543c185d20bac1e080e281b303645318a5b07c2294a4d0c5cf1339035e061876e803f007c00880d6901f203c6644953882a2fc2022c2251da2011409f48159bee09a470744859b4620646d941df82da3d6475181de82fb20542424019803200340be494d9d4a3d6247cce131b6a09a4722479f80563592242c79f1b4d012e024804b0909212623d85bc85df0f8c177837a8a7f00ac3a7853f1a951d3e0158d368a7f096c68d4315862a14fc68d826718490c56687831518351b5e3a786d68b7b12ec76785bc904333541358c08903f37d4629826b1c191d5e3ab825d04ca33923abcc0b04be30423a8c7570ea116f62de8be69033096c12f8dd2902f096c1338c548fe31fc46d946d78dae187e40b826d0c3d205e6178263188920568438d9904be36f2407c78f04be3332400ca3b1b811fd600f8011019d1fc66fb826118c91fa671f826d18c91f7e007903a8faf30ec6d9825d1b451f560d88043808605d23e9c26b16d51f3e1358dbc8f8f39943e0ccf5055e3702299c5331fcd1ec610c89568f47098c672479fa10a37b23c7ccd919aa09a4663478b81721c7a3b7c16308ea23e231cc285207e09a41338c8a8bcb166c2f28eca8323064431c42459c4209146dd476b89723f0a3b2c4811df90c6636187011e9612ac52283190ef51c2e1b08a5e8daf1d3c6d78df304c23182337c0bb0cde1b5c7bc8434886f00bc4f943ef886e0fba372c15102f91b7e4a4826504da3662342ce87043d19fe22886e48c2f389c6d382ab1c2514d625d90f28a33066c7d742f19b221ce406340398a3200e417842238486088a28ec4bd0745088e016822289cf00ac6128d3704c2346a229c4b72149111e7038c7f04c2372a20cd01f02f1105e0cd81f486e711dc80f4355801a3e2218fc16d02c62442123c00f0e15090601f82ca84533c5428642078dce44244a5417b82ce25f20bbc1670b9e33ca09bc5270a4a2f9a092c1f909cd022653d81fe81070fe41b08f7b1de101860308247048a2b8a030cadb04962d0a018c031166a020c8378031166a020c022806116ae127420a849516c204945ae813715da05dc5b28b5b02f62c0c804841d16c60e941ba8a291506090404441778832105429985d6826f00c41128b34824b00c459a80830a6a41b2041c0830062089c59a4089855a2d4c15c8b5881072d840418031166a2b7422784471d9e2d741aa832b024a180c8708b6501122c0a092cb5d15da01845ab849d092a2d8c1d2826b20d5022656e8031166a3b3c5ae832b00c22d5c1258415083a288a041c06116ae00c459a90110edd01c620a841b0c2d01860188b351daa2d94030803105fe2cd2030c031166a01841138b6080c32c0c0188b351d9e2d7420e806115ba113c22984470aaa0cac1aa8071037e020c1128aec8107105452a849d092a02bc0418ab1073e04f414c40838186261a038c44f088e01842aa835515ba2d74195849d082a12540388b15026604f45768b5f073e0dcc55840618062425459a403180622d9c0bb81e901062bb414c8495088e04dc09984e480632d9c030849301062bb40448add00621d9428f81770452081c33f86850e1a19040928b5308a242b4311412580b208245b0856905320c7c082807c811301845b381770926020c83c8aec810709b42ff8b6280c301845b38177093e127420b841b08a215a48768623053242b45a9823b15ba020c092812f01123cf2030cb670bfe2d8c3b28b5b093a105424a8b61047a09245a98add02f62c0c0308041008e2bb45ae83a504da10741ba8a5c80c32d6c030851d02ed05ee20a841b036a05ea28ec6df162908e6195851c82ef1d945ab817704d21dac5b14229855e1d9c581417796ae124c5ad8415048e08e4122806516c22d4c56e822916ba0ae45ac814d162a05dc581476f8b622d8a3b5c5ff16cd1d963b28b648ecf01244dc47658bfa2d9a0bbc4150836010c0d881768eaf45946ef825d1c011d468b28e228e9f1d3c133826b04ba367a3a7c743186e096c628474384be09a4616474184ce09ac5a3473f81d22a8a379c0ff04051a5629285d68bc7178c34a4689a166316a275c28f09d50bce19582f2887b0b5c21e451d80661a220a6c51d0299044623481108dbf04e43a040038a3a) (ReplayFast.packedGroup 6 0x3d54306445d8cee07a221cc10117dd0f167d68bee872f18ec232439387be01ba190c62106410d461fc8ef08643186c13c829486331a946a1812904090a962f39080852b2efc22e8f6a849b074416a41e5870e0e4c25140e78b3e038c56f40d7852e0a4c43f4081880e23d2023c0d701ce094c23f8081032607944388297008e1ed43d989ad0aba3c344fa85dd05c61aec35e86e71e963c4c4f084b7045627b41fe806d021e0c344de422b87be16443bd404790e20a5c17186bd0ca6011c31586611d8222b451785550b5244842c584ec808f0a5c78682e30d72145c0e48a370642157441788310d7a194c14b819308fe12d41158acf07f201b455e83f100ea011a115c6bb0dce1adc76481c91fc210ec52341e588fe415c0fe835f021e12dc38d84e51e1a278420089f511da27b2073c08101ae039c0f2822b10e20a5c4a3829713e6350c06d88891d1908ae06486f913e507960738081049a21c41f581e503c6080c1528623045635cc16b8294854b3e3c2cf8acd063228ba126c08101ce09341158713052b3d0c51b424d9f1e162c5148629146a1dec8658f4881cf020406b810f04fa039c438824d15a6188c14a89f3031e07440fa80db02022b342c883df0cea1c5c3bd8a34852b078c16b89b4849b043c0738871049a27cc0b08acd07be0a5c51a855d1f1e162c2dd86e10e4109367c7858b0b3e28d45668f49114a1ada073c0e7045603244f9422b95a618ac51a40e7905220b43128acd0bca0394533828d0326179c7c78a350b162a342ae821922663d242e386bb0d7a17143488f4b0d3e1614126877b04560f5c1658abb054a03ac30c87c48103161c25b80d708fe10e4555808113ae07e427283cb03f21cec0f8887101b6040450d8aa50aba0a542c886751109020606b84391556161c073810f09620d7c43881c901022a941cb83fd06a23a647dc80db06b61b621a8c3fd0622043c258887108fe162c1e283c3143609e41a8829518b90e5e4388a9714360fac14a807520860e5c32843c586b60cec0f4408190e20fac2c8808111c5039e1af8871096e11fc2ee88051006064c4788aa507f20f1406d806d152e0fc450d829508d601d4871406d86c2039c2cb859d222e14342c2806c878b0fe443883c51d36162c54b83f1143612fc591846a91e321c42c883df114a238e38b84be8b0f10e42c3487d95061cd22c3caa904fa2aac236902f0dfe1b9c2ee898e88733c34554827d155211b481786ff0dce3e3c50d858b0b3e157455284390be510de4fc81d6811302247fd4321886a043a110c1d1176a12dc37186210cfe3ccc2c3860881af0c8406b84371e1a24bc43e88e30e76350c43880db052e0b8c35b86db0d66414c493859107be088243ecf0d11e224ba21bc0d7064210dc39d8871052e350c06d905303d244dc05c86b90d7a145c32981d7022e058c1ef8a88886f035c1908f0d086e21c40ff892d1cb221f2496c297125a177432a872f13c124b64fa81ed157910de21b887d821e3c3443e81e9051a44dc06186550d72272c28b816303ad21f64fa86638392196e0f4862fa2ae44da21bcf0d08ea07a414691370d6e1ae435d86b30a2e1b9c76e84371e1218bc32a89ed1efe21f47aa462f93ea061443b8a8e886f10dc2ee86551e26278221bcabd149a28da190c0d7064224b436187070d82283c39b800911c50c8606b8321096210dc531873701ae10dc33187070d8244dc100802f137910de06b8321086e21c410282970d4a27cc32a862f15a6447c566432181ae09f449683210cb621c410282970d4a27cc0c288771519196e13e84378e6e10da19dc2e1216e0df206bc91106763c3425b8aab0bba035c438872f152e11f432d810f01760fac5608aa5214a0c441fe81ff1a860d440bc8a7302f6303a560c4b112220d7431789d71a86036c36cc6d903d1196e32d8aa506c239640ff909102f229cc0bd82cd160d196e4388f0d155612dc263891107520f7c2c88ab1152e11f472c840303fe066c0e8817914e605ec67d8b091e2a3ac206bc9110e76275c32d8a7301ae1cd232dc9110e76275c7868aab0bba0614087865b154a3c248b68a968cb7244423a8a7302f6176c32d865d0d66145c7aa8f7e867724445548ac1040a1a9419d4ac18e6e00244eb4ab582023ad2478c62b11e12ac61f884a50d9a1372502c2cd0591137623a807314090efe0cd85e70996100c55890931f1e07cc24f83bf000e137422f4ab189c2001a21bc201086d10fe21f8f928183030437a4a9f8b0231ca541c0db09d518a61f183d1157618a45664a7da0c612923bfc5dd0efd29e61f98f3f20b529a68078fad03e529962e383a691df12ac7fc476981720a2c8ae46f98ed21b0a1e6c0db0df109f608783cd08da09f443886dd0e0e1b0478f897c84fb25f413e87070d8223ba13ed05b04fa0f6c4c38f091329298e4a888708ed31c1c3608f4913590396065836503aa03943b44a5b84c638fa52cc5ff14b10f361e68a2980ca27a636187070d8244da1e6c6c30e023d2c4f48f8f0b16167c50d8aa50aba0f6c1e685ba93d32aac2ee86c30dfe1b9c236898f8be6157450d43c98792038a19dc6630dfe3b744eb8185005e21c419d8a1a9247032c30c445b88b63daa43ec163139519de05c81d6821f2a7c0878ac708da296c38386c11f660b8a1cfc0dd030a0f64187887d0ced))))) (q (q (q (ReplayFast.packedGroup 6 0x17740f480c30c5e16042488fd320a6225a0c0c05b11290306259833d141611dc1aa40b586c6058c0cc803f016a10dc349840c816b029c1e1840906c6058c23a84b3033202243108eaf007e26dc23b8415098e0d3c07486e71dba238c44785db034206942aa85570ab2171c2e487bd0f761efc03581810306061c0a2868d1e2a27c428683d106f215b405a80c08787029c0cc81ff08a60d8c0b18475096600fc23b83c30d261034337886f08ca07a2206c8ed13510f0e1b1816308ea12cc05381990112188401f8477069e03a476e866f0bb621d21b1c4b3014e00fc0cc808908ee0d8c0d488e1075b0eb40ab8436875b17f45fb43638966029c01f819901121884473866301d106660e0816308ea12cc0538eaf007e26dc23b8415098e07440cc84b3082a131c0e884a306b60cf40b18a0b1d5e11dc074866f0eb6066c78a8d43028a036c286836711760f441d681e9116a075a0e0c4b3014e282c01f84b308ee0cf40e085dd06c612c433781e90b0618bc2c084911fa6414c4234363908a07a46a1905301b617ac49041c181d219bc4264199976a066c78a81450ed20a6c81085c71faa3f92053c0a70382066423b84b306c6182c04b85bf085a268a1b1c1c103323c3423b84b3150210b45094355950e19bc44e405b852e016a19ec6210cfd07060cc81c10d26029c0b1803f067a10dc4ee433d8fd606620e0cf0d014e06640b1834f08ea3b7447185db0ab62792053c73b007e12cc20a84c703a2128c6a180a7067a11dc829840d0af60db439284f30aea17f40e04317921218ac475419983320c5c2ee81a911be3c4c39986c11e92235a18bc03f0ace26dc23b83170c423b1c3108f32862f00fc23b84b301d2247c1f18f9f0d761eca0ccc73b007e11dc2598199108a210c1f181ed9f3e0d3a0ccc477096615bc3378916807f26dc23b84b3082a131c01f8e9708063abc1198bf505ee3b9c123835502b6174c2fd839d202e00a41b1814f03d900fe23b8199062e00fc4db83c30c3e16fc433876d012e15ac3d088e3079212944e4476d9d3a1db2433c867012e227230fc3c308ea06644db81630c3e221434987eb0f520f240f4846513bd221623b83c308ea066418b87eb13ca061443b8839851a07a23f5c55b0edb238c1a7461f878611dc0cc803f096607fc128885d0796187c349886b114a21ba30fc03f033211dc18b83c302c626dc3ad8875116218542ad85d1088a1ccc88743c3833200fc23b83170786187c48f81a911bd187e30f87438bba1bbe78987330d82221230fc477062e26dc3b6861f079224aa30fc889069d0f0e41c81a9109906667ce84b3007e1fac0cc84150786224c44e855b11c612940e885b5112d0f0e01f87eb033211d40b183c31162414c0f4846511550f0e01f87eb0332058c2ad8fff069f1aec4424199908606641a4cf9d109906662ee8f130dce12941e18846807f26dc23b84b3082a131c082803f1cb23a5c2018eaf04662fd417b81ff1dce091c0ad85d30bf60e7480b8363033207b628683130a8a0d3a01fc477007e0c5c30f83490b7e07b439785dd139d16fe4e2809715010d2623b8105007e07fc12884b3082a131c2df8be717ee0dcc1c181510691187e08281ff04a20f2c49381a90ade247a2dfc6ef08ea171c7c0823a807f066c4db8477082a131c0e8814521222ed422283630baa14342f4803f140915be1f888f084770a5c43b4231847608c21dac49d0769145630f826b0e85126608f8fbc85e71454179403986ea00e224bc11d0b7d04462578110842311ec108445786de15ba0e1c4810385083e1f8820e87a70f4c24c418d88ae06321dac497076903e61e080f88e471d9c391466580d61992496c1671789249e47888de8bbf3a1c85e405b85c61ae435d85170dce117402d85de920f452c35c48f3833623ca04bc475039235d416b85c71782025a479c5c504831da42f48240888b12cc1b981d3032e20ba0d4c2d7120e0b740d481570d7610ec06386e7088923c625984771e010cce2ad8471066523b62ae8f490d76238e3738fff00b617b2459c66f0e7d22967cf84a48fa33b3c3e84889896611dc1eb8f9e910b44dc0f443b98aba0ee47a4483183321a420b4ce97080605a2417c4b308ee1054263913920421ed2416c4b3082a131c74b82f7054e100c7738e87010920a62708c6e82d308cc0b48ee68cdf02ec1f584b11e3e1ae435f85170cde3da40eb451982e2192221bc1e9018610dc89b43c9880e12cc20a8361063e43f40e9892322c63b8218bcbe10c4202040ff4303899217a418b42eb8872038c6a181d108f6194432483030a310ba617482eb07911f9625d853506b22fda3dac5c50c221da23d9cf4911e51da629e850c8e433f1c770831e8e2707f487b445b9a7e353c1558d0e838315f43f2849712b62fda091c123202605cc0e0421182e60c0a073cf8f0422039a1e1c3f906c2040422d83c28d23074434846f99e52039a348cbb51f5d19460b881731f590e5e25783968b7316e408a4465851a44dc2c8846510ed193e0719012858f0b3c163463b84c6322a314c0c31165189606488c08c330e1c06a429d853a3d32306c4bd1f6d13b60e482d709d917ae1ef84eb0b2219d4327459d843229aa2c3c2d70bd50e861d083a305f23dda041c4b5010513b63b481e8897f113c75a446588861adc35c86b30a2e) (q (ReplayFast.packedGroup 6 0xfc2ee8065019200040e8843917de036c5da806f142221fc5188f750516430451a86bd05d6194c7ab8a2a80df10e407180c9031e000414382e30d761b9c037889b1eea11ac43888af0a3212ec153869080df0a1c17186bd0ca61aec37386b90d52145c0e88bb517de03d406d843901c6063c76c80010172075c08a811702ae01ac03a83cb0c92022c0dc815d00de05a453f84d120320bea0aec1d1176a2fbc06d843901c6063c266841505d614d40af8145097605a42e3824104320a6c159408b85c61ae428b80b903ae055c35e8653031e00040ae808b08f629fc7ba8aba82d300045458a1108422a120b0c06513d2019401f816b02c20324000889b10fe05a410c86af10e10586032828b017200fc0b5816100023e3c2c58169008e1c7c5458a111e3e15741ef90cc82d700040b586248117063c0c88ead00d6022c1e6811482d70a2c05c800115221c7c56984bb000220d4419818f03a210e45f782eb0a322b4406d80e91f5e0f4c153830f157d05a60e88bb50872038c85485fd02bf10e40718bef08f612ec3288bf682bb02e42dc81d6826f02e431440f981aa12e447440bf8a8a02ce09b856280f30fc47cf403f800201e4100803f016600bc46c810311ad02ce0008079040200fc01788e480f31cdc01fc0b300f21b0c38386c1226e02cc000860b0c4600fc102912d11b102ce05f86c30e0e1b0489b80bf095602cc47f88d9107a3e3c2f3859f02ba23ea05fc0b3000224c447e884b11ca0e4c88f89288167000410280b309561b0c37e8517017e040c0cd81ef038e452441d40bf816612ac4a8883c81670004102893111fa0a340cd8f8f000e07cc13c827f14b101e601f800111fa212c47280b90516072416b915d229a121c14a403f80020f3a005ce55000305a4005803f017e0d7c023819905ae12bc0e481e9051a0004456915d0802101c2c880c31241000600581990c560b5c2ee80bf005e00fc02384af020a072407c84cf03d20a3485388ad0b0e2e94500915d0d6e1aec2c8816b02be11040c580b301861acc37386cd01c23d94325864d0bee1a8c31f86b504aa01e411583f5000204e4715419981f2002c05f835f1e1a24220b4c03f001627f402340bf833203e40058169017d066600580bf007e011c25784ec830312bc258810e817f03e405f8f0d113902fe01f8047095e002c0f481c9120e44da005c03f008e119c00580bf0bba03e40f491370d761b9c0c085f2817f094c01f8047038206642e581650e86119c0f483b9051a44dc43286b90d76061c28b8ea71dba11740eb8111034202fc061833683831cec0e0432187ae029a18bc6e70949029e2ad80a6852b436435b42218bba1cba0e0c0f9107e07a46a1905301b617ac482400b81f2002c0e081fd0c6603244e741c18382088425b800b0c4229ec2b2803f008e03e446d81650ad605e46804221838200fc02388e702ca0ee44d841c18e76002a0ccc4af0381002e786800b04a603e44e7400b896e00fc263800b0c4217940ac8bbf0c3607fc22584510bc21b8c11081d1064219fc14a8887094609fc5da82d50b0a07a41c383690dad002e0cc80f903d2227414589090fe6002c44e422b88ce156c7b383328383059433d844321d506a64dd85ee80170594257846710ca0b8c2218183030e1ae435d90eb0a2e3a9c76e8ea10b96075c08881a10656002a07cc03f01f20696287804681f300fc0d480f9008e05b47ac81311eea1bc42ad855d088617440d281c1045607e40fe8f0d10e908ae25b863311021c6c51341c1896e070447388df0c4202220e0c4b7069207ec75b8f9d123d03e601f80f8835300fc0238f1f22623d620ccc03f008d03e62ee806f9eea011a031c7cd00b7063c534403f80c606a401f819308ee131c20a80f91e2a3abc259871b054e01bc28c814500b61d2c3a680b510de01bc259803f01f21c6c02d874b0a321d34416886d00c60d741e8911d10c505a6315887881f3018c0d4803f00b6018c03780f90bba05a438986ef10d505a60b489df13ba0d741e886372246269a0b4c5dd1e261ccc37386c1094a3d244d540f98bba105482b821101821d2c4358f130dce1294390886e818311dc17380e3098623dc2fd8714814f16442dd87170db61acc39e406f852e018c01f85190326051402d84770966105426381a905c615bc33786bd1e9601bc3d789dd0f5a0a9c7578f150a1a03044f383fd014d030611589a880df0a5c17186b90a2e05a401f8211052e0b8c35c85170d6e1acc031856f0352016c20a87ab0f521c844ef8f7f0922121c8a481e880c701bc01f8f0d00b6018c0e480c10cb603a2060c06f1e1a00fc02d806306be1d743ad8519082a084441688b10e4222ec44486bb1e922202031cf0d08ee12cc43a871b20ae279407489b107c63e7c38c806303d102d61fe850d014f165c07c406f852e3c3423b84b305c619bc35c80e90a2e05a401f8f0d08ee12cc33780e90422029c2b784151022204c3908ab907be01bc0f440a79e1a11dc25988b3052e016c171856f0d72279428b8168812f30ec3018c8b04c6297c62a405b84a600fe23b84b3007e029c05a805b011203040cc8097075a271a0ccc4b3014e016c0448621016a00fc4e78663150d06062ae89a2818312cc053805b0112188405a831711b5016e05a80a7007e07042598a0b018217740c0805b0962) (ReplayFast.packedGroup 6 0x307205ac11501aa072400080b5114216048a9866d0daa03ec3928c8b0796180c84c837a81f717f42ff80c7036631ca05ac11501aa0a3c07d8477082a131c00085fd018e36440d981ad02e205cc173882907d60fc41ef87f915262a740a28eaf1e2a02d20a1c1e3000207fc420890d149616042ff845680c7018c0e48047095e12dc000814308fe069407387e30fc202e42ee81dd0cce19ac76486db0dce1504538819307f201b47898a6c8287072400089ff1201018e031800120ae1d842038477010203043e8841506de12dc26385fd0bfe0f24063837322722fd4825890f029e43bc2ad832107ae37241348e7080c7078c23b80630fa211dc0f184c7000203e40ae814308ee049c0608753114602fc44f84710ab60f5c19084a5061e18e4366832f0bfa42620aec6030bfe36441c780fe828702e423b84c701f2049c0608001051e050c0eb86670cd63b2436d86e70a821ff42ee80bf1e262a520a1c157018e17f407d4127896e1c542ff835080c700040ff8841051e018a07ac1532069016e01a8065000203d423f805b096e049c27280470796050c0ae89c313a605b423385cf0186077c2c0848e82bb019401a825301e9045600081148287016c093804708fe21740008e590e8a29c43bf8a6c824f00040fc81fd138621a43c589d6822b02e406188a080b7000408a805b0e2644f4093405b822a0784000814301aa016c43489d301721604434828f0bfe0a64630414388fe04540008e5910ba049e02d89d50efe274208ac47f000207e40fe886901720454093800113a611fc2de88690172270c2598415098e3b1c07c85811916180c2c48be314760b4476b4127800221a474b871513a227541478320822b00040fc81fd10d21e943d3847f098e17f407c80c7036620a41f883eb13a202fc4e940f58002237448080f5122205ec7ac86f10ce21a9400081fb03ae02e442040f581ea1a92031ce5910ba018c48540f588ee16f40fd80f50e4a000442080b908ee105425b84c703a23b1c07c84a3022a24342c08c8b1dae1622091c09705e1045674b8715070a242c48786390641042623b84c701f103d600081fb10820a3c05c8415096e131c2fe81d10946031c1ad815703ae19b436a80f5121a12c41be40f5882a0dbc18f904b00c70c84487403580ca00d407a8062820716041bd40f58002245423f800114ee07244ff8aab0b7a00041af88a908fe0a3c0e489ff155602e426380f901ea0a6460d40f5800207241af88a913fe2aac263847f01f20a3c05c80f501f70a6463240f5851e17f42ff80c7036606c46398829186631dc36f8c59172e169415582cf04e209cc0858ca8806b00d4031c001155900d600089150002276c01a8063008d039e1af889081af10542ef40bf905a05c411940b1808e177440e406f93fe2aa2031c00114ee3d642e78ea70e52442450f405b83f2063c25b87cd000200d403181f9031e1f3423f84e5079600041d480e30b2207e439d81f100b6036c3a986750e2e1c0c3e4406383e2403c08080fb01c61ff4093403583f20004405880d0017063c0e78062800328a40378035001606147c78001033e078c100802f08ea02c42cf80bf051a21da05fc00b0002226c1c98a8a8163002c0008035033e078c100802f030a11d4520823b111901be0008035033e002c0f18201030a0724017829f05ae29ac46080b90ede2a42005c0bf0d861c1c360800b00de44dc4d9406f806a02fc36187070d821bfc37e86a90a2e12ac058816300de434c1718183030e25247ff81d703961724125802d0926099c158820d05421a9c3ce862c801700d40cf800a817f00d40cf80011caa27340b183b9135d01d62ea835880df1b0c37e851709563c2c01a403f832a07344fd4035945201bc03a803f05ae07242ee80010d320b7485f86e9220e121c2fc85f70d6e1ae421d81890316055c2e385472176145c19f853b03ba144c01a80990fb602fc28787ef0fda1bd205fc82710561bd2037c00100de01d42ee860b007e27347ba89f3097611ec20a89cd032626bc311855d137e16f410c8dcf16a202fa059c5c7226501d603a80b301ea035c01f802f01ce011c257850f03923e3c2cf80e30b16064c0008a1115160a4c899855d0b8e0b8c2e286b90d7a1c7428b8f4b03ba1dec2db80af07a20f5c2bf8a850f8a29fa073cf8f0b3e038c2f381931932132c20a847b0fca1f740b88173036606c40918627059208d408480291d5e0d1c07381430ba6045206bc03f00021d640c9887f1f1e162c2cf80d70aba22e489982e30b8e1af42e28f4b11361c742dd850f07ae21c475788ae81eb02cc03a803f0002230451c8623005e44cc2e38a910a1e2b4c23d84bb11ee2fdc76781b30b3a3702059c03f00ea01bc00089f710e626bc2ae80b313e604c44e640b3935e15741498f8f0b3e27bc2cd858b0f721edc0c9841508f612ec3f287dd016605c40b9901301ea06d40d9810313c63abc117869f068e174c0a08115867223da081c3d71f3e1c643bd40f58c4e3882045ce1d055236ca03ac06f00020414101810500ea132c6a3829700ca0a6405c8b190c8a17f4300904100ba353c65b83271a8a10740234075800201d41488a3880eb0004082862305323542037c03f02c201bc0e88bb51e82032436186ff0dce11b42ee806502063f9443c85c71eea057c438406f82c2))) (q (q (ReplayFast.packedGroup 6 0x439f878912da3f942e7810f0336051420a902100dd073600088cd0bfe07a42c0873b106e03542c183eb18fe138435241a3829617f431081cb03d20a3400082e30d761af476e81a31e96031c0ab86151ffe24f44a2855501ce160484e90c5127d072e31085ff0002235446188cd05ae067c0f484e10b0235ba0e3c3eb0b02295a0a5c5fd0bfe18840a58001038e39648aa802f02f2072c39d89371282173c1a541cb8002235446388c3119623442ee83b31e2e0c5c46741c7880e00040fd819f03d20a3417186bb1dba068c5fa80c702ae18540738ffe83473b7437380010212068c49b88bd1281067e00088d51186177416b90bf05ba1a6421d86b70922151c5f6833e8297188408586a50c42042c04385ff098617f425a84c709c2137c0cf81c10296031a0e0c475000207a414682e30d761b9c08485dd1fca066439789870b9e25aa0cfc001033e06b6146829710a1067e5fa800105c61aec37381090bba42e40e8855506a60d5c17c844f062606b445e8791033d06b63be819f8b8a22620ccc853117a21c2084cedd0dce00044ba81911339021e310800111aa20dc14b81091cb2232c19088cf07f20d84080808710b9042600088c70c4223542ee8837052e138417186bb0dce22f478988d111960424773410b800207fc72c819f03d20a3417186bb0d9a3b740cc86550306042c43041998002213c0cc893a8347000432a85950c29067e00088d5118620dc8af82971d8106462e781908333156c03983f1066906460b3888e8317055c5eb4189972e29745e74187808e25f20c1c475030a1f0a0c0c02b176d05ae1f388a082d300cc179416582ca1e52088caaf02210596000880682c30edc2bd415f81463fca016c059005903460c781f4818b00542fa80d08133026408380c482172354039898a80071b24001402d805a01f2070c057021603820aec1b70409031628883750189056e2ee81a880cf019c4c0412387d60f8c42b411195662adc1f18ac281cf156c49d40b190aa03744bd409584d632da048c80f0f1e096c3d1403780563302005c00b033e0194000803714ee29d425b8091016205e45398469095e059404a89c3011207240c28a6d03b60e5c662866b14de07fc76e8683080e068c088832919fd02c625b84c7000210540f0872508ee1f4476380b1011207fc09a8081080229bc0618122816311dc76387d1028a105425b84c700021f843f1819b03a21cec120889111d20b3c81080b91876315404bc6030c75024600085fd0bba024402380951386061410d8a08812b00046a1873b0129024625b84c700021f843f1819f018e36441b9815705da053c0a8895306b6039c4e181c9105e29bc25880c305ea1604048837e812b036c08088910bd629c201bc00b00ca00dc0cf80011caa2764100876f005e02e44534037812a02c401b84b7098e000420a84770fa2056c53d8a4b0e4a3b1c0408401026a0bc404b8603018618e454983211539056e2fe8d91098e105425b80c7033e0dcc0a8803b004a11dc01b873b136e1f44000815b0ede05842c0844513a5056e2fe8d91098e105425b80c7033e0dcc0a8803b08ee40842ff87d1059a016c36f82c50c2d00de01b819f016207fc23b89b703c205742fe8bf90297056c2224037816207445da819b096e1b8c2638163033e105423b814512a6039c2e385d504820a6c15a86ad0d5200dc394888e81cf11dc0e88bb50dc6408422282d520a615ea04ac19f0002202c40680e711521cec4ed80950ede2aac0618477154611142fe808081cf0004406880b096e131c0b1819f01721dbc0eb871f13b619ac55581d103361b9c76e841508ee051444781a10b8e01cc8108a9b00df3abc120405b84ce1f3a01ac219056d002e02d803500ca00044898a7500162a8403780c913b207240008809100e17744ff9153155219ac25d86ab0dce146450e821908d62a6415380eb1dc200a412b82d505360acc15885c702ae1f6a037c06500b600040058aa1018629d448980d500de080c61586010bfe17f407d8ecf011e1c7c554406f80ca002c02d800100de2aa40008a751542030c38f406f8002016c0328913001611ec2de84cd0976105406a80011542030c403815f087217f404b400b80b6000400589d901ce00bc02d8001001627640e48a7500de016c00080651226039c23d8001114e02e425e8623166623a461540e78016016c101800113b2072453a8913006a01944ff8aa90002201c2028a990422105425e8809016a2a9c1908289143902d61fd836122f616d2005c05b0002244c032800b0d4a000453a8aa903ee1e2c453400b80b6000448980b500022024403800a816b019402d8001122607dc4538415006a42441b08aa70d3617aa031c5811915016e01a806500b6072403180b50302011c0b4835f0392000408a816b01ce29bc1478581029610d41f58a710cda194c36a8f4b20860bbc186806b1cce29b20b5c115039205b44a64169800224040ef890c816b02d41af80b50fa211dc25b84c70002240448685810186120c23b84b702c229ec7638c8b0c060bc20b0c5fd0bfe40846448143986e0aac63440b588ee07240008115028602d40738a6f051e16040a5843507d629c433686530daa3d2c821837b061a01ac2aa832b21f102d605a815d88ee292c08a80d50fa217f42ff80fb982a30a427382ab059e) (ReplayFast.packedGroup 6 0x2861108998810f2ac44ba40839316261c4b585cf02b501e64bb88c910aa25ec1cf893880df0fc478f872f0ab610fc35d406b8002262c46a88611332137437086d080bf0d742c8833a80bb1884041873b00f207a4146808303a2180437185ff0bfa0004050805d00d6131c04386a50336350c2e284e109be125c5da82e30d761b9c76e822d0342110c0ab8f13018e16540cc81c700be01bc1068f7d0d21017e02f8f7d1305021e04180790142021c0e640838c0217fc2fe80790002034c050805d098e25143b88773126e07a404180d7082a11dc47b872d018e408480f8445060e091c1d7853d032e24f43da84a30b023abc8188ec31275035e49b88c302f2250416681768107000446185dd03b61cbc78f893b08fa040a03cc0d301420174035821b119224e423a86010c42260403c83b3141625ec073897680f3086c30085ff0bfa028402e84c710aa01e423b88f7018e14c45fa834501ae07d203cc8c912d218844c0808309c201e2073c55b07ae29f2069c62101a6017403580e71072060a073c5ff0142034c0f181cb0216101c0cf40d38c42028410d88c900ba01ac4c085dd22f23892058c4cf0015028605880010c42046406980b100ba1804050811903d20a342ff800108fe177408d8123011a07f427283cb1d9a039a091c25303b5046e000810501aa094c11d893c81cf24f449d80e70b022e6208cc0a10c4218042ff85fd0162000423f805d098e0d7c0f481ad01aa046443082d705b61aec37381990b7a031c0b881b50faa07c208cc119024603a208cc00100d60b5c315894f051a0fac05e82df0686046a050c6210c0217fc2fe80b1000211fc02e9057023206b40f480a1024e062c0fc9137128a040c0ed418b8162180431081190002017423f85ff20ae02840d68e5909ca0f2c1298254824f25bc49b8975064207e472c896a8233415c31086010bfe17f4058800108fe01740d681e901420464430885b0bba0b5c14e40a187f2028208cc00108fe01ac06791370d761af43738653023206c40638127133222f44ca412787be153a08cc0011cb213941e5811901ba2664889898481a7094c4a240cf800225bc33089748163133c05886010c42002c0c589808163133c2ff862100162154058897904a21cd2058c621099e002c4c088550c0217fc23f805d00d61cd414780cf09c2136405080b112f6052c1ef9100819f11fc42e8e59045d02867be84c706c2049c1ce8497019e028425f80d284ab251449f80a71275094606a823b8b020a641c0422b821e13bc4b141f592f21cd40e3885483e7275c000894083b721a4000884e83a72744000893a8383227c0008856831707f412a4123817a071c2c081c081f72d146ac82af1a2102fe43885cf1121017631080bf09b6137c27081230436260402e88c912d21e0c3c284c708ea17742fe85ff0e6a020c20a88f7203e031c81081d3029e055c01d80fb10aa07ec49c85db0ba217143998f1304823abc4bb40fb8e5e071c4bb8bf512f1020e2ee8475030e020c0c3817902f6173c6818cfd0b4a349a05fc21b024601742fe85ff0c0202fc01786a5127102fe39a89810bba23244b484c710aa01e423b88f704a2031c474805102ae091c1d781f312a625dc1c1845312f20ed403380bd0b02321a03cc9810bba23240c380790107121c496407993021774464818702f608ac0f9847d12ed017623f812304361e0c3c284c70bfa17fc3008621130203ec27081fd09b2215402e80c7036623a40fa80bf024e25dc4bd80790949017642a847f12d225f445e87271d921b6c2a0897b03261cd402e81db12f101764b4897d0b9e1e0c3c284c700da049c1b0808312ee0e74293855b170a017207dc98108fe25a4263825510aa062c4be823b12f2035c39a87d101f5062e4c085dd08fe25a42e7822b090e062c875425588fe139438d8401045d08ee23f87830f0a02fc42e822f92ee1dfc4bd422b9302177423385cf1a4e019c229885d12ee107c4bc421b899e1884005420d88361fd478a83a083eb215439a897901aa02f454f41f387e2156c03986351e2507c658f8d651a2641041368c1e83bf130420941db81aa071a0e7cf8f1a86162c7ae41ad800206b20e0c4e1184903ee05e80fa8247048c12986210c0217f4091847f000207a40e08945126e177414681cf20ae07f438d893d09ca24ec073858107962e620e7c001109e4304081c5dd0d721aec36986e7117a3c4c4a0893b11ee0bdc176893d07d602f408141c182460d7c0f486210c0217fc2fe812308fe000426381c10f321e6c4ba8861051a0b8c35d86bd0dce194c7a581930b8a075c4c581cf13320f7c06e8117015e02f44c9840307460e8424e8f1483af1b9c2ad83f11f3e26842f641cfa18a155418685ed1326173c5fa899c838307a42ff828d05ae0b6c35b86b30c263b042d485a30cf9068e14682d70002214c33088ad05be25bc2c586b70d721acc3ec86d31eca036c243848d11160df44b6414b87be2882091c1a30d4a052c0d181cd0bfa17fc300862103d20a3400084e109be07ec06a82e30d721aec36981cf0382031c5f3815705da3ffc2ad898310ae16040918bba839f0a3417186bd1e961aec37386b90da611d400084c700de16040e7886107d6295a0e7c5810bba42742f98555218a0d4c42d82ed07d62eea037c2e30d761b9c0e886e308ea)) (q (ReplayFast.packedGroup 6 0x1cd406a80db01720b640a58a9c821703b421c836f04fa02fc74487070cae03b4000810b1d121bf475383dd00023d6453840fd81da10e407e411782da3d6a07cc0ed08f6041430584cd099e000439a80f90172188c64040fd8212041400080fd0956135c383865701da042e43e8bee821303b421c81d101da13342558001017e254c064835b113e228c82786fb0db61bac5f7410381921d4a05fc103000221c444880bf0d01040e06480ec81fb19a435840f787e603fc119821102e21d4c1ed80ff01ee228c07e8e9a81ef0f2c1f983db01fe285c451802901ee3a6a07fc3f302d503b62678e5481cf452449284ea81bb11b47f240d7a2522822069c0010ff6280c3aa40c580460312036c3f700d9033e08080e31f59031e231846f11a102c61b083fb22a203b4491408185ae0202053c79700022022050c9450002276a04bc6390fd240fa044c7f1102e1f5a043cc5504da368a041c9d90002250a040c6b7087a3b243598489090e422a03cc10110b501be06488a880d73394716841d1c79019e590845e80c70854109824c8013078c004405f8056361a02ec3f100e61b9c3668edd0662083a01acf0d0162017c01a805d00c6019c25b8a3d14f601bc39281e108ee0f2c09e840100d626040f6898a80d700d42ee806b12f224e44bb88c912f60614172406b80ba1c941e58477006a01ac76381e905e2160414686031c6501be037873f12ea267433988d480df1774037897912d225f485188c880df1774035806f05ae1a6485f8491030a441c46385cf11a101be49b893b083e2502035c93d0d262332033c859109e218442a885305ae177425b80ff0796020434c82dd10e21244243848d0d72441c36985c71b220ddc304406380be1cec42a885310c217743a3803510b21d2402e84c7096e10c441b8475214621c420a847703a23b1c0d6815b0b8e4084479405f80be01ac031805d006a133c005897908fe221c25b84c709063b1c39a80bd0b02322c3018fa10d3a019c646406380be133c005897d12d2173c01a8979020a017439a80d5017a323c301806280cf0ff4033405f80d6017c037805d000225d401a80e9096611fc263848312ce16f405e80010f6230ea037c06b00be01bc02e81e103f212cc23f8035098e1a7424181e90b8e180c1458079017a018a03cc0011d7e24f2037c05d03c207e4259872508fe00d426383fd00de120c0f480bd0b02322c3018be318f1017e000803500be01e4074899d13160f944b38975017a173c2c0842480f301ac02e84310002041401a805d01aa07a403c81f30456246a03cc28b0bba00040828079017a020c64785cf034624da041c4670b8e06a203cc001127a02044b6405f800201ac02e803500be03a44ce84ad096e10c4885894513320d7406e86d880bf0004035805d096e10c4885805f010607ca02fc03500de12b400081e900be25bc040893e80df000449e8661131901ae03584cf00de002c464406f80d6041401a805d098e133c00587850f0625e44b484b70ce61cd406a8187017a2be439281e108ee3b1c2de81ff187607446a1819b028a254c0b0824118aa025c810406b852e01ac0008105006a017417186bd0ca612dc06a81e900f223344c6910b00de260a03cc10507d602f4615811703d607fa035c035020a03540f484b707be0a5c1d4800100ba131c17186b70d761af47a5807901d201ac46a81090b0202f404484151916074430182fc80f30f7c00086610b22288488680db1a8624f201acf0d016212d402e803508fe1c5451e8e9700f221544bb897b22d20c84147873480f33c3425a805d006a11fc27183cb0e2a049451e8e9700f207a40d6808710ae216c1908860810f033c89b86bb0dce021c2ee86611e262612043c1d71315020e330899480f3076c14b8254806b00d402e80790be207ec20387250106000402388dd0a1e2402041c03500ba01e42f881fb080e1c9446188c911a2231c040808311a9020616b911b117900d601a805d099e351c005403580ba01e420387250102118422585f103f63a5c0f48035030e25a449c897702ce173c2628185034e17748b44035977e021c01a8693133900d601a85cf12ea0a3432a40359aea25d42ca85cd0cba1aa401a8956810f24dc0f989450b9e0a340ad408380ba01e4855808080df01cc239806e80f312d402e807907f21c5427486f308922ad203cc079010607fc0ac80b081073e74058807980ba3a5c041897b12ee232442a807915623e744c04083896a017474b808303fe021c41b88cf1186457c33080a11b01021e02e808303fe078425a8e97010e076c0e0885b10e206142ad81df1b0217742b28860810f017407f83cb03fe056414b806b0caa0952041c05d01061c941e5847701c612d474b80870e8e070442d855b061e0c1425290a910c1021e02e80831d2e1c9404383cb08ee12d478040878796261478f86b7077e262c0f58a208107017474b8083106e232c467829706423c3446a40838106017474b80870382216c1df877f10c1021e02e8e97014e3e7404340a780ba3a5c4c38f1f0d761b9c76e819112d5020e25a805d1d2e020c41b88cb119e24648af82971cea029c050c56511a9021e05083f1156201aa041c05d11ea11842258e97177e07a404181c110b621840d68320810705e4145808301420f6404380c702ce33fa063cab11339) (ReplayFast.packedGroup 6 0x56400a802700460074037879b0f2601bc2368e890dfe1b9c040878082b3447c071410f86ea043a09dc0911b2e0ab46d041278ec600043af41118e9200043aa410b9b4a36c41568cc881df0f7407540df8bfa032e5198d2080bb017438440818bba3cd2032c0650102032c06f893503d2002206fc0cb118a020406f81fb12ca11bc39a810b05463cac24940df81de0202065c73501be259c065808105ae044206fc08101be0446064893481bf07a44b28735002e3e3c09d81108197032c0f4896481971cd406580df12cd032e065812702770f2c267808100123e3c1ed83ed12c225742cc8481011a1d941889174824f24d4085c08107b60f9c1f6896112be3c444ae40cb8e6a416c38386c10cf102060f480cb0102414c10140818102042c4b3408183d2259442886a5126a1cd416b80810cb1042e2f38fe3019707a406540cf9efa0bea065c73512c2049c4b3885112ca042c49a83dd20b61bfc37386a512b2177478b80cf0195049e521896110a225941ee83ab0ef6124a088c58b12b2124c51f80ca82170ec4295858b1f1e259a067c06512ca2144067895f0952254439a40cf80ca081410887791a86146406740fd84ae20c2075c6b70d7e1b6c5ec905c81971cd40008962802f1ffc0c980cb002d03965508001132101d6000898c802f005c0c98eaf0ffe051438e4017a23e105423d87dd001a0c7400b81930ffe12ec03a819d011e3e3c25d8415028a1c7418082d10af1036603787828197142427c871c815b1f84000877c81531f240008774801b001425d80eb001a13f42808237082a11ec0c98f1509e2417c14c808d015201a4056400d801a0a640754069826604bc5eb400d8976064c28084ff09fa13c40028415001a17f43ed808f02e21ce411b8069036a042a006c5690976064c07585e9000a11ec20a800d0a9a152c22f80cb01521f6c30181588197064c23d83bb0153042c77d8b32801b039400687db0c06001423d84bb0776140427f80eb063604ec0ad80cb06ca1472006c1270bd2187401a84bb01fa064c28084ff082a00140b880e508aa0c6c2a880290216163c088860308563a1c3b580a9001a168406c8265010d04460b881930bd213c4002847b0976023c0888738824f17a4002847b0976049c30181610776154c0c98005097611542a880a902163bec02f849282c317a409386030326140427f80eb000a11ec20a815908be0c6c0b08171085600a4491876a82c3064c20a847b0bd203ac28084ff024e180c0ac845f0636001409d81e7026614741b2815b8a3200a209dc13b027a06aa0acc49b166604f4099851c824f12ec0c985e909e2001423d87db011e05c439c8111166606cc5c141118a0213fc25d841508be0c6c01483650c123b8448140eb88f610540c985e90a0213fc2788005097603ac78a845f063604443ed808f02e21ce401483650a0213fc25d84151dc2128a088c193082a11ec2f480eb08be152c2a285fd0c0604447208e3b0b4638fa088c193082a11ec2f480eb08be152c2fe85450c06289473e85a71cfd03ae25d811101fa14e409385fd0c0603ac0ac854317122dd42d38b8a82b32e245ba8b5116aa2e1c288826904622b940db8b3281d715342a480ea824f12ec08880fd0fb63bec0da81270bfe2cca093c539046e2c445898ad9165e2c6c28f8230822308dc0c9810b8bd20b22075c45501cb17a42a940a988f610540c983030af617a428084ff1e2a117c25183bb063602a4749400d80ca124c4b2895f12ce257425483e10abd00160b984bb0326042c006847b0e5a004c00240d9973a30ec1248c84801b05cc3ed85c7097611ec8139017054e08442fe8603024e132426584c700ca03644af896712ca12a42ee9002800b12ec23d842f009a0a9c10882e70fb6180c2fe8535028a212401a8193082a43bc00684a105a60b44308850d0afa165c20581110582001418486650925003625d82a70422003c006847b085e0b9c29a8145032610544a980e50a1a1da41b382bd1fad039627d830306d902b623d842f05ce14640c9841501e601a41dd80eb1dc200a412b80ad06d6126c114406981e6064c072802920ce08d4034831b1132116416882ca82973fc48a9413f96d22d42093cb5120e62bea092c8231a79048e1558d12823704fc13f8410821711ec085411984ca37da089cd211b0e09b4615410b82e64452084c4b9011d03ce079864e82070ffc5dc40ff82aa021207ec47b1d9e409c191808e81f30a941408f8e81ef01bc00540ed83b21a52073c3db07e6216a02ec05d0dfd01b61fb8a17032601b205fc1c9138101b624084bd00d901be07680e708f602fc037800100c6044c39a86c30dfa145c33b81570fc9039e00084cf01da032438280db017e0fcc02384630956134c383865709d61cd205fc06f01da063c06481d10002018c26687550d861bec36d80bf082a11ec08480f71d5e254c07388a322223a2a073c1d1099a254c1ad81ce80df03b40c784ab000201bc1f988ef0dfa1c1c28b865701ce1cd2037c0f9000201bc07640f981da03f408584bb054e044c0818105031e133c00084390d2205c4119901d01fe03e2081c10b01da03f400084bb054e044c28c81030789042e0768439017e12ac000810b154a09f41ae83e90dfa1cd4369837c821702fc74486fb0216041430580ed099e0004207862317de)))) (q (q (ReplayFast.packedGroup 6 0x229c037885483d712ec00f41e997020aac5a041e7839212ac290801c83c7078c2d685b31d01078e73b85a71cf1072e0e588628217042c0f18cdd0556339a0f1c2a914a9078600e86030bfe01720efcda319b60abc70841d985760b440f741d79b6633a41578e42839f05c400e4117803a045c0e640fb81f632e466141cd926600244a541cb801221ea091cd670246354a0e3c0c71ac1070613e8aa8835b007407b815a83332dec5a882ab171d064601a90688117022c67440ef8366009202ec05d1b7203bc7294185849609120b8ca451a4105ae6e68cff055239320a4cdcd1cf60abc67f40ef855e33ba06bc1871d9501d61f383db00ea035a059c035017e002405983f307b621ba05fc0bf154e0f7c45340bf87e60f6c45140b3817e0f7c05940e9803a3fd413e40e582d600040d640d787ce0f6c54e40c7806a05ac0048035018e02fc1eb89e2818f0fb41ed89de817f00d44f78009154d02e65878afd05522c72059c03510e6002445340b19bfe396c1328c7080e73e3c2f381c105a900260178001006a2554000802f006a002400e8073002e266c2e7913280e7000401780350c56267a017c02f00ca0024000801b006a11b40a4895721ea1afc5ec8e8909aa26742548623001a051407480b3033100be0048f8f1a8e000400d85ff00ca005c2fe86010b8a11b489b86bf17b23a2482d84d507da0f6c1f98a19130e2654438870b05f20642010ce890dda43d2004c009005e00843f38e888043000401780c7006a078c10080210e1d00be000803511a6266c032801d030a059c234828d10c9002601a800903c6000410088d30f1a02c47c7858b1a8e061401a80010d761af476e8f4b005e18541168065097617f442f815705c210cc03980e505ee2622058c001006a1a4c4cf4009816205242378001006a002405c802110c102e60328001051a0b8c35f8bd920b6179c7f180e68163000401a846d0012008441b402982e200a200ec0b1006a0072058c0ef016222444b4806500de12ac36180b9017e071a058c0ef01ae29dc03281cb00de071c0e486c30dfa145c8a98a6f097a1b3c0ab87011e9600d40e682010036351c7c786490bfe162c0588a7107b6093c50440d781de072c25580d6839b072c037802f038d072e0778968820300d43e540ef800200d40e580650e6e214c382828b01b6040417180ef12dd072e00081c7029225d4236803500ca0084146885305c6002435f801717b23a244b841c79386000449b41c1832641820d6c1ad132e0f5c4c441ad87da0f6c4c24103903e38f41328c6281bb37ac06e826518ad01ae081806a835331ac60982ad191d069e6748e1d055a390a07ec21d0ece1f7c25c8e868177163436240b7817602da00ac01501f903fe00a80fe8347005441840b1802a02c205ac0150169068600a8768833f00547d7419d802a178a0ccc0150c19063600a818c810b00540424197802a3b820c8c0150b25062e00a8f36830f00547964183802a16120bbc0150a1900a600a8028810f20943438263010d05d60ba817900a223da0b5c48b15320f5c5534165840235a20b0ccbb1ace0abc6894117806a00040ad8a1d1436045c50a415b806a000450e800104fa3fd44d2415996da2dc45824125824a35420a1c03116e6097457c412b9baa09846474127990a373c1308e0a82230ab46b341038206207c054841d1041040e12f82650d11038e6788e45055a398206ece1918d209746fc40d9859e139a069c2af19e1031659b8b4904be2cea060cb390e822ba205dc26704da38f41558e18816f02dc0a182ab04d2315a05bcc8904d2318a02dc61711f2016c63b82ab186502b66eb826b187902a66f78c4a814f378471682391c6d02067018e6304ca31e2013c2611b81006e00d80270fc202043b0878300de02dc3d240818036009c06c801b0f4a009c3f0878302fe1b0c40186fd0a2e029c2e380170101029e8b987da8103006c013880b0f061b0c37f86e701b901b669e8d2104c230aa031c193059500966908d5b0556362a00dc06300360004013879902921dc2010cf3f0db9006e00d802708da00042678213042a09343b8878d0d7e2f6436e8747002e002200dc001004a004c010801b015a1e4c2e79133015101762838504804f00d40b240238326189a00eca75000225ca00ac01d002a008c00087a700de029c4db81f90c6603da011c015003a12ec3718772802b007400a802700ba008c4db800880bb000400e81110ffe007425d8479136e049c3fb805d014d009e00a801d0976008c23c89b7024e1e1c1de80a680471ffc00e4015810200543c2862b0eed005604085dd03c6005401380010392008c08880d30176029c311806d02ea049c79787e280db12ac2368001003a12ec07182e70a1611ec047842f0b8e055c37b83a70ff601b43fb40bb8002007407184ff09ee030406284530ff615843fb80bb0ab6308a069c001003a12ec07182e7004e07fc101808f20f603043ea85c702ae440c06987f714c219aa011c001010217740f1801d09760b9c011802f0bea1fdc10080a7011e12ac5324081901a00043cd4023803a040c071401d803a000401a80a7100a05fc3f1401d806a02040ac8015004e008c00e879b0f261dcc3cb815b0e921e1401786a10b160f0409582e882b73a2438386c10f0a0b5c89587768103020401a80a68103) (q (ReplayFast.packedGroup 6 0x10544f5847b02e606342a28ee481e7149422881c5033900a60b9802881b303cc0a040d79b52371412f8d9a808700740b181670085031e07481c9029501d600e803500e9005e00b80350bb2188a05fc6f901ad0056064803f002902e60ca818f083101d64c0897d20fa25fa011c0e3004609ac5274023818e303200bc01701b2149c292802300020c9c034c0b90159008e03a80d901f203da00bc0d900ea008c29285230a52007401a8017017e08040348122817f066c07b8f910bce04c200bc0d9006a15543118017017e011a06cc0350c4603640c980750046148c29485e7058e05f403240d981b2002403a80230a4e14942918529006a188c4418601028e05e447b8eaf089a04c47c881d301060ef446141478a4a14a407c801d006a08040b041319df20b1c00840d9803a0364464803512fe1804098897707da3e141de897c826300d44bf801d1d5e252c4be817b0845036601a85550c46005c06c897c80eb01d42aa80d9003a00d489a87310e662f643608e891e92056a06cc0bf003a00d44bf8467226a129c7df40bf8262007203ac067059901a61678ef90021019e01a8623002e011c4be8043001203240f9403383d22dda011c525028e149c01a8601011e188c82f85230a52220c011856901b212040c985230a5200d488f8033037e387c828834d017e019a019cf8f04e6447c34b8481006a01946a18299017601a409e800100121f1403a803281b300d43118883036642b403180f501b2019203ac0751285051e0a380350631051e2b4803504021494294801d059a3abc0bc816080f718e402781f51daa051a027c26b04ba383c00e8ed51d063b4402782cf00f5051e00e82ff059e06a2067c25f1b3902fe0678001017d044e14680be820f1d5c66a40c798ee0ab463340a99db6068a04fc09f055a07f45d1409f9c2a37745ea851b1c2d01f671e8ce5055a386201ececf1daa007404f80a90eae097c5118c7d007a1d4484a8b9b0572310c11f807d044e320a054ced5013e3b3c00e8c51103e30241568c470ea2425411382b90151027e00e825d04d6027a04cc4a301ce0abc5854079818e05aa035c09900f100ce223806b04da00ca05dc01d006a080400b80ad017225fc4be8e890b9e081c37f40b9834a0072056c01d006a276449c817f03e5027e706809f05fe336204fcecf1c0a0ab47008df9212a2f4c1138e090572206c05d8dda80d730d463f82631899013614c804d0bfa351a026c4cb006a01ac02682030a7e02e445b8ff2809b01ac06a84bd099607bc00e80350e0a074404f8fbd020e3fcc0268ecd011e368404880ad055e2ce46d480570d1610740ab8daa80d700d40f881d100d6041e01a8205212501ae01a81f100223b3c4248ecd036602b40358047008700d44cd897d14f221c2006c5d50ba600340bb401f829e1f7c16681b31d9a010c03283250bfa180c08987670092007c10e86e500be0dbc2fe860300ca00740a3827304de186c0768107035a07320a3c15303ca051c13f81e31c7e39042d28e3482a72e245ba826916a1044e2fe8603022601920a7c01b0bfa17542e982cd03660194301800d02ee096402f4043803606d40218179029e054c2ea85d30306096430881768307054416a415b943a00044aa40d3803a2dfc5be8dbd0bfa180473080d305563914167815305a21b7c01d81eb206a042477b4005851e0a34002412b825638420abc871008e0f7c4ca41458c362efc2b98186822b056c0e640bd822a02f2083c219016102f642a80bd12f1035e109825901ad02c66e78d9304862f0a04cc1a904ca3a0c03dce51055a341203ccdfb19b60ab4708406f94463042002c0051151018e03182cc80af00d406a82030c32424201cc0051152000443040339b3a099461a402f8dbe02c40179095031100be017806f0ea21b7c019832b00f2051413280391bb21b2c321801d05fe335c13a8ca7020e015c04c816300f505166208c491daa0bfc63b8c0d103609d4362827718061c440ff8c7480f300bc28d806f8dbe01bc1328ecf1bf901be36f8ecf18d900be3a886df1c0242540c4802f1daa3982017cecf1cae0bfc678881b0d8a1c3438882091bce09d413b8cab03fe397a002c1fb000a00d410286a503b6002442081e710a900160fd800500de12ac00d801d006a076c10181c91fea0194438800d1092051436186fd0a2e1b3c0ee8157015e04543ed81830bfa044a002c85503f600bc0ed80011a8601e40fd802f03b6350c06d818f03a2006c3078871000a14640cf41fb806a182c005885e83f3007424f849d092a2bcc10681f915ea0ae40fd420f9f1e188a106cae715ee0ab4577415f882a197a05cc0b92022057a05ccb0f003a1d9c05c8afd059e0abc0158b2d0c062ca20afc15f00562ca209bc137132202f442f40e7969e2d44251407f86560f54019807e819f033c07383df132d061620d81510729033e073885e8027004c5de401584260052009c2850309004636b8064801f003c0098011019d082e4ca83d9130d07fe2b8820a80fb0824347864100b20cac11c90db00f9029e5ee8e2d1bc238dc05380bd141907f66708cd10a36338a0fdc51b15d507e656a8ad7094505a6363816883eb315412f8c8a83db2bc43e98b7c815b0a3414781ec8153097c05680a9189e146c5c941f184060fba0f5c1eb0d0907be07e80d483db) (ReplayFast.packedGroup 6 0x87400f8eab019202d40e3402b9daa0b3c0158015000a3b54301850302a6181416982cf0146007401d84a3005e16d41c3803301960b4c16780a30036001400e80350406080406680ff00f100ce16780a30036001400e803501520334045811302d500be002801d06da2fcc045828d00ea03dc0054015802a3b5400286030baa174c3028153082a0b3c00d82d3034200ec217844d0c21005620a8ed50146001401a8049043a0b3c214860305a6054c29e8015003e001400d8035001a0592012c01d043200942d5806103c900961448dab1b5e16bc6d64013800a004c017802521c23d12012c025005e004c0328ecf05a6006c0028f45064e14bc0a2810100150096017802500260194767801b000a04247668f450a5e0514005402f802615dc01282cf003a00bc07a82ff002500be017801305fe004c0329095004a0b3c002801d009e069c13782cd1f6a018a018c0051a8d00be0098d8d000a30ac012c01305fe00c401780250026019476782d3059e001400e8577064e013c0d3827104e6034430d800a806300c401a8a48806300d4102402f802600b600284bd2161009600982cf000a00740128f45202206a2012c013059e001400e8d8d0351004e002801d059e0174009803f0049004e00282cf003a004c02e402b800a00745bc8b4f05522c2a011cd051a0e168c6804017800a00740588bc7002e0aa411e8d008043001404b4017978e0aa466982491741004e0778a3a802300140e7400f800a007414c88bf03ad00060008068800b0014032400982da011a002c005004200ac2ff85fd003a008c008817d001204ec02481910932350a004c5fd0c0217fc0108005002e00ac009802302fa3684008801d05a200bc04882af00621f6c01681b7003a0abc008803501ae1074007820303e604d4004835312fa2aa454b80e907c2033c6e5400f837200d406881f701b63ef4026805701aa00e400780f70b6a25f44cd820b132a03ac8604031800a00842ff80230056004401a820114a20812017c1b31df100b6062803a80470bfc76780170bfa17fc0108005064e089476780dd007a1d4408190950572008c516801d04ca37bc6eb8df119aa2f341ba824300b200b403f81050085008e0538c608027004c10b8071044a00f40178b6e802700c400e80111b421d9c04882af168e097c59c4005804217fc2fe801d000a0b3c009876700e202dc06040138056001401085ff0c0217f400b802305fe0b4c167801d006a00fc0d881b300b600cc025861703d603e4820803b04d2004c1a98015011e045a01fc035040200fc0468a06804700ac00286010bfa00d417f8053032206cc0338a06800b00742fe85ff00420b3c037802305a6001403982cc800b00142fe85ff00423b3c193802b002e0b4c1678ecf003a425400580f700ea04040fb80d1007209ec145807d013e38e47178bdf0a36378a005c01d006a002c03a80090106028483e81f280df0894002c021005617fc30085fd0036005c00e82cf05a6042c037826904d6294c27a80d3007614dc05f80050b6216cc09a8dc8811b11340ba4067889a02e2010c02b053204a46a180208017000400580c70159008601580350402019c31180bb000200240e68021010500be24e841501823b3c1d2807103da42540fc826b02b2043c5b6402b81da17fc061802b05fe0c52015c5fd005e03b4061802b059e023400e8095021609ac06940958bfe00bc07680c30056025400b90950235037600e803d0206037415681068187038c01a80c281f7074c004897681f31d9c02481e507220112067c371019e3aca076c601005e0234076802b0bfa005c00e82d3044a34645878b1101f61a140f2812081eb354c0888cba812b00bc2fe801d012a03d401580a3043a3fcc07d40f5805e03b6167802a812b0a6404a40e3805600ba04ac5fd005e025417f85ff06290256071826b003a00ac16780951a9e0ab469f40e3805600741678c29183a0ab460240d3803a30e428a8c07055a0b3c618408d805e09a4131801d042e17fc2fe8035011a1d3c22d80c384e6083a046c2cf0e9d01be037808d1c9e0aa4681408d855e0aac676406f9ba233341568db680a717fc0694045875e023c372402f805e17fc30085fd003a36145958b291a360abc1558cc11aae0b3c2738e8701ea00dc10f8427123900de07a808f1df100b6195802d0b9e05a431e402f8bfe005c01b802f1af900de1129095020a0a646a58c25021a2eda017c225212a17fc00b8037059e00bc15c808c806f089484a82ff1d9e17fc2fe801d00de03b407c80e3141a34a415f8ed9006e01f401e824b04f601140e540378bfe34a413782ff0bfe00742fe8ecf01f20894037860100a600d401b81150002030c0b681c0806f0bfc2ff8036822b36140a68d5681f339bc67b82ad1c9503b65fd8ba7055a2f92046c02b09ce06046be8c251a523b3c0b782228053019430286030a4a057c00b8b83011a00a2055c13300bd02360ea8e87094602ac0434029806a007400b812302ca2004032860317061814014808d1dd2054401d4029802e006c04382d301e603b42b491190051023601a801d002e048c0b2880117061814292801b043e01240c680f906de175c2e0838b0386023409989b90229048e00b80650c062e0c3028525003600d416882cf0b86021c2eb8415007603e4100879e81f3))) (q (q (ReplayFast.packedGroup 5 0x77c03b82d106160034052901b07520064008811f026a04cc0a481d704b632946e38ccf013a038419480030c95004680886030021006680886030012007400281df000e375412d81d7026605c2006c005003a003400f84a2801f001400e84bd001e0064808838d0c06006c0f082d1001a0e6c00fc0991719006e00780190732180c8088007019a12f4002801d0ece00dc022819907350066003800f001200147a28533002b02ac00a400f80120014016800f18f2009c701400f801e0014004802d010e04fc0038017003600640c28051071e3bec06c4019800a002401680870c06001c6a382cd0e6e0424005400f805a001400480870c06006409f84bd002e006c00e80350f820784168809906c20e141c483650292015407282cd0c920212003c01f001e00240028035040a080c323800701ee01940e8802300ea212423d8953010e180c3ed88f703660e2405e8c788047001c01c8a7900ca007c01a820303a2001c07b8039040a191c0078009000a00744bf899f2182177435d86e71e2e266c424847b12a6021c30187db11ee06cc1c4813718f1001e003801f80ca003c004800505320492007c023001e007c00b8005003a2cc459980251f6a06f40d580cb03b20aec22f803108f6002c0324025800a2ccc0f74023800a14cc8088f4501a9001e0028035000e080a010c017000a00745e18ba9055e2ffa007c0650c8e035407e800f0c060a6400a401f806a08140028630802f019484a8017003e0024002801d1706380c6e0826304b6398c714812f03de180c3e34017802e007c0028c78802b00240028485002a205200fc01d003e00842c78005044a008c09680ca8047007c010812f023a00241414021859a007c01082250b1e001400e802303b2032a011c1af0376007c01082250082163c002801d01962cc459982bd0e56117c0498311068202cc6bd4021806a057200fc2cd002e00140db8c2a80330024002812a802f005c84a80af0012001403282990111005e84a80af001200140328089027201b200ac009000a121440c8a5a80270024002807b1c7e0464632400980120192006c005003a2e3c07382af1619002600486030025002600982d3059e005400d8005003a095c12c826f04e209cc76a8605003243a4400801f059a018c0aa8bef031603cc0068017004600240e6401f803a00d4382820301bd006600f82c2802b004c30180131daa0084009802b0146012400d80150032065c30287671daa087c10e860302f2007c0178135025a00cc01d80c900520d4c0128116806700140a9402f8c063b540028153014600ac10f87670092006c00a8019032e07940bc8605031a) (ReplayFast.packedGroup 3 0x380c870802680030004008801505a2180c303800b206e0032005c00f0aea3cc40008003001200140364001802a0b44001800f001200140058001028641c40448f051e6100060058603002e001c0078015206e008409e8005003a052400480030c0e0b4400685750136049c19681290b1214b41e3841706a6000407d400b8006001c0048005010e004c76781291daa0c9c6a38d43001500560018009000a00540438ed500120014035801c802b001430390b103c10046002800900bd000e1128003000e002400280148007003c002803500061c8c2668b8320d22cca001c6030c0e404400780070012001400e81e10042)) (q (ReplayFast.packedGroup 1 0x1c834800300120014870806c800f0004001800f000e13340e886a503ee091c0bc89531a8604a4078901b0025003617f808680170024002808118f2) (ReplayFast.packedGroup 0 0x3280030002002c00080030012001400680350002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26046 : (runProg 6 (evenMask 217) (s26046,get4 s26046 0) p26046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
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
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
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
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h28 h30 h56 h60 h64 h78 h84 h87 h91 h93 h94 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u29 := (R u93 Z1466 93)
  have u96 := (R u126 (R u94 (R u93 Z1549 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1552 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1554 93) 94) 126)
  have u95 := (R u93 (R u91 (R u87 Z1609 87) 91) 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s26046 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4565 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z826 u78 78) u96 96),(R (R Z5320 u84 84) u86 86),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z2084,(R Z6885 u16 16),Z2084,Z2084⟩,⟨(R u126 (R u94 Z3200 94) 126),(R Z7593 u28 28),(R u126 (R u94 Z3200 94) 126),(R u126 (R u94 Z3200 94) 126)⟩⟩,⟨⟨Z172,(R Z4798 u84 84),Z172,Z172⟩,⟨(R u87 Z1193 87),(R Z5624 u90 90),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2277 107),(R Z7026 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3491,(R Z7850 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4981 u90 90) u96 96),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1774,Z6176,Z1774,Z1774⟩,⟨(R u113 Z2514 113),(R Z7286 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3761⟩,⟨⟨Z512,(R (R Z5156 u78 78) u96 96),Z512,Z512⟩,⟨Z1969,(R Z6564 u28 28),Z1969,Z1969⟩,⟨(R u56 Z2750 56),(R (R Z7391 u16 16) u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩,(R (R Z4140 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4652,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z907,(R Z5382 u84 84),Z907,Z907⟩,⟨Z2177,(R Z6925 u16 16),Z2177,Z2177⟩,⟨(R u126 Z3293 126),(R Z7647 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4860 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1279 u29 29),(R Z5763 u96 96),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u109 Z2326 109),(R Z7065 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3555⟩,⟨⟨Z382,Z5029,Z382,Z382⟩,⟨Z1840,(R Z6270 u16 16),Z1840,Z1840⟩,⟨(R u49 Z2532 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3832⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5193 u84 84) u86 86),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1992,Z6750,Z1992,Z1992⟩,⟨(R Z2834 u120 120),Z7421,(R Z2834 u120 120),(R Z2834 u120 120)⟩,(R Z4202 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4741 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z996,(R (R Z5438 u86 86) u90 90),Z996,Z996⟩,⟨(R u43 Z2223 43),(R Z6949 u28 28),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3357,(R Z7686 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z265,Z4897,Z265,Z265⟩,⟨(R u91 Z1395 91),Z5817,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7184 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3619⟩,⟨⟨Z401,(R Z5067 u78 78),Z401,Z401⟩,⟨Z1870,(R Z6312 u28 28),Z1870,Z1870⟩,⟨(R u49 Z2590 49),(R (R Z7333 u16 16) u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3884⟩,⟨⟨Z615,(R Z5221 u86 86),Z615,Z615⟩,⟨Z2043,Z6788,Z2043,Z2043⟩,⟨(R u113 Z2921 113),(R (R Z7452 u28 28) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4767 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1101,(R Z5487 u86 86),Z1101,Z1101⟩,⟨Z2242,Z6978,Z2242,Z2242⟩,⟨Z3436,(R Z7764 u28 28),Z3436,Z3436⟩⟩,⟨⟨(R Z323 u23 23),Z4929,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6008,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨Z2481,Z7231,Z2481,Z2481⟩,Z3684⟩,⟨⟨Z470,(R (R Z5095 u78 78) u86 86),Z470,Z470⟩,⟨(R u109 Z1918 109),Z6430,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7356 u16 16) u28 28),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,(R Z4082 u96 96)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5279,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z2060,Z6833,Z2060,Z2060⟩,⟨(R u107 Z3037 107),Z7508,(R u107 Z3037 107),(R u107 Z3037 107)⟩,(R (R Z4430 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4572 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5342 u84 84) u90 90) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2093,Z6904,Z2093,Z2093⟩,⟨(R u126 (R Z3205 u125 125) 126),Z7623,(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨Z180,(R Z4806 u86 86),Z180,Z180⟩,⟨(R u56 Z1214 56),(R Z5632 u90 90),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u45 Z2301 45),Z7032,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3500⟩,⟨⟨Z356,(R Z4990 u90 90),Z356,Z356⟩,⟨Z1781,Z6210,Z1781,Z1781⟩,⟨(R u113 Z2519 113),(R Z7292 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3765⟩,⟨⟨(R u43 Z525 43),(R Z5160 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1975,(R Z6700 u64 64),Z1975,Z1975⟩,⟨(R (R Z2783 u86 86) u120 120),(R (R Z7396 u16 16) u64 64),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,(R Z4158 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4674,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z932 u84 84) u86 86),(R Z5391 u84 84),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z2200,(R Z6930 u16 16),Z2200,Z2200⟩,⟨Z3319,(R (R Z7651 u28 28) u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z237 65),(R Z4867 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1315,(R Z5774 u96 96),Z1315,Z1315⟩,⟨(R u45 Z2331 45),Z7125,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3564⟩,⟨⟨Z387,Z5037,Z387,Z387⟩,⟨Z1850,(R Z6278 u16 16),Z1850,Z1850⟩,⟨(R u113 Z2552 113),(R Z7316 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3859⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5200 u84 84),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1996,(R Z6763 u64 64),Z1996,Z1996⟩,⟨(R u56 Z2846 56),Z7427,(R u56 Z2846 56),(R u56 Z2846 56)⟩,Z4218⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4745,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1005,(R (R Z5466 u86 86) u96 96),Z1005,Z1005⟩,⟨(R u107 Z2228 107),(R Z6961 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3378,(R (R Z7696 u28 28) u64 64),Z3378,Z3378⟩⟩,⟨⟨Z272,(R (R Z4911 u78 78) u96 96),Z272,Z272⟩,⟨(R (R u91 Z1411 91) u95 95),Z5827,(R (R u91 Z1411 91) u95 95),(R (R u91 Z1411 91) u95 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7190,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3635⟩,⟨⟨Z405,(R (R (R Z5075 u78 78) u84 84) u90 90),Z405,Z405⟩,⟨Z1879,Z6336,Z1879,Z1879⟩,⟨(R u113 Z2605 113),(R Z7338 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z3980 u78 78)⟩,⟨⟨(R u45 Z622 45),(R Z5240 u90 90),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z2048,Z6800,Z2048,Z2048⟩,⟨(R u60 Z2950 60),Z7474,(R u60 Z2950 60),(R u60 Z2950 60)⟩,(R (R Z4274 u84 84) u96 96)⟩⟩,⟨⟨⟨Z139,(R Z4774 u96 96),Z139,Z139⟩,⟨Z1108,(R Z5498 u86 86),Z1108,Z1108⟩,⟨(R u43 Z2246 43),Z6988,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3452,(R Z7805 u95 95),Z3452,Z3452⟩⟩,⟨⟨Z331,(R (R Z4937 u84 84) u86 86),Z331,Z331⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6042,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2485,(R Z7237 u64 64),Z2485,Z2485⟩,Z3707⟩,⟨⟨Z476,(R (R (R Z5117 u78 78) u90 90) u96 96),Z476,Z476⟩,⟨(R u109 Z1931 109),(R Z6448 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z7361 u16 16) u28 28) u64 64),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,Z4102⟩,⟨⟨(R Z748 u16 16),Z5286,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2064,(R Z6844 u28 28),Z2064,Z2064⟩,⟨(R u107 (R u91 Z3045 91) 107),Z7552,(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩,(R Z4440 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4618,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5347 u84 84) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z2100 u120 120),Z6913,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z3235 u64 64),(R Z7632 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z189,(R (R Z4828 u90 90) u96 96),Z189,Z189⟩,⟨Z1218,(R Z5646 u90 90),Z1218,Z1218⟩,⟨(R u45 Z2311 45),(R Z7053 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3510⟩,⟨⟨Z369,(R Z5015 u96 96),Z369,Z369⟩,⟨(R u107 Z1815 107),(R Z6236 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2523 49),(R Z7296 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3813⟩,⟨⟨(R u107 Z547 107),(R Z5167 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1982,(R Z6715 u16 16),Z1982,Z1982⟩,⟨(R u56 Z2795 56),Z7406,(R u56 Z2795 56),(R u56 Z2795 56)⟩,(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4692,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z960 u27 27),(R Z5398 u84 84),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2204,Z6935,Z2204,Z2204⟩,⟨Z3327,Z7673,Z3327,Z3327⟩⟩,⟨⟨Z249,Z4875,Z249,Z249⟩,⟨(R (R Z1328 u28 28) u30 30),Z5790,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u45 Z2338 45),(R Z7166 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3606⟩,⟨⟨Z392,Z5050,Z392,Z392⟩,⟨Z1859,(R (R Z6290 u16 16) u64 64),Z1859,Z1859⟩,⟨(R u113 Z2556 113),(R Z7325 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3863⟩,⟨⟨Z602,(R Z5207 u84 84),Z602,Z602⟩,⟨Z2021,(R (R Z6771 u16 16) u95 95),Z2021,Z2021⟩,⟨(R u56 Z2853 56),Z7432,(R u56 Z2853 56),(R u56 Z2853 56)⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4753 u78 78) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1064 u23 23) u29 29),(R Z5473 u86 86),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨(R u107 Z2233 107),Z6967,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3393,(R Z7729 u64 64),Z3393,Z3393⟩⟩,⟨⟨(R Z295 u78 78),(R Z4915 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u94 (R u93 Z1498 93) 94),Z5846,(R u94 (R u93 Z1498 93) 94),(R u94 (R u93 Z1498 93) 94)⟩,⟨(R Z2456 u64 64),Z7203,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3660⟩,⟨⟨(R u65 Z437 65),(R (R Z5081 u78 78) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1885,(R Z6348 u64 64),Z1885,Z1885⟩,⟨(R u113 Z2617 113),(R (R Z7342 u16 16) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4000 u90 90)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5268 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u56 Z2052 56),Z6812,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z2971 u62 62),Z7484,(R Z2971 u62 62),(R Z2971 u62 62)⟩,(R Z4288 u84 84)⟩⟩,⟨⟨⟨Z158,Z4778,Z158,Z158⟩,⟨(R u87 Z1177 87),(R (R Z5610 u90 90) u96 96),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6996 u28 28),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3458,Z7833,Z3458,Z3458⟩⟩,⟨⟨Z335,(R Z4946 u84 84),Z335,Z335⟩,⟨Z1754,(R Z6062 u28 28),Z1754,Z1754⟩,⟨(R u113 Z2506 113),(R Z7253 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3715⟩,⟨⟨Z489,(R (R Z5121 u78 78) u90 90),Z489,Z489⟩,⟨Z1955,Z6486,Z1955,Z1955⟩,⟨(R u49 Z2694 49),(R (R Z7374 u16 16) u95 95),(R u49 Z2694 49),(R u49 Z2694 49)⟩,(R Z4122 u78 78)⟩,⟨⟨(R Z774 u95 95),Z5297,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u56 Z2068 56),Z6869,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u60 (R Z3076 u28 28) 60),Z7573,(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩,(R Z4452 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4645,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,(R (R Z5375 u84 84) u96 96),Z894,Z894⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6919 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z3260 u95 95) u125 125),Z7639,(R (R Z3260 u95 95) u125 125),(R (R Z3260 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4832 u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R (R Z1253 u84 84) u86 86) u96 96) u120 120),(R Z5756 u96 96),(R (R (R (R Z1253 u84 84) u86 86) u96 96) u120 120),(R (R (R (R Z1253 u84 84) u86 86) u96 96) u120 120)⟩,⟨(R u109 Z2317 109),(R (R Z7058 u16 16) u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3522⟩,⟨⟨(R Z378 u16 16),Z5022,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u107 Z1828 107),(R Z6246 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),(R Z7302 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3828⟩,⟨⟨(R u107 Z556 107),(R Z5177 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1988,Z6725,Z1988,Z1988⟩,⟨Z2830,(R Z7413 u28 28),Z2830,Z2830⟩,(R Z4186 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4734,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,(R Z5411 u84 84),Z990,Z990⟩,⟨(R u43 Z2213 43),Z6944,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3339,Z7680,Z3339,Z3339⟩⟩,⟨⟨Z261,Z4884,Z261,Z261⟩,⟨(R u91 Z1388 91),Z5801,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u109 Z2360 109),(R Z7177 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3615⟩,⟨⟨Z396,(R (R Z5063 u78 78) u96 96),Z396,Z396⟩,⟨Z1864,Z6302,Z1864,Z1864⟩,⟨Z2575,(R Z7329 u16 16),Z2575,Z2575⟩,Z3875⟩,⟨⟨Z610,(R Z5214 u86 86),Z610,Z610⟩,⟨Z2028,Z6779,Z2028,Z2028⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7443 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4760 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z5480 u86 86),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u107 Z2238 107),(R Z6972 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3418,(R Z7754 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z4922 u86 86),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R (R (R Z1594 u23 23) u27 27) u29 29),(R Z5968 u16 16),(R (R (R Z1594 u23 23) u27 27) u29 29),(R (R (R Z1594 u23 23) u27 27) u29 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7223,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3679⟩,⟨⟨Z460,(R (R (R Z5089 u78 78) u86 86) u90 90),Z460,Z460⟩,⟨Z1889,Z6406,Z1889,Z1889⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z7351 u16 16),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩,Z4032⟩,⟨⟨(R Z693 u16 16),(R Z5272 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z2056,Z6823,Z2056,Z2056⟩,⟨Z2999,(R Z7491 u28 28),Z2999,Z2999⟩,(R (R Z4330 u86 86) u96 96)⟩⟩,⟨⟨⟨Z162,(R (R Z4786 u84 84) u90 90),Z162,Z162⟩,⟨(R u87 Z1184 87),(R Z5617 u90 90),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u107 Z2270 107),(R (R Z7000 u28 28) u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3464,(R Z7841 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R u87 Z342 87),(R Z4958 u86 86),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1769,(R Z6098 u64 64),Z1769,Z1769⟩,⟨(R u113 Z2510 113),Z7278,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3756⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z5149 u78 78) u96 96),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1965,(R Z6530 u64 64),Z1965,Z1965⟩,⟨(R u113 Z2719 113),(R Z7383 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R Z4130 u78 78) u86 86)⟩,⟨⟨Z810,(R (R (R Z5314 u84 84) u86 86) u90 90),Z810,Z810⟩,⟨Z2077,(R Z6873 u64 64),Z2077,Z2077⟩,⟨(R u45 Z3119 45),Z7584,(R u45 Z3119 45),(R u45 Z3119 45)⟩,(R Z4558 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4566 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z827 u78 78) u96 96),(R (R Z5321 u84 84) u86 86),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z2086,(R Z6891 u28 28),Z2086,Z2086⟩,⟨(R u126 (R u94 Z3202 94) 126),(R (R Z7596 u28 28) u64 64),(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩⟩,⟨⟨Z174,(R (R Z4800 u86 86) u90 90),Z174,Z174⟩,⟨(R (R u87 Z1195 87) u95 95),(R Z5626 u90 90),(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨(R u45 Z2297 45),Z7027,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3493,(R Z7851 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z348,(R Z4982 u90 90),Z348,Z348⟩,⟨Z1775,Z6182,Z1775,Z1775⟩,⟨(R u113 Z2515 113),Z7288,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3762⟩,⟨⟨(R u43 Z516 43),(R Z5157 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1970,(R (R Z6568 u28 28) u64 64),Z1970,Z1970⟩,⟨(R Z2759 u62 62),(R Z7392 u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩,(R (R Z4150 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4656,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z908,(R Z5384 u84 84),Z908,Z908⟩,⟨Z2178,(R Z6927 u16 16),Z2178,Z2178⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7648 u28 28),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4861 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1280 u27 27) u29 29),(R Z5767 u96 96),(R (R Z1280 u27 27) u29 29),(R (R Z1280 u27 27) u29 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7067 u16 16) u64 64),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3557⟩,⟨⟨Z384,Z5030,Z384,Z384⟩,⟨Z1841,(R Z6273 u16 16),Z1841,Z1841⟩,⟨(R u113 Z2549 113),(R Z7307 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3848⟩,⟨⟨(R Z587 u16 16),(R (R Z5195 u84 84) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1993,Z6752,Z1993,Z1993⟩,⟨(R u56 Z2841 56),(R Z7422 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R Z4204 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4742,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z999,(R (R Z5442 u86 86) u90 90),Z999,Z999⟩,⟨(R u43 Z2224 43),Z6955,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3359,(R Z7687 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z267,(R Z4904 u78 78),Z267,Z267⟩,⟨(R (R u91 Z1407 91) u95 95),Z5818,(R (R u91 Z1407 91) u95 95),(R (R u91 Z1407 91) u95 95)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7186 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3620⟩,⟨⟨Z402,(R Z5068 u78 78),Z402,Z402⟩,⟨Z1873,Z6330,Z1873,Z1873⟩,⟨(R u113 Z2602 113),(R (R Z7335 u16 16) u95 95),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3885⟩,⟨⟨Z616,(R (R Z5237 u90 90) u96 96),Z616,Z616⟩,⟨Z2044,(R Z6792 u64 64),Z2044,Z2044⟩,⟨(R u113 Z2928 113),(R (R Z7467 u64 64) u95 95),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4254 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4768 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1102,(R Z5489 u86 86),Z1102,Z1102⟩,⟨(R u43 Z2243 43),Z6980,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3437,(R (R Z7765 u28 28) u64 64),Z3437,Z3437⟩⟩,⟨⟨Z328,Z4931,Z328,Z328⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z6010,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2482,Z7233,Z2482,Z2482⟩,Z3686⟩,⟨⟨Z471,(R (R Z5096 u78 78) u86 86),Z471,Z471⟩,⟨(R u109 Z1924 109),Z6434,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7357 u16 16) u28 28),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,(R Z4084 u96 96)⟩,⟨⟨Z724,Z5280,Z724,Z724⟩,⟨(R u56 Z2061 56),Z6834,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u107 (R u91 Z3041 91) 107),Z7510,(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩,(R (R Z4432 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4586 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5343 u84 84) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z2096 u120 120),Z6905,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z3211,(R Z7626 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z182,(R Z4807 u86 86),Z182,Z182⟩,⟨Z1215,(R Z5633 u90 90),Z1215,Z1215⟩,⟨(R u45 Z2307 45),(R Z7033 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3501⟩,⟨⟨Z360,(R Z5012 u96 96),Z360,Z360⟩,⟨Z1782,(R Z6230 u64 64),Z1782,Z1782⟩,⟨(R u113 Z2520 113),(R Z7293 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3773⟩,⟨⟨(R u43 Z530 43),(R Z5164 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1976,(R Z6708 u64 64),Z1976,Z1976⟩,⟨Z2787,(R (R Z7397 u16 16) u64 64),Z2787,Z2787⟩,(R Z4160 u78 78)⟩⟩,⟨⟨⟨Z35,Z4675,Z35,Z35⟩,⟨Z936,(R Z5392 u84 84),Z936,Z936⟩,⟨Z2201,(R (R Z6931 u16 16) u64 64),Z2201,Z2201⟩,⟨Z3322,(R Z7661 u95 95),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z239 65),Z4869,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1316,(R Z5778 u96 96),Z1316,Z1316⟩,⟨(R u45 Z2333 45),(R Z7133 u28 28),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3566⟩,⟨⟨Z388,Z5041,Z388,Z388⟩,⟨Z1853,(R Z6280 u16 16),Z1853,Z1853⟩,⟨(R u113 Z2553 113),(R Z7320 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3860⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5201 u84 84),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z2017,(R Z6764 u16 16),Z2017,Z2017⟩,⟨(R u56 Z2847 56),Z7428,(R u56 Z2847 56),(R u56 Z2847 56)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4746,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1008,(R (R Z5467 u86 86) u96 96),Z1008,Z1008⟩,⟨(R u107 Z2229 107),Z6964,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3385,Z7714,Z3385,Z3385⟩⟩,⟨⟨Z277,(R Z4912 u78 78),Z277,Z277⟩,⟨(R (R u91 Z1412 91) u95 95),Z5831,(R (R u91 Z1412 91) u95 95),(R (R u91 Z1412 91) u95 95)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7192 u28 28),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3641⟩,⟨⟨Z406,(R (R (R Z5078 u78 78) u84 84) u96 96),Z406,Z406⟩,⟨Z1880,Z6342,Z1880,Z1880⟩,⟨(R u113 Z2613 113),(R Z7339 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3982⟩,⟨⟨(R u45 Z627 45),(R Z5241 u90 90),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z2049,Z6801,Z2049,Z2049⟩,⟨(R u60 Z2960 60),Z7475,(R u60 Z2960 60),(R u60 Z2960 60)⟩,(R Z4277 u84 84)⟩⟩,⟨⟨⟨Z141,Z4775,Z141,Z141⟩,⟨Z1111,(R Z5502 u86 86),Z1111,Z1111⟩,⟨(R u43 Z2247 43),(R Z6991 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3454,(R (R Z7816 u64 64) u95 95),Z3454,Z3454⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4939 u84 84) u90 90),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6046,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2495 49),(R Z7238 u28 28),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3708⟩,⟨⟨Z477,(R (R Z5118 u78 78) u90 90),Z477,Z477⟩,⟨(R u109 Z1936 109),(R Z6454 u28 28),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z7371 u16 16) u95 95),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,Z4104⟩,⟨⟨(R Z749 u16 16),Z5291,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u56 Z2065 56),(R (R Z6847 u28 28) u64 64),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7567,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩,(R Z4444 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5351 u84 84) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6916 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z3236 u64 64),(R Z7633 u28 28),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4829 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u56 Z1219 56),(R Z5753 u96 96),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u109 Z2313 109),(R Z7054 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3517⟩,⟨⟨Z372,(R Z5016 u96 96),Z372,Z372⟩,⟨(R u107 Z1818 107),(R Z6240 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2524 49),(R (R Z7297 u16 16) u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3817⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z5171 u78 78),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1984,Z6718,Z1984,Z1984⟩,⟨Z2827,(R Z7410 u64 64),Z2827,Z2827⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4706,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z962 u23 23) u27 27),(R Z5402 u84 84),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z2206,(R Z6936 u28 28),Z2206,Z2206⟩,⟨Z3328,Z7674,Z3328,Z3328⟩⟩,⟨⟨Z255,Z4878,Z255,Z255⟩,⟨(R (R Z1329 u28 28) u30 30),Z5791,(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨(R u109 Z2356 109),(R Z7173 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3612⟩,⟨⟨Z393,(R (R Z5057 u78 78) u84 84),Z393,Z393⟩,⟨Z1861,(R (R Z6292 u16 16) u64 64),Z1861,Z1861⟩,⟨(R u113 Z2557 113),(R Z7326 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3864⟩,⟨⟨Z603,(R (R Z5209 u86 86) u90 90),Z603,Z603⟩,⟨Z2022,(R Z6773 u16 16),Z2022,Z2022⟩,⟨(R u56 Z2856 56),(R Z7433 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩,Z4230⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4755 u78 78) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1065 u23 23),(R Z5474 u86 86),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u107 Z2234 107),Z6969,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3395,(R Z7732 u64 64),Z3395,Z3395⟩⟩,⟨⟨(R Z296 u86 86),(R Z4916 u78 78),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u94 (R u93 Z1500 93) 94),Z5856,(R u94 (R u93 Z1500 93) 94),(R u94 (R u93 Z1500 93) 94)⟩,⟨(R Z2457 u16 16),Z7210,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3672⟩,⟨⟨(R u65 Z440 65),(R (R Z5082 u78 78) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1886,Z6350,Z1886,Z1886⟩,⟨Z2626,(R (R Z7343 u16 16) u28 28),Z2626,Z2626⟩,(R Z4010 u96 96)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5269 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z2053,Z6814,Z2053,Z2053⟩,⟨(R u126 Z2978 126),(R Z7485 u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩,(R Z4292 u84 84)⟩⟩,⟨⟨⟨Z159,Z4779,Z159,Z159⟩,⟨(R u87 Z1178 87),(R (R Z5611 u90 90) u96 96),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u43 Z2251 43),(R Z6997 u28 28),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3460,Z7834,Z3460,Z3460⟩⟩,⟨⟨(R u87 Z336 87),(R Z4951 u84 84),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1755,Z6074,Z1755,Z1755⟩,⟨(R u113 Z2507 113),(R Z7255 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3716⟩,⟨⟨Z500,(R (R Z5122 u78 78) u90 90),Z500,Z500⟩,⟨Z1956,(R Z6490 u64 64),Z1956,Z1956⟩,⟨(R u113 Z2708 113),(R (R (R Z7376 u16 16) u64 64) u95 95),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4124 u78 78)⟩,⟨⟨(R Z775 u95 95),Z5298,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R u56 Z2069 56),Z6870,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z7574,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,(R Z4465 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4646,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z904,(R (R Z5376 u84 84) u96 96),Z904,Z904⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6920 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z3261 u95 95) u125 125),Z7641,(R (R Z3261 u95 95) u125 125),(R (R Z3261 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4833 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1254,(R Z5760 u96 96),Z1254,Z1254⟩,⟨(R u109 Z2319 109),(R Z7061 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3524⟩,⟨⟨(R Z379 u16 16),Z5023,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u107 Z1830 107),(R Z6248 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2529 49),(R Z7303 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3829⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z5178 u78 78),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1989,Z6727,Z1989,Z1989⟩,⟨(R u87 Z2831 87),Z7416,(R u87 Z2831 87),(R u87 Z2831 87)⟩,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4735 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,(R (R (R Z5433 u86 86) u90 90) u96 96),Z992,Z992⟩,⟨(R u43 Z2214 43),(R Z6945 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3351,(R Z7681 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z262,Z4888,Z262,Z262⟩,⟨(R u91 Z1389 91),Z5802,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z7178 u16 16) u28 28),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3616⟩,⟨⟨Z398,(R Z5064 u78 78),Z398,Z398⟩,⟨Z1866,Z6304,Z1866,Z1866⟩,⟨(R u49 Z2576 49),(R Z7330 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3880⟩,⟨⟨Z611,(R Z5215 u86 86),Z611,Z611⟩,⟨Z2034,Z6781,Z2034,Z2034⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7448 u28 28),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩,Z4249⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4761 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1096,(R Z5481 u86 86),Z1096,Z1096⟩,⟨(R u107 Z2239 107),Z6975,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3432,(R Z7759 u28 28),Z3432,Z3432⟩⟩,⟨⟨Z300,(R Z4924 u90 90),Z300,Z300⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5970,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨Z2477,(R Z7226 u64 64),Z2477,Z2477⟩,Z3680⟩,⟨⟨Z463,(R (R (R Z5092 u78 78) u86 86) u96 96),Z463,Z463⟩,⟨Z1890,(R Z6410 u28 28),Z1890,Z1890⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7352 u16 16) u64 64),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩,Z4046⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5276 u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u56 Z2057 56),Z6824,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u60 (R u43 Z3002 43) 60),Z7497,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩,(R (R Z4331 u86 86) u96 96)⟩⟩,⟨⟨⟨Z163,(R (R Z4789 u84 84) u96 96),Z163,Z163⟩,⟨(R u87 Z1186 87),(R Z5618 u90 90),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u107 Z2272 107),(R (R Z7015 u64 64) u95 95),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3465,(R Z7842 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u87 Z343 87),(R Z4959 u86 86),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1770,(R Z6100 u64 64),Z1770,Z1770⟩,⟨(R u113 Z2511 113),Z7280,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3758⟩,⟨⟨(R Z509 u90 90),(R (R Z5150 u78 78) u96 96),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1966,(R Z6532 u64 64),Z1966,Z1966⟩,⟨(R u113 Z2726 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R (R Z4137 u78 78) u90 90)⟩,⟨⟨Z812,(R (R (R Z5317 u84 84) u86 86) u96 96),Z812,Z812⟩,⟨Z2079,Z6879,Z2079,Z2079⟩,⟨(R u126 Z3195 126),(R Z7587 u64 64),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4560 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4568 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z829 u78 78) u96 96),(R (R Z5322 u84 84) u86 86),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z2088,(R Z6901 u16 16),Z2088,Z2088⟩,⟨(R u126 (R u94 Z3203 94) 126),Z7614,(R u126 (R u94 Z3203 94) 126),(R u126 (R u94 Z3203 94) 126)⟩⟩,⟨⟨Z176,(R (R Z4803 u86 86) u96 96),Z176,Z176⟩,⟨Z1201,(R Z5627 u90 90),Z1201,Z1201⟩,⟨(R u45 Z2299 45),(R Z7030 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3495⟩,⟨⟨Z353,(R Z4984 u90 90),Z353,Z353⟩,⟨Z1778,Z6186,Z1778,Z1778⟩,⟨(R u113 Z2516 113),(R Z7289 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3763⟩,⟨⟨(R u43 Z519 43),(R Z5158 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1972,Z6682,Z1972,Z1972⟩,⟨(R u126 Z2768 126),(R Z7393 u16 16),(R u126 Z2768 126),(R u126 Z2768 126)⟩,(R (R Z4152 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4672,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z930 u84 84) u86 86) u90 90),(R Z5385 u84 84),(R (R (R Z930 u84 84) u86 86) u90 90),(R (R (R Z930 u84 84) u86 86) u90 90)⟩,⟨Z2179,(R Z6928 u16 16),Z2179,Z2179⟩,⟨Z3317,(R Z7649 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z227 65),(R Z4862 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z5768 u96 96),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2329,(R Z7081 u64 64),Z2329,Z2329⟩,Z3559⟩,⟨⟨Z385,Z5035,Z385,Z385⟩,⟨Z1847,(R Z6274 u16 16),Z1847,Z1847⟩,⟨(R u113 Z2550 113),(R (R Z7310 u16 16) u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3854⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5198 u84 84) u96 96),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1994,Z6758,Z1994,Z1994⟩,⟨(R u56 Z2843 56),Z7423,(R u56 Z2843 56),(R u56 Z2843 56)⟩,(R Z4214 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4743,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1001,(R (R Z5464 u86 86) u96 96),Z1001,Z1001⟩,⟨(R u43 Z2225 43),Z6959,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3372,(R Z7693 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z269,(R (R Z4906 u78 78) u86 86),Z269,Z269⟩,⟨(R (R u91 Z1408 91) u95 95),Z5822,(R (R u91 Z1408 91) u95 95),(R (R u91 Z1408 91) u95 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7187 u16 16) u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3632⟩,⟨⟨Z403,(R Z5072 u78 78),Z403,Z403⟩,⟨Z1876,Z6332,Z1876,Z1876⟩,⟨(R u113 Z2603 113),(R Z7336 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3886⟩,⟨⟨Z617,(R Z5238 u90 90),Z617,Z617⟩,⟨Z2046,Z6794,Z2046,Z2046⟩,⟨(R Z2942 u125 125),Z7470,(R Z2942 u125 125),(R Z2942 u125 125)⟩,(R (R Z4256 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4769 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1105,(R Z5493 u86 86),Z1105,Z1105⟩,⟨(R u43 Z2244 43),(R Z6981 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3439,(R (R Z7768 u28 28) u64 64),Z3439,Z3439⟩⟩,⟨⟨(R u87 Z329 87),Z4932,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6028 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2483,Z7234,Z2483,Z2483⟩,Z3688⟩,⟨⟨Z472,(R (R Z5097 u78 78) u86 86),Z472,Z472⟩,⟨(R u109 Z1925 109),Z6442,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7358 u16 16) u28 28),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z4088⟩,⟨⟨(R Z746 u16 16),Z5284,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2062,Z6835,Z2062,Z2062⟩,⟨(R u107 Z3042 107),Z7517,(R u107 Z3042 107),(R u107 Z3042 107)⟩,(R Z4433 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4588 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5344 u84 84) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z2098 u120 120),(R Z6907 u28 28),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R Z3232 u64 64),Z7628,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z185,(R Z4808 u86 86),Z185,Z185⟩,⟨(R u56 Z1216 56),(R Z5638 u90 90),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u45 Z2309 45),(R Z7035 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3503⟩,⟨⟨Z365,(R Z5013 u96 96),Z365,Z365⟩,⟨Z1784,(R Z6232 u64 64),Z1784,Z1784⟩,⟨(R u113 Z2521 113),(R Z7294 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3774⟩,⟨⟨(R u107 Z542 107),(R Z5165 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1979,(R Z6710 u64 64),Z1979,Z1979⟩,⟨(R u56 Z2790 56),Z7399,(R u56 Z2790 56),(R u56 Z2790 56)⟩,(R Z4162 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4676,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z957 u23 23) u27 27),(R Z5396 u84 84),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z2202,Z6933,Z2202,Z2202⟩,⟨Z3325,Z7669,Z3325,Z3325⟩⟩,⟨⟨Z244,Z4870,Z244,Z244⟩,⟨Z1317,(R Z5782 u96 96),Z1317,Z1317⟩,⟨(R u45 Z2334 45),(R (R Z7136 u28 28) u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3569⟩,⟨⟨Z390,Z5042,Z390,Z390⟩,⟨Z1856,(R Z6286 u16 16),Z1856,Z1856⟩,⟨(R u113 Z2554 113),(R Z7321 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3861⟩,⟨⟨Z592,(R Z5202 u84 84),Z592,Z592⟩,⟨Z2018,(R Z6766 u16 16),Z2018,Z2018⟩,⟨(R u56 Z2850 56),Z7429,(R u56 Z2850 56),(R u56 Z2850 56)⟩,Z4222⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4750,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1011 u28 28),(R (R Z5468 u86 86) u96 96),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u107 Z2230 107),Z6965,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3390,(R Z7722 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z286,(R Z4913 u78 78),Z286,Z286⟩,⟨(R (R (R (R Z1465 u84 84) u90 90) u96 96) u124 124),Z5838,(R (R (R (R Z1465 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1465 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7198,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3654⟩,⟨⟨(R u1 Z414 1),(R (R Z5079 u78 78) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1882,Z6344,Z1882,Z1882⟩,⟨(R u113 Z2614 113),(R Z7340 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3984⟩,⟨⟨(R u109 Z657 109),(R Z5242 u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z2050,Z6806,Z2050,Z2050⟩,⟨(R u60 Z2961 60),(R Z7478 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩,(R Z4279 u84 84)⟩⟩,⟨⟨⟨Z151,Z4776,Z151,Z151⟩,⟨Z1114,(R (R Z5608 u90 90) u96 96),Z1114,Z1114⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6994 u28 28),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3455,(R Z7826 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z333,(R (R Z4942 u84 84) u96 96),Z333,Z333⟩,⟨Z1731,Z6050,Z1731,Z1731⟩,⟨(R u49 Z2499 49),Z7244,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3710⟩,⟨⟨Z478,(R (R Z5119 u78 78) u90 90),Z478,Z478⟩,⟨Z1939,Z6466,Z1939,Z1939⟩,⟨Z2681,(R (R Z7372 u16 16) u95 95),Z2681,Z2681⟩,Z4118⟩,⟨⟨Z772,Z5292,Z772,Z772⟩,⟨(R u56 Z2066 56),(R (R Z6862 u64 64) u95 95),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z7568 u28 28),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,(R Z4449 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4628,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5373 u84 84) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6917 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3237,Z7636,Z3237,Z3237⟩⟩,⟨⟨(R Z192 u84 84),(R Z4830 u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u56 Z1220 56),(R Z5754 u96 96),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u109 Z2314 109),(R Z7055 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3519⟩,⟨⟨(R Z374 u16 16),(R Z5020 u96 96),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u107 Z1819 107),(R Z6242 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2525 49),(R Z7300 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3823⟩,⟨⟨(R u107 Z551 107),(R Z5172 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1986,Z6719,Z1986,Z1986⟩,⟨(R u87 Z2828 87),Z7411,(R u87 Z2828 87),(R u87 Z2828 87)⟩,(R Z4170 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4708,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 (R u87 Z979 87) 91),(R Z5403 u84 84),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨(R u43 Z2211 43),Z6940,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3335,(R Z7677 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z256,Z4882,Z256,Z256⟩,⟨(R (R Z1330 u28 28) u30 30),Z5795,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u109 Z2357 109),(R Z7175 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3613⟩,⟨⟨Z394,(R (R Z5058 u78 78) u86 86),Z394,Z394⟩,⟨Z1862,Z6298,Z1862,Z1862⟩,⟨(R u113 Z2558 113),(R Z7327 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3866⟩,⟨⟨Z605,(R (R Z5212 u86 86) u96 96),Z605,Z605⟩,⟨Z2025,(R Z6774 u16 16),Z2025,Z2025⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7434 u28 28),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,Z4232⟩⟩,⟨⟨⟨Z87,(R (R Z4758 u78 78) u96 96),Z87,Z87⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z5475 u86 86),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u107 Z2235 107),(R Z6970 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3397,(R (R (R Z7747 u28 28) u64 64) u95 95),Z3397,Z3397⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4920 u78 78),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R (R (R u93 Z1518 93) u95 95) u125 125),Z5954,(R (R (R u93 Z1518 93) u95 95) u125 125),(R (R (R u93 Z1518 93) u95 95) u125 125)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7215,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3675⟩,⟨⟨Z455,(R (R Z5083 u78 78) u84 84),Z455,Z455⟩,⟨Z1887,(R Z6400 u64 64),Z1887,Z1887⟩,⟨Z2628,(R Z7348 u16 16),Z2628,Z2628⟩,(R Z4012 u96 96)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5270 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z2054,Z6818,Z2054,Z2054⟩,⟨(R u126 Z2989 126),(R Z7488 u64 64),(R u126 Z2989 126),(R u126 Z2989 126)⟩,(R Z4312 u84 84)⟩⟩,⟨⟨⟨Z160,Z4783,Z160,Z160⟩,⟨(R u87 Z1180 87),(R (R Z5612 u90 90) u96 96),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6998 u28 28),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3462,(R Z7836 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4956 u86 86) u96 96),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1756,Z6082,Z1756,Z1756⟩,⟨(R u113 Z2508 113),(R (R Z7256 u28 28) u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3719⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z5126 u78 78) u90 90),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1962,(R Z6492 u64 64),Z1962,Z1962⟩,⟨(R u113 Z2713 113),(R Z7377 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4126 u78 78) u84 84)⟩,⟨⟨(R Z776 u95 95),Z5302,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z2071,Z6871,Z2071,Z2071⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),Z7576,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,(R Z4468 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4647,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z905,(R (R Z5377 u84 84) u96 96),Z905,Z905⟩,⟨Z2175,(R Z6921 u16 16),Z2175,Z2175⟩,⟨(R Z3262 u95 95),(R Z7642 u64 64),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4837 u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1275 u27 27) u29 29),(R Z5761 u96 96),(R (R Z1275 u27 27) u29 29),(R (R Z1275 u27 27) u29 29)⟩,⟨(R u109 Z2322 109),(R Z7062 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3525⟩,⟨⟨Z380,Z5024,Z380,Z380⟩,⟨Z1833,(R Z6250 u16 16),Z1833,Z1833⟩,⟨(R u49 Z2530 49),(R Z7304 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3830⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z5182 u78 78),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1990,(R Z6730 u64 64),Z1990,Z1990⟩,⟨(R u87 Z2832 87),Z7417,(R u87 Z2832 87),(R u87 Z2832 87)⟩,(R Z4191 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4736 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,(R (R Z5434 u86 86) u90 90),Z993,Z993⟩,⟨(R u43 Z2221 43),Z6946,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3352,Z7683,Z3352,Z3352⟩⟩,⟨⟨Z263,Z4889,Z263,Z263⟩,⟨(R u91 Z1390 91),Z5806,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7182 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3617⟩,⟨⟨Z399,(R Z5065 u78 78),Z399,Z399⟩,⟨Z1867,Z6306,Z1867,Z1867⟩,⟨(R u49 Z2579 49),(R (R Z7331 u16 16) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3881⟩,⟨⟨Z612,(R Z5216 u86 86),Z612,Z612⟩,⟨Z2038,(R Z6783 u28 28),Z2038,Z2038⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7449 u28 28),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩,Z4250⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4762 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1098,(R Z5482 u86 86),Z1098,Z1098⟩,⟨(R u107 Z2240 107),Z6976,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3433,(R (R Z7762 u28 28) u64 64),Z3433,Z3433⟩⟩,⟨⟨Z309,(R Z4927 u96 96),Z309,Z309⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5978,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2478,Z7227,Z2478,Z2478⟩,Z3682⟩,⟨⟨Z465,(R (R Z5093 u78 78) u86 86),Z465,Z465⟩,⟨(R u45 Z1892 45),Z6422,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R (R Z7354 u16 16) u28 28) u95 95),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩,Z4048⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5277,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z2058,Z6825,Z2058,Z2058⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7501,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩,(R (R Z4332 u86 86) u96 96)⟩⟩,⟨⟨⟨Z164,(R Z4793 u84 84),Z164,Z164⟩,⟨(R u87 Z1187 87),(R Z5619 u90 90),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u107 Z2273 107),Z7018,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3467,(R Z7845 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z344,(R Z4961 u86 86),Z344,Z344⟩,⟨Z1771,(R Z6170 u16 16),Z1771,Z1771⟩,⟨(R u113 Z2512 113),Z7281,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3759⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5151 u78 78) u96 96),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1967,(R Z6554 u28 28),Z1967,Z1967⟩,⟨(R Z2731 u125 125),(R Z7388 u16 16),(R Z2731 u125 125),(R Z2731 u125 125)⟩,(R (R Z4138 u78 78) u90 90)⟩,⟨⟨Z821,(R (R Z5318 u84 84) u86 86),Z821,Z821⟩,⟨Z2080,(R Z6880 u64 64),Z2080,Z2080⟩,⟨(R u126 (R u94 Z3197 94) 126),(R Z7590 u28 28),(R u126 (R u94 Z3197 94) 126),(R u126 (R u94 Z3197 94) 126)⟩,(R Z4562 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4570 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5326 u84 84) u86 86),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2090,Z6902,Z2090,Z2090⟩,⟨(R u126 (R u94 Z3204 94) 126),Z7619,(R u126 (R u94 Z3204 94) 126),(R u126 (R u94 Z3204 94) 126)⟩⟩,⟨⟨Z178,(R Z4804 u86 86),Z178,Z178⟩,⟨Z1212,(R Z5631 u90 90),Z1212,Z1212⟩,⟨(R u45 Z2300 45),Z7031,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3498⟩,⟨⟨Z354,(R Z4986 u90 90),Z354,Z354⟩,⟨Z1780,(R Z6194 u28 28),Z1780,Z1780⟩,⟨(R u113 Z2518 113),(R Z7291 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3764⟩,⟨⟨(R u43 Z521 43),(R Z5159 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1973,(R Z6688 u64 64),Z1973,Z1973⟩,⟨(R u126 Z2777 126),(R (R Z7394 u16 16) u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩,(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4673,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z931 u84 84) u86 86) u90 90),(R Z5389 u84 84),(R (R (R Z931 u84 84) u86 86) u90 90),(R (R (R Z931 u84 84) u86 86) u90 90)⟩,⟨Z2196,(R Z6929 u16 16),Z2196,Z2196⟩,⟨Z3318,(R Z7650 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z233 65),(R Z4863 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5769 u96 96),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u45 Z2330 45),(R Z7097 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3560⟩,⟨⟨Z386,Z5036,Z386,Z386⟩,⟨Z1849,(R Z6276 u16 16),Z1849,Z1849⟩,⟨(R u113 Z2551 113),(R Z7315 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3858⟩,⟨⟨(R Z589 u28 28),(R Z5199 u84 84),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1995,Z6760,Z1995,Z1995⟩,⟨(R u56 Z2844 56),(R Z7424 u28 28),(R u56 Z2844 56),(R u56 Z2844 56)⟩,(R Z4216 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4744,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1002,(R (R Z5465 u86 86) u96 96),Z1002,Z1002⟩,⟨(R u107 Z2226 107),Z6960,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3375,(R Z7695 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z270,(R (R Z4908 u78 78) u90 90),Z270,Z270⟩,⟨(R (R u91 Z1409 91) u95 95),Z5823,(R (R u91 Z1409 91) u95 95),(R (R u91 Z1409 91) u95 95)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7189,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3633⟩,⟨⟨Z404,(R (R (R Z5073 u78 78) u84 84) u86 86),Z404,Z404⟩,⟨Z1877,Z6334,Z1877,Z1877⟩,⟨(R u113 Z2604 113),(R Z7337 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z3978 u78 78)⟩,⟨⟨Z618,(R Z5239 u90 90),Z618,Z618⟩,⟨Z2047,Z6795,Z2047,Z2047⟩,⟨Z2946,(R Z7473 u64 64),Z2946,Z2946⟩,(R (R Z4264 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4771 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1107,(R Z5494 u86 86),Z1107,Z1107⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6982 u28 28),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3451,(R Z7804 u95 95),Z3451,Z3451⟩⟩,⟨⟨Z330,Z4936,Z330,Z330⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6034,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2484,Z7236,Z2484,Z2484⟩,Z3696⟩,⟨⟨Z475,(R (R Z5101 u78 78) u86 86),Z475,Z475⟩,⟨(R u109 Z1930 109),(R Z6446 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7360 u16 16) u28 28),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z4096⟩,⟨⟨(R Z747 u16 16),Z5285,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u56 Z2063 56),(R Z6842 u28 28),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z7527 u28 28),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩,(R Z4435 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4592,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5346 u84 84) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z2099 u120 120),Z6911,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z3234 u64 64),(R Z7629 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4812 u86 86),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u56 Z1217 56),(R Z5642 u90 90),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u45 Z2310 45),(R Z7036 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3505⟩,⟨⟨Z366,(R Z5014 u96 96),Z366,Z366⟩,⟨(R u43 Z1789 43),(R Z6234 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,(R Z7295 u16 16),Z2522,Z2522⟩,Z3810⟩,⟨⟨(R u107 Z545 107),(R Z5166 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1981,(R Z6712 u64 64),Z1981,Z1981⟩,⟨(R u56 Z2793 56),Z7405,(R u56 Z2793 56),(R u56 Z2793 56)⟩,(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4690,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z958 u23 23) u27 27),(R Z5397 u84 84),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z2203,Z6934,Z2203,Z2203⟩,⟨Z3326,Z7671,Z3326,Z3326⟩⟩,⟨⟨Z247,Z4871,Z247,Z247⟩,⟨Z1327,Z5789,Z1327,Z1327⟩,⟨(R u45 Z2336 45),Z7158,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3570⟩,⟨⟨Z391,Z5046,Z391,Z391⟩,⟨Z1858,(R Z6288 u16 16),Z1858,Z1858⟩,⟨(R u113 Z2555 113),(R (R Z7322 u16 16) u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3862⟩,⟨⟨Z599,(R Z5203 u84 84),Z599,Z599⟩,⟨Z2020,(R Z6767 u16 16),Z2020,Z2020⟩,⟨(R u56 Z2852 56),Z7430,(R u56 Z2852 56),(R u56 Z2852 56)⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4751 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1063 u23 23) u29 29),(R (R Z5472 u86 86) u96 96),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨(R u107 Z2232 107),Z6966,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3392,Z7728,Z3392,Z3392⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4914 u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u94 (R u93 Z1497 93) 94),Z5842,(R u94 (R u93 Z1497 93) 94),(R u94 (R u93 Z1497 93) 94)⟩,⟨Z2435,(R Z7201 u64 64),Z2435,Z2435⟩,Z3656⟩,⟨⟨(R u65 Z434 65),(R (R Z5080 u78 78) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1884,(R Z6346 u64 64),Z1884,Z1884⟩,⟨(R u113 Z2616 113),(R Z7341 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z3988 u84 84)⟩,⟨⟨(R u109 Z659 109),(R Z5246 u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z2051,(R Z6808 u28 28),Z2051,Z2051⟩,⟨(R u60 Z2962 60),(R Z7482 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R Z4280 u84 84)⟩⟩,⟨⟨⟨Z157,Z4777,Z157,Z157⟩,⟨(R u87 Z1175 87),(R (R Z5609 u90 90) u96 96),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u43 Z2249 43),(R Z6995 u28 28),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3456,Z7828,Z3456,Z3456⟩⟩,⟨⟨(R u87 Z334 87),(R Z4943 u84 84),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1742,Z6058,Z1742,Z1742⟩,⟨(R u49 Z2505 49),(R Z7247 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3712⟩,⟨⟨Z484,(R (R Z5120 u78 78) u90 90),Z484,Z484⟩,⟨Z1943,Z6478,Z1943,Z1943⟩,⟨(R u49 Z2688 49),(R (R Z7373 u16 16) u95 95),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4120⟩,⟨⟨(R Z773 u95 95),Z5293,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z2067,Z6863,Z2067,Z2067⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),Z7571,(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,(R Z4451 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,(R (R Z5374 u84 84) u96 96),Z883,Z883⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6918 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3258 u125 125),Z7638,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4831 u90 90),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u56 Z1221 56),(R Z5755 u96 96),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 Z2315 109),(R Z7056 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3521⟩,⟨⟨(R Z377 u16 16),Z5021,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u107 Z1827 107),(R Z6244 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2527 49),(R Z7301 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3826⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z5173 u78 78),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1987,(R Z6721 u28 28),Z1987,Z1987⟩,⟨(R u87 Z2829 87),Z7412,(R u87 Z2829 87),(R u87 Z2829 87)⟩,(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4733 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z5407 u84 84),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨(R u43 Z2212 43),Z6942,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3337,Z7678,Z3337,Z3337⟩⟩,⟨⟨Z258,Z4883,Z258,Z258⟩,⟨(R (R Z1333 u28 28) u30 30),Z5797,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7176 u16 16),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3614⟩,⟨⟨Z395,(R (R Z5060 u78 78) u90 90),Z395,Z395⟩,⟨Z1863,Z6300,Z1863,Z1863⟩,⟨Z2574,(R Z7328 u16 16),Z2574,Z2574⟩,Z3868⟩,⟨⟨Z608,(R Z5213 u86 86),Z608,Z608⟩,⟨Z2026,(R Z6775 u16 16),Z2026,Z2026⟩,⟨(R (R u56 Z2862 56) u64 64),Z7440,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩,Z4234⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4759 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z5476 u86 86),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u107 Z2237 107),Z6971,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3399,(R Z7750 u28 28),Z3399,Z3399⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4921 u84 84),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1582,Z5956,Z1582,Z1582⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7217 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3677⟩,⟨⟨Z459,(R (R Z5087 u78 78) u84 84),Z459,Z459⟩,⟨Z1888,Z6402,Z1888,Z1888⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7349 u16 16),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩,Z4016⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5271 u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u56 Z2055 56),(R Z6819 u28 28),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7489,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩,(R (R Z4320 u86 86) u90 90)⟩⟩,⟨⟨⟨Z161,(R (R Z4784 u84 84) u86 86),Z161,Z161⟩,⟨(R u87 Z1181 87),(R (R Z5616 u90 90) u96 96),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u107 Z2269 107),(R Z6999 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3463,(R Z7839 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z341,(R Z4957 u86 86),Z341,Z341⟩,⟨Z1768,Z6094,Z1768,Z1768⟩,⟨(R u113 Z2509 113),Z7274,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3722⟩,⟨⟨(R Z507 u78 78),(R (R Z5148 u78 78) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1964,(R Z6496 u28 28),Z1964,Z1964⟩,⟨(R u113 Z2714 113),(R Z7379 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R Z4128 u78 78) u84 84)⟩,⟨⟨Z808,Z5306,Z808,Z808⟩,⟨Z2076,Z6872,Z2076,Z2076⟩,⟨(R u45 Z3117 45),(R Z7577 u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩,(R Z4556 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4648,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z906,(R (R Z5381 u84 84) u96 96),Z906,Z906⟩,⟨Z2176,(R (R Z6922 u16 16) u28 28),Z2176,Z2176⟩,⟨(R (R Z3263 u95 95) u125 125),(R Z7646 u28 28),(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4859 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1276 u27 27) u29 29),(R Z5762 u96 96),(R (R Z1276 u27 27) u29 29),(R (R Z1276 u27 27) u29 29)⟩,⟨(R u109 Z2324 109),(R Z7063 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3553⟩,⟨⟨Z381,Z5028,Z381,Z381⟩,⟨Z1837,(R (R Z6254 u16 16) u28 28),Z1837,Z1837⟩,⟨(R u49 Z2531 49),(R Z7305 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3831⟩,⟨⟨Z565,(R Z5186 u78 78),Z565,Z565⟩,⟨Z1991,Z6742,Z1991,Z1991⟩,⟨(R u87 Z2833 87),Z7419,(R u87 Z2833 87),(R u87 Z2833 87)⟩,(R Z4196 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4738 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z995,(R (R Z5436 u86 86) u90 90),Z995,Z995⟩,⟨(R u43 Z2222 43),Z6947,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3353,(R Z7684 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z264,Z4893,Z264,Z264⟩,⟨(R u91 Z1394 91),Z5810,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7183 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3618⟩,⟨⟨Z400,(R Z5066 u78 78),Z400,Z400⟩,⟨Z1869,Z6308,Z1869,Z1869⟩,⟨(R u49 Z2588 49),(R Z7332 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3883⟩,⟨⟨Z613,(R Z5217 u86 86),Z613,Z613⟩,⟨Z2041,Z6787,Z2041,Z2041⟩,⟨(R u49 Z2902 49),(R Z7451 u28 28),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4251⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4763 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1099,(R Z5483 u86 86),Z1099,Z1099⟩,⟨(R u107 Z2241 107),Z6977,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3434,(R Z7763 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z315,Z4928,Z315,Z315⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6006,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2480,(R Z7228 u28 28),Z2480,Z2480⟩,Z3683⟩,⟨⟨Z466,(R (R Z5094 u78 78) u86 86),Z466,Z466⟩,⟨(R u45 Z1905 45),Z6426,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u60 Z2648 60),(R (R Z7355 u16 16) u28 28),(R u60 Z2648 60),(R u60 Z2648 60)⟩,(R Z4052 u78 78)⟩,⟨⟨(R Z696 u30 30),Z5278,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u56 Z2059 56),Z6827,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7507,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩,(R Z4348 u86 86)⟩⟩,⟨⟨⟨Z165,(R Z4794 u84 84),Z165,Z165⟩,⟨(R u87 Z1190 87),(R Z5620 u90 90),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2275 107),Z7023,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3488,(R Z7847 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u87 Z345 87),(R Z4965 u86 86),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1772,Z6174,Z1772,Z1772⟩,⟨(R u113 Z2513 113),(R Z7282 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3760⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z5152 u78 78) u96 96),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1968,(R Z6556 u28 28),Z1968,Z1968⟩,⟨Z2734,(R Z7389 u16 16),Z2734,Z2734⟩,(R (R Z4139 u78 78) u90 90)⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R (R Z5319 u84 84) u86 86),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z2082,(R Z6883 u64 64),Z2082,Z2082⟩,⟨(R u126 (R u94 Z3199 94) 126),(R Z7592 u28 28),(R u126 (R u94 Z3199 94) 126),(R u126 (R u94 Z3199 94) 126)⟩,(R Z4564 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26046 ok26046)
