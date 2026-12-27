import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s38459 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 130857453863016) (lf 57349)) (node (lf 10478164998020038557708) (lf 102264245534736) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 3691421721) (lf 7600959380553625829434) (lf 3691421721) (lf 3691421721)) (node (lf 9003002018649834406036) (lf 90169080578056) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 79791760605869319544422404) (lf 3277117) (lf 7674638261661448142890) (lf 79791760605869319544422404)) (node (lf 3288670245) (lf 7600923333064909127704) (lf 3288670245) (lf 3288670245)) (node (lf 106115691405495) (lf 14161117196) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056347) (lf 93467883945996) (lf 2056347) (lf 2056347))) (node (node (lf 1140973575) (lf 3424633) (lf 8707800059272789360708) (lf 1140973575)) (node (lf 95119232770189) (lf 927853678659469340) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311039013061) (lf 14161428530) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443547845) (lf 104463134605326) (lf 16443547845) (lf 16443547845))) (node (node (lf 46731190509573) (lf 12483584058) (lf 46731190509573) (lf 46731190509573)) (node (lf 92487031301390908245950482) (lf 113260972589096) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405666967695) (lf 1071979318672736304) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449976913) (lf 93469494558756) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 1597587) (lf 3490065) (lf 7674611236765148987428) (lf 1597587)) (node (lf 352291) (lf 123154966773776) (lf 352291) (lf 352291)) (node (lf 1531963) (lf 112163071557696) (lf 1531963) (lf 1531963)) (node (lf 2023635) (lf 738665109706276872) (lf 2023635) (lf 2023635))) (node (node (lf 110512261243017) (lf 3375433) (lf 8707718980185845383210) (lf 110512261243017)) (node (lf 97318121808009) (lf 954849988058529820) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953567408) (lf 1044951121422778380) (lf 12953567408) (lf 12953567408)) (node (lf 778319) (lf 8560027917512914272268) (lf 778319) (lf 778319))) (node (node (lf 927828394321764486) (lf 878307490654584856) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4228259879) (lf 6641602572536254922782) (lf 4228259879) (lf 4228259879)) (node (lf 7181279307) (lf 950350791846445092) (lf 7181279307) (lf 7181279307)) (node (lf 15503777959) (lf 765690006005432334) (lf 15503777959) (lf 15503777959))) (node (node (lf 954862087049461892) (lf 13691543628) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094074931) (lf 112161729380396) (lf 4094074931) (lf 4094074931)) (node (lf 6510223439) (lf 130856044576828) (lf 6510223439) (lf 6510223439)) (node (lf 16577896691) (lf 114360350015526) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221568645) (lf 3490079) (lf 936838887815741476) (lf 13221568645)) (node (lf 99517145063557) (lf 6715326495137909162008) (lf 99517145063557) (lf 99517145063557)) (node (lf 105015911211163) (lf 116562057658446) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288921) (lf 8560054936911655288840) (lf 6510288921) (lf 6510288921))) (node (node (lf 13624270987) (lf 3539285) (lf 1098975073886765104) (lf 13624270987)) (node (lf 837764100167843978) (lf 954857684640038940) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 117111747289221) (lf 1004399483456716814) (lf 117111747289221) (lf 117111747289221)) (node (lf 106994141370981130044981282) (lf 9002776796880513089548) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10035389090457605750792) (lf 113262784528412) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11142328850567661928462) (lf 7822284265248361283614) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 59928551661581) (lf 950356289538883622) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 8781587005880947834894) (lf 7315742763) (lf 7315742763))) (node (node (lf 12282224791) (lf 774698303697944592) (lf 12282224791) (lf 12282224791)) (node (lf 33538661720085) (lf 8265006135112823734324) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085573321) (lf 1062965524495695952) (lf 123709085573321) (lf 123709085573321)) (node (lf 134705544077493) (lf 104465416306736) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11208302727) (lf 3457325) (lf 7010528451209908797478) (lf 11208302727)) (node (lf 819747502366670982) (lf 6862999526919656341528) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 33538661785629) (lf 1004399483054063624) (lf 33538661785629) (lf 33538661785629)) (node (lf 1007643) (lf 6051171644292049518604) (lf 1007643) (lf 1007643))) (node (node (lf 81000834017453136398098436) (lf 3342691) (lf 8781505960878864318514) (lf 81000834017453136398098436)) (node (lf 33538393350181) (lf 1008906378532012060) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486430125394151096454) (lf 122605479100436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 7674701295563557027852) (lf 1876069) (lf 1876069))) (node (node (lf 936845489248239752) (lf 11543273516) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4362477609) (lf 7084369471799921393704) (lf 4362477609) (lf 4362477609)) (node (lf 130306960629957) (lf 1004407181917274154) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726061) (lf 6493992585651732906004) (lf 15906726061) (lf 15906726061))) (node (node (lf 2080612379) (lf 7527028265980833103888) (lf 2080612379) (lf 2080612379)) (node (lf 4228309043) (lf 8264979114614571089974) (lf 4228309043) (lf 4228309043)) (node (lf 1728707) (lf 6272523563778688778248) (lf 1728707) (lf 1728707)) (node (lf 16846315707) (lf 15838576700) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 134156391448686) (lf 1138821)) (node (lf 10551960982613777399822) (lf 8265006115321614434320) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 532535) (lf 8265060181606887161914) (lf 532535) (lf 532535)) (node (lf 729111) (lf 97865662087176) (lf 729111) (lf 729111))) (node (node (lf 92918464454791) (lf 3408193) (lf 801734196187250730) (lf 92918464454791)) (node (lf 7046766629) (lf 109961363914776) (lf 7046766629) (lf 7046766629)) (node (lf 864796144299327646) (lf 950350790235832332) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510321741) (lf 104463000387596) (lf 6510321741) (lf 6510321741))) (node (node (lf 2080497675) (lf 3219847) (lf 8781713142954398154832) (lf 2080497675)) (node (lf 130304007577765) (lf 954876376337989660) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595131529) (lf 14966833214) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892455) (lf 130851414065166) (lf 1892455) (lf 1892455))) (node (node (lf 83418980840616371454885892) (lf 918841539252813888) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 133602945179827) (lf 8264952087519248678956) (lf 133602945179827) (lf 133602945179827)) (node (lf 8191291231262545068174) (lf 950373882530496562) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449747505) (lf 104464611000356) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 1409359877) (lf 3178773) (lf 792723698397610020) (lf 1409359877)) (node (lf 1400995) (lf 810731499300290584) (lf 1400995) (lf 1400995)) (node (lf 33539064487979) (lf 116561118134336) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826967) (lf 8707601867903835865096) (lf 1826967) (lf 1826967))) (node (node (lf 7379454317793297612932) (lf 3293515) (lf 8707908131370195288106) (lf 7379454317793297612932)) (node (lf 792726454291169416) (lf 819747494782369820) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1630403) (lf 1071972719187050508) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 747674507984289804) (lf 1826975) (lf 1826975))) (node (node (lf 26939175854093) (lf 10200834072) (lf 26939175854093) (lf 26939175854093)) (node (lf 7449485327) (lf 94568603549726) (lf 7449485327) (lf 7449485327)) (node (lf 15772262603) (lf 116009483075620) (lf 15772262603) (lf 15772262603)) (node (lf 860201) (lf 8781415869095107444750) (lf 860201) (lf 860201))) (node (node (lf 1677910023) (lf 14228414548) (lf 1677910023) (lf 1677910023)) (node (lf 33538661834789) (lf 123156845821996) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448841) (lf 950373883335802942) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 96768432144426) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 1098968476816998436) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 6641584554839210524696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1126004372998078634) (lf 950336496316022792) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272277) (lf 8707655911099364409352) (lf 15101272277) (lf 15101272277))) (node (node (lf 1155085) (lf 3391835) (lf 8560226095687728234544) (lf 1155085)) (node (lf 1053944578863022218) (lf 837768490630152220) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8412670170696942895236) (lf 1004407180038225934) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 8560081960708442816524) (lf 1876163) (lf 1876163))) (node (node (lf 114908697059469) (lf 878307491057238046) (lf 114908697059469) (lf 114908697059469)) (node (lf 3288702993) (lf 112160789856286) (lf 3288702993) (lf 3288702993)) (node (lf 100344827939109294114947084) (lf 1004407181648838694) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 90169885884436) (lf 15906726091) (lf 15906726091))) (node (node (lf 1677910025) (lf 918813493921284112) (lf 1677910025) (lf 1677910025)) (node (lf 93091568025196665124454420) (lf 8265042163909842763828) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 114912724066449) (lf 1098994321514725456) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577880247) (lf 130853695766576) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13355835527) (lf 3162419) (lf 8707655927592038826022) (lf 13355835527)) (node (lf 1035927981061849222) (lf 98966247473176) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11658630518499183001628) (lf 950367282642059272) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1810635) (lf 639588116927201292) (lf 1810635) (lf 1810635))) (node (node (lf 95117487743109) (lf 3285391) (lf 936856480001851452) (lf 95117487743109)) (node (lf 59927477755949) (lf 954865381221548060) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535120437257) (lf 1044951121959649300) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 8707745985290935238668) (lf 7315693637) (lf 7315693637))) (node (node (lf 10134659219) (lf 12080930868) (lf 10134659219) (lf 10134659219)) (node (lf 97318390276241) (lf 100066832859176) (lf 97318390276241) (lf 97318390276241)) (node (lf 8117504253868195217548) (lf 1071979318270083114) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1067481769849749676) (lf 6494019607249497178132) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671579275) (lf 7600833256674315042832) (lf 10671579275) (lf 10671579275)) (node (lf 93696104730988573316399126) (lf 109963377180726) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48933972254741) (lf 7674476113383164837896) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846332141) (lf 127556100358206) (lf 16846332141) (lf 16846332141))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 7010510435711887654948) (lf 1138823)) (node (lf 105014032031887) (lf 8265042144118633463824) (lf 105014032031887) (lf 105014032031887)) (node (lf 532533) (lf 116560715481146) (lf 532533) (lf 532533)) (node (lf 974871) (lf 114358336749576) (lf 974871) (lf 974871))) (node (node (lf 110512261111943) (lf 3522881) (lf 936842186350624810) (lf 110512261111943)) (node (lf 57727649128457) (lf 116558433779736) (lf 57727649128457) (lf 57727649128457)) (node (lf 105565935550622) (lf 1004399483322499084) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241755165) (lf 129751768203276) (lf 6241755165) (lf 6241755165))) (node (node (lf 87420906365063) (lf 107212047613968) (lf 87420906365063) (lf 87420906365063)) (node (lf 1062946280693907620) (lf 14227767324) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8560262142083443769540) (lf 15570108499) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 8560027918612425900046) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136283283) (lf 13087801408) (lf 117110136283283) (lf 117110136283283)) (node (lf 102816619585683) (lf 100067101294636) (lf 102816619585683) (lf 102816619585683)) (node (lf 1712209) (lf 122608297689148) (lf 1712209) (lf 1712209)) (node (lf 7047094321) (lf 129753378816036) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 2483134469) (lf 3391773) (lf 8707655926492527198244) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 900803493189877784) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 94902964506261946789871642) (lf 112163608428616) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9076798002143725928598) (lf 747672308961034248) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 2885787659) (lf 3359055) (lf 9003074050948594499626) (lf 2885787659)) (node (lf 1044931881915957384) (lf 918826688060915740) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 97926681079912863791333380) (lf 14161133582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348696) (lf 6494019602851450667020) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 44533509398543) (lf 107212987154460) (lf 44533509398543) (lf 44533509398543)) (node (lf 4228210703) (lf 8264952079822667284510) (lf 4228210703) (lf 4228210703)) (node (lf 15772246155) (lf 950373881590972452) (lf 15772246155) (lf 15772246155)) (node (lf 128108474212521) (lf 8560081961807954444302) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3691241495) (lf 684626310076760080) (lf 3691241495) (lf 3691241495)) (node (lf 64324987412517) (lf 7084387492795500675124) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448785) (lf 1071979319612260414) (lf 5436448785) (lf 5436448785)) (node (lf 7852433461) (lf 107763548586026) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1105927) (lf 3162407) (lf 9002866882067200196644) (lf 1105927)) (node (lf 8412526040113556504708) (lf 7822176175558769311768) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738222026797) (lf 950340894362599432) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272217) (lf 1044909887320457224) (lf 15101272217) (lf 15101272217))) (node (node (lf 42333143965709) (lf 3408225) (lf 8781695110963702595632) (lf 42333143965709)) (node (lf 26941055131661) (lf 954862082686615580) (lf 26941055131661) (lf 26941055131661)) (node (lf 6912811079) (lf 1071972719321268238) (lf 6912811079) (lf 6912811079)) (node (lf 1892547) (lf 855760899175579660) (lf 1892547) (lf 1892547))) (node (node (lf 97316510998665) (lf 10603749406) (lf 97316510998665) (lf 97316510998665)) (node (lf 401449) (lf 94569274638376) (lf 401449) (lf 401449)) (node (lf 130305886871749) (lf 1044951123167608870) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 9932603412) (lf 16040943787) (lf 16040943787))) (node (node (lf 119307280490633) (lf 6198817656675055681552) (lf 119307280490633) (lf 119307280490633)) (node (lf 134702322458773) (lf 8265069185507607035956) (lf 134702322458773) (lf 134702322458773)) (node (lf 941365585509941392) (lf 1071984269629177960) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958569) (lf 114361155321906) (lf 958569) (lf 958569)))) (node (node (node (lf 1122313) (lf 3522869) (lf 8560226090190170095654) (lf 1122313)) (node (lf 22542605918217) (lf 7527091320773662916632) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356244511) (lf 1044957718224109576) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827019) (lf 8781289767206029213708) (lf 1827019) (lf 1827019))) (node (node (lf 774698310208405636) (lf 3457393) (lf 1044949469739221052) (lf 774698310208405636)) (node (lf 59926403915789) (lf 927847081589604380) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135164195684672269221896) (lf 14161313828) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6778560549) (lf 8707908114877520871436) (lf 6778560549) (lf 6778560549))) (node (node (lf 12013756563) (lf 954870335600754742) (lf 12013756563) (lf 12013756563)) (node (lf 97318323159184) (lf 7527136365566029725736) (lf 97318323159184) (lf 97318323159184)) (node (lf 8707854109071898083468) (lf 950367285326413872) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909391) (lf 9002812830075578630164) (lf 909391) (lf 909391))) (node (node (lf 837756402512576650) (lf 7527082309176361648144) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 100617327796375) (lf 116560447045686) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762089264516544363790356) (lf 78074452492296) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 137455329968348) (lf 114362363281476) (lf 137455329968348) (lf 137455329968348))))) (node (node (node (node (lf 1204363) (lf 3375377) (lf 8781397866791225835556) (lf 1204363)) (node (lf 999903581552427150) (lf 112159850332176) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 532521) (lf 8265042170506912530496) (lf 532521) (lf 532521)) (node (lf 1777863) (lf 134149546344456) (lf 1777863) (lf 1777863))) (node (node (lf 110511187370117) (lf 3227973) (lf 1098971775351881770) (lf 110511187370117)) (node (lf 128104447402149) (lf 819741997224149020) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362592305) (lf 950363984375562252) (lf 4362592305) (lf 4362592305)) (node (lf 14832804045) (lf 6272631652368769122316) (lf 14832804045) (lf 14832804045))) (node (node (lf 113810124955783) (lf 13087408144) (lf 113810124955783) (lf 113810124955783)) (node (lf 3288686631) (lf 7379454321087469649950) (lf 3288686631) (lf 3288686631)) (node (lf 8560262142083443769480) (lf 15839518828) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577847527) (lf 8560036925811680657422) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136283269) (lf 13423370312) (lf 117110136283269) (lf 117110136283269)) (node (lf 8929043885775664726162) (lf 7600959372857044434988) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523155985) (lf 122609505796156) (lf 44535523155985) (lf 44535523155985)) (node (lf 1657384043480219696) (lf 96768163708966) (lf 1657384043480219696) (lf 1657384043480219696)))) (node (node (node (lf 4630814725) (lf 3359007) (lf 8781451909986754379812) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 1008889885857382424) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 94905178124557991190806554) (lf 123158724870216) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 729173) (lf 6494019600652427411464) (lf 729173) (lf 729173))) (node (node (lf 11476770955) (lf 3375445) (lf 936845484885508144) (lf 11476770955)) (node (lf 90068884532266470469812234) (lf 819749693805658140) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 112713432342661) (lf 950350790370050062) (lf 112713432342661) (lf 112713432342661)) (node (lf 1013431976714764496) (lf 7674611223571009454092) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 44533509398537) (lf 107214463729692) (lf 44533509398537) (lf 44533509398537)) (node (lf 7449600039) (lf 7084387480700872769566) (lf 7449600039) (lf 7449600039)) (node (lf 42336231399437) (lf 1062972118612672548) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108541313192) (lf 1044913185855340558) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 12282175639) (lf 7526956208386795044880) (lf 12282175639) (lf 12282175639)) (node (lf 7852236853) (lf 7379562419573154644020) (lf 7852236853) (lf 7852236853)) (node (lf 6510223377) (lf 1071972722945146948) (lf 6510223377) (lf 6510223377)) (node (lf 134706483601589) (lf 130853293113386) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 2617368583) (lf 3244331) (lf 8781695104366632828964) (lf 2617368583)) (node (lf 100616656707719) (lf 7822194189957278826520) (lf 100616656707719) (lf 100616656707719)) (node (lf 33539064438813) (lf 1004392885984198664) (lf 33539064438813) (lf 33539064438813)) (node (lf 1007709) (lf 8707908112678497615880) (lf 1007709) (lf 1007709))) (node (node (lf 42334217805837) (lf 3514795) (lf 1062947375842558002) (lf 42334217805837)) (node (lf 59926403964965) (lf 864791188308672540) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490512007) (lf 950350790772703252) (lf 13490512007) (lf 13490512007)) (node (lf 1925283) (lf 1062926485121630220) (lf 1925283) (lf 1925283))) (node (node (lf 792713258540826760) (lf 11275624488) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3288703017) (lf 7822230227550390878248) (lf 3288703017) (lf 3288703017)) (node (lf 114912724033677) (lf 1071979318001647654) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 129752305074196) (lf 1941613) (lf 1941613))) (node (node (lf 972861642219094152) (lf 7084261372214724771856) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1098977826827436180) (lf 7084387493895012302902) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728595) (lf 5239505895649074839560) (lf 1728595) (lf 1728595)) (node (lf 8255266875) (lf 12751192124) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 40134926082057) (lf 3277113) (lf 8781713119864653971494) (lf 40134926082057)) (node (lf 57727649128487) (lf 7527109335172172431384) (lf 57727649128487) (lf 57727649128487)) (node (lf 4228341815) (lf 1071979315988381704) (lf 4228341815) (lf 4228341815)) (node (lf 2056403) (lf 666609714691473420) (lf 2056403) (lf 2056403))) (node (node (lf 918828891447050372) (lf 3277173) (lf 1071984262045827132) (lf 918828891447050372)) (node (lf 90673421238059478307602444) (lf 918844280247222300) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455614661) (lf 14161362986) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241445) (lf 90169483231246) (lf 15638241445) (lf 15638241445))) (node (node (lf 46731190509587) (lf 12214362166) (lf 46731190509587) (lf 46731190509587)) (node (lf 1466419) (lf 7822320299542938452008) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 1044957720908464176) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040935630) (lf 8707800032884510294036) (lf 16040935630) (lf 16040935630))) (node (node (lf 10478164980977407000588) (lf 7379517363785671557136) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1107989974220161174) (lf 7600923351756606799930) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 134704738771093) (lf 8559928836122088685576) (lf 134704738771093) (lf 134704738771093)) (node (lf 3195139) (lf 129756331606096) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155659) (lf 3514795) (lf 134155988795496) (lf 155659)) (node (lf 1302559) (lf 7379562399781945344016) (lf 1302559) (lf 1302559)) (node (lf 450613) (lf 8265042167208377647162) (lf 450613) (lf 450613)) (node (lf 9002984002601856041108) (lf 91268592222216) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 79791760605869320014209030) (lf 3309885) (lf 8560081977201117233194) (lf 79791760605869320014209030)) (node (lf 26940786647049) (lf 7822284261949826400280) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691405471) (lf 14966423564) (lf 106115691405471) (lf 106115691405471)) (node (lf 9224371956932425629850) (lf 96766418878476) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 2080514063) (lf 3449251) (lf 8707908145663846449220) (lf 2080514063)) (node (lf 130303739125925) (lf 954875276826345500) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035269) (lf 1728572) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 114358739402766) (lf 16443547813) (lf 16443547813))) (node (node (lf 46732801187861) (lf 12482797626) (lf 46732801187861) (lf 46732801187861)) (node (lf 92487031319405306755432466) (lf 116559507521576) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 113813078204559) (lf 1098994319367241776) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449976881) (lf 96768029491236) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 7158066364012550996100) (lf 3522833) (lf 8560054952304818077732) (lf 7158066364012550996100)) (node (lf 417827) (lf 711652306021744664) (lf 417827) (lf 417827)) (node (lf 34638710399027) (lf 8265069192104676802624) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728663) (lf 7010501413119470108680) (lf 1728663) (lf 1728663))) (node (node (lf 6198790635083801870468) (lf 3408201) (lf 7674728333653995716650) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 1008893184392282140) (lf 128104984289445) (lf 128104984289445)) (node (lf 565315) (lf 1044957718492545036) (lf 565315) (lf 565315)) (node (lf 778271) (lf 8707601870102859120652) (lf 778271) (lf 778271))) (node (node (lf 927828394254614662) (lf 918841536568459288) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3288653839) (lf 6715389548831227346974) (lf 3288653839) (lf 3288653839)) (node (lf 5167996939) (lf 1004393987374891044) (lf 5167996939) (lf 5167996939)) (node (lf 9076870068535266164902) (lf 7674611224670521081870) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 954862087250813060) (lf 13691805772) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3557187621) (lf 8265069181109560524844) (lf 3557187621) (lf 3557187621)) (node (lf 53331750412305) (lf 130856849883196) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662515) (lf 127554489745446) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 10000375941) (lf 3522847) (lf 1044925280483246116) (lf 10000375941)) (node (lf 125906229469349) (lf 6862900447727854010392) (lf 125906229469349) (lf 125906229469349)) (node (lf 102816351084699) (lf 123159127523406) (lf 102816351084699) (lf 102816351084699)) (node (lf 729161) (lf 8781415865796572561416) (lf 729161) (lf 729161))) (node (node (lf 11476885643) (lf 3359063) (lf 8560145030894435418160) (lf 11476885643)) (node (lf 1053944578930204834) (lf 1008900880973791260) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8412670172896167502018) (lf 950357387439915022) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 792710504258076684) (lf 1892581) (lf 1892581))) (node (node (lf 10035389090457605734408) (lf 123158389325852) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1450033) (lf 8265006123018195828766) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947140) (lf 1004399485067329574) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960491) (lf 8707908115977032499214) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282159239) (lf 810727101253779472) (lf 12282159239) (lf 12282159239)) (node (lf 64325524299813) (lf 105565196386356) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858284177) (lf 1062972121565462608) (lf 114912858284177) (lf 114912858284177)) (node (lf 1103514964915290292) (lf 114361021104176) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13355786375) (lf 3506477) (lf 8560054953404329705510) (lf 13355786375)) (node (lf 1035927981128999074) (lf 7084360455804573614104) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 95507501207548606221221916) (lf 950357387037261832) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 104576584825608356753915930) (lf 6124958620587021942796) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 95117487743115) (lf 3244397) (lf 1044939574134423612) (lf 95117487743115)) (node (lf 26941055082509) (lf 12214255644) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 950363984912433172) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 8560145011103226118156) (lf 7315726437) (lf 7315726437))) (node (node (lf 1204243) (lf 13087637548) (lf 1204243) (lf 1204243)) (node (lf 3288670225) (lf 7379517376979811090472) (lf 3288670225) (lf 3288670225)) (node (lf 130305886822541) (lf 1004417077522071594) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 6567779561946705330196) (lf 15906676941) (lf 15906676941))) (node (node (lf 3959660571) (lf 7600815242275805528080) (lf 3959660571) (lf 3959660571)) (node (lf 3691405351) (lf 102266795671606) (lf 3691405351) (lf 3691405351)) (node (lf 1990867) (lf 6493884492663606050824) (lf 1990867) (lf 1990867)) (node (lf 16846250171) (lf 15972810812) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 6272640672762163413028) (lf 1204357)) (node (lf 10551960982613777367054) (lf 105562780467216) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 3691323417) (lf 112162668904506) (lf 3691323417) (lf 3691323417)) (node (lf 680007) (lf 9127297032) (lf 680007) (lf 680007))) (node (node (lf 110510650499207) (lf 3440961) (lf 8707664936990316838954) (lf 110510650499207)) (node (lf 57727112224777) (lf 7822338305145354944536) (lf 57727112224777) (lf 57727112224777)) (node (lf 105565935583414) (lf 1004393985764278284) (lf 105565935583414) (lf 105565935583414)) (node (lf 6510321693) (lf 107761535320076) (lf 6510321693) (lf 6510321693))) (node (node (lf 5301854223) (lf 3416479) (lf 9003074071839315427408) (lf 5301854223)) (node (lf 130304007577741) (lf 1008919572671741980) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311039013001) (lf 14161576004) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274567) (lf 6493992582353198022670) (lf 7047274567) (lf 7047274567))) (node (node (lf 83418980840616371656237060) (lf 954870336271843392) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 102816485367955) (lf 98967589650476) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092566125297806) (lf 1062965522482430002) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315726417) (lf 107763145932836) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 7010555471708161441828) (lf 2483101701)) (node (lf 1466531) (lf 819738698689249304) (lf 1466531) (lf 1466531)) (node (lf 67624059232307) (lf 123158187999296) (lf 67624059232307) (lf 67624059232307)) (node (lf 2023623) (lf 8781388844198808289288) (lf 2023623) (lf 2023623))) (node (node (lf 7379454317793767399558) (lf 3391821) (lf 8781695107665167712298) (lf 7379454317793767399558)) (node (lf 1044931881915957412) (lf 837761893560287260) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1663171) (lf 1071979316256817164) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 7674593209172499939340) (lf 1843297) (lf 1843297))) (node (node (lf 44531361898509) (lf 10939990040) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228210727) (lf 6715425577628246376478) (lf 4228210727) (lf 4228210727)) (node (lf 13758980235) (lf 122606552842276) (lf 13758980235) (lf 13758980235)) (node (lf 7047028777) (lf 792711603769704462) (lf 7047028777) (lf 7047028777))) (node (node (lf 3691192343) (lf 14228676692) (lf 3691192343) (lf 3691192343)) (node (lf 33538661834773) (lf 6863008549512073887796) (lf 33538661834773) (lf 33538661834773)) (node (lf 44535388905489) (lf 1044951124778221630) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007157) (lf 97867943788586) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221666949) (lf 3260709) (lf 8560145024297365651492) (lf 13221666949)) (node (lf 8412526040113757855906) (lf 6715371531134182948888) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1126004372998078618) (lf 1004379691844468744) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564368585) (lf 8781442887394336833544) (lf 14564368585) (lf 14564368585))) (node (node (lf 15944059559947) (lf 3440987) (lf 8707800048277673082928) (lf 15944059559947)) (node (lf 1417261) (lf 864790088797028380) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 1044951121556996110) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 8707655913298387664908) (lf 1876131) (lf 1876131))) (node (node (lf 97316511015049) (lf 1008913529518686238) (lf 97316511015049) (lf 97316511015049)) (node (lf 401453) (lf 113260301500446) (lf 401453) (lf 401453)) (node (lf 100344827939109294114897932) (lf 950367284655325222) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726059) (lf 93468420816916) (lf 15906726059) (lf 15906726059))) (node (node (lf 1677893641) (lf 927820693310242832) (lf 1677893641) (lf 1677893641)) (node (lf 99517816152213) (lf 109963242962996) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556881) (lf 1062977069569114216) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781943) (lf 134152230699056) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208417415) (lf 3195187) (lf 8781442903887011250214) (lf 11208417415)) (node (lf 1384489) (lf 6863008534118911098904) (lf 1384489) (lf 1384489)) (node (lf 1564735) (lf 950373879711924232) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 7674485122781442850828) (lf 2056413) (lf 2056413))) (node (node (lf 112709673787525) (lf 3375473) (lf 1044942872669356092) (lf 112709673787525)) (node (lf 59926672416781) (lf 1008908577555300380) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259970569) (lf 1062965520469164052) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 8560226075896518934540) (lf 7315693605) (lf 7315693605))) (node (node (lf 10403094675) (lf 12080144436) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766673) (lf 7084387486198430908456) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707800064226900869260) (lf 950357389721616432) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 765693304540315668) (lf 1957999) (lf 1957999))) (node (node (lf 12550660251) (lf 8264916043329066860560) (lf 12550660251) (lf 12550660251)) (node (lf 105015642841255) (lf 8265060179407863906358) (lf 105015642841255) (lf 105015642841255)) (node (lf 51132995510293) (lf 8559919828922833928200) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007277) (lf 129755123646526) (lf 2007277) (lf 2007277))))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 7674593222366639472676) (lf 1204359)) (node (lf 999886538786652302) (lf 109960827043856) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 434217) (lf 123157785346106) (lf 434217) (lf 434217)) (node (lf 103367511432038938879508502) (lf 127552476479496) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 84122371432581) (lf 3547567) (lf 1044928579018129450) (lf 84122371432581)) (node (lf 7046766601) (lf 123155503644696) (lf 7046766601) (lf 7046766601)) (node (lf 105015844192414) (lf 950357387305697292) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101305045) (lf 130851279847436) (lf 15101305045) (lf 15101305045))) (node (node (lf 113809185431687) (lf 878301992559493136) (lf 113809185431687) (lf 113809185431687)) (node (lf 1062946280693907596) (lf 15033171996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7969930299079227113608) (lf 15570985064) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 8781388847497343172622) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516071190661) (lf 918844288233209928) (lf 99516071190661) (lf 99516071190661)) (node (lf 133603213631667) (lf 8264979109117012951084) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523156041) (lf 116011630624828) (lf 44535523156041) (lf 44535523156041)) (node (lf 1657385143260479568) (lf 130852890460196) (lf 1657385143260479568) (lf 1657385143260479568)))) (node (node (node (lf 4630618117) (lf 3440925) (lf 8781442902787499622436) (lf 4630618117)) (node (lf 88255274414894044227608610) (lf 918817891967795224) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 94905178124558541550665770) (lf 8265069196502723313736) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 8560036922513145774088) (lf 1777753) (lf 1777753))) (node (node (lf 2885804043) (lf 3440975) (lf 801737494722134064) (lf 2885804043)) (node (lf 1044931881915941000) (lf 954855485616750620) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 97926681115941660810297348) (lf 14966439950) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348688) (lf 765688906493804556) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 26939175837705) (lf 92369915805724) (lf 26939175837705) (lf 26939175837705)) (node (lf 7449600043) (lf 98966650126366) (lf 7449600043) (lf 7449600043)) (node (lf 8634004080183119200394) (lf 1044951123033391140) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108541542600) (lf 8707655914397899292686) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10268893331) (lf 5829855753602429288464) (lf 10268893331) (lf 10268893331)) (node (lf 64324987412501) (lf 7600896326860307644468) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510223433) (lf 950373883738456132) (lf 6510223433) (lf 6510223433)) (node (lf 13724904574675183108148) (lf 114360618450986) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1006706695) (lf 3211559) (lf 8560226089090658467876) (lf 1006706695)) (node (lf 1368103) (lf 8264898033328603856920) (lf 1368103) (lf 1368103)) (node (lf 35738222026781) (lf 14161084424) (lf 35738222026781) (lf 35738222026781)) (node (lf 14564270233) (lf 8560145008904202862600) (lf 14564270233) (lf 14564270233))) (node (node (lf 42334217707533) (lf 3440993) (lf 8781713125362212110384) (lf 42334217707533)) (node (lf 59926672416811) (lf 1008905279020367900) (lf 59926672416811) (lf 59926672416811)) (node (lf 4899528711) (lf 1071979316391034894) (lf 4899528711) (lf 4899528711)) (node (lf 1892515) (lf 882782497342455820) (lf 1892515) (lf 1892515))) (node (node (lf 114908697043081) (lf 13087522846) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362477585) (lf 6862999535715749363752) (lf 4362477585) (lf 4362477585)) (node (lf 112713566560397) (lf 1044957720237375526) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846250155) (lf 104463537258516) (lf 16846250155) (lf 16846250155))) (node (node (lf 84122707067016) (lf 6346391609265000529936) (lf 84122707067016) (lf 84122707067016)) (node (lf 99517749035156) (lf 113261777895476) (lf 99517749035156) (lf 99517749035156)) (node (lf 1008921229322190992) (lf 1099005866588143720) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1693418338862825560) (lf 129754318340146) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 22541666230281) (lf 3359031) (lf 8707800042780114944038) (lf 22541666230281)) (node (lf 57727112241189) (lf 100065759117336) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592311) (lf 1062965519663857672) (lf 4362592311) (lf 4362592311)) (node (lf 2056415) (lf 81373255860236) (lf 2056415) (lf 2056415))) (node (node (lf 918813498284261508) (lf 3482023) (lf 1062963868517138492) (lf 918813498284261508)) (node (lf 59927477723149) (lf 954868679756480540) (lf 59927477723149) (lf 59927477723149)) (node (lf 99135754527523827993837576) (lf 14966620196) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906709733) (lf 8781695091172493295628) (lf 15906709733) (lf 15906709733))) (node (node (lf 7748434236364146507923) (lf 1008913531129298998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995944592) (lf 7600923341861002149928) (lf 105564995944592) (lf 105564995944592)) (node (lf 1695823) (lf 950373882396278832) (lf 1695823) (lf 1695823)) (node (lf 131407344877774) (lf 855765297222090772) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 33537051025429) (lf 7600869285471334072336) (lf 33537051025429) (lf 33537051025429)) (node (lf 135801968418983) (lf 123157516910646) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632852) (lf 6124958618387998687240) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1843393) (lf 129755526299716) (lf 1843393) (lf 1843393))))) (node (node (node (node (lf 1335435) (lf 3408145) (lf 6494019616045590200356) (lf 1335435)) (node (lf 8191210140077751713934) (lf 8265069165716397735952) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 532505) (lf 109964048269376) (lf 532505) (lf 532505)) (node (lf 2023641) (lf 6125057697579801018376) (lf 2023641) (lf 2023641))) (node (node (lf 92919001391241) (lf 3260741) (lf 7231979454286396899370) (lf 92919001391241)) (node (lf 97318121824393) (lf 864777994168942620) (lf 97318121824393) (lf 97318121824393)) (node (lf 4362575921) (lf 1004407179904008204) (lf 4362575921) (lf 4362575921)) (node (lf 1810645) (lf 6493992581253686394892) (lf 1810645) (lf 1810645))) (node (node (lf 711647915559436422) (lf 107212584484888) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4228259883) (lf 7527028273677414498334) (lf 4228259883) (lf 4228259883)) (node (lf 8560262142083443753096) (lf 15973638254) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 8707610878401625505806) (lf 16040911047) (lf 16040911047))) (node (node (lf 810731505810817156) (lf 927853686511222860) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8929061900174174208146) (lf 8265042159511796252716) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750412361) (lf 127557509644348) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 11140562982) (lf 1990771) (lf 1990771)))) (node (node (node (lf 9463472261) (lf 3408159) (lf 9002812838871671652388) (lf 9463472261)) (node (lf 99517413531813) (lf 10200776728) (lf 99517413531813) (lf 99517413531813)) (node (lf 105015911276715) (lf 8265069198701746569292) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385241) (lf 765686707470549000) (lf 5973385241) (lf 5973385241))) (node (node (lf 13624254603) (lf 3391829) (lf 1044931877553012784) (lf 13624254603)) (node (lf 102815948431499) (lf 837764092583575580) (lf 102815948431499) (lf 102815948431499)) (node (lf 125908377215173) (lf 1004393985898496014) (lf 125908377215173) (lf 125908377215173)) (node (lf 843877) (lf 8560054939110678544396) (lf 843877) (lf 843877))) (node (node (lf 10035244958226898321416) (lf 107214597963804) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 7449403407) (lf 102265185058846) (lf 7449403407) (lf 7449403407)) (node (lf 59928820162629) (lf 1071972720797663268) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108407095464) (lf 1071934784022216718) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10671546515) (lf 7600743184681767469072) (lf 10671546515) (lf 10671546515)) (node (lf 3557072917) (lf 7527136372163099492404) (lf 3557072917) (lf 3557072917)) (node (lf 114912858317001) (lf 1098994320709419076) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443547861) (lf 134151828045866) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4764852231) (lf 3326251) (lf 8781713118765142343716) (lf 4764852231)) (node (lf 127005875314855) (lf 8264916047727113371672) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738221977645) (lf 950350789967396872) (lf 35738221977645) (lf 35738221977645)) (node (lf 761883) (lf 8781695088973470040072) (lf 761883) (lf 761883))) (node (node (lf 80999653353768227677749252) (lf 3539297) (lf 1071954575231516722) (lf 80999653353768227677749252)) (node (lf 33538124898317) (lf 918834384642424860) (lf 33538124898317) (lf 33538124898317)) (node (lf 15503843527) (lf 950356288330924052) (lf 15503843527) (lf 15503843527)) (node (lf 1990851) (lf 1071933684510588940) (lf 1990851) (lf 1990851))) (node (node (lf 936828446616682632) (lf 13087604776) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737416605713) (lf 8264952085320225423400) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306960662733) (lf 1098994318696153126) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315497005) (lf 130851816718356) (lf 7315497005) (lf 7315497005))) (node (node (lf 118757524684936) (lf 86871082516496) (lf 118757524684936) (lf 118757524684936)) (node (lf 1098977826827436180) (lf 7379535399074901999670) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 696403) (lf 76974940848136) (lf 696403) (lf 696403)) (node (lf 2056435) (lf 13153894460) (lf 2056435) (lf 2056435)))) (node (node (node (lf 79790579942186610048679940) (lf 3359035) (lf 792726996932493354) (lf 79790579942186610048679940)) (node (lf 2751782921) (lf 7822257240352062128152) (lf 2751782921) (lf 2751782921)) (node (lf 34638576148511) (lf 950337596096102412) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728667) (lf 7674512144379207122956) (lf 1728667) (lf 1728667))) (node (node (lf 918828891648401540) (lf 3252619) (lf 1071986461069115452) (lf 918828891648401540)) (node (lf 97318390292645) (lf 927851479636181020) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514274869385) (lf 14966669354) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443613413) (lf 91268994875406) (lf 16443613413) (lf 16443613413))) (node (node (lf 29139004497941) (lf 13087719478) (lf 29139004497941) (lf 29139004497941)) (node (lf 32439284441139) (lf 8265042157312772997160) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929465358) (lf 1062965522348212272) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040902862) (lf 8781587009179482718228) (lf 16040902862) (lf 16040902862))) (node (node (lf 10478164998020038606868) (lf 7527091316375616405520) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1107986125593821334) (lf 7822284280641524072506) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134704470204565) (lf 8707502788712033533960) (lf 134704470204565) (lf 134704470204565)) (node (lf 3227907) (lf 130855843250256) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 130857722298476) (lf 77978150488493595035746308)) (node (lf 10551960965571011592206) (lf 7527136352371890192400) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362526761) (lf 109963645616186) (lf 4362526761) (lf 4362526761)) (node (lf 9003002017000365523092) (lf 93467615510536) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 79791760605869320014209028) (lf 3350935) (lf 8707655929791062081578) (lf 79791760605869320014209028)) (node (lf 57727649128485) (lf 105563317338136) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691372703) (lf 950349690724188172) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810525) (lf 97865930522636) (lf 1810525) (lf 1810525))) (node (node (lf 43432789811215) (lf 3506553) (lf 8707908152260916215888) (lf 43432789811215)) (node (lf 130303739125901) (lf 1008918473160097820) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455598217) (lf 1826876) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 127552879132686) (lf 15369543845) (lf 15369543845))) (node (node (lf 83417800140907063963435012) (lf 13087752250) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 102816619602099) (lf 123156577386536) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532717199) (lf 116010422599730) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449944145) (lf 97867541135396) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 1089541) (lf 3358995) (lf 8707628904894762926116) (lf 1089541)) (node (lf 1351843) (lf 756688302966538264) (lf 1351843) (lf 1351843)) (node (lf 34638710399019) (lf 113262583201856) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827015) (lf 7231862342004387381256) (lf 1827015) (lf 1827015))) (node (node (lf 7379382255801213173892) (lf 3424585) (lf 8560226092389193351210) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 10603446300) (lf 128104447385737) (lf 128104447385737)) (node (lf 614467) (lf 1062965519932293132) (lf 614467) (lf 614467)) (node (lf 1843423) (lf 8781388846397831544844) (lf 1843423) (lf 1843423))) (node (node (lf 1187857) (lf 954870333587488792) (lf 1187857) (lf 1187857)) (node (lf 7449485351) (lf 7600833264370896437278) (lf 7449485351) (lf 7449485351)) (node (lf 99740291179273090748661770) (lf 950356289404665892) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1908841) (lf 8560054940210190172174) (lf 1908841) (lf 1908841))) (node (node (lf 1237015) (lf 1008919579315667022) (lf 1237015) (lf 1237015)) (node (lf 3557187605) (lf 113261241024556) (lf 3557187605) (lf 3557187605)) (node (lf 5436465169) (lf 134154579509308) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 129753513033766) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 1062939679261163556) (lf 11074117765)) (node (lf 99517413499013) (lf 7084261376612771282968) (lf 99517413499013) (lf 99517413499013)) (node (lf 138001260109995) (lf 123159530176596) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973286937) (lf 792708305234821128) (lf 5973286937) (lf 5973286937))) (node (node (lf 13624500363) (lf 3424599) (lf 8560172052492199690288) (lf 13624500363)) (node (lf 1053936882281627786) (lf 11543085084) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7822338331541218279556) (lf 116008006680590) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 7231916387398939181068) (lf 1925349) (lf 1925349))) (node (node (lf 79724190736521) (lf 1335324) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288703017) (lf 105563719991326) (lf 3288703017) (lf 3288703017)) (node (lf 100344237589254090412032012) (lf 950357389050527782) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 8781695092272004923406) (lf 16040960235) (lf 16040960235))) (node (node (lf 6715326495144419672198) (lf 837748699420655632) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 64325524299797) (lf 7527172400960118521908) (lf 64325524299797) (lf 64325524299797)) (node (lf 123709085573265) (lf 1071972723750453328) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023543) (lf 127555160834096) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10134610055) (lf 3359023) (lf 792724797909237798) (lf 10134610055)) (node (lf 1035920284480454790) (lf 7527082313574408159256) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 11658630518499585720364) (lf 116007604027400) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1827037) (lf 6272532573176966791180) (lf 1827037) (lf 1827037))) (node (node (lf 112709673787531) (lf 3309933) (lf 1062953972912341052) (lf 112709673787531)) (node (lf 59926672416805) (lf 864793387331960860) (lf 59926672416805) (lf 59926672416805)) (node (lf 40136939708425) (lf 950367283447365652) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258181) (lf 8707718963693170966540) (lf 7047258181) (lf 7047258181))) (node (node (lf 3422724115) (lf 878307492533633076) (lf 3422724115) (lf 3422724115)) (node (lf 4362477585) (lf 7527091329569755938856) (lf 4362477585) (lf 4362477585)) (node (lf 130306960629901) (lf 1044957720505810986) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906676909) (lf 738671706776043540) (lf 15906676909) (lf 15906676909))) (node (node (lf 3959676955) (lf 92368640737296) (lf 3959676955) (lf 3959676955)) (node (lf 7986405427) (lf 7527136373262611120182) (lf 7986405427) (lf 7986405427)) (node (lf 1728659) (lf 630578718649188360) (lf 1728659) (lf 1728659)) (node (lf 2056437) (lf 16375513148) (lf 2056437) (lf 2056437))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 6494001601647080685604) (lf 1335429)) (node (lf 86441664369572064459407374) (lf 7527172381168909221904) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 450601) (lf 8265069188806141919290) (lf 450601) (lf 450601)) (node (lf 974919) (lf 104462731952136) (lf 974919) (lf 974919))) (node (node (lf 92919001325703) (lf 3473729) (lf 855777391849996330) (lf 92919001325703)) (node (lf 3288670217) (lf 112160387203096) (lf 3288670217) (lf 3288670217)) (node (lf 864796144299327646) (lf 1004396184787566604) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6241820749) (lf 114358605185036) (lf 6241820749) (lf 6241820749))) (node (node (lf 87420906365067) (lf 3383707) (lf 9003083079038570184784) (lf 87420906365067)) (node (lf 130303739076749) (lf 13825064988) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035209) (lf 14161674320) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 738668408241160206) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516071190675) (lf 1008913531800387648) (lf 99516071190675) (lf 99516071190675)) (node (lf 133603213615283) (lf 6863008545114027376684) (lf 133603213615283) (lf 133603213615283)) (node (lf 8781650092566125265038) (lf 1071972721737187378) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315726385) (lf 114360215797796) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 4630585349) (lf 3424537) (lf 7674638258362913259556) (lf 4630585349)) (node (lf 1351717) (lf 837753097467166744) (lf 1351717) (lf 1351717)) (node (lf 67624059232299) (lf 7600977402648716738632) (lf 67624059232299) (lf 67624059232299)) (node (lf 1630359) (lf 6272640657369000624136) (lf 1630359) (lf 1630359))) (node (node (lf 7379454317793767399556) (lf 3457357) (lf 9003056036550084984874) (lf 7379454317793767399556)) (node (lf 8560081976655523119240) (lf 864783491727163420) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1613893) (lf 1098994316951322636) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 8560036924712169029644) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 26939175854089) (lf 10201096216) (lf 26939175854089) (lf 26939175854089)) (node (lf 2886000655) (lf 7084360459103108497438) (lf 2886000655) (lf 2886000655)) (node (lf 15772278987) (lf 950363985986175012) (lf 15772278987) (lf 15772278987)) (node (lf 7047028777) (lf 7231916388498450808846) (lf 7047028777) (lf 7047028777))) (node (node (lf 2080563219) (lf 15033720928) (lf 2080563219) (lf 2080563219)) (node (lf 64325524299827) (lf 8264961099116549947444) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510223437) (lf 1062965523287736382) (lf 6510223437) (lf 6510223437)) (node (lf 7852679253) (lf 11408998442) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 8707718976887310499876) (lf 13221798021)) (node (lf 8412490009117514285188) (lf 6862945483724127797272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1126004372998013082) (lf 950337595827666952) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564368537) (lf 882780298319200264) (lf 14564368537) (lf 14564368537))) (node (node (lf 15944059559941) (lf 3318163) (lf 8781587024572645507120) (lf 15944059559941)) (node (lf 26941055131685) (lf 900818886352863260) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630279) (lf 1044957718626762766) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 8781442889593360089100) (lf 1925351) (lf 1925351))) (node (node (lf 114908697059465) (lf 10603487262) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362477609) (lf 116558836432926) (lf 4362477609) (lf 4362477609)) (node (lf 130306155323595) (lf 950373881725190182) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846282987) (lf 96766955749396) (lf 16846282987) (lf 16846282987))) (node (node (lf 10330573011789929414664) (lf 1008885487810871312) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 134702322573477) (lf 7600977391653600460852) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085524113) (lf 1062977070374420584) (lf 123709085524113) (lf 123709085524113)) (node (lf 135805928259766) (lf 11945869362) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 13356032135) (lf 3227955) (lf 936839987327369254) (lf 13356032135)) (node (lf 26940786663461) (lf 7084369463003828371480) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356244535) (lf 1004417075240370184) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810587) (lf 8559928838321111941132) (lf 1810587) (lf 1810587))) (node (node (lf 112711552868493) (lf 3408241) (lf 1062957271447273532) (lf 112711552868493)) (node (lf 33538124849165) (lf 12482723868) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729796874249) (lf 1071972719723921428) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564549) (lf 8707800028486463782924) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013707411) (lf 13087703092) (lf 12013707411) (lf 12013707411)) (node (lf 106114751733905) (lf 102265856147496) (lf 106114751733905) (lf 106114751733905)) (node (lf 8707854109071898132620) (lf 116010288382000) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909419) (lf 792714902304587796) (lf 909419) (lf 909419))) (node (node (lf 12550627475) (lf 94567664025616) (lf 12550627475) (lf 12550627475)) (node (lf 105015642841239) (lf 112162400469046) (lf 105015642841239) (lf 105015642841239)) (node (lf 64327135043605) (lf 8707493781512778776584) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007261) (lf 130854635290686) (lf 2007261) (lf 2007261))))) (node (node (node (node (lf 1335431) (lf 3293453) (lf 8560036937906308562980) (lf 1335431)) (node (lf 999903581552459926) (lf 7600977371862391160848) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 434201) (lf 7527172407557188288576) (lf 434201) (lf 434201)) (node (lf 1777875) (lf 129751499767816) (lf 1777875) (lf 1777875))) (node (node (lf 92918464454789) (lf 3178821) (lf 1062942977796046890) (lf 92918464454789)) (node (lf 97318121824421) (lf 756691601501437980) (lf 97318121824421) (lf 97318121824421)) (node (lf 1581121) (lf 116007872462860) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 134149814779916) (lf 15101305037) (lf 15101305037))) (node (node (lf 113810124972175) (lf 878307490117713936) (lf 113810124972175) (lf 113810124972175)) (node (lf 1062944631225090188) (lf 6862945487022662680606) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560226109437932765320) (lf 15571083368) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 6494001589552452780046) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108257235077) (lf 927851487487967304) (lf 117108257235077) (lf 117108257235077)) (node (lf 6863008549520194945170) (lf 102266124582956) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750412365) (lf 122608700391484) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657385143260282928) (lf 134151425392676) (lf 1657385143260282928) (lf 1657385143260282928)))) (node (node (node (lf 2483200005) (lf 3473693) (lf 9002803831672416895012) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 927825091356753944) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 94905178124558541550665754) (lf 113263120072776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288981) (lf 8707610875103090622472) (lf 6510288981) (lf 6510288981))) (node (node (lf 9597722763) (lf 3457359) (lf 855780690384879664) (lf 9597722763)) (node (lf 1400875) (lf 1008898681950502940) (lf 1400875) (lf 1400875)) (node (lf 97926681115943859833552900) (lf 950349690858405902) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457315920) (lf 7010528436916257636364) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 44531361882121) (lf 94562496643100) (lf 44531361882121) (lf 44531361882121)) (node (lf 7449436175) (lf 7084369466302363254814) (lf 7449436175) (lf 7449436175)) (node (lf 1679437) (lf 1044957720103157796) (lf 1679437) (lf 1679437)) (node (lf 128108541542568) (lf 8781442890692871716878) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10671562903) (lf 6715299469142098378768) (lf 10671562903) (lf 10671562903)) (node (lf 4094074917) (lf 8264979113515059462196) (lf 4094074917) (lf 4094074917)) (node (lf 53331750363153) (lf 1044951125180874820) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662549) (lf 127554758180906) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2617319431) (lf 3227943) (lf 8707800041680603316260) (lf 2617319431)) (node (lf 3691323431) (lf 92369177608216) (lf 3691323431) (lf 3691323431)) (node (lf 33539064504365) (lf 14966390792) (lf 33539064504365) (lf 33539064504365)) (node (lf 1008925627771322520) (lf 8707745983091911983112) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 24740957888517) (lf 3473761) (lf 9003074054247129382960) (lf 24740957888517)) (node (lf 33538124898341) (lf 12080021532) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893181639) (lf 14161182740) (lf 13893181639) (lf 13893181639)) (node (lf 1990891) (lf 936825693676208140) (lf 1990891) (lf 1990891))) (node (node (lf 114910844559501) (lf 810740302842593320) (lf 114910844559501) (lf 114910844559501)) (node (lf 532529) (lf 7084360464600666636328) (lf 532529) (lf 532529)) (node (lf 130305886871693) (lf 1062965521677123622) (lf 130305886871693) (lf 130305886871693)) (node (lf 15772246187) (lf 114359142055956) (lf 15772246187) (lf 15772246187))) (node (node (lf 972861642219094152) (lf 6641539514444890226704) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 134152566751396) (lf 116560312827956) (lf 134152566751396) (lf 134152566751396)) (node (lf 1008921229322158224) (lf 1071986467847127148) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056315) (lf 130853829984306) (lf 2056315) (lf 2056315)))) (node (node (node (lf 40133852274697) (lf 3178809) (lf 8707908129171172032550) (lf 40133852274697)) (node (lf 3288670247) (lf 7084387477402337886232) (lf 3288670247) (lf 3288670247)) (node (lf 35738356211743) (lf 1062972116733624328) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826971) (lf 6272559594774731063308) (lf 1826971) (lf 1826971))) (node (node (lf 7527046280383705464964) (lf 3506545) (lf 1071971067906097212) (lf 7527046280383705464964)) (node (lf 90671650296583557193433100) (lf 1008911876090232860) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 99135754527527676485877768) (lf 14161330214) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443580645) (lf 8781713105571002810380) (lf 16443580645) (lf 16443580645))) (node (node (lf 1220629) (lf 12214255651) (lf 1220629) (lf 1220629)) (node (lf 105564995911824) (lf 105564391079976) (lf 105564995911824) (lf 105564995911824)) (node (lf 43435743043599) (lf 1004417077924724784) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040935654) (lf 1062930883168141332) (lf 16040935654) (lf 16040935654))) (node (node (lf 33537050976269) (lf 8264952072126085890064) (lf 33537050976269) (lf 33537050976269)) (node (lf 855784546461073558) (lf 7379562422871689527354) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 102762974726246480931749908) (lf 6272532570977943535624) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1835200) (lf 130855037943876) (lf 1835200) (lf 1835200))))) (node (node (node (node (lf 1597579) (lf 3440913) (lf 765702100633337892) (lf 1597579)) (node (lf 303139) (lf 113259361976336) (lf 303139) (lf 303139)) (node (lf 335897) (lf 7600977398250670227520) (lf 335897) (lf 335897)) (node (lf 1777815) (lf 6272631650169745866760) (lf 1777815) (lf 1777815))) (node (node (lf 110511187435657) (lf 3293509) (lf 7674701312056231444522) (lf 110511187435657)) (node (lf 128104984289447) (lf 918821190502694940) (lf 128104984289447) (lf 128104984289447)) (node (lf 1441187619047702576) (lf 950367282910494732) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1810637) (lf 738667308729532428) (lf 1810637) (lf 1810637))) (node (node (lf 927820697673220230) (lf 878294296514854936) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288686607) (lf 7600815249972386922526) (lf 3288686607) (lf 3288686607)) (node (lf 1663051) (lf 15973736558) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 8781397854696597929998) (lf 16040911015) (lf 16040911015))) (node (node (lf 954846693886673028) (lf 1008918479804039244) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8929061901273685835922) (lf 109962706092076) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436465225) (lf 129756532932668) (lf 5436465225) (lf 5436465225)) (node (lf 7852679219) (lf 104464745218086) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 10000343173) (lf 3440927) (lf 855774093315112996) (lf 10000343173)) (node (lf 95119098552453) (lf 6346391613663047041048) (lf 95119098552453) (lf 95119098552453)) (node (lf 105015911276699) (lf 116561923440716) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288969) (lf 7010528434717234380808) (lf 6510288969) (lf 6510288969))) (node (node (lf 10403045515) (lf 3424597) (lf 1062946276330930224) (lf 10403045515)) (node (lf 129205167038635) (lf 900814488306286620) (lf 129205167038635) (lf 129205167038635)) (node (lf 117111478853765) (lf 1004396184921784334) (lf 117111478853765) (lf 117111478853765)) (node (lf 942183) (lf 8707628891700623392780) (lf 942183) (lf 942183))) (node (node (lf 10035389073414974177288) (lf 107215269134364) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7449600015) (lf 7527136360068471586846) (lf 7449600015) (lf 7449600015)) (node (lf 44535388872717) (lf 1071979317867429924) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 8781505941087655018510) (lf 1925227) (lf 1925227))) (node (node (lf 12282159251) (lf 83572547584016) (lf 12282159251) (lf 12282159251)) (node (lf 7852171301) (lf 7600923348458071916596) (lf 7852171301) (lf 7852171301)) (node (lf 123709085573325) (lf 1044951125986181200) (lf 123709085573325) (lf 123709085573325)) (node (lf 16443547829) (lf 97868346441776) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 9597689991) (lf 3375405) (lf 6494019617145101828134) (lf 9597689991)) (node (lf 127004935774343) (lf 94568200896536) (lf 127004935774343) (lf 127004935774343)) (node (lf 35738221977629) (lf 1004396184519131144) (lf 35738221977629) (lf 35738221977629)) (node (lf 1007691) (lf 8781713103371979554824) (lf 1007691) (lf 1007691))) (node (node (lf 81000834017446539126980612) (lf 3228003) (lf 8560145031993947045938) (lf 81000834017446539126980612)) (node (lf 59927477723179) (lf 927841584031383580) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893165191) (lf 950357387842568212) (lf 13893165191) (lf 13893165191)) (node (lf 1990819) (lf 1098955282677465100) (lf 1990819) (lf 1990819))) (node (node (lf 936845489248256140) (lf 11543085091) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4362477613) (lf 98967321215016) (lf 4362477613) (lf 4362477613)) (node (lf 121510062301325) (lf 1004399485335765034) (lf 121510062301325) (lf 121510062301325)) (node (lf 13429720636300764741676) (lf 134150351650836) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 118757524668552) (lf 6715371526736136437776) (lf 118757524668552) (lf 118757524668552)) (node (lf 134152566636692) (lf 7527109351664846848054) (lf 134152566636692) (lf 134152566636692)) (node (lf 679955) (lf 6051162634893771505672) (lf 679955) (lf 679955)) (node (lf 2056427) (lf 13959299132) (lf 2056427) (lf 2056427)))) (node (node (node (lf 79791760533807327459983364) (lf 3178813) (lf 7010555475006696325162) (lf 79791760533807327459983364)) (node (lf 7046766631) (lf 102264782405656) (lf 7046766631) (lf 7046766631)) (node (lf 4228341791) (lf 1004380791624548364) (lf 4228341791) (lf 4228341791)) (node (lf 2056395) (lf 90169349013516) (lf 2056395) (lf 2056395))) (node (node (lf 1171471) (lf 3375481) (lf 1099008059235991612) (lf 1171471)) (node (lf 97318390292621) (lf 1008916274136809500) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614601) (lf 14161412144) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676933) (lf 96766553096206) (lf 15906676933) (lf 15906676933))) (node (node (lf 46731190542357) (lf 878307492936286266) (lf 46731190542357) (lf 46731190542357)) (node (lf 92484965266054652776169490) (lf 109962437656616) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100949364644900102929432590) (lf 1062972119417978928) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131407344877774) (lf 8781695095570539806740) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10478164998020038606860) (lf 100065222246416) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1107989974220062870) (lf 8265006138411358617658) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9003002018649834406084) (lf 8781289765007005958152) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3252619) (lf 134154378182736) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 1106053) (lf 3211529) (lf 134156257230956) (lf 1106053)) (node (lf 10551960982613777399830) (lf 7600923328666862616592) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362526745) (lf 7600977394952135344186) (lf 4362526745) (lf 4362526745)) (node (lf 729159) (lf 96766150443016) (lf 729159) (lf 729159))) (node (node (lf 84122371432583) (lf 3375425) (lf 9002803834970951778346) (lf 84122371432583)) (node (lf 2751766537) (lf 7600959361861928157208) (lf 2751766537) (lf 2751766537)) (node (lf 105015911309471) (lf 1004392886252634124) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321749) (lf 9395732492) (lf 6510321749) (lf 6510321749))) (node (node (lf 5301739535) (lf 3187075) (lf 8781695128555888640080) (lf 5301739535)) (node (lf 97318390243469) (lf 13690830876) (lf 97318390243469) (lf 97318390243469)) (node (lf 119310502109321) (lf 14161526846) (lf 119310502109321) (lf 119310502109321)) (node (lf 9003074085041038983332) (lf 129751902421006) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 83418980840614172431630340) (lf 900827140743299136) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 100617462112403) (lf 7527082324569524437036) (lf 100617462112403) (lf 100617462112403)) (node (lf 8781650092566125297862) (lf 950367285460631602) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449944113) (lf 11006345252) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 872488965) (lf 3391763) (lf 8781415881189735350308) (lf 872488965)) (node (lf 1368227) (lf 774702701744455704) (lf 1368227) (lf 1368227)) (node (lf 67624193466427) (lf 8265096213702441074752) (lf 67624193466427) (lf 67624193466427)) (node (lf 2023647) (lf 8560027915313891016712) (lf 2023647) (lf 2023647))) (node (node (lf 7379454313395251101828) (lf 3457353) (lf 8707800044979138199594) (lf 7379454313395251101828)) (node (lf 128104984289417) (lf 810740295393411100) (lf 128104984289417) (lf 128104984289417)) (node (lf 1614019) (lf 1062972117002059788) (lf 1614019) (lf 1614019)) (node (lf 1827023) (lf 6494001588452941152268) (lf 1827023) (lf 1827023))) (node (node (lf 9346855575561) (lf 1008913529116033048) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228259855) (lf 8264916051025648255006) (lf 4228259855) (lf 4228259855)) (node (lf 13893214411) (lf 1004399484933111844) (lf 13893214411) (lf 13893214411)) (node (lf 860233) (lf 8707628892800135020558) (lf 860233) (lf 860233))) (node (node (lf 2080579607) (lf 13826023502) (lf 2080579607) (lf 2080579607)) (node (lf 7852171315) (lf 116559775957036) (lf 7852171315) (lf 7852171315)) (node (lf 53331750395977) (lf 134155384815676) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846315699) (lf 130853024677926) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 13221601413) (lf 3195173) (lf 1071946878650122276) (lf 13221601413)) (node (lf 125906229502117) (lf 86871619387416) (lf 125906229502117) (lf 125906229502117)) (node (lf 855786745484361882) (lf 116010288668720) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 729113) (lf 8560081958509419560968) (lf 729113) (lf 729113))) (node (node (lf 7453250302387237781643) (lf 3359067) (lf 8707746005082144538672) (lf 7453250302387237781643)) (node (lf 8633913990596238000266) (lf 819754091852234780) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8412634141899923931268) (lf 950363984509779982) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 7674638245168773726220) (lf 1990885) (lf 1990885))) (node (node (lf 97316511015053) (lf 1597468) (lf 97316511015053) (lf 97316511015053)) (node (lf 4362477613) (lf 109961766567966) (lf 4362477613) (lf 4362477613)) (node (lf 100344827885064449117683724) (lf 116009617293350) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846266603) (lf 8781713106670514438158) (lf 16846266603) (lf 16846266603))) (node (node (lf 1253401) (lf 900799095143366672) (lf 1253401) (lf 1253401)) (node (lf 64324987297813) (lf 7600959377255090946100) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556937) (lf 1071979320820219984) (lf 123709085556937) (lf 123709085556937)) (node (lf 974903) (lf 129754184122416) (lf 974903) (lf 974903)))) (node (node (node (lf 11208351879) (lf 3457327) (lf 8560081975002093977638) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 8264952076524132401176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11658617006051033448476) (lf 950363984107126792) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1810643) (lf 6493893502061884063756) (lf 1810643) (lf 1810643))) (node (node (lf 112711552835723) (lf 3342701) (lf 1098982770468175932) (lf 112711552835723)) (node (lf 33538393350157) (lf 927843783054671900) (lf 33538393350157) (lf 33538393350157)) (node (lf 57729796874309) (lf 950373880517230612) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 7674728317161321299980) (lf 7047258149) (lf 7047258149))) (node (node (lf 82814444134824463330082835) (lf 12080021539) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106114751766697) (lf 8264961092519480180776) (lf 106114751766697) (lf 106114751766697)) (node (lf 8707854109071898132676) (lf 1062972119015325738) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906480301) (lf 9002749779680795328532) (lf 15906480301) (lf 15906480301))) (node (node (lf 10671579283) (lf 7379472327789397770256) (lf 10671579283) (lf 10671579283)) (node (lf 4228309031) (lf 105565330604086) (lf 4228309031) (lf 4228309031)) (node (lf 1744981) (lf 7010393326728413020168) (lf 1744981) (lf 1744981)) (node (lf 2056429) (lf 114361960628286) (lf 2056429) (lf 2056429))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 747687702123823140) (lf 1597573)) (node (lf 87421577519247) (lf 7600959357463881646096) (lf 87421577519247) (lf 87421577519247)) (node (lf 450585) (lf 113262180548666) (lf 450585) (lf 450585)) (node (lf 581655) (lf 107761266884616) (lf 581655) (lf 581655))) (node (node (lf 110511187370119) (lf 3506497) (lf 882798990016872490) (lf 110511187370119)) (node (lf 7046832169) (lf 113259898847256) (lf 7046832169) (lf 7046832169)) (node (lf 105565935583390) (lf 950356287794053132) (lf 105565935583390) (lf 105565935583390)) (node (lf 6241820701) (lf 127552744914956) (lf 6241820701) (lf 6241820701))) (node (node (lf 113809185431691) (lf 878285499884830736) (lf 8781713156148537688168) (lf 113809185431691)) (node (lf 792728653582860428) (lf 1008922871206674460) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 128107668906121) (lf 14966980688) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927719) (lf 7010501416418004992014) (lf 7449927719) (lf 7449927719))) (node (node (lf 117108257235091) (lf 12886237248) (lf 117108257235091) (lf 117108257235091)) (node (lf 133602810945683) (lf 8264961094718503436332) (lf 133602810945683) (lf 133602810945683)) (node (lf 8781650092016033906830) (lf 116011227922492) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315529777) (lf 127554355527716) (lf 7315529777) (lf 7315529777)))) (node (node (node (lf 1409392645) (lf 3375389) (lf 8560081973902582349860) (lf 1409392645)) (node (lf 29140078370853) (lf 864774695634042904) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638576115755) (lf 8265060189303468556360) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023575) (lf 6494001586253917896712) (lf 2023575) (lf 2023575))) (node (node (lf 1006739467) (lf 3490125) (lf 8781713122063677227050) (lf 1006739467)) (node (lf 1044928033423917192) (lf 900812289282998300) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 46734412161093) (lf 950340894765252622) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 8781397853597086302220) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 44531361898505) (lf 13087473688) (lf 44531361898505) (lf 44531361898505)) (node (lf 7449436199) (lf 7527082316872943042590) (lf 7449436199) (lf 7449436199)) (node (lf 13893197963) (lf 1004407181514620964) (lf 13893197963) (lf 13893197963)) (node (lf 128108608430249) (lf 7674638246268285353998) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2080563207) (lf 15033983072) (lf 2080563207) (lf 2080563207)) (node (lf 29140480991253) (lf 100067638165556) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395921) (lf 1071972722542493758) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852564565) (lf 104465013653546) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 7231862348606289805445) (lf 3326245) (lf 8781505953182282924068) (lf 7231862348606289805445)) (node (lf 8412526037914533249156) (lf 7084306412609045069848) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1126002723126591642) (lf 1004380791356112904) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272265) (lf 936823494652952584) (lf 15101272265) (lf 15101272265))) (node (node (lf 24740957921293) (lf 3375457) (lf 8707908134668730171440) (lf 24740957921293)) (node (lf 33538393350187) (lf 927840484519739420) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302198343) (lf 1062972117136277518) (lf 5302198343) (lf 5302198343)) (node (lf 1990887) (lf 9002803818478277361676) (lf 1990887) (lf 1990887))) (node (node (lf 114910844559503) (lf 10940039198) (lf 114910844559503) (lf 114910844559503)) (node (lf 3288670225) (lf 123155906297886) (lf 3288670225) (lf 3288670225)) (node (lf 114912724082829) (lf 1004417077253636134) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 97866467393556) (lf 16040943819) (lf 16040943819))) (node (node (lf 84122774184073) (lf 9663905808) (lf 84122774184073) (lf 84122774184073)) (node (lf 134702322573461) (lf 112162266251316) (lf 134702322573461) (lf 134702322573461)) (node (lf 1008921229322191048) (lf 1071984268823871592) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 974965) (lf 104465550524466) (lf 974965) (lf 974965)))) (node (node (node (lf 7305658333200028598407) (lf 3309875) (lf 1044926379994873894) (lf 7305658333200028598407)) (node (lf 2751782949) (lf 7379517368183718068248) (lf 2751782949) (lf 2751782949)) (node (lf 4362592315) (lf 1044951121154342920) (lf 4362592315) (lf 4362592315)) (node (lf 1827027) (lf 8707502790911056789516) (lf 1827027) (lf 1827027))) (node (node (lf 112711552835717) (lf 3441009) (lf 1071964470836232252) (lf 112711552835717)) (node (lf 59927477723173) (lf 918839882200645660) (lf 59927477723173) (lf 59927477723173)) (node (lf 99135754527527676485877828) (lf 1098994317488193556) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564517) (lf 8781587004781436207116) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013723795) (lf 918841538581725238) (lf 12013723795) (lf 12013723795)) (node (lf 105564995944616) (lf 7379562412976084877352) (lf 105564995944616) (lf 105564995944616)) (node (lf 8707854107422429315212) (lf 122607358148656) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909415) (lf 8707655917696434176020) (lf 909415) (lf 909415))) (node (node (lf 12550627467) (lf 7084360451406527102992) (lf 12550627467) (lf 12550627467)) (node (lf 135802505322675) (lf 113261912113206) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762974726248130400632900) (lf 8781280757807751200776) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1941725) (lf 134153170223166) (lf 1941725) (lf 1941725))))) (node (node (node (node (lf 1597575) (lf 3326221) (lf 8707610890496253411364) (lf 1597575)) (node (lf 999903581552459918) (lf 8265060158517142978576) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362412057) (lf 7600959383852160712768) (lf 4362412057) (lf 4362412057)) (node (lf 1827033) (lf 130851011411976) (lf 1827033) (lf 1827033))) (node (node (lf 92919001325701) (lf 3195205) (lf 1071950177185005610) (lf 92919001325701)) (node (lf 92919941079177) (lf 810734797835190300) (lf 92919941079177) (lf 92919941079177)) (node (lf 4362592317) (lf 122604942229516) (lf 4362592317) (lf 4362592317)) (node (lf 1843421) (lf 6125057699778824273932) (lf 1843421) (lf 1843421))) (node (node (lf 113810124955787) (lf 10939924496) (lf 113810124955787) (lf 113810124955787)) (node (lf 1062946280693858444) (lf 7084306415907579953182) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8560262138234951729288) (lf 15839420524) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 747675607495917582) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136316053) (lf 13423108168) (lf 117110136316053) (lf 117110136316053)) (node (lf 8929061901273753084066) (lf 105564659515436) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436465229) (lf 116012436029500) (lf 5436465229) (lf 5436465229)) (node (lf 1657385142991847472) (lf 93469628776486) (lf 1657385142991847472) (lf 1657385142991847472)))) (node (node (node (lf 4630683653) (lf 3522845) (lf 801730897652367396) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 954846689523630104) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 94905178124558541550600218) (lf 116561655005256) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385289) (lf 8781397851398063046664) (lf 5973385289) (lf 5973385289))) (node (node (lf 10403029131) (lf 3490127) (lf 882802288551755824) (lf 10403029131)) (node (lf 3959791659) (lf 11274616860) (lf 3959791659) (lf 3959791659)) (node (lf 117111747322053) (lf 1004392886386851854) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101272273) (lf 7231889365801174908940) (lf 15101272273) (lf 15101272273))) (node (node (lf 44533509398541) (lf 98966985670684) (lf 44533509398541) (lf 44533509398541)) (node (lf 4228177935) (lf 100066161770526) (lf 4228177935) (lf 4228177935)) (node (lf 59928551710789) (lf 1062965521542905892) (lf 59928551710789) (lf 59928551710789)) (node (lf 1049465172316979368) (lf 882783596854083598) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10268893319) (lf 7379382255796850196496) (lf 10268893319) (lf 10268893319)) (node (lf 4094074901) (lf 102266661453876) (lf 4094074901) (lf 4094074901)) (node (lf 5436416017) (lf 1062965523690389572) (lf 5436416017) (lf 5436416017)) (node (lf 16443662517) (lf 129753781469226) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1543626759) (lf 3162411) (lf 8707908128071660404772) (lf 1543626759)) (node (lf 88859811120682653817520134) (lf 6641602569237720039448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 33539064504349) (lf 950349690455752712) (lf 33539064504349) (lf 33539064504349)) (node (lf 761931) (lf 8560226073697495678984) (lf 761931) (lf 761931))) (node (node (lf 42333143932933) (lf 3490145) (lf 855781789896507442) (lf 42333143932933)) (node (lf 24741897609229) (lf 837769590141796380) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503794375) (lf 950349691261059092) (lf 15503794375) (lf 15503794375)) (node (lf 1925315) (lf 1044912086343712780) (lf 1925315) (lf 1925315))) (node (node (lf 114910844559497) (lf 864783498371137576) (lf 114910844559497) (lf 114910844559497)) (node (lf 401425) (lf 7379508369780556333096) (lf 401425) (lf 401425)) (node (lf 130306155323589) (lf 1071972720931880998) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 127553281785876) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118757524684948) (lf 6715326490739862650896) (lf 118757524684948) (lf 118757524684948)) (node (lf 134152566751380) (lf 123157382692916) (lf 134152566751380) (lf 134152566751380)) (node (lf 1008921229187940496) (lf 1099008065611399276) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8255332411) (lf 134152364916786) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 40134926016521) (lf 3211577) (lf 8781695105466144456742) (lf 40134926016521)) (node (lf 26940786663433) (lf 7379535382582227583000) (lf 26940786663433) (lf 26940786663433)) (node (lf 4362592287) (lf 1071972718918615048) (lf 4362592287) (lf 4362592287)) (node (lf 1728715) (lf 6493920523659648335884) (lf 1728715) (lf 1728715))) (node (node (lf 918828891648401546) (lf 3539313) (lf 1062977062656868412) (lf 918828891648401546)) (node (lf 90673421238059478307651596) (lf 12885426204) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 99135754527527676485861384) (lf 14966636582) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241477) (lf 9003074034455920082956) (lf 15638241477) (lf 15638241477))) (node (node (lf 46730922074131) (lf 12215148598) (lf 46730922074131) (lf 46730922074131)) (node (lf 864788446778294416) (lf 7527172394363048755240) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 100949364644900102929465414) (lf 1044951123838697520) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131407344877774) (lf 1098959680723976212) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10478020865789331144716) (lf 98965710602256) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1107989974220161190) (lf 7527136375461634375738) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 119311307415701) (lf 6493893499862860808200) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162371) (lf 127557308317776) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335443) (lf 3457297) (lf 7010528450110397169700) (lf 1335443)) (node (lf 319523) (lf 116557896908816) (lf 319523) (lf 319523)) (node (lf 11511056562061215858712) (lf 8265060184905422045248) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 1728711) (lf 6493992579054663139336) (lf 1728711) (lf 1728711))) (node (node (lf 110512261177481) (lf 3342661) (lf 8560145027595900534826) (lf 110512261177481)) (node (lf 128104447402121) (lf 927828389891653660) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953575601) (lf 1004417075508805644) (lf 12953575601) (lf 12953575601)) (node (lf 794719) (lf 7674584201973245181964) (lf 794719) (lf 794719))) (node (node (lf 927828394321764490) (lf 878301993096364056) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7449485355) (lf 92369580261406) (lf 7449485355) (lf 7449485355)) (node (lf 5302231115) (lf 16376291444) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 6494019603950962294798) (lf 16577781927) (lf 16577781927))) (node (node (lf 954862087250813074) (lf 13690830883) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1482805) (lf 7822338316140471222316) (lf 1482805) (lf 1482805)) (node (lf 44535523123217) (lf 129757338239036) (lf 44535523123217) (lf 44535523123217)) (node (lf 8255332403) (lf 107763280150566) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 11074084997) (lf 3473695) (lf 882795691481989156) (lf 11074084997)) (node (lf 125905692598437) (lf 6641539518842936737816) (lf 125905692598437) (lf 125905692598437)) (node (lf 138001528610995) (lf 123158993305676) (lf 138001528610995) (lf 138001528610995)) (node (lf 794713) (lf 7674611221371986198536) (lf 794713) (lf 794713))) (node (node (lf 11476787339) (lf 3473749) (lf 1071953475719888944) (lf 11476787339)) (node (lf 129205167022219) (lf 918828887084204060) (lf 129205167022219) (lf 129205167022219)) (node (lf 125908377247941) (lf 950356287928270862) (lf 125908377247941) (lf 125908377247941)) (node (lf 942187) (lf 8781415867995595816972) (lf 942187) (lf 942187))) (node (node (lf 10035389090457605750796) (lf 112163272884252) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11142328850567661961230) (lf 7600923336363444011038) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 59928820162573) (lf 1004396186532397094) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 8560226076996030562318) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671546503) (lf 756683904920027152) (lf 10671546503) (lf 10671546503)) (node (lf 7852171285) (lf 7822284277342989189172) (lf 7852171285) (lf 7852171285)) (node (lf 114912858316945) (lf 1044957723055947856) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443416757) (lf 11811651632) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 10134560903) (lf 3391789) (lf 765703200144965670) (lf 10134560903)) (node (lf 127005875298439) (lf 6715425574329711493144) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738221912093) (lf 950356287525617672) (lf 35738221912093) (lf 35738221912093)) (node (lf 614427) (lf 78074720927756) (lf 614427) (lf 614427))) (node (node (lf 81000834017453136196747268) (lf 3309923) (lf 8707718984583891894322) (lf 81000834017453136196747268)) (node (lf 59926403964941) (lf 954863182198259740) (lf 59926403964941) (lf 59926403964941)) (node (lf 15503777927) (lf 116008409333780) (lf 15503777927) (lf 15503777927)) (node (lf 8929278100447367282850) (lf 7231979437793722482700) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 936845489248256136) (lf 11544059948) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3288702993) (lf 6863008542915004121128) (lf 3288702993) (lf 3288702993)) (node (lf 130306155323533) (lf 122606955495466) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726093) (lf 6272631656766815633428) (lf 15906726093) (lf 15906726093))) (node (node (lf 1269787) (lf 7084306408210998558736) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 7822257256844736544822) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 6124949611188743929864) (lf 1745107) (lf 1745107)) (node (lf 2056379) (lf 15570108476) (lf 2056379) (lf 2056379)))) (node (node (node (lf 79791760605864921497911300) (lf 3244349) (lf 7231916403891613597738) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 7527136356769936703512) (lf 57727112241161) (lf 57727112241161)) (node (lf 4228309023) (lf 950340894631034892) (lf 4228309023) (lf 4228309023)) (node (lf 1663131) (lf 91268860657676) (lf 1663131) (lf 1663131))) (node (node (lf 1140973579) (lf 3408249) (lf 8560226106682844512324) (lf 1140973579)) (node (lf 130304007577771) (lf 13422362652) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147913) (lf 14966718512) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676901) (lf 9529950222) (lf 15906676901) (lf 15906676901))) (node (node (lf 46732801155093) (lf 12482723875) (lf 46732801155093) (lf 46732801155093)) (node (lf 92487031319406406334308386) (lf 112161460944936) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912858300559) (lf 1071972721602969648) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449976937) (lf 91270471270436) (lf 7449976937) (lf 7449976937))) (node (node (lf 85837127663780156267462668) (lf 7084387473004291375120) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9076653868811560468630) (lf 105565599039546) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 666607515668217864) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3293443) (lf 129757942218856) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p38459 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23fa947c093010e008a946c1db03ae00f493c4873921a21ca461c90d1186184a300c64d0c0122464498890916b23cc45a528b83c21a8c31f868b0d62233c4868839223711fc88d52898c7e1a2c3585287832e1802942c38507ad1ab631e85b30d594a0e2f18682a5034454011527f8c1a13d293ec075039949ee37c824aa4e71aa493952798d52121493b805d043149de3548485248e48740f38022a4eb18f42da86aea4e7120c890523b8d1648ea938c18d004547ce2ef91f2908748ec0d388db040e224c421526f9fca0ef47c3526d8d2a172c35c482d920620b2924c69f03ca1abc467890d034e11f4924524ba49620e2920c01901f121064209241093949ae19a90bea4d304542c452678bbe1a6430052658bbe1802931c4b70bf949862df85270ad1489e7e48fa9065e3e62447c88f244e082292fc49b1f81497628e856ea4b7177c2fe48d791b2235a92cc16d0729495e0f1845303f5488e0f081a72446081a056c4d90c6102ae0558007015949561a9849ca4a71a8c081820aa4a31dac3cb522b8bb648aa927c385088d49361c2844aa497243446752499072081a923c6a9090a49160e08214a48707a40868212a4832364447523f870a0fe291ec4870382448291dc6410d6148e626a8518a46f1a8c23881e5040d48d6468911ca46713dc45dc8bb1216228a45ec903117948c62ed86350be648be8a2911ca45b22ec485883aa45717cc45e8903106607ea914c1b903ad489e46c88409063242c418522580e20502482c8d711b22412911c1fb107224344175221836a448290fc1ef0a621a0a8b8c6a522e148760f48214846b00e411a521b8d3212dc2ff5219817245ca90bc7210e3e18c290ac7510ee9484e36c86cd00c20992908c04301f1483e05c80f0a41b1bcc39a520b8dea1cd2904c14701e1481e3a580b9060a0b1a8e0c717238146d638e877481f7030c34140f781ee002407d4849a36a21228c4c71d0ea2462413452058e960b0a901c717053a1cd28fbc22b23ed48063a28314a3ff1c5c14e91a6a3fb046c0328630a3f7212c8fcc465110323a444051f782da0f3c8c051f5893e0dd28f9c6930c0147c605f82c4896b128c2a084b4a3df1a0c88a855301f12276466889ca3db1bcc42a51eb90a221128f4c6c70daa1da28f3c0f923cb15542b28682a3c7135c28c51e182da477e021819aa3bb1d043ae51db8e261b7a8ecc2fd058d475e26c8022a3ab02c406f51d38d9e1b1c39a51d1894617b425951cf84561b3436a826900260e728e5c22b239547360fa91c8a397004400c82690d9e0e728e4c0af0252036a8e3c64b0c61471602585fb03411d3e025874ea38707bc0f68022a383019c13451bf80a2008a8dec16d0335203e484880ea3771b543ba47f78fee00128dcc1ed089546de10f83e306fd1fe63fc8004a36b23ec43f51b38ea61a0a265c4a70ac6132a8d8c4a30dda17b425a51af8c9618028d6c5610aa21a0a434c90710d146ae33e856ca353129c26548f991d223e28d3c06704c945d6130826300221b3416448e7844a45d2400c80111cd21464838850a34b08940268705049d215638887348ffb1ff442a485b90b62386360880111c11d1e3a387490d05468e3a28774a3431b7c011825f0dbe008c3e5919f83860ff28cec01905760e6a8cdc2250e061e8c128800b0731462e14a82252332093436186c523154666003800904ca1b3416251978e2e1cd28cac74b0589464e0b2837ca323215c43e518f894e013438284c6a31b129c02687050991215e483885690d71d2c3b4485390a62424435518b84ca462600882c48ae318741fe456b8ae219a42b551878a5615b28c2c6530a3120564668814a307204444cc8fb113146063d1839aa2ff08940268705049945f62f68a5891c7238c8bdc8fb109145e63758035047145de3aa80c5058d45d638187a30736002c12848dd8ffa237436051738ea20b128b8c6930c921ae28b7c81922db243441c516b8e221cca090c6f70e65047e08f8011024145a63d183cd0f8545968b485b70b5245928b4d16922ca165c50751698b62169461651678832102420d8a4a94db103420e8a6ca2cb28542ce8a0ca2c70ac415486f90e6545860628682a2bf02fc3a582c8a2bb1c9c3948b18914f23cc453473b8d4a193c2e686b88e731cec3618738a2b71a942ef86490c6109b613c826d1c4d456635285bd0a4e1622896c6a72259455e05c82fd01e145563a887769933326464d8630a2a71d4c16251518e9a1dca8a7c44f229b1f8c3f086dea29744ac10d851b83d2008a28ac51b0c3214523a7c4a70bf61c04265474d8e9e1d3434151498ca607628a3c65303b545164689143921622ea8a0c1e9018d44fe34785f1227b07e489dc8bd120620ca89cc68b03f21abc89bc8311216234289ac51f0a8944ce297858e916f089411382ae9007200c45b51318e221dd2897c6a709aa149c2dd8588a25b13542c6477b8fbe1fc23bcce2f04fa391a224c751059107763bd86cd0ef1074e0ee861d03a5111e2248681088d44ae0dd81e7043544a637a8732a24f1d7c3b186dea24b4494575845115854496229845f1725448e3b087650dbd44860f58214a23f1e143c090f6a23b1a7c31a86870d61446e0d88206a2331a7c2dc86410d69445e344869f0b5e19043565115816e02ec341511382da0e62888c21d0469) (ReplayFast.packedGroup 6 0x5ca99bc701098d4cd62938586a6671dc42be53238cbe15e298ac6af228a17ca944c1bb02e549e638e8268a4ef18148c783dc8fff1ffc36052758dee131a92ec77f0aed467e12c919ea49302e407c5205a40a1f4a918c72709ed488e026870504a1481630684eea3b3147c2bb519d87960a641fd5199870a0fd28c9c04b098d462629385888a9b153434151798dee130a3fcc7f9100d45d601e80410bfd452e0318630a27f06f401151398d424972536c6a12645243632693149217070493b4909838249e2483c6a32445240e354914a9203176c89f48fb8d3e44e2479c641249123a6343923091bf1a7c93a42358de208d246cc69f251123361149174919708a490248c98452476225ac6e90969231e114918884ef1064536426d84ee09b2462c01b2339088e1119192915b08a48cc4893843a45e2104c6a304111ad634f86b48703088c1c0437f84460dfa1c1c22307050df6111837c8573088415c44b1894612c2259c4a3096508ce10e82328473087411c45798d4215e22f9c5db0be517be2ed85ee8beb176c2fa46b38d3e1aca106c6a304190816351820484171a8c105457d8d4215f22bbc6a10aed15ee350857a846f087411b4231843a08c2438c89310e1208646c8820800b23ec002480991f620223fcc9090ff1225e4848896908f242442348ab91e622b2430c8f310c1207e479881e8c27240c30948a992062402412c90b10491fee48587fa913f242c455485f9216217a413c90d104d059e486816690f7243443d4865921a2192442c885113d1496466852490172334405487991d221e2415c8e910551fde48387f68d83237c36046639196198a413c8c70cc5209646486628c2723143094525915214920b3c82502cd1fee4138166800b1fec00242578e1a087e10f82568d5b1a7c35653318362081e35182068d5f1a7c357532f88760b0c36a82c1265b00641cd52638c961a64931532b836a085225dc69b097549b6352926ca43b1aa490e5259845649628d8c0372361470611391c0a3e308a48f851a7844e469a90cc2292431457e114915ea2d31c0c8b4518184564602473c3cd11cd466e1e6919aa6531c748aa51538452454a899c6a722651126114844884a30894128424f844a093a261c4a70985132625384c88f53178c3d441738bca05ca125c22504950936112824c849308941244267844e099a134c22704d10b0611482c08d731a9435c4265844e0992131c22704c5098611382608c0b177c30245ff8bbe17fa301c5df0c0514ce2558532898b129c26244c7894e131a2c4c6a70b11138625484e0859308a416442c384520b0a163c229058d0b1611482c48b171a9c2c545878d4e161a2c6c6a70b19163e353858e873708ac1cd439d84560e721ccc22b07310e561158394872f08ac1cb51138456444a10cc6a90431084e3548212a2431aa489042158d52085210bc6a9042d4c2e327930aa563121c95852078452481a8ffc22723fd45de1149176a3170bec8c5512b8d5244aa993c1b303a9086e354821aa64b135c3185323840a197c2bc532189aa170c28c531f8a4e15b298ed24300454c6e01d80a2a633172428944bb8bbe1eec25d53178d4e1354318531583ae076c0c7928ea4871aa492153138bda360a985c6a526154c461b18796915f2364457530f8df21cda986c07106c6050a45dc8bb09dd48ee34f923a821b04340888022a6171a542e386b89073243441c911a8d631a7c358530983c2446a983c62d0a314c1629393038d2a16f42b352218d4a4882980c197253d4bfe35181a7040d4bf6347817d24ad4bee2cd92dea5f316cc3cb527b844a49ea97bc46f09394bd634b873aa5e71f743ed86dea5e319b434087f0914b240c4524837912620da436c8fb10d948ae347863724554bbe0688e8ca5db079c28d525d8f2615dc3ac925ca4d31aa426a85c324d14a1e3269286a5d703242a452e981d6008a2f8c5db0be14b9e06881fca5cb07ec971c83111114ae695c8b96a5c32294481881ca5bf133c27a52dd91622062954c69125514b6e347922aa5b308941ea52d78fd615aa96ac4af09dd4b4e024819ca5970f5496583d690df21bc3ffc005119a1ffa421c68b03c21a8c42152878f7e4a1a8b9c22922e54b4637986de8c03177c34d8600a59f07bc2958682a59b176c0ba85f2a5970124126511b8d46446a964c62d03a9206e418881a9047224c4114e2b9cb638ac1398e369163243445852c78e221dca962c7df24994b0e01d80f0a32b08a48ca52c18cc219640fd52bf8bb618e40c187b10d1e17ca931c5df24c5486e0688599027d41ae2ef921a9e2b1cb43218077099e167c27a48f191e623c22fed05d1e2a0cd483544bb897617f28d7c5df0d361efc8d752878bbe1a6c94352bd836a1aa410981db03ae043495e4779a0ce0a4c3bc52bd831a4a3a95dc6a924414ae620c8b5090cf23cc43352b782fa07ea95ac5df250d223e35183530206223c24e52b38332064401152b18d5207040f5821aa55f078c22b817b03f54ab6316862b07f14aae34d87f0a55303440fc52a78a4e1a0a952c18f00454a8e3ac87f0a543060c34787b124550fde1b884a087eb0fd431783f6a4ff49fc3e9529f83724a7632681d6a53719ac336844aa47b1aa491e52998b02047a94bc09303a54a5632881d6a48b19b43329244a52702748a35291a286)) (q (ReplayFast.packedGroup 6 0x3b4283ec2430f7a0f52815d07d20560b5485a54dd8dfe0932a6dd4db085e108c84954dba1c610a484f54d99046236aa6bc0d102855356381824aa9a73a0416a8e7c93f7036406789faa9a30bc480e54cf808a0922a66d3b50409532e88a9370a99344dc0fe54c78ea20b0aa62c097011a008aa61c27f20195066a0c92aea9830a84124503b803206827b8d115290e03c27b1cf7120760efc7b14f71877a0eec7b852a18c724a82a5fc6ff049552f602181a08fff1a4406c81fe84031c743ff41f783ee196c10054bb8e261f32a5cc57b0cae1abaa5bc6890d5d52d63f28682a9671a242d686aea963046408b8022a95f011ca56c0b501e552ae05c80f2a953089c11282aca94f012430254a5809201342ff54a38d8a1dda479c5ad11e552864788794a93f111c22581ef05894e469c8883aa93b19243499499a4b65264932549ba4ca496c0b694998096066aa4bc66b0cda1132a4ac4d50b021462a49c00701e552462ea906b0ba5523e31681bf0b1252362978022a0d7192c835548b86463e9aa44c6cd0e65521e02180470bfd0436a3b810ca70f11349c38446821b0434a42d4770432085c0df851aa90702540448022a8970114a255481816a0472a3fc6410d6151f63638396a8f719f42b3547983d6085aa02c61d0c5a145a998d4052661044e26e81130b110ebe36a87c2875351e41d483af07563e1aa3ccf4f1f9a0f047c2547783ce06ec10a53498d0e4d22a3ad3e909614a260f39288a8e7120c10b547183ce1a0aa37c03b01e551b62ca946b8a3e15eaa34c7df08954d0e0818357027d49760df93428a8716a428f925d0a85519e3e38ae2a8cb1dc462054638c9e173428c54618e4e2f2aa2fc1e125fd5176299868287533d441d48f48a8b745ec4085459861e457e8af8316a037406ca2d945920f60bb4758545b859a0b8c1708eb2a8b30b5416b8ec2a03751648148e9b05b6406aa2cd4591d320b9c80e545985a20b3c74e41c582d20712a2bd0c11d9e0b6c84354558092514e3818250a8a311fc23c8b3aa89f012c8d4544d8e2a1c4c318543d8d0e17caa1dc5a924650ec64248468875b50f41d883ad2875512e37f830d04a151263548492a88f1f1c4fe543d9fca50f47eb5445895e17c2a21c7c717e151062259153088d50fe00482c4a87b0ea47ca543b87863e121d8cfcd07623e1aa1cc305232950de1b38316a86b0af436f48e191c2213aa19ce5f1be204cc77e54318b721acaa17c63f11f550b6345863f27ad50ae05094298372451aa09d4130a21509e24083852535494e0d89252a84b11f44835235a28a4afa0d1c8312469067e0d1800b033d508e2d780d111f5508638b8268a83f0024052522da45a17caa0ec04501e1506e05f80228fc712143f148399072233aa0cd1372475505e41681cca82b02e4162531b80c24c6aa09c041235150462558682a81f042c102540d80ee0502a05c8db2813208c0a054078d0e1abaa02d24b2239500e1ab81030281500638886f50dbd494e23f9252a7ff1d5406282c4a47f187430d8481247d4ff60f293fb88fa0822962c1eb25894fe61c292c507ae0f540b592d2a7ef1bfc9fac04504a11cc639787310dbd4fce37d93f18e8a1b7a9cbc105272e15ea9f7c65f0a914fb60f2847d25fd4fae126800704c94fa6442884ea7cf1bf426353e580464f8e0f4811704254f860f08206a7bf17bc948d2910fa54f7606884af1d154f6e0da81d6a73b4e7410253d9820608229ebd1370d614f560db80a6a7a702d407853d18c5614629e7c5c3279b13542c353cb8372076a9e4c08d036e075232ec65d0a914f1e45488a524094f160f081faa78718bc0eb53c18cfe15b29dfc70109914ef626791d8a7771a1c31a85a7095e4d1a9dcc11300454d269a485f2a76f132437e856c8fff019c1344523a6fe1fc2290c5230a421ffa9dad24b0d5d4ece04d81d2a76305d49d7c07103a54eb604d81daa7570e4c3d452c98c324b22928c0fd025a49442c753a98a4e163a999c4cf26654e9e38291a8a74b3fdc7d082731f194e8e31781daa74322d446a539f836a076a9cec60f0af14e6e072802288f711ec0f29330a73315043cc53978cbe08129cac4d50ba54e4e3a28768a72320c40fc538f8cfa1fc2919c4af0d1a48cc2f8538d8f5617ca9c5c047098d4e2626f915aa70f1e9c8895385816a03d29c1d1430be529b6267810514da229427a53818c8a1eac30284ad0fa213da9bfc67d0add4df612d87cb0e454dee009819aa6f322d441f40ad80ca02b29bbd2f30d054dd62af80f4a59b1eac96653738ace011c2645371808603c29b7d1270a52159a9b6c7c907121ea29b5d11501e91f8e0f583852562112c22387e323e14da62228682a6cf07ac10d53398032066a0dec1bd26714d9605f917294db20f44598a6c89e3183c27853638bda1f4a9b0c7590f294d7e26a8588a6bb14ac2b4535b899e15e29acc041098949fe393927ea6af0d5c0a053558a521a0a9a9c0b501f144fe0e1913ea5af498c25b92d6a6a3069c0f08204a69f45b446786b0a69b45142f7534b8d161ac40f088cf22da08129a4d14311a21ac22a1c4af0be2150c45588bea62b1a1c3d89314a68f17c49a2d14311a21aba45dc68d095e22ec2f84803900623d29a1c1bb00454d0610c933f842607ac245533d8e4e3fda99dd1430c2613942f85339870e) (q (ReplayFast.packedGroup 6 0x349c1378d4298db09d41408d2284cf1c5c030826698bb31b41a18c7d19a655d41358329063a31d4994871d04ca0a340308c5c98eb09ac666828d18e9334e63e957b18d933361478dd082c7058c434837c98db31b4a9e4cc19a1232f635495512ab2493265dc71d04c532de19e8d0898f320544414c6d99fe32ec113957d18fa09ac1cf86a70cea19c41b581dd18da32dc65e8d3d048a0c1c66080c71ba20a4c63c806104c2099405186d1004606340de4cc198fa09ac38b82470e6932f6abe8cb3073e31f465d8c6d066a33ea65bc39f18fa31b435381dd045a313c65b8cbd05120cd46b24cbd98fa1a9c0ee8cb704d61c5c1328061050e0cd462e4cb784d632da636c6a703ba0dac13582cb05f60bfc17e8c6d1a7a32de14482871ba231d6ab68c7898db33cc13586a70d4a0a241438c6d00c2099438b8ca31b9a00c439f86eb0472213c400875d0a6a14fc2e98dbe98db1a9c3528c4b18ea00c439f86eb0472213c400875d0a6a14fc2e98c6c989f09ac65b8289050e3334ab68c4e997755f463e86a7198207746c08cbb19a635641968d68997732ec19d832f197932ee65d83351a7d360617d8d81258e32ec19e849f1a914b1e19d826f196d36066ac826f1a793306abe8c7d1982350c13e8d7906760cb46c092c71ab955f635386a9023e0dac67f557b84ea33daabcc6270c520ff2abbc06704c155d667f826b2aea0a3c666871704ca01841468c4eaaeb09ac8d38717051e3452926d55117fd31c633a86732499316662c8293050e34d262ccc7105123162729c03d014d3186729828104de0a1c6304e539ca609ac6938275051a348cab68c5898c309ac7298d432ada3182ab9c06104c955c60308260aadf113c249556d80c2333e38b826498fb31f435381dd1a3a1a9c3b88b8098fb54f463e80c904760d9c187953f199e55ae6598cff06523472ab4c05300fd333ea9b80bf199e0aa2ab3cb1f08fe2da2ab2d56508fa2db2ab2c6a9163d558eab18cbd067a35a2ab1c3330662334aab0c3351b611996332861707960f34932555fa8b6036aaaec11f1965556e13280170dbd097e12f83faaab311f45a2555785360184aaac71d04c9554e35386a90296047aaa8c6a908ee11bc59d4c7d8d4e077463e554d80aa087a63ecc7d1a3954f635287f49b871a9c354954c9acf049408f4ccf8d4e1aa402e812298fb359c63e953d060a1a9c3548329199e047c0a48dc2999f1e0c6674dc38f121e0c6e1553d9ace31f435386a9063e0c941948d3f197a019c05a8122991704940794c7d9ace0d0ca9e830f064a0ca4645953718f9359e31286270d4a18a430b8d6719fe554417e8c99093e1fd2aa8ccff1ace1a9c354954f19363584a9f8db1066a5524664554f893e55063549541092155360a2811eaa9701840114d67aa7a19d4339846b1ace1134225838519fe0bfc17e954b2a9a11dc5b4943717cd5536aa586a9166d552e354847f08e6553458f4d67aa7a359caa582ff05fa553caa88b6d08ee50dc5ff5551aa9e1aa459d554f88fa1aa458f846f2a9b50dc5a2554b9ace324405c84491b020ce46a19537067a33026b3c6a71ace357419981dd1b01359eaa58d67066655343bf8d64aa9b0ce419e8d3f23fe32f26b3c333191a0c2c6b3554b8d4e077435386a9195635a41988cd32a93051c08f5541aa82123a994c6a726514b1e3538751258d551e05f8448aa8b078434581f8aa8319d43399540aa8718fc35a54078c6a501aaa0c385089d54f611d8c8306020c1c67d8cff063e3474a9e8cfeaa7f1a9c0ee553d863a0c646598cf72a771c748d35539806208c2a9bc6a70d5202fca9ac0670245412e1db83bb2091394e7298d790512349a729c281051e34d2711ce2305120a1c7294e23a0960a4c711553387aa17ec1e9553180564442a97c74b05fe47c2a96c031222154ae8c784c700820acaa94c505231d549e442880caa4b19449365523899e166c2bc55218ee216842bd551f8f460e62a56c03b028a52b2616c5ad185954762cb859d185d30b62d085b3185945062c3858f029a175a08bc11722814dde34e9376aa371dac2c755198a121bdc02084c8aa2f17cc89d92a8aa2b05ac05e8022aa2718f435a55118c0e183c357924b040d543e0e08485043154363218727278d542e3268093032a0752a84cec320520bc485e550785860b2405c8316a36f1e748db550580821bdc28484c6aa071d2c37f83030ed12dee394872716f554068028fc90f1a4002a7fc301008a03e2a50c63f29421ad2a7ec8f111a95286a5088d4a9871a6c34e91a89c5f138c3994e1f801a006c0784b798e522de2148c729155d09e63938b5684e709cc14282790522386a139ce1f051609cc7174e1fa986387aa7dc00b01e553e6a7b909320860b3485d54f7a9ee0b3c1709022a9ef40bc16a9082a9eb53d48218ed705c642eaa7ad4f51d920b8475054f585da0b9c81754f39c263e8c1388f8ea9e31ca45a854ef807a02a2a76d4ed20820b5c76a54ed85b60b5474f54eba1223ae41769020a9d30f74a73c16d07395346a7394d11d660b6474e54d185be5342a73ced9208a0b5c84a5025a9ce0b6c1769024a9cf3af416a8ea2a9cb0b7c87954e3828e05542c454e1801200640ce54df800e004c0ce4ee5803a003c07c4eb5a9be3ad485082db1dc93ad616e82f31d69537e872908d05be) (ReplayFast.packedGroup 6 0x422e86c90950846422a86cc42f084a4362ae7c7d12161573625485e10c61572e3ad8794ab93038c0748022a64f19340c79326ab8f48343798d64ab8b0e2cae055c38c2a188c0ea4e779d9e17b473b55c1836605caadfc6150c46075a9e1c61b278556f60db806eab7708ac11383faaac706e4ab181daab7342dc86085ed1ed956de26c806eab6b0274ab0945088db11c423655b38a32144c50dc6f723510a462d885ad0b2e286a042c7270521020ea3588030f2d00060418001010956c62d48727246556be0dc93acab5b08ecad5c3dd07a61e8c1ce55a9836e023c0ea55a78142074a9afc5c326bd569632785c10d71568e30c86b8ab43171435c86190c3a162433f8212a88b1a34a22446d88da2cdaaadc2272ab54b9e34892e6a87718dca1d53158c7e4c52919c637246522ee31b88ba911f11dc4474d398e9634e2a8ec5a12a3953fe37a8854a78b0e9c8db504b8376084a3fdc3bf2095177634593c48a4b17743fd41678bba059a252c4a50a4910ce3808432a6370a6c98d41178a5e045aa60c0b929fd4b1601f94c0890f02fc1604235890e4b1210ec21d046912d601984b4a68f18d43439346ab3f06d493946618c921982a2ac3d128a912ee32584baab3b2104104548d8b1a162c26e948cab371ab42d988d511e21e62592c3850486090459251c78bbe471a2bbc59b099e15daaccc1eb0d521f7c34e8682ab2707ac109558980ea4d5aabcc1b503b6490c94755238a3e548aab5c5c31b61497e24b925eaacb0b1422655638c360feaab0c6d10d921cd2981c4a709564c0aaa4c6490d26496a80cc4ab0dae12a436885c52a9138ae25384a90da21b2432785cd0a22144c04f87349b2b3654715827f05164062aafc5c91b6155760e78630aaa723c43c9554fa20a43243c19106aa931dd42c355419ec60e8c7b355358c52076aa76c7750b1d53ae150824ca93f01c40ac4d959cb641dc138905884e7129c25585e10d3652d492d426d84e636541369015050638caa28c4a70952194c28b53eba80a451a86dd4ed29d540e611694d105de40926e1d5070621266e3ef8682932b266c2ca85a71329266e4cd859b132536c625384a91b4f027432985129b2b09cc723902f04e2419a6bec2a325953586151957a9a93115c0f181fa9a730bfc3b44d2b84760d9c1594ba397460e8c1d09046974740e41da90da973709441b3824e919302e44644b2587ea096412d91c3229a112a4f4c23b07a922e6087852f0b11150e26786910c8a12bc0be85f1117622e445885428cc31a4c2ff44338bf61322218c4330cc210c24e9c6a70d5227a4592810713a527a6085810313d12c9e35386a50d522c9c0858ba2973318a430b809f03b527ae4f58d4918aa049435386a9190633fc094955c93d727ac69c8cf718aa317435484a108d62ca45cc8c5d14ba210c5624b9998ba1a945d449eb8c52185c0ed8c5d1a5634e45a8809b13d9279e35386a513ce27ac5d1859f173527ae2d185b51731279e35386a513d627a42cd89e69ab31acc92582089a9331746958d3916a2315435386a91a92370c05a95350551352662a8c5d1a924864ab54d4998aa562269fc4c90acd34e662a95869a5731546304d279a56349c17082ef1af9349e69382e91a71132e02386fd0995346636b82c499ef317469f8b9718aa33fc6828cbd059e0ba467d94391a3133866708da70bda365265eccff1a0a0b9c6414c9b80e2050a62acc5d0d4e19d43398c9b18aa11ac2268cbd1a7a55e467b81dd2ac533de35386a92aa6047c1b6956519ee469c8ff86c3049a316269ec6a92b32514423e8be299ef1a9c35480070012048a62acc9b19f634f464d8d092a823154aa48cb298ab315464182db1a09315662e86a70d5232ccaa9811f18aa0db45a8829304f634548ff8cf69a7b326c69e8d612a7e558269ecc9b2a9d332638b82950df24faa64dcd3f18ba0e7c33995932b3a54bc3a5953f0586527c162842118e20e340088009003a02e46ac955f1a5e36446648db119360bb419d8d4904c209ac8fd9538995732ac1768d3caabf5674ac9959b18ba54fc3a582c30ce6527c1c682c5001200746ac80b92abd356637f8d5905460932aced53d2b2631746828d091a32566cac882f3190602e402282c522ae1b141b6824cab3731743548b2918ba11f423f8b9518e22e42accc6a928a22cdaacbc47d165156561e5844a9ab31d2c11486250c4e462c37f87230dbd329e16082c300125602643cd59192e321c1778ca6aa931a9c3549548ab27127ca9e55919a0a34641778cf2ab1f0b14227558d845608a42275439817250e2ac5c7570dbd562667f8cb3063a33eaac3ccff1a0a0b84679531b82a24c6a6cfc6cd0589354e00680f89a57367c6b782e51a55348e6918d3504de354a691c27d0512348aac2c6f90499560e02294dcab031b14126557daafa33caabfc0b9058155f667f82cd19f555ee37c9575808a0932aafcc8319e60bb468255518e2e098a994c79d070549369268c91192e0b84643524da49a349c1738d2aa58f0044162524d85c60bb46b751cd83ca4bfa6e8c6f9054a373601f824c84cf0a7c1334d599ab20bc41768d9e9b7f0e142484d8180fe35a6405884c9acb1b343b44d599a560bcc69c4d4383ea17b45604d3f892a54f2669ccf304de33da666c717241931f601791cc98eb557c11c4c6d98da)))) (q (q (ReplayFast.packedGroup 6 0x169cb4b57378d561fd2b9ac69d01da1d9cb71573380920922b98c41b08322952b97d36d14f3449c3f846638cc629e2524c4110832106c5245723ae461fd432886970e765cbcad7840917d15cbe3fa86970e7610645be55c5831a5712b96c15902c2170c091572b8ca606540275729837219340ed43ff8456089c1ff5727a4962362b92d4fd0f2d5c8e3fa86970e76106c54457218f7e47ca420c73910814eae3da93aa8933125c24c8fbeae3f0964adb5237a2da48dc53e571da4be3f62b8dc22b0452111ab63c5c92d8d4aae3df92aaa4ef1a6c93b571982b205d40649544a8530274a1457178226470ab8ac23b2de55c4e06481feae234c9c0114ad9955a103456c570f8dfa1bec92d570d8b3a5c2e267810b2d6d5c26021819cae0f08ec1b48316a31316fc8c44c018b6616846005705a34a15bab81c5c9096e15a2b80c7b926d95bfe1b684a0adfb0dac25056fb80ba008ab7cc41908122aa2b7bc49d25c607f2b7ac0d1095e2402ae2c1ed2b894ede9db8568ade7026c1b481db2de30acc15481b728415bbe04b96ed8326074a894d44d22515bae2e59170add31a4406c81fcab03011405c83012b020b12b46d68d04115b9e3648022adcb1f0425f8604adc7149c2df856cadc31b9c11c56df88322acab6ec62d03b55b6e15d844eadb3289c11d8a24adaf150451956b78ee25adab6ac6f104715b4e06781fca2eb019c08d48418e523f7a25ed48701e5013e25e9175290e529402742079082081a9dec59327795b4623b810b06aa5672b67c59d0f2d5b3630f8682ad9703b42b556c9896e192c8eb808b0a255b1e0768160ab471a542de95a326695b161b281052b395b0e32695aead8316f435c56bf8b9a45c2b5ec6510d715aee25f9548ad7302d40b056b78f2e200c2be49bb8e4e3f7a4dbc9b70b4a16dc54349b7936e16744dd56198b965862b5ac453111d5ace23b8208ad630784447468d8b521a3296dc6390f6207840c1845d25b5297e20484110836297a5bcc72716f15abe5e1840317cd5ab65e1841316e92dbe394872716dd229e41188c08d1b1a342578727114d4c963e59324a7730c049dc536b85964daab55c6fd0985229e32188a6ad5306e40ec56a783725a960509148ad371ef43db86dead2f190c34684af0bde1f44277541389aa170432794130a221c04b4b87f0a7bf18e49ef52eb8f561f4a96ac5a925a94816188830f0eb24baa47fd18f2d36131a453c5ef117e450c45388ff24095a8e3aa8532a26b166489a56a186a604fab4fc38513d15a7625680712d3947ce32491f2ad3b193c26a85c10a25475e25491d6ad371bf41885699903204faa09c5c109aa193ca098f78ad2f1bf4379851097731c9c5dc480f901e201ab4ac7270f315a4e39282aead2316c4069968f8eb61522b46d16f027d45e67f891791fed5a2e2e29170ad131f2c12d83faad0f027cb42c6f30e6558e611d83692c7136fe2278dbf08995a0e3dd87650fe15a062e1912cacff1c9c2d48796acfb165c08595d6acf7165c085820d26f2575ab3cc09f0a31182e28f88b1104e182c8ec5677808a57fab3ac26909b61c742c755cd8da21b6c3e695ccace71b2c3698732ace31b243688732acdf513439951c185524704159566d8da20992a76c6d109521b5c25594ecacd71b2c3698734acd31b2c3698227044a1ccc1555667816a5972b32c47f17e5598e32980a6acc30a84b09565f83720ff2b2ec05d02354e9e1fe83f50f920e6a53dc04d274d198e2578a7a8c27184c331565b8d8a1b3439a56598092093ab2bc75b0f31595628687389c33072c70c56538092580ab28c23b07b953a6a7483d4ac9f02d408d564d82da0e6ab25c7cb0f92448ab24c6cb0db21da2b23c26104c601ac90b56458c9247cc99b8660ac87099403583f8ac8314148ba84c6ac7f44fc318563d818a0b22b1dc4d9238d58e60448259055158de1128229061d152e11583912341151e2a386570a9558d62018bf2a4ef1efc93b56338c3618741fd563185660aa438b9128ac5f10ec188562d8e4e30dab15c23b286d09e63948278a4eb140c93a562997060d8c50f562782da112a2bfc57f0d055896b128a69081e2ebab12c4152c47100c5394a57883a295ab10c6ff049d587e3a582c8ac3b186c30e83f8ac3713640488516ac3317142995617820a15e2b0ac05d0145584e38183072ae958467ac81cb1c295836b068310ac1f0aacaf182b2ac1b1b14a8343ed87de0fb4318560b881e2f82b04c6170d05581e37d86fd0c09581626c8518a96f1654a5b56038dfe09429dcc0b901e9043e08793b8ac030aec22655ff8e06093aafec47d182557ee8b69252abf313742c755f78d4e13548e355f58cfe1622af9c245062d15c630d8570ab9f573c85455f182060d2409f55ef8d8609a29cac517272a1452af6c6fd289d57ae26a88b8abd300ec25083fd02a20a6caf3c061014d4d362d384af269a1abaaf2c58b0b1e13542eb5277a4ca192c93b55e380c209a21d7c6c5075d578611283d2abbf0adc21b547f8d1251faaeec7030fe1576e3ac87ab0fe157668ba81d488eb11d42388be288db11b459d55d78ee251aa885c0070012046a7bcc64f0b8248e232ed10b1ef217b488046598cb21972aeac1e508e21144ace55d38f8e2f9aae8cd7b21bf372c3c38dd4a1b308ec154508ba116428486f842921c9) (q (ReplayFast.packedGroup 6 0x6d410c57c7804e1b8c2a097c589d612c2100c3eb04015dae1819602ac870e541cb80130d9e09a295ed2bd03ce55e2b1ec74b23e1575e0ed84a100c20a6c13255c18372451c04c8908a9731a2c358539787ea1b3c3e49642a647082c10486092ed522d6458916d272d181e41f94b9116a181c2be465b8b464c8c467865aab53165caeb446d88ea11b2a1ec6352879545e0f695c08bdf18d42f754458c6e51128e7c6532b51412e0f3904a8eab1d54b1e51cb87d610ec8e591cf059149460979250964b0894592548f8d1e545a7b8c5df1ee106ee0dd948ea78f190c9e356178a521d5a929c71d2429196e08285a324a61ad432d86570c0e08249bc9616af8702fc8ba55138b6a544a929c5a30d664c8c4674e9d85d63a726d1d25324961aca655ccab1b455f0637c97bf80920942bded4552ca61fc2bddc7df08993cbe25584a70add152e1c9854a9cd739ac0998f2eaf7317942f18398af6f0bb469657b58f5623a2bd9d3a10af15ec626d8588abf3149cafc57af8b42042c3b894b904151cb62d9872caf5b5dcc5445323916245b4082820b0412183c99157ab82ea5a9abcfc0a12f3d5ea68b693faaf4f104420d8a68af4b1bfc11d8768af47147428f935f151d5e8638c87ccad43040cb5055eb8b8657aa918c4af24614ee602293b8af3f194ca0281d8a69f4d3c9fd579d974208ec5bf579b8a56031abccd72f0f6e1b7c3de972ea8231784a0857978b721ad2bcac0c919355e4e3938792af2315bc2b585270ba95e3e87e909905a64302bc6c5e30f8557061c895c0af171d64bae55e184565782bc4c5270b155e1e3b387f094d7106c53545ef8d0e17babc2c5e50bc60e72b66c5272d9a163a953c6a7254d5e0e9298be2899b03f43b584cd27515e0683591f724c55dfe9fd8bb6aefb08ec188577b881e2f8a9cbc105272d49fe03a927ea6c3149c2dd97730ada1dac9b0577982061dc49cbd3970c1e15f2bbbc1032b115dd61af8798a7f707949fd57738a4e16ec9e6577180ea0502bb7c0712d5157eeafd88ceaedb082419f8867107d4a0e36f914d25055dae32d86aea73b04149ce54b9907e45b445a88cf29714fee08193faacaf1ca4b2b4173872205ca41cc8390d5d41c672b905304e241c25fec45917f95c2e2ce970aaebb1c9cacd53d78d164f5caa25291a52217cab56c09d03a51cb62d08c168a87150c3969237aa4a1fd2396d2371842150c3fa86512eba1a5c35c85910b8a48dc39696ad0e4e5db45ba8c29184a5dac9d9576d881a2f9a396d75d2d5a150c91b87f50d2e194435c95af0b221714396543ba79648a4038817528751cb66148b75184a48a4396976b899e5da60ba88baaecf188c0db9280ad5b5ab491b8543250e5abab56c5430c9a48dcad792872d595d9626d86308fff11843ff5235a46a4472bb1d44d0e695d7e9d086aea747186c9d1575588b22e5aa77c1b3031a0752a12c7d307720efc0fd45438a8648dc542538dadd61fd22a1d237200648dcbaf9755246e07843fa85430b9645c434e942518521a3c3ef926d0c3a186c323838529de56ec1fc83fb08d6096c97f883b1322450c9c6972ea9df5d5491b87f50a86172c8b8869d0e76306c614817d29dd509691b97550fea150c34e873b0b9645c460d8c2902fa53bc6888b9702fa1a3c5ff8459284953be39387391eae537ca778e1300f22dd2bb0c17d0be54e360be938ca2f311f45ec4d118ece03b4b834543a46e2a1491b8c212eaa1fd468892370d2e1cec60d8c29095e16a439391790a8617146124d11aeba1fd48b885c5246e3444612575f881e2f9a688d237034e1c9c3518647099e3444801c415178534468b885912e421efc0cc9549095a49d42778d11200622843e788c2aebb1fd434b873b246e306abadd11501f15d660ba91aeaeaf1164b74536f8d3a172404f9263096e1ed428a872f26de1cc2baad23715ed5d4e93286050c96463ab85c34b2e155d3e2938112982b16cc2d68c14916f59cc45b57438dfa46a2b2bc3592cad2d565aa8a4f0826298a5aac415083a2d52b98c2d91f592d862078b60a46f5d0c91b975508ba1024ba98baeae4710242088baeaac7558c154816d24bf01240d05237ae6248dcba1972308121c9cbaa845f24be0da4ba88b90a4bf138c101925f09224ecc04d81b92b5e186cba75755ae865cc491b809b03c25d541a187f50ca2076c0d28477040d5d561019751093212447ec5753a46e5cc4ba8d5af0ca21fd2ba7d25f2e76096c1f5907d0e66126c7e252378822106c91b8a68ae9701c427a5237ae46138cb98974308361024539923708a6117c53e8a5d070a0da411d89e907a61efc3f5963102ea2a4418b80712b6203b454652378812106c539972309c65cc4ba187f50e4e11dc0f09237070a3f7c83e83552da21cccace8a8f0e2a1c4407e85c50b1948de204841b14e65c8cb9897430fea1c9c23b81e104060d5424e8887111248dc41881a51f7e0da42478a5d2e965ba430d926d15195d363758232ae973fa47e0829d07f95d0eb9897430fea1944ad7840915c55d260768158ae8f57240ac4433809610caba2c25900dd5d0e20d8a3aae8311441ae849cae7f16cc35a573dac6a2f5ab9dc2b1233a0aa2b98c41908122da4b91973109c61ce40dc87270fea1a5c32886b903b6055c7e2849b1fbd4be639392f8ae7317fc99b9264ad2f) (ReplayFast.packedGroup 6 0x19fc33685c920d65c0c5cc816b2fa20394b6492b2b0db19fc33685c9097203ac2b445238d3a1d9c291586b8b020772c34cf7903b9619e5b6847d163d60860da9820aec71be4bb157eb8e065faac32c3cb24b113fe31884ff03b5618e115822707e95f1637297c4a147189430c862d0c3e513415384ff0e6d38fe85184eb1c7d4fbe06893ef11f561860509146b0bf0e142409199088e0f54c2ed18b0941616e8bb874b01f60b1a988c7292621616609381ccb0af3e741978fecb0ab174c93185d4b0a702dc0795851802a006c08e584f8bc60e6ac26c4291b19612e0dc83fd03b6075c729c0611ca561260da8212ad6f041cb5b584786c62812c22c0c10239610e74181271c0d01f6442880d00f9460e8c180de98eb0bc43758c7489fb13f403184e0aedf06e40da8488aecf06ccbb3457f842215fa09dc0d1255204ec0ba976eb08316dc39390c8b07f1944ad7511fb07e447c878877f21e560fe87a90f90f1643eac1ec147042560ee08a950e894b07e495480cb094960e60f48212b06f03dc34e9114b06b0a1c13d900eb06710ec465527b854649eac18c16d222612041cd56018046470cb0051eb805655348f59110b05f1bac178952cb05b06d4ac9582b83720fe2b60c6952d8160a61fc87cb2bad609e14e8cceb04b186cbfa58118e2260443ba582383420762aefc1e308b2577a9aad3550dbd608632898212f9101b60368264b0435fd410a52f786aa4bdac0fc1b7011e451ab8ec0e701de008a24cc4992e395d562299754b03b1b0c3628774ac0f581c30292650ac6192c9c5581b8e2e469a298c5310eae1a04063558b8bc2178c33b86792b156066c0c8f51077e3f92c0cc3b707723d72c0bc6f70991605629d84e90961604e28184c28ed30b2c3b458118d8a1cd2c07d80b1fb2108c2178facb01b0b2c1b7489385de224ac05c42308523ebac04c7410571522e37c9196a67f4cfc2484efb9df63f24a458f089df73bec194833b1f313bee77e83251df55ffe07880b704255ff60088009014d5cb61818dd0ae2b04ac74154d1802200240515025a9a2409417982dd1d315b1e3d087a507b5061e0b2818687031e741c056998dde0f1c01a82368d7b0f8c35e567b8ca6475c011808f0a2556860258568aaf30174a40556f836a076cabc956b829a079c10953eb890a070499581e72fea4e9c30d91a707f21b3c1cd53d588de114c24e48b5820a22d4b4c535d8b8a56826d8c1b70222084a5ccc09d0ca61a6425b906b0b925cac289818f23ae03949ae4b1d83ae4f540e94add85b247720c2c16503092a661e79112933b14b42c749558026006408e493f82d607c2139c36b013a451c0d9893f036e2554ada95c902b206e496e81d304e65cb400480bd017e0684250830f06260f2c3f3956e92ab02740e99147037206cc13986532e2a2674b7941a584e6027432981a52b5e451c0e981b312aa03a4b8a81a092ab069404e836b04e625524cec23d034125568a381b703664b740e986532b5e5c54b9680090341069631f809d06d65b1c139893f2b6a4a4c0db81b32b92252c0b085c30b22056407e81b9036a069435788cf11622554a66899d134b103459b499d81fa2c6cad48b1c92ab255454a840d1531255607e895515ba59f456d4955881a5ff24a5c6870d121a2c5814941817e056249fc273013a0dacb6386cb0da6003449891a9013a1cd49f54931844a089c154427384e602741b596c7044a089c36986cb0456451c0e982a9032e1cd4a02826d0e9e0eb44aa4273ad7e0274993836b2d8e194cbff8db12b6a55ac2c88b99228e074c96e81a502ea129c00e869b0942496c23582730fd6077c0f8844106260324498942f133a2694b3d894a926324c449f967b12815ffe04e93272ffe57240db9292b00f0c443f8877b0fba0b22c02c68b2a8a20c446886b2b007103455354cd83c218fc34594ccb00318fc9a54d5983c23562bffc09d06d605842e181590bbe1a6cb95914703a64b742508629036e06e409195150182266c24957fd8c7e06c49a58ab6aff716bc06997f98b325f56a6c813ea0635f5481846bd90a221a4aa686bd0701549e000952709615fde3e38bae920b18fc39386ad120a1f4abfac1db03ae017401e9514adcf0894b73824eafe700fc37c824eafe317942ef81a0a18b12bc86255d98c9a0654aec57ef8f460e5abf6c0eb02c15fae1e89658afd3014c013812700fd5f9ea2c80492c42093c18986c52fcb02fc16457e3a56647ca751c00902393a767518e9cafc3182430784f48393191430781c909e94ad632692b4809f192c02747b989025f7c1c2844707ea0f4c1ea825b04b24acc3e087b9057e1b7abefc481164906260fa81888ea71d4c16357dd88aa0adc8444d0f9a1a343c34157db8b0e162c26e811aafb3004413257d7805e07d406d5509815e0372822c061052e02a2818cf83051e3e3a751cea320620b841718ed8a0633a8c76582ed2a113a8e17782f105ca3b0a74ecea31d3a3a6c17995089d3b0ba474e4ea3a0623a8c1739044afab0a041448fc49e0b0ca478257d39f2a3d242f68f8aa73b1d4c16152dd836a451a90dc8b122da4e722ccc6890b5e1aca2bdc51f0b32041c2bd92dd24355f460b5819aaf9f06d499f97c8ab1316dcac457cd81423de2bb8c5b52ee15f2e24a8542ab430454ad086690cda16243168212af93))) (q (ReplayFast.packedGroup 6 0x63561da8f8cb0530e14c1491989007133c2c983550ee259fc40191d8b1a70344b8158d181a24d0ac67c3731f7d633634b95a4b19706d494958c986ca12742359820a483010c920819ca4fb191493e5589b1764d640e9420d834e040cac4820cb18f5294a294a6d8c8a01d453648a7914e535ac60c1e102066302a38c5e528e144de89b92e695331e8c54c58c59f460a247bf4d7d9afa0f52c61c6cf0f960e6c1fc5589a2de562241cc68b03c220e2be2c02d2f8963061ab80d12d1938c6c1a8e308c13182435758bf8b9215b2c5ed0651e560cb483d58bb80961312c5cc3511f8962de131957704c21b440039484a467007401081f1282101e603c817d246562d6a6a94a704910e061d38380ae635f6c08f40f5ae6203d43ac98aea3df011c8f74e0f8396383ac59c7d11f8962963e88e94830f3fdc3e88ffc81eb03d40c382d305ba1d64165989d1fb63efc8bf82a31fbe62843c58fdcb14305542ac80f680fb014c01686e909d26054097807cb12f4e8cb2f554d8d36181292ac1a103361c36326925a81eb061c16982dd2e621d6416598af313a3efc022925504d60a8415182951c163f7c7cd802d09d60154386832d1dfe02d40a380f50a6a5f1444a888510a22034aa6840f010149563ac9731315e627492a8186affb1f447f2525585ba0b4c7df96131fca0b2cabd87d11fbd061e3ac97311f02061c92a8fbb05966274abd9896a4ab0b2c381824d008a62720c3d7fd1f62061c27197311f021d64165826b1f5a0ba47d482a1052a38147cb802d00aa628492a9455079a0e7cc5d58a1ae623e047d682e91f520a8cc5051d1806e4742bfed7311f020b2c38297fd1c0a3744a758fb50f1a3ea2bfed7311f020134165870504a20e7c8bf826b030e138cbfe8fbb28aa0f347a58fad1f5600a40e582e902ca3ea414a8f9700aa62e235ec1650d795ff6b988f81059645fc7d682e91f520a8cc4b4187ae623e0416597fd1c0a62ccc5a826b05460a547da8f97316e3ec4382804d04a262941cf804d0e0a13242f38433079a3d2c7d58029039605940c386bd105162dec5997311f0262d41518fb5052a3e5cbfe8e0500aa09ac165802d09d662dc1cf87d11f7651541e698bb9e963eac0e581653173020435e8804b16f1d64b988f81316662d41518fb524aa6292c5ad7311f021d6416598b51f6a55ecc4e58b5ae623e04c598759313a584cc5257fdaffa62ce7d482e91f595ff6b988f81059600fc3ac82a1313a0544bfe58a9814a629e00880f0affb5ff4078579d82aa0dca994c1652651482605a9208a4ab0b2ca6a94550e06514c9fa826b004a013401f92552f3a62a493d829531663edc7ac8ff3314e3ffcb088fa5044202c4251870d00aa020440288510fee55340b283df23363f4ac59c2df1e963ec47da8f9709d65f1c0e58055316322144068080a4ab09ac1658e7324aa3a447458ddb24f60a543748e8f1cfe13ac02a81cb0102201c44b875b09616276c4e8e871d020b7474858af9f023e4416e8f86b15b17b47f958abb1565cc61779730b1573edc16a8fe0936326e44d8989cb153385416f8e04936326c4c4982cb0dfe53ac70282db1c1553ae01f94eaa5b701049f349b1936226e64dc8f8105da3eb24dcc2db05ae3e1a4d8c071059626c47d689b91f7651547a581d303ea072c96d49b98596624cc4e89b11372625ac52c7d11f7526c6c4e87eb3126629416d89b11ea126e615195c6936301c40e981cb01a726e406980d9136126e64dc80cf14652a2e0e585410bda2a2ac53cfff09d63fcac52c2cb0092627437f824d0546628c3e88fbb05b63f92c51cfb505b63f7ac50d8971f75627e80387d11ffd6276c4e8fb705b63f82c4ec2f305be3eb2c49d89131266264173989b85a23eb2c4cce87059e3a02c4bc7d11f69624ec488fa91d060b6c7df5891859603dabced79d05d6623e16f8fa8af3b3edc1688fc6a5b726c40698a32a4ab3a0c74882d31d0148b658389a193422d24c478c3d25b62f3c347863903c212542a18a19081210645f68b7f24aa117c2298ba12f3a302c1c289e907a61eac0ba922d27b1623e20d8a8d250e2f3c22e9255892a26845a485432d6228624d0c9a108362a324d0cb07312630fc46c88db112262444d08a1924aa10445e7840908de623c5f649a1b122624c61f88d911a220c434589a3134210445e79897036a490cb7793b302ea06340fd802303be36c2c48c45d179e62442048becb12b5bbc01158939346268434b86510d72624cc4a989727cb06d4b77986103b6075c2e8808d031a4f92c4bc41916fd62562088bceb1271a5c32886b913462684ab7589188a6623e11a8c0ab11b3fe47fb988b8efe3feaa64c68b03c6116406794c90d654fa637884b327d20872c44cf991f0609c470354a7809a529a483c68f02fa11c42298906b10f4974318481d8b6e500c0818819103a45b445297e1041562161b6809b02b1620e6b583e31a8162063c1878d1b9d4db63ed936cad930d24b64587f82fa17c20d4c053035207329b4c44326d15d863479760b0fb0664027587b8076029400880f2b0f31a3c0be81f8a26b1a440689134a7034e040ba81cd0fa20722c3bc69b0d055b3634e96ccb0eb12543fa58738d2e1ae2c38c09703b155ae0da92432ad64a3ac37d7d50d655c0e9ec916f2d415b260678142a7b311dc9ec4b99b0da) (q (ReplayFast.packedGroup 6 0x4a462d297788d4318e4948460b8d42182a041c59701054eae31e973e96ab1f249d54a4994922d52a98c0912e3d53f63cb94fd280d540614f9572a76b1a2c9da54b78b5e5fe2a3ac1e128e716c4c69545188be5b4aa07c03b27a54ade534817d15a944d63a09069913a23943ae50678de251d410e4e47b11209d4719c2811efd1de67238779051e0a347194e4784ea09f413d8e46a05f419c137827504fa40ba833d06905020a248335069a01a0a3c80a50098d521a0c31182149d4f08a4004801d017e521273dc24b04921b1400482c69347121c4d14d5982663f0a69fcff90a823fc24f1c6eb2a61269ea8089a70f061e1c7ff49a79f8e1dfc7e249a3842e07a416049998ada26642ea499b93c2165c4f14999897215ba4c9c99320f20ca478d4993864a0c8c7a349739d4e3b3419d8e6692e341a4869833b1e6525be0e093a69297252c7d3831f1f2d252e19283191f7124ee5538255158d249eb758695261634fa492cfeb1fda1e047f349238d16356248fc35b08be127248ec1a1004606dc48640cd8d1e03340c081f88ee7042cb5946c98ee240220d2c6d70da21dcc0d28203134e007400b81230ee24ada0d2c1a5130a247c364891d124625cc2078926924748f44a9491f92a607ac4cd491d92a61aa40da940f123a194491e95cc923b254ca07959f0d92263491e95408d93254c0d289a30d92567c4c246c9834a1b244c24913a4b60f442ff490f87960f3430246c98d92120ca3c80fd261a269c25585e12b32252c3b889928d93503c487848328f249cc30e89130da21b24b7f87349227129c2548511029a145a487c9a70b42503c48789131332247a489d40f1332243c48e840f12252476355899909561784acc896f001e007407985d325dd243e48e940f0d56269c00784ab0bc2008400e890f0b464c34492940711a2566444f892301e6067448d913501a217b473d491da81e4c34a07891d247a24ec2078970927748f431f9349123f103c49d491da81e120c00e8017247a51e448f840d31ea24729a4c17d2691268e4a989a3281f06944c249a393464c3634d9410934726444d384ab0bc2566431f89ab1346251ca5b88d122864afc4b68235081225ea4cac40f125d264e31f8993132a5d7a4c9c9a7132a51ac2be84cf13254bee0838f08a56f042c784499b8d4a12ac2f0869713354abe0f082089e5f03d47e3413d91b6208c09e4f15834e0784a074ee583d651ca73dc5d31cf5266600e8017023a4ac20d2c947134e63cc31f800f0042078c34585a10d5e23444189143034a24bc9578ee508b226640ce89ab2ec21eac4b6896307ba08ecc774999b1e61a2c4d384210c7e168435788cf034a235447888b10dae1b44c6c96710ee62664267872731ed3b96497868b094e164c0fd89ab02ea1a6c30287bf12d9164e34592b6834b06944d3859331e61a2c31f85a10d5e234c45286ab123253244b18ee52ce217544cc87271e2a4bec878895b00e2115c695896c9dcb269c21098f30d1618fc2d086af034a2464a64896311b6208c468883103c61aac01086d10d923b942e9869d0ece3cbc064942f03fa05d422b896d2abe1cd44ad930d28a1557eb5395ac9dcb194c25384a90a22144c0509560834b164cc79801d002e63e4329955f013a0694ada8ee5310a4e7c09158f9933263cc4d3868b084218fc2d086af0e4e133cb3888cf11aa23c445886d70da21dccc7bc6d7003a0b243b887970afa0c7485558f3b1e626bac7ad6ff023963ce3f9859292df103c4b758d98c961a6c253800f004263cc2ff4e2b84aa0d1482e49a1a122420417090208b27164c71585931322269cc6c8919135e251c007801d08a60d942d298f501e626840688e869273104449c58f58c9e129c25485c70a22144cab082a7217155062048972934326bcaa089a0b1b326444a3891911b2236c44898d8b1e7602c92d58f1894e003c01086612a92602e3df819a8b2726444a3845313321c9cb388fde8af3164c28f84cf277a15e419d8329066a4172715ce2b0fe95506253800f0956007434a85c70ad2159c3b380f092cb115c4b2534d8c6a4d3281ccfd930163f3a7b1d541074e3d8a812d03920494ed69da93e0b1af20c492b54118fbe1aa40f59410b15f1934c6b55419ec60e94aa057f3854a5fcac55d8ab315d4bee31e92fab1df256c20e892eb1db5f5435758eb88b25b4abb8d4d92ee163a63b88c24b1cf1a6c92d4a6d834e29b2983d1470ca64c1ac72c2fb29d5638e2dc94c8b1c3628c74758df8252376aa49c0b529265202704ce051c1210a47054ea38342001c75158c191561512b50c17528454a760cb929ca5974b64965547da8fa093ab44cf510396382aa10c2a928420aca97bc26922c54b9634e92a6a5730d549ea495f8b62630209dc13b0fe62e5c2048b9082772b14c6f87f3172e4ae4c1f841117164a1c5d3868f13da194434b813b165248f45ca922903c65d5497b817525c904ee9438ba70d1e18e45cb8353257206e44af896303c2040c9ec888f107620fcbaa88312286207c5ca813b0fbe0e144d096a103ea17cc3d596892e5d5a860f093d9107e207c41d88312d4207e42db81752d4e2e72c6fc7f3172e106c52e58dd8a32145425c91d6970f03445c3536d8f6e4db2c6dc00904a163661a993d4af531f241c983f8905f5ea44175137a26e1662c6bc1970c05) (ReplayFast.packedGroup 6 0x29ec2888abd0fa212bc6dd40db9a1a0d341158c0727e2036c0fa87911b35036e09b822b27e200bc16880b1073e036c408917b1026366cb708d290fa22aea409c0b1005e04dc16880db102622041cf849b08d10d361a68d0098f3351c1978da095770f346d246fb8dde08e21a6c6fb085219ec33c82b506f2113c66a82d101620ad41a180c9073e07d455d830f04762aac1a7834d2fae31e42314cc9844e36bc6d6871d17191bee37d822d06f20f4a5c6c5e30bc24fca37dc6fb1a510f663ac874507b11bee18f8b8d0df52f6e14b9572971b0de418e8b8c973f072c6294b8d844a178c2f083d71b423314381871d2a761b7c14c87451517366c3c68d9c8df70c6467a43d98bc61784113871d04ca1b7c12183d90df634da52cc031050208c242dccf90cf619e4310862310b6294452c82a3053208ec5cf919d079635b42278d6b31060b6c2148b8c94b333e452c82db1a052966528885b19f21be45458bdb049a2d44024917d14b217b46648c5094b3185431181d90bbe107452c517d8c2a188c0ec85df19b658248be4bdb844a4fc437684a301621be411083091ada35fc3a18b9f079635ac214879d0572216446e87090e692e7e6b685df0c4618540ec8cdb2c1217b40fa8a369517294442d8cf9173e2a2cc818c729517216c5288b9f19f2188c30a91b103b22f6c2f680c90cce12b433b856f0bbe2a2c2ef8d9d03ea072c51b51b190b629445cf8cf901620e7c37c8225079646c46ce8d8b0852622438b87111aaa0cbc6ea58898f3a33e42f185e10dbe562c39e82b910b221b41bf93c507be32ec6aa51b1b20633e2668c4e30e6d2f6ec818cea973f1be43118615049a2d4402481d9173e2f6c66d8cc984f6332466c4bdb8bbe17b40e58a58973f032433384ad0cee15bc2ef8c73173e3142528ca510f562c0e33c86670fe1294667c82d110b608942ef86230c2a4fc4528829904762c0c0ba85ed03b2296418c9888960733e4168831f04760a6467c867b0cf218843118ced1b42355c8ce83cb089e3634214990094a3216c67c822527e2294458183cb063e33b2581c85b044a4fc467c82d116061bb425180b10cf619e422786f9044a178c2f086210c460c7c6d08d8d08521e745ed873d0dbe1c5c1fd8d5707c62d7a5edc31f04420ae418e88590632334446e8d570e12469a581c22527e20a3418f8c7694a31eac2f686150c4605d40ec85df07ae29440fa831b156628dc2ef828d18ce09d42058c5b07d62b7a528c6150c4607642ef8c65311e0a34528485b99f202c41128dd1054a0b2c581830927e2216c5ed8cf9180f0c7c68d4bdb806635b40fa8bdb230646c25edc53d2caa35ca42dc22516064fc46e8830905960a9437684a319f202c41108bdb0a7a301c6bf8d6d19b635cc3a183cb0a1a35acc7984290f3a1c2442d82b8980f33e418f8c06a36f0c7c67c4c07844a4fc415296551b892f6e1128b0327e2374418482cb054a00fc01984ad19f202c4064839f0cee199c5ed99050796301c2b4850d31e61c5cc84881110da642c18f8d8d1aae10a48db590b9afe0cbc6a0590981ba0494053805d19fa641e0948cb0b20b33b418f8cda980f089458193f11ba20c241528cf90cf619e41e5844f180e10a46b5831f1b19301e16586ed006602c433b861f0e72138c28684b10b0e22544428c0710ae205c15c80dd0e8616946e24bdb844a4fc41848d6d063e3682581cdd105960a9401f80c919f20c4c5818bdb3207150416586ed006644d45efc4b117bb138c39c4bdb8192199c25686770ade33e433d86790bbe18843118d9d19d60f2c22799031b160fec6aa842907c62f7c5ee84af0a7a2f6c2868dc09607199c06484ad0cee15bc2ef861502ea17b4c828d9d03ea2c0c29e8dc102ae143458e80aab20b17b43768541226a12d2c81c2a52ad964061f18b8cb1ff177c2f2819cb1fb07d4c7dc1cb2db163e6311861503b5608e2ef85e50c461854c1158f78bbe179492f58f580825d0ac79c6f30e6d4fc638893f0b1df199c30a81550d712e7e2f68541173d4fc62f185e10de64fc2c69c6770bbe199c9db84c4adf700ec2f085e5016a5bea633cce30396319ac47ccdf03963192c44cc5b03963362b04ccdb0396317a842c6152c113b661678ed89d634214c478eb105ba3b0a842cecb210a0b6c85e587f85c60bac69b581585960dcabfcd18f2fd6496abccc24707a95de69168c20aec3149c9db575f8a7e36dab9fc5830b0d5cbe1238314ae3f005c00e811a985f30bc2d885ad142130be50685b9185d3ddeb588b328b071a9c30f85830d053d9e33b85868ff73d9c3fd8f65077a3ddab79c0130032046a900c775242a48027b3c7fb076a0ee47b34d69805608c46b48080ada720043ae470f8e1e47aa8edc027026a01fa3e4c7c923b55ace0b6819c9cef39dc76256a38e4e384a1d8c3b1047131d60188c74831300bc0c452318b5248c2833c03920cd4d2631a9348a7d300e49f456678c7661fa9a6c6e930292b763758adca6531a249a643b387664ca2ae6c1452ccd56d631d976091270f0444951d18dda4742822c03f20892d563f08b54aa63070ca9854eda9da069280cd019034935861838d60ab070c34ac155ad818a5a8a981d3030349558e34e9798aac3558c0cf555f8d3a5cba93fc64324fd4686c3191a0aa8356bcb7954138d2e504a918c6392461))))) (q (q (q (ReplayFast.packedGroup 6 0x36846e281f510b62afc070856f0266546463b43b1957a177c6ce8ceb1baa07d43c48dc1076254641ec8c730a6a04cc07043b19b6e1bc41aa83b08ffb07643fe90de90b7177c29a85411b720f6637b981281b70a0c0ec8d3b01b61e1c69942858a0a4d6206dc28301b6076414240db8506076469d80db19f20f6438b83251a411786171828301b633e4c3f82cb03b234ecb1e85e085070a0c0ec80db19f2187c310885b155e0b2c5608b76955f216c141828103b2036c67c834316a20c0c55795d0973f07d4474485b8506076442d8b9f1b9e1e346ea4b9f90b60a0c0ec83430f0657425c6c3251b192dde173893585d6367242dc23b0506076406d8cf90c3e188444187230fd60a0c06d8cf906860f5c8e5885b05ce126c49a4ab99572372a560c6ff11060934456872295731f446eb4aaf85061ff60ec9880850703243fe88c70502076455c82e715822ddc63581f5050636dc5c682a5155d2e3663995c331f52b060ec87fd15822ae2557c5df156615042578dc10a1a2aba560c2e70192199c3fe8677118e15bc14081d9158207d4676878319d52b06558823b157d2ae66ce8a8b8f0636823fec0db19f2220c38b81d90ffa27066a383251b411ff606d8cf911061c5cb9683030e960a0417395c30ffa33648f88cae8ffb07d45cf96d8850309d414042859a761e0c69b42838a821e0c6dc428185020a0c1738d4685070a041418d5503b21e0c6ab428385060a0466c826b01b633e42ef830322fe352c3f58d471a86356a141c28104d6177c69082e3050a0a0c6a88c5b2a32352c3fe853d2caa35323fec39f1a42336401786f10472213444e8bde850307643fe89c1050209acc0d8d3b0bc30ca465a43d98452178c2f083d893831ff4140828f1a651ff606d8cf90ffa09ac0ec828d04525f644e08c77234e0ca462649c18bc2179401f954a918f19dc2ef866714f64634281856c910708a42f185e10e961bfc36f47fd851a1c5c3fe828f18dd1ff606d8cf9007e17842f2822900c2008c05f87170ffa0a3c66547fd8e2e076414783291b9d0f663a592d0869b002416443218ffa33120ecc0db19f21d441a6822d03b20b2c17382eb26ca0c84a6382c5087600446ce8cc507b21ff61918d468643036c67c834d03b20b2c33d867906420f3422594c68643036c67c81d905964d941738ac107ae351ca638385118d07661a680db19f21d4411485e30bc2076438e86df0486091c3818cbb250a531a0ecc34d01b633e43a882290bc617840ec86df0486091c37c8a8b16a107661a680db19f20e7c38889c1084207646a38cd91aa2339c0fa802f110620548e48cb926ca0c0c5c641d993821c445458709069a036c67c85e103b24d945a88caf1a5a126c0fa8b972fbe2ae4190832307c6331c21d8cc283b32a2c06d8cf904520e7c2f085e5060608ec12282bb004601443fe805d03b22964674878d19d529660fa8d0283b3185431181d90c4228941908c6708760fec55483e319ba072c63147fd884232bc6968cc903ea21fc44187fd102a0c8410f8a5907be10ec67149c18e222a2c1a680db19f218843119547298e0c0c11d8c7d195e34b40fa8323199627041e683fb19c534b61918cc4995f0c8c6574ce395520f8c1918cc298fb35445c6c78d1aa92b061908323198d2a2e13a828f1aa129666c78ce318fa331a1a6c0db19f21d44114834301922a2c16583dd062e0d345c6871d055640bc56083d301b633e41cf8421070a10ec6988a591a52335c6908d2d03ea0f9c5544d319096220467383211b1e33246714ce79a8e3364664c49b180f07d42314ac18686036c67c822907ba2a2c0648317171a1c741658abd073e551c5608a59109a205465883232392351c0fa8cd896ef33ac2a08ce4958332d41918d209517036c67c875104520d0c1e983dd298e0e14463834d02ee0b8c1738d28869b178c2f0940082ef0aac8178b5081b705dc06d8c07063a61ac6574177869a301c168839f02ee33c452c884d102a2a2c18c831d06362dda545c2d101620d5cbeb41778192036c1a6822b180e0ad41a185e30bc2177c1e681770476091c189874527e21b7c38e885b03ea27046e98d5104ea2acc2f68db50aae29ea4e0c7d11a3d216e5138da482ef0d341e680db180e0ad40bb8da51382364c42d8a278fa2366a4e0c5df14f646342ab8503151505de168822b01620ad41108176926b12845cb41778bbe07d45608935005e0d0c064867b0cee17842f2986b320e56fc06397d71382289c408815902ee00fc8df800496ef363c6a3820119892af6018802f19ad204e2ef861f0c2a2dda06dc34d180e036c55e881296ef5d0cb5580410a312af6673822b27e21e446744a5189ce2dda409cce70f1e33aa06dc0db102607d46cb878f1b39204e33380c90cee036c2b682b506860c4c1688abf1026365c29f8d9c90270b440648667056a0d0c06d83130cee15b455f834d073e177c4098abd079a29ec6358dbd1b9229446d94c6b8a7a5d7a55ec02f05a202c42ef8abd026e14f429f97d71a6e36dc6e588112a3245ec639828304612af62ef8dbd1b8234c463a8541026636cca8c8c6a90270c6c16880c90cce0ad41a180db062619dc2b68abf069a204c392834d180e1dac1688343051e0f745a882ab0566018455d8cc90a7e36a255dc3eb24f1204e3928abf0bbe2b0430f8615079a) (q (ReplayFast.packedGroup 6 0x1ff417d84472a3e37c23fecb5f096a48f41b381eb257651dc1b58f950776547c9c3929b08960bfc17e8a550cfa435c8e28ab70ade10044ee80d116c912d65af8367133637c43f6836716be266c6f887fd20d20eec3a78dd50f560dac1658f4905fe0bf415d84450886435c25a917513c22dfc86f89bf13a2034454a49bf820633cc4df50df876a3bfa679c0d113c927867c58f911df215044f08103163512d61dd8175096a33c46798f7f0d0656b419b83391df216147c944b5876a3f6c7f0821d0a8221345588b1b20ce22740f0922b0969435e73e83b51d0d3d264cd836716be1ff48348dd51e920ed47c090d706563dfa86bcb5f13361ff483483671baa3d241da8f8121ae0cc477c50d796be266c1b38df106d645d405e87e508993d267d683331fc60cac7cd953b06623bfa1ddcf491f0e0eec7a84f49876a0edc7a4506986ce37c43d1836b05f65fac5b08703292e442c3f987df0f861134a52804f0cfe18642eb858922ca3f741db8f549be360647ca816d05f64694024949724a91ff65af83670ffa3e54183830905f646946f8949726fe11327cad26f07720ed47ca50398fbe3dce34e97868ffb266c5af87fd0886077c1b387f30fd637c418a8ab7170a0324345942d03f20edc0fe4df18cfe19b418397048ffb2d7c3fe82fb2f751ff65af87e5089a0bf417f8dd513360dac1b39567156e0e443f987ed170a1ff429a82cb19e239f47c88f87254e07d40ee8f491f26471439f8db91f16138c6ab47fd8f560b2c1dd83b51ea223a48e28db90ffa3f6a4cdcb5f2536111c17f82fb05fa0ea41d6899b19921f942254cc98cfe07b48e2856e93372d7c1b3836b088e0bec15d8df1089619fc17e8cc92ace0fd48ba8ea30fe6266a751c71d2401266eaf285d31b9e266c2dc8b849be31f941d64dcf9f1a0e8c7e84b5f86ce2d746e78b5f1be2093e12798192302002c5b0424f80925934363824e9be3619c664cfd907423f3a5afc36716ba373c17d94771b920e545af8425a072603c66484251f55373e1b38dd51b8a3724c3343bda07a373c1de83bb21ce47dc7b94dd59fb20ed47c44dd382060794104924b2a85373e81e83a321ad3726a3b81c1043225bcc6191a69b8b2db423c8b689b832df403a96a29b7b0e343d44dbb8b921d9c2b54db98ece36d634e97909b67069c91d934b27ae234c093941696bf100c5af4da98ca64c824aac9551d453686003836d048250826c7c67f0cda03ac2df81150ad201040ad4d8d86da508240cc4ad0bdd1826a6281d2827b04f4a0342059032207c8b688d50c1208126b2d3b12461356e39385b70f2d355e37490691579350e0da95932b3214ac08e805d273d31f63c087891f8d31de0cf96b307a931be16293ff058607bc3414b3583c24a82317c62f0c36055c0ed446d88da2cd423c847f16712cd68bc8b3498af44549084c51aa92464c8f94c31a5fa20c444492b896c30f34aff4abd8dd200cc2584a59817e0472409c8131c223c0c0968fc29027204c09881391be1204e703812f1df9203e7e18e1102663a32404c80922ce293a404d16716c11b8602098d28a7f1bfc18494eb0aae1b82070c6311a8630c4318814b01c214fc02581db31fd14fe2ef814f0296051c33b86670ada14fc370c309231a45fc15185188a7f199c0a3814f0cee15b4a978cf90a6a052c092853f23fe1b8455e80b11a2633c416b8c7d0dce0a2c88846e1957a02c462b8c5118de0b5c06e881122f65b841e08c648a7f052c6298abd0cce051c0a786770ada54bc67c80b10a6a0494404880f31a6138c67a8055029e04946868cf10dc209c429f480f957a54bc67c80b10a6a00349f88cf500aa343467886e11a2609c4276853f81ba203c8ed40e1986218c40a781470296355c00680e11a1a14fc68b952f102633e48ff93f1101333d41978d1a81c318c461885df14f60384370ccf105ae0bc467c952f1a2d03860a3814f0296355c0258025024a1b8440880e114b23352370cc77028e053c0a58d57004a177c53d812522f620246298d5b09861b0c36291f106d2469c3704d5b8bbe29ec28c91ff0dc333d43708cf09aaf177cad998d298ef04940a585df14f633e40a78c771aad1b8602a827100fe444427186e10985355e0588c5319e2345c01380dd102e200456e4c778162177c53d97432d56204c006802509c647fc9f880dd1022202467a832f18ee34ec02a827100fd30c60a78631186234326aac6c31ac930c63188d43028e053c33b86670ad2052c2898c531a1613a429e8c309a87051c6404d3f8d3a15b2698c38f0f5134b634c92a69a431a6498f4ced8d3a15a232acd3f1d191406280865499d311e423e8b2a99cf0cac7cd4ce38ff659341d64cc9b01e3f3265cd3d3000e520265ac00726f532be076856c98fb516c06e4c6b84b60ff2633c1a30b2505ee0c1817b1505318e0049338989b36c498e4bdf82fe2bca5bbc1d72cc6074a560c6f70dea496a55fc68b2831237ebb888de955f11f44af48df8d16237a42dd1a524b51ff627193e8886f0cd421b46f1b1ae22222f0c5e5309d0f662de852726e64c7a1d8d59717290a0e14187830f1e3712141cdd50f123702140c6210c460fe20ecc7eb07b9036e06d87eb05060f7206dc39f05020a0c55e85e101b608c4426881503b20d0c06483170ffa0ec406486670cee177c3c1878f19da) (ReplayFast.packedGroup 6 0x12d406487f307e60fc41b5834312b2256c4f08b8516fe191c2dc91191b661d9c34e88d5163e0c544788245081e1e5c9b08b690e4a07744858469311a537c1e8985487e705bc1b38059038e26fc1b5876b0ee227845c08ab72ee603445bf43318b72502c88c416f86ce032c1f88059137e127c25a816f07e6618c3e480fd29da0cdc1988f971f721c74c0e92f304ca33cc003948530cd1f261a186f50ebb1fcc5c246f58b725f5488c43f3893e37143ef8cf282df0fc4065849f096a0d9c1f9971b088e0e140b7833306723e5a1f9c3f101960ccc740830b01960d9c6e29867248e1a0433f867b093e070410c9863248a51dc4ad876b07e201640e384b518ba1d5c3ae83f323fe0ff430d87c92ec62b04b9786f507ba010c63b43f3838e0fcc484804325560672484ce9110ef1dfc747475d9212091401d831487e71dac23496110efe072c70943f18196127c25a836705fe0bf41f983f10842619c6e28ea70382491492384490592086434086c50d9a1fc455b91a70e6a0fd41e7846903ea1cfe74983391cfd11a67ac8f5b0efe3d5a1f9c229019626fc24f836707e6559c6e2816f28f23e6c1f3833916c63f8cc358fdc87e70b2c25a839f05fa3a1c17d8f872a72213c40082ff1fc21bac065849f06ce0fcc7f18ea30ea246641648ea730cd0fce39f877f0f021d747ef8fdd0a821ce42818fda87e30bf417d82ff096a0b2c1f9839f1d2239f437583f104650fce1b38b6d05f6032c24f84b5073e0d9c16583f3233211a4a9c83f187e2212a234cf7f07ce2da21f9c2bb05fa0bec17f8229019626fc24f84b5073e0dac1b382cb1d4605bc91e917507e2212ca9c8f911df23e4c09581270efe3e3470096551f1d0fc61cf849523f105bec5b9566819701644df849f096a0e7c1b58367059612547ec80cb084205bc17f82fb05fa3fac7c48e8923f660ba0b7c4211fb2071c1cf8faf088e0e140b78e8907e23834ab88f9d07e6585423443f3848a00f40ec831487e3049c09a8f011fce55dcc35985682df0b2c183830b1f123fbc7f540cb893e12d402c81c7137e31741cf836b06ce0b2c0b78feb01963a2418382fd1f123ebc37587410466213c40088771c1a01d40e58f5300860fc478080b501e614d43ae43f18dd608cc42288571f5e03f419a832d016653b47f68f9d3012089c65d871d084a040ca4282652d660fc41f9963b163121de01d931b2c2a3e74234c32d1e01032e24f816f096a01640e389bf06d60d9c24a8ab71fb207d47a980d1019603247f582cb08d20bec7c486eb305e213c400875d0e7a0b24bf294d11e02049c70644699fd63f641cf82cb062a3ebc1e5842508ca4644c04416f893e12d44df839f06ce0b2c184830b1f123a24a9c884b110205bc068876716fd05be24f8fd9073e12542344059893e12d41cf83670596125402c830906160bfc0b78f891d1254e4422884b10ae21e4440841f07be21dc0ec8fd913361094a7383cf23a637024cdc39f08c921de7d780b11fb20e7c2108447180e0ae47a98743079e3fb48f68dc082df016424f84b506ce3d3c52a816f108f48fc423416f837212d424f830906ce619ca3b921d12b607649b687610eca064c8d04059893e12d41b5836700b23d3cc318a5502de194c423986712b65702423c1b9305105be24f8343260206e40b7986726560864922868101fa266c4f28ab717062e145be868f0b721ce43f8986f0e4e1eac5cf8fde82df06e491f919930961c7caeb405986ce0dac24f816f092a12d41cf841f10ea21dc4238feb00b216443c5892530223fa202ccb691fce2d947f6805913c92d9652a877f1fd259544f1c1b9228e1ce202cc2cb30d63c0402c8f9d2aae383409389e31d120c1c7c4405990a20cb402c821f1f5e1c2490a4b638b6216e42db8b6516ce4c2c5b1416f893e0d9c1ef8f4f1fd63e1452a8fd7093e0d9c1ef8f4f06d637547f68cbb0ffa3e741f18fcf073a539c009800b02de2dda6eac4b507be31741b583670596435c86f8f9d221641a46ea95ab2de60cec7804dd585f63752834cd0729ce073c0e886c70f4a18c48519068a2170e7c0e98e0d0796539c02a8f890d8e1b3c6b484e30e6e41a286fd57104c6074c36794e6a1af0f7c7e783e31f3a5544834c77f1fd13f5e1b383df1e9e3f5c52a84b5093e3f641b58367092a341c1ef8c5d20d23e74b2395772aa2194c7808fe922ba040c4f2506988420e7c165832f1f5e0bec7c48fef8dd647ec1194fd7893e0d9c1ef8f4f06d627947f68b1f02063c0494c8fe70b6216e42db8b7f170a4c2c5be4f8586ce0f7c7a78a55093e51dc1ef959f265606d43368681043255dc7ce83e31f9e0e743d187f09e9f2954ab3959f1b893d262dc87989be3065c0e94dd5865e3eba6e0cfe90fa23fba679c447089a0e140f5956696bf07ac2264a958ee215ea4f0c0ab0e7237024dfc36b06ce27924cdc651273e06d494a86b9093e5f244cd89bf30a1266ec108651002e003c0d2939f13361ae21d3c3a1074e2744c0c800b2a3d277600c94fa874f0e84c188a990d8e59647ca424f8742093c7ca91f70775093e12783a187423f344ee83b507723e14bf58fd687430e8c1d383a1074a3f947c397eb1ea112d624f84b493bb3f341db8f4e93a36064aff83ba937f00f402e899b8b82029a3fec6cf237512d61b38b5d16be0d9c25a9477247a))) (q (ReplayFast.packedGroup 6 0x4cb4608545d81b25a3a996cb11152231148dd91e7187a48ec468883128622e9c99681c1090a50b450f85ad01a21a241ab986f28af03f410c532da65a210c5a6543183c65d5aa16c36b28015096193833d0f29506615b834b20f5505e07e9884908f1204423540b82ea5c4aa00c48509414ec62ce9792903707dc40d8142a7373f6424f8fbea3cf1fcc8f353878e4e4dce26783572d6d4ce63ac962aa3cf14d48f38c44a65b11f45a651e791222c426d1c5b91b4527460c9818d27352246448973693571a2ca1849a9819e0d6cb7b4891987a2744448868b23ce06d499c8a1f135626a42dc98e30c7e23645d388d111a6236c41888a9114a208c9b98485248e5704a3b8219186e03f4bfa87270c364e1c1fe8bd500ce4cb45c1962928194dce46c88d3114a22a446888310c7e1a2c2108bf1288610345c19861186e1c9c48293870f562f5411d94e90fb63dca99cc1b503c61a2c921937317e218fc9d886af11a220c42068b8301364ecc0ba840317aa36840c693390222621406480ed03fe11645d353b18b2216849d88c40a6e712149b9950f029e12829d8d2430a4e045408994ed04261624bc481e71b1e1c6c3ba86d90045479e61e8b4d11b2233c8b691e726f623644688831119e22c45a6868b285230dc2d99429186e1c9c0f193b1174e11640fd8fdf02ea4fce9d98738a7635cd498e8c40a70f078c6a4942502ea1834ba581d2a6f72d345f8972708f54dce24292471f3a491433f929701d6568299cc9ab1352008a915c0712e91240e0f198ea912327444818a912476236c44892b91851240e91589d1187a2a4491d88cf22da4fb45a69339090a48ec46988a5115210844818ba708b20adc4d18fac9207240c3409246920726ac34e848530c607043b387f10f5610745c18d112c56287c06480ef0b720d5c37a927f01fa30dca988902a6c311e4aef533997aa2afc54849d196222744608532d836a4874c4a531d82164cca98dc35f30dd4ba607795f293a32744b9b52558b1e06924e8cc3d24aa2744acf8b4c93a34ba4240884713a24ba297ec357019e61ba4e8c1e10d161a745ea863f11b2274446788d111a6236c46a8a1f22da22c441888a9104623c42dc929106ae040c9a18c41299a032430893612c5a50924e8c48109420db41b587df0d3a0e841c889d12f7a2784a5e8f950fd60ebc664956493a34a5c4e852e9ab3e2d349458bf0a4ab2c44548925525d2106c5fd52e9a45648f492a8a91083619045a081a72696150c0818a1ea5a32344a5c5255952248ac61e9255247a304292ad255182149be20a8bd4a4ab48ec467916d09025c6c3ef869d169a26ac9a88f1501fa040c6208a1f0a4e16fc2c497890226187c26d87fd254e449c8e180eb0ad9492e07292e8880f101c56f522ba3762a428fdc0cf03ed47e6067846103f936a604e8da8a3e7078422e888ea3cf4fec50f51db81364e7a8b7c5b702065ddc8b79350a377103c5f8519da37646728e4d1c923b6410c1798ea0a3b70bbc1788ed6a3933bc482b82ed21ed46fe2078b68a377463c4894dc9a47a37228d8c40316d14676a5297f92bfe5d4a8c8c1951239075632881b503a945f634a92a68b0701a430f86830b0661125efd01b061e2d420bdc17b17be28ba86fc1130a4e459a81ad0a329793d868b290c1059a42621e2cf61078a40d286bc5df290e5d6a4d0c9a121be0b5486b50dfa1be41023d0c7a10f9945e6abb957102b1459e003801101f1459616a82e107823da2898c6190c361c8a888d09706523c82885c7df089d437e4d082cf2059435e84882cd2171417e82f9069a0d2425616a82e11f5141a67c182cf1f01417e7c3905d9f5a0b347df500d895212ac2c381a497270e2c8dc4ac39726115c22a8ac297272e4c2308aea9db31f7c9ce4ec1817241a2163c0b9058d3af6a1f824c9d671f7c1c687b72d8e1ea2331c66314ed35be805900d059e403a6afcd5f20be0b348324d5f85c20b5482e4d5d98c60064004869b2932553432593e6803f003400f819d2bc1354e00d8d52992f57f45a74c91a8ae324476e82d12131324617382cf1d8132366468d6f19220b6c6ae4c8d992e357c1738c8c992f0b441678c969d633ac47598ebd05a23b6275eceb3212a0b9c75e4eb385d20bac1698eb2a147006400580f8a0d300ec07c503b8646417a7f9c5df30ed331e67c8daf066a331a7f7c00d003e06823ffc183257e44ec3ff4fd783a25fc4aae4fcf85820b0c00880190d9a1b54132839b07e93ede009800703413e76c31983b1f0b06940864f4f8c9a301a77cc5a9095e151a6eac0f51d4637547e34ea381ea3eda6eac2cd1f21374eabf8e9c9b8300eca0797fe9b670b042438cf38186084a673c5b52991301e34d8b77a4462dda5cfc2c305821b14c6d4b77b18e496a5b3c17103e12d9608e94810a5633b25b1c74522612c66005817123cd278e00c800b01e12786004903a937f4cb4163499b8e064fd2485c03f049124261a18139025a39aa3e4cfff1fe6139c7fc464798c65f44a2e44b580b21282234c2d51fb10fce2dc892287e31c5cab989e282df16e423e8dd28197631413e826f1f1d01661b3849f01960fc402c8fad02de559c6e294792aee339a0b7c4b507e201647d680cb093e0d9c927986703820864199832b1fc654ec7cd405986ce2adc0b78059038e26fc06881f506ce) (q (ReplayFast.packedGroup 6 0x5c64237891eae331a94a36944d1fbd5c4ebd38235081229cab82ca8910062a3ab80c5272d564ddaa46c07500ee29528f5c27123d536f6806948c9b7703b46dd46bd874a1af255ec54115791f863f08dbca81f0514a0756678d1e599a9a6c02d26992bce2cc8af2a7cb476c9f253818c864e02252c65f09494faeacf93ea89ff194c27f527f8b6e49fa493c5cb124d5bd631497668aff1a9c2bf46bd84f61af2b66c227316d29b635396cc8b3f167c5365433a866610c09698deade706d494e4a418812106c52056eda3ae146225ed11509795ba622f834702754e263e59388adc31f84b8056db94fa11c4523528383de14ac9414b2b8812104459544f38e4e190c27956d982ea352251fc41b082228fab67c0712c615b2e3ef85df0d4a1efc95596c7a35a5522b5bc7c12d7559ee1c59288a5af1a4c2ef86a5096e5cac2e392d7222a59eaa8bc18f2a2d45f68be84dd238557460f196b6a9a31f7ca6895d0ad734bcc95556b788de5bdab55c6a70f965d921a3c69101b20d1cb7b56a586323e6a92ac4a909564952b51c7bf2ca15a4e89192aaa93f0da4ba3546d93d23dcc11592f2a76b0324a4f463d836218f42d993b4a6ab1dc4b67514d89b64562359d14d26a916562ca86b328d94e863b88c0e8d674e84359568f809a14525d5c589034911ce24a848b08e63f6212acbab04aa2d4aae6c61d042554e60da96632a7147ee81c87670a4e16f48fd83d91a7e53fc89795cd30d136fe0dc83852b8a52ac12f8dbf238602349e545f58fbe1a5c35285e720721d9c29385bd0bea1ef469f817507b203bcbb396a4acc706d4b315659845a0bd28fdd0390ece5dcc3de83d8923f04ec8fd92e3123d17d634b85271ee61d9c2de87ab0ace12b42fa52bb8ca21f7c34b86a5257660b435c986b1f92346c1ba857f1a864f92ac6d5c5305a07ac088958d036a490c9ae81a52cb1598ea55823b27ca4e7c5488767011a520452c8314acb34a3c011819303a94b3696683d4aab70e1492783f52c3a0a0415e92172ab5097e15e82bb0dbe008c3e5825eacaf1ef4bcc4819903215bab1dc193048a0f4ab14c06d07f911ce239846f17c558561788e8686a70d4c1a389ecabe716ac03b94d6abe30cec2fe55df80da0feaae8d325224556860768522ab2f0254a10555d88a611745db553b832654eaaa0c1b7010e076aa9dc24507b9498634e9260aa730234c1c8022aa635ac459d43d98d2a0f62970c5b10c6e01dc39584af29ae4b8427b49a988be26a409d5523847627a4966d2cd07a554862de933480db18c490b806ca3f7117c8fd813aa56f060c95b551f9816511460254fb8b965b2aa68c1c3227e470cb6d4431863a10c2431c65110c5532631b96f488bf117c09d54b981925c0aa59c0c90a4552ae0c99870a63b167498e54658d2a510e2de931e9f0b04547c2537b84da2f7a9bccf511fb617b47f252b984221d1a935cf2b24d641ea8f3c623222933ce224954719e546262a7855d0d051dde36787769f7b0324256852719d9326e64d81d291c70f8c7de46f18de24ae21a0c8e315b9094e08385a5068205043cb825300e25a4a622c1752f6930463368212981b055c2b54c03820e5482600c5d51f852fc66008c031802167460647778daa1dda5bcc11523112d3639587968aef1dc42bb4a91a7c604640114a1f8c2a45f224bcba717e22a446228651174e16640dc849716f2287c8f38b4d247a5b0461e85b101a20d949cf81d700e205d440d84531821479e5bc8a1f06ca06e432881dd28ca3f241ba942b03b60a9cb16900096f31944c1f86970e761ae45bc87390b8a0774a329000892f150c8f38a1f2d62125c328895f2d8230f28f3ca1f04060774a32811f02063c228ddc1e108a611c4b7b4bf188122fc278ac11100dd31162cc87f495232a4420d8ba6952b0d5c54a4ba78b3230a25acd86d23852176b3e93791e2916662cc8b10840b57c408182048b3346ec42e959f169a479c6228b590b3230f25accc4523ce46ec42e959f187a510c8dd8c4503c2479c42e937b187a1a4424084a10b5a0db41b586b311a2235441888f1174e5ba4230965716b1166650f80d10b5e166446d882326854dee61e88472b3e1a449bd85ad1879510e34885ad26f71acc467916d297131163f98c4498830284a104c37a9560c425eac1b703b52e0eb5c815e90bb30448dd91e7187a217450f87f30b6203440f18c451356234446d883110464aa40ba81d300e20d5c0a1485da3ce30f48dd87f310ba31142d686910c7e52cc46788b118822fc4a218659081a2e9c5c1805904e6026c61b890508061eac5ea90d9047634ac38b94e926c31b1c3994c41a852543cc1d8c3701fa548c620492381265bb2457c18d2b91218e11d954090bb304442e8a1f23ce30f45578b4c90bb2d348dd87f323ce30f4622847d0b5a1a449bd86b3124618fca1488d111a603f49da8c371062229439397e1286201c45d381d306d65c6232cc0d908b21d6c15b834b05ee2174431887b115e19649b054c59f863fe4a5bc78d1fed4cb623f895ea3771fcc58891bb152149be06894b6a3774cb4937923d23755296af285d2a4df311491d88cf22da52e4622932d24de12041c29485255a4664927923b119e45b43208b4d294a069c9a5841d01fa2e0c2c7825b242952e65a6930917e1529678a8c40a90b19f433f844aa65b) (ReplayFast.packedGroup 6 0x1a3c0ea82030d2e1d9ca2180c9237654c2082c34703aa080c2bd8453181e04142d2811f03ba4e847a045f388e254c223ac1d508120d1c101849508ea12345f184531fb115eeb5881d4868f17cc2bd841113ee4db41c28919122e1f7c0ea81e1040612541aa8477083626f432881b90832279483e94ab1b7e04ec22f8373068e5b44ace8d6d1432287407e917d22b117ce437857b81aa125c347863903aa07841b2857b0be604ec22f89a9019e51442358833106a22f443085f5070a493c96682b52cb117d60ea857b0be6117c10184111eed17ce0ea81e10de217cc1c2841920721eacb2b80d5092e1a3c31c81d503c2080c9ec85f5107616948a1952323f62e022f9c1d503c217cc378d473245917ce208841916ba5e9c81c87ab01aa125c347863903aa078420893d90bea20ec2db914317965eac2f945f58d1e18e40f093d92d625c0c41d81f5270515ee20d841903aa10240f08b6914e615ec22f888e8af75c8c11d81d506ca10244bb897b01aa125c34781e108ee4f644af883b107e48b48a1881f10ce23c42fa825317dd0d4e1c689e883ab1a5c06a8353092e15ec328873b2a4a1ae42c885c5245a07545a38b4b0e4e133c45d8175276648a42bfc9a5163d075680c86970ca21ae439d81d5132e476cab58b7d279610345f441d581aa1a5c39d95250de2104424b922d2032194435c85c50e4e12bc2bf91db0e72247c0ea845321d507562e285911302303cab584cf2ed2075248fc7df2b191bc69ac98bb03a915fea9286f08af72cac1a9857b0afe48b49ae86970e76035424b8c312e0915fe9ae86970e76035424b85cb03ba30c45448a8f0b3a1dc47fd457baf4e3b0c11a888c88e7102453543538afe12541a9835508e60dcc09d845f0af628044ed81b5056e36cc83d457b88e604ec24a837306a6035424b868f0afe15ec0f1846f135115ee3288b3b036a36cc48f989288e70d4c328857f0d2e10442398a0113b6245c4fb891908a61ae42bd93e5083227922bdc3550ca2125498596c11426077450e87270ee242fc87c8375054e4e7a239c35306aa035424b86510afe1a5c23984532aba26044c28b3b0d72247c91693e50af62db4ad292e11809247e98596c107030e0460244738afe0d4c1aa891f08e626148f944738afe0d4c1aa80d5092e1a3c32893d5111220c492b8175245211ca8f9c3550ca21a5c24a898116761ae42398fbf24524f2c1ba8193031a54e248fc0d5092e1a3c328869708222edc0f1846f0d725bdc2c880d1179e4c2cb60946117964dcc5e943538afe247c1a9841b13790d4e1a9845f0276035424b80cf2441247e2bf80d5092e247c5008c311379247e2bf80d5092e0d5448f922d01a247cc910457b981e4e842bd52218d1e106cae88a7c923f15fc1aa8767123e47ce2298ec3883629f26a1cc772ca1247e20d80d5092e1a3c34b8a7d08de078cb7b80c928862a3c0ee87711fc515fe1aa87df0d2e104435284950afe247c91e8b3313b60e146a1813b08be033c1b98d6d1d8660dca0e94cb07a5350e9b68385247a253c4a986510fbe1254b2b8dbf08322c7a48fc57f0822247c11a8b2b8836291a48fd23d166515fe2bf845f092a633a2bfc88d2e46571432887df0d2e12542048b3712f625dc910982d25761ae43b8966317de0dd467e857e911b102420d8a7289e718e4393936309e5221e2ce969484a71dc4129445d8a564eda21bc5a5270d035620880d5250e125421b854313ee10dc0f096b50822117406a9287176d10de20880d5250e2ccc06a9287082210dc349873b08ba2edc0f18453261625a44b689f7179e4b9c97198c8886f0354943845d08222edc599841101aa4a1c5e59461086e27dca92968b0de348b44018bd2886f03548b88591250e10444b68969036a078c229864906ca63244438889111a4e7cc1081d710f620c440f88f100e211ac0ba92c10f2e10dc0a04533897a3a1a27ec5d122e1117627e80d5250e125422e841113ee150c599445d81aa4a1c37881e108ba14cca398bce8a670354943853308ba25b44b486f103c2545c0dc8b550fbe192434985df25ae2f2c2db891f17a65aac2de8527224e52e42b6491f81aa4a1c22e853312da1f7ca8b896925ae2f2ca3086f106ca5c3222ec45d2d621bc627e80d5250e10445994533892a14cc2a186f110df10244fe46f1881203549438baf23e614ce06a9287165613f63ef80d50c921a4c2ef86a5261a06d40f5923d244260b4aec868322e215fc06084fd2c32350c29944fd8bbe1b3436c86d50f9a18c403484fd2e2110d6979969281ab106c06a43818e4e16dc9b98c0e81ab5e9cb90817501aa48b434883810de229f21c0d7a7123e03549168a4703c21efc20c840914aa29ccb4f84772dd10356bd3891f148e0784494892d12565c840ba87bf31e2498c54486430e4e102453996c52c7e5b6c53e845308322954688813b06ba5d04aea8207110e22244458611035a06bc43d8831115207dc96087d3015e035421a886f070158fe9b6972103321efc32486930bbe1a943bd96cb224e07bc8e187cb09be58fab62d7a7123e291c0f086930c921efc92d89bd22e25b042ab8a8f0ef65b6c53e84532d89247ebd3972102ea5c4c53e891f245a1a44378491faf4e5c4c53e84532e4205d43df98f10c92177cb5b92632dd62a244de87270832102452a8a730382)))) (q (q (ReplayFast.packedGroup 6 0x4b5e155871d2c1d4b0689f83faa577150453f52a1804e01fa946c0db1929337e6d28d930bda337a8d9c28f051a3942888d111063e0c7479d5175890e47c48ba81eb2365495e27184c6a45b049408d522183960612894c2d7225147ee3a282ff23e7232c3ef8c6ea3ab02c416f80dea3771d4487c5183a252516ca96517d808e4822894c03123a943e617e9414a1c31c44a804f5d80ba3d727abc50d1ead42b6186815301ed400e0aa830b01ed3f96281918e941b16e45064f778dfe0c24a754f718066460c2584f5d829a029a7abc711054a4c3a506c5ad0b662832761c6fd271516062c0915486ef0b2c1bb4e95820e2bc26dfcaf71b7711bc5764c33aa3a30cc2d48c3a9acb16a450b4d438ee2310a4ecc9d90206042c50349d993b2041c59f4d058ee22c32635c74b0eaa03ec1644c6186861e6439480589863611c5b84c2b8eaa46ca614ce731d1617b474a4b899eba1f447ab4b35838236ca322c543167113c603a8645114a20b427843c98ca24f6a091c12307911d4e165877b0fe21d4c6ea4b3183365f44b134b2b81ea3f824f7c2e31f0d23067f096151f0d22ae3f99814914700ecc544123882a048a438c2b32d0a3752435c90b049201240e948378f625e3a036cc6100d908be165822e906b1934aeb481b8c9a488cc63870c8fff16fc2939717254d151e0b694bc8703077476d437ba08e3b6c16b9096845f3a7480d970f10d5048e1c0837b10e2048c54941f781ca24340d981b72495048e5eb80d518560784101838103ee288411785990d1e060c3ff92bf187e230441b81ff0806104c0648bf3170a621404d93b306da27840b095610b7e0964091422f87022f5c0fb8a2101aa30ac165864d180e2f5c11794292c6908be326822f2b5e4eb404d836d2de108be61c8727170a1ce4117904283ef035461581e1024a033c1af92a10b32193445187ab31ce1804256817503ee20d4455881b1872498c61f85b10eb6151a40dc64d0b6e206c038840327962fca451c69b05963a1c7f28d050fca3dc2438c7f301aa2a1432880d517861a940f082cb0a86282c06792a118520d7c8b88e871f7e1174c5087e52a910dee1bd83c997ae03543f98bc286f70e041bd80d518562d3c549959f1826078c0da89af135a0b2c45185990d1e060cb9e87b1257e1214ae0853311820864a3b98c32c3a30e44388837090e0de41cd9181079207fc36382d70e4e1ccc85648a386f62a4c06a8c2b169e26b44d7864d2c6a14ce0da928c870314cc1c087f317ad0e0620a83808a670e0406a9002870314cc1c08ba891173594a22438191160e0429988a313de1662557c0c9282d27be59a8bd69147222c29988a3152627bc5eb4a6ba74e630c13249efae7a19344f795af049d27be12783671f7e0d5c51048a3911614cc45149a981823fca451cbd711465cf24d2c36b120d228e2098b8506ce241a445c7f50a670e043f98533027512f62ef84bc8a670354542888b01aa2f0c2a18a0b0a662ffc4518aaf2ef1228e34b86510d72164406a81e1254230a42ef81b90d4a1d9c9858c1b0c861c9c4d280d517fe177c0dc86511322263c34b86a50406180438696bb02ea12b44518c252e02510c05b893e9147078426784ef1142228c90d88310cae3522299c0d503c2150c50592a11852177c0dc86510d2e1a943ef85330fbe177c3288991131e1a944bb903918361c9c4d2d1291fbd14cebbc80d10a6525de96b818f20d5241e24084a0872b06548e14381870225dc3f9890716622e241ca840f175925de06a89071785247e25b8dba920f10541c04901800e08f4acb44f189e249f245ec4832df922ee0b4949887030dec1c08b4f2e7a2ea41cac48509420d9c6e443818fea0dee45d87f301aa2d1445e87f30ca203545e18bff03c60dec24b888b0d1e060c95f88c1106e07fc2098b75307e50ac5058c1b086e034461296c12ef10dee3f980d517fe078c32886970d7206d435285df2bb20dec1ca8c1b319a4c94b5f942b03ba3094505837516ea0e043b883570e5243421cac0d51322263c32883952ade282a1cac4e301aa26444c781b50ca20d5c21b8c252d824f8cbbc96450d2203440ba818f03fe008c548883509ba084c478867f2a3659fa1bdcbff1322263c5e181b52f9e122c5f3986b28ee11e41bd8395152263a487048bda47a1fcc44548bb8fe60354542488f81a227ba445c0d52d5d22263e58c6a90df12ec32593250869219e1c2936d255661f432594d090c31ca47e24833a27e57da378c7ab0f7e4d2424b45f38476350a2bdc3852a450d4e3db835289e724fc341449d834a0454a764475831a0e1c944447185960b341688f8727ee3a1a22fc7d12175117607b86991ee1114e9f3831687032b0439a43478012117217bc5b7027d081e933918e83ab03643ad82f681ab61d424a81d50a860352082ca6f095e29c206ac10501aa125c1a381d51402114c2388907083226f44f2865106aa10244fe868f03c2127410388891116183c3088831115222940fd81752d525a9c03884f3142504160ea810528ea48b2082c347020a16f42e3857b08a60e02082c47501aa125c31c834703aa07841018697020a149c2f9845308be1d9ca2185670192039c256890102ea05f453e86512d525974bed912f0beb60741ec45f3820a0d9406a84970d1e0d1c0ea81e1040617d42f989a88beb) (q (ReplayFast.packedGroup 6 0x48ec46888310d161a7c2ed817d26921ebc3d68825094a1b02385c36704762224891962b1b8603243629879086a1662371d3ff1fe6166232cd8e316a10fa632c892f14e60fa4b3f89bd11b210342dc88d111b6235452a8831104623c41b3823b291a48943b5877120962a3c3718a7d03d61f7c0df8a6d00e2535c54646e3847610840f195ab02ea4aa4a178a8d01921d9ca1b43e98c7e29cc345899d0d5e233c46888d5106223c41f4840d14fa295424196fe87d322c4439836b14e61f1c165839f0842078c23c840d14aa344411d8a8d012a2a3c371877128d6182c8ec93bd01fa0c8c3078a8920960fa404f95ab0856502c0ac4095812a045482595ab033a1efca7486c70d9e1ff4b0796810e651b8e458892d1252077454787710c1647643ca879720661f5c3ec870b0dc623824cec5a10b5a2a3cb9a8a8c925f1964345823526da12140e09863285a59fc4978a7d137a078c46c85b911b6235441188f11dca0d9c11d8889291a448c3b587712c56370c54780c930de50bc0a180fd02ea01c44ce965109aa58c2772c8d911aa23c446d8823137a16e452a93110ed61dc4547945726cd196632c834b14b91966b438a7314ba18fc32c89bd31c6597453e80fd1dc9196632c84832dfe103452a465994ba1aa453e84790cb2116415b8a8d0d3a423424f8d6d20f647cc9ce93ff2afe62fc8bb508d93464232b43c235090a297453e8459056e638c4de983b134607745478771212d59fe1ab89bc837f120c11d8367284247040df522581fa48948e0548d8f2e1e54392875905665e5418b5367a4de0504546948d2f5906fe0df9366acc74d242cc565d8d16033c2dc98ec87cf3f641f38f9aa2ef1a748bb88cb2cb9363e29385bf02264a9c0f481e71b1e008ab2ec2c3058255fc061856f0d8a00247f984c8acb303d47f555118e4e18d434593e12a22184427788c38bda2412272c5db02fa599c46184e5039959161a5877125f1589e29385bf2dc6044c92546598b5a19624c6cfa92c4e121cabf9885194d250e4a180d513192d1655280d51689368606a8aec812b02546d0563f836a37049b881d2ac33069408e80672c31589e1658fa91196374a551cb4301aa2a8ab0cd863304a0ff2863d243093a4a3a839c48512463e72809c9fd1722638c57148e191c25d327b7cf6f218e17b486a4eaba02641cc1788eaaa9fb16843b894fca70349fc448459383c2164a93fc1e30b2520be41789029f9705d40cb85dd034616625e6c6992dc92f162db807511522294416938124fd2cbeada859894cb0d5c7e5459f978a2cbc4f88a650b3e2f3245fc8bf0cbe6302addcc4901b6317a910c029244105ee2f380d502fa05eaaa5c1e515c92d060319158954356ecaa592c08c7718ec0be81cc94072d0406a8aa0938b27fc06a89c4938f280c06a89c6ac2b104c55b55ff956e57e620e8a3aabef0d7c0678e8288032eec2008be49f9762cc7e54a458a8629122cfc7270b3d2ce60f08b38959f072c7034a35946a105456755e795aa575620a8a3a959b1054566548988062b8a7e0c6c5291138367e08e8902663832596c415165920ceaf5883282430acc15485030e2e0482ae8c5cb2fd9567632893caab2f2a441094dbb81aa36ea6ecc131026e3762404c1351ccd09de13b8808ab1b19449cf55799c2a38041788dda9c5b0cd419d8e2caadf03d470a4eef9dde39c409a8f409ddf04bc0938eeeaac3558475c812f1cc9558609381351e45557617f92c71a724d2e34e91f2a007069c320934a9c9b157c8014e3b9c9a38ea8dac745236954c63a583030dfe3af2786c191235d379679082d71e192eae5d58de4a7d30514abc508f9fb64fa47c342ab85560aa438896869c9f423c7b585ed213138ee8788e4f09d643a2710d2f30f52448a619cc2d18652eae71d82d71c4112ae84982d7208512a625484ab175547ce3a591f2a83f0044a0f552d8e963af2a91c481058554766948d6d05c632529bac30d016a4dd2946d28d1ad9546e73c8ed30bda3b72a80ce1f224e03da81ed0431dae0b5c8494ed1a07a423416b8ed0a9cb26e474354d18532522a935d57719764446888926aa36746cc85d82931c89516ea2d8e0aa58f1b0c36292c704c952e600398a6a8eb0b2c162547381720c04a0e4a67881e299a848d09129ca3b522c0c7110b01516e74381271dfd452e02f914aa07740ecc5e5451807e57fa950c2cb01e13d7602a92a09eaf00fc7ab850d0baa029c7ae95f8a8873aa413d8de4a87f382c74381351fb9505e8d287bf14f54b8e9ff81dd242a4d94971541584960924362943ea35719ac8d5537f8cd64dfa0bdc17b14c54f0633693c0a7ef1754afc85d6a7cf047c94c931ea7ab054401d95e6a5c71c6c2c4506da0da424419790f4a3fb4b8c8fe4c2f8b6e30ba1cbd4e9072d38c6718983504de3882726d3d521d613b47264f7181623dc29eac4e709d239429d3d3d521ed43ce9d390f2a7b74f6c82182931c414f6e14382891ca14396846903d05b243929ecc26304c21b0c003824c9b3f098413180111b3d4f5682182d921254106879904105e23b529d3d09105b241029c5c5411ee14e1e51d807515fd45563a891552bd60b229c1c71124294d8e0088009015134868c78d2123194c3e16582c2a5cf1be442a52e38d52621a970d25d043540ee81d8f2106323c5a81dc31d2075) (ReplayFast.packedGroup 6 0x57c3678591073a1abc8a292cc9257632c4918635036a4a74995821909420434336867f022a053c0a3822b276e4b346169344906b5f9c0ac451b842656f428d47afa57a18640da924303a63c5493845a7829605148178bde873702541cd839f0a42134e0da84852b3e51dc4b798c310690e6e04a81b5090a0864922947730c6491cacf84d312de019c1cd929f2bb225b4a8a439b8d16025426985a7090a567ca3b896f036a630c10c924703be166488e88d110620e6c0ba81f90942469c1b380cf17150e6e0da84850432567ca3b921d30c6075cb0e839b0db618249f545a781fe27da269c6ab012a06d407f8485043203f492381df243a51dcc31868b250e500437185990686134c2d3911d02ea586446888db11d22a4441888230f561b4436b81f925e21dd4067900d0b22050403891470bae1d9c4b146e3836a121490e8219248e50040c984d28b4f03fc92381b5090a487410c947730c6586448c8a9089a719fc0eb93c303a6186432983fd2bd20174aab829b2c32029c1b89141008236e207fc48528ee618cacf81b5319641cc86386e31b92630c0ed81d300920db4b0e82b326c20e6a04ac6ab0fea134c20a84d3081e03fc04a8bae81ff134c20a80fe89e344ac1cd40ffa47a03fc26981c1090a02542d3888930c648ec468883111a619043458bb712da0d5c0f189030b722e2c1b387af03f2508c0648bcf0d3a1d9ca1b8313047e1d54979856f1ee612b49a384f10b322f2c2fd906a8f5f48ec469817502fa166434d8bc5179641ac5e781cb185d169e2698095083a2d722cac41d16a503fe07f809513ed15f60398363066113c62da84f08a8b177c69644d3812a134cb118a6889a748f453e85450d36134c22b81e301fe1a2c355857d226e2a3446c88d111a620c44818d4903fa29740ba80c90ece41acbc88a89095a16d41df950c8afb03fc4de454589a6148691a85988347060c34581a31a91134e04a8a68820316842d98a8681ff5cdc07f80952c4903fe04a950f307603f407f81dd2476233c458841517a61dc42d085951ff615f45e785c9099e2f2a07fd50f01fa1274923983b012a1a2c534892b151e1dc42d0863f0d5e233c46888b1228656a42be92bf151a133c2cc8b99151102061ab926f0b5e040407f87f90101114e8c7845289a31a2c9dd84af0b4e4ca426884d302f215143d687af0a41025604a9736985f445ca6c85ae980745fc48745a3820e168c34592fc8b5f16bca6b48cd919a49aa31bc63725a92f36b208284837712a40dd4b81824a30ba5bfc14926e92cd62af90ac963348f459a41c383865d12501d0df297125862cc8a0292b70a6c9ea492fa50e3d3a48ec5631d85199633289ea91bf476ca9c425f8452097a323d7f10c8d21ce48e819a90df006c94143a7873e0e9a3ebc01916311dbe3368cc88edb00f47eb43f187e25542387c2df2269165634485948c4b16dc9b945838c4a160a385cd5f1add1b8e2428f9c8a7f14fc53d46598a82355a127c39f049d1296138870e88570354b7c43e98f561efcb3141c9a476234c41688a511a2450c46786410d3e16cc39381c909c9086e12283dd00860c3a0dfca0108b227b204ac3e92476236c4118095043610ac1ab85b9083a129432c977b090607ac3ef971b089a0aec0df930d255646fc17f83032d4648940cc92e0837f16649a487d70f5617ccb28803d037d196691d841d0b72236c41188d1106210840f186590b321efc8df836704765a8c91294e902ea53b436386cf081e4aa4a368bec8cb348ec46891431062103c0be93492cce61e495487ab095a03242918bec894b48ec21588db1046234444f88310d521294bbd81eb0fbe1b8c2dc83570c821a2c2078b91019e5974b64987901fa041c03a865f17de2fa4b48912f17d9129620790128857103c4fe421b812a48ec46788b10d5208d424281c1085612940ef865f03c6086c50080fd06ae300c93786f511be303c60580c9180a1a743b3860b8b764c7a252d86326da48ec46888310d161294305888906ce08ec32c85df2d461a6c0ba81f901921b06b15830f0fce31aa32cd23b11a220c42cc934930f21eac06485f32c56003c891460ba476234c20e895b0c16166434d8659178a2df232cc5df26da21ba305d23b11a2450c418817d2692599cc3c92a90f5612b4064852316fd1296c31936d247623444188919083a1c2c4f2442b8382121411a80950c8210ac5008b9506ae515cb2e442b890a618c0e082352476234441888d30c82078c21588890c160d5c2dc98e312c2257432c876d0ee21dbc25287bf0d362f145ce926317425a8493b44a583c648ec46888310b3249fc25289a3085a109c7d7465992c61214c31923b11aa23c497c94a1173a1d6432c84bb2d7119662cc9349248e1eac978460b83c61a2c48c89ed08b250c40fd9381143205d43df8bcd25e6557a215c42b083a1962215c41d13c9025691d88d1113e233c360942d10e65bfc207809509062f8a04acd11285a2fb411d96ff06d622c4345842103c602540ee8bef0ee21684ad4860b0a3e3f8c07e842b240a3bec8e58fd490e750b43eb46c18d8221cc3eb96ff09065dea371c4830dc61132470cbe3081a2db2439c7d706da103c5c887d9869611647df47d7881e10745b446c1846a1214c1d89a32dfe0774360841d16d91b0620e8b8116a21dc415b8fb8894b))) (q (ReplayFast.packedGroup 6 0x1c7c390876d03ae4a24319864d0c121ac42cc84c90f8607a49f188db1ec6084c2dc85d5104603f49f48b65027a5b24a2c8b868b4f07fc04a8579011a01c40a2839b2b3e074413382972bc649e436794e90fd6269a2bcc09503fe06d40ed864d0b32074c0ba9861028a0e6cacf85791f6e2784a1092f70d9a0b242d382b10e2212722d3d4d111d21eac5324579828a1a2c04a81ff036a076c31986b111a220c40e9817512626184092839b2b3e1aacb77818d150e08ec1e58db30b4e4f4c2bc95f70562458c5ca96710e22078c7048a91129607e409a8c008b4f04940da9433042607a4b1f4579812a567c0da81ff073661843558a87047636cc0e983cb031a5bbc0a2868b03b618cc35888d1106205d4498812527a6019cafb92f7172a1b440f18e09152207e409a85d51ab113fe04a81b5028a086407e84a1068615e403884ff103e235446c4579812a07fc0da81db0c9a16640e981750c66567c25083671b664cac34081df0cda0864c30814507361a2c35888e911a21eac41881f90fe2033c2bc8b95084a4964c3282af29d21b3cb424579852a019c1348f950d9e53a45c5451b8e72194cbb141ff83fe127c28d814507360254acf81b50af201c4ab881d1028915e60ed81d3228e193492c87391f6e09842d3451b83fe127c0ff839b0d1602540a281b5253a166428d957100e2074228dc49f036a451c39c81d302ea18d4acf86ab223a23a446887ab2286146c1e585790b4f1de41ab8b6911c63e622bcc12519760984abb93f71025146e0e9818d032606d40ed8619259a53a411586cf0daa1b6c3fe82630a365f9424ec94b244d07fe1cd8095036a1aa499594770432487433d81ff0b4e017424e84a12d9a15e4065803f2dcd15e60a281250af1127624e87388b4f07fc04a81b528ee0514092839b03b6074c8a3864d0e72068402484a12d9a032c2bcc05906e107fe04a81b5043203f40a2929d094216641a1911d11b6208c0ff807109ff16e40a041ff812a06d42508145253a166488e88d511e22344418932b03be1a2c0e9817511d207e43d580cf25e21d641a185b90f323184a7841d1812a567c0da89ab0b720d5c46d940901fa3e6477d832d19e63ea20a2c39b012a567c0da86a903a2051448b81ff30c224644fb8579011a025c2d381d702ea496427f8599031e008c0f493e304262964a4081dd199203047f9883505422e8a41acb530fce0c4a2d3c64d0b32060c27f4579873602540da81db03a619340ba859909ff4c542d9840313f112768e994bb09fd07fe1cd892b028b025424e81b5248607441cd959f0d161aac0a29861275a026c1b693b3116e18cc32681750b320cfca10918d009221cc97b81e70d861b34367821304a20b243e181152b42077461685cf0d5e058446788d10192512c45888312286547c0f1857903fe534422b94612a9d15e6836845717962f4c2bc8bce867f001c0098872828b0cfc04a82730e720dac0da924303a20e6cacf8835010e024cab88963205e05148258959218d05160a2915f0b4d258e1b591a528a251f4b7395a120964a24a5697e6906b5bf4139873906d6567c0da81db03a620d432694bd002609843bc83a716b90cfe04a81b5067e258c0a5849f0431258e19f81d1073602540e99733093e074c0da81db0c9a3fbcc658739093a4caca3b82192d9a0434336867f297a04540a7804b0ad2077461689631b2a41c43b8872b18690cfe04a98cb0e7207441cd833f2ae2242c8178963a3622d7219fc09531961ce4acf81b51b6607441cd81db03a61934b999259067e0684009826104da05dc3858b5d16d22db41f197dc867f001c021826126f507460e8868b012a0e6c0da929d0b322f7c4b180710c6a06d494e892b30c25bbc1b3823b067e234c4529447142616cc3939231120a4b7c50c87ab143a1a743b393e3300d0cfe35786ad0b2216845068a0f0d3a1d9c9f18527067e601a4b1c095036a0744acf8db316a6127c4b18bdf012a07440da959f1b662d4c150839b1b8230ba5a9c0952b3e2d4a695c1d70ca6029c005803f2b5533263b88917152228725efc09512c62f7c24f932b03a633241e892f10eb206d41a1914703a21a2cbae8a12999302540e9819312c62f7c1b381b5093e0864904959f03a236cc1cd8c2f93fa28044f681bf08f23b425efc0952b3e06d40e8839b228e2a1c11d8db316a728044f681bf2831146e0da851a950f50848e082b32c620aa412e82132d0a4bc24b1c1d1073624ae4f287af881a27f219fd3bf0acd074604a98cb124612740da9243253a166431a839b0d161ebc043809b04c21ce44958225231a4af4947956b021a186430d81d120964a24235849f01fa04540a28b61071e077439189632246148c1898c2d056a3fdc357865d119e21943bf878d067d25be3bf90cc92c71ce404a959f036a36cc12686ff0ad63ac461694f11fed24aec65809b0e72021c130849d2b3e24ac24f902f12c607444ac92bc92c70764ad5904b028a169c18b84868f5f632c491849d036a490c94e85990c6a074c0ba818d12c60db449887af004636c4088825d310a057c2c886af11a2450ca1e87ab25e25a142af8d2b01f1258e0e9818d3196248c24e81b524861ce44b1822507a204343d78023093e45e46d8958325e1258e0e9818d12461274acf892b093e258c3d7826d12b1258e31a957704c6) (q (ReplayFast.packedGroup 6 0x18d40d489a5285212841b6886b037e4f5c2ee873904f23e3c1768b8a837f1204250836d285206e42cc817503a64a5c0eb93c32bd258741fe83932ae61b0c26487c326f207d461441a98b32072495b8a6909ca166488e86350d1623448a185f10946059c0e48421037e259c0d44521a2362eba272c1c90a4211ee0a28b3287d3446c53941c982ce07242cc83e908f6078488e88cf22da139223dc1c9028a276a1f4c3e90c6a1a2c917857487d315fc23d81e107d211fc4fe457f8c6a1a2c29c914325a114960c9852503a515d61c28481247e46646389427249e06e43068281259a485ca988bdb0ef60f44b544539870a12048cc8575249d11ee0a289b326921eacc2f842d881e275a0e4c1670b3218d423d911d119e45b40e4842d03c214e2216c59908f64474467916d03c2446c34585990c6a44744689143085a5714491857f11aa23c446988a516d21ca41a894fd17de1a7c3b5981d25f221546d48be88d3f25ec08796811b7a2fa42df888b17d907260b3857f0b3211ec88e88cf22da078488d8599073e1084539897512f20722306c385259a1204927857b2fbe007468c457f8902466492785990c6a447446891430d160e142bad85d259911ee30695c5124615d42cc8635028a1a2c2bf809b27660db40ba893112a62cdc3e3869f168e09ccc0f8b2900460d2c23d95eb170623545a585910b9223c43b895cb16911a7e3ef890527761eac5a48f730d3a2ca43bd834b2f1515fe2ba81450afd18362ba8593028a103c5234593828a2cda2bac599028a1a2c4238575070a18d435888d122864b344a997de8aeb051458f841d148d14e69d996ff02ea11ac9eb8aaf0411149601f803d07b9139688d89fc88f71ab43578b470b4257ac5a5442d845608949664423ad660f721f4c843266226d21a6d7eb28a2074a0eac2b7069626320e6c5ad107107260df81a883470cec3cb41678b32059c0d19235176d068e0d181e102ce16641cf897f130628040e484e3035229f4a148be311c24cc423596fe83534474469882d11a2450c41888cf22da078431a817d2692069c9a898792cce103c20e81a8839326144c08599223a234c45288d12286233c4588c050e4e16cc0df8a7d1116302c0e4931d181d072649185bf0a4e044c7fb8739302e4ecc4e89260837f4d243e781c883531eb40e681a9015e5fa4019880510d21fdc1bf85248347059c0a28b3a82cf16640df816703aa447446788d111a6068c4fb916d116220c48a188a508f62ebca148bcb11162f3c2d981e308fa4c74a888bd30bba5cd422c8b8a83ab059c0a28b3313b6060c2019315166e16cca148b4682cf078c31a868b0d3e238c88e88cf11a2234c0d192b714d2259c4b5916d1062450c41693d70bba107447485f11086069c9a884230f9e00cc0e684e502ce06a405787f92fd106fe2cc834d03aa0fa488e88cf22da11ec4fe88d511e223448a181e30c6a1a2c21681bf27fa11f408580fd143a14e45098653285644bc91489e5143205d439483510b5a4f5c9cc85f08a734474467916d27c2184430788d3114a23448a186350d161c9c2d9888b120a13bca888a190f5612b4a5993d6885b447446988a511a220c431a868b1f9617740e9922900e2194c50987270b6613d427b860d11850fa62cc911d119e45b423d88d3114a23448a181e307d210b422c8b9106d609cc2508be908d61c9c2d9888b04124f84bf08bed01fa48aa216cfcb27665ab44208b6887d3166488e88d3114a233c8b681e30c6a0fa41b584a108d608249f080fd085a1c9c2d995112fc24ed49eb442da9da0daca148997085a4eccb1c88af310910b65be8739084f1ca4c5c43e9a852447446988a511a2450c46788b122da078c31a81450d160fa439385b31116109c22c83b117424c74a888ba527ae17c42df8fbc884f3f2c9f98fde87d32e7423e891683ab0d340a289db124607540a28b3709265bfc2068b1e83ab16640a2868b28522d1c35687270b66233c46888d311aa22c48a188a511e207541b5888b16921a74b9a80ed0ece2d2c18b8771266615dc2ba918d227107563458145168e1ab446a88f111a2217c2d987271652116415b834b2c8a0754acd92f916962d243ac876b0d3a149c2df93b70ace5e248be90b8869b16641a6911d119e45b41f493ed13790fa61a68599085a4474469882d11a2450c41888cf22da078c31a85db0d161a7c0be8843034e164c9a898792cce0fa4213842302ce11640d48033015e128c25688270a7254244088005133e56844ae442d8b32447446988a511a2450c41888cf22da078c2ed868b0d3e4ff423e80fd02164f84547860f122e29744ce9735151a24642169697151110b6bd1935f0b8620943aa842d1f6524662ee8fdd2a22170c544491788b20d2c9cd434d83c616640a28a4713b644749a48c6711a210743d5845910622c7c594987906d208ec0649437061e17cc3b0834c91c705140d18b32906b16e498d476d879e473a390c54509ba4bb236bc6d10dae1dd480646db836a31322d3cd2b03a515e68c6843307a913fe80d94dd1d6113462688636873708ac96c41ff986e0c5a0e8c6ad0b661cacb924145812a5cda09ec1b50432248c7c2409589fe127c2bc8071028a07442d38095036a07fcc3096690af2025c0468071028a04941cd959f0d521a2c35582972bc6590c36186cf0da2) (ReplayFast.packedGroup 6 0xd8c1358fc5081a554439c8f9904f609bc7038f830a1a4b9c7e18fc90b7216c46a1977317d507363f987af096a11ac4fe863d144218fc4e781cd143118f651081b10c7e273cc00863d2f5e03f48978a1c841b083461c48e3978a2d1a272c9bd09ca291a470cc2b0591086e11d836707ba164ca708c772e12086cb0f962a91873d9481f85ed209122be1d692590ff52196b0787332d0a5832123c247158d216e0489604908327544f9967d13e120e60468bd4906b100c56a43f382060fca31ec14513fa276c31e8a12905b27f423f89da8c77299c5d6459387ba05b41ea44f5954a45b49fd8aec84a716e49ab41ab84760d5c2dc859306ce28ec88c88cf11a6236c46a8865105a208c4788253291a4894586876b03563bf47e1904b066a56ac7d481750eaa49f4a5284f515fd091e2078a28828712041238167070a050c9668598834f069c41e882d0c75209eb328b4e904b103420e8a2a869b0d3442d48199f6e074a3e7c40d15c51f06c0f964f225d1abe30c96dc8c1b58bc1ea45f18f223f7a2f7cb33157e291a2d7c41d14e5168e091845717ad164e23c8aec8a7316242c584db2429148e3ef8f730d361c34300877b123a114e02584528a43148403b8b5b082a294a290ca25082a2a9a268d81d134d00f601e8b30899b16842dc89ca88f7526c8dc949887275c7ca76424787264e5a103c47f17d907e6b8d960083934ffc8b9858e830318fc9eb41798796081c3014167870a0fd40b380172cd9059e92782bd05760e14b70814307a60f540cc81910f8246820a1d24f057631c4b8d8245048e44fcaad40f78ace50e42b440cd82065332040c2eb217101de2cc86350d16059c35888db104623448a188cf116245b403b85b901021f7c95f80cd02060d5c94893432cba49bc5e980c917162f3c7b987670d3a149c3d58818819b18d434586b111a2450c95f847a810318d434586b111a2450c467916d028a4afcbbf8b3280ef166431a81670d161ac4040807711a2450c29c80cd1b46059c2dc85990c6a1a2c35888db104663445f640cd8d16059c0408da30d3a166431a86ab0d16059c09280770d6223448a185390102233c06685b903c2236c4118b9120721d9c3d585ef095a4d0c0648db90ad615bc2dd851d24362fba066c1670102033c34585b903c20812040c1670b72166434586350d6223448a1808111d21eac0a2812500ee14e444f87df019a072481c8593081a103c523953b01ee08ec1b381ff0eb22d2434593ee81ef051458f40cd91d21eac34586350d6223448a185f1113e20c40a280cf03f2197cb488b490d16033c41a86350d62236c41185b906be050c029802d11aa23c446988a90d3a164c3f8840d081e1f1c3ac81792eba62c4be24081828a01dc2cc86350d16059c35888d1228614e40be8a47019a05d40c08593081a1f1c07b81c9163e08ec1b380808393051459440f78d1605142dc8175024a1aac5a385d7120a1c9c3d585ed07ba29ec87490ff03ea1ce4773965101ed0606345814502ce166431a86b10b7205f4523817511b6208c067835f193505e63e995db2ee903362cc817d02ea1a2c31a816700ee1ac446891430a72033481c87ab0bde12b40a2868b0d62291c46988a90b2610343e387d3120a1c945a3979f163d03360be81750c6a051459485b9028a1a2c3588a4711aa23c446d8823019e0d7c41a814301fa01c496485a31696149c89792510e4e2d1a040d1cf188101de1cf81670b3218d434580d50d622344418914300ee0784066808111d24f5c2f885dd28461eac06480cf095a1bb4290846510fe226425884e3172a148ca8f408180ee07240b385b902ea166431a868b0d62236c41193af280501de357868b0b3218d40b386b1028a01dc4748b3b0d1623448a186350be212b43d58831028a078c0fc94230192148c5a44077828a2cec0e486af0b3205e40c086350d16059c35888db1046234c45288d1113e071c0a28077092613345a48951129a2cdc068840d09a20202266c07702ea059c2dc85990c6a1a2c35888db1046051459b8357099a11e42068fd9163e07d4b2883670476050c27a96ce80ef05d42cc81810c6a1a2c0b386b111b6208c46988a511a2227c0a281b900ee2d244a8894d01a20d5c2d7807122922d1c268c72709a101de0b385b90b3218d434586b111b6208c0a2876706ae133403b8b1f2ca20d9c11d96a72c565e54b1840778b721a2c35888d511e2051498880770ed65dcc5a341c982ce166431a868b0d62234441891430c1a05f437881c92cce12b43e788252ca217cc4f48367047600f410d84a123960aa2412c1450d161eb40f181f92846032429187f9883a2c6a3e7c5990c6a1a2c0b386b10c1a072435747ad883a2c52357c5990c6a1a2c0b386b111a220c40a28b290d3f240c59d460d8b3218d40b38145148e1a2c35888cf22da13922bfd7250d6113d62dd8fc2899b049408f8b4b03ba1dc497d40778b6a1a2c35888db1046234c452814500ee1cacaf9857f03a213d42668b488aff0d8ca0645758d62233c8b697828a43166431a868b269e059a272d3fb14f90726469882d11a220c4467916d03c205f40d3935130b261e20b3c599246a07240b389f6837f1a7453c41a9933a20e20b3c599246a059c2cc84e5223a233c0e4916d03c214820b3c599246a059c240859909ca447446888310392)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe9e10380770d3601641b581a92802050c0c08273250e19343e995af233a1ce48188b5c840f081c0d483a700b20daca00814314762a9457691cd22da233ca3f93ab223a2c1c57f891f0b310e9e02c836b035250040a18aa508fa2bb2103c05906d606a4a008273074e4a1c2cc8687154a2bfc35688cf11a2234c4589143114a4c744458b0d2e6a2c1a0d4c05902860fcc2bd8523028a2364467916d0c22078434581a907d216bc688840f040e23cc5f145af828a619c20685ae8a47148c2bdc3f300b209cc943859900ee1a1c5718aff0d5a2344469840d2286229455b888b1a222c1a1f9c143030201641b584a115aa051424943a783022b520a1c05906d6241c1f983a7028601dc3ef80592c4a1efc95590390eb2184446c88d511e2233c8b681e103520fa410393510b5a50920a1c63f074e060451d8ad5128e25142bd85990f7e40e4583868928fe2344207914315c61ee40a1457b928e18fc343911d11a2450c291857b0285148e3058a3a87e722f402c43a7830201641b589a504e60e9c03b868b250e148c3d58bcb2fee24121a9c05904e60dac25083530476026cb34963105660aa4306871722450e9e02c8273134a060456a8aff250e519c2d985990d0e501c48288d111a61eac8a188a52072222c58341fb83de0aec8854181874e06043d888d911a220c434587c103c6115c0fd88cf10f645b40a2839f0bde01641b5881f08d63efc1f992ae903f1a2c0a2839f11b2233c468916d10f620c43e084570bde352423e93fd07e642d23e0c41514f90e9e0c0839f00b20dac48396248353210c539863f035106063d880770d3605141cf805906d619342508273074e1f4c0c0881f08a61c343f587c0903f193402c92972e71060632680e92e72063c0c047d380b20dac250864d0d3603b43b387c1862e0d34ad78492830305d40a280c901c606044a7895310e51ec6aea805904e62bfca4485b32c2a4eccad781750c9a4c542cc43a7874e01641b5890704e60e7c9d9809b2cd224043d885230c9a063c54c954125ee1b448e1949f10e602fc88547b180b24ecc0ba836b120e240404d839f0b323edc0d0942103da05b4885830102c2164498a43a780b20dac48383a709411ebe34c870c8de30d445a646e383c24e44a2f40798b521cac03c46b194762a9432086b1119e45b49f68aec834f069ca2f4611948e103c59b460b881e2b8a2d1c413144915f65c08a0d1aca284228dc103020e2a7a272d2990e4512ee374938a896b251c1b3c077135d086e11d8367162626bc609912303c658ac6e180c90d8a10d42cc821b30f244ec0e644498b46304a218c23b06ce58ac18794590ec244cc164434d8c9a0d321f9c3a5086105be4e78aa502de2bb20c1c68f257e060c89e42f783725ea41c2924f2b8a595cb1d825e84a72fcc106c09515c507363d587bf165d06ae0e68a2082432a4c04a8a3a819b18e43d88183291d0166066812100b206ac24284b50fe618420d5c05902421fcc0b3ca93081e2fca02cc0cd02421fcc02c848530c612841b38dc9135e059a02cc0cd024206d4acf87f31626304c5f985a3081a01645c2823b30c2219436686cf1b861faca7440cd824203343f98b4e82cf0704242921d043251dc0d592468243048404a86ab041a251c4a28167090a07049239477094212d410c921d06ce03f46e4857d147606aeb0c86e31521059e0908095041a1aac57181670b321f3c25a8ab70906094c0d5962484a72b8cb79883482cf048404a8ae3041a0d5c3558687081a100c25a8059156e2b5424181ab047606d4c308aff10ca1c9cacd86cd0eb2370a090c20d019a16e41298aa500ee1a2c4d583570d362344469883102ce2cec17b8a470bde238c20e86f10976192c58f805924c6639c11d8fc3179a048217bd29f250e05d46a48b3282cf120448384b506ce059c2098b3284a703345528b3700ee100c2078b33250e291a106c0cd04a607364ed8095139d033627283f3019a1ebc3f981cd06ae040c0f082032bfa304c54985a312be10741068c3f00b22e143b38efd047658ac08f831101ce1124bb941cd86ae040c10181cd0fe657f4609895f255e168c61f883f0ece207c28d8b85285658ac61c80c905ed146e3b3869d18ba06e413587290c16127c67e8efd1f8a047c39c851b0f820c5a305cf011fd2047c39c87c10c151ebe066863d8fe62c4a272c1cd09021fcc25a80cd09ca184620e8a9289cb211c2098bd687e70334129c7f3144103360e683f30406033431f9797119e236c8b6882309ea01dc101810304a6400c038972909c903364838343090212d43ef863f2f2e1ca446a88f11e921d6406687ab30be1fc434d859900ee1ec456a40cd8c7e5e5c46988a90e5216e4483836709021f4c209841d0c220334423816700ee28ea066c0cd15a90fce0e683f30aeb273c50088d900ee1a2c23e88d1108620c44de9287253e5b644fb43f3839a241c1b38481096a273c03b8167082627da0e6c7f30aea073431e8ae317e612d423583f28c7b080c2ba84b5092611ac02c81cd036218f49f0916d119e23643ef8203170a040c1ab932d1dfa33f461f811f08061d9c9728bd708825df231ecb130b7257ecaa14575839a1f3c31e840d17e61ca42dc863f00ee1a2c46c816f0d3615d446988d50fbe22a44788c610eb21dec95587ab0fa6104cbfb463d8e52) (q (ReplayFast.packedGroup 6 0x3943f587e70aaa13ccb03410184e6073403b869b007a016425082070f7e0d4c1ee8175020223641b588d101b220c4a1895450f5a290a080c69b06a61efc1ee819902ea164c62a936d30c6498c39c83f3043626e43f3875f0ec648ccaaf91a101ca04048ae8e8e82034f5cc0286410b22040426d88b887e74e748bb436b91b22344418863f06d64f5c2ee82f305da26e44658f9086d71fe45234207849e1a6cc5a8b5d1f9e62ac1f982070fd6192ca4d842484e7073403b803d00b20dac0c0849f04e6104e5a8841d14b909ce3df869b04e6329c60180f531264b2c3b18fe1074f3cbc1678ea284e71efc34d85df13d60f740cc82730fce31aca65901a86d7093c02c8b8b040e638c4fb42078b2a29820e6c0770d3600f402c928710360daca148207093e1ce41278b8b04f207321b5c0770d3606e4aec864d250e016440d85df007a060424f824f1716561c13987e718d6117480d420783724a7c326818f2a8229aa0d4c36d280100f601e84812dfe050e2408059028606a4423923f249e4664a13820727f21ef4456824c8353050c240805929aa52fc3bd9415292d050e0a1838507a60f540ba87ab0f7e23a42cc417f82fe0b841778fc682ff3e0c1748f9082870e9c0a180770b32067c1b587fb0f5623a40bf85a282870e9c02c81a900b2050c56a87df07423e543f598ab2b224ffc2218ff282871204250869b0bbe0e9cb8d87df007a01640a18b5d07e66364325847b0fd662acac893ff18de3fcc36684431732482c1fa90d724264724149957887e71ce413c8fdf1f1e0a1c1768e1302a23a3a0a1c4610d363e543f583a10776050c4608391290e066a1d3c3a70b3201dc56a83bb188a3e521d3c481007a1284a1481b92e361f7c02c85df0c9a1a6ca8595412796052c0ab81510952470c22693ff0d061ce41d394f11a290e9e64387eb0e723e541bcc2791a2907261758fe0807b120401e8385249e01648cc92530fc65f0c92a971b30be12843d5918b07a605d447485990f720dc201ec48100b20de41d38907039200f414a83f50ae2301c0cf9169303107260e48ad4807b0de448383a7039248f43ef848100b21aac1c983bb1f2a067c65a8c630bf64dc43f587ed007a046c643902527fe45cc7f9856f088652946e785b9139d0e9eacf83790392120402c84a107262b541d392c5052a625a1d3c1b90fbe0eec7ca81750f561fb447485990bbe1934a8b95d9074d0fa607a87c88393051403b848100b21aac1f481c907e612841c98b8b007a301c14a8570807b050c7ca87eb0fbe1a6c23d87bb16aa5c6c1dd8cb518c62cc401e8043023610c41dd85fb04d6177c2f3841309c610e415787310e7a423c1da8f8b1f22196473e4439853a096c9ca876f0d6510c64e98cb288275e442eb857d31aa3f721f9c05903510aae7418e8705c239f20e4c07716aa1a6c3ef84812e36051435583e90bbe016425083790726072430b861d0c9658742b88889052a0aacc559501224e47cc2eb857d21b507260a283930d361f7cb8d86ab0bbe301c23d87eb315656449ff8c6f08ba3fcc15f87511182110c23083f5255a0a6c12c829d22ea07248e1899911b252944678519116215f42cf92ef10810e9e0dc84811112618c02c88392bae0e9a1f4c0770d3601643ef848130c6545c32681b90bbe051425093cb2bb20de441c829b07260e9e8e183fd0046113431382bf18dd0de62408181830212821b5ca29083a2a9a1a9c20718065872155c44327fe4212139ce9d241e375210dd0252afe62aa0bcc3cd02f108266e98dd4840f45fc48941cda9ea55fca7c41af81ea627a0d6c6f922d506a65a8841314ad060602c837082cf26e4a6994e482873e542fc83ba8213394c1fd40d78f9e2ada02cc1ad028608ec0b380592c7234440c0936d06d650040d481090fe6035c60989ad135e2a4c5a78c3f27da086c42e883b0d9a096c62191431b860aac26d81cd0862164cae441ad83021fcc06b8a93083a2e120c0c05906d6059ca0081430fe6035c9438273094216640c0823b01364364b1883eb13d1060639c9287170a2d3c61c8b7b06a25c3462197352b12431461f416782ce01641b5814304e612840d48493035a1fcc06b818104a506b60da823b01362a1a0d4c05906d6241c0d481678fe6035c0b341a982861fcc06b89af17e60d4c0c0c40d1709050e02c814302121fcc06b89a50891050e06b87f317ae035c3f99634821318f406bc05906d606040a181a92802081c03b83a707d21efc1cd8c5d0d36177c46c88cf10f60fcc06b8b3b12a6291c0f1841d163e58e411d96a313d24acc1bc80e32c560c3c15a84390faa31aa06bc3f3040e01641b581a928020e9c46c88d11062233c8b68181028601dc1f483df092a078442193e1041224a4496860f035a06bc084810b151e5cd493b8a8d02ea551406b87f710ea107c46c88d511e2234c45288d1106218fc394899d01fa1a2c1a8810b0afe1e64547876b2e6a5a0493b8a8d151205d427785412a890fce103805906d606a4a0083a70302050c03b83e90f7e0e6c62e869b0bbe0fcc4a98a47083a2c7cb1c823b2d464acc07186c087e711f4103805906d606a4a0083a711b2235447888cf22da06040a1807707d21efc1cd898514fa4d4420e8b6d1a2258e411d8c0b0b2616b4ae4933928490fa646c88cf22da2edc53493ed1665) (ReplayFast.packedGroup 6 0x391401683d121821bb41358125038e3cac029807b100e225c20985350abe12c427490b888270f4486094c107ef117cabd829920750fce182924887632fec5fa84af17ed0dbe07a8fe11f5a11c47df4315862a409409d436b967611dc5ff435984de41ba09dc35902762b1406a8b97028a00f41b58b2308062c821b5cac501aa2e5c01e8b9125162b1209dc13b06d60ec45c7836f081e296a1d8c36f158a0ec40a2928b081e28f21d8c36b17210dce943807686df04ec56280d5172e4a1c03b8ba886d72b1406a8b97007a0d6609d8ba886a71b6c108810c84b30d0c12c827282370ba416990930fa24262034c583017a01a408d4349983e0354582434581aa2c02198c69b0f762b0425f8706864b1a6cb414205956e03545b98b17116a277a0fec95701aa24ca0d5c229286901b608485df0c9a06e4992953d03fa177c32681b902124c9433a86730d4a135c03687cb0d9a1b0c0f2928700b22e6c01e8481111211341fe90f92a6e1c741988cab03562e1419e8c4e835719d43398671035636420fec10900da1f2c36781b9250e07f402c9429040a59341fd825b06e10816a1480592d4e0dc20fec5df0c9a06e4102810982120c940fe837500d9042619281fd0f961b3c0f281b90c9a4a1c1a483452796042458e4349864a07f432687cb30950d16c188b1c864b1f2c36781b9250e096c44483fb064a60c494f43258fea01b419282a12b390c960f286c30c9a177c0dc96ab03fa0d2419287cb22b6137c12d83fb11121b3c94384fd06a659341a243538f9606e412d83fb11121b4c368951708765c7418a434983fa0dcc03641fd80da07f41b6975083fb06e4036864d0bbe5aac3e586cf250e1a6c1a681fd00b21fcc01e93cb253e052c0a8834907f660c41fe434983ba485c1988d4319550cc65a88b27189d07f634d864d03ca07f491b97388437118422a845b15c907f60c7821b246e07943618325250e1a6c1a687cb0da61b440dc864d0bbe131c38687e52a7a07f4318831509be5722192c69b0fd61d9c263870c84370dbc036417781ca14ac69f406d8f961b3c36681e50372193494385df043624bc03683fd07f60c94992944d0c6205dc26f8331087626fa198c6d30da2193434d85df2036375448e870d0bfe1fa40c79280864b1f2c0dc85df0c9a01b41fd83fd2d561a94636833116a205dc15487110e5e026c4f385d51b8e35d41928d4e86634934693957d0876481a036c7cb242e096c036958716a1086e3e586cf03721934943869b0bbe086c198877b0c021fc4b268673242e0fea198c0592a7a07942ef864d03721f2c31884df04361b4c36886cd06620c5c18880b90046545ca8343318bbe19340dc87cb0c62137c90b944d0da61b4436792870d360d341fd82b101360cc41a4818f2c9a5c743ef84bc869306e42ef864d0f9618c426f93250da61b440f2869b0bfe5ce42a9971d02e252d21a2c3c9091d0cc632681b90bbe485c3e583fb1112086c36786cd250e0c4c21d88c505910b8e17190c9219e1e0486842e385c61e2c3c290d285c725bc8654273aa9e1e243c7910e84b31e1c3c8910884371d9c02c81e50372193434d85df04360c143f5870d040a23fa10dc7eb0ece01640dc864d0d36177c300870d08a60816a9e932483fb19342ef81b92d5656b43e586d30da24c9431886832e72137c06192a483cb1a6c0dc95d8839b051409141ab8c9a3fcc64c82ed1a5d06a612d963282df05bc17782ed1d2105be73e82f31f2104061678e750bda3ada04ac2e705b63da42f6907e80973a641448eba807b04040d4836d094211ac080809502de01dc0d496c306da012c01e87d91676210c53e41a9809605bc04a803d035206ac2ba81e10d16033c0e68c050b6a08120e6c68b105d06ae4ed8b3b19ce2d1a0d4c04b02de1a2c04a803d11b2234441881a90d3e276a0d4c03d012a05bc46c88d1106201dc2ba81e10d16033c48191f92a8a5d645db416f812a012c01e8aa515da07940b789cf09ea0adc23e83490206233cbb6865b2ff6544c3b58b0d160e5dcc57f416f807a012c080816f14762bb44a38945154a1ac49f686890d0e45b45838599119e4dbc9d58afe82df04041b6803d15da025402c96c3276656bca14859902ea185c57f85b30e4e4eec58382b7069653f41f98b0d0b7e420207fc2592e75025602c8ac50096016401e83b1020201dc5948b951086236452e88cf2d8645b49fd89ec8097040424298630382025410180590d562b144a381a901fe4cac0b795c10a6606ac33681e903ce08642cc8aff0c360d7c304963f0d0e1c9cacd919f2a2a012c3ac875b2f222c1a0d4c0950202121402c8ac504061aac0d481ab06be048401e8aed128e07044449863042a086434080fd090e1bd41988425136226e49c397812bce45a4aaf41018202025455b86ab039a107409041cd890a016407f83f682df070494e84d2820304040b781cd2bfd05be080803d02dd07360808ab728521ce4080803d15da04045529429020202140e6803d00b22bfc1ac82b72e1616cc58681fd160e1a243ad975c83fb1a9c2df83f32149073602c8ac50203073401e8059020211ac10d81fd14fa116452a8345273507f6345923b1086234441887ad00b2078c22c939b03fa0b8c1688f87194e3eb210dca5d10862ca2080c1cd00b2040420942078d36177c80d8dd52afa))) (q (ReplayFast.packedGroup 6 0x159a13cc15118190216135827908c209ac04244a9a41a571c39c84d70ac6157c6d3433fa19e42ec1798ec8845f08bc135805910d6248c12686f90dfe1342131cae108b22f82117c4a104d6016409d822f06223a7405c82c50d8a1b3439a902f04c61204104422f8fde1fac3f384a100b20cfc079892307aa0e6cc19800f094209ac02c813b20365bd49498739205e0facab8822e867f003c3f584a100b204ec1cf83ad0ff60cfc9979831203647a40fb8546878b0f14814420980b2082409d44a78c5a187498c4075873e01d223ed173062911ee59e80d5153911c602c98ab02750ef61de83b9076a414222ec72d183216746114455850e3902229cd712626336a107d4792012083c89044499d263a041998e8888830c1c14a95748873409c1768ebe886341541768eec885f05bc46044139fba0bcc74643a784a605620a1d56702862e12148c291074e16842d28a16874f0a4450a85b918750e8e30d862b0a2e155c28c439581ea3fe216cc2d90727263c06a894486cf08a41129637203604ea188c3111baa04ea16cc2d912d20cfe24f8059027608a41128dd5044a08ac1c942d985b208a4115844713010b664b48059027608a4112822b08aa0cfc1b3903705b2422c1c9c7eb07590d9e19f896900b204ec22a82290456111c112842f07790cfe4b48059027611541148225045642241d1901c85eb40e409d42b78d86528a12ac66b28f5094e0078229283508be130917927b2019c8b38dd50abe057a079c059027608bc12a82f504a61f7c101803d014a03cc15b42f5813a026c48582790e7253e2079c22701e6098215bc1d300b204ec01e809710d63754abe901b0e161fbc3f580433046315c2b1893b0e1a01da12ac00f04a61f7c1178203007a0db424f971b089a07bc0f6928f05ea02940e9839500ed029600a8087014a074a129c22f040600f402c833f0bbe1934603836706da094cb2394491a7a3422129c059027600f412a8ac7159224ec23c82b704a509561a18059027605141c9825508b233a49cd439380b204ec7bf8f9705aa3e6a1b3c33f0c9a08bc101803d06ce0de604d893101e50d9e34d80590276301c80d94872afa37542ef803d2c8e1c2c49d81450fce081cbad433f845e080c01e8059027601dc49b8ac7159203cc15b8aa7067e38ac466955127b21ca4a7b433f80ee016409d8ac9056e00f449d8ac7003a2a5c23f825304c255c440c4253893e4182117c203007a016409d822927fe03cca0a8d9f045e3b64129809d010e024c0a8815702960cfc16094c71196030c0bb858b190e30b47f98eab00ee24ea19fc00f00b23b6401e93ff0452470c17a80771fe61ce41bc4253801e080c01e822901e6094c17a8077264e46440e942f5b0062b1a129c0590276080c01e82531db208a4079941527fe02e40618c871fe627840e9425380b24ffc8ca88cb01861f7c0e989e10c9a54d47f9422f80b204ec101803d045203cc6cf9415094208bc04e873904f240bca7a8b57287248640a985b32a9d08be0e9822f04a64654a1c894084a7003c9ff82291d3a349cabf80b90086110416292112fe21b349bb422f8d8a0b144f080b90d361934b878331045d03ce02c836d2766026c052809701e65082106c2ed2045080e5eb87f3039b2f0c0d2c0d515a903ceaf797be814b003c008833e812f0ac4be082a88043016409d812308b21fcc5da401d804206d404b80a5003a6184c0140a58806025e01e820c804306d4010929300390086acf8059036a36cc01e802102760074c30914706e2370427f401d8d5600f400e8253106a008600381b52b3e5bbc0c989230b4d007601e86ab0042003cb7985990d0e06d401e805902761aaca338253128a2bfc3938905081a1eac55b834b29fa5d74586801d0eb206349789596803b06d402c813b0d56074c9d981d700e2025c6e086330c9a1664343801d280e23444699143114a273c57f835f0e4e222cbae84f7160e1d642568db4804320d4129401d8d5616442be84cd0d3a5d82007c00f003a008401e80a5250e25ec201896c814b0074010803d132a25ea03ac4610245008600e87f3135d0076007869b094e007401080d5129250440a2897d12861984c78819712ca0732010c075004224f203ac00f127a4a1c49c402188360e9a00ec2030a860e4a00bc7d121a9003e4a380d51322251c1b390190726003c25a87f3001f251c209894300ea06949ae82f50d2e5044007802101aa262c4be801d033a005c1d34075834a170436b401782fa078c06a800f002e261c05294c900ea26246ff93030ece5d5200ec0d5034a4d7417a84a7001e007432896c1319a03cc4c493dd130d104e0a2894687ef120c5af43a79242035448d43139c3217b470742f59222035448a41a3874e2caa03eceb1062604ea03dc059069604ea000c3cb044a06340cb8001216e129c53d8579303e492a000c07b217a0f44860822d027606340e380c900023cac209807d0b22117c1fb87252af60a6415a906505ea217c47681a280fb3cac11281c7217212a403e853b1c8a374404e809b251e42ec0728a5088270f44860826b2af6117a000c125281e052472290b9269a13a4442880d0fa2000485d826b2af501ee09283d12182065c0e380430996560c85b826b01361bb4722802d00f605249a990b90a6a13a4a93407b832e132c85b95830136) (q (ReplayFast.packedGroup 6 0x127c12483cb28d2016409d8ca73139092602c813b2a9a16649bc8c2905e6401cc568f588017016409d94bf299e002c73d989c80170164124800b0012092c36386c5297e4bc43ef861107321204ab246118fbe0164ac7460da6f230a416d8fb11e9617b47dd4095812a32422fccc910b32025604a937888bf1664080c5f918520b9c7b782f31ced025604a81011ced005e00b860d05ba117cbc7460da10e1f4484143f78fbe0fda305c7df0d3a1fc42b7919b29091826240924f30ba46622ffc0eb021917e6adc951b05d63dd487685ed21f90b9602c817f027508de6c0823682ff05fc7f08f8705ca3efa0d5c7510045003e00781aa85ef003c17b45ef801e1c822eec00f2e3906fe00781be8baf003ca5841f9801e07e22d7c00f1b1d169e00796268b47003c550459f801e20ca2cac00f1c41160e00791fc8aff003c960457b801e4b822bcc00f10cd15d600786b28a97003c4374435801e10d22a3c00f12ed14ce00788de84bf003c12f4523801e2d6227fc00f249513f6007948289ef003c9f2410f801e043a27ac00f2d3513ce007925c89a7003cb7a44d1801e1ee225fc00f2fc512ae00795628953003caaf4455801e4dba225c00f0a95104e007964a87e3003cae443a7801e44fa1d0c00f16490de6007937686b3003ca8a4353801e470a086c00f02190b0e007873084c3003c48641f7801e4bca0eac00f256503fe00792bc81e7003c8d040d7801e453a04bc00f224d012e00791228047003c36f401d801e008a000c09701e64a1c00e807700964ecc0c6892306da016409d87f3013624c41a581d50002003c025836d013601649d989312746035c04b84a101e6248c07f815f031a124c0da92dd24862a1c36d921128aa157c9784001801e012c1b6809b00b24ecc49893a301ae025c09d84a101e6248c07f815f250e007403b818d0fe61abc0dc94292b5e070cb9d80232496096c1f580b70176173c83e858f25e61ccc8da908505661fb4000801708b21d6c60440ff801e063404d935306a6492c24981b701fd0756007816102b261ac0878260803b012c1b680590276035c3f984a1003a0754575401d807a007424940d7801e025c025809b31f20db449880590fe603cc3ef8923250e211c06b81f722ce1a743ff82c303ba016409d8d0506b10b0e0ee8059058604ea1acc34b1f9107de007804b303e025c07992870b320db49d9818d013624c4491805902761fcc0b08159238261ac08794550b9e1a743f8875903ee0b0e03b82618696350c7e441f796261a1c57f834b2eba2c4a06bc00f00964ecc04b80f3031a211c491809b06da24c46c691c300460f2c88580b9074d025e1cf809701ae012a04bc04b06da12841cf87f301364ecc02c8097027650a412d96c3090227840fb82c110e107de02c9455073e2e7cb29813b007a1664561883681af0db41bc404b81ae012c3ae40d781ae012c03b8ab681af0164497928701e6035c0fb803d045f0e847ca8a99077507de02c80750275035e02587f3156a00f45549287080603ca052c2cf2b9d005e00b90ce8127387413d900a810f0bbc143826f1c69012e043822f04d601640258c55124637c40e9818d01261ce4b3583f10ca64a4cc0f86230c5a035cac28e3104d6016409d81f7050e09ec74b82f305b6405c052900a83ef09ac02c813b03ee0bb417982db1c52029470e41f79bba09bc6ef40d7801e055492595b2814b4d2cae340938e52012c4918087045e09ac02c813b012653cc12686c50dfe029413d8e591ca20bcc16e8deb21f23902052d06f20ea0bcc16e8ead21f2418a049c22f093e021c02581d3274609ac02c813b0126029406b8d9f2aee32ec09ec13d20463c4419a9058827b0b5422a40d7810e012c02c826b045e4e8c0e9849f0126388c113813d2b3a211c06b40a5814a410a084c10920ae0b54854410985de0b748114093879660ac9ec404b8126012c043826b00b221ac08493da814b0a1c72840938096003c117808703a64e8c24f805904d6533c16c80a5012607dc925854703660fe494982610e721ca41ac4093810e02940e9804300b209aca67813b01f240d405c864d279609842188359306a12a4ab7404b81261ca402540938126042613587392852596c8e9822f00b249ec043813b093e074c8898109204a0b0c16281ef1db2112a084c22f00b249ec3f58f9501e5024e135965b045e016493d84a921f211c2025c087045e012c04380590276024c16a82ef050e3964a1c8e4081270164135886b1f1d012e1358059027621ac62c91c900960b6c17690231c4e34ccaae827b2029021e117815102ae0274049808708261ca40844431851209f480741099eee04242184413813a09ac39c41099eee09ac02c813b0096032c02c813b2ae255cc34e8109068e4edc8ca8671082612aa025c26b1dae3a846508ca305aa09bc025955d1d5910c613580591aaa1fbc90695731a460d642098ea104de3ab21acc3592085104e02c813b05b60bb48118d3323e5021e3f98059027608bc0a88087085d0dce2189040810f003c135822f00b253ac381917f258a62bc0a88279093e024c112810d02960274043815706e6329c8e1826b00b2329c9ff859922fe04ec76c85392b2a30cc209865c86e709ac02c813b1d6a035ca4b877a81af325c1b9803d01ad10c621882ef05e63a7a25ac56f02aa) (ReplayFast.packedGroup 6 0x16b42d88a08910f16b42d08345110d245e48b8c230b4a282248bc5b90b42281a22ec45d01aa09ca443c5ad0b423072335cb430b422cfa0c7c18f0039197606a8a3a8a3b1f8c2b74467805608c2232cac901aa2ec2131c46701aa11920dec9091cd6049c76341bb89e63c5400e41218cba2ff457a41138dd24772086c10d00f604842df81150a4e2de40898539209624dc496862d18210486086800b021a0db40ee81211a0a3f22090c10d0fe6000402c814500ea002c34e836d09425004241834b0242008412081bb03ba350c85f840f04c506ee11285bf022a149c08981bb27c6412c496410d8d3a04340038009008a013401f9261037a1fd435585cb2a4a0b8c48b95d10cd624bc0ad87590686147407e81dd301a0904151888701aa01d45dc98e92001221e51a893d0b3a221a49ecacd1461221e9ad88b111d6221a139c2731616167457e42738b66168457d41bd8d3a06f2086c69d021a06f639d87f4821b09cc08687f4835363a406a8d04821b4e3434e82250b961ae4a92810d0c2a186430e924305c6245c37f87eb0fce09340d49085125e566410880890386122a0d4c6ff049a1dbc30e92430c360894086867f0426044400e87c11a62025c0de96b3221606a424541bdacf606f4245491785c6172c34e86b90c3a08942b5856704aa0e6433f885d0da20f341099289022213fa171c641122d09ce9c6918c84b30b8c12c878d04e524ee366852906f124e634e86b1049a0954aee493781ca07a4bcd49338e46008a498c7e30acd24be3549471125b089400e84ff125919ae33e866b008a24b602685689257188c41f49298f560bd2491ca1f2d81180e320946485970b2c30140f1859603c219fc2cb067d182e165860a88fb0b2c23e492185963b6248fc2cb2f3907ee16594ce827707ec09d4325864a04ea48dccaf0275003e007813a85ef0bdc09d491985962dda48bd4fb02752456a2c813a8bbb177409d4913a5d204ea0ffc1ff027507e60fc813a80b3016409d491185964e12486d7070275228e16588a292170b2c961490785964b8a482c2cb282916562ca813a92070b2c76049018596387a47fc2cb297123ce16591f291d30b2ca9148e785963732471c2cb2ae9237e1658d9e91b70b2c49748d985964dc2469c2cb1631233e1659240919b0b2c86b45f38be604ea2bcc5790275232eb1d813a918b594409d4435886a04ea299c5330275097e12f813a91835a7c09d48bdacae04ea45ac9e9027522b6165919491530b2c75e486390c604ea445c2cb2eb521ee165935290f30b2c85148738596354a438c2cb140521be165916690d70b2c6aa48678596315a432c2cb29952176165899a908f0b2ca0e484185962e7a41fc2cb18dd20de165940e906b5cd409d48338596278a3ebc2cb0fad20c616589a2905f0b2cc2d4825859655fa40fd2010275206e1658cb890330b2cb1e47ff859648223fcc2cb27251fde16594ea8fd30b2c8f747e38596488a3ecc2cb1af91f56165927a8fa70b2c9fa47cf85964e723e4d80702751f0616593fe8f730b2cbde47b18596514a3d6c2cb28811dbe16596028ecf0b2cb2947658596232a3b0c2cb23d11d7616596488827104c09d43f187e204ea39ec2cb2b8d1cd61658dd08e630b2cabd472d8596329a390c2cb298d1c2e16593648deb0b2c8b946df85964f4a36dc2cb25891b5e16594be890f0b2c24346d185965152360c2cb23e11ace16592188d630b2c8bf46ad918a04ea34fc2cb11cd1a2e165919a8d130b2c8a9404b809604ea330c76102750c36186813a86130c2409d423d847a04ea122c24502750946165825086030c0409d4307860e04ea185c30b02750c16182813a81df03bc09d4303860604ea17dc2fb02750bfe17f813a85fb0bf409d42bd857a04ea32ec2cb2249039e073813a847708ec09d424d859609321b8c2cb06e10b0616582c081f30b2c07c4317862e04ea32dc765027508fe11f813a861f0c3c09d436986d204ea071c0e3027503a6074813a85770aec09d46599ee604ea320c767027503b6076813a8c7f0f341e580948c0719ec33a8681016e532c96181d288bf016409d860308bd03c6a5c80f106a602e4226463db0720072313ccf90c4e0b3c1668d288c4f35b416a8d2487331a5c3f8433f92262dda005c0590276002ca2a870329aa1efc8b48dcd2aea0e7c3f583990c4e18f40e48059027618f48bf8495273642cc7b690b71c8a0f840e5833f112a226c35e887920ca107ca4591b2867f42f4be38abd17ba0cfa31ec05902760b9c1798fc68c4f002c3f580590e0655d41cc8e8700b204ec308ce8305d23a421ccc00b0fd6016438195751b9a53543df916928aa04ec24f989d03a6462c1fa8481058e3a247428ddb1ce639fc0e583e107310b1e163824a8903074c7058f511f360f9c0e5839984f6292a163c1d305e63d64b088feb07c207d4515424b9fa60bcc7e6400b80b245fc00586ff049a0124aa6958302761664306805900161bfca9641af971207d441283131449002e112805925e2002caba957b0d861b14363824b093e06bc3ef81bf298211320d7c05902760b1c0d7424b80b204ec00595750d8a1b0c363824b058e068a162c7d121ed092e112805902761f7c0df8249a982068a005c00b00fa01648bf82490092093436292c7058a02fcc0e8efa80174bc4005805922fe)))) (q (q (ReplayFast.packedGroup 6 0x26dc22c9688857f2fc40c340698aa2155c3b78c550ebe1a7437f822507ae0fd421282bf058e0cdc931818717e24cd42c585ef00d10cde264930703390b1e2f2816b23590afe37f822503ba1ff4bd087750e36162415f853f09924214983816b03390afe2ef8ff30bee02f42c140d380b21a74148876f0eb2089406983cb088e0fd421282bf1be2496c30c861b0c661ea404b87230ed6077429385690b221e5447a88d714fa1ad4b0542bf95da01dc60940d381a60162148c2bf00b106be005836d00a2127c02c81af0fd61fcc3f787e705220afe0248045009a529c4e9429180b226c437f87690e921fe43b78c55089224449b58291294a343213cc96d21cd06be005836d00a226ac02c40d38c0a274a028c05106da002a028c05906e20a8402893b92a06462c24f81af07ea15c49e58279057e58440698e90857f01241e591bc84f301640d7803d00a21fcc12bc75b187d06be02893b92a06462c0d78fe11d0e127c02c875b07ce27ec56d41af80b206bc385849f00a24ee4a81918b04ae0bcc73f8059093e462c0289503277206bc385825705e6182c19b8e5e84af3e9430583371e0d06be02c849f06e20a8c02893b92a06462c30580ad1f4a0ce480240518fe60142056c2f310ed014602c87c12316127c028800106da1ac4ac095310e5a241413c856f26fe18243368699253656542cc868b035e002412686f9015906be02c87c10ade1a642cc856b0b9209e41b6800128ea1b143668737015b127c24081af1851014602c9473015a177c34c824b18aa014407d424b8f8225dc28e40518bbe01641b882a1054609ac1128c550482134412586f500a1092e2ef82bf124220fa028cc55084201643e0918b044a127c456868917261a0c00e844300a2140416386d10c161cfc12582f307c23e947ff900704ae214c9e2460b9fd60bcc74445019fc23f7c3bf8fe28743448475384f2815b01641b880ad0542074cc7c86d10d3a24843f887b90583315447940ad93c2016424f947306e20a84151918b015a1d941608841090e538428083f5074114061608019261e1b5436687cf044a0e741e684a8815b0164a3987c1015a25dc3f1869d0add02b602c8371044a127c12080ad07965384a6f83530f590e8616389b4815b127c02c83710742090462a89e112f651cc15082a30f82462c112869d1242278c33d844306a620fc47983d7058e1b3430593bf0f4226d428080ac93c71a7411294690d0645a41c686210c3e1c8c0df49e192f6016424f86f50ea21c84a9f80090186166434e892128d20774c0e883f22d216ec12884c92b2a276e6858cd50bda347a4ebc2f3313d26d624f83e728b65a244da497b80b251cc34e897a858f0b1c43b8e9092f71f0407b856d0fc61d2c4568c550fce030c41f8ff3210a187c29f42918b220a44896857c92df38c44b7828712f52756139846113aa16742d98bd093ab2f242d08bc6939b13344e649d38c1a16624e8cfb31fba0b547c649cb9f1e3a3c1768fde90ef21dc74949bf9f1a3fe41778fdc929f188c30f85e5129d26be30c861d00dd25ee7bf827b1c01024e4bd90e4810f38c404389af012609ec16e9016936743cc4d982dd05de40824d9d0a705aa41524d7ce1d05ba38a24d6ceed05b6429a4d5d891313926366f2898c934b269416a8f930f0a3e324d2cfb90f0a3eca4d1d5e5294a267e1488d0e933b0b54678499bb1224a842b289998fce44524cbc6ff009209324c5d8a31f6a3a3c16a95831f1d083681e820d05b6262a4cacef521f60bb482d49919b3a32941768d36931b399473082d51cd1262e16a8ea0821304249d34989801251d207dc7c10f9e03ec1604987834a2b2a4c2c599177d08361068eba93071d2c4ac49818346260417382e1059e3e04a258e8093033ea416d82d51d06512c7c1497f85c2407a4bed01f209e0cd41978f0f2aee40424bdc97b05ba0b54826497ba03e0bbc85049798076010c0e94977915a0024bb549759cfe397c19d8e92908321043b2842e92df381416a8e0092db1f44871493b8d8a24ea4b5c2d7230525a61cf8ce292cf125457b48af873e22ba413c3df104d2596a83831088cb16442324891825e2242198c76306610e961d2922092c700042a1403980725b524a3c227128d06ae11481aa91d323a402c495d808a2dfa00fc01f05b12566a3a8058861f406c187439b87360b623e4d5e105b114ceb7785328af3177c2bc47538ea61f222cac65b0b29255e1528f5692a701643fa47d78bca1f5a3ecc39b0fb10c5e74e831692a333e4169c2d3059e0b746bd42d39ada0b4c6ce494f80de00724a6c3cb0ecd252e3fd83ad033e05b4a4e494980ba094a094c1291292397c09b8efc929304c4b8a48578f821bd4bed423d847a0c5a404c5431445125624a8477168906f60de8808886353cc2188293010e53cc13e8e1a8557215c15582e713dd215e1558fbf05da3e0a35fc17107ad0dfe77682e91d8d0df6320856a8573215c434837d06fe000c35f82b8928f02d4033801c928b0d4c22749439892312c34149099aee35e43414465921237620d5c7110355086e10d846508b2114456549419fba3a341768f8c927b01745a0493787c63eaa054c4e301512246098812b1bc506f609781bc901339ac09c880888df0dac23795588ab703544488c268a9b156c2a641299f863a340948f02925f) (q (ReplayFast.packedGroup 6 0xb3c7a64219842e1d1c6ba82cf1ac5085e67c82cf1ae5081e3b7893081e3164445184fd11720394619408788e21fac010805908e20c3c3f780f10c4e55f404387e710c906063f787470ed204f63f391e4810f0f740434093861e01642cc97090302024a078c021061e11c402c813d0fde03c4b0385990996060684a97d2827b04f40bc83d500420c3c02180590c4e55f42388143030210fc21e91e483030004010830f008631dc02c84712afa189c103814282f3008425041438fde1f9c445413d8042021c02c40f1861e581c049c30f00b2166426595b91c9e0b34461408793020dba042c39f075a47843fd402180421fcc1b6800100a2127c02c817902a205540a3808704521f0449091bb104a43e4a1c853928f21b1436686d52cb603c409e869d01ee06fc049911f0862237c01e8d43010a537c3e1838507a5021695585fb20d627540429106827b21bc02c40f1acb61b3402c82650862024e0a18924810f00840bc81510fe60db40288059010e11c407881810286024c435886f04ca25ba049c02106da03c404387f3093e06040a1805102f205440aa8147042e11c43f3844d088e05c41cd8059012613fc0ee821927b6269409e93da843305e42b18021028e05441b68ccd0e72129cadb4181804205e402c849f00a20db40a8821702aa051c23887e70fde03c4226867b0cea06040758447016e1d8c3af844b012607744be84691f5d060639e88671c461fec1ee8b5c81e3008424f805106da05e40a88147042e11c43f787e700b203c41de818105221cf47118b5d18aa0f746638866830303c424f8051004205e40aa814708e2024c0ee818081e30144010836d02f20544043847100b2619c39480f1199a25ba10bc05100b21facc554087804205e40a38151093e0db4028805907ee543cb6682170fd6021a10bc02102f2051c24f82170cfe086431694e30d0219b4a8783f702aa1fcc028805907361fc445785ff0ec253a41cb82be82f3016402881670042127c02c805100020db43f9842f0fd61fbc3f387c1115a54bc00c80c302f253840ec8521055e23cc6408cf105da340a157d53f1956334c65b8c4e82f34214a4c8c551fe503c64c58fde8127149c19c40878126021c6e240cf89b61dd2010c0f10d4e033c028849f00b2624447f8527004202e48dd882521f21a2448597730d8a1b340bc964f10ae4ea42ae862d0c56187c1b8868308860fe4b3a8733055d05e641281af28f215740bc402180b2033c47f883300a20cf405a964f11b20cdc726838907762744010803d028a16e4ad589c28043016402880cf066e0cf405a88d907760e243f980208713033c02c88ff067a0fdcb27433d80b2014406780f1312262ac2938e4d06731624bc4871b23450cde02c805131550afe4e88425176a16845d941819f5e3fb419a8f0081e3127c0ee87f3019e014402c89013122206c34e80f10f8202e441290f92872455c46c877b008e03dcac89491075e0f4c221893b1962346c19e8d0681e30604067805931221fcc02898ab0abe158c3f589d11f2a0afc07880432a9a076403b89f50b4a2f42078c7eb0fce033c02c98910aaa158c34e883312021fcc028849f254203c405b908531ce5c2403b802183b200820c0c0cf00b2624434e890103ba127c0c087f300a225e407898ab0abe158c3f387eb13a2134c38682bf30c201dc5f88d4308b23f8a078c7df01e10cae68b8cf105de340a139d30b0b7a568c8b885f4841f3ca479287851e45033e3f98337019e09cc107805906e2014434e87eb0656498c03b805902ce3e5445694e107ba2b5219bc0cf04e6083c02c805102ce54bc19b912f03b90cde0b3869d2ee6350c6558d1b11e50cae050914731f218a44798166858f4db407940cf80b2014406781668043008456940cf841e1fbc1078059115a030c24f8ea700320024139952f0eca1d2c3e0822906e201441a187e70fd6421416398e71fe6151493385570c523154a9f8cab0336350c68281db007a0a9c0678ca30f0a327a067c0cf105a34bc1768d90858f1d8c3ac80590b320d1c2c885d50d4e4a9c536854b0c464fc43b588890f2a23d446b940719020b1c4168827019e2b82163d7b704f10a46c0e87f884e7083c3f387ef00a201640b3886b0f8222b4a9792150186268a107c05900a210ba0d7c7c110623a9c344820e82f31f041148487017e5cc41d09121000e18b42c38a5880d31e2c3c2899480a3127c028800b00d20a5402c8179035e0b747d28059065659620d7c06900b20144595417980a201a4751805881a713acbe2802d316101a637f81af00160a54150836d00a2089424f80590d3a1f9c3f5875f05221dbc62a806902f203c406941798d3a0fd41c38389095203cc8f3888881a7034cbc2899a81a70f5c212886531f25dec53e406980b201440d7869d0fd60a443b787e70fe6002c14a82a105460db424f834301a6155c03483f70c1209cc0bc8fb31f5e38147408135105905e616d817884e7127c7ec943f105905e673f832b1d1101a62a8855700b21a74148876f18aa1bfc03483cb02f212dc139977324721ff42b8908502e20e72139c05903ba09cc15f80771a863f8c7dc82db1d250afe4e684cd0b4a2c2a139c1dd058d05e61e581d3099205e47f986190ae205c41ce87fd0b0e0afc13982c79d1a3d547fd8fdd03ea3412139c05904e6) (ReplayFast.packedGroup 6 0x187c30a8d61060e145c0a8989082f7000c0c5802909c6062466d8d7123a200dc442880d02f62544c489583024a08fc135809f0292317cab48cbe83130624681423f844a179430f86150a26144439a80268313000c0c58cf9059e06220c5c02929810626001817b8cf2199c18687f080e71c8cac5402781160fc2001c1010052138c112861f0c2a0ee428b817b047e56ec0018c8f16064fc4a8191b71951000e1df928d073e177c06d802719b635c48e881f51136221457983b31056205c574818903161144001823b2fae01cc55943bf995a036c6c1423f8c2a187c1dc851700522c0c151873d061105ee30a861f0772145c37c810100520fdc0bd80290202185430f83b90a2e1be411f8453077e337a1fbc23f08a6337c65683bf96060ef669c830905b633e211fc343047d0ee608084e316063ddc1dc83bd08a608fe11f80db19590ef67bb928d0bbe2bcc1de8ae908a208ecb6f43bd8bbe2bcc7bb928d09360ece21085df15e60e7c6478d8319b635c48e8802f112a226c434882b0766062c6b58385080d099e06d828f04ea32841338c88877304045818f77086208fc2ef8496847f114c06d817b98fe17b464e41018bbe185411f83bd31ee0ee401f817b0f621dbc1df810108be125c4c343bf87f20fdc63f83bf19590ede33d86770bca022c0a680c7003905ee2f185df02f61c0c3e1417b847e63dc02c83b9007e00a42ef8b032c42028404f83a1174e337c1db8987177605ec4478c7e886333bc65681f51b490ee61dc80590c2a187c28b86f90bc6177c3e198f72b86177c21883b7034a276c5df43b98c2a187c28b86f931ee0ef411f80290bc6177c311811319f245243e19503020210c424b8ba708b62b421dbc3b9076e33ba218c5df19be623c1b743f999d60efc6eb43f785d6336c1df8d82877b177c2f2925f047e187c30a83bd0a2e1f541fac2fb061233e41f3c4e307c3320468b8d0b1a06335405881f509750ef615086db0c3e1854bf9851102ae0dee02c8374847f512c30f8615047e145c37c85df0bc60ef211fd44b0052178c2ef861f0c2a5fcc288815331220dec11f83bd8f862c0a1d0c41103490deea25967716050dde18e8cc4805300a41bd85bb0b9219dc30f86210cce18541d0856f0dfe0ddc28b8f7711ce044c14b8cf9110607743914377877a0a8c1bb43bd8dfe044c67c88830e961cbc45443a180520dec2e4855f07421cc4151947312a10ebe6ce8a8b1ad90e861bd855f008a00a42e482250bca187c30a8517075a254405c83a100390eb6150837780160dda1d0d61b2b010e260898cf885a3323c644832318f5044e0898c95059e323a089c2db05a235b2014c6770cce00a4320856e805308942f285dd303e0c0467c830d00b20dec2e385c90a6a138c2ef85e52e120e2468b8d0b19aa314c37480290962227447281128713342c11285df0bca00fc4ab819d1a2633543728389074251cc18396fb19f233f418e8cb08743342c29a86770cce15bc64083031a0633e40fa8f70871303d4195437b8cee187c33386150ace15a428985110e6a0c321b7c5991506035451b436d834a298a19ec1f5076e261a195c5df0c3e18546408d0305e60b6c1738d1719f233f437f853f31ca54bc6298cb1024e0cac15183768657314c685861f0c2a344c28b84eb138d03d6195804528e603d436f8cf90dfe32c468182cf19fa11041968cf486570cac19e899d1a050cae19580f5a8e603d468b433da87233e210cc2192a390c4e18982d705b63d92189cf6b05da3d7a170c5ad0b72272215fc63f061d086664782e11909025610c80588127016404a950301260084155421989061d920a1c2ab00b103c60a1837a812b1fcc078805910d61d843ae809300420c3c37f800b0fde1f9c3f580230ff21d2415f989306260ce404a821886730c3c02c94a7009a01242fc409580b2624c18782510672025419bc17102d60f5a04ac30f00b20cdc2cc819d01290cde19b833e867354a493a81590562019c16643378c32192c2e7810f0b1d0c4e02c8093191a1d843ae886b061e1bfc01187490e8e3fcc2f2859914f64b4c04a42198ec21d74435830f0dfe008c3a487f902ba058402e803f013e094416682192e7e30ca166c353017a0d6435f81f0857f01640108001312509a64d88e8c828710e416d82d51d4903c601080590d5221ac3b0875d01260c3c37f80230ff212843f7834b01e244446b692b881e30d2c7d486a905b6323c7668747066a0844733409380b26244049803b01f203c435492430c46050a078c0593122024c0a9886b0ec200ec07c80b712060544439826901e2027cac1808684d301644d086ff00461fbc10cc2191fb903c602c8093007603e4c48800126c61fcc4398879186603c4353861f0285024e02c98910126011407c887b0dfe1fe415f8269016e1a9c899861f03010afe05b86a92486188c0c0426980b2024c022887b3122560c1b6815f0dfe512c43587f90fd621cc0fb87f301f202dc05d94c1000221bc3ac8269007a350c54982bf119e34747f942bf80b2024ca2595830fd662441b694c124ee1664265829084d316442508059092609a44a282b107961c947f292770b320a445498599280e01dc46a8d052aa5024ea1c80593122000443c80212afa189c3f787e70fd6050c4339607008e024a157c6b30b150a461898f511e96))) (q (ReplayFast.packedGroup 6 0x196400283430006177c53d818500ae04041748c950ab21e3c6cb418580061f8c1eb86b1000a0d0c02685df14f6179430f86150996155c0898cf911061cbc28c80a10339040600186b1068601342ef8a7b0e0a08942f185e50c2a254402b8ca50ab202e400e885b03560a0a002c0030bbe187c30a8101030a1f8c002853f02ca2ae2002c0030202061435885df1b0635ec265811319f2220c3978004830b177c0bdca7b0cf21962080c6790cce4a8a014c0030d621d6402685df14f61c1411285e30bca18544a88057191e156405c8d73003a216c0d587811afd00163e88d7680070014080800307a219e433387f1060633e411082250bc6012c384817b04760f2c1cf80291b0635c46b68d6b0f3a128c376842904c621fc43e88dd05721d0c1ef9883197635fa014c6790cf6040400183cb000a0f4433387f10606113c67c830d044a05ec11d8059009200a40c58185051e0a3413a8c5b1a8e32246a28d4b1aa2143424d8188830b188431183fb19f2016433b866703e64fc40c282770a1a02749e696bd0856245c68641f380b2187c30a85170a220edc21589df18622ab40688d130fa232b20c5c6790cf6040400183cb000a0f4433387f10606113c67c82250bc6012c11d80590e2e1c746898d030f0e613413341899a9a10a429e8bf6830b31e402c81850cf219ec15a844f0852062406a849b31062b5a0c4cb6b17b2620c1f1828d18b506166b58b8d1a8905ee080800500060f4433c866706121fc2013c0d517c90016080800307960f4430f8615000a059428b8f77004d059637c87d8804f040400183d1160500160028003004e265c02b8c9501b732941748c8e804f188430a81010006009c30f8517000a044c67c804900521794121961b052e094c16880570312220a02bc057126a35b202bc2e705e635ea013c0030092177c2f286230df20934c30819c800b000c0248029044a187c30a8005004e25449dc80b9047e05240a9894f0a2e0a6439840278052187c30a8d610a2e14440a99890800b000c30f8615132e00141518f770a2d00160018997044a00146b6802727e20a644e040278c3e185428b8b350a210016014861f0c2a001428b851102a64ee4c4940058006265c01482250c3e185439a93f10532144ca81895d19f20b3c6bf8d41067632fa001c101005219ec33c861f0c42188c30a80030e060f3401380050a2e452402b8d0301b6062c6b088e319f2113c4a88d6b0532024cb04842907f611cc53a40db9a06015c013802901b6323c08982f319f2540c6bd40db9a06015c00187030052320417983bd1a2d02ce16e82db1949015e01380571ada0c1c1fa4057820208ec02c80030c4600148a48027079a0e7c33d867900ae062cb098cf9089e336c6b58c5f2c1210a453a8a4d01aa10140bd83a480af188c0029149004e00a402b82fb0606336c6b88d7b191e58242a081f51465015e33d81010006188c0029149004e0f3433c8cf9089e015c18483e680af336c6b58c8f2c1210a40fa8a2c800b009c0808003079a0e7c33d8679000a3ddc66d8d711ada35ac01b805704760c0c1868cf9089e323c02dc42903ea091202bc003004e00147bb87030052187c31088e70e6a0a5c6a087f91afe1c8c441832f19f1001601380030e0600143fb8d6d1af62544179818b191d0016013810100060f34381839f0052138c02c823b01b6001467c82fb0316336c6b88d6b1af6323c0fa802f0a822af45588aef1136105c4158184800b138c08080030e06009c11d80db079a0e7c112867b0cf2176411082b5089e0f9cb0996fb19b6311c6b88d6b1af632fc0b28037094610a437480b3301221644368899000a088c1c184b30962016c02b83e50f3e17ac2f485370c2607cc122c05915ca2aac20b8405030a05ee15c8828825b1ba42a0870f1579036e6b6830731ca0f8467c40278202000c1e682250cf619e42f28343025a05ec67c844f01b65bec12282d30476009c190850d06ee040467c834305a601641e68029069e10a46c38d8b1986362429d8131093628121a7c10119f20d0c169823b00b219e433d83cd089e126c5b5834f13fd0c861a1824505a60894b7d8377044a5bec190831d19950c86190831d19850c8602c842904cf126c1478b6a848b0894b7d830d2b060b3c14b832081b719e433d810100060f340bd844f19f204b406d83430052177c310862319264a3463f807d022610a424d809304762fec5728b6b02fa099c1478a7507f632840478cce82f704b408080db00061c0c014861f0c42062c0bd8ca511060c0cb9688e7052e06263fc872282f7178c30f861502f614440d58783195105ee286878d194104b608080db068600a433d86790cee188c3339149025a062c9468c7f12860a3424d81cb2a06329417480590476293a096c1010006185430f85130a2e036c1a18225025a32540bd895127e22574888417b81b632541a1823b061a53fc1d7412d8cf219ec0808003079a113c67c86232292036c33b8667059e08ec0968c9318fe250c214828d03962932096c10119f20b3c122823b00b2000c1e68623229208942f28621025a02d44a3857f04ed04b608080030c2a187c28b8513079a33e4167817b19f20b3c02c86790cf6113c6588c531a0204b421489c482f708ec11285e50c3e188c1f88149291601ba001c00302f6347a001c0030052) (q (ReplayFast.packedGroup 6 0x1e9c8428043042216bc0af877d2bc63bea03bc0010fe60824010813d09420214a1c8087090a0b2c03b838f2e120f7203bc63b00ee091a165c483090a0e5a0a1c4a1087623a41cb40018412024c0008565027b00840a1400180420164000830f027a11143e7413d84120004010830f0e960164926805b107d000610494390126000401080592afa189c09e40018002008402c866d06c60b2c18743638d0219d433d866d088620ba1b0c3c71ed908260108311041210ec0bc4209804208221a7c18f0c9a20e219ec03f0edd0cae30f85e3126502cea79828901650c860099481209506560ca81e316710656aa58a9a831f06540c742df8ca6192c0cf42d3954616b423d42b988220ae2168d2b109e10ae620a8a2e856b125c56f423d81d208f2141c85d00f9099e0619160848b1eec3da806d004508fe06886912992511425788be844756d489d98788443426416b8edc8433426c71e84eb213d07ce6d58daf0efe36b20dfc35f06ba282a0c5c36106c6282a0c2c22504520c42089c5a50b6e305a082d36d0095040601f968e8087010c43286992d6503d6022893881b71ac42b540b384fa0a4c70d4073824a05ea037c1553121016e10c951d05ce0bb4692405192ca00de3a88745062100ce02e801c805f1efc6284005800a000c01785df2c5a344a017c2a300061ce2013c2a33019001602880270066001437f8441061219ec3108623005e1a7c1fd80f5307a12242368d06805f00bc2ef8003231a276a019c051000a0c2419580050c2a187c31086230cde03847bb867b042600bcae18036804f00147bb802f2b860c2433d86230066009ca97821300a20cac01bcc8119aa314c68181f503962022019c0051eee00bc18486ff0bbe000c8c682250cf619e4022944b08821ffc4a780b9089e0f344ed4027805e001418485df0006463467c87eb19be0b6c64e802718fd00be0028f770bbe179402498f90339001600286790cce00bc1e687f0805f177c58187032f19009e2f68cac800b345c333806f0cf2009c14a805b231633e414a80050cf219ec22786770cce177c001918d0ade01cc019802f006e3272019c0032b7e4112017c0590bbe000c8c695c3016600bc6c9988f2dad00be0198ce51b0e00bc06d40338e821ba4019854123aa5b4c40b40b38bbe000c8c680d5016607d46728cdd08520ec2059d5c31b26623c95d407381662c0a013c0270cce19e43f880490bbe17941e881a080b75fac3f840278cee199c2ef8003231a01bc2b7867b0cf201cc1508b030e06514447398e5073e33e42278027193a364c6728d87005e016a06dc4290489009e02c86210c460fec01b854101b636146a3810507c6009a06dc6210c460fec08280d503ea2f9466c83e319b900de02c85df192a31fc649803708520ec406a824480e719dc33385df00064634037856f0cf619e4ae1807305f633e422780db193a325463f8c93128610a40e5866281b701bc33b86670bbe000c8c6856f00e62c0c33d867905f6113c67c95c30c42188c1fd80db020233940e58c68820301642a081010476297c2004101820204165588aef080a2b6a080c0d517ca102c5b840db8cce0164ae186770bbe000c8c6856f01660db411d80db0a8228cc06a8a7e81b7364c6c38c691a9610a413d8a4c81671c0c2ef85e3073e1f0a039d5c30c42188c1fd867b0cf219dc333807301660f8c06d988f05e631fc0e5894281b7177c001918d145629c408280d9193902ce6c282f3192501ce6a382f3191101be0598307008a089433d86790bca187c311844f00e6462c05c86c5003a1fdc3ff806e81670c1c06d8cf901661b4408082dd1b4a0c1c06d8cf905ba358451341019ac22ae2059c0db19f235842ef8003231a0404ae181131b6e33ac6c58dcb18e613ac0e580b3085229da089c30705ba02ca080c3072cc20f5c36d40db860e0114112918b0172232424386c50fee253a059cd610bbe000c8c686210c46337c6c98d851b361c0cb3084412b863194c4783fb1a8e13ac1f18a6e80e719ec33c90f9089d015e36b83088053187c3108072800b02cc6ce82df1929000e002805701b6000c38285e30d62062c151811303560ebc08080291af50406174810081b7000c2ef951914f61c1411285e30c42188c02c81bf0c821f0c8b483d104764524a7f958b0e2e0fec13b4057800a000c02685df14f6089433b85e50c3e1884311861500ae146406d80590c8234fc2ee80e710b6023c5b085a304ed036e30f86150a32000c2ef8a7b0e0a19dc33386b10fee062408994730fd615b202bc0050bbe000c53d85050ab2188c06d83d12292015c6818c531a26320466a829331f9015e00185df14f615642e4855700ae014419540db800617948e280030fc601642ef8a7b0ab23354681833d190100160028b0280af015c06d928c82f70084c0a4005830a00142ef80030c3e185429f817b0fc6044c1c287648317187c2ef8615000614fc35881130e5e220a0c2c0052f720f2c0c2818b0bbe000c3119519229208ec02c8276837f0c0418188c68317000c2ef81850bc629ec11286790d621cbc0df41138bbe33e44a884cb022506160c2817a8313187c30a85c92cf1061611280030bbe29ec35885e30cf2187c31086670c2a1fc404b853f0996155c089851919f20a5c483872282f7177c0bd8002800b177c0018a7b0cf2) (ReplayFast.packedGroup 6 0xe2c1c280ef00b202d406581dd2261032e30e8947267d02d601989eb1276190418a801f1d6603b41888059016a0b0c1ba40b58c8200cc4f5839f0fbe108400f831500b20e0a046c1d3011a47d2059c3a9039900ce00f80590776073200fc01f0c8202cc18a80b512a60b6407797f123be068407380590d3a0734b5e854f2b320d3c127401f816602d4320831512a6007c2ee80e701de13cc0198387033a0bd41ea81792d6e10d49c483968067190402c85dd0d5205d4328958d032e20e4985803300c21ce4c24867b25e2452c3d587c5023603540658ab682372dbc57b84970d1e1a8200fc64112a602cc35480b5062a03bc076805904561b6436e839b070e1efc0da930b04e60dec00f40f390960cbc44082631f3502ce4a980b50c820c54077869d01e60bd41c380b30ab25af2059c641260a0c5407780b501e60bd41c386510d4a0c4402c930b023652f41e7910b0cf6066c2ee82272ce6081445b80b303f908163208315016a177436984e10db20f3c3db80ef070e03b41888059039e18c412d87cc8337194402c80ed10720dd208dc641062a1a7405a838f0a9e1644985930501de03cc17a83870ca21f7c02c86a506220d0c07680c90bbe4a1c0e683311fe60b641a984d32cde046c046895b045e0914b0b876b0196081208dc641062a03bc05a80f305ea0e1c3ef869d250e0b64269811a82db0164320831501da0dd418840d384fe034a079c2810fb61f743208059091e0c54076831106ea02d407780e70d3a0e3c2ac816d045647dca7385dd01e65524383919f2e120a9c9d1416d8c820c5434e80b5071e156414087dd06d603bc0b6837b05b206848ef824503350e3e8b896bd2e110dee3208059062a03b4188837501de039c1bd88b48503190418a80b506d6016424780e7127e1a94077869d0cb20e1c8fb96bd23120a040b6436b8c8209ca05ac64112a609cc05a416d80b20774236848d084a4e847f640b58c820c54076832100b205ac0b6910b03ba123c212836b15da02d47f64387b01606721c1c1dd01da07cc06a8d051eb63f8c8028f9304c6212444941f383ba282cc7481131a3646247fd401f83ba00543699673003e614427087cd0ca24cfcbe78631088e11b40f9437b8f7e096c0dc801f074d096e1ba825b07f61f2c1c984f484b7089c12d84f48583142439c424b800a0b041254377808a1ffa1b1c7c127990ce6398830085d7035457c42e5a31e29ec09c91c685bb054ca94831680ff01fc87e42cbaafa189c43242c58d363fcc8428cf7123255f215fd02b059e25fa15ac14702a226ba123cacf1e99087e1b8837a8397072c1f186bd105221d41d280d5083d08264c882ef05e63212010c021301907c6326948709a506be29484b4835313ccac9419b83361ebc0d040b581aa63a2019c03b016a00ca0bcc6cf0d8e07dc32c4027804e0c2209cc61b27a1006600c87c101f61a240f68682823719440ed40f183ba06a407841118b9a172c26340a5892e0ad42048af2812b42444d682f305ba3ae2049c99312e101fe86082eb1db901ee3da87bb0045010e05a86df0222007200bc0170086046c05282c480875e3c17482cf216100b6022899a8003008403d8095000200b4a1c8fc701720164a60884712b21d447e489a70f023f042e48fc2805b008404a800100860162000c095004201640d180930abe00047df905d1f0e3eb4ac18fdd2d4a0a642f84001804201640d180930a6a02542af8563000241a4ac1826b02f20b3c7d98fb103e2381409c84e9005a3e5c14c81ae805b00b402a893700fe20144038851112e087c35d84b083e30a940d7c7911f6905e6010805903460254ac18179052e3e640d788371df906be010832d1f5105e602c8021012a068c049855f1f86560c0bc829916c612720bccfc505621e148da8fc8812b008402c80950287050c0bc82e705b63ea20bcd89b1f7d050ec4c8e82812b01640108087197a01dc02c87ef11e5021e6408cfd05ce340a03bc0771fc23f1c1738e9080ef01dc179861080ef3efc1758e86801729ec985918c800301dc0b880010016011411580b7003a0164049802111fe04340f8843d0941021667c8cdf059e114a03bc00b2872002c02c800101261fac4a685652c0e166437f80930ac6008402c937913b6060467d82cf19fd00f62a88557235a3fcc00193b6801705e43f380010fde1fcc02c894d01261fac01080870ede0214646838900160e141c3803d090a01dc2ab91ad03e202f40ae8129144101de03b8058810b0164000802101261fac3f7894d010e1dbc235875f0fce1fcc1b18095130610ec24388e90a565e1441790850c5219940eb8599010a155c6708c29027b0b9c67f40878012260c19c400b8fde016400080930fd6008419c876f001601de03b82bf0b31002e02c80010042024c3f587ef06721dbc1c48c8d08d61d7c3f3800b0fe6155c8d68171087a0e743678087027a08443ba911106963ea416d8e82827b07c405e8084810f4ad4ad3918c810b057409489bd139e2884421842c80ef1a64487400180021fac01082e4808750e40bf40018412024c03b86990bbe000401080590086021c3a5808524b6185c250814308761e9c41740858ac60aaa021c0930d3201640218095035d010e35480930d32177c1158059061e15542b1855f2c0e496c30e940124e6539c25086cf0daa))))) (q (q (q (ReplayFast.packedGroup 6 0x18e82580e302a600ec1f884f30116018c10995f5034111de1f980f908e71fbcabe8627133111c6b0882e92d1111be28a8e3b03e511b6825863c88d307cc01c872b03423fda22fc3c30df511760f9815106d20a9c39389ca801745c4005445384f600e213bc7e70d2e1cec13b875f0196172c1a3947484ef1cec0f98727045e1a944359685041a0fac469874b0d8224ac13b444b8cf22382224c4eb03e5016e187924d00b623ca223c5df2d8d11161648314886713540f9442588661092221c7250e4e5f340f9443381aa273a202c8c100710ec632781f2875f10141d885b9075d0af615e82bb08950b7e3a785fb086603b44aa82df292910fe14c9827062d0e1e1c380d5153d065e0cb96a886ff28cc06a837e887b2c3406a839288730c440a88314886b10844b2417d86820dec0be83d280030004237401f8002007a05ac001016902ce00080b2858b000416242d380020b4a013c001004d10c6000976e81e30004078442d8002156a215c00115b1062e000818a82270004089436d80020db2212c0011415107e0008e94882f00044c3440b8002202210dc00104351026000847a880f00045514405800224ba200c001110d0486000812087f3000433543f78002247a1fac0012ab10d26000834887df00044b343eb80022d121f3c00114890f9600098e887c7000432243e1800227621edc00108d90f4e0009778879f0004be743c9800229221e2c0012ba50efe0008cf6877b0004a9e43bb80022f9a1dcc00118410ede0008c1c876700045dd43b18002307a1d7c00114090e960008af0872f00045de4393800230921c7c00115010e1e0008b3e87070004611437f800229fa1bdc00115090dd60008a7486d7000457a436180022bba1a0c00115ed0cce0008bc0866300044c743218002123a17ac00115350bae000849085a300045e142ad80022ffa136c5e500320c02113c227044a09b20bec5ab02f909b613682ad007105ae0b59708859700043f1828119ee46b215cd13123c50a062ef8003231909de000934084e71de401c425d80022b9c06a8bf884b702840f9420b895e07ca085c477021616843b8860704161dcc991860f0cbe5eca127d30b03e5091629393cd03e508fe22d81a4845f00042a1422380021ce41ba90c8842b1c9c0f94205881a00e20e8c7710b361bc40e888eb0cae22c42bb41f383e6035457f41fd8002122a0f9c001183505f60be823e83bf000413b41cd8fbe251201cc0010071072601d803f062d070e00085a515e106fe0008aef028a0d220dac001182a16b42d982ea8343000422e40d380aa034a0cdc1f5190100ce0008225045200ca0cacd3520a634cc2a641718002122203fcef71d9e0ba403f416d98fe0bb466b411b8dc246b2079c22503ba1ff48a6809681df0b9c0e4408181de03cc0408ed481e70bcc1bf40ef9fc2432c1738eec81970004019c0330fe901662f281e7030100ce01980350aaa157c3f387eb00b2005434e86b9210a032c1c781d8819727ac0b587d707b502d606a814508b21912059c015302a417a03ac5272f61016602c806b0002005404686ab2a4a01d415c405980d6000400a869d01661fac3f38059016a06fc1e28f6122ca0d8205ac2cb061d02ce02c8310811b00043fa406b8002073202cc17b002900d6c5580148067059c00a401f8a8628fc5968a44802b190400a8035003e016429a803308de01aa019c641062a007c00a803301de039c1ee864125e20b6427982148067007c320831501ce03b402c816d011a00cc3fa865104e64f2408e403380661efc1cf864102da09ac3d58035062a032402c80b5174e02cc6df8a850446078c5ff40b3802a190429a80b2816b00cc1cf864102da09ac00a80350a6a36ec059cfaf1f123fac1a0974c811b007c02c808d0166023400f83d2811b023432087e50f56005401a801f062a03bc07380c900b21a7429a822b016a1efc065806b80d63f62065cdbb1b7e2a145d3822303be15ec0ca40b58f461784bf7918105a205c49538cc103ba46242378924811b1a74320831501de1f9400f808d0456134c02c92950fe902361e98059016501ae7f58f531f12032c7d7402980b203b41ba4015803e00a43208311062a03b401a806b12a65c844f580ef00b209cc98581dd06421f241e983dd2b5617741f583ef0fca1ef49df83df002a585c25583750e2a0a9c38481c3042207cc06a8d05200a3fd47c98fa71c2e1ba48f5406b80b200d42474029806a00a402c848e805301640e680590c820c54076801f006a1fd4139832107920ea48c0894a802b585c00a84ab005244c40354039956e03545ba403585ea00cc3df8421003e190418a80ef0a6a1f241e9838b070a177404680b507a600d47c08f9306663e2201ac39f00b203cc01c803504d609bc13b81d30eda01849df8f9e816b016432080b503b903ce425884f110220041318fe115ba3eb201ac2312e9a00d47ac40cb8682224a05ac2730fe9023600f803307a61f7c02c843d011a248c3fa408d8c820c4418a80ed003e0bd401987bd07a61f241c585dd011a0e141cf842103ba02d467c958b00b2032c12e8276819733546818cf11a2e346c0798892816b190434e8315003e00cc4f583d3087a1f7c8c480b50d72254a035c4df0c6201ac39140b58c820c5401989eb0d3a007c1e9843d1d660bd43de87c90aea) (q (ReplayFast.packedGroup 6 0x7cc0da85a90691014e03780c90fde10bc3f6806f00a601fc040801105e61fbc07786970d361a740b287250df20a8c3ea824d00921e6447a88d70a4a58441b7837f280e036451c416580a601fc3f7806f0102275c008408182ae0eb203fc06f01920b4a029c7ef00de0324040837300a60a8401040538d361a7403780c906e629ec0088e1105e64404029851508924412029c06f01920dcc029808080df1fbc34e807f04921fbc34e806f034601bc069d4c102fd01fe03f817b00fe0d0c06986970d361a74342866902ca2bcc1b0836b280e1d6c46888d5113e23c42a48ef90f2a147c0f9876b279e0e920b2c1650d2e1a6c34e82570eb630f434d869d0d0a18d416b87ef0fda05d46148a7b085d01fe06986970d361a743f783170fda29ec03f82cb06963b2c12b875b037e10241b08c3d0bda601216bc145280e4f5c47d88d10812197c44f945c85973b1477482e91da5034e34e80d331220b2c169c7ef00ed0b2e069817a857f3b9c6f48eeb038f145422440d38d3a034c0e381550fde09264df94c10729071e06987ef02fe1a7412440d38d361a740698c3d0eb605963f78e9081a70d7434d869d01a63a3474187ef0fda053c217989d14f6462c61494e10dea25d2069c1c706ba035434d869d1d0e3a3474187ef0fda116c0ab842f313a3a4420b8ddb14f6462c3ad8c291d1639fc1e580d302ca3a3a15cc2eb070a0c8213fca950849069e0f092ff1076450c0d3969d2ccd09462e081f2846f000419082be845b194c0f9420d8b62169458040e98d4a1a4c25e4063862e054c07481a9062e05fc07694ad030a018c11641a99ff23fec3c18fc281d30c5c0bf80ed295a054c18880b901d206140d4822d1ff23c0c7e1878d1fee4384106422d862e05fc076815c841b0c8c7d041a989e606a4679415d845e0b4a084c10909da139c71282ef1ca9042608482ef0f024162084ce5909d2440a008c011091e04241068d6102b908362478109046e46ec1168b2b0de6083211bc48f02f608dc247810928723f8c7f081550f023f7211bcfe3091e05ec084848f028e0fc2116c0110212123c0aec3f708dd0426084815d077a1fbc68188f282133a1c08489b8841b032c3fc415d885e04260848011091e05741c6820d08de510c1518038841b16442478343045a08343ac815d05f2217c47681091d52053c734833b0f2905762478e0b0212083411b80270022123c2378251071a053c0ae42518dfe07cc0bd814f0b923c5c69c87f91e420cbc79d42379c16083437f81090022049c212823704a211bc13f81f30b921fe47cd833b065a425a13fc011090909461068027091d08de10686ff091e34e43f7824a841b382c0848011041a123c7f0846f090a08dc875817b03e6170c3bf81dd21dd08de0f9817b024a053c2e18237157a221440682511e723c5c13f8f5c84a32af4442880d2fd209ac01042379dae1dfc1c0420d80a6123a084c48f052a0082029c2a3004100461c68011091e014c0238155011a45c400581090dee286c088c553124d04267f0911f237626cc3c5810880a7023411b8011091e0e643ef80530d62013438282a3022246ac88f9869098d014e18a872100a61bdc10642378e02004424782370fc61ac402682a30f7e530c9df91a90b925b8c0ee911e846f00442174053862a3f84106823706e61e0402942378b9a04447e08988841b472488f87270b9a07ca029cedb05e2411a008c4af00a600440b341bb83d2475c0dd401180221fbc1c6918f0e760232008c05300221bf424784b70982032c12682a304190886112815b0016043c0d0420d937607ca078cd0501aa0f92029c0110dfa123c69c84b70aa2155c3f7952f0bbe23cc35288f30a7206846cc40118dfa00448c684c909860024012c8ad0195004625786fd0022155c28197432bda29ec0128f87091e34e45d5820d09c61b9c14580f11cf20e34092814f131a1fac0298221078e08da078c20d1756138c247831305ae03c43f5909881e30b5c1459699109a202cbf48f21029e05ea008c48f07ba004401084af091e15843f382cb04a244bc2a8908501e21f9c114874b28ea1d9425883bd259d004600886750cf60f742b082798fce1d7c41f80ca84a354bc06540118dfa0f742b087e7097212bc126801104a1025e00e89af31b9004624782a307460a5411287eb066e12cc15c809709521ea43f0894d002200740f4817107b609e21c6c17b091d00463f58337002213641c681bb02f512ce3f586750cf6123c8fd8e872ffa628a258c61f0bc60b0c28c43dd895e1bf424787f90ed234e4af68a7b0e92436c9e687eb08021aac3fd83dd0246105a257c6fd0ac62474265864b10d61d743f781f7077a2332251c0470ac61bf4265887301f20fcc05b80bb10d607dc16244a18a2e07ca02cc16b0719010e3f780590086057c2af886f01f21f9c8f3846c880310041a4859707070e0c06a8b0a893f1cec0f943d7a872032a1c6c7eb012e0f5c1c68b66892719c41df8206891b07dc24644919f8251d2247c34b1f7d123634e87f086c71c2c1b142cd859a0942245c7eb059912263f7805a890f1a7434487f0890b382c7ef84eb1fb5057679c84eb1e6d04a60ae8129084905660ac94330849120e20981de8903120c3c78480890742e43c190f489031e0485f447b845e10221f8ceff066a3eb2045c22f12c1) (ReplayFast.packedGroup 6 0x1cacc70404f80ea01fc00f402183e6004c3938096803301d400f80cb1eee0044a2587e30ece08fc3b780530fd6529c00c401f815a00843f18f7700a61d7443586ff03ee1ee400f876f009e004411f8005018601d43f5860d174d007e056802100ae014c3ae886b0dfe07dc3dc87e31eee004410d87d5000a030c3b48075007a004c0f980e10b9e174435293b30e8e07ac00f4021815a02541208020819f3ecc16d8e8c812b02b437f8769000a014c1df87470eba21ac0fb80c31eee004403a8013049a0a5415180cf012a193c07d97432e423c344a680f702721464b76862d243e07a41fd800102e2427416d8ee081ef02b43ae886b0dfe07dc12682a300a60014061807501ed03ee05686ff049a0a8c02980050eba21ac0fb80c31eee01d428a80f78b9a26c4c7087eb3149025612682a300ea0252067c0ad0dfe09341518053000a1d7443581f701863ddc03a803d0026033c0f985cf098e0382067c053015a00143ae886b0dfe07dc0618075007a004c06785d304d1033e05686ff0ed2001402983bf0e8e033c3f58336819f1d740568f770dfe093414a8769000a014c3a381bb015a0a8c02980050eba21ac37f81f701861fe403a803d31c21fac11787d10d920e1a061c04528960efc44540ad80ea004c0568e4d13a102b60b38075802605ec03a8155287226fc03a90f90d8a50e40bd87c129820114493808c80eb014c05680750496540a03ac053124202b406780110f8222b406190850eca1d2ca97817b00ea00f407b883f1fe6188cac981db01f65f2c1c3877119520bb469d40fba9c205b40cd822f05e903de1df8cab047e0f92067c02102f60a8404f845c815b00840bd8013015a055c1508372815b014c49087f100ea00440b786d100420a8c8c580cf04d60ef400880530f8203ec9b480ad05e638547ac8fd31f4a0eac0e540ad802202b474840cf800a082203ac01300a646ec39087512a7e1f7c41f817b000a01d41b9820902ae004203ac17b2a7e014c39087df0ea220fc00286f5018a030c7f9803d0eee0adc0d58021001246ec0098d39031207cc9db815700221c9c0ca82ed194100f60bd803d0b8a023201ec17b007a01d40108013019e052ca97836300220dcc69082a3057e0bcc7fc40cf8f8214e203ac7c1028e0554157403d804205ec353801300a600f40a3815510e2033c019852701d6032c27f8075040e00141218379066e1fac1ca40cf82f600f40aa8871028e1a9c029887910e603dc0028045003a36f444588b90fba033a07bc03d02f6055400989d0807b008401e82a302cd00f60bd803d0b8602560f9872731c100f60bd80210d4e004c04a90db044a0a8437f80f709aa4c8428a81010c3a0b943f5974f007a44bc5bc82cc81ef085404b40e18022025c15f82db1c7d025e8788eeb05b64292034c0530fe21dec0fb824304350066c0c860d1309004e0bd8019002607cc2d4859d00de00949ae847a804b0d141db40198026164400c8177012e038424386f5004a01a40f9859102a2051c07580112f1204240d08701022100962c8801902ee0384243801300a600942b581af21f1038604b85910032004c0f980cb07d2164406dc00b0119025e2c8801902ee004c24880cb0546358406d407f804e032a00cc7e70fd60062012d18d0f7e1f8a00cc01900fe0044009859102ba00940d092e50a4e185431186210c3e03842c4402580a6006403f801102ba004c2c8844701ee0d1c04b8025000a4b9207bd8ef23c9025e00981f30b3a10f203fc0130b2205447bb807f03425bac13b407f8d4e046c930401980a619ec33a80191eee09e200cc019004a006433f876300261644029807f2896110419b892d10e20ad493681a080ff19fc009859119da1f8c02683370441006633a867b00a6164405e911502b5004e2c8805300fe05ec010809f0022057400c8013007a1cec04b403d81960a8c28a85630202014c3f3803c812f05ec010809f0b2201fc00c80cb0546145400985510fc604040198097225e5d3c934848a812f05ec010809f0b2201fc00c80cb0546145400985510fc6040400280110066115408a95990a4607b426c9185033a08bc3f583f9250a2902009c07f0032032c0bd8021013e164415185150fc60044019805302ee004c69f96e323564f0429487f109ea0f3426b844f28c60452009c07f0032032c0bd8021013e164415185150fc6040414a80110066014c0a3873b225e025c08a80130716073200cc07f02f6008404f801102ba00cc2c880530f8203dc25c80190c2a188c310861f031212c4070829d0e9605dc4a7401980fe014c3e0817b0042027c008815d0066006447980fb0b4e566439d822f070e1684203415d8d4a1a9c1df823f02ba11841cb85a1066505761d285a106d5045609085a104ba116422883a480ff01fc06c807f115503be2d285b1041a03541db407f80a61cec03f406980d2472203fc05300fe0084200935f0cfe19f433b84d50d4e164404f815b0fd20574ae6851280ff100408a815c80a71a74029869700de01fc34e80530d2e19a4200926902b901fe3f7869b0d3a01fc53d80530b221a5c212989101de07cc03b837105420a8c28a40ef8b6a16ac1a440d9884a0ebc2d880d505c20d22040d35f080101fe03f87ef02fd01fe3f780530d2e1a74334817b0b22100403793cd26be57ac0a3847c80df))) (q (ReplayFast.packedGroup 6 0x1a6c363877b12d201aa00bc0052a0a005c21c809d013602fc062935922e214e42344017800a005c9ac869b0c9a006200bc003008207fc00280118142087a002d505008201c42568003000a005c00f80112352131414286c30d8a1b1c380819f0042009c21281ff06861fec20b836d034a26141d996670b62229a013c19f087257ac15d86ad1ec6105c0d29155130a0ecc1cb92b70b2e1dc47bd402180424bd404f80392062027c01c843902960b24ab9877b0cd202049d24021884a51bc18a80210ff6105c0d280d90079008697886a50d2e0e643bd844a8023004400f83c880231a6c2ef801f05b2005c0028041004e00b428285070122004401d87df0ef60d4c25e874f0d060c54062801d0042010c1c89624808710941d48417034a00f697783b28077005c0208005004e1a6c016850500220244283801f00760c5425e89dd0fca526201dc69b0022177c16c803b007a007447081e700020c840108fe6807b1a6c00885df0fca099a01dc69b0bbe4bc49328c6311c100b600b80050082131c99b987b283e1b143bd8444804f005ca828003013e0da416e917100de531200fc017000a010400183bf003e131c99b93590d960c9497885df0d361f7c013802d08720da44868089017212fc031402db0f6507c4708314804f010426386c526c602ac1648438803f0014020801f0d36530c3de842307a9007e283850500331ae40464017b1ea4b6c32580170f7e3c341df84fb0a0a177c02080030cb6530c33080052a0a54cc00c83ed058e061c010873b003d008635c80d88033006404f81de80331f9c7868021073a00648b880d880331efc1cd91af077e177c0ef888d012207541a986830a5e077400c4021877e192c25e84250f7e0e6c8d785df0d9e1e948e3914b038a07540f48267022e4544077888d00330f9488387d12219005e96d84fb0a0a0104001865b298663d43f596250c96499400b82d90006104c2cf86610fce0ef4323401785b2000c2098011238e35741d340118d4a19c433986750d4e267a004c8bb2ea50016a9480da800700140018077002e02e400880091215005e1de801100060014188873512a2002402980170fca44544854003804e1d9400c80050006004402987df00420cf437f83bf005a00ec1c492cf243e1da201dc1ef067a0efc37f803f049a0a5c1b3874b017e031434186210656023437f80f30ff100b64568027800a000c0a14021800a000c2444019800a000c00880530041000ea1c801100760024212800500a6009c01980cb0abe158c2aa8493005a1cd430f800319f25bec2c481f300320d6c16781131b2d006633d86791ae235cc2738908802300640088009007a0f5cc48403d802200140bf40198032004601e80050022050a01ec011000a01dc008800510320562008c009312200440048425000a00f402183bf008a157c0168003042e16dc0f94045801210941af803d000a3cba021c2250022512c3e981fb10ba1b0c034403d801251ca013c0093121008639a805a80270b0c8f14009800a002400981a2803f01bcaf584008027002400f8013000a034a009c009003e0014072817f0026043401084870da2074c01e8471048d008600480050345004e0048005002605fc00f80e5030a054c07a84fd034600140bf83bf00a609b2009c01f000a03ac00480e50042004c2434021803e0024002805306220a0c3f187f10ef6095410d81530021004e3d8817e8013007c00980e5115a004c00f876301ca002401d8153004e014c06595832896124c27e85e50fd60cdc0c04013803e002401d80f907e6004c37f9583013e001439a952b28960efc01080b7017621bc43c8837004e014c3f387eb222a0b14311970908da02140454013800a11ca004c01f004e004c0044027806621ca004c02703e60024065822f003e03ac029855f092600143b1891d0eb21f9c3f58043008a253402796bd11b6101c4b0868706965d72027c15f002200f420d822f05ea11641f1894510e2019c0ee849c808b08bcac193b32c0e2584148803d881603541f340098012007c00280f9008a417a004c01f000a00240728477003e03944358005016e02ec01381f30022014cac1944b0dfe0efcbd281f70e8e33e416787271f822422013c01f000a128c00f80130fce013c379801f000a014c0138225008a560ca258003007a1cbc1df80e523ca1154253914700860162027c0530022007c00282270a2a50140a4855f10d650e4027803d20bd013e00286810fbe07dc10986ff046d00f600180c2804f001482f401f800a01dc00c800500a6007c0a1808711e5008604d88e6803f00141df833d002204f46414019800a0aaa009c0b9115900160bd800500ea004c1ca800500ea0554c4e400580ea007c0658027000a007c0bd807501963ddc00985c90a2a158c0678010800b05ec02b8075003e032c00c8241052a013c0f983bf1eee00440028033007a0d0c02987e70fd601fc4a680970042155c0a785cb0a9a043419b8095003a0d4c052963307b605c410c82db1dc63b7c2758de6814b048419f94e1016a56bc1178727153e53f40524095935e025204bc3bf000a158c8f2833709fe0ad404ad541067e537a03fc7eb009e07cc009933d00ea007c0658535007a0fdc2ab85cb2a9a04343068961085a2c3c579810b1611015e02781f300ea007c06580392b06) (q (ReplayFast.packedGroup 6 0x3c296921f0eae00743b5803d077203a406885b100fa4d0c10f88230886011647b8796807b1374001864905b21a5c2de8547016624f48ac93e70ace06b416f96a8805f007c1f5402d8fbe1a5c00186a52e421efcaa483250af2464a013d6290572577a00fc00b01aa007c1c9402583e61cec212401f803e02340088025004e1efcb908199032207041cd85d70425009e046802726ba109400f801106ae4c2c2de935d084a07cc2db872704464d7400182350c8208ec1ec946501661b1407382c8804f0044046801f004a009c24b935d084a0354c66817d03e5009e9ae81c10ca211d491493e32796084cb60819328de04642eb8253044a0e6c3f58314804b023400f8011005a07cc012865124524c049e596c102ea01c406a84972b620ee2012c08d005a1a0400f802f004a00f40468027005e05ac0f3819d009200349ae81eb03d2007c008961f061e05ec082403d807a023433d801103821adcb55403d804e079c017819d009205ac0f581e90cfe19ec00881c1007a1b3426d96ab059216242c38315042246d42b8403d804e079c017819d001a02340168681003e0044001936d009600960128496805f02340168681003e1924b608003064a00ba013c08d004e00b633695a4804f07cc046935d084a1a0400f80d500065c8424b80250c8205f2012c1f301aa0e643d587bd0d1a0f641dc401f802248f40a280d502460b4422b82ac8017023400f80390d2e002c2b980f10b2e0d443948797010623ac08388b1084a4ef424f401f8016165c3b886970022035400f81f3099e10dc9de87270c861094459983f114a0dec31b84ef092e12b432498e70f7e1054035401f80161cec13f400b8ae603541f281dd004a002c0928107023e3c22005c425003e172ca92857303ba03541f286950022000c32082e3006603b40bb891b235619dc294800b004e00e4394803d09720e9c016403d83e61ce401dc59d220d00b6001865900661a9432784b7264a125c90584ab256e067c7be4025803e1a540088025084a48f42e5810d0196000c32087551235009600f8437049d007e06a83b880230044046801f08061aac001803d0406218c102401f8022007c046802503e60bac06a802d0d2e00ea021c443007100962128011004a007c022802d0085011600f82ea80871c9c24b86390f8e0fac2db83570d1e176c35181e10362040c984881d1fb25a3441d883d03ea4cea012c025002200f606a840f06f5009600880d5250e0092009c013004500eec66873b07ca077408f83e11e7900b623f83ea804b100c168401f8022103c008808d003e1094012835701aa0dec3278697084a0354b5e98cd261607741f283b906620f3c068949308063b3416884f7043d00960f9840f0d2e0354198837b0ca25af43938625081a100c21e803905a216f427b401f811a4bd40f9808d005a4d7400880d50f8e1c9c321803b11fa4bac046935d005a07cc06a83e5002200ec47580250eb21c9c3218403081a00e420788a1073600f4267859d25be4d54277807106860d2c256958d047a007a01ed35d072e0e3c32880fe804b1c9c3c993b10b52009201dc3e511620f4c9de8392805b1a9406a86952616172cb75926d03e6125c39386150c3a0f14086800305c619043479243002a03b425693c127be24a44704027800619041b480ed062d008617e83070195007eaa485f32c49005e2e381f2802303541dd4009800607dc02587f08003008400280170002463c3f5808d30d2269a000c2250e0a0134a6180170002001400480110fe207dc38f82b104e5004611280030826120c11d9624801300140268a7b231e1c14a618001002e5d4c00487e7077a0044001864b044a478c2ca83cb2935004653d804d0e0a530cba98225231e13e48e38169003e0194008801c803f000c1868017000a0562004c2250c961fc433981f709ae478c8e3808d0c96000c2e68009047600e40c58860802f000c1848a7b231e192c0268705298608940028017282e1fc40fb801f00433f9406d401fa3c602342e6821e802f000c184800114f6463c026870529860a04112800504760a8c00f874f0fe207dc0469869002d007e0018369054608ec17d830706120894ba9808d1ef261a400f862d2c4a4df41d381c100f6047c298401f811a61a41de87e50c96007cb12932500f6487c3ab867f01ae05cc22691d707d9007e355806b082a5754208812308ae0dd200bc4d726fa5892000c0050002074a008c35901820042000ca7b250e013438294c3069a463c3258839000100461de8ff28003089453d818f0e9e4a1c026870529860d348c7864b000a000c8a38629002200043f8830902b202f44d44001a746451c9cf86af044a000c33e86810fba1f7c3ed81f7058610c40009307002e518c0464017884a383417d829509ca031a008ca7b231e192c002939f228e08940c79287009a1c14a61834d28561d3c0018307061a038ca5780bb03e21dec3ee87db086200041618499056259d41f08f00800b010400280110e0a29ec8c794c3250e02841a64011800a010400b93370fd6000c0084017800a005c9438285011a1a5cb5e4017802e63d496d8505003345c40464017800a01040018017002302740ff809d0021005e00c801705b20014a8293590d36180432686b9039e063c1a7826100c200e42be93a4803301042828285098e) (ReplayFast.packedGroup 6 0x3f0c001809d01320c347fc804f00a23ecc02f829900c1017e02f8fc2813b3f0c02780511f660a5c030c3191f41014602880611282027417f8fc31f1a00fc094891508423a34051884b11023f741da849b0016118a051c0311fba0ed4118409d80c23e340288e8d1ff20c5c04e8e1101363c0c051982f00c23e340288317013a3844746809b1e063fe437589411096220405480112a8e3fec3bf8ff723fe3e8425283df08f207f47f340a992823e347ee8421076a098a051c27105163e848ff8ff6813703f4093809a813b018402883171ff23a347c680311282028c04f80871e0602a44268815013a5422054c0611f1a1bac0288e8d006225047ee83b50471028e0308051062e3fe44a08f8d1d1a3f7413582a7305e3fdc425877f076a22047fd80a900a2028a030c05100060bec1818fc301323fe402782a500bd01460308fc300060c147fc83011f1a00fc0288fdd01165d3442588810f063fec054d5470842098a045c3b51fb9018602882fd2a5e0ddc4df40519fba0144001830131a9014605c8f03045250e47fc80a9007e3f0c045804f00060c8c194832703920c047d08ffb1fce3e34030829f1576014496b974d003a3f4421083df02c62112054d43905fa46ec4df8ffb23160cec7d040a39e0604a4051800305f5028e74680af00163e344a0803105fe3fe463a86eb024e08e4708884d102a037c04ec535000a195204cc80f0139017e3c794b6809f00fc01c40439f6610a47e8403f807e0a3401f809904f63e6201fc03f009e0c44021842704d64b9cb2a81a918fa3f243c79004809f0d4401f8fa901323e64213826b065e47b47e44043807e02647028e070632380a01fc099084e09ac01f8e47067205640218e0b1c0e376c17383031c2a013c2c087831c2d013e6ed8e07013a04dc7084043807e09ac21380991c8e0ce40ac827b1f323e6c73f82e702660c0c04e8fa50b021e0c7d3403f807e02640218e331f31010e13a826f1f0500fe04c8043007e33d413a8cfc808709ac2138bdd009d00fe1358427067200fcbf986f9077e010c02f80b312925954094405f884e09ac054805f0145010e21397f304d60ce401f80430252252405980b5801657e2059c18d0366075a051d44d19a1026621394d1084e1c5c13583511f060a1cab98e068117204c04c406d80160fba01ec03d1f8a0a4c703827d1f3201841359555134d00f6135828f20620a3413a8e131f460184132803f0e3a0964800803d01163c1201ec71d04b201846898d15014601b401e9217037255c2033c067000a01a2056c64d032d02ae001809700f1029e380806a814b10cc2c6406380d2286c031406d824a01b2051c12501450286092811c813f049410f409d82c2109204dc15b084902660af842480af015c212409781da109204ac5cb084902462df8424811f1714212408b829a1092044c3690849021e0a58424810b10ec15e408386a20742040c075091901fe00188b480fb000c0bc407b80060df203cc0751a7d012e001804a80ef000c330407580061902037c0030cb501b627180a680d7138c26440698a3207ca033c51103e5018e28981f280b714140f94059897207ca02bc5c903e5014e39781f2809f143c0f940498a1207ca021c50d03e500f628581f2806b023c0f9402f813207ca013c64b03e5007e26c81f2802b135c0f940138cba0dea008cda10559003e001853280170234005843d003e0fac35580130022003c0914013802a007c06a8425319a07cc1f5916f06f5004600f802f07d6003e008936d000620d400f8015001e03541fa833107720dec34893ed1076450c00984972cce069c10540138b8a000c41a86490f7e5c84aa481750332064400280010dc6043c6de80c9083a607440f803918a21b340094015801610f400a800f006a007c06a83f5005e009c315952107d60ee44b1895f084900be007845701aa0b42013c01103721a9401786510c62137498b81f3001e108400f832107fe5aac016803508b203541fa81e3020a0ff4013983f084a0d5c2db83eb02063fa4b4680c9087d00be00a8651002206e40078421003e0c8406a83f50c42187c2ef8daf092e0f94016802f2a420ee4a1d81f2802b00440dc800f0842007c19080d507ea0774c0e802d002a18846d583fd0e22215414c829d006e1dd200ac1dd005a003c01a845708b2004400f80d507ea0b443fe869703ba06e432896ab303a1dd436c80090d4a1d3490a84210642005401c802724160d4431594db2186437410f862f11722d9a00ac6a50d2e07740dc86512d561dd43a69215307e52ac11d801530a6207a01ac00f003e03541fa842106423f62017c4d50b823d9c98b402d8e52010a007c00300220354017800f007a0cc415687df070a00d441a85c512c60ee4016837b174e01240f981a7282611ac927948527064f32024c68d00f21eac20240358d2e0354212803506f656948b781f2806b000c008838502761f7c06a833126da06e4ae282f7250e232c45e825f08d600744af83b90c8219641ec803507a2473a01ec00b0879003e01781e1001603541c982d1055a003c5d3803d084a000c06a80cd03060ee40648602807b035401e400f81aa0b44007803d92c610541bd400f803e004400187df064a2d5432485df001603541c982d105b21a5c352842506ae10541bd951700da0794004804b0046)))) (q (q (ReplayFast.packedGroup 6 0x12c00c80950122015c001804500ea025c01e808900721064011403d862e08ec01e803880470e4c0418022809701d4001804b011200645ee805680970064001809700ae0c5c022823b17b900ee042857e80330134025804f00aa006401c841900721cac1f2839303ba00ea02ac04b00322f74027404b8096000c03a8000809f093c046404d8a4e02aa025c003012d00062b58001062d011e2798054803f029c3df8044803b01740504001808a000400dc23b003602d401c401b8476006c183804e8037007400f805b003614ac03c401f8e0a0134943806a803b1a74382804d008e08ec046804b00ce005c0148069003e08ec01c8265044a53bc3bc85dd003a0c248c3406780721c14026806b015a002e20c800a80371c14026804701661c140268047044a00740db81db00364a7403540658b7216941c1400b801610aa031c00b083d0186005851a80bf002c588405580ca48b2028c3b10c9201aa025cbdd049d012634e807d303a0022010c0030041011e116864d00d5011600584170822010e0058340805f005402984a0803700bc00d403f89023f8201ac3b10866018a018c039013e00fa00dc0350039003600d800d19160d9a015c669271d009e2c885b7014a002c0158047013e01cc024826b05fa0c1c0218045004e0a74018804b1e763c747898055076a35a420d81c280971e04793832f1e3500c60188dfc808700ac023807305fa012404f812f0086012c02887810f0a0cd485440519cba1e2c72d404b853a38b4721832d1c6d011e1ab802b008e04bc0218e4b0f023924a1c83351c71011e2c885b7014a0d5c01585b1008a3cd479587811e6650e43798f1f065e17f4a6891971e1609ac16a906700963cb2022c02b008a1e243c087851e6201247a1404580563d143c8878b1e6a01247a34043805604c40218045008e3f22025c56301dd011e04f80730536012417e80470f1641dc19690aa808f41e419690ae808b009c0988fc8808704c401585910f021e140219439008a0124023829f2be10126039830a808f50e40234045a872027c0228047866a420a022d4392ada57c2021c043013e0964ab680928087010c12c829f0125010e039829b054e0bf483a832d215100ae2db85b1008600ac02281310256012c3c08785008e3bc40138eca808f011c04f8ec90de6465c4b9404784d601447648049054a3b140238e9a80a301cc14d82ff054e3ab41968eba809704ac0988ecd013e01cc14d82a71d5e3bcc3c5832d1dea0bfc75f40458b22002c021802b0b62011473881371e6a027c03982a104d60a9c7898f450f161b9c7a3896b05fe083a022c04300561e243c08785008a3d0c0138f32808b1e143c485910b6e010c01585b1008a027c094404584d601147988049054a3cb478580478006419a022c07305360bfc153820f065e3c62021c591026a04bc0de8eef013e01cc3c087851cde39b417f829d2ac20cbc731402b80861e043c28045025622446f68deb013e01cc17f829d00560cb46ef40458f0a1e042328df71bf637e404f807305fe0a74015832f1be5010e6f7812b1bf900c63c08dfa805737840958df4805300540344027854e027a011c00b06d500660018088800b0064002803f00a2017c7c68fb3051209bc7fb8fa12aae47fc7fd83351e050066002805f1f1a0a1c7084005800a014402f89d11f6600647e180390112008c7fd981d004e3e841968f03019600a403087250e221e5c40f88f50192208409f402980e252b40a0831510461d6447b8794804f0014aab920300c1008e00280511f660cbc19a8fa11e0647fc030829b013e021a00cc35500be01447c680051fe2274410e884b11023ecc7ee808b00160c7418d831f0632118c7818fe71ff63e841008042800b017c0288019000a0c442b1830e800b014402f80190a6a001439289d11f1a3ecc7ee8343004609ac04482a7053a38447d0802b076a0cb4118884d065e20540059129027e208c022402380be3e3400c80230ac63a3401880511f6602c429a80050dee27447ee9197013e3e8406e832f10223fec8bd845f29fe3ff2011c05100be274401483148033017c0288023000a1bdc18a8047003246a2011c0052a0a3844028805f13a23ecc011830b1d1a026c78191ff1f420cbc7fd8711103d008e00295051c22026437b805100be27447c68fdd007e0c3c233804f008e132c42592570bce220447c80530fd6098c7fe80430dde1ecc115879b00950016028805f13a23e347fb86e7004e00fc188830f009e132c37e8563008e495c04c8233109623e400294a90045009e02f8ff700a23f74393809d062a3a3437e80a30132009ca278f5503ea076420b402780a23f7402f89d1062a3a347c68ff70dce00c411c884b1102098c021822b11f2008e01385e700be3e347fb86e700ee1fac0338ffd002a1ecc3cd80228147017c02880ca813b014402f80cb00a2017c4e8830b1ff23fdc3bf8ffb303a011c39391a9004e077421980668133017c7c68fdd07860f047fe874f1ea9017e001805f00a23ecc18383091d1a3fe404c82a1013a3fdc37c82c11fe204b466887110e2e3fec1978fa0813b017c04c82a100720c247fc827d1f42555cc45409980be0c247fc83071d1a384404d8f0301323fdc030877f1ff607742c280790001026602f82a323fe114c7d040619fee38440e38ff080bf) (q (ReplayFast.packedGroup 4 0x14c2db93c711de03c46ad400580ea005c34e8001004215b4015852b263e01ec00c80050b6e007c393800700823bac72b812701423cfa002c075002e1a740008021263e0064002804500ea005c34e8001004215b401580330a5213d400a807b00b21c04295931f0032014401481dd013e03c400e825b004e3d04031937d11190006001801700ea0004073804512260e7c019801906ae011c01186cd0e261c4438b803f003600dc21a826310fe45ec005826b00a616dc865974d2059002e00d8045002e000c019807512260004073804700461c4c38b803701961b3421a86c300720044005403784762d8401c857f0015006e001801700ea0004073869d008a1d4c3f8801b04a9008e0238003002e01d400080e70d3a00cc01187530df20202011c017003200dc02380231c5e09141278004806f011c01980450006012490584f5047600da023c0750d3a00cc0228003002e0964023804909ea14a401b801b0acd011e03a801704b2000c000801906ae039c0228913077e00cc38c871b011a0774c2091590762011c01496fb0c61001603280048077359c030806d05d603c40ee8f3c802300ec008405783f2004202ac42129d1013e3bd8010809b1084a73404b8fbe004201ec44d0021008e3de8044802f023400b80190b7a1c9c312843c8033) (ReplayFast.packedGroup 3 0xb47178fe8800b02340068017006201fc001958d092a231400d86970ca20014037804f27960132002c07f2b1a0ae411d859307364a1c34b86510d4a001c004802f0e4e3fa414e87132cbe0154025804f00ae002c0db8005289900360188017011a4a1c00d87ab003a096c00a958d001a00ea00ec017250e0044346805e8037005c01896ef074100561288014803303c40ee80611ace3cd200bc41b00250036116825b27950006000800c802b000401a401180020f4a005c0011a71001e00091a8800b19e433d803c8003005c00c804500661a7403a8001068600842b6807b263e14a401584ad09ea1eac0028725013e))) (q (ReplayFast.packedGroup 2 0xd94000958d05660aa438b8019002a38bc362806f0f7a10d40274001802e00c412d80050002000c11d808d0d2e194400e87ab00fe164cb5e8499001e0ae2002c017250e00440188003001a23140ba800500e2096cad8805e800b005c018800d00fe0234943801b2b1a125415c80050d8e1b3c9b6803b002a) (q (ReplayFast.packedGroup 1 0x6001800130e6023c003843c8007000400140078022200c02140058836010a001c6970049000602183a1000a000c018823b002e4a1c046801b0d2e) (ReplayFast.packedGroup 0 0xa023400086510025)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38459 : (runProg 6 (evenMask 217) (s38459,get4 s38459 0) p38459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h56 h60 h63 h64 h78 h80 h87 h94 h120 h124 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s38459 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,(R (R Z7389 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z697 u16 16),(R (R Z4858 u63 63) u127 127),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u28 Z1416 28),Z5718,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2204,(R (R Z6764 u16 16) u80 80),Z2204,Z2204⟩⟩,⟨⟨Z165,Z3602,Z7572,Z165⟩,⟨(R u28 Z1000 28),Z5014,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1599,(R (R Z6038 u16 16) u80 80),Z1599,Z1599⟩,⟨(R u109 Z2327 109),(R (R Z6919 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u23 Z306 23),Z3860,Z7819,(R u23 Z306 23)⟩,⟨Z1127,(R Z5165 u78 78),Z1127,Z1127⟩,⟨Z1874,(R (R Z6250 u16 16) u80 80),Z1874,Z1874⟩,⟨(R u113 Z2556 113),(R (R Z7060 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z477,(R (R Z4550 u63 63) u127 127),Z477,Z477⟩,⟨Z1278,(R (R Z5402 u63 63) u127 127),Z1278,Z1278⟩,⟨Z2032,Z6484,Z2032,Z2032⟩,⟨(R u56 Z2843 56),(R (R Z7294 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3397,Z7417,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4897 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1466,(R (R Z5767 u63 63) u127 127),Z1466,Z1466⟩,⟨(R u107 Z2233 107),(R Z6784 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z187,Z3652,Z7608,Z187⟩,⟨Z1027,(R Z5067 u78 78),Z1027,Z1027⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z6082,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6941,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z351 u87 87),Z4084,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1153 23),Z5209,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u45 Z1898 45),Z6294,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2617 113),(R Z7098 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4646 u63 63) u127 127),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u28 Z1308 28),(R (R Z5487 u63 63) u127 127),(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨(R u56 Z2057 56),(R Z6590 u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u113 Z2921 113),(R (R Z7314 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,(R Z7455 u94 94),(R u65 Z65 65)⟩,⟨Z923,Z4925,Z923,Z923⟩,⟨Z1506,(R (R Z5842 u63 63) u127 127),Z1506,Z1506⟩,⟨(R u43 Z2249 43),Z6813,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3715,(R Z7658 u94 94),(R u65 Z233 65)⟩,⟨(R Z1089 u87 87),(R Z5096 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1775,Z6124,Z1775,Z1775⟩,⟨(R u49 Z2505 49),Z6969,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4164 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1173 23),Z5271,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1962,Z6354,Z1962,Z1962⟩,⟨(R u49 Z2688 49),Z7160,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4753 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1324,Z5612,Z1324,Z1324⟩,⟨Z2080,Z6658,Z2080,Z2080⟩,⟨Z2992,(R (R Z7335 u16 16) u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3531,Z7493,(R u65 Z117 65)⟩,⟨(R Z983 u87 87),Z4980,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1536,Z5984,Z1536,Z1536⟩,⟨(R u45 Z2311 45),Z6886,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z273,Z3774,Z7709,Z273⟩,⟨Z1106,(R Z5133 u78 78),Z1106,Z1106⟩,⟨Z1833,(R Z6200 u94 94),Z1833,Z1833⟩,⟨Z2522,Z7010,Z2522,Z2522⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4367 u63 63) u127 127),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u56 Z1219 56),Z5353,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1986,Z6420,Z1986,Z1986⟩,⟨(R u126 Z2769 126),Z7190,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u45 Z622 45),Z4791,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u28 Z1361 28),Z5658,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6718,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u109 Z3150 109),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,(R (R Z7395 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z748 u16 16),Z4863,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u60 (R u28 Z1420 28) 60),Z5727,(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨(R u43 Z2214 43),(R (R Z6768 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z173,Z3615,(R Z7579 u94 94),Z173⟩,⟨(R u28 Z1004 28),(R (R Z5028 u63 63) u127 127),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R Z1619 u87 87),Z6046,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2331 45),(R (R Z6924 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u23 Z314 23),Z3868,Z7837,(R u23 Z314 23)⟩,⟨Z1134,(R Z5172 u78 78),Z1134,Z1134⟩,⟨Z1879,(R (R Z6264 u16 16) u80 80),Z1879,Z1879⟩,⟨Z2575,(R (R Z7065 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z484,Z4560,Z484,Z484⟩,⟨Z1284,Z5438,Z1284,Z1284⟩,⟨Z2044,Z6510,Z2044,Z2044⟩,⟨(R u56 Z2850 56),(R (R Z7299 u16 16) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,(R Z7425 u94 94),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4908 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1471,(R (R Z5778 u63 63) u127 127),Z1471,Z1471⟩,⟨(R u107 Z2237 107),Z6789,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z191,Z3668,Z7623,Z191⟩,⟨(R Z1036 u92 92),(R Z5076 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6090,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6950 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z356,(R (R Z4117 u63 63) u127 127),Z356,Z356⟩,⟨(R u23 Z1158 23),(R (R Z5221 u63 63) u127 127),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u109 Z1924 109),(R Z6314 u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7104,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4690 u63 63) u127 127),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1312,(R (R Z5502 u63 63) u127 127),Z1312,Z1312⟩,⟨(R u56 Z2061 56),Z6606,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2942,(R (R Z7320 u16 16) u80 80),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,(R Z7459 u94 94),(R u65 Z69 65)⟩,⟨Z930,Z4939,Z930,Z930⟩,⟨(R Z1514 u94 94),Z5954,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2269 107),Z6825,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z247,Z3735,Z7673,Z247⟩,⟨(R Z1094 u87 87),(R Z5116 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1781,Z6140,Z1781,Z1781⟩,⟨(R u113 Z2509 113),Z6977,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z383,Z4216,Z383,Z383⟩,⟨(R u23 Z1204 23),(R (R Z5291 u63 63) u127 127),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1967,Z6372,Z1967,Z1967⟩,⟨(R u113 Z2713 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u28 Z573 28),(R Z4760 u78 78),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1332,Z5620,Z1332,Z1332⟩,⟨Z2088,Z6666,Z2088,Z2088⟩,⟨(R u107 Z3041 107),(R (R Z7340 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3553,Z7508,(R u65 Z127 65)⟩,⟨(R Z988 u87 87),(R (R Z4990 u63 63) u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1545 u62 62),Z6002,(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u109 Z2315 109),(R Z6892 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z285,Z3823,(R Z7776 u94 94),Z285⟩,⟨Z1110,(R Z5142 u78 78),Z1110,Z1110⟩,⟨Z1850,Z6214,Z1850,Z1850⟩,⟨(R u49 Z2528 49),Z7018,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4466 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1239,(R (R Z5362 u63 63) u127 127),Z1239,Z1239⟩,⟨Z1991,Z6440,Z1991,Z1991⟩,⟨(R Z2783 u120 120),Z7215,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u109 Z659 109),Z4806,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1386,(R (R Z5679 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2170,Z6725,Z2170,Z2170⟩,⟨(R u126 Z3189 126),(R (R Z7372 u16 16) u80 80),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,Z7403,(R u65 Z24 65)⟩,⟨Z764,Z4871,Z764,Z764⟩,⟨(R u60 (R u28 Z1426 28) 60),(R (R Z5742 u63 63) u127 127),(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨(R u43 Z2224 43),(R (R Z6773 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z177,Z3619,(R Z7599 u94 94),Z177⟩,⟨Z1008,(R (R Z5046 u63 63) u127 127),Z1008,Z1008⟩,⟨(R (R Z1623 u87 87) u127 127),Z6056,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u45 Z2338 45),(R (R Z6928 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z331,(R Z3980 u78 78),Z331,Z331⟩,⟨(R Z1143 u94 94),(R (R (R Z5182 u63 63) u78 78) u127 127),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1884,(R (R Z6273 u16 16) u80 80),Z1884,Z1884⟩,⟨(R u113 Z2602 113),Z7077,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z495,(R (R Z4588 u63 63) u127 127),Z495,Z495⟩,⟨Z1292,(R (R Z5453 u63 63) u127 127),Z1292,Z1292⟩,⟨Z2049,(R Z6572 u94 94),Z2049,Z2049⟩,⟨(R u56 Z2859 56),(R (R Z7303 u16 16) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,Z7430,(R u1 Z41 1)⟩,⟨Z904,(R Z4912 u78 78),Z904,Z904⟩,⟨Z1487,(R (R Z5795 u63 63) u127 127),Z1487,Z1487⟩,⟨(R u107 Z2241 107),(R Z6797 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3680,Z7628,(R u1 Z200 1)⟩,⟨(R Z1040 u92 92),(R Z5080 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1754,(R (R Z6106 u16 16) u80 80),Z1754,Z1754⟩,⟨(R (R Z2458 u16 16) u64 64),Z6959,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z363,(R Z4124 u78 78),Z363,Z363⟩,⟨(R u23 Z1162 23),Z5242,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u109 Z1936 109),Z6326,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2670,Z7113,Z2670,Z2670⟩⟩,⟨⟨(R u43 Z531 43),(R Z4733 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1316,Z5598,Z1316,Z1316⟩,⟨(R u56 Z2065 56),Z6620,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u60 Z2962 60),(R (R Z7325 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨Z88,Z3498,Z7466,Z88⟩,⟨Z934,Z4946,Z934,Z934⟩,⟨Z1521,Z5962,Z1521,Z1521⟩,⟨(R u107 Z2275 107),(R Z6851 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z262,Z3759,Z7679,Z262⟩,⟨Z1098,(R Z5121 u78 78),Z1098,Z1098⟩,⟨(R u43 Z1792 43),Z6158,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2513 113),(R Z7001 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z391,(R (R Z4251 u63 63) u127 127),Z391,Z391⟩,⟨(R u56 (R u23 Z1208 23) 56),(R (R Z5326 u63 63) u127 127),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z1975,Z6382,Z1975,Z1975⟩,⟨(R u113 Z2720 113),(R (R (R Z7179 u16 16) u80 80) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z606,Z4768,Z606,Z606⟩,⟨Z1353,Z5633,Z1353,Z1353⟩,⟨(R Z2098 u120 120),Z6680,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u60 (R u28 Z3067 28) 60),(R (R Z7347 u16 16) u80 80),(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩⟩,⟨⟨⟨Z141,Z3570,Z7552,Z141⟩,⟨Z992,Z4994,Z992,Z992⟩,⟨Z1575,Z6012,Z1575,Z1575⟩,⟨(R u109 Z2319 109),Z6898,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3829,(R Z7782 u94 94),(R Z294 u78 78)⟩,⟨Z1114,(R Z5150 u78 78),Z1114,Z1114⟩,⟨Z1859,(R (R Z6234 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u49 Z2532 49),Z7027,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4492,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1250 u87 87) u120 120),Z5374,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z1995,Z6466,Z1995,Z1995⟩,⟨(R u56 (R u23 Z2797 23) 56),Z7246,(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨(R Z665 u78 78),Z4830,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1400,(R (R Z5697 u63 63) u127 127),Z1400,Z1400⟩,⟨Z2177,(R (R Z6732 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u126 (R Z3209 u94 94) 126),(R (R Z7377 u16 16) u80 80),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3392,Z7408,(R u65 Z28 65)⟩,⟨(R Z775 u80 80),(R (R Z4882 u63 63) u127 127),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u60 (R u28 Z1431 28) 60),Z5756,(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u107 Z2228 107),(R (R Z6777 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z182,Z3635,(R Z7603 u94 94),Z182⟩,⟨Z1019,(R Z5061 u78 78),Z1019,Z1019⟩,⟨(R u28 Z1630 28),Z6070,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u109 Z2360 109),Z6933,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z344,(R (R Z4048 u63 63) u127 127),Z344,Z344⟩,⟨(R u23 Z1149 23),Z5199,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1888,(R (R Z6280 u16 16) u80 80),Z1888,Z1888⟩,⟨(R u113 Z2612 113),Z7090,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z505,(R (R Z4620 u63 63) u127 127),Z505,Z505⟩,⟨Z1304,Z5474,Z1304,Z1304⟩,⟨Z2053,(R Z6580 u94 94),Z2053,Z2053⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7308 u16 16) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,Z7441,(R u1 Z45 1)⟩,⟨Z908,(R Z4916 u78 78),Z908,Z908⟩,⟨Z1492,(R (R Z5810 u63 63) u127 127),Z1492,Z1492⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6806,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3707,(R Z7654 u94 94),(R u65 Z226 65)⟩,⟨Z1067,(R Z5090 u78 78),Z1067,Z1067⟩,⟨Z1770,Z6114,Z1770,Z1770⟩,⟨(R Z2483 u80 80),Z6965,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z372,(R Z4140 u78 78),Z372,Z372⟩,⟨(R u23 Z1166 23),Z5258,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1950,Z6336,Z1950,Z1950⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7140 u94 94),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z548 107),Z4743,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u28 Z1320 28),Z5608,(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨(R u56 Z2069 56),Z6642,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2982,(R (R Z7329 u16 16) u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3521,Z7480,(R u1 Z100 1)⟩,⟨Z970,Z4960,Z970,Z970⟩,⟨Z1527,Z5972,Z1527,Z1527⟩,⟨(R u45 Z2300 45),Z6874,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z267,Z3763,(R Z7701 u94 94),Z267⟩,⟨Z1102,(R Z5128 u78 78),Z1102,Z1102⟩,⟨(R u107 Z1819 107),Z6178,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2517 113),(R Z7005 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4310 u63 63) u127 127),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u56 Z1214 56),Z5346,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1982,Z6392,Z1982,Z1982⟩,⟨Z2734,(R (R Z7184 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z615 u92 92),Z4774,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1357 u92 92),Z5653,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2102,Z6713,Z2102,Z2102⟩,⟨(R u45 Z3125 45),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨Z161,Z3585,Z7561,Z161⟩,⟨Z996,Z5004,Z996,Z996⟩,⟨(R u23 Z1583 23),Z6020,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2323 109),(R Z6908 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3847,(R Z7788 u94 94),(R Z298 u78 78)⟩,⟨Z1121,(R Z5157 u78 78),Z1121,Z1121⟩,⟨Z1864,(R (R Z6242 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u113 Z2552 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z466,(R (R Z4511 u63 63) u127 127),Z466,Z466⟩,⟨Z1254,Z5384,Z1254,Z1254⟩,⟨Z2018,Z6476,Z2018,Z2018⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),Z7279,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z693 u16 16),Z4840,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1409 u92 92),Z5710,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2197,Z6743,Z2197,Z2197⟩,⟨Z3319,(R (R Z7384 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3337,(R (R Z7390 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z724,Z4859,Z724,Z724⟩,⟨(R u60 (R u28 Z1417 28) 60),Z5720,(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨Z2205,(R (R Z6765 u16 16) u80 80),Z2205,Z2205⟩⟩,⟨⟨Z166,Z3603,Z7573,Z166⟩,⟨Z1001,Z5015,Z1001,Z1001⟩,⟨Z1601,(R (R Z6040 u16 16) u80 80),Z1601,Z1601⟩,⟨(R u109 Z2328 109),(R (R Z6920 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u23 Z308 23),Z3861,Z7823,(R u23 Z308 23)⟩,⟨Z1128,(R Z5166 u78 78),Z1128,Z1128⟩,⟨Z1875,(R (R (R Z6258 u16 16) u80 80) u94 94),Z1875,Z1875⟩,⟨(R u113 Z2557 113),(R (R Z7062 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z478,(R (R Z4551 u63 63) u127 127),Z478,Z478⟩,⟨Z1279,(R (R Z5407 u63 63) u127 127),Z1279,Z1279⟩,⟨Z2035,Z6486,Z2035,Z2035⟩,⟨(R u56 Z2844 56),(R (R Z7295 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3399,Z7418,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4904 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1467,Z5769,Z1467,Z1467⟩,⟨(R u107 Z2234 107),Z6785,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z188,Z3653,Z7612,Z188⟩,⟨Z1028,(R Z5068 u78 78),Z1028,Z1028⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6084,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6942,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z352 u87 87),Z4092,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1154 23),Z5210,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u45 Z1899 45),Z6296,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2626,Z7101,Z2626,Z2626⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4648 u63 63) u127 127),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u28 Z1309 28),Z5489,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2058,(R Z6592 u94 94),Z2058,Z2058⟩,⟨(R u113 Z2928 113),(R (R Z7315 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3467,(R Z7456 u94 94),(R u65 Z66 65)⟩,⟨Z924,Z4926,Z924,Z924⟩,⟨Z1509,(R (R Z5846 u63 63) u127 127),Z1509,Z1509⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6815,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩⟩,⟨⟨(R u65 Z237 65),Z3716,Z7662,(R u65 Z237 65)⟩,⟨(R Z1090 u87 87),(R Z5097 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1778,Z6126,Z1778,Z1778⟩,⟨(R u113 Z2506 113),(R Z6973 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4172 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1201,Z5272,Z1201,Z1201⟩,⟨Z1964,Z6356,Z1964,Z1964⟩,⟨(R u49 Z2694 49),Z7163,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4755 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1325,(R (R Z5616 u63 63) u127 127),Z1325,Z1325⟩,⟨Z2082,Z6660,Z2082,Z2082⟩,⟨(R Z2996 u124 124),(R (R Z7337 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3533,Z7496,(R u65 Z118 65)⟩,⟨(R Z984 u87 87),Z4981,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1540,Z5986,Z1540,Z1540⟩,⟨(R u45 Z2312 45),Z6887,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z276,Z3813,(R Z7771 u94 94),Z276⟩,⟨Z1107,(R (R (R Z5137 u63 63) u78 78) u127 127),Z1107,Z1107⟩,⟨Z1837,Z6202,Z1837,Z1837⟩,⟨(R u49 Z2523 49),Z7011,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z406,(R (R Z4368 u63 63) u127 127),Z406,Z406⟩,⟨(R u56 Z1220 56),Z5354,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1988,Z6428,Z1988,Z1988⟩,⟨(R u126 Z2777 126),Z7191,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u45 Z628 45),Z4792,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u28 Z1362 28),(R (R Z5662 u63 63) u127 127),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6719,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 Z3151 109),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,Z7398,(R u65 Z21 65)⟩,⟨(R Z749 u16 16),(R (R Z4867 u63 63) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u28 Z1421 28),(R (R Z5731 u63 63) u127 127),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u43 Z2216 43),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z174,Z3616,Z7584,Z174⟩,⟨Z1005,Z5030,Z1005,Z1005⟩,⟨(R (R Z1620 u87 87) u127 127),Z6048,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u45 Z2333 45),(R (R Z6925 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u23 Z320 23),Z3875,Z7838,(R u23 Z320 23)⟩,⟨Z1137,(R Z5173 u78 78),Z1137,Z1137⟩,⟨Z1881,(R (R Z6266 u16 16) u80 80),Z1881,Z1881⟩,⟨(R u49 Z2578 49),Z7070,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z485,Z4568,Z485,Z485⟩,⟨Z1286,(R (R Z5442 u63 63) u127 127),Z1286,Z1286⟩,⟨Z2046,Z6518,Z2046,Z2046⟩,⟨(R u56 Z2852 56),(R (R Z7300 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,Z7426,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4909 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1473,(R (R Z5782 u63 63) u127 127),Z1473,Z1473⟩,⟨(R u107 Z2238 107),Z6790,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z192,Z3672,Z7624,Z192⟩,⟨(R Z1037 u92 92),(R Z5077 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6092,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2435,Z6953,Z2435,Z2435⟩⟩,⟨⟨Z357,(R (R Z4118 u63 63) u127 127),Z357,Z357⟩,⟨(R u23 Z1159 23),Z5235,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u109 Z1925 109),(R Z6316 u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2647 56),(R Z7109 u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4692 u63 63) u127 127),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1313,Z5587,Z1313,Z1313⟩,⟨Z2062,Z6610,Z2062,Z2062⟩,⟨Z2946,(R (R Z7321 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3493,Z7463,(R u65 Z70 65)⟩,⟨Z931,Z4940,Z931,Z931⟩,⟨(R Z1515 u94 94),Z5956,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2270 107),Z6826,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z249,Z3737,Z7674,Z249⟩,⟨Z1095,(R Z5117 u78 78),Z1095,Z1095⟩,⟨Z1782,Z6150,Z1782,Z1782⟩,⟨(R u113 Z2510 113),Z6978,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z385,Z4236,Z385,Z385⟩,⟨(R u56 (R u23 Z1205 23) 56),(R (R Z5297 u63 63) u127 127),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z1969,Z6374,Z1969,Z1969⟩,⟨(R u113 Z2714 113),(R (R Z7175 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u28 Z579 28),(R Z4761 u78 78),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1341,(R (R Z5624 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2090,Z6674,Z2090,Z2090⟩,⟨(R u107 Z3045 107),(R (R Z7341 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3555,Z7509,(R u65 Z128 65)⟩,⟨Z989,Z4991,Z989,Z989⟩,⟨Z1572,Z6006,Z1572,Z1572⟩,⟨(R u109 Z2316 109),Z6895,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z286,Z3826,(R Z7777 u94 94),Z286⟩,⟨Z1111,(R Z5143 u78 78),Z1111,Z1111⟩,⟨Z1853,Z6218,Z1853,Z1853⟩,⟨(R u49 Z2529 49),Z7022,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4467 u63 63) u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1241,Z5363,Z1241,Z1241⟩,⟨Z1992,Z6450,Z1992,Z1992⟩,⟨Z2787,(R Z7218 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u109 Z660 109),Z4808,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1397,Z5682,Z1397,Z1397⟩,⟨Z2173,Z6726,Z2173,Z2173⟩,⟨(R u128 (R u126 Z3195 126) 128),(R (R Z7373 u16 16) u80 80),(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,Z7405,(R u65 Z25 65)⟩,⟨(R Z772 u80 80),(R (R Z4875 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u60 (R u28 Z1428 28) 60),(R (R Z5746 u63 63) u127 127),(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨(R u43 Z2225 43),(R (R Z6774 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z178,Z3620,(R Z7600 u94 94),Z178⟩,⟨(R u28 Z1009 28),(R (R Z5050 u63 63) u127 127),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R (R Z1624 u87 87) u127 127),Z6058,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u109 Z2356 109),(R (R Z6929 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z333,Z4004,Z333,Z333⟩,⟨(R Z1145 u94 94),(R (R (R Z5186 u63 63) u78 78) u127 127),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1885,(R (R Z6274 u16 16) u80 80),Z1885,Z1885⟩,⟨(R u113 Z2603 113),Z7079,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z499,Z4592,Z499,Z499⟩,⟨Z1293,Z5459,Z1293,Z1293⟩,⟨Z2050,(R Z6574 u94 94),Z2050,Z2050⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7304 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,Z7431,(R u1 Z42 1)⟩,⟨Z905,(R Z4913 u78 78),Z905,Z905⟩,⟨Z1488,Z5797,Z1488,Z1488⟩,⟨Z2242,Z6801,Z2242,Z2242⟩⟩,⟨⟨(R u1 Z206 1),Z3683,(R Z7634 u94 94),(R u1 Z206 1)⟩,⟨(R Z1041 u92 92),(R Z5082 u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1755,(R (R Z6108 u16 16) u80 80),Z1755,Z1755⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6962 u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z365,(R Z4126 u78 78),Z365,Z365⟩,⟨(R u23 Z1163 23),(R (R Z5246 u63 63) u127 127),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1939,Z6330,Z1939,Z1939⟩,⟨(R (R Z2675 u120 120) u124 124),Z7114,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z542 107),Z4734,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1317,Z5601,Z1317,Z1317⟩,⟨(R u56 Z2066 56),Z6630,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R Z2971 u62 62),(R (R Z7326 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3500,Z7474,(R u1 Z89 1)⟩,⟨Z936,Z4947,Z936,Z936⟩,⟨Z1522,(R (R Z5966 u16 16) u80 80),Z1522,Z1522⟩,⟨(R u107 Z2277 107),Z6858,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z263,Z3760,Z7682,Z263⟩,⟨Z1099,(R Z5122 u78 78),Z1099,Z1099⟩,⟨(R u43 Z1793 43),Z6160,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2514 113),(R Z7002 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z392,(R (R Z4252 u63 63) u127 127),Z392,Z392⟩,⟨(R u23 Z1209 23),Z5341,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1976,Z6384,Z1976,Z1976⟩,⟨(R u113 Z2725 113),(R (R Z7180 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4769,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5637 u63 63) u127 127),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R Z2099 u120 120),Z6682,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7349 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨Z158,Z3572,Z7553,Z158⟩,⟨Z993,(R (R Z5001 u63 63) u127 127),Z993,Z993⟩,⟨(R u23 Z1577 23),Z6014,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2320 109),(R (R Z6901 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3830,(R Z7783 u94 94),(R Z295 u78 78)⟩,⟨Z1115,(R Z5151 u78 78),Z1115,Z1115⟩,⟨Z1861,(R (R Z6236 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u113 Z2549 113),Z7028,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z455,Z4496,Z455,Z455⟩,⟨(R (R Z1251 u87 87) u120 120),Z5375,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z1996,Z6470,Z1996,Z1996⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z7257 u94 94),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z677,Z4831,Z677,Z677⟩,⟨Z1401,(R (R Z5701 u63 63) u127 127),Z1401,Z1401⟩,⟨Z2178,Z6734,Z2178,Z2178⟩,⟨(R u128 (R u126 Z3306 126) 128),(R (R Z7379 u16 16) u80 80),(R u128 (R u126 Z3306 126) 128),(R u128 (R u126 Z3306 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3393,Z7411,(R u65 Z29 65)⟩,⟨Z776,Z4884,Z776,Z776⟩,⟨(R u60 (R u28 Z1432 28) 60),(R (R Z5760 u63 63) u127 127),(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨(R u107 Z2229 107),Z6779,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z184,Z3637,Z7605,Z184⟩,⟨Z1021,(R Z5063 u78 78),Z1021,Z1021⟩,⟨(R u28 Z1636 28),Z6072,(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6934,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4052 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1150 23),Z5200,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1889,(R (R Z6282 u16 16) u80 80),Z1889,Z1889⟩,⟨(R u113 Z2613 113),Z7091,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z506 u78 78),Z4624,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1305,Z5476,Z1305,Z1305⟩,⟨Z2054,(R Z6582 u94 94),Z2054,Z2054⟩,⟨Z2893,(R (R (R Z7311 u16 16) u80 80) u94 94),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3462,Z7442,(R u65 Z62 65)⟩,⟨Z920,(R (R (R Z4920 u63 63) u78 78) u127 127),Z920,Z920⟩,⟨Z1503,Z5818,Z1503,Z1503⟩,⟨(R u43 Z2246 43),(R Z6809 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u65 Z227 65),Z3708,(R Z7655 u94 94),(R u65 Z227 65)⟩,⟨Z1076,(R Z5091 u78 78),Z1076,Z1076⟩,⟨Z1771,Z6116,Z1771,Z1771⟩,⟨(R u49 Z2490 49),Z6966,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4144 u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u23 Z1167 23),(R (R Z5267 u63 63) u127 127),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1955,Z6338,Z1955,Z1955⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7142 u94 94),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z551 107),Z4744,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u28 Z1321 28),Z5609,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2076,Z6646,Z2076,Z2076⟩,⟨(R u126 Z2989 126),(R (R Z7330 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3525,Z7483,(R u1 Z101 1)⟩,⟨Z971,Z4961,Z971,Z971⟩,⟨Z1530,Z5974,Z1530,Z1530⟩,⟨(R u45 Z2301 45),Z6875,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z268,Z3764,(R Z7702 u94 94),Z268⟩,⟨Z1103,(R Z5130 u78 78),Z1103,Z1103⟩,⟨(R u107 Z1827 107),Z6186,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2518 113),(R Z7006 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4312 u63 63) u127 127),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1215,Z5347,Z1215,Z1215⟩,⟨Z1983,Z6394,Z1983,Z1983⟩,⟨(R u56 Z2750 56),(R (R Z7185 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4783 u63 63) u127 127),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1358 u94 94),Z5654,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6715 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨Z162,Z3589,(R Z7569 u94 94),Z162⟩,⟨(R u28 Z997 28),Z5006,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1584,Z6030,Z1584,Z1584⟩,⟨(R u109 Z2324 109),Z6911,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3854,(R Z7791 u94 94),(R Z299 u78 78)⟩,⟨Z1122,(R Z5158 u78 78),Z1122,Z1122⟩,⟨Z1867,(R (R Z6244 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u113 Z2553 113),(R (R Z7054 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z471,(R (R Z4512 u63 63) u127 127),Z471,Z471⟩,⟨Z1255,Z5385,Z1255,Z1255⟩,⟨Z2020,Z6478,Z2020,Z2020⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),Z7280,(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z694 u16 16),Z4841,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1410 u92 92),Z5711,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2201,Z6744,Z2201,Z2201⟩,⟨Z3321,(R (R Z7385 u16 16) u80 80),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3351,(R (R Z7392 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z746 u16 16),Z4860,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u28 Z1418 28),(R (R Z5724 u63 63) u127 127),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2206,(R (R Z6766 u16 16) u80 80),Z2206,Z2206⟩⟩,⟨⟨Z167,Z3613,Z7574,Z167⟩,⟨Z1002,(R (R Z5020 u63 63) u127 127),Z1002,Z1002⟩,⟨Z1604,Z6042,Z1604,Z1604⟩,⟨Z2329,(R (R Z6921 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z309,Z3863,Z7833,Z309⟩,⟨Z1131,(R Z5167 u78 78),Z1131,Z1131⟩,⟨Z1876,(R (R (R Z6260 u16 16) u80 80) u94 94),Z1876,Z1876⟩,⟨(R u113 Z2558 113),(R (R Z7063 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z480,(R (R Z4552 u63 63) u127 127),Z480,Z480⟩,⟨Z1281,(R (R Z5411 u63 63) u127 127),Z1281,Z1281⟩,⟨Z2038,(R Z6498 u94 94),Z2038,Z2038⟩,⟨(R u56 Z2846 56),(R (R Z7296 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨Z35,Z3401,Z7419,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4905 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1468,(R (R Z5773 u63 63) u127 127),Z1468,Z1468⟩,⟨(R u107 Z2235 107),Z6786,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z189,Z3654,Z7618,Z189⟩,⟨Z1031,(R (R (R Z5072 u63 63) u78 78) u127 127),Z1031,Z1031⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6086,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6943,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z353,Z4100,Z353,Z353⟩,⟨(R u23 Z1155 23),Z5215,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1913,Z6302,Z1913,Z1913⟩,⟨Z2628,Z7102,Z2628,Z2628⟩⟩,⟨⟨Z512,Z4656,Z512,Z512⟩,⟨(R u28 Z1310 28),(R (R Z5493 u63 63) u127 127),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u56 Z2059 56),(R Z6594 u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u113 Z2934 113),(R (R Z7316 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,(R Z7457 u94 94),(R u65 Z67 65)⟩,⟨Z926,Z4927,Z926,Z926⟩,⟨Z1510,(R (R Z5856 u63 63) u127 127),Z1510,Z1510⟩,⟨(R u43 Z2251 43),(R Z6820 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3719,Z7668,(R u65 Z239 65)⟩,⟨(R Z1091 u87 87),(R (R (R Z5101 u63 63) u78 78) u127 127),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1779,(R Z6134 u94 94),Z1779,Z1779⟩,⟨(R u113 Z2507 113),Z6975,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z380,(R (R (R Z4186 u63 63) u78 78) u127 127),Z380,Z380⟩,⟨(R u23 Z1202 23),(R (R Z5276 u63 63) u127 127),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1965,Z6358,Z1965,Z1965⟩,⟨(R u113 Z2708 113),Z7164,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z559,(R Z4757 u78 78),Z559,Z559⟩,⟨Z1326,Z5617,Z1326,Z1326⟩,⟨Z2084,Z6662,Z2084,Z2084⟩,⟨Z2999,(R (R Z7338 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3536,(R Z7503 u94 94),(R u65 Z125 65)⟩,⟨(R Z985 u87 87),Z4983,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1541 u62 62),(R Z5994 u94 94),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u109 Z2313 109),Z6888,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z277,Z3816,(R Z7772 u94 94),Z277⟩,⟨Z1108,(R Z5138 u78 78),Z1108,Z1108⟩,⟨Z1841,Z6206,Z1841,Z1841⟩,⟨(R u49 Z2525 49),Z7012,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4432,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u56 Z1221 56),Z5355,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1989,Z6432,Z1989,Z1989⟩,⟨(R u126 Z2778 126),(R Z7193 u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4798 u63 63) u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u28 Z1364 28),Z5664,(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6722 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 (R u126 Z3185 126) 128),(R (R (R Z7368 u16 16) u80 80) u94 94),(R u128 (R u126 Z3185 126) 128),(R u128 (R u126 Z3185 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,Z7399,(R u65 Z22 65)⟩,⟨Z750,Z4868,Z750,Z750⟩,⟨(R u60 (R u28 Z1422 28) 60),Z5733,(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨(R u43 Z2222 43),(R (R Z6771 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z175,Z3617,(R Z7597 u94 94),Z175⟩,⟨(R u28 Z1006 28),(R (R Z5035 u63 63) u127 127),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R Z1621 u127 127),Z6052,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 Z2334 45),(R (R Z6926 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z328,Z3881,Z7840,Z328⟩,⟨Z1140,(R (R (R Z5177 u63 63) u78 78) u127 127),Z1140,Z1140⟩,⟨Z1882,(R (R Z6270 u16 16) u80 80),Z1882,Z1882⟩,⟨(R u49 Z2579 49),(R Z7073 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z488,Z4572,Z488,Z488⟩,⟨Z1287,Z5443,Z1287,Z1287⟩,⟨Z2047,Z6522,Z2047,Z2047⟩,⟨(R u56 Z2853 56),(R (R Z7301 u16 16) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3434,Z7428,(R u1 Z39 1)⟩,⟨Z883,(R Z4910 u78 78),Z883,Z883⟩,⟨Z1475,Z5789,Z1475,Z1475⟩,⟨(R u107 Z2239 107),Z6793,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z193,Z3675,Z7625,Z193⟩,⟨Z1038,(R Z5078 u78 78),Z1038,Z1038⟩,⟨Z1731,Z6094,Z1731,Z1731⟩,⟨(R Z2456 u64 64),Z6954,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z359,(R (R Z4119 u63 63) u127 127),Z359,Z359⟩,⟨(R u23 Z1160 23),Z5237,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u109 Z1930 109),Z6318,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u60 Z2648 60),Z7111,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4706 u63 63) u127 127),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1314,Z5593,Z1314,Z1314⟩,⟨(R u56 Z2063 56),Z6614,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u60 Z2949 60),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,Z7464,(R u65 Z71 65)⟩,⟨Z932,Z4941,Z932,Z932⟩,⟨(R Z1516 u94 94),Z5958,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2272 107),(R Z6849 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z258,Z3756,Z7675,Z258⟩,⟨Z1096,(R Z5118 u78 78),Z1096,Z1096⟩,⟨Z1784,Z6152,Z1784,Z1784⟩,⟨(R u113 Z2511 113),Z6979,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z386,(R (R Z4249 u63 63) u127 127),Z386,Z386⟩,⟨(R u23 Z1206 23),(R (R Z5302 u63 63) u127 127),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1972,Z6378,Z1972,Z1972⟩,⟨(R u113 Z2718 113),(R (R Z7176 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4763 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1342,Z5625,Z1342,Z1342⟩,⟨Z2093,Z6676,Z2093,Z2093⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7344 u16 16) u80 80) u94 94),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3557,(R Z7533 u94 94),(R u65 Z130 65)⟩,⟨Z990,Z4992,Z990,Z990⟩,⟨Z1573,Z6008,Z1573,Z1573⟩,⟨(R u109 Z2317 109),Z6896,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z289,Z3827,(R Z7778 u94 94),Z289⟩,⟨Z1112,(R (R (R Z5147 u63 63) u78 78) u127 127),Z1112,Z1112⟩,⟨Z1856,Z6222,Z1856,Z1856⟩,⟨(R u49 Z2530 49),Z7023,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4468 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1244,(R (R Z5372 u63 63) u127 127),Z1244,Z1244⟩,⟨Z1993,(R Z6458 u94 94),Z1993,Z1993⟩,⟨(R u56 (R u23 Z2791 23) 56),(R Z7229 u94 94),(R u56 (R u23 Z2791 23) 56),(R u56 (R u23 Z2791 23) 56)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4812 u63 63) u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1398,(R (R Z5686 u63 63) u127 127),Z1398,Z1398⟩,⟨Z2175,Z6727,Z2175,Z2175⟩,⟨(R u128 (R u126 Z3196 126) 128),(R (R Z7374 u16 16) u80 80),(R u128 (R u126 Z3196 126) 128),(R u128 (R u126 Z3196 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3378,Z7406,(R u65 Z26 65)⟩,⟨(R Z773 u80 80),Z4876,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u60 (R u28 Z1429 28) 60),Z5753,(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨(R u107 Z2226 107),(R (R Z6775 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z179,Z3632,(R Z7601 u94 94),Z179⟩,⟨Z1016,(R Z5057 u78 78),Z1016,Z1016⟩,⟨Z1625,(R Z6066 u94 94),Z1625,Z1625⟩,⟨(R u109 Z2357 109),(R (R Z6930 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z335,Z4012,Z335,Z335⟩,⟨(R Z1146 u94 94),Z5197,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1886,(R (R Z6276 u16 16) u80 80),Z1886,Z1886⟩,⟨(R u113 Z2604 113),Z7083,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z500,Z4596,Z500,Z500⟩,⟨Z1301,(R (R Z5463 u63 63) u127 127),Z1301,Z1301⟩,⟨Z2051,(R Z6576 u94 94),Z2051,Z2051⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7305 u16 16) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3455,Z7432,(R u1 Z43 1)⟩,⟨Z906,(R Z4914 u78 78),Z906,Z906⟩,⟨Z1489,(R (R Z5801 u63 63) u127 127),Z1489,Z1489⟩,⟨(R u43 Z2243 43),Z6802,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u65 Z221 65),Z3684,(R Z7652 u94 94),(R u65 Z221 65)⟩,⟨Z1042,(R Z5083 u78 78),Z1042,Z1042⟩,⟨Z1756,Z6110,Z1756,Z1756⟩,⟨(R (R Z2460 u16 16) u64 64),Z6963,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z366,(R Z4131 u78 78),Z366,Z366⟩,⟨(R u23 Z1164 23),Z5248,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1943,Z6332,Z1943,Z1943⟩,⟨(R (R Z2676 u120 120) u124 124),Z7115,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z545 107),Z4739,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u28 Z1318 28),Z5603,(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨Z2067,Z6634,Z2067,Z2067⟩,⟨(R u126 Z2978 126),(R (R Z7327 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3501,Z7475,(R u1 Z91 1)⟩,⟨(R u23 Z941 23),(R (R Z4951 u63 63) u127 127),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1524,(R (R Z5968 u16 16) u80 80),Z1524,Z1524⟩,⟨(R Z2294 u124 124),Z6865,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z264,Z3761,Z7683,Z264⟩,⟨Z1100,(R (R (R Z5126 u63 63) u78 78) u127 127),Z1100,Z1100⟩,⟨(R u107 Z1815 107),(R (R Z6170 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2515 113),(R Z7003 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z395,Z4262,Z395,Z395⟩,⟨(R u56 (R u23 Z1210 23) 56),Z5342,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z1979,Z6386,Z1979,Z1979⟩,⟨(R u113 Z2726 113),(R (R Z7182 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4771,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5642 u63 63) u127 127),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R Z2100 u120 120),Z6690,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3105,(R (R Z7350 u16 16) u80 80),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z159,Z3581,Z7557,Z159⟩,⟨(R u28 Z994 28),Z5002,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1578,Z6016,Z1578,Z1578⟩,⟨(R u109 Z2321 109),Z6904,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z296,Z3831,(R Z7784 u94 94),Z296⟩,⟨Z1116,(R Z5152 u78 78),Z1116,Z1116⟩,⟨Z1862,(R (R Z6238 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u113 Z2550 113),Z7031,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z459,(R (R Z4509 u63 63) u127 127),Z459,Z459⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R Z5381 u63 63) u127 127),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2009,Z6472,Z2009,Z2009⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z7261 u94 94),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z688,Z4833,Z688,Z688⟩,⟨(R Z1407 u92 92),Z5708,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2180,Z6735,Z2180,Z2180⟩,⟨(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128),(R (R Z7380 u16 16) u80 80),(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128),(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3394,(R Z7414 u94 94),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4888 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u60 (R u28 Z1433 28) 60),Z5761,(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u107 Z2230 107),Z6780,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z185,Z3639,Z7606,Z185⟩,⟨Z1022,(R Z5065 u78 78),Z1022,Z1022⟩,⟨(R (R Z1649 u16 16) u64 64),Z6074,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6937 u94 94),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z349 u87 87),Z4060,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1151 23),Z5201,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1890,(R (R Z6284 u16 16) u80 80),Z1890,Z1890⟩,⟨(R u113 Z2614 113),Z7092,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4632,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1306,(R (R Z5480 u63 63) u127 127),Z1306,Z1306⟩,⟨(R u56 Z2055 56),(R Z6586 u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u49 Z2902 49),(R (R Z7312 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,(R Z7453 u94 94),(R u65 Z63 65)⟩,⟨Z921,Z4922,Z921,Z921⟩,⟨Z1504,(R (R Z5827 u63 63) u127 127),Z1504,Z1504⟩,⟨(R u43 Z2247 43),Z6810,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u65 Z231 65),Z3710,(R Z7656 u94 94),(R u65 Z231 65)⟩,⟨Z1077,(R Z5093 u78 78),Z1077,Z1077⟩,⟨Z1772,Z6120,Z1772,Z1772⟩,⟨(R u49 Z2496 49),Z6967,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4152 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u23 Z1168 23),Z5269,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1956,Z6340,Z1956,Z1956⟩,⟨Z2681,Z7149,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4750 u63 63) u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u28 Z1322 28),Z5610,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2077,Z6654,Z2077,Z2077⟩,⟨(R u126 Z2990 126),(R (R Z7332 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3527,Z7489,(R u65 Z115 65)⟩,⟨Z972,(R (R Z4965 u63 63) u127 127),Z972,Z972⟩,⟨Z1531,Z5980,Z1531,Z1531⟩,⟨(R u45 Z2309 45),Z6878,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z270,Z3769,Z7707,Z270⟩,⟨Z1104,(R Z5131 u78 78),Z1104,Z1104⟩,⟨(R u107 Z1828 107),Z6190,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2519 113),(R Z7007 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4365 u63 63) u127 127),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u56 Z1216 56),(R (R Z5351 u63 63) u127 127),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1984,Z6404,Z1984,Z1984⟩,⟨(R Z2759 u62 62),(R (R Z7186 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4787,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5655,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6716,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨Z163,Z3598,Z7570,Z163⟩,⟨(R u28 Z998 28),(R (R Z5011 u63 63) u127 127),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u23 Z1586 23),Z6032,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2325 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z300,Z3858,(R Z7792 u94 94),Z300⟩,⟨Z1124,(R Z5160 u78 78),Z1124,Z1124⟩,⟨Z1870,(R (R Z6246 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u113 Z2554 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z472,Z4516,Z472,Z472⟩,⟨Z1275,(R (R Z5389 u63 63) u127 127),Z1275,Z1275⟩,⟨Z2021,Z6480,Z2021,Z2021⟩,⟨(R (R Z2839 u87 87) u127 127),Z7284,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4848 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1411 u92 92),Z5712,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2202,Z6745,Z2202,Z2202⟩,⟨Z3322,(R (R Z7386 u16 16) u80 80),Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3352,(R (R Z7393 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z747 u16 16),Z4861,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u28 Z1419 28),Z5725,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u43 Z2212 43),(R (R Z6767 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z172,Z3614,Z7576,Z172⟩,⟨(R u28 Z1003 28),Z5022,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1610,Z6044,Z1610,Z1610⟩,⟨(R u45 Z2330 45),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u23 Z310 23),Z3866,Z7834,(R u23 Z310 23)⟩,⟨Z1133,(R (R (R Z5171 u63 63) u78 78) u127 127),Z1133,Z1133⟩,⟨Z1878,(R (R Z6262 u16 16) u80 80),Z1878,Z1878⟩,⟨Z2574,(R (R Z7064 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z483,Z4556,Z483,Z483⟩,⟨Z1283,Z5435,Z1283,Z1283⟩,⟨Z2043,Z6506,Z2043,Z2043⟩,⟨(R u56 Z2847 56),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3403,Z7420,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4906 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1470,Z5774,Z1470,Z1470⟩,⟨(R u107 Z2236 107),Z6788,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z190,Z3656,Z7619,Z190⟩,⟨Z1034,(R Z5075 u78 78),Z1034,Z1034⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6088,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6947,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z354,Z4104,Z354,Z354⟩,⟨(R u23 Z1156 23),Z5217,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u109 Z1918 109),Z6304,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7103,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4672 u63 63) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u28 Z1311 28),(R (R Z5498 u63 63) u127 127),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2060,(R Z6596 u94 94),Z2060,Z2060⟩,⟨(R u113 Z2937 113),(R (R Z7317 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,(R Z7458 u94 94),(R u65 Z68 65)⟩,⟨Z927,(R (R Z4936 u63 63) u127 127),Z927,Z927⟩,⟨(R Z1513 u94 94),Z5907,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6824,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩,⟨⟨Z244,Z3733,Z7669,Z244⟩,⟨Z1093,(R Z5115 u78 78),Z1093,Z1093⟩,⟨Z1780,Z6138,Z1780,Z1780⟩,⟨(R u113 Z2508 113),Z6976,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z382,(R (R (R Z4188 u63 63) u78 78) u127 127),Z382,Z382⟩,⟨(R u23 Z1203 23),(R (R Z5284 u63 63) u127 127),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1966,(R Z6366 u94 94),Z1966,Z1966⟩,⟨(R u113 Z2712 113),Z7167,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z565,(R Z4759 u78 78),Z565,Z565⟩,⟨Z1327,Z5618,Z1327,Z1327⟩,⟨Z2086,Z6664,Z2086,Z2086⟩,⟨(R u60 (R u43 Z3009 43) 60),(R (R Z7339 u16 16) u80 80),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,Z7507,(R u65 Z126 65)⟩,⟨Z986,Z4986,Z986,Z986⟩,⟨(R Z1544 u62 62),Z5998,(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u109 Z2314 109),Z6889,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z283,Z3817,(R Z7774 u94 94),Z283⟩,⟨Z1109,(R Z5141 u78 78),Z1109,Z1109⟩,⟨Z1849,Z6210,Z1849,Z1849⟩,⟨(R u49 Z2526 49),Z7016,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z429,(R (R Z4465 u63 63) u127 127),Z429,Z429⟩,⟨Z1238,Z5358,Z1238,Z1238⟩,⟨Z1990,Z6436,Z1990,Z1990⟩,⟨(R u126 Z2780 126),Z7200,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4804,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u28 Z1365 28),(R (R Z5671 u63 63) u127 127),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2155,Z6723,Z2155,Z2155⟩,⟨(R u128 (R u126 Z3186 126) 128),(R (R Z7371 u16 16) u80 80),(R u128 (R u126 Z3186 126) 128),(R u128 (R u126 Z3186 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R Z7402 u94 94),(R u65 Z23 65)⟩,⟨Z761,Z4869,Z761,Z761⟩,⟨(R u60 (R u28 Z1423 28) 60),(R (R Z5737 u63 63) u127 127),(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨(R u43 Z2223 43),(R (R Z6772 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z176,Z3618,(R Z7598 u94 94),Z176⟩,⟨(R u28 Z1007 28),(R (R Z5041 u63 63) u127 127),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R (R Z1622 u87 87) u127 127),Z6054,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u45 Z2336 45),(R (R Z6927 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z330,Z3976,Z7843,Z330⟩,⟨(R Z1142 u94 94),(R Z5178 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1883,(R (R Z6272 u16 16) u80 80),Z1883,Z1883⟩,⟨(R u49 Z2588 49),Z7074,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z489,(R (R Z4586 u63 63) u127 127),Z489,Z489⟩,⟨Z1290,Z5449,Z1290,Z1290⟩,⟨Z2048,(R Z6570 u94 94),Z2048,Z2048⟩,⟨(R u56 Z2856 56),(R (R Z7302 u16 16) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3451,Z7429,(R u1 Z40 1)⟩,⟨Z894,(R Z4911 u78 78),Z894,Z894⟩,⟨Z1477,Z5791,Z1477,Z1477⟩,⟨(R u107 Z2240 107),Z6794,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3677,Z7627,(R u1 Z195 1)⟩,⟨(R Z1039 u92 92),(R Z5079 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1742,Z6102,Z1742,Z1742⟩,⟨(R Z2457 u16 16),Z6956,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z360,(R (R Z4120 u63 63) u127 127),Z360,Z360⟩,⟨(R u23 Z1161 23),Z5239,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u109 Z1931 109),Z6320,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2664,Z7112,Z2664,Z2664⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4708 u63 63) u127 127),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1315,(R (R Z5597 u63 63) u127 127),Z1315,Z1315⟩,⟨Z2064,Z6618,Z2064,Z2064⟩,⟨(R u60 Z2960 60),(R (R Z7324 u16 16) u80 80),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩,⟨⟨⟨Z87,Z3496,Z7465,Z87⟩,⟨Z933,Z4942,Z933,Z933⟩,⟨(R Z1517 u94 94),Z5960,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2273 107),(R Z6850 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z261,Z3758,Z7678,Z261⟩,⟨Z1097,(R Z5120 u78 78),Z1097,Z1097⟩,⟨(R u43 Z1789 43),Z6156,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2512 113),Z6980,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z389,(R (R Z4250 u63 63) u127 127),Z389,Z389⟩,⟨(R u23 Z1207 23),(R (R Z5306 u63 63) u127 127),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1973,Z6380,Z1973,Z1973⟩,⟨(R u113 Z2719 113),(R (R Z7177 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z593,(R (R (R Z4767 u63 63) u78 78) u127 127),Z593,Z593⟩,⟨Z1343,(R (R Z5631 u63 63) u127 127),Z1343,Z1343⟩,⟨(R Z2096 u120 120),Z6678,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u60 (R u28 Z3056 28) 60),(R (R Z7345 u16 16) u80 80),(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩⟩,⟨⟨⟨Z139,Z3560,(R Z7534 u94 94),Z139⟩,⟨(R u28 Z991 28),Z4993,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u23 Z1574 23),Z6010,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2318 109),Z6897,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z292,Z3828,(R Z7779 u94 94),Z292⟩,⟨Z1113,(R Z5149 u78 78),Z1113,Z1113⟩,⟨Z1858,Z6226,Z1858,Z1858⟩,⟨(R u49 Z2531 49),Z7024,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4484,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1249 u87 87) u120 120),Z5373,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z1994,(R Z6460 u94 94),Z1994,Z1994⟩,⟨(R u56 (R u23 Z2794 23) 56),Z7234,(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨(R u109 Z664 109),Z4828,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1399,(R (R Z5692 u63 63) u127 127),Z1399,Z1399⟩,⟨Z2176,Z6728,Z2176,Z2176⟩,⟨(R u128 (R u126 Z3198 126) 128),(R (R Z7375 u16 16) u80 80),(R u128 (R u126 Z3198 126) 128),(R u128 (R u126 Z3198 126) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3380,Z7407,(R u65 Z27 65)⟩,⟨(R Z774 u80 80),Z4878,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u28 Z1430 28),Z5754,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u107 Z2227 107),(R (R Z6776 u16 16) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z181,Z3633,(R Z7602 u94 94),Z181⟩,⟨Z1018,(R Z5060 u78 78),Z1018,Z1018⟩,⟨(R u28 Z1626 28),(R Z6068 u94 94),(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6932,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z341,(R (R Z4046 u63 63) u127 127),Z341,Z341⟩,⟨(R Z1147 u94 94),Z5198,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1887,(R (R Z6278 u16 16) u80 80),Z1887,Z1887⟩,⟨(R u113 Z2605 113),(R Z7086 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z501,(R (R Z4618 u63 63) u127 127),Z501,Z501⟩,⟨Z1302,(R (R Z5472 u63 63) u127 127),Z1302,Z1302⟩,⟨(R u56 Z2052 56),(R Z6578 u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7307 u16 16) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,(R Z7435 u94 94),(R u1 Z44 1)⟩,⟨Z907,(R Z4915 u78 78),Z907,Z907⟩,⟨Z1490,(R (R Z5806 u63 63) u127 127),Z1490,Z1490⟩,⟨(R u43 Z2244 43),Z6803,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u65 Z225 65),Z3686,(R Z7653 u94 94),(R u65 Z225 65)⟩,⟨(R u23 Z1044 23),(R (R (R Z5087 u63 63) u78 78) u127 127),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1768,Z6112,Z1768,Z1768⟩,⟨(R u128 Z2478 128),Z6964,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z369,(R Z4138 u78 78),Z369,Z369⟩,⟨(R u23 Z1165 23),(R (R Z5257 u63 63) u127 127),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1949,Z6334,Z1949,Z1949⟩,⟨(R Z2677 u120 120),(R Z7138 u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u107 Z547 107),Z4742,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 Z1319 28),(R (R Z5607 u63 63) u127 127),(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨(R u56 Z2068 56),Z6638,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u126 Z2979 126),(R (R Z7328 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3517,Z7479,(R u1 Z99 1)⟩,⟨Z960,Z4953,Z960,Z960⟩,⟨Z1525,Z5970,Z1525,Z1525⟩,⟨(R u45 Z2299 45),Z6869,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z265,Z3762,(R Z7697 u94 94),Z265⟩,⟨Z1101,(R Z5127 u78 78),Z1101,Z1101⟩,⟨(R u107 Z1818 107),Z6174,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2516 113),(R Z7004 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z398,Z4274,Z398,Z398⟩,⟨(R u56 (R u23 Z1211 23) 56),Z5343,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z1981,Z6390,Z1981,Z1981⟩,⟨Z2731,(R (R Z7183 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4772,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5646 u63 63) u127 127),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R Z2101 u120 120),Z6694,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u45 Z3124 45),(R (R Z7351 u16 16) u80 80),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨Z160,Z3582,Z7558,Z160⟩,⟨Z995,Z5003,Z995,Z995⟩,⟨(R u23 Z1580 23),Z6018,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2322 109),Z6905,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3832,(R Z7787 u94 94),(R Z297 u78 78)⟩,⟨Z1119,(R (R (R Z5156 u63 63) u78 78) u127 127),Z1119,Z1119⟩,⟨Z1863,(R (R Z6240 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u113 Z2551 113),Z7032,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z463,(R (R Z4510 u63 63) u127 127),Z463,Z463⟩,⟨(R Z1253 u120 120),Z5382,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2017,Z6474,Z2017,Z2017⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7263 u94 94),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4837 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1408 u92 92),Z5709,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2196,Z6736,Z2196,Z2196⟩,⟨Z3317,(R (R Z7383 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3395,Z7415,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4893 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u28 Z1434 28),Z5763,(R u28 Z1434 28),(R u28 Z1434 28)⟩,⟨(R u107 Z2232 107),Z6781,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z186,Z3641,Z7607,Z186⟩,⟨Z1025,(R Z5066 u78 78),Z1025,Z1025⟩,⟨(R u128 Z1660 128),Z6080,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6940,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z350 u87 87),Z4076,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1152 23),(R (R Z5207 u63 63) u127 127),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u45 Z1892 45),(R (R Z6286 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2616 113),Z7095,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4645 u63 63) u127 127),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1307,Z5482,Z1307,Z1307⟩,⟨Z2056,(R Z6588 u94 94),Z2056,Z2056⟩,⟨(R u49 Z2911 49),(R (R Z7313 u16 16) u80 80),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3464,(R Z7454 u94 94),(R u65 Z64 65)⟩,⟨Z922,Z4924,Z922,Z922⟩,⟨Z1505,(R (R Z5831 u63 63) u127 127),Z1505,Z1505⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6812,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3712,(R Z7657 u94 94),(R u65 Z232 65)⟩,⟨Z1088,(R Z5094 u78 78),Z1088,Z1088⟩,⟨Z1774,Z6122,Z1774,Z1774⟩,⟨(R u49 Z2499 49),Z6968,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4160 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1172 23),Z5270,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1959,Z6352,Z1959,Z1959⟩,⟨(R u49 Z2682 49),Z7158,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4752 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u28 Z1323 28),Z5611,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2079,Z6656,Z2079,Z2079⟩,⟨(R u126 Z2991 126),(R (R (R Z7334 u16 16) u80 80) u94 94),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3528,(R Z7492 u94 94),(R u65 Z116 65)⟩,⟨Z982,Z4979,Z982,Z982⟩,⟨Z1533,Z5982,Z1533,Z1533⟩,⟨(R u45 Z2310 45),(R (R Z6885 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z272,Z3773,Z7708,Z272⟩,⟨Z1105,(R Z5132 u78 78),Z1105,Z1105⟩,⟨(R u107 Z1830 107),(R Z6198 u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2521 113),Z7009,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4366 u63 63) u127 127),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u56 Z1217 56),Z5352,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1985,(R Z6416 u94 94),Z1985,Z1985⟩,⟨(R u126 Z2768 126),Z7189,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z618,Z4789,Z618,Z618⟩,⟨Z1360,Z5657,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6717,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨Z164,Z3601,Z7571,Z164⟩,⟨Z999,Z5013,Z999,Z999⟩,⟨(R u23 Z1589 23),Z6034,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2326 109),(R (R Z6918 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u23 Z303 23),Z3859,Z7818,(R u23 Z303 23)⟩,⟨Z1125,(R (R (R Z5164 u63 63) u78 78) u127 127),Z1125,Z1125⟩,⟨Z1873,(R (R Z6248 u16 16) u80 80),Z1873,Z1873⟩,⟨(R u113 Z2555 113),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z475,(R (R Z4549 u63 63) u127 127),Z475,Z475⟩,⟨Z1276,(R (R Z5396 u63 63) u127 127),Z1276,Z1276⟩,⟨Z2026,Z6482,Z2026,Z2026⟩,⟨(R u56 Z2841 56),(R (R Z7293 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z696,Z4849,Z696,Z696⟩,⟨Z1412,(R (R Z5716 u63 63) u127 127),Z1412,Z1412⟩,⟨Z2203,(R Z6755 u94 94),Z2203,Z2203⟩,⟨Z3325,(R (R Z7388 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38459 ok38459)
