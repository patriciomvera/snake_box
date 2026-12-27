import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s26731 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 57349) (lf 57349)) (node (lf 128654337392778) (lf 9371846803936382615596) (lf 128654337392778) (lf 128654337392778)) (node (lf 15772278987) (lf 7231970430594467725324) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052578913616040) (lf 8707908145663846449220) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 110512261111943) (lf 16644333688) (lf 110512261111943) (lf 110512261111943)) (node (lf 35737416622121) (lf 1004392886252634124) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510223433) (lf 103364025614356) (lf 6510223433) (lf 6510223433)) (lf 62129856913457)) (node (node (lf 10268876947) (lf 9371702677753190219800) (lf 10268876947) (lf 10268876947)) (node (lf 136901614297257) (lf 14966734898) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510288921) (lf 828760199111524390) (lf 6510288921) (lf 6510288921)) (lf 1693419988130267224)) (node (node (lf 1351717) (lf 116561118134336) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 7674692286165279014920) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 8707746005082144538672) (lf 7315726437) (lf 7315726437)) (lf 3490073))) (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 59927477755949) (lf 1080980466318344238) (lf 59927477755949) (lf 59927477755949)) (node (lf 130305886871749) (lf 130851279847436) (lf 130305886871749) (lf 130305886871749)) (lf 1941613)) (node (node (lf 13624254603) (lf 1008900885470511148) (lf 13624254603) (lf 13624254603)) (node (lf 132503030833321) (lf 14161133582) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080987069898670284) (lf 7010528450110397169700) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 132507057856689)) (node (node (lf 819738705199775878) (lf 8265060162915189489688) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4228276267) (lf 1062972120357503038) (lf 4228276267) (lf 4228276267)) (node (lf 761883) (lf 7231916403891613597738) (lf 761883) (lf 761883)) (lf 2056435)) (node (node (lf 819747502366670982) (lf 136353133035596) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8412670170696942895236) (lf 6493893502061884063756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 9002857882564526833714) (lf 16443547845) (lf 16443547845)) (lf 3326251))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 8855355995265201438784) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 129751902421006) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16175177901)) (node (node (lf 1171471) (lf 1008906383028650038) (lf 1171471) (lf 1171471)) (node (lf 7852236851) (lf 950363985986175012) (lf 7852236851) (lf 7852236851)) (node (lf 972894631594852500) (lf 97867541135396) (lf 972894631594852500) (lf 972894631594852500)) (lf 8121131123)) (node (node (lf 119309428007061) (lf 11543101484) (lf 119309428007061) (lf 119309428007061)) (node (lf 35738356211759) (lf 7231754255613330292744) (lf 35738356211759) (lf 35738356211759)) (node (lf 794719) (lf 9002857878166480322602) (lf 794719) (lf 794719)) (lf 14093884496544365527102)) (node (node (lf 10920940892388331929608) (lf 139654620758136) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 57729259970569) (lf 6936714439023520940044) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 15570763880) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227973))) (node (node (node (lf 13355786375) (lf 12215148598) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060971) (lf 8265069198701746569292) (lf 61026184060971) (lf 61026184060971)) (node (lf 53331750412365) (lf 8560081965106489327636) (lf 53331750412365) (lf 53331750412365)) (lf 140203907735783)) (node (node (lf 5436219405) (lf 1144037463741677664) (lf 5436219405) (lf 5436219405)) (node (lf 135802505339063) (lf 14161362986) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728711) (lf 8560226089090658467876) (lf 1728711) (lf 1728711)) (lf 8523800631)) (node (node (lf 1548429) (lf 14227767342) (lf 1548429) (lf 1548429)) (node (lf 1441187619047702576) (lf 8560036922513145774088) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 106994141370981130044981282) (lf 7010564485504485965872) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 101716705222793) (lf 8855355982071061905448) (lf 101716705222793) (lf 101716705222793)) (node (lf 128106595131529) (lf 6567833600744187363340) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915945) (lf 8560172060188781084734) (lf 136904835915945) (lf 136904835915945)) (lf 3391829)))) (node (node (node (node (lf 1106053) (lf 3228009) (lf 1106053) (lf 1106053)) (node (lf 26941055131661) (lf 9371873825534146887724) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162629) (lf 9002857861673805905932) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 129756331606096) (lf 7449960491) (lf 7449960491))) (node (node (lf 900803497552822404) (lf 92369915854888) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7583703087) (lf 950362884863918092) (lf 7583703087) (lf 7583703087)) (node (lf 123709085573325) (lf 129752305074196) (lf 123709085573325) (lf 123709085573325)) (lf 62129722499121)) (node (node (lf 14295441557) (lf 864774695634190360) (lf 14295441557) (lf 14295441557)) (node (lf 136902151184537) (lf 1728696) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101272277) (lf 846777896155971622) (lf 15101272277) (lf 15101272277)) (lf 136905641238713)) (node (node (lf 125905692598437) (lf 139650862661696) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115941660810297348) (lf 7231979435594699227144) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 127555160834096) (lf 7852630117) (lf 7852630117)) (lf 3227941))) (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 9150503894947532996662) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 81373390077966) (lf 114912724033677) (lf 114912724033677)) (lf 110016382146554406048989228)) (node (node (lf 11476885643) (lf 109964249595950) (lf 11476885643) (lf 11476885643)) (node (lf 131953275011240) (lf 950362885400789012) (lf 131953275011240) (lf 131953275011240)) (node (lf 1745107) (lf 6567833613938326896676) (lf 1745107) (lf 1745107)) (lf 1085498367919587504)) (node (node (lf 1261056275853262868) (lf 9372026936926361485336) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 532541) (lf 14966980688) (lf 532541) (lf 532541)) (node (lf 2056415) (lf 6936777505910978658346) (lf 2056415) (lf 2056415)) (lf 16846332141)) (node (node (lf 1035927981061849222) (lf 131955220676686) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893181639) (lf 78074720927756) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 8707718984583891894322) (lf 7449944167) (lf 7449944167)) (lf 3506487))) (node (node (node (lf 11074183301) (lf 13087473688) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577741) (lf 8855392024062220468288) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967751) (lf 6936714443421567451156) (lf 131405666967751) (lf 131405666967751)) (lf 15906480301)) (node (node (lf 113259295359110) (lf 1008916280780783688) (lf 113259295359110) (lf 113259295359110)) (node (lf 4093943829) (lf 1044957720103157796) (lf 4093943829) (lf 4093943829)) (node (lf 974937) (lf 1062950678135930916) (lf 974937) (lf 974937)) (lf 16712114419)) (node (node (lf 119309428007049) (lf 112161729380396) (lf 119309428007049) (lf 119309428007049)) (node (lf 8523341879) (lf 7010402333927667777544) (lf 8523341879) (lf 8523341879)) (node (lf 1827023) (lf 7674728333653995716650) (lf 1827023) (lf 1827023)) (lf 140204310388927)) (node (node (lf 128104447402149) (lf 927833887449923624) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877768) (lf 90169349013516) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129454227529) (lf 7674728343549600366652) (lf 62129454227529) (lf 62129454227529)) (lf 3424585))) (node (node (node (lf 11208417415) (lf 13087801408) (lf 11208417415) (lf 11208417415)) (node (lf 34637770743847) (lf 8855392031758801862734) (lf 34637770743847) (lf 34637770743847)) (node (lf 62127843434569) (lf 6936777493816350752788) (lf 62127843434569) (lf 62127843434569)) (lf 140203773452495)) (node (node (lf 1225023082331209736) (lf 100065759117336) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 135801968418983) (lf 122607895969840) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023647) (lf 127554355527716) (lf 2023647) (lf 2023647)) (lf 16712130743)) (node (node (lf 1843353) (lf 17046683694) (lf 1843353) (lf 1843353)) (node (lf 175926223011888) (lf 8560054936911655288840) (lf 175926223011888) (lf 175926223011888)) (node (lf 1876163) (lf 846777896827060272) (lf 1876163) (lf 1876163)) (lf 3293449)) (node (node (lf 8560118009301034123428) (lf 9372026945722454507560) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906121) (lf 7231916387398939181068) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835899593) (lf 8781587032269226901566) (lf 136904835899593) (lf 136904835899593)) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3195245) (lf 1597573) (lf 1597573)) (node (lf 59926403964965) (lf 1008906378532012078) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947140) (lf 104463000387596) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 134155988795496) (lf 15906726091) (lf 15906726091))) (node (node (lf 900812294652502148) (lf 1008898686447255592) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 62126769446957) (lf 1062972117002059788) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353743) (lf 6936723459416915230756) (lf 132506252353743) (lf 132506252353743)) (lf 13577312604388730732592)) (node (node (lf 1677910035) (lf 7600923333064909127704) (lf 1677910035) (lf 1677910035)) (node (lf 1116998273120780440) (lf 1004417078730031164) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101272265) (lf 8560226090190170095654) (lf 15101272265) (lf 15101272265)) (lf 1121531563521933496)) (node (node (lf 1026913085091496068) (lf 123158724870216) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 112713432342661) (lf 107761266884616) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 846777896961278002) (lf 6778560549) (lf 6778560549)) (lf 3211559))) (node (node (node (lf 2483134469) (lf 3473785) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 7527172407557188288576) (lf 97318390292621) (lf 97318390292621)) (node (lf 936861435992506508) (lf 7674638246268285353998) (lf 936861435992506508) (lf 936861435992506508)) (lf 132507057873101)) (node (node (lf 5167489035) (lf 123156241842222) (lf 5167489035) (lf 5167489035)) (node (lf 450611) (lf 1004393987374891044) (lf 450611) (lf 450611)) (node (lf 1744981) (lf 8707655926492527198244) (lf 1744981) (lf 1744981)) (lf 7852679219)) (node (node (lf 10268893333) (lf 105564391079976) (lf 10268893333) (lf 10268893333)) (node (lf 12953559213) (lf 15839518828) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 97867943788586) (lf 1728667) (lf 1728667)) (lf 16779215084)) (node (node (lf 57727112241189) (lf 131955623329876) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893165191) (lf 7010429357724455305228) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 129754318340146) (lf 16577798375) (lf 16577798375)) (lf 3408193))) (node (node (node (lf 1105927) (lf 13087604776) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486564) (lf 9372026958916594040896) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405532684431) (lf 6567788569145960087572) (lf 131405532684431) (lf 131405532684431)) (lf 69826572574799)) (node (node (lf 1006739465) (lf 927853686511222860) (lf 1006739465) (lf 1006739465)) (node (lf 1499191) (lf 1004399485067329574) (lf 1499191) (lf 1499191)) (node (lf 581655) (lf 8560136017098110894116) (lf 581655) (lf 581655)) (lf 136905641205973)) (node (node (lf 1269909) (lf 131952938975276) (lf 1269909) (lf 1269909)) (node (lf 12886466742) (lf 6125057697579801018376) (lf 12886466742) (lf 12886466742)) (node (lf 12986944728738600517712) (lf 8560226092389193351210) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1148553160883421374)) (node (node (lf 128105521160359) (lf 7379562412976084877352) (lf 128105521160359) (lf 128105521160359)) (node (lf 110514274869385) (lf 828755799320117260) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 8707800054874742849596) (lf 66527500509225) (lf 66527500509225)) (lf 3440973))) (node (node (node (lf 1677795335) (lf 13826023502) (lf 1677795335) (lf 1677795335)) (node (lf 61027123585067) (lf 9372026969911710318676) (lf 61027123585067) (lf 61027123585067)) (node (lf 7583965263) (lf 846777894948012052) (lf 7583965263) (lf 7583965263)) (lf 1144046262788374734)) (node (node (lf 12013707411) (lf 113259898847256) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1004407182319927344) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023575) (lf 6567806593440074252326) (lf 2023575) (lf 2023575)) (lf 17114783927)) (node (node (lf 303139) (lf 116560447045686) (lf 303139) (lf 303139)) (node (lf 12953575601) (lf 8560081958509419560968) (lf 12953575601) (lf 12953575601)) (node (lf 1892547) (lf 7231970450385677025328) (lf 1892547) (lf 1892547)) (lf 3326221)) (node (node (lf 3154485291) (lf 1080958476085477420) (lf 3154485291) (lf 3154485291)) (node (lf 8560262138234951729288) (lf 96766418878476) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803241) (lf 127556100358206) (lf 136905372803241) (lf 136905372803241)) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3162479) (lf 1597575) (lf 1597575)) (node (lf 33538393350181) (lf 1008911876090232878) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114897932) (lf 114358605185036) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040943787)) (node (node (lf 2885804043) (lf 94568939110444) (lf 2885804043) (lf 2885804043)) (node (lf 7583703081) (lf 950349690858405902) (lf 7583703081) (lf 7583703081)) (node (lf 132506252353737) (lf 6494019616045590200356) (lf 132506252353737) (lf 132506252353737)) (lf 132507192074449)) (node (node (lf 10268893319) (lf 9371810764144247308312) (lf 10268893319) (lf 10268893319)) (node (lf 4228358171) (lf 14161510460) (lf 4228358171) (lf 4228358171)) (node (lf 14564270233) (lf 6567833617236861780010) (lf 14564270233) (lf 14564270233)) (lf 2056315)) (node (node (lf 88859811120682653817520134) (lf 113263388508236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377182341) (lf 8707908112678497615880) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241445) (lf 12349489202) (lf 15638241445) (lf 15638241445)) (lf 3162411))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125925) (lf 9150485886046581620800) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 104463134605326) (lf 1695823) (lf 1695823)) (lf 130307900154029)) (node (node (lf 13758472331) (lf 139648916504622) (lf 13758472331) (lf 13758472331)) (node (lf 1089971177395601554) (lf 950357388916310052) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632852) (lf 7010564478907416199204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16846315699)) (node (node (lf 101715094462601) (lf 116559507521576) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564735) (lf 5460866824533992112136) (lf 1564735) (lf 1564735)) (node (lf 1126021966727823514) (lf 12349423658) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 16376496316)) (node (node (lf 26940786647049) (lf 136354475212896) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259987013) (lf 6272631652368769122316) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 12617973820) (lf 16040911047) (lf 16040911047)) (lf 3522881))) (node (node (node (lf 2617434119) (lf 1335342) (lf 2617434119) (lf 2617434119)) (node (lf 8707709976289488437388) (lf 7822347338732888768584) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125265038) (lf 8707628896098669903892) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 110621361578709332567834670)) (node (node (lf 5435940873) (lf 1080980471888609364) (lf 5435940873) (lf 5435940873)) (node (lf 101717107957911) (lf 1004399485335765034) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827033) (lf 8560145024297365651492) (lf 1827033) (lf 1827033)) (lf 8523817079)) (node (node (lf 12684845205) (lf 12885426222) (lf 12684845205) (lf 12684845205)) (node (lf 17047216310) (lf 8560027915313891016712) (lf 17047216310) (lf 17047216310)) (node (lf 15101272273) (lf 129753781469226) (lf 15101272273) (lf 15101272273)) (lf 3195139)) (node (node (lf 128104984289445) (lf 8855301938875533361192) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035269) (lf 7674611223571009454092) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803303) (lf 129754989428796) (lf 136905372803303) (lf 136905372803303)) (lf 3457359))) (node (node (node (lf 4899282953) (lf 15033720928) (lf 4899282953) (lf 4899282953)) (node (lf 61026049777679) (lf 122607895642120) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192781) (lf 12349243412) (lf 62128917192781) (lf 62128917192781)) (lf 62129856946281)) (node (node (lf 1220629) (lf 136349643374616) (lf 1220629) (lf 1220629)) (node (lf 106115288719529) (lf 14966718512) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120901717) (lf 7010555472807673069606) (lf 8120901717) (lf 8120901717)) (lf 13872496543863466164312)) (node (node (lf 1351843) (lf 139650191573046) (lf 1351843) (lf 1351843)) (node (lf 869299194305118384) (lf 97865662087176) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925283) (lf 8560145030894435418160) (lf 1925283) (lf 1925283)) (lf 3522833)) (node (node (lf 94569476931722) (lf 7600959372857044434988) (lf 94569476931722) (lf 94569476931722)) (node (lf 5302231115) (lf 97865930522636) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063144) (lf 134153170223166) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3539297))))) (node (node (node (node (node (lf 90117) (lf 3342691) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 8855355984270085161004) (lf 1417261) (lf 1417261)) (node (lf 15772246155) (lf 7674692288364302270476) (lf 15772246155) (lf 15772246155)) (node (lf 1925227) (lf 8707908152260916215888) (lf 1925227) (lf 1925227))) (node (node (lf 92919001325701) (lf 16644595832) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288719401) (lf 950356287794053132) (lf 3288719401) (lf 3288719401)) (node (lf 7583965257) (lf 104463537258516) (lf 7583965257) (lf 7583965257)) (lf 62129856716849)) (node (node (lf 117108257235091) (lf 7379472332187444281368) (lf 117108257235091) (lf 117108257235091)) (node (lf 136901614297241) (lf 127558315606120) (lf 136901614297241) (lf 136901614297241)) (node (lf 8120901705) (lf 6936777503711955402790) (lf 8120901705) (lf 8120901705)) (lf 136905775554745)) (node (node (lf 3020234789) (lf 123158187999296) (lf 3020234789) (lf 3020234789)) (node (lf 1613893) (lf 8560136001704948105224) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 107763951239216) (lf 7852597349) (lf 7852597349)) (lf 3522841))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 59926672416781) (lf 1144030862041055278) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713566560397) (lf 134149814779916) (lf 112713566560397) (lf 112713566560397)) (lf 62129722466349)) (node (node (lf 10403045515) (lf 1080958479508570156) (lf 10403045515) (lf 10403045515)) (node (lf 132504104607917) (lf 14966439950) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898670280) (lf 7674611236765148987428) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507057660081)) (node (node (lf 1253401) (lf 8855355973274968883224) (lf 1253401) (lf 1253401)) (node (lf 11585104751533025017882) (lf 14161576004) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 1007691) (lf 8707655929791062081578) (lf 1007691) (lf 1007691)) (lf 2056427)) (node (node (lf 1035927981128999074) (lf 139651667968076) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8412670172895966150788) (lf 7010402336126691033100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 103366038880306) (lf 16443547813) (lf 16443547813)) (lf 3326257))) (node (node (node (lf 10000375941) (lf 3473791) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577765) (lf 9150503900445091135552) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929432590) (lf 6493992585651732906004) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507057627309)) (node (node (lf 5301985295) (lf 1008911880586788928) (lf 5301985295) (lf 5301985295)) (node (lf 3422855189) (lf 1004407181514620964) (lf 3422855189) (lf 3422855189)) (node (lf 1098997070630109332) (lf 846777896021753892) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 7852679253)) (node (node (lf 12416393353) (lf 100067101294636) (lf 12416393353) (lf 12416393353)) (node (lf 69823350956087) (lf 7674476113383164837896) (lf 69823350956087) (lf 69823350956087)) (node (lf 778319) (lf 103365502009386) (lf 778319) (lf 778319)) (lf 14093884494345342271550)) (node (node (lf 97318121824421) (lf 9150359772062875484200) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874249) (lf 7010501415318493364236) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 15839199340) (lf 1908841) (lf 1908841)) (lf 3293509))) (node (node (node (lf 10134610055) (lf 12214362166) (lf 10134610055) (lf 10134610055)) (node (lf 34637904994343) (lf 8855365009061525962828) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434573) (lf 8707655917696434176020) (lf 62127843434573) (lf 62127843434573)) (lf 132507192058063)) (node (node (lf 5436219401) (lf 92369177608216) (lf 5436219401) (lf 5436219401)) (node (lf 101717107859607) (lf 14966669354) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023635) (lf 8707800041680603316260) (lf 2023635) (lf 2023635)) (lf 16712130803)) (node (node (lf 12684796045) (lf 15033172014) (lf 12684796045) (lf 12684796045)) (node (lf 175926223028284) (lf 91268592222216) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892581) (lf 8560090987698906873904) (lf 1892581) (lf 1892581)) (lf 3482023)) (node (node (lf 128105521225897) (lf 8855364989270316662824) (lf 128105521225897) (lf 128105521225897)) (node (lf 128107668971721) (lf 828759097855049740) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108608430249) (lf 107764890763326) (lf 128108608430249) (lf 128108608430249)) (lf 3473749)))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 1138821) (lf 1138821)) (node (lf 59926672416811) (lf 8265096202707324796972) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535388872717) (lf 103363488743436) (lf 44535388872717) (lf 44535388872717)) (node (lf 7181262891) (lf 134154378182736) (lf 7181262891) (lf 7181262891))) (node (node (lf 900812293645844612) (lf 819747502097350696) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 35737416605737) (lf 1004406080392364044) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178595533) (lf 134150351650836) (lf 132505178595533) (lf 132505178595533)) (lf 62129454063665)) (node (node (lf 117108257235077) (lf 9371765728147973521432) (lf 117108257235077) (lf 117108257235077)) (node (lf 136901614182553) (lf 1827000) (lf 136901614182553) (lf 136901614182553)) (node (lf 14564368585) (lf 1044936279760633894) (lf 14564368585) (lf 14564368585)) (lf 136905641107641)) (node (node (lf 774711505958748292) (lf 112163608428616) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926681115943859833552900) (lf 8560145008904202862600) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 129754184122416) (lf 7315693637) (lf 7315693637)) (lf 3309861))) (node (node (node (lf 2483101701) (lf 3408249) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723149) (lf 8265096208204882935862) (lf 59927477723149) (lf 59927477723149)) (node (lf 130306155323533) (lf 90169483231246) (lf 130306155323533) (lf 130306155323533)) (lf 13429720636300764741676)) (node (node (lf 13624500363) (lf 112163272884270) (lf 13624500363) (lf 13624500363)) (node (lf 131954281685164) (lf 950363984912433172) (lf 131954281685164) (lf 131954281685164)) (node (lf 1728707) (lf 828759099465662500) (lf 1728707) (lf 1728707)) (lf 1085498367919390896)) (node (node (lf 10330573011789929414664) (lf 94569274638376) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575917) (lf 15570985064) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 7010564482205951082538) (lf 1826971) (lf 1826971)) (lf 16846332093)) (node (node (lf 1384489) (lf 136353267253326) (lf 1384489) (lf 1384489)) (node (lf 15503794375) (lf 6272559594774731063308) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 104465550524466) (lf 7047274535) (lf 7047274535)) (lf 3359035))) (node (node (node (lf 13221666949) (lf 774708756306296856) (lf 13221666949) (lf 13221666949)) (node (lf 103915460010125) (lf 9371900858127027437632) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967695) (lf 7674584206371291693076) (lf 131405666967695) (lf 131405666967695)) (lf 8855504637150434525356)) (node (node (lf 13825597578) (lf 1080973874818842696) (lf 13825597578) (lf 13825597578)) (node (lf 7852236837) (lf 1062972118612672548) (lf 7852236837) (lf 7852236837)) (node (lf 729111) (lf 1098979475154960420) (lf 729111) (lf 729111)) (lf 16443662549)) (node (node (lf 7969822186296669536392) (lf 113261241024556) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8523341871) (lf 78074452492296) (lf 8523341871) (lf 8523341871)) (node (lf 2089183) (lf 8560172049193664806954) (lf 2089183) (lf 2089183)) (lf 1148555360443678942)) (node (node (lf 101716705222823) (lf 1008898681950552104) (lf 101716705222823) (lf 101716705222823)) (node (lf 99135754527527676485861384) (lf 91268860657676) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642313) (lf 8560172059089269456956) (lf 66528037642313) (lf 66528037642313)) (lf 3457353))) (node (node (node (lf 13356032135) (lf 13423370312) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 9371900865823608832078) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465225) (lf 7674647256766074994708) (lf 5436465225) (lf 5436465225)) (lf 9372026984762366017742)) (node (node (lf 1204243) (lf 105563317338136) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 950362887279837232) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826967) (lf 129753378816036) (lf 1826967) (lf 1826967)) (lf 17114783987)) (node (node (lf 1843393) (lf 105565330604086) (lf 1843393) (lf 1843393)) (node (lf 12953575613) (lf 93467615510536) (lf 12953575613) (lf 12953575613)) (node (lf 1876131) (lf 1044936280431722544) (lf 1876131) (lf 1876131)) (lf 3178765)) (node (node (lf 8560081976655523119240) (lf 900814488306303020) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443769540) (lf 7674638245168773726220) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835899561) (lf 114361960628286) (lf 136904835899561) (lf 136904835899561)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 1138823) (lf 1138823)) (node (lf 33538124898317) (lf 900825483422728238) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344237589254090412032012) (lf 107761535320076) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 130857722298476) (lf 15906726059) (lf 15906726059))) (node (node (lf 1138699) (lf 1008913530189774888) (lf 1138699) (lf 1138699)) (node (lf 7583703085) (lf 1071972719187050508) (lf 7583703085) (lf 7583703085)) (node (lf 123709085556937) (lf 7674593222366639472676) (lf 123709085556937) (lf 123709085556937)) (lf 132507192107241)) (node (node (lf 1677910023) (lf 7822284261949826400280) (lf 1677910023) (lf 1677910023)) (node (lf 1116998273120665752) (lf 1062965523153518652) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 16711950553) (lf 127554489745446) (lf 16711950553) (lf 16711950553)) (lf 1121531563521802424)) (node (node (lf 1026915284114751620) (lf 131954818023496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377215173) (lf 8560226073697495678984) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 855785096216035378) (lf 15906709733) (lf 15906709733)) (lf 3227943))) (node (node (node (lf 4630618117) (lf 3506553) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577771) (lf 7822320312737077985344) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062963875027697804) (lf 96766553096206) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 132507057873069)) (node (node (lf 5167751181) (lf 131952334995502) (lf 5167751181) (lf 5167751181)) (node (lf 7717969971) (lf 1004396186398179364) (lf 7717969971) (lf 7717969971)) (node (lf 64327135043605) (lf 96768029491236) (lf 64327135043605) (lf 64327135043605)) (lf 16577896691)) (node (node (lf 84122774184073) (lf 109962437656616) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 15973736558) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 846777896424407082) (lf 2056395) (lf 2056395)) (lf 16779215036)) (node (node (lf 26940786663433) (lf 136353669906516) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503777927) (lf 7231790286609372577804) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 130853829984306) (lf 15638257863) (lf 15638257863)) (lf 3440961))) (node (node (node (lf 1006706695) (lf 11544059948) (lf 1006706695) (lf 1006706695)) (node (lf 8707655931444491223180) (lf 7600977402648716738632) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297862) (lf 91269397528596) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 69826572574767)) (node (node (lf 3288457229) (lf 1080976073842098252) (lf 3288457229) (lf 3288457229)) (node (lf 11437512784544503578646) (lf 122607895887910) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 974871) (lf 8707709969688055742500) (lf 974871) (lf 974871)) (lf 16443547861)) (node (node (lf 1269901) (lf 136350985551916) (lf 1269901) (lf 1269901)) (node (lf 139650863194294) (lf 6493992579054663139336) (lf 139650863194294) (lf 139650863194294)) (node (lf 1585320401457348696) (lf 8707800044979138199594) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9408965512754617893054)) (node (node (lf 128104447402121) (lf 7527136365566029725736) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614601) (lf 6936741460621285212172) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205487820872) (lf 114361826410556) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3457357))) (node (node (node (lf 1677795333) (lf 14227767331) (lf 1677795333) (lf 1677795333)) (node (lf 61026049810447) (lf 1004392885984198664) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750395977) (lf 855785094202769428) (lf 53331750395977) (lf 53331750395977)) (lf 1144046262788341966)) (node (node (lf 12013723795) (lf 116558433779736) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 1044957720908464176) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002143725928598) (lf 93469628776486) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16577781943)) (node (node (lf 319523) (lf 123157516910646) (lf 319523) (lf 319523)) (node (lf 106115557171377) (lf 8707655911099364409352) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892515) (lf 8707709976285125509168) (lf 1892515) (lf 1892515)) (lf 3375377)) (node (node (lf 58827026571307) (lf 1144008871808188460) (lf 58827026571307) (lf 58827026571307)) (node (lf 8560262142083443769480) (lf 6936777489418304241676) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789159081) (lf 8781713133058793504830) (lf 132506789159081) (lf 132506789159081)) (lf 3473761)))) (node (node (node (node (lf 1204363) (lf 3244399) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 1080969471201902638) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 8707908114877520871436) (lf 114912724082885) (lf 114912724082885)) (lf 16846250155)) (node (node (lf 9597722763) (lf 819749701120606252) (lf 9597722763) (lf 9597722763)) (node (lf 7583834161) (lf 950357387439915022) (lf 7583834161) (lf 7583834161)) (node (lf 8855446076609906966728) (lf 6567806592340562624548) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 132507192074417)) (node (node (lf 12282175639) (lf 7600959361861928157208) (lf 12282175639) (lf 12282175639)) (node (lf 4094058539) (lf 12617244732) (lf 4094058539) (lf 4094058539)) (node (lf 16711884953) (lf 828759099868315690) (lf 16711884953) (lf 16711884953)) (lf 8523833459)) (node (node (lf 100616656707719) (lf 116561923440716) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670172896167502018) (lf 127552476479496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 7010609522600271380530) (lf 16443613413) (lf 16443613413)) (lf 3195179))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884139) (lf 9371846814931498893376) (lf 130304812884139) (lf 130304812884139)) (node (lf 61028331806735) (lf 8781587005880947834894) (lf 61028331806735) (lf 61028331806735)) (lf 16175177957)) (node (node (lf 11610988677) (lf 139651063988270) (lf 11610988677) (lf 11610988677)) (node (lf 133052920774802) (lf 122607895871524) (lf 133052920774802) (lf 133052920774802)) (node (lf 134704738771141) (lf 7674647265562168016932) (lf 134704738771141) (lf 134704738771141)) (lf 9224480056519836713138)) (node (node (lf 10268876937) (lf 123156577386536) (lf 10268876937) (lf 10268876937)) (node (lf 4362592311) (lf 6493884492663606050824) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 7231970447087142141994) (lf 6510321749) (lf 6510321749)) (lf 2089087)) (node (node (lf 57727649128485) (lf 139653010145376) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874309) (lf 6493992581253686394892) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 12752191550) (lf 16040911015) (lf 16040911015)) (lf 3547567))) (node (node (node (lf 9597689991) (lf 548910) (lf 9597689991) (lf 9597689991)) (node (lf 26941189349415) (lf 8265069196502723313736) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092016033906830) (lf 93468420816916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 110620845065368920025317422)) (node (node (lf 5436219407) (lf 1080987068958376032) (lf 5436219407) (lf 5436219407)) (node (lf 135802102669491) (lf 1004406082405629994) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777863) (lf 8707718976887310499876) (lf 1777863) (lf 1777863)) (lf 8121147447)) (node (node (lf 12684845197) (lf 13422362670) (lf 12684845197) (lf 12684845197)) (node (lf 1581121) (lf 90169080578056) (lf 1581121) (lf 1581121)) (node (lf 123709958062288) (lf 130853293113386) (lf 123709958062288) (lf 123709958062288)) (lf 3252619)) (node (node (lf 101716168319113) (lf 7527172394363048755240) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455598217) (lf 8707628891700623392780) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404873) (lf 130854501072956) (lf 132506789404873) (lf 132506789404873)) (lf 3490127))) (node (node (node (lf 79791760605869319544422404) (lf 15033983072) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1450033) (lf 1071972718918615048) (lf 1450033) (lf 1450033)) (node (lf 6510223437) (lf 7010609506107596963860) (lf 6510223437) (lf 6510223437)) (lf 62129856946257)) (node (node (lf 46730922074131) (lf 139648178307096) (lf 46730922074131) (lf 46730922074131)) (node (lf 106115288719513) (lf 950362887414054962) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973385241) (lf 8560081975002093977638) (lf 5973385241) (lf 5973385241)) (lf 1693419988264583272)) (node (node (lf 1368227) (lf 109964048269376) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 846777894142705672) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 8707718983484380266544) (lf 1990851) (lf 1990851)) (lf 3375385)) (node (node (lf 128654404575394) (lf 8265042159511796252716) (lf 128654404575394) (lf 128654404575394)) (node (lf 5167996939) (lf 846777894411141132) (lf 5167996939) (lf 5167996939)) (node (lf 8855486620552901755048) (lf 8560226106682844512324) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162467))))) (node (node (node (node (node (lf 90119) (lf 3178857) (lf 90119) (lf 90119)) (node (lf 26941055131685) (lf 9371864818334892130348) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634004080183119200394) (lf 8560136003903971360780) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 8781695128555888640080) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261243017) (lf 17046986878) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362477615) (lf 116010825908236) (lf 4362477615) (lf 4362477615)) (node (lf 7584096337) (lf 114359142055956) (lf 7584096337) (lf 7584096337)) (lf 62129722695761)) (node (node (lf 14295408787) (lf 7822194189957278826520) (lf 14295408787) (lf 14295408787)) (node (lf 106115288604825) (lf 129756533555308) (lf 106115288604825) (lf 106115288604825)) (node (lf 5973286937) (lf 7010564480006927826982) (lf 5973286937) (lf 5973286937)) (lf 136905775456441)) (node (node (lf 88255274378863047984037892) (lf 131954281152576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 8781496930589865377800) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 114361021104176) (lf 7047258181) (lf 7047258181)) (lf 3178789))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 1080987063388209198) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886871693) (lf 6493920524759159963662) (lf 130305886871693) (lf 130305886871693)) (lf 13429734148749317144652)) (node (node (lf 11476787339) (lf 1116987276527599660) (lf 11476787339) (lf 11476787339)) (node (lf 132504104607913) (lf 950349691261059092) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080987069898653896) (lf 8707628904894762926116) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 132506789224625)) (node (node (lf 1261021641035644936) (lf 8265096191712208519192) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11585104751533024952346) (lf 13959323728) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 104576584825608356753915930) (lf 9002803834970951778346) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114816755)) (node (node (lf 1035920284480454790) (lf 116562057658446) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302198343) (lf 7674485122781442850828) (lf 5302198343) (lf 5302198343)) (node (lf 15369543845) (lf 7231979458684443410482) (lf 15369543845) (lf 15369543845)) (lf 3359031))) (node (node (node (lf 11074117765) (lf 3506559) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511117) (lf 8265069192104676802624) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967755) (lf 6567779561946705330196) (lf 131405666967755) (lf 131405666967755)) (lf 15906676941)) (node (node (lf 9597698182) (lf 918844288233209928) (lf 9597698182) (lf 9597698182)) (node (lf 7852154917) (lf 950373881590972452) (lf 7852154917) (lf 7852154917)) (node (lf 1098995421161226388) (lf 855785095276511268) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8121131109)) (node (node (lf 14563877001) (lf 105564659515436) (lf 14563877001) (lf 14563877001)) (node (lf 69823350956079) (lf 76974940848136) (lf 69823350956079) (lf 69823350956079)) (node (lf 1040479) (lf 8707718980185845383210) (lf 1040479) (lf 1040479)) (lf 115457101795695841518534718)) (node (node (lf 101716168335525) (lf 864783491727212584) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485877828) (lf 8560027917512914272268) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642343) (lf 16376070260) (lf 66528037642343) (lf 66528037642343)) (lf 3342661))) (node (node (node (lf 11208351879) (lf 13087719478) (lf 11208351879) (lf 11208351879)) (node (lf 26941189316623) (lf 8855446073854818779212) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465229) (lf 96766955749396) (lf 5436465229) (lf 5436465229)) (lf 140203907735759)) (node (node (lf 1225023082331226124) (lf 94568200896536) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 135802102669479) (lf 950357389721616432) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728663) (lf 114360215797796) (lf 1728663) (lf 1728663)) (lf 17114800375)) (node (node (lf 103364428988556) (lf 16107044910) (lf 103364428988556) (lf 103364428988556)) (node (lf 1441187619047702576) (lf 7231889363602151653384) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925349) (lf 8707664940288851722288) (lf 1925349) (lf 1925349)) (lf 3514795)) (node (node (lf 128104984289417) (lf 9371873823335123632168) (lf 128104984289417) (lf 128104984289417)) (node (lf 119311039013001) (lf 6936768482219049484300) (lf 119311039013001) (lf 119311039013001)) (node (lf 136905372803301) (lf 8560226103384309628990) (lf 136905372803301) (lf 136905372803301)) (lf 3539285)))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 1204357) (lf 1204357)) (node (lf 33538124898341) (lf 9150666019036560490540) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928820162573) (lf 8707718963693170966540) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 129757942218856) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379454317793297612932) (lf 878307491728326696) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288703017) (lf 950363984375562252) (lf 3288703017) (lf 3288703017)) (node (lf 123709085573321) (lf 6494001601647080685604) (lf 123709085573321) (lf 123709085573321)) (lf 13577312605488510795824)) (node (node (lf 14295408773) (lf 7379562404179991855128) (lf 14295408773) (lf 14295408773)) (node (lf 864792845495894168) (lf 1004407183125233724) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 16711885013) (lf 12349390886) (lf 16711885013) (lf 16711885013)) (lf 136904835801273)) (node (node (lf 1026915284316102818) (lf 113263120072776) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 117111747322053) (lf 104462731952136) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 130853695766576) (lf 7315693605) (lf 7315693605)) (lf 3326245))) (node (node (node (lf 4630585349) (lf 3424633) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 9371900852629469298742) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 6494019603950962294798) (lf 130305886822541) (lf 130305886822541)) (lf 13429734148748914294828)) (node (node (lf 7453250302387237781643) (lf 116559171977262) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131954281685160) (lf 14161182740) (lf 131954281685160) (lf 131954281685160)) (node (lf 1990867) (lf 6936768495413189017636) (lf 1990867) (lf 1990867)) (lf 1085498367650955440)) (node (node (lf 1261056275853262856) (lf 11274666024) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 499757) (lf 15571083368) (lf 499757) (lf 499757)) (node (lf 1728715) (lf 8560090984400371990570) (lf 1728715) (lf 1728715)) (lf 16846266557)) (node (node (lf 26940786663461) (lf 139651802185806) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512007) (lf 6493920523659648335884) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 8707800049377184710706) (lf 7449927719) (lf 7449927719)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 1008895936929988632) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 9371954901322555981888) (lf 130303739076749) (lf 130303739076749)) (node (lf 113813078204559) (lf 9002749779680795328532) (lf 113813078204559) (lf 113813078204559)) (lf 1957999)) (node (node (lf 13825597574) (lf 1144024267454660680) (lf 13825597574) (lf 13825597574)) (node (lf 7852236821) (lf 14161313828) (lf 7852236821) (lf 7852236821)) (node (lf 679959) (lf 12349374500) (lf 679959) (lf 679959)) (lf 16712114405)) (node (node (lf 1269907) (lf 116559775957036) (lf 1269907) (lf 1269907)) (node (lf 69823216672815) (lf 6493920521460625080328) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843297) (lf 8707746001783609655338) (lf 1843297) (lf 1843297)) (lf 1148555360443547838)) (node (node (lf 97318121824393) (lf 1080956277062221864) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455614661) (lf 6494019602851450667020) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642281) (lf 107764756545596) (lf 66528037642281) (lf 66528037642281)) (lf 3539273))) (node (node (node (lf 7305658333200028598407) (lf 13691543628) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 8855446074954330406990) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192783) (lf 9002812830075578630164) (lf 62128917192783) (lf 62128917192783)) (lf 1144046262788374758)) (node (node (lf 3422724115) (lf 109961363914776) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 1004406082808283184) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023623) (lf 130852890460196) (lf 2023623) (lf 2023623)) (lf 16577880247)) (node (node (lf 15033958552) (lf 109963377180726) (lf 15033958552) (lf 15033958552)) (node (lf 106115691389105) (lf 6567833598545164107784) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925351) (lf 1062950678941237296) (lf 1925351) (lf 1925351)) (lf 3244301)) (node (node (lf 8560118005452542083208) (lf 918828887084220460) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7969930299079227113608) (lf 8707655913298387664908) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108474212521) (lf 8707908142365311565886) (lf 128108474212521) (lf 128108474212521)) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (node (lf 59927477723179) (lf 918839882200645678) (lf 59927477723179) (lf 59927477723179)) (node (lf 100344827885064449117683724) (lf 8707800028486463782924) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846282987) (lf 134156257230956) (lf 16846282987) (lf 16846282987))) (node (node (lf 1006739467) (lf 1144006675268616232) (lf 1006739467) (lf 1006739467)) (node (lf 4362477609) (lf 14161117196) (lf 4362477609) (lf 4362477609)) (node (lf 132505178579145) (lf 8560036937906308562980) (lf 132505178579145) (lf 132505178579145)) (lf 132507192107217)) (node (node (lf 3691192343) (lf 8855301930079440338968) (lf 3691192343) (lf 3691192343)) (node (lf 4228358195) (lf 1062972120223285308) (lf 4228358195) (lf 4228358195)) (node (lf 15101272217) (lf 130853024677926) (lf 15101272217) (lf 15101272217)) (lf 1121531562716496056)) (node (node (lf 88859811120685952419553314) (lf 136352864600136) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 117111478853765) (lf 8707800026287440527368) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 1062950679075455026) (lf 16443580645) (lf 16443580645)) (lf 3326247))) (node (node (node (lf 2483200005) (lf 3539321) (lf 2483200005) (lf 2483200005)) (node (lf 103915460059301) (lf 8265042170506912530496) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062962225558880396) (lf 97866064740366) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 15906726093)) (node (node (lf 9887797121270128132100) (lf 136350381572142) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 100067571941522) (lf 950356289404665892) (lf 100067571941522) (lf 100067571941522)) (node (lf 102762974726248130400632900) (lf 828760198977306660) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16443662515)) (node (node (lf 10268893321) (lf 112161460944936) (lf 10268893321) (lf 10268893321)) (node (lf 1581245) (lf 16376291444) (lf 1581245) (lf 1581245)) (node (lf 1663131) (lf 855785095679164458) (lf 1663131) (lf 1663131)) (lf 16779149500)) (node (node (lf 57727649128487) (lf 139652204838996) (lf 57727649128487) (lf 57727649128487)) (node (lf 8486430125394151096454) (lf 8707529812508821061644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 134152364916786) (lf 15638257831) (lf 15638257831)) (lf 3473729))) (node (node (node (lf 2617319431) (lf 13087637548) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488486540) (lf 8265060189303468556360) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8191291231262545068174) (lf 6494019607249497178132) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129856700463)) (node (node (lf 5435940877) (lf 1008919579315667022) (lf 5435940877) (lf 5435940877)) (node (lf 105015777091763) (lf 1044957720237375526) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038938879508502) (lf 9002857874867945439268) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1117027414004498644)) (node (node (lf 1548443) (lf 139649520484396) (lf 1548443) (lf 1548443)) (node (lf 139650863194294) (lf 6936714436824497684488) (lf 139650863194294) (lf 139650863194294)) (node (lf 1585320401457348688) (lf 114360618450986) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162371)) (node (node (lf 101716705222821) (lf 7600923341861002149928) (lf 101716705222821) (lf 101716705222821)) (node (lf 128106595147913) (lf 7010528436916257636364) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487820840) (lf 8707908141265799938108) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3359055))) (node (node (node (lf 2751668233) (lf 14228414548) (lf 2751668233) (lf 2751668233)) (node (lf 34637770711055) (lf 1004393985495842824) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418185) (lf 1062950677062189076) (lf 62127843418185) (lf 62127843418185)) (lf 1144045712696983758)) (node (node (lf 12013756563) (lf 123155503644696) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 1062965522348212272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288981) (lf 6567833615037838524454) (lf 6510288981) (lf 6510288981)) (lf 9372063017957968363702)) (node (node (lf 352291) (lf 131953610063926) (lf 352291) (lf 352291)) (node (lf 12953559225) (lf 96766150443016) (lf 12953559225) (lf 12953559225)) (node (lf 1990891) (lf 9002857881465015205936) (lf 1990891) (lf 1990891)) (lf 3457297)) (node (node (lf 90068884478223274941366282) (lf 9150404810258172526636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262142083443753096) (lf 7010564465713276665868) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835670185) (lf 129755123646526) (lf 136904835670185) (lf 136904835670185)) (lf 3490145)))) (node (node (node (node (lf 1335435) (lf 3342703) (lf 1335435) (lf 1335435)) (node (lf 59926672416805) (lf 954876376337989678) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323595) (lf 127552744914956) (lf 130306155323595) (lf 130306155323595)) (lf 15772246187)) (node (node (lf 10403029131) (lf 900814494413422636) (lf 10403029131) (lf 10403029131)) (node (lf 91882494649641645491191848) (lf 950362884998135822) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1008921229322191048) (lf 828755800930730020) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 132507191877809)) (node (node (lf 12282159251) (lf 7822320290746845429784) (lf 12282159251) (lf 12282159251)) (node (lf 4094058523) (lf 14966816828) (lf 4094058523) (lf 4094058523)) (node (lf 761931) (lf 6936768498711723900970) (lf 761931) (lf 761931)) (lf 1040507)) (node (node (lf 127005875314855) (lf 123158993305676) (lf 127005875314855) (lf 127005875314855)) (node (lf 7822338331541218279556) (lf 129751499767816) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 7674692309255023198258) (lf 15906676933) (lf 15906676933)) (lf 3244331))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125901) (lf 7600977398250670227520) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465414) (lf 114358739402766) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507057823917)) (node (node (lf 13758734477) (lf 878307492667850806) (lf 13758734477) (lf 13758734477)) (node (lf 4094058533) (lf 950362886474530852) (lf 4094058533) (lf 4094058533)) (node (lf 134704470204565) (lf 8707664933691781955620) (lf 134704470204565) (lf 134704470204565)) (lf 2007157)) (node (node (lf 12416393365) (lf 131952670539816) (lf 12416393365) (lf 12416393365)) (node (lf 4362592303) (lf 6936606350433440595976) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 7674692304856976687146) (lf 6510321741) (lf 6510321741)) (lf 14093884496544902529118)) (node (node (lf 57727112224777) (lf 136355548954736) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 6567779557548658819084) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 13154844740) (lf 16577781927) (lf 16577781927)) (lf 3178821))) (node (node (node (lf 10134560903) (lf 1597486) (lf 10134560903) (lf 10134560903)) (node (lf 34637904994347) (lf 8855365006862502707272) (lf 34637904994347) (lf 34637904994347)) (node (lf 1712209) (lf 828759098391920660) (lf 1712209) (lf 1712209)) (lf 140203907735787)) (node (node (lf 3288440841) (lf 1117015863829921888) (lf 3288440841) (lf 3288440841)) (node (lf 105015777091751) (lf 950373881993625642) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023641) (lf 104464611000356) (lf 2023641) (lf 2023641)) (lf 8523800691)) (node (node (lf 1220749) (lf 13690830894) (lf 1220749) (lf 1220749)) (node (lf 35738356260913) (lf 6494001586253917896712) (lf 35738356260913) (lf 35738356260913)) (node (lf 843877) (lf 134151828045866) (lf 843877) (lf 843877)) (lf 3293443)) (node (node (lf 128105521160357) (lf 7822320299542938452008) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906181) (lf 9002776796880513089548) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404841) (lf 134153036005436) (lf 132506789404841) (lf 132506789404841)) (lf 3539279))) (node (node (node (lf 92919001325703) (lf 16107462768) (lf 92919001325703) (lf 92919001325703)) (node (lf 35737416622125) (lf 14161084424) (lf 35737416622125) (lf 35737416622125)) (node (lf 7583965261) (lf 7674692292762348781588) (lf 7583965261) (lf 7583965261)) (lf 62129856946225)) (node (node (lf 5704425491) (lf 7600815246673852039192) (lf 5704425491) (lf 5704425491)) (node (lf 136902151184567) (lf 950363986925699122) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288969) (lf 8707655927592038826022) (lf 6510288969) (lf 6510288969)) (lf 1693419988264583256)) (node (node (lf 1400995) (lf 112163071557696) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 12349145096) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 8781505959779352690736) (lf 1990819) (lf 1990819)) (lf 3408153)) (node (node (lf 1053936882281627786) (lf 8855337969871575646252) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893214411) (lf 1062950676525318156) (lf 13893214411) (lf 13893214411)) (node (lf 9150634525732254580904) (lf 8707800059272789360708) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3195235))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350187) (lf 8265069181109560524844) (lf 33538393350187) (lf 33538393350187)) (node (lf 1679437) (lf 8707709956493916209164) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 127557308317776) (lf 7315742763) (lf 7315742763))) (node (node (lf 756688309476966532) (lf 17047249022) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 62126769446959) (lf 122607895674892) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912858317001) (lf 127553281785876) (lf 114912858317001) (lf 114912858317001)) (lf 62129722695729)) (node (node (lf 10268876933) (lf 8264916047727113371672) (lf 10268876933) (lf 10268876933)) (node (lf 136902151184553) (lf 129757338861676) (lf 136902151184553) (lf 136902151184553)) (node (lf 8120901657) (lf 8560090982201348735014) (lf 8120901657) (lf 8120901657)) (lf 136905641238745)) (node (node (lf 95119098552453) (lf 136352327729216) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681079912863791333380) (lf 103363220307976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 8707908134668730171440) (lf 7047258149) (lf 7047258149)) (lf 3195173))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 59927477723173) (lf 1144037459110920238) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306155323589) (lf 7674512145478718750734) (lf 130306155323589) (lf 130306155323589)) (lf 13429734148749317144620)) (node (node (lf 13624270987) (lf 105564055535662) (lf 13624270987) (lf 13624270987)) (node (lf 105564995944616) (lf 950357387842568212) (lf 105564995944616) (lf 105564995944616)) (node (lf 696403) (lf 93469494558756) (lf 696403) (lf 696403)) (lf 1085498367919587536)) (node (node (lf 10330573011789929414664) (lf 8855446045267516456984) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1548349) (lf 14161674320) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 96768432144426) (lf 1827019) (lf 1827019)) (lf 17114816747)) (node (node (lf 8486322021408760414342) (lf 123159127523406) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6912811079) (lf 8781289767206029213708) (lf 6912811079) (lf 6912811079)) (node (lf 1892455) (lf 8560145031993947045938) (lf 1892455) (lf 1892455)) (lf 3424567))) (node (node (node (lf 13221601413) (lf 10939990040) (lf 13221601413) (lf 13221601413)) (node (lf 130304812916909) (lf 8855365002464456196160) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858300559) (lf 828752501322055700) (lf 114912858300559) (lf 114912858300559)) (lf 15906676909)) (node (node (lf 113259295359110) (lf 927851487487967304) (lf 113259295359110) (lf 113259295359110)) (node (lf 7852154901) (lf 1004417077119418404) (lf 7852154901) (lf 7852154901)) (node (lf 729159) (lf 1044936279626416164) (lf 729159) (lf 729159)) (lf 8121131093)) (node (node (lf 14564139161) (lf 109962706092076) (lf 14564139161) (lf 14564139161)) (node (lf 4228309039) (lf 6493893499862860808200) (lf 4228309039) (lf 4228309039)) (node (lf 1843423) (lf 104465013653546) (lf 1843423) (lf 1843423)) (lf 140204578824383)) (node (node (lf 92919941079177) (lf 918826688060964904) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135164195684672269221896) (lf 8707601870102859120652) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642341) (lf 104466221613116) (lf 66528037642341) (lf 66528037642341)) (lf 3408201))) (node (node (node (lf 13355835527) (lf 12886237248) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060967) (lf 9372026965513663807564) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412361) (lf 828760197903564820) (lf 53331750412361) (lf 53331750412361)) (lf 140203773485263)) (node (node (lf 1225023082331226120) (lf 10200924184) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 105015642841255) (lf 116010826203184) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827015) (lf 8707908128071660404772) (lf 1827015) (lf 1827015)) (lf 16712130791)) (node (node (lf 1581209) (lf 16643981358) (lf 1581209) (lf 1581209)) (node (lf 175926223028272) (lf 7674611221371986198536) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990885) (lf 97868346441776) (lf 1990885) (lf 1990885)) (lf 3547567)) (node (node (lf 128105521160329) (lf 8855446054063609479208) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035209) (lf 7010555458514021908492) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388489) (lf 8707800055974254477374) (lf 132506789388489) (lf 132506789388489)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 9372026947921477763116) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551661581) (lf 9002866868873060663308) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 130857453863016) (lf 16846266603) (lf 16846266603))) (node (node (lf 900812294652502150) (lf 954870334661230632) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4362477613) (lf 1004407179904008204) (lf 4362477613) (lf 4362477613)) (node (lf 132505178595529) (lf 828753601907441700) (lf 132505178595529) (lf 132505178595529)) (lf 13577312605488242360368)) (node (node (lf 954846693886673028) (lf 7527136356769936703512) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1116998273120780456) (lf 950373883201585212) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 14564368537) (lf 103365233573926) (lf 14564368537) (lf 14564368537)) (lf 1121531563521933528)) (node (node (lf 8412490009117514285188) (lf 116561655005256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840344261) (lf 8707745983091911983112) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 134152230699056) (lf 7852564549) (lf 7852564549)) (lf 3162407))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511147) (lf 9371954895824997842998) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062963875027697860) (lf 7010555459613533536270) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16175177963)) (node (node (lf 1155085) (lf 116561319460910) (lf 1155085) (lf 1155085)) (node (lf 1080969475564863656) (lf 14966489108) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1728659) (lf 8560081973902582349860) (lf 1728659) (lf 1728659)) (lf 1085497268139327664)) (node (node (lf 1261056275853246472) (lf 100066832859176) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 4362575917) (lf 15839420524) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 8707664936990316838954) (lf 2056403) (lf 2056403)) (lf 16443613373)) (node (node (lf 22542605918217) (lf 123159530176596) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503843527) (lf 6936642381429482881036) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 114361155321906) (lf 16040927463) (lf 16040927463)) (lf 3375425))) (node (node (node (lf 7231862348606289805445) (lf 11275624488) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6936768500368374268044) (lf 9150666030031676768320) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532717199) (lf 90169885884436) (lf 131405532717199) (lf 131405532717199)) (lf 69826572574827)) (node (node (lf 113259295359110) (lf 1144024269602144328) (lf 113259295359110) (lf 113259295359110)) (node (lf 7852040213) (lf 14966620196) (lf 7852040213) (lf 7852040213)) (node (lf 974919) (lf 7674692301558441803812) (lf 974919) (lf 974919)) (lf 16712114389)) (node (node (lf 1269899) (lf 123156845821996) (lf 1269899) (lf 1269899)) (node (lf 140200686117047) (lf 81372987424776) (lf 140200686117047) (lf 140200686117047)) (node (lf 12986944728738600517712) (lf 107763548586026) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1148555359906676926)) (node (node (lf 128104984289447) (lf 1144006672784932904) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147973) (lf 6567806579146423091212) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 8560226102284798001212) (lf 62129453998121) (lf 62129453998121)) (lf 3391821))) (node (node (node (lf 1122313) (lf 13691805772) (lf 1122313) (lf 1122313)) (node (lf 34637770743823) (lf 9371954909019137376334) (lf 34637770743823) (lf 34637770743823)) (node (lf 6510223439) (lf 97866467393556) (lf 6510223439) (lf 6510223439)) (lf 1080995317913796814)) (node (node (lf 10134659219) (lf 112160387203096) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 950363986791481392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1630359) (lf 134151425392676) (lf 1630359) (lf 1630359)) (lf 17114783975)) (node (node (lf 1335331) (lf 112162400469046) (lf 1335331) (lf 1335331)) (node (lf 12953575609) (lf 7010555456314998652936) (lf 12953575609) (lf 12953575609)) (node (lf 1990887) (lf 12349472816) (lf 1990887) (lf 1990887)) (lf 3293453)) (node (node (lf 8560118009301034123400) (lf 954857684640055340) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560226109437932765320) (lf 9002803818478277361676) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803273) (lf 8781695118660283990078) (lf 136905372803273) (lf 136905372803273)) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 1335431) (lf 1335431)) (node (lf 59926403964941) (lf 927847081589604398) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947084) (lf 8781587004781436207116) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040943819)) (node (node (lf 2885787659) (lf 1144021519011135528) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446953) (lf 14966423564) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353741) (lf 91270471270436) (lf 132506252353741) (lf 132506252353741)) (lf 132507192107185)) (node (node (lf 10268893331) (lf 9150449835259330035736) (lf 10268893331) (lf 10268893331)) (node (lf 4228358187) (lf 12617146428) (lf 4228358187) (lf 4228358187)) (node (lf 16711885001) (lf 134151559610406) (lf 16711885001) (lf 16711885001)) (lf 1121530463204868280)) (node (node (lf 88859811084653856798556166) (lf 139651399532616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747289221) (lf 114358336749576) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 1098979476094484530) (lf 15638241477) (lf 15638241477)) (lf 3424553))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 8855337980866691924032) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027648652) (lf 103363622961166) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 15906726061)) (node (node (lf 11610988683) (lf 136352529055790) (lf 11610988683) (lf 11610988683)) (node (lf 133053122240674) (lf 1004399484933111844) (lf 133053122240674) (lf 133053122240674)) (node (lf 102762089264516544363790356) (lf 6936777502612443775012) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880243)) (node (node (lf 12416393367) (lf 113260972589096) (lf 12416393367) (lf 12416393367)) (node (lf 1548461) (lf 5239505895649074839560) (lf 1548461) (lf 1548461)) (node (lf 2056347) (lf 1062950678538584106) (lf 2056347) (lf 2056347)) (lf 137455329968316)) (node (node (lf 57727112241161) (lf 131956428636256) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 81373255860236) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 1098981675520393276) (lf 16577847527) (lf 16577847527)) (lf 3506497))) (node (node (node (lf 2617368583) (lf 376867) (lf 2617368583) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 8855355999663247949896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125297806) (lf 6936741465019331723284) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 69826438094895)) (node (node (lf 3288457225) (lf 1008922875703066708) (lf 3288457225) (lf 3288457225)) (node (lf 101717107957927) (lf 14966636582) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777875) (lf 103365099356196) (lf 1777875) (lf 1777875)) (lf 2023543)) (node (node (lf 10403094669) (lf 12214255662) (lf 10403094669) (lf 10403094669)) (node (lf 17047224511) (lf 7010501413119470108680) (lf 17047224511) (lf 17047224511)) (node (lf 1585320401457315920) (lf 127554758180906) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3187075)) (node (node (lf 97318121808009) (lf 8265006128515753967656) (lf 97318121808009) (lf 97318121808009)) (node (lf 119311039013061) (lf 7231889365801174908940) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807456308923179341512744) (lf 127555966140476) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440975))) (node (node (node (lf 4899151881) (lf 14228676692) (lf 4899151881) (lf 4899151881)) (node (lf 61027123585063) (lf 1004399483054063624) (lf 61027123585063) (lf 61027123585063)) (node (lf 5436448841) (lf 1098979474081218580) (lf 5436448841) (lf 5436448841)) (lf 1974385)) (node (node (lf 7748434236364146507923) (lf 131951596797976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 14161412144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 828759099599880230) (lf 5973385289) (lf 5973385289)) (lf 2039929)) (node (node (lf 417827) (lf 136351656640566) (lf 417827) (lf 417827)) (node (lf 12953526449) (lf 8560090965708674318344) (lf 12953526449) (lf 12953526449)) (node (lf 1925315) (lf 103365904662576) (lf 1925315) (lf 1925315)) (lf 3490065)) (node (node (lf 129204227498123) (lf 7527172396562072010796) (lf 129204227498123) (lf 129204227498123)) (node (lf 1663051) (lf 8707664920497642422284) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063176) (lf 130854635290686) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3514795)))) (node (node (node (node (lf 1597579) (lf 3441009) (lf 1597579) (lf 1597579)) (node (lf 33538393350157) (lf 1008919572671741998) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724082829) (lf 129751768203276) (lf 114912724082829) (lf 114912724082829)) (lf 9224444023324234301610)) (node (node (lf 11476770955) (lf 918828892922937388) (lf 11476770955) (lf 11476770955)) (node (lf 106114751766697) (lf 1071972719321268238) (lf 106114751766697) (lf 106114751766697)) (node (lf 1080978823360118984) (lf 6936741473815424745508) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 132507057856721)) (node (node (lf 12282159239) (lf 9371846792941266337816) (lf 12282159239) (lf 12282159239)) (node (lf 8254890035) (lf 1044957721847988286) (lf 8254890035) (lf 8254890035)) (node (lf 1007709) (lf 7010555475006696325162) (lf 1007709) (lf 1007709)) (lf 2089211)) (node (node (lf 127005875298439) (lf 131955086458956) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412634141899923931268) (lf 134149546344456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 8560136024794692288562) (lf 15906676901) (lf 15906676901)) (lf 3309867))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511141) (lf 8265060184905422045248) (lf 103915728511141) (lf 103915728511141)) (node (lf 100948774286038799349235726) (lf 127552879132686) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16175177933)) (node (node (lf 918828891447050372) (lf 918834390481076278) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4094058517) (lf 1004406082002976804) (lf 4094058517) (lf 4094058517)) (node (lf 1098997070630109380) (lf 9002812838871671652388) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 66528306159701)) (node (node (lf 101715094446217) (lf 139649252048936) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523358271) (lf 7010393326728413020168) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 8707709972986590625834) (lf 6241820749) (lf 6241820749)) (lf 14093884496544902398014)) (node (node (lf 57727649128457) (lf 139654083887216) (lf 57727649128457) (lf 57727649128457)) (node (lf 57730333745221) (lf 828752500785184780) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 13960151120) (lf 15503777959) (lf 15503777959)) (lf 3195205))) (node (node (node (lf 11208302727) (lf 12214255651) (lf 11208302727) (lf 11208302727)) (node (lf 26941189349391) (lf 8855446071655795523656) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523156041) (lf 6936768486617095995412) (lf 44535523156041) (lf 44535523156041)) (lf 132507192090831)) (node (node (lf 5435924489) (lf 1144037461594194016) (lf 5435924489) (lf 5435924489)) (node (lf 105015777091735) (lf 1004417077522071594) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777815) (lf 107763145932836) (lf 1777815) (lf 1777815)) (lf 7986896951)) (node (node (lf 1548437) (lf 13825065006) (lf 1548437) (lf 1548437)) (node (lf 1441187619047702576) (lf 6567788562548890320904) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 876647) (lf 828760199782613040) (lf 876647) (lf 876647)) (lf 3326211)) (node (node (lf 128104447385737) (lf 8855337967672552390696) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502109321) (lf 93467883945996) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835915977) (lf 7674728344649111994430) (lf 136904835915977) (lf 136904835915977)) (lf 3375445))) (node (node (node (lf 110511187370119) (lf 16107724912) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288719405) (lf 14966390792) (lf 3288719405) (lf 3288719405)) (node (lf 62128917192777) (lf 9002857866071852417044) (lf 62128917192777) (lf 62128917192777)) (lf 62129856913489)) (node (node (lf 5704458261) (lf 7822176175558769311768) (lf 5704458261) (lf 5704458261)) (node (lf 101717107875993) (lf 14161428530) (lf 101717107875993) (lf 101717107875993)) (node (lf 8120967257) (lf 96768163708966) (lf 8120967257) (lf 8120967257)) (lf 1693419988264484952)) (node (node (lf 1466531) (lf 113262583201856) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 7231970428395444469768) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 104465416306736) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424537)) (node (node (lf 1053936882281627786) (lf 9150485875051465343020) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13758980235) (lf 12349177868) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579047833768) (lf 114362363281476) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3228003))))))
set_option maxRecDepth 524288 in
private def p26731 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xda2410c82310413e2626f84f10e253e1e31f87309f0b1b9c2ec870e9f070e4c25f4f818a961b943a644c38d9e130a7bfc7a50fd90bbe28382ee9efb3db437e4f0d8a8a3c321a7c34f1ee93dee2e583c89ef30ff429c4f738e3a3dca7bbc10300491fd63fb87f51c3d3d7e27f8f5e85df04a477986fc85db0bb427882ee9eeb1bc4791c54b1e453dce36c833f1e193dc622580ca9edf3bec1b24f6d9c8a20aa742c4a91d091e9641f87a49ed73c4c4144f698dd61bbc2bf4f67895204247b2c50f09853d8e35e86fc9ec3151c24c85110ab51ee63dd87b89ebf388c3fa87f710663d7636386fc8fb3208c3ec4f5b80ee04b27acc07716f93d5e36d8e2c9eab150436d871d06921cfc78a85529ea7140c7a8c5cb0dfd153e27e847f0a9d3d3e2a6816c9e9b16d42fd4f2b89523caa7a5c09d00493d2639087329e8f1ba43894f45892e156a7a1c4fd090215427a0c83f107a3c3a79fc2cb19813cf616987a7905e1e9a79dc1291e731fc43bfc82f0efd3cde37386e30afd041e1a181071e1d3bee77d883c9e6b1c9c392857e8d7712b439286ba9e6712a42614f31871a12fa797c4a9097d3cb63fb87f49e570424261409181e20ad2047c08f00120242780c5e51e013ae62d785931d713ca614d83669e4f03fc25c4f25850e0d9a790c6e50a961b24366871f1e413c8e38f874c9e431d2c78fc65d0cc215fa783c4fb094e3c1a78ece231e370d8c78cc7f50fee1eda78bc5170bde1c5278ac7ed1e2720fc41e4f118c7e1cd2787c5450dc20d0c39f4f0d8e7e041e41e883f0f5e0d8a080c10702020092784c3a907e51f86253853b01fe3c223e3c7e110761f1a785c4a709ea3c2625c8e471c453c1e25c81291e0b1f8441d877c9e0716bc3a54f018dca152c2ec857f0e4e19743a54eff8d921b342bf4efd8fea1fdc4194efb907e1eba0c2c03903093be628584c09def0e342604ed9813e39ba2dfc5bf0b7a13ca729c17b0b7e394a413c17b104e0b9427985bf1db1209e0bd81a3061e1b9c41349ff8aea15e44ff4ef58af215b402f81a49de720cc3c0c7f70f013bc62c985f89ddf164c3254eed897a1b520ffc613013e08f40ff4eeb815214e2774c5af03d93b9e28b84f29dcb184c0fd4ee389e2052a74ec17f1d393b863048273013207d276fc5b5039e3a8276ec06309e51d8e26d84dd0ec53b6e04c826b03e90b9e0bf82e703453b6603581a49daf02940fe4ed586f6103c1c54ed380120312768c17f0d6a0ae23e1c7eb0f853b3e3c787849d9b05fc2b382b89d97109429c4ec987560fca763c6070c553b161b682ac9d7b19e475e4ec3875a0092760c09701693afe1bd84b307113af630286269d77142c2794eb98d2617ea729c06b034d209e2df84f28e2f012c72947118e22137438b4809904e202275bc7470cd93ad63ce875b01991d563aa80068eb31d640034eb38c3614e2758c82710250e8e1be842d07453abe1bd858f09660e2a70cc1791c313ab621085388f0704b43b3c7670f053aae2998432832305e42cc81909d53167c753c17903213a961be83a29d4701ac279418b82f20114125818a9d4301940d24e9f8b4606360bc818c9ce305e47384e6b82f239aa74ec0f11cf9205e31687618ec2205a3c7c8370f1d1e4e0bc804d0b4a06423abc78f0eae203c313475b8eb61e4a401c5610ec2200a74dc60f0c2214e274cc3810a711e6e3c888390f353a2e0e181791d32063c2b185651d153a66004800b034a15b40fe4e978c2607f20c9c1790016064a74ac17903253a4e3cc876a9d230df402685a5073d3a3e1be804d0b4a0e82746c1790b3206323ccc8370f313a2e0d2801303f93a2672481649d0f02d440a876f8fd61dba742c50b09853a0e3b68e81904e1f0273fc0150036031273ec6b5057539ee04b8217016939e60bc818a9cef05e402685a5031d39d64098789904e1e22739c61d015607fa738c5a30d6a0aec00681928fff1d6c3ff85609cdf18640fe4e6d8f3220dc4074e6b856a0adc0068567032503360ba805704d6065a065c0cb00260332734c6b50da9399e16a83109ccb05fc4ffc14d0575270e02a85ab032d173e4e185cf13fd398e2fb81d90b26095a730c14f015614e272fc4d909ae028c05385389cbb18341c084250afe19a42024e5b814a184c1004e598c1a19d23e5c3670ecb20b441787b28ec7151c2ac874b0a66114a095c83110661d8c3b287cb0f020f24268812a9caf208c3e5460191da23dc2e588f88bff18042b185fe9cab151c254850909e52d660da81ad16b12a3e2a3848907fa1152546ca8d151e13ca335c61b03f90fd630a866a87df0fd426d83ee9ca70df425e85a1074539460bc85a50325185630b86150a71393e20085390c2a116a726c5190295392e47380c311e139260a6814f0049391e3f78e4590761f82209c3f908251f6e3b287da9c8715241d483fd090e1152720c5470926156a71fc3fd085d38f635c82ba8ce7186410046718ce615b43384e3b8de20d5a71cc0a903fd38de30386269c6b16a4304865a9c6716542fb4e3186520d8a322c6350c8a15fa717c6370c8e15fa716c2b105a538ae08a80ff025538a627684dd1c4f02141f84e258a0e1bf2711c54109ea14ec2a94e218a7a11ec2aa4e1f8a82121428085569c3b14f42a0847b1c3714042a7409d813a028429c4e198092064a70bc1710309) (q (ReplayFast.packedGroup 6 0x1f408c905a9fa318ec7e8506d808e0e72835c5a1074141a61d28f0aa0cf146c2f8830b0e2941961d0859d086538fe2458e3ea0c73c8439850618dca1c5282fc71f20bb1b943a545eb8bd615fa82dc51b0616052a82cc5a51d49415e3ec87f2a0ab18842e185f50d220a6449550538c1a192a7becf7d094d4146023839ea09f1f241e4504d870603e4260504b8a0a1af426283832037406c1e350498a6610d2823c19d0de61702822c0410111410e02d8088a083030c619503f81fe3c1a81ec42b017d40ee28080ff104940e63298740824f129c09386bd09a21c442e183c8a06f04a481ac4d30df940ce2e183f0a063010401d8436a05f14cc219842f008e0e82782cf05024940b6291873ca057027405f50298a12156a813c4010cbe114a812c6050b02175c31490238ffa201a810c6d90e793bce8058ef31f491f1e01e808887970f2c3e384b4a01b02e4806501f814a39ba80ed00b1de63fba80dc4d10259406626186cf02be1ce280bc03b017e004c04450158e3a404e36c85449f7f1af47df50118c2a113c202500f87521152806c3ff0861402e08a812ca0130e9421f475f8baa1d7c4034e2180820e7208fc11f1c41401e289855a9c8f391c25a4ee58e5a14e23f1cf150aa51f4e3e987e2904b14ec77247db8fb620927bdc3a51ef540162d0839e9edb3db425a50038b0e385a772c5510fde391477250018aa2391c2534fff8c2a19ba18fc31f0a493ff638f874e9ff3165c1cf43c58ff60f147fc83830d7a13127fbcff7025939460268e509fef1dfc7fb4ffb9dfa12e27fcc5cb0e013fde3f884b8878b1f243fd85cb078a133c37f4fcd8cca3d5638f874a9e873f4c3a54f0b87f210f2772c6c7094d3b6e025839e9dab194c1a68742883b107429c4ebd8d9e3cba731c3a907d5397601e80410981393e08f8e2b80c213ca710c11d00492d6673185fe897f12a425f49c38a82388241fc0a11cb904ae282812a907714ec785483989fe3d5241bc5491c9d20be0228e50905b13ec7154823859a3f3240ec5411e8506162c88184903305ec77248118b023af2406c17d1dc920060b98eda8fef162c76a473f83662d622abc1b7138512e62a08556832f05cc0cb419582e606520fac17503e90e1e1bd838687130dec1c4438b86f60e2a21fc543087d129e25384b8896b129c25a45558a8215522a2c5450e7d1d062a287408e7b151439e47458a8a1d12221c543088510f62a1843c8883150c22047778fee1dda3afc8390ebd1d6641c87588f7f20e43df478790721e1a3fec83910211f4e41187d28eeb208c3ba44d5905e13523cbc82f0f2d1fee417882c8f9f20ec3e74525907e14923d5c83f0f551eb63d6881c8fd71eb440647c58f5a1f123b4c7eb0ed1158641b85608eab20dc3aa47e9906e20622b0c7fb0ac11f9e40085608ebf1ff42b045258fd2149226ac7e709a9001e3af80069feb16ac0ccc1730331153e2a0854e8aa315042a84ff380360aea7f8c6b501e60b6415c4f318a163cc23a1c5450e853fbe36d8e249e07152c7814fa78a363e9a048c17f01213be62548ef89d5f00dc7574ee182ea3b8276bc17d1dad3a860bd8ea09db305f476c4e5b82fa396a734c5a31cd139f60bf8e7c8cd705f43354e3d82fe38f2339c17d0ce50e6e1be839a87430df41d04e3982fa38e207bc4af01ed063e0bc818e834f05ec0d341a982f606a20fcc17d03f1156e2a3855a834b05ec0d241a382f6068a0d0c17b0341131625484c4898312a42604405870210121cec37d07390e7e1be839e88ab152422a43b586fe0ed2100c17d040107ee0be81fa83fb05f40fe44578a92115a229c54908a511662a4845888b7152422d47538a961d4a3a5c54b0e951d3e2a5874e857705fc15d42b982fe0ae215ac17f05690ade0bf82b68e9b152c3a647518a961d42375c71f1f011aee37586ba83ff05f40ff4edf82f63b7a739c17d1ce53a2e1168e8a9c83144472040c78016031a7f6c0ff02513fae1d584f29fd30e141e34fe7802a043a7f2c1151c3714042a0812d1e72386a7f1c3fd08653f863c187f89fbf145c2f7870e9e4f129c29d8f269fbb1c7c3994fdb9ed61bf27ecc03b010d3f5e03a81249f0712a43698f829e071bbc7814fd582be1cca7e9c6d30d963c7a7cfc0ff1f3d3f463178f689f9f15241d484f29f9b0b3c6614fcb87aa13ca758c2990d1d1f0675887c09e8b151c7a24fc98b3217ea2a9c5410aa53f1e3b283609f8b0f4c0474fc38efe04b27e0cefb06cd3efe07c8f329f7b1c8c390857e9f7714dc39b47c9905e1f227dccf3902493ede7c7812c9f6718ec7d94fb589923c327d9c62f0afd3ec619e89409ee715147b94faf8dfe20a441ec83f0a8a20f439f4fad867a27ca7d5cefd0dfd3ea638e854506921b8439f4fa78dd20c0c38a4fa58db61bfa7d1c3270c421cd225bc4a7096d12fe25f8f310726192a7d0cf9106d13e7e3638f069f3b18347b44f9b82862dc24fec5cd0ba227f23b9c7d50ee5207e348882d105e207a7ccc0f9098714342614f978d26192a7cac7150b6613ca7b2c6e50e251d7600387eb0eb939be0be8e6e9d2f12a47b247bb80ea04b23bcc7bb0ef11f5641f87d4920701d403c8902825f05f474b4125825e132c0924f938e1e1aec7804f9182523e3e3bf87b2898712a42614f3189523cc277bc4a91ded3e363fc8f8b8f72) (ReplayFast.packedGroup 6 0x32f667a8cbd0422083c5fb4cbd997a085c5de4cf59a5e326c1148bce84bb341412e826919e934166b0825b1a0944162cf8e18a207365c63382cf196944068808bbd040a2f82880c20f041232a287fcbcf1a32086c64d50fd8b3e0632491c47b090a248a87dc74f0ea21bbc79a50a58be6429287cc53d0aa13ce6280848100ee12e479c900aa1ef1fc470e50f5893a43ce357844b0d513fee024804d09813efe2b885770cdd3d0e39a8f430e653d463fd877f1f7d3bde27f847f1ff63d42177c50b1e623bdc35e80f905dd43c6410868ca1cb141c094508b8a0e422a7dfc5071f7e3fba291c52308793efe7df812885df1b6c17750d19c5e1cd2867c6fd1ed61cf2863c50b1ded42f628583f2a16b03dc0124fd18086011c2604f438e3e3f447a14f63808a42d2783c09b019131ee2b382b6924b175c415c7eb0f191ea638e883c860b31ec3d4830502d6433c4928f070d8e14ec07f84a71c8a20ac3f28767206d3c1e1b78925060a31ec3d4830705f243444858f5e945b15d436a492586de0be463d830502d6249418390d1145a433c85e8f631e0d42f64148f1312e23ea44da4a2d8dae3c8c5164f07866a1ccc29b872102ca0adc6da8045217931ee18389b30f522494183830505f223e44bb811501fe14ec27a833506de3c1c09490d10ef6439486387a518f63df616082d28f5305ac18387a913713d5e84183868f5305ac18288f502d60c1c18282f9135e03fc86787a921e204a43bd87a512e63df47ab50f1822a25ca3d4c0ff21a20ce44b981150f523d5a877c6490e6943b622584a0a1d70fe42204a6b8c821cd2511ca6b0caa288a873c5750c95432e0a684050a7112d629f8385096943160fc90de9cb71e243b64a2b849e396c12c4925860a03e418382f906de05ac86890e70a8a432c862854521ce28ac3638924a1d3190412c50e79efa25dc872c34913813df687290cf1efa25e2872c6db069226ec7af89b49efb1b647be50dfa1be439c8728d1d044a2f32873c205043608645e950e5841a083c5f250dfa1be32b45dd82131931437e86f8bb9043e327a871c205043a086469f50e1841a08446b950df8412081c5e050dd81de048286dc56f0da934966ba8bef042634927f3c0091fcd436602490d78b463a5286ac34b12ad434e005801b021d434619a87e193ea1c7c79187350d661f822a2c97713820d242a24925945e249437e88291e2626ec7d48f7ca19f13fc49250cd8c8209427bec9731efa25c2865c6db0db225e2864c04b1d49431e4bb86e1138143168628971218a23cc08a8f57136a1e9c4208fa8a18b13fc7be50c38a3e154a2a2d0c305622704370871d0a89430e08a88f8924b13e42838924a18314fc25350bf8b6616c427950bda16a1cd439c87210b461b523e9c53f082e1f4c25343758b2a0dd285dc175040a061279fc20d0432349a6dacdb521763cfc6d150bb85820b1466b4db599de36d46ee4f7d8d8e3df285cc63f0c8202fa41ec83d0aa142d62cf824d1d2928ae4928507145642d408a87a8a16f152c1ac4f7d8a763df285ac925145642ce08a8f569e773cec70e50b1822a04a2857c6c70a7e3df225bc385096d28b636c86db145942b637e90ab9dfa1542485c6d90db6242a517c6d90db628ba79ec5070ff61dfc37f84d3025136d615e8db48a8b3cf42a242ef822a0bba3d4c7a90f0204a2854cfa90692429e08a82b10dc23cf679e8840a14b0ea424783f2a14712142aa50a1872a043477c509f89b6156a84ec08f1689424684883eaa1371d84314502f9ec2125c31f902f1e2138fe31f8e3e907b20f43f650978c7e10ba80acf132029421e28b85ef07d540fe00580889e8f0bf47a349058f8a001a1bac5930e71049e4a2816b06ea049c4a2481d8e3a0d2c2a24127a07e049c4a7894d069e254c4aa86d90e3a388c3f68f13210d049e4a788e5207e24144a686e905fa14ec4a88f17128e120403b881d01fe1fbc3f88e450f921dfc093503f920a40fc47290971299426604f81fca12f250c4aa81150dc20d2407f82b102520b4c3d2877a9fb3017c7ec50958d421c42849c47b090227da81fc8e5129e25344fa86bd0a76250c08a903ea1230104752508f8ff21de4073508d8a76154281cc66508a50dd64a2816b129e25344a28375211a0d3c71187ed1e26255438e9038a11b24144728e1f0fe21dfc4a380772016250a845c0770b963bca81cc9411e4f0d2c81c41c18b9a0a6403a81c086eb253c4a28375120a3c9c4725055808a3a52793d0551e4e2532844c6d90df93c9e70f87ef1c8a3c9a82ac94d128a0cd424286bd1c3e1fcc41090550d8e254a843c545069625022f6c5e30bda15fa82ac71120aa1ce27f2c2891add3e764fa83350e3e1cd42cd8f231f3a1d3a4fac71f120f0cd43994375920a0dd44a747e18b361b521bac3750d7a25343f088e486eb253447283750e72188448382f905fa24ac71187f31042121414c86910b9a254a483c53b090a241c49583071c461fc43bf80ff207604a408a89f49c3701d470d4a0b8bea1c52483c0751fca250a482c907120a1404505490789f613d4483508580ea3f92841c7c50f1942066c184b318c941fe33486670afd41f62ce839ea0f70ed427944b5896a1f4c20c50798a7e104c3e984b489ab135442050778b420e6a83acf2d0aa541ce31f863b073d41c61d48452a0df))) (q (q (ReplayFast.packedGroup 6 0x1ba456cc11b09e52afe119864a956f04842794a07891e398a4fdc4bd074117ae2f085ea93f315242a389f9140e11ac4fd49f988de12044fc4ab3956e2afc56d821915652afe1038abe956f2bb455b820d15b10e8e023859d074528d651f8477146944e65678b1d04322be2586cac3161a0864578512395be08345884acb95c6083458e4a918a92151c8914a8b83f207ec005913895032b2c5458a81044e2a4289fcb31163a089c567455782e6155a89ec3671df61d0a89dc17d03fa15dc0124abf840a2afa6a3c0451a8d44e62b2818ea26f027c0fc4b218b3201140c74b079f1a388a546cac309ce13a427584d916422a3254bcae3041e2a5a574cae904462c1a89ac5b50345446e2cc81df007e063a58ac1d322352b2e5658229044a2c52899c56d0c952b2e55f822b15952c861148b20a25b079435282aea23f0f9c0454ad393020e144bd4abb95d22b4c0d68abaa23716d402f81a6a22f181c0fa4ad194ea0d2c2a58988956339b47704a7780ca068253ac33d222d29ce5398ad114ee06bc55b4a7394ea06b40d98a7294eb29d40dc8ab0a233181431451178a960cfc4b4510f887638d253ccb0315762ba40d581ad03722b4c56a8a78a21b017c0d24af380be068256ac05f159316d40d249e593ca2b2455881bb15a92b260da81ad1591279655b8af303622b424e7c52914d527262a4854b139227944e7431f863e24b24f2c5490a9627924e4c6530ca227224f4c5490a9627a44e6865713c5279632a89e4863f15240618936863b0c7418f49e58ca6279286ec0551b35433e2b28200a11b073482bc05f0b760692137c26f013207d27cec54b06ad3e5e02a81989e4f15240654ebd8a92152c3384e298f0a1e3c0ca4da98c1207d26d3c6811b4b16a42eb4d9f80ae09e46cdc5ad032d275e052867293ab13d484649d393ae275423089d29b2b065c696c5d71a571fac3ca4d078b763a82067c065019d2c0e5818ae903762aea681c51b0e29340628b851b011904ce09990dc99e300ac70b4cb98c2608cc76b4c9b8b1a323473a8628924b16a42c38925191b00c470b4c6787b63a422aec55d0abe18a2628c09704b607d25f9cbf318ce0b2465a4bf3857e0af46234bbd8cae1d0221fc3a508ce10fa5bbc65508da11025afc4f10e961d342dd82eb035122964528a5708ce298a5aeccc9058636524fec47913f92976231846914a927f6236847f14a52296230847314b9228e2868ebc9143198c1d78452896b13dc25a489f8b26166c387489d89fa12e244dc71d1e4d131e05e8164887b11b432884c70e7a1324267855120ae10f2263c843108a1f64796843d098e154244ccbe5195a08a46b9488b83f6080404f8258911301042cb83e1073d212e309859f0472192a3f0c6d9219d15e608484c082df0cd437587e10a9605bc7ce83811e46138c38f853906fa137488b425d89fe097425c426390421fca12ed0f10fe505be88d83350e3e05fc0bc817d02de09741318bbd1131098e007801d017e10b439a425d84ba0cd479186ef0dd60a7c151910d1111097688d885902fa05ec0bf825d1a5633c41318d1882df0cd479186ef0e3e1d3c375884b02de3bc439a416f909605f419a817f0af205e40b7856b22363c8c377871f0e9e1bac0d5889d11362ef44458cb91b4a366c5fa80390b2206143c587c31142227c2078f971b5122862038f11070e0edc2fb489b801e007488780be913305fc88d8dab11170d3c44d83471131212e0be833502fe446c444888b113a212c5ae489d82fa05e419a8f2309ba0a7c1278379060a0574260488b8af2007419a8f2309c6137438f874f0a963c44332911f080a4462425c5790ad60cd438f884b0c961cd2425c88902fa05e40bf911b066a3c8c27684dd0e3e1bac1a787330d7a443c5de88a51136228c2e5889d1c820fc471488a100de212c27f901c91130cd488d817d02fe05e444489fd225a32da444c34f111622240bf911b1b5522261a3888893fb2ddc007817b02fe005c0d88b5f1a06021c680813f13f92dde0be817f16bb367c6d383171a592d4e2ce85a10e712d465a981bb036a06fc5a84b5396a606f40d88b5c941b28345bb8d7696a732345a94b77996608945f84a0d941a335c10d8c0a941b086410f8bc893fb0b2462845cf925627f42e78a0c96bf2ddc0de81b116bd2dde68381af16ed2ef65de8bf31a5208945e74bf3841a083c5f94bbd993632dc1098bbca26344c46538bdf044a350a898d113042608345e45113a226335a884d13122122f4c1088bc0a213085c8845131980e334c1078d3ea25f44bc1098225194944be5ed820d178d44b665c8317193536a66d483171a5d44ae10b8dd0a25313fc23c90ac9de31a4c77840a381460312893c71f0e6944960b38126a24710ac25051218276021a6a3c59f031d235618d8d469193232446a88cb08f2231246ac47f08e6234a464c8db119211a446a500189ea400288fc335054a0c141bc511d8ef21fe288dc54b069e1bac38f8f2309ba138c19a87e122363e741588860a2370e041be91198a72445e0a884c0a22b12242ad51139816083c6a151118b96375a887c3350e3e1cd437587e11e46138c26e854b085a3b2c0ab84c0a21b0dd42fc510b83e2350a884c229193d441e1628c8aa15732cc5e4822319d5358685586fe9a0b18640fd4c8d836e323267ac1d71cf1) (ReplayFast.packedGroup 6 0xa5e14b85cd1f8d492e8b58e84a49301248d24f878e3e3e1a1e3c3a508be0f1a347c6550d1d491e2008452a187188467d82170446346a76ec0671db941968619012886341942185245850a039a921c5690049490607c8f3ca47f0a6c1b2523d813a101291dc0650189013e1ca8e5d1fa23fec027506988be41a291cc38d0af147267f387c69f8f3f1c37d500d871a431c80690a1239245aa91bc643017a10ca91ac7ad0f1942b627f90ac8fb71b1c37d468f8d1e1f6c2214f8b9f1620d248dc4710906246a81ac4cb206948ce22484f2a41f132c9075231852e0da2917c29506cd47562bc8f2b02124752916cbf116ea034461950a5810a4292915c6f31fd548a625686ed09e5489e11b91a6a44b080c81552239cba052a910c2b1056e366290fc59d0735487608d82ff0295486e19b91f0a4331c7c1a8874ca42f046c04282ff1c9948566d58c83058633727eac5091faa3cca8fcc51123f11f2e3e586fca4271874202521185360da2907c7fb206948368698164a4170b6427952098a123cca903c511075212341f64ec386fe3b0a902c28f13e5480e23b80e8a2eb11f41449174a3a314247e891d0a3df3ef48f75091891a0ea4288909122e148067279120a3ff1ecc1b3411f816e047a8fec66509221d8c2ad51fb8de21d2a8fcc48d0ab547de1028cd68bef164c2fb51f58da6191c39b51f38db6141c3d787b30f4a1fec3bf82d31fde0b1c09451f18e3e29aa8f7c7350e661b2c71751ed8ce6472c0a78538a3d714dc0b251e9808a46928e4c11f2391479e5f98cc31b220b0c63851e58b7e069a8f1c5690ae217da5b8c57106fe15dc1c08b70a3c3026c58051df848233d2580c05b01892abe5678aaf05862c0247fc07911fd41660269058a3bb1a543a551db96a60e6a8ecc0491d4d475e1f385fea3ab011c0b240f181e20aea8e9c1a1034601a42df51d18a123ccc802914aa39f0f6c72e839e82af055c29c51cd8c460a4c0598beca39702ac10051c9875a3aea873c56721cd471e7398538a38b086467551c393922cca8e0c17902fa093a28ec2bd199510662858f2e86df0dbc0b74415882a147420c51bf866a449a8dec1650a6e1cd28ddcc791b7246e615f8d98a36f35a415f8d5e957f01d42e68abe9ff30f647fc51b58c2608020cdc4df09ba0bcc6ba819aa3670eb404083f0a363016c04351af9b6e0b24665411d85da0bd408e82baa35b08c48d34c758b42011c7524b5d96ba31d23a8c6f10ea1136626c8538a3570eb41f950f98a164292230c46121f146a62cf8e94a34f027c05f51a58b463a9a8d1c34712c545f6742917ca343350c6938219194d467e3bf901ca33b371c1b78db8a3370944391888aa33333d466b419b833600928cbc6db09fe1bf28cac1f11a4d391e27f853d1c8d464e1fd8006a32323ec36c84ff0a7a11ec856518f92c2030c4d2518d81fe1b1c860518b85460de28c4c34b1079391e3638e469e77045479d503789fe154c3f887fb0efe40da40ec81d1309461e22284a0a30b167486451838db61bf28c0c3851bfd391e23983851c8e15428bfc45708b60ea4252517d9d22131240ec167103920e635e8f66903b26dc29e88f70a0e154c3f68f13107225d41a789bf0db2207241cc5070aa61fc43fd8fef10721af44fa89bea2f707c419244bf8a1612fa40ec81d12c945e61948f72a2ef1b1c7b651758caa43ac3ed868ca15f42bc2698f9ea27b0a1c36c8653068a44f2875c65521d545ce004800b018945c6288848d1e1145be14a828f1255207e40f86fea2db0cbc14783689f3f14fc7cf516b820a04340125169867e3f067e09148a2cf141c37f516599624384691516383fa159474a516186fe12ac27950cb803612bc8654f2b8af2143c8028f2aa2bf07741ec804e97df2fbc2598bac9a9b457c11182091a99457e6c082171a41457608b80f6a2b743f40c685a30e6135d60bf817b05e535c66b88d750966317a8accdc518f212cc6de5157875a01b28aac3f307da165c7524f5d80b600ec045431b9aaa36bc18d8dd28e0313e47ae46fb8df613243804f6d8a7e13e42e583851eda1c028a9c86110ca0092516c565145942be28380ff215d12de29f84b6a2a30cec19f8978993708a464d501d8a0e1eea779c50720392afe2838ef293d3184c55f49c9939227a2568cad112b131461048c50914b27f44524a5d88da2972890c03d22413b563708ed4a00314ec80050e1840a438286ac34921a93e962838fa4a017141c80549fb8b4227ea7ecc1cd1fb13bc62d78ef096bf01a45af413380ba04ca67ac03f19e9453e05281f8830b05c40c24819846620628a6c23310191fde01987f6a29714242604f838a163e0a8a4c71d067e404a348c6510a461d022a7c54f08fe1fcc41086909d7712a475d51478a7240460539010887f0fe421f443d8e3a10f2894c5091e5d209627f8824992b1b643d44b718cda116a5b0c1d7031d2d4629e91288e7f2d445b8873f192a06e45b0514583024424113912ea287450469b821d1a35450610282111ad9425e44582509cc714641be837f0be6389a56cc54b09560dfc468c6f115b1231e2459086918b11747319087118a118423988c6918b234423388c4a10f0df41c090968af3143c2bc4cfb97c62ff41058bd096e32d445b88caf035e33ea731c37d06fe421a576c1d916412b6e28d84ab06fe)) (q (ReplayFast.packedGroup 6 0x138485f81e507aa17ea0c0c181192606dc6884181830206f46884b679a920f045b353098db23582983c38d085d4c166ed8d4304da343a92dc0bd24b549ce26188a3021a0e7a92cc33d24e546be7dc8552a1c339cc3098eeb03f93ac62e68eb09afb12b415d468f81861a3a146d16f128a0a3414989d89af70cec19e89569af335e46be86791af53a0e74180b491a3152c4684e2b823238aa773c2171931334e08d8350995b045c92c4c9fa55a34143a545f98bf617e43748ee698e331c487190e11a3931c66568cd30416327a411cc71104646ba65ac2cb19690b06160851ca607330c1628d90a603076474643cb88ee0e141e54147828e04dc27952fb827e4bea97fc02b1f2e3b3c70b4c6d83aa31b297ec23f19e94bee01e81e12361209e41391d2a5f316341148c8ca5ef099c32d52f58faa3c4c78584cf0e79462e199918aa49f493c1b25075899241d2979c89f0c95418e8319006a5e301ac0d252ef83a6022a831c71f0dca477483152ed850e0cf41b252eb895a41fa974c4ff0fc645222d8c7330e221c4c2d88fbca50b1cd43358fcaa05f1b647864fcb9bb2335c1088d429e33140478c836281df04f4077810e9f5f1c7c7aa874f0de20d4275acf691ea9394e24b863f0e6a1ce481785332509368672e925099ab164c3884cbf86963eba4eeceb5100124762da8ea091ff23fc03a89dc91ff23fc48e426f8c0e09ba65bc409077a0e1a63fc2030c95069e26f82e3034d209e171882698db08fc0c64c4d87d23f2a0d3ce53034e01a42794c498026002c0454c45988a368463f82cb057a31b2622cc45189233541638cb698930afc1668cbe988b311462482c1189931fe6d08c69058a31fa6d0c2cf05920b0c6d0512f8026002c0435109a21244bc115821517714b9e33e91188cf719ec88c52e585ca2c52386c14907d2023a1f1c70d07c617fa971c7950f4200160cb800503e94b86288855a9eb714147ad52df8a323b0c012807f07d94b763f68f1311353c1678284b69d8f084476352db85aa0ad296ccc790586366296bd2d725b2313c15f8cc0a5b30b2415e8c6ea5af335c64082c31b454b565c383c11b994b4e1d583f0a5a3007c00880bea59f007400780bea59b100422d4a1b852a0a6450d52cb8d021a1c70952c9881e326a6b0c4ff1ac14b1e3c98ea70b320fc2962c9c3223b4474072524382f2490c75352c38d6a0ada91bc3fd091648da960c5810b560f0c34285d6a57f16142ab92bd870e4aee3df87909b6f07846cbc143010d2f060528200913322645e044cb899613441e4451d9b2e14746db4d2983e20cb41588d28a5731b8c78a91488dc713fc25c44418faa3c4c22045e58dce1b8c2bf8eff0bc94ade332905e8763114c22b83b101894ad628d8712a2c708d495382bb0036458a959c03f03214ac60dd8c8c84cb015c1328196998f32ac66381b5191d311e62382c71995226695888990432086c6034899a5622fb41128898a563089c114821d17c92f069588bc1177608ac44c4bc184422f02958ccb1178e087c66952af8b7e41ea956c61b03f540b638f87308ea71bc43a9444188861104267902ca5571bc4100861b0e954aa61bd87910f7e1d640588386a54f0034005823503fa15d415d52a58052160420792a387820e1a950c239235131c66388c770596311a94fc6e520cd428e14d8f8d21454a763098ed6a1d7046c37490eaa5370d4437550eb860635d2808c46321d52b4629a9010896f13dc25b4a7594ea2b428e5c61d23950f2e27b83caa5330a4c07352978bbe1c3a3a2c64d0e894a562678744a52314349485293871a228a948c6cf1e8d4a3e08484c2a51b190c21a489d89022272800c0ff20014a2e2f887149d530954754824e9783088c5e052898dce1c52943c7ed0aa930c60118011021d277603b89dc974b177c38a4743974a037461846918e86133c34852858b4210ba941c019003e0dfc06284548bcb179438852819c62121478ccf19097120a627f88288deb36f41e08dc08bcf16dc37a45db8bce176a93fc045244d49f60688b8c85a70b1c169527b8506039a2edc5db0afd49e608c814aa4ef192412b5273865649ca74cc4ab1d3149d61098d26a4e709f41b2454f8536153a938c28f01c9490624292411089495609d81ee9fa70cdc92a4b0f8e3e1d2c33286610a9612a42878fd309e6005c1da4add961e083456e526b89ae12bc9358024a4df329c6758217179149b62b4857b0da949ae03e921ca4d301fc7265267890a12e2932c6c72305498e1fe848b0865490679684b8a0cb17cc1f54f798a923de21cbc39709813fde24080771fed0f1627f85cb20ca11fc3f892410789498629a81530869497e3df8806a4bb0ff42439070a4ab0ff432480bd0e6a1ce4219848724a9496e2998433092a495629b853324aa059281cc3fd091640e2688cb9319c206bc688454f8b96153a92cc4e502323d2a92bc65714353c7e1d784f28d771aec78f4faf8e3a3eba788c71f1e2140de35e9088942714ec07f86c7206d11ce2398a129c67167475245f79e0617dc7198730a4ab10d44fdc04b13f5419623f84b8905320a48328832a4a71eb43ca525189824014799524fa0ea1eda7d7c6d91f5d1f6e3ed87f0a49b012473c47db8ff61f6a027c5190216013a832cf131e5a41927edc17f02f60bda7e3c6d91fb645220d9c1b321b9) (ReplayFast.packedGroup 6 0x452c86c9128920f0df41c080bd251922f61be837f0a221264832488d818649ea418c517060e282a094c129161621ea094d36710924d9c011801106fa228c0878871106221dc237900102521af44838868825311bc4ea87f10efe1404011857b057600442b480ff20021af48818c77066e3a546238129024a045403a88bd0602223263bc0230af60aec63b5103866a31de39c91eb1ec63112623cc7722060b146235109a28a442265ac51d196a4c0a9b3c167106221a29afc37d114621da585c83102d621a2418cb0b10f620c40b4884896174d7c1be88a310ee388c3f68f1306b60044011801f003248644438fa91616454a90cc51b09560dfc37288d124314d8e1948f1ca6bf20c4424508786fa15e27a9c5131e8920c6418833f0e3a21c41be88a310ee3d4c43d8e230fda3c4c5de885c9ea70cfc0088023003e00648438f5322a5421e1be88a310ee048c0088023210e043c07f8c8305be31e2418c831110d4a160688b8690631b942a581230046006441881211a16458428688c5067621ec1948f1d10ed23160088023003e00648a948318a9600441c085770956007c2b885690e3e417c29c866f24363a54418887b0ae215dc82f866f118a486c375833910aa0cac78c4831a436417c80388310d2a05541959284a10f1ba48b04ccb892e421a585cadb06062c2a63bd10318ee0b0c66551618a8e144c8b052b383be4aca9abc52f0a5213ca73ac6050b1a189c73a8cf0a6a72efc5e8821117f94d362ca85f89d7f160c1e08ebea5eb08b45b0526583b64692628c60718a148860698c36a4030fdc326917ea3ff090c98050a789f24992845d1a50e1d41065f18bbf040a2f42817c77b0f4a38b263dcc7b1d4d3d6632892f49ea7429c7d44e578e3a40ba37bc8430fb241a22fbc11500ee14148ff812c85030a044a185f702d625140b488e500ee0454282812d0efe1ecc37b89510536422c1b3895306720d0c613c6eb12a91bde0b488e500ee141408a812d0ef61e941db86f712a6401c24b8949184e3c144a646f78db60cec71645f7a6ae251c2fb8953200e12340b5894b0cee251414d894101960aac82045f7a6c60a040b5894302461bdc9ab8947128a0a6c9af89550e3e39044a48311215e25347ea86cb244112de38f85f685030a044aa81690e3e47ec1a789451cae25047a986771ec247f47ac869d0502255481486f11282239425b894c9eb3032c4a5828520813d4e4a282ab12a225041438f53128e14442ad8f71091a4d4c6194f538e3e1bdc1db85cb0bee362272bc95512a620c60b488e5069e3d64429885520c51e067278e5d010d148e1d284690ca2148c81044cb80ee172c2418f53106220cc72b878109953d664a289510536151c28986e9269a480418090831ade1c544a381e51eb1480649582af00ea2bdc5ba920118c93c1603b8f0485030a049b1c16911c90a064a0936305024d96142916885034d8c4a0828502460d6c4a0834512a6401c9b2895125160a9c14053658e7619dc15583571afd4d8e0b58944a5171ba4180928aa6c31ba42f883010e2938b608a8e2ca517144c94546919e261f5432884710d214d7e1a191f306cd4d767b787409d9f3b3c678535b8d7a41e29accffb21ad4d5e4a88f61128d4d5619c8f74a55f14e40aa87349d473a8c95743cb80ee0f2a7c7c3e709492b560e98ad49eb71b9c2ec8714900300b44004d0b8032008c0909160888701dc1d280c308d6039c3b9844299ef3e3c7ad49039a1606ec67b42819256250414084910196240c9a9c0c312951dde3bb835ea6a304547ad4f0581fe3c129a7c13f0e2e0fc29a6c0f901fe130c4a647bb822a1eea842c47b21090f2e29f83caa69743f474f8738920724ac7b0808f12062d1a9a4c497205149ce2068c9a984f228c80c859d24e512de07f89551eaa251c4a8864d0cca252c25b894901963c44061846b02be309a7a1c71f1e854d1e7d78356a68b183434b864aa6870ec40654ff988523fe233ac4550ce94d0629c871f07e94cfe2cb90509a5716ac695533d8b52175c402878f04da155a695c5d71a5603323aac1750132014c3aa533b8fd2196a99cc50f1e5d34b60db8d2ca66f005415d4d2d8b560f04016858b257e155c3118d2ca66b0114999c2031cf13afe01b8ebea663080c728419980aa16ac0db8198a65f166482a532d840600fc73c532b840633d209cc05d0272021a6cac1b10b56015c6ca4f4d839e3d32312c7c10c494ca60f1870906253bbe3508eee96c300fc5b05327808241f2276c4ed0e1d4c960ea90fc9c33167c70c917ca6470edc0444ec78c961c8c04e4e6d8b1a39b4763532183c2023a265c4cb1eb547ce08a91f29ea304547a84f8f9f1e0d7a8bdc32b22f54c7e795839ca107145c374830114151f7e2c883892106061225bc7df096d4c761998a6a9f373e6c6b5531b8dca3d9438f905f0d921c5439a860d0bd54c66084850f02954c5e19b82a69f271b947c95315850a0d92989c53b25d14c4625484c30d9e228c398804b1d5a41f23efc7df0faa41a281ad03521c94c3e2359008a097412c07c8124a23b44742aa530d8da63cca985c617080947fe3bf91fea5470ce41b047778eee1eda7e7c5970e1d352628b8fce9a230d2c49f4c9382fe05ec17648018b0a4a8a002c5ad0c1209b400245fb8f1e1e64066855f100113be27384db09de)))) (q (q (ReplayFast.packedGroup 6 0x48ec29c815506a222f40f6819b1cd2090c39848bda5b6075496b477786e20d5a226cb9b01be381a033c54909c2113429c406381960dc403380628ec70574411451d8eee4912160c2c126061472033c3571c763f32031c37105560cdc1b880cb00c6019c1a883570ec614cc8fd476386ae0d440a887630a5e47ea3b1c54920010b061608cb480cf3dc446c80cb089e018c0a8815d06e20ab40ec81e3055615241a883571c76275c805874704ae35d429c859325d5018e1b882ad03c6079403184d709ca14bc0a5816d06a23efc1ab406386e2018c3b1806706ad1d8e1b882ad03ca05b4669905a80cf0dc4031816d055a078c0f2806719a63932033c06722e60dc415681e300c605b40f28cd32632032c06090231f9e0aac13d84c702ca12940578249076214cc39b86bd0ec626744cf899b090a14ec88e4763917a26e44c889af1eda26da033c3710556032c2a485af13ae1d1c5ac80bd02a6451a031c371055645cc065902300c61564289851106ae1d8c339844f0b5e3adc5ac4063a2e6408c062806300ce0dc406585491ead408e009801d003e026c74450218eb6204a7dfcfbf23f5402e26f811b0ab605b27fbcf711fed400629c871f06ad3fde1b893469f9f0dc429b8fa49f7f3dc42ad4eb782a63ada7d2c35123f60d5a7abc4f31c7738ec1a84eb78a920ec42d785390c2a3ada3cdc60904da43743cd81f49e770eec45d4bef97de2fa2792d0411e4a32ac1048c9c9e4b086c1078d1a9cc7091c1554e47873641dc7e74e09a0fe417a6fdc1290922401a5a1c019003e03145a14b9587822e526d9c01f003203126d7c3c10711033e04d844b019d20462c085a91022408c2eb4d6b8d3a43b20d3c4f1034d351e6bd89589a5300b495f4ccb8a0a3fda45dc03911752a2e11a8a8a998f141c8584cb7814a2c0264fc53d21091f7e01c87de991f1bc464f4c778b1632da5dfc21b2561234e2c888d29157082c4554b7185aa0ada386c1e70e1923661c088d896872dc40944ad18a5a2b42592c03f24c92bb61208aec961709346a340ab8156484a493c8c7025109fe142827f1289248630c91ec920f12ac93549038a023cea470c1e722bd236e061917491b34a0c09448d380720e2a464c1d32219231637385b51a0522f623d92c48fef07748d2462d8b0a103c3fb86870f8218b245dc5911eae061245bc047074610b485e907c915f163470b48ab84be026488b40f581ea39f2454c2c3058e33ba44bd0811b1d224e6648223177d223e449888f198d224e4818c8e911f06b40d88d6a90e3441c62747f59246249c23e89208e9f163467843918866128c1c884348a9f3064704822919c9148e3eb88410a45110622092868a87145c1f8429580de04b2094c129052a220a169c6d905a510fe38e831d869220f2169c4ff0e3a462214ac29510e20c740b5887b05a6221c237854285a70b4c21f82948a870df42bc887702d621ec29d84f90e3a1b6441e834b10b9126e2bd85690daa27d218ec2d3052a0c7421fc5770af6008c00f8335069e486c46282b9040221746948854863b0a5443888871092141c0b5887b08de12e43f68f1316162172169c29502d60c741698848863b059c14a42d390e221ec43f82d3110e1c7432890210fea2112169c295069e21c443f80110aee15ec011801f0ae2006415c9153056219bc42e86551b650a5616982950a8621a443f829b22d2221c3788c7685a70044011801f0032454c14a887f10d20c742a182d306763ca43d987fb0efe0df41bf887b0a2205a44248fa5087e402a169c29510fe150c27f886910e211b425c87f90f72217419e8f24852b0a54434854310e213fc23792b9110e486c8a24295863a0a5424d816c852b0b4c2a1831d10d212ac1bf851902d2398c468889311c20a548b442d3863a0b4c2a7816910f5153e24d887a85a7150c43488710022008c00f80190a9e454c237833b0db613fc25c87ed0fe21e943fd877f2306212408a82d32161153e2a1831d10d221c41be85791cc623142a787b71e5a11bc371454f8676153c917888e8a9f0cec1b3853b25d20a548b7921b112d126e1be801106fe006428888bd0932400221fc06f20650f1638e833f0ca24d7218ec129110610fc843831d087e1d3c43f8849078a21aa21fc43f063a153c2a1849b1196236c46c8e4711a5126e21f831d0a9e232424d85430252478c43888b70caa22a41be85cb1bf622ac1c288ae916f04a4464849b23c621ac2e58fbf1c09153e43b886b0e9e14ec434831d087e150c3a7837d0702128c21786210a9e21fa3a7c43f10f5150e0948882887f21ac18e843e88c333ac60f820f1ab110fe0b481290022006404491e31092220c43f80770b962e6a18ec86910e2004400f8019063a21ac23081690112332c90d80bf05022124437845f00ee0a3c0598b3b16861a8c21f44618252220c8bc8886863b0c74435443f8a960e04255871f255d0c7643d890710e2101c4348129093a13f423087ed0faa10fc18e80c3116d0c7627e84610fda3c4c8a487d5087e15ec01180c3117613f423087ed0faa119c1fc90690c9a1fe43dc853d0a861c7c592874f23f60ce415c8daf063a0d8a483c86f10f621c423384fd10d2241c8a2c85509721fe43dc925910b9440e6a18d7704163762832c33d22f5400604383ec98ef3efc7aa4b0b8e3a1b6432b873c9417) (q (ReplayFast.packedGroup 6 0x2ef28cdc64114d60a848cd50a58a324292934d22f05e949961a28962a40b0a149024a078bde281a92cc6bd0969494e1808712a48b16e41fa523ba59a127a7a0c7191e81060e0c18c42a45f13cc2df92f0991f0cf49274c2d8556323c0f88c2ca3ef19348785167870a26527f1c4891fc5438e7aa86371ed142767ef892a9e030c0c094851b0dca152c2f787091e023e4c256904f056941ee12890e304a9413e00a811720f5407612891e904a919961c086649f87227c7bdc6cd0e6129662b78a5896ef0a144b24a6981862dda52cc5750cdd1f363d984d31f85148e24185230f921f32511c5cd203a134c8b347cd8a0e01dc7bd468f874a1a3a3c1c7830f99133e267904e9443119423b8a5891ff23fc84e4a1d9446288453486531439288e5118a709443195c3288a208f771dfc3dd51b78a661cca8d7c483253146862d78714a2cb0ddc6dc51439aee0dc46e3468f85121a3a851c4ff25013ade85183630a42147c75b5107867a4c5275bceb70645440618186e925693c3e77d8f0ea1ff0ccc7c6c649224d37565068ce783fe3262668c42904b1306e96e8e1e980b0a6c7c64bc598363014668822b1789301611382291809306e60d8ce7044a3752871c04503213f7e5c38cd7037a375a79fcc0b1bb2085c6a14d939dfe1ce2662cc73198a0b0c6c94eb58a0246ba69bc53d1cfd33268838d3726a6083c6644e998252152474c46bb8d763ad26d0c50f027e36826a0d10121fd34ce31d863f11463cdc0258fdf20f9346e8d490d70e7132c626d84dd0b8132965e98d7724ea2fc25e9cbd31a86087c5ef4c99a34232648fb8d7699333cfc1038cb298e331c468d8c99040e08846524c999962085464c4d1b98e2438c11391649957027c0ff866b0e6913b626d84ec993b002c8d242198432330c69982051ad108666558d1b04323272655c20d040e32aa69fc6ab0b5e1aba692c7210d961cca62ec963069626ea5eecd2517ba30241048d4097bb087c1038bdc97b746dc62e4bd38412241e1038c0a8eef1ddc5e98bdb0412241a5edcbd31a7e087c5ed4bd38442088c1058bd2a283450c8a045e58a363d6c77f85e52569484e01f91a8a3db027c89d5141a28232aa5ddc50f18c5113e2278bba8aa313fc2a85189807e446c86b871098c739448c447498e92082410b8c628e932eb41058bb4832707ec0fc8565032511468d4874908a146269ac8f2e9dcf1ba47c482f497db081410d8bde979b46246594bbb97da2eec1148ee697772eec1088bcca287450c64e820b1991478e96c8ccca38f42fc2fe4d5f995631741618d5ea313349c1078bf0a307362c1148bf0a2f72f246598209194d2b9e1118ae681eb35f407a51758bb23bfa449c893195545be6e2915f98f20b3c6664ff39fe607f28a3c5a320a928b673981fb03f228b40548144a28b370c7b18bfea283450468d40f581ea14e2899c27b01c6035c3a1511d84f642ac10e821b183d24ce03b8932a11f12148478e1ea233193412e4f159e2a3b5271cc53721dd2786242847b13c13446688892c9af7046493447478a661d1c22d4d47859a460a6a2c45d0dc52fb62278cb11a46083c5f64cdb8f8218aa660cbf91982083c6984ca19c72471a5eacd7b1a8e0d1c4b54bc399b62f54650821717852f56114821117a9336e6068cdb041e3512883d353042e08a464e50c3a2523b6c904501b8a0a1f243bf901aa17b016c2259084a16319e488c50878b1600cc1c350258cf24092842c0a5019142064cb834512b541de2c381bd1c2d41d6304826d03e941062b19132a067025c0d7820f0f35408e16f84f2a01716ac4ee4da3904603c416043219b8e368c1908d42a00343ac4604ff785620adc6d14fcf833a0bd2751c11b1d460bda2cac50d0b2919961bf81291b66199422d4fbf8756051a2cac5950da21c3a7abc2fd1eae3d1a2cbcf510fe116562cb85951e5d3d5e2ca87149e1301240c84eb78f561eba6bec4af1af936461588d909cff1c7419f83631e1a41d43db423b847620326d4c2671b5139a61ed8e209cbf19f4302840f0c5109960da8264846b08d4682488f83d2223c4954e4d838e44326d4c5ad0329365e3048d730d0216a43d087ad0cb135ce1308da89adb00fc0ed8d968abb1f0c40a880b0aba175a694d25f0bad295e25484af007e295a68ec1dd032109962d5826499f701047194cd38b0e06c42d585d6996b0edc0474c078d3243b20d9c26703652f1e1e08d2897731a5c5acc60d0cdd00f601e8a578276043a26cc4d709b129562d68d9f24a6196a483c207180d1dde3bb8907179a08545f249078456085c68e477797da348c1098d728e93430c67d82091a6d11468618d6c889f113c10d822304123292227c44f178e08145ed444f841608745dc444d8ac61594336419b8902121452b4145895214e2031cff706e238ec3bb8f550eee018c1b880cb0cca0ab40cd816d028a14640428f08828b0dc40cd816d01961ddc22881450952143c4688350828b0dc40cd816d01961ddc33282ad0e921d1c228844f00c645cc2a4835119a60bfc6ba844d08624c7c0a28dbe889b026c0ae8153120e14e20a2ca5516b22cac60e88d1028a11325acc3c307762c8c5c8814511a129564c988bd88fa121452a419b86e2032c3bb8665055a0aac3a3844f11b2018c73f91730a9240a40b49007021e156c72f84d71602) (ReplayFast.packedGroup 6 0x35dc9758c0a881b189496493271b9a1894605923f25921a8c6e9840d0d42375c4af869700e200cc1dd858501aa11bc1c38c3714a61f1465c93030ee2350c66b820f01694b2691f86770c4a302c038854d1bb24bfc6e9869d093a376c302930319ae4b246e68041263e023c983c1e11b714c0e0eb803f011e022c030805b08b614d409d8164a593302c96481ab25714bfe206807125bb12044c552b9811e4a960a18db8a47f189460580710a9a12946e9840d033518966058b87247e18946ec86a32241189633b8b8701be374c352869d1bb6375c5c386251b9a3a4466b8fdf045239d2312c6050b02103c31292a492bf025c04a895f1a8549ae06f8b86a47f2e1c60580710a9a1294890c0df1ba544466e98dd90d5e102488850518b3a4142888d33f1b991036206840b1bb24c9c6e6510b8c96184c64c50f18db23e2a840c40d081e374c7e6c3db1b993f166ed90331a1d3bee5c38cd71fbe06bc2c98f4d1a1d395e6ed90bd186d2dde6bb8dd92206088c537c1f9013e302a52ec15d1901296e04d8c36948f343c3028a54944f0edc24e4a1f84ca343a4afccb9186d194e01d816488eb080c05f44498c362f0216cca5d14b611d4530427584ea194c50f427594de1954513407180e2112416c90f112be05a413a4a23926623b403c88e29423265c7b989948f0323bc23b88ec84eb3d8495c83571b8e4ba4508849101961e0461b8db905ca343c13a92dd12d128467b0908108ee374a4afd0f105b23d840b491fd0de2032c61b87810b8d24ce03a89328f03032c61b8e4b16322c746dc8781018625744ad846500ee374c5c38559011e393c0f080891aee00ec0698c0a8f03032c61b8e4b12be263414280771aee4c845c345c792fe030c4ac42d9948e43c43788fcd05b111260b5844918ba4672224c16b00e2486c885912685b3258c4d380cb0b8d01c62248a1102da0b6403844b78406420c15742d98a260b6425b8a230f024b7c4df871d099203e407f84c313611e06935829b25ba1ba458e8db906d20c043d9893f0efe01d45c381250f0203fc4da4a23a5ba23ea25bc2d90a261c7c37286eb20be449c7ee8fc30c9a414c36484b710fa21fc7048965019626a42e3c0c3186d12de19c911085b3144c8038985096e2ddc6dc86e911d62c6458e8301126201d45c38fc51c9e13cc8908d6d05b24b5a25bc86710d225f4289871f0dca449c7ee8fc30c421b244ac8e0911b625fa038c449142212dc95c807125be26fc72b89bc80e301c496e89c080e349ac77d8f731b720b444d1829b08fa35dc1b487b10f661f3c3fd877f144624fc0f081e3039607545c38dd71a1e335c857807100ee01cc2e385c51fea4a643c8862301661efc1c484149df723ec19f91491df648fa8b3c9a122ce26ca97bc97f23f225ea95cc98906ae25641a58dc696ef26241aa896b0692371a25bc449142205b425b871f0e6a3f742cd8b19163a43c495c8f7523f6350c326905325ee25945bb8d771b72018c16e8c3704d6343a97bc3390e3e1cd4888d23f0f6a2084310829b1aee1a340318249186e035460544b78e3e1cd4310898512fa12dc8fc897f11b6256225bc985130e12dc888897aa18303fc27d90c0942305ac5085143934626d41c28996942328448a152eda11a343a8a1cc5d228626dc1448962942305ac50852b98c263fde8e58d919dd60802508c16f06720d3c4fa92c306de450c5088d9112e928461448d91142111260b4844893ff27fc29c44498892059c523444982ce1c7c7fb85150ab61cd458c90f123f623442dc8448a1e32f5495c4ff782ce1c7c39a87330b3643c4873905323f63fda878c71f0e6a1ccc2cd8621130621ec43c89b7133a438c3268963050e4bb43da847d21e13fde7fb8972a217258c4a7880d22154b7619f92dc8893183422452f191de23cc1c288eca5d703745c352e9867e268a96fc985067e26fa96ec3571b8d4b6e8e58eb29d273a4c6b94a4786ae291a569cad312f9495e10182aa943f194450f4a7994f248ba4e5c9cb0512279a523cc5d1b8d274603b807513a1285e52386530ca2285a523d257148d4b661fe93068def0d2c37b500981864022962d2b3170d3f3e3798fce8ecb0d8c3b287b309a61dfc87252c186aa36ea95fd07d04b127c614d828513e1495609e92548893112433752b986a2371a958c6371c5e17b496949cd850a2732957cb5f03d93e2e7c586fc8ecb0d8c3b28e24920301dc03c8900902319e4408525b8c86496a954c5ad25ed4a660d792fea16316048584f578dd23d5a6d7c5851b5d443e33f910e834f13940d3528d836e4b0283bc02b20ed421e20790869ff3090c9924c77805a31da5dfc587177d0e5e287839695a3011c7fc46618a4e2b4232ed05f0cba198495b81291dfd4a1e01492a89d8f02dc7635283836e4cf20a0c141269d32b62758cac8c5b088c3164d958b0e3652887c273221d06060378180a04b16a4812468f91ce1a3c4784b7785362dda940c0d3169549ee4ae80c31331282e7288a0a87ff18fc24a83ff260d3c7e2a486f31e3d0ffe1ff90c7071a125408192dea0130fe48044fff9ef23ffa93ac71d1e193c867de8a6a95b34404875851b15b23c82804c45f201149ae1aa91511b8d0e5e08583968f0312a43c04f91811e2e1a78dc69d1ba52ef678d89c289933c341b184d309923e4237bc6570dee))) (q (q (ReplayFast.packedGroup 6 0x2c740358dd300f61d3c02987850f1a2b4402387990ec21fac6eb91ad1a8603941db83cd01f6376c34e8d6b094230dc22285fb04de343c6e385bb02a620dc29c87470cd903966e9854d094a19dc71b407b99ae2e1c58c8b1d03563f7c0d786a51a1e36e425084a50b6a0f8c0d383a9074e13ca029cdcd06f6374c2c68b87005615340c287850f161e343b487eb034212941db87df00f6002c05d892b01ca375c07d8ddb1ad639bc61b80531a8503ee33c8da481cb078c6dc407b9b9a374c2a68b870b1a06143c687eb034212941db87df0f161da43c2837b0056374c8d68d4313aa1fe43bc854d094a0edc13d80af01ca014e029875500f603ec52e41a18cee1a9434e8dd71bb60f046d2406b99ae2e1c58c8b1d08ba01ac6e68047034206ac7ef81af267e0f741e78d0f1b7245542da81a71d760e9e17291d28343011c2c68b870e9e1e343b0847b090a46b4529862880d7335c2c68b8716322c741de840918ee22ec3e181ab1fbe06bc40a8d0f1b7219ec2da8ddb034e1a6c89a81a505ae01ac9a68db482eb302c1d381751b9a06842ce86dd07b6374c3ff86c325d520ae12f825b186e343c0e38d068fff05d46e686dd1112375c1d383db1ba606842ce83b71816335c3ff8203141a083c9a28d431bb632e433f8c371032343c13c8d948fff05d46e686dd1112375c60583a707b6374c0d0804100e24bac2c38c0b0062257c3ff876d0f12385c0d88db91a1e017c6db47ff88f602d236ecc0b170e48fc0ba8dcd0dba06841218e508dbb302c5c381a1247e335c6058b870dba037c4f48dd28dbb335c5c3820f1a8632e435fc0d1186d06860ba8dcd074e0edc6058dd903420f7c1ed8041111242046e986bf25d6075c3c9402f812e181c6408629005e3a1a35fcdd71bb2374c3428c0b19ae08a42058d0f0d7e09643578a028d7f2c6458e80d5186e07347508a772362046c2df440b8362334c41592f8834337646058b87247e05d46e68c0b074e06845c383b700e215342058dd307b2375c2c0840f186e35ac6ed86790ba6350c9418d0f03861e4a2e9c22d229d103e0688c0a881749ac60541a1970e48fc66b8229170e0edc038854d24d6374c1ec8dd71fbe034461b8d6b1bb619e44924175874e302c20781a1007e102c6bb8b611bb246a41d3840f076e06842058c0b1aee2d846ec8ed707ce375c2c2845d00660dec038854d1f8a350c0ba80971d0614f40698c3705d6376c34082610c1216a46b98d970f3a202474087ff0ba60e2436e86bf21593f1601f92a09daf35dc60580e11ba52d861db90810b16421c11187c301c23a0c06988151ba6025c61b8fc51a85102e0d0840f08163764580c59f0d87090c5b0440b8342103c1d383b7181642042058dd307ce375c99590870f8620542c580710a9a3a0c85880951bb635ac61b440b8816080c10b8b611a86159476b80d5186d102e84387c3102a162c741867b012e02546ed8d43186e08b480f41a1881e302c1d383b700e2153466b8591160237640d08d7701c2374c1f38dd7177e06ec3c687eb01a60f966d38c371bb60bae34a90ec8343302c1d3840f1602376466b81a1041e45346a141a198160e9c2078b011bb2257c66b8591076e01c42a68e830816374c35183d307ce0f942508dd7229a350c7fc8ddb0b521b0c58c8b1d00b60bac0d581b11b72343c75081a105c616fa175c60916322c740c287850f1e1e6400281f51a1e09c40e68ea114ee371c17585be8d87376c304859102e2302c019837b186e116c77085350f3a059474087ff01f20e24361883a9ff335ac8468c371a1e06c42fd878503093a0e0198e83070d2c0666b8033076e420484382290f8a1dc405a8093012a2c0461b4fc587ce42f46eb90b11bb5103e6058b87081e48fa312cea1186d103e312840f1c433fe46dc440f8c4a2e1c6058033074e0edc6ec858b081e421c3e187c510161dc47108203042e350c7458d0f1f8a4c846eb81b70b5603442eb8c370cf2407c6ed53218d4a07641544fc587064c041f74e2180e2153406880b5186e037c04b8dd31a8635ac0318e8b045a376c6e38d0f04ee27b2312cb8718160e9c1db8cd70c4a376406f8dd313d2080c107880d1a8527a64af80710a9a27a46eb90770f0a1e640688c371ad632e46ed8d4300c618246e3827103e927a635180710a9a164c4f48d4301a2128461b844b1dbe3f12312ccd7170e103c11488bb1fbe06bc687840d81a23b7c61b43a7981610346bb8625074e373471080411e56034c8218c36874f18942068d7718164c841d351a9840646a2990c03f01a630dc02d808b2607076c6dc4e5f87760e1a1d3d303074e302c312840d1aee28344fb87850f161e643b780e11ba61a546ed80d3186e4c840588d731cbd4c8601992ff81a630dc05a80971cbf32dc6a149f799ae06145df81ab035a375c6dc8d0f0b262c542da85fd05ae1c246da43a79816189420692ff1ba64c0c1d38d7700e2153424e922109fb00fc02d90f303be022a1d3d30325fe302c206862500de01c466b82591bb2103c6bb822313ee13f433b8dd30b16153424e80d3113a10e461b87f1089643cc3e48ddb0b86181472f83c91936203c1d3828326754c0e97f8dd300e215342525057838e415a7e4c5af1f914bfe605840d25d703846bb4fc983be3f22964c0dd181548fe06e8d7694a7181c6a14625881a) (ReplayFast.packedGroup 6 0x2c744448dcd05ca376c349819b07aa0fa41fd81ab1de236e438283e487f7066c1db888905d63732172c03b16322c7417283b707aa0fa417581ab035a36e468792e507cb04e427942eb88f622ea172c03b04c206ac0d6808b00be343a130d0bb0f0a1e3c3cc80051dc2343c61b81d31eb9097e66b8d7700761884057854d08ba0b946eb81bb07ca469c05f8d431932024c04d8261186e376c12f869520a612945a983b705d50f962a682e51bae06ec22e8621015e080c11e8d4304c2376c34a90ed094a30dc1db83db04be0264175cdcd21761f7c45d87850a7627543cc87ef03ea1f3c305841684c30b946eb8587037609841db83db1b4e373440387872175098613082e51bae1a040dd849d264e10e46e68e35246a42ea172c69f1f1d023658c8b1d011a0924172804516162bb42cf81ab0386375c9a28ddb05d6374c33f8ddb1a1e011491380bf1a864c1404d8609186e10ec52a42eb84921a8c76380be85cb335c1728dd70b0e3f7c1758dd3170e02341248b19163a4b4496783e507de011c2ce88b720560eac7de43e5878615340cd9051117a1a5c6e68ddb0b52175c40387bf08f62002172c08d04922c6458e82e51ddd0bae66b808d008709242a686a309424104021860d268a166c399871f0cd9010e12482eb0b363774399853322fe026c05f804307a70b3c64042eb84922c6458e864b05cb054c74d408d9ec602320d0c69520a502365c38d77011a03920c8c2dd1b8d02365c38d7719ae15340468dd703220edc0d08ce720ed06862c381b90f1a1fac06b83e48323335c2c38b871aee06e425286951bb641446e692d51b4e201c3c381850293035c1018c99253a30da046ccd71aee164c34f808d0406442a046cad11b9a16442a6869f094a0edc22e81b90c4202bc67887df11761e1429d89d50f321fbc06b87cf186e105c17583fb1bb635cc0ff8d4280a705d40388053011a477c01d8dd916322c7466b81a1035606446eb81b11b72343c09c8fd900be04fc0a491e505ae4b5a0c8c54d19ae06446e981ab007646b46a182110b1a181c4448dcd0072102417283b719b60e1a172c8891b9a102401d91ad1a86181c0cd8f5d0cee1a6c61b86291562376a0c8c1ab00762c6458e81911bae06c46dc8d0f02723f6402f8149011647941e981d185ca13ca0d0cdd9007646b46a182110b1a153427e8dd303a2375c34281a1076e4c1c4f086a7211a343c66988070ffa38da0d0cdd71ba6376401d91ad1a86181c849819b05421a9c7ae908d034230da0e8c1e513c219dc0e844fd807646b46a182110b1a181c0c88dd709fa0edc1ed8dcd1ff206146ed878d0fd603ea27ec1911bae00ec8d68d43094a1a746ed85a909fa3d740458c3700be277468744fd807646b46a181cd0542343c05f89dd14b506463528f8e811b05d402980711aee02340c892b31bae06d46878db900be35b21e7c387006e32020c8cdd91aee15340c88dd30d1200ec9138d432206181c1e783b709fa375c3578581074e27840e38d0e89fb374c6bb8dd91112077c6e689e108121aac41589c6879f15340c88dd303361abc88881df0902276a0c8cd77007637646338dcd0b16489c6a1910303220edc1f383cf1bae30dc34388ab1a561e7468788090bae169c72641918076489c6a18d771bb2129424e843909fa30dc0c888ab1bae1aa43ce86630eb6393450f41918cee077c88d83dd0d3208dc02f8ddb260a291a046cd7700a605d458c8b1d19ae06440d581bb035a36e46eb8d0f00be2c5497282d705c6313401d808d027e4b5a1eec03b223d06466ec8d7719ae014c0ba807103220f746bb8dd30abf47841f1c0db186d0f761db821d0b1a0f6c1f38dcd1bae0614343878d0ec21fac2eb855f0c4d06466ec8d7719ae08740c88dd30d120744357819b88f6066a0e8c58d111237340c28409034f205c3c641919bb235dc66b821d00761534252849d087206440d38c3703a2469c80b8d43263e15e412f8dcd13de27ac1c289ec83a31534252849d1bb200ec6bb8cd708720644354865f212d064633b821d11121a646e68ddb030a18143c287e92552343c02f92ee80a705d40298045032209040e8826f835639e20e8cb871bb22bb46eb8241008a46b405f8d430136181c61b81d104de343c1358d2d105e3732137c241008a02fc00981c3031e158c0d241d19256070c0d0d00b1a1d06460ba8053008a2e1c0388d77034206ac0df81911bad06860d082031956440a0d0cd77170e15340d080e51aee2e1c13783b703a20f3e6ec8dd70b0235dc3438045013602fc11b8d430c0e0e9c68780cf1bb61aa46d385a904c21284402843926750e9e12d85ab0bae1fac971426f9aee09bc5c341a7a1ea12920d0cd77170e37640728d77170e07442a68b8715a237342c58c071bb60684302867d0eae06ca0d0cd0f0b6a07247504053970e37640ba807119ae16340298d77037208743a7878d0fd606841db80d7186e069c6eb86871b4e334c6ed8d0f019e03920d3c0e501ae30dc2a68c071bb619f410e81b91ce906865c3807102ea014c2a681a1034e35dc137c4a5093a43cc0e8c0d7186d069e66b8dd9034235dc10e81b90e9e1e143c780710a9a129434c8ddb0366343c06b8c37123a07446dc41a19aee03960718dd280a7376466b80530422350c03dc09f00d7080c0fc405399ae16345c3854d1632)) (q (ReplayFast.packedGroup 6 0x3b82015c09f000208c40fc40019aee010c6e9808d1bae01c402980510056000c0728d770d16101c2168b0b1b9a06ac0e385850776343c13985ab1a86175c4158805100e1e3c3df819700020e1a046c1a700e301446ea8cd71aee02346eb81bb0086374c0288003080e01c2046ccd700a237546bb80030056014402980431ba605cc6a180e51aee023468781ad085a37340c287850bf605d20b9c0431ba601446bb81ff01c902362d788c880a7014401580530406484c6ea40538086374c6bb8ddb0d060144015800300a6069c6eb808d1a861824072842d161637340d581c7077616141d38d0e811b014c0288fc50055014e0218dd300a235dc001840719ae014c6eb81bb00e30384605842d00b33cec6e6405399ae010c6e98d7707c6010c6e98d771bb601440158003080e014c68781ad01c2302c21681ff1b9a350c45d83b704c1014e02c802a80870144001842b181635dc91080510086080c001842b00a635da021c05100e200ac001842b1816109c6e680331aee101c0468ddb0086375c0b98d43012e02d43b6875b20ae343c13281b39ee230da0b9c02b011a376c02880030856302c14e8d76811b0144038859f005600fc001842b1816109c6e680331aee101c0468d4304724c0c0c7408d812e3a4c05a407180a2000c2158a0d19ae302c2138dcd006600ac6bb8407011a375c0388bbe811b0144001842b141a302c2138dcd006600ac6bb840707ce27dc038c78b0ede4bfa02cc1d3123901466bb80511ba603940288dd31bb2096c6eb85811aee1a1c038802b0006101c02c90571a1e06d42d582e501b606cc61b8d43046e407a02cc1731bb2376c302805104b6374c6bb8dd70d0e00ac0388003080e0234858880f0fd2016468781b5255211ac812405980b6376c01f8407038e022c8d883b704be1e4c6e640519bb2096c6eb85811aee1a1c038802b0006101c02c8c0b044601446ed90571a1e06d42d581b31a860a7685e922080a33764001802b00e2096c02c8c0b053a35dc1118dd70d0e101c30285a92162203c3c787990fd20bac68781b504ce099400292a9032e30dc6a1843900a24212175c03f00be071c045429d805635dc5b08fcc80b337646eb84070852016414e82e584063b64881429d8b0235dc343840720ae343c0da85ab0366350c139c2371db101666e68dd91bae35dc58b8b1b1bb609cc687805902e7080c5bb405984ce06d40b985a90c0a0dec2c08687204a42c41df83b9101e204c3b0878f0fd2158440487a31b52065c32c86df0e36175414e834300b213548094273807e376402f81c70116021c1db933304bf160485888131b723a0409f83ce84b701c40d3d2b30055010e1f3804280e335dc0388dd3034e03920d9c60704b6426c97141a79aee01c46e9855f005505d68f08c3681cb0384605408d87c6374a038cdd91aee335c10e8003080e01c460582590062023468780e51bae1a1c0dd8bbf19361e2c30286070ede376c6a180b5012639ba046c0311aee08742c6802b0006101c0d688af0f0a1e343cc876118a20232072cad50055023606992e71cae350a038cdd91aee335c10e858d0056000c20384291b9a00e40388dd70d0e06ec0d388ae80e3335c01c8dd91aee08742c680711a1e06b4457878d0ec24b9c6ed80e5011a350a072c09f0ce501c602f81d307b900ae0158b871aee01c407241499c8619ba038c00308564b22015cb871aee4b246ec802b1aee01c410191031db2376c7288dcd0b162e1c0018407265e375c0df80cfa5aa200492f80fa80e32e1c6bb80e51bb200ac5c38d770006101c2148dcd0b1601c46eb8687037e4b542ae880080e335dc6ec80711bb605e42cc86990b5e107c2148b19163a035c61b844b0252498429c8f3507e90236303858b0f1a1d843154071885237342c5840725ce203c409878f0f323a040d988011a1e375c2da81c9164208dc6a188ab0c4900ae5c38d77000600ac9648d7719ae06e4203842b085a374c6e683bd029222ea015cb871aee4b2400184071aee376466b858d043a2e1c01581b9115e1e343b092e71bb601c46e986890c52181c6a180bd1db101c600184071aee376466b858d043a2e1c01581b9115e1e343b092e71bb61e143cc8071011a30dc4558ed91a85023666b8d77043a407c0678d431a1e096c4a04071817a000a029d29d17a5010e34c8fc8800701c40ba8053011a000c0218cd703ae2c2a021cb1d1632000c124808d007602fc12f8dd70142026c0a791ad1a86010c6e982730d2e066c820900f268109ce2c38dd3186e376c33f843b0c1209cc71a881b10120b940d592a5225d0b962d48a550bae343c1db81cd1891097e35085931d8d010e0218003811a000c126911b1bae2c2c0e38d0f0356167c6bb803b0a9a2c6458e9227017e350c04d8ec704b630dc33b82650f2a1eb412f80db1ba5097e88d8dd70b3e319c0d08dcd1bb6161471a8d2b0872289a001c08d04be374c6bb803b000602fc04d83e28007023412f8dd319ae35dc101823d016e350c1728dd70d1606ec001860d07aa0edc1758dcd06fa0e8c2ce83fb1a1e05ec02f85bb24961b2c2bf43fb8376096c1f2c5870b56334c40288070f1e1e1c0cb80011c2d0f5601d90b90335000e6eb85871aee06ec6e98ddb0d5a066c1db8da7100a201c3cc87871ae6000c70b42e5847a350c101803b1632) (ReplayFast.packedGroup 6 0xac6058581080e015c5c3908d03ae00fc68785ab011a374c21b86850b4a39dc97a82031a86181c4ee8629186e204c02d880901160edc2eb408da11a343c0eb869d1ee230dc02c8d430c0e085c4ee4059845a0aa202bc003000200a46ec803d1bae00ac6059121007a375c0018001005237640158c0b0d7e3dc40144051807a375c014800119ae01447ef81b125d9014600180010052376401e8dd70056302c0188229080e4be43c5876f016a025461b8f711ba6037c5c3805b20620402015c05119ae09040158cf5170d00ae0288cd70482101c02b8d0f005601646e9402b8056350c20384291b9a2f1c13581b280b34a3440387bf100239446e640578386341c61b80d91e360aa2028c02b1a86181c203821100a22e1c8468d0f0362423468785ab0056350c10886070b02277461b805b1e0e112c6e986850c52204c3c488af006a320497d8db880a3160420390770f161e343e18761100218a46e686850852374a01ec00100521a6c6dc81e306ee0ab2015c619008500a60008003080e376c014802b16022e1c01e8dd700a2343c0db80571816034461b8cb9260a2f1c6e684272241015e2d48b87080e10ac2168dd31b9a4b5433f85851a522002028c001005200ac5808b870486070c5858c0b01be02346e9403d800200a48ff802b8052376c000800319ae01640288dd70056343c01e8c371972350c1078c0b085610b40298dd31b9a1f0c33f83bb1016334a01eccd700a2375c0158d0f036205c40148ddb0002000c20380571b3e1e443df80531816257c018928501aa374c2138dcd06f6234c3ac84b101d603f401e8c8080a7161c203842b085a374c6e680391cbd00ae6ed80511bae16a466b858700b200a40008003080e00ac6a1820f181610ac2168dd31b9a19fc01c83bb070e1ef43e187e91016443c2eb8c3700a63f7a015ccd7005600a40008cb9186e07fc6059285039a0394046c6a30551014602c8cd7005600a46ed80010006101c350808d1a1e01446a19305041e302c215842d1ba637340498b8702e7079415440938b2200e40d78055077a4af46cd408d8b261a8458c8b1d1dbe073c2da8c371032350c1078c0b0856374c06c8b8709de2c547ec811b0bf1016666b80290006101c0468dd70b0e024c6a181731a1e06c402c8c0b00e2396c6464059880e10ac21680591ba505ce0148173170e376c30480010006101c0e68db902ea302c4af80710ed61e6477081f5186e09c40c88a7682eb017c01d8db682e7000c20390770f161dbc3e18071100205ca049ccd7011a00ac049802882e737342168c0a8127335c6eb85870002000c20381ff025e302c009800b012600c405a876d0f12385c7ef81019b6e36e2046ccd7005600a400080030d42014404681ab055102366a18ddb125607940e78b871a1e4c1481990dd18161e442168787030a3732028c00100521a8466b802b00a207940468db881cb03546e9408d86ee0aba028c029000232e461b8b87081e00040148cb9186e000c21580d91ba500ae0148ddb0002000c2038203049208cc3218c0b1a86257c30480710eda1dac3c4879903ea3b849828271186e371c76f8dd70b0e32340d58ec51b7100a60008dd90052080c01580511a8608448cc4051840633d41018dd919ae08a4537402b8052080c6ed8dd90002000c2038b8700a202346a18217181601145768dd70b0219e4072826f005503965768dd71cee10a40e18dd31a1e033e1e19282811b2e1c89b8c0b0d7e174c000405199ae376401482111a8608a403d8c0a80572e1c0678dcc8053376c6ec86050002000c203802b1bae16a433c90b1101e204c3cc87e91d0201440148b87011a343c0728d43260a3b8483a865b186e025c21c805b1e0e302a072c1d725ea08b42d185a51bba3734757924d1901023601f81d716322c74745805f1a863b8461b8ea12362022c579811b0a3216fa014c0511bb6000c20390b1102a1dbc4098e81101e1e3c00088011b9a00a468781b70aae367c98285d3186d00a60008003080e070c7458e771a8609046058097005202d2028cddb0006101c85888150ede204c3c4880f0f321e3c0008cd720ee2e1c0288d431dc230dc0388c0b00a6343c0d8800480e300c47604053839a016c783925d1eb9014600184072162204c3c48cd720ee2e1c40a876f1012203c3c7867902fa014468781b119a64be44578d9f030a0edc6058035186e373404f8c8100b60df4080904480a3335c83b8b870002000c20381cd1dea2bcc0218c0b006202d404a8db9186e0b5c97d92d6808708c484c402b9bb200ac962800115da302c6ed8003080e00a402981d9045a3a32015cdd91bb60004001840719ae00ac5c38043181600c402880539a86025c05a876b0f323b8488b8c371dbe4c12028ccd7000600046ed8dd900562e1c0218c0b03ca32dc61b80d51ba61a941f391d7011e36e4384813f07a63772021c1e519ae1634302840716322c740218d4300a230dc77087a11b721d84386867b0c52374c33b83e707ba475c04787051c5501462c6805b1eba0f741db83e11ba6373433d80390f820e1a021c231226d00ae66b858d1bb600ac60580510086343a028c001035e33c43c2878f21ba367c13b8c3700c6371a021c40d000100ae2c68ddb0002000c0158d430086343c9828055035e16b476781968087101c76f8c371cda))))) (q (q (q (ReplayFast.packedGroup 6 0xcdc140828f134202cc4e0833f06be1ebc3da87750256265403b920282573d848fc83cf137903a6282807708ee3fa204ac327012a0cdc14084ef11f5025619b8281051e141c01b8547064e0da43d887cf012a40a42848c6308ba05840aa815f2412452c35e872b070643c40a289a31ce602cc5ef8bc90422105204ac03709aa0e9c4d1403782d20cd404a803711d5025601b8327012a19dc14d845101d204ac37583370502114406583511c9630b4473412b853623ec1e288f081d30254720803708a2246c33b88ed0c021a3a04ac095006e23dc19b8281051e1c7c2288e41064e3d140aa84dd09b23c8c1fb833906ca1ebc3ea88ed11e2392c9874095806e0c9c19b8281012a3d4c47b4095851e23e417188fa806f00dc1df8e41012a401c244815f066e130c0748945052619dc1fa8a3281d325fc2398958812b151c04a83fd222a135c0b081551dca3f8a04ac3bf006e025403b848301d21c7c21b89871302172c07f86c702561bea074c98712fe148c4c440959c8225ea01bc387077e10ec0af900708ba101c193833709860a0403b8505053645b421c87b30f6a134408881130f921dfc80d8775079204941bd8037235e03a42e480ff012a0e2c439890488770e1c0af83bf053619dc72083370986263c1fac0ff07e90e1e1c383bf064e102422889ab08e6259a21cc0770a0a3edc908440980ee141421c438788120efc720832724221ecc3fd877f0e3e10dc4ca8387131d10de2a390290a1205540af814508361302204ce41064e28421dfc409077e2612218ca8f22e610c21dfc409077e39044c9833705020a3c38f8327089625d48fd89651a0a19340f8844315c226a40aa8f788813057c24b9029077e47f4720840912fe25ec4c0846b087510261df8f53092e47f40b08e411e8a13748148327081201dc19b8f870c7e0a0406584371ca241ac2a79031168a03545a54409931e265407f86c70eca0ce479143bf877e3d4c4df83bf1ea6390496f8985064e1c744c9807708110efe1df89bf077e0c9c19b8985050226f4277c28f05c50efe1ab83be89ab0c9c7b944cfa2a20f8a1dfc1611c820efc26784d51475133e0b084971c820c9c19b863f0502498c21b8e511422153c23589ac877f058426783bf09ab0cdc24b82810c7e498c21b897f1ca211ac2a743bf82c20cdc24b82810c7e0cfc1df44cf9c820c9c508897a88e70a2432a844288a3445426d8a8f091240a41fe8e4122e60584218444b822a0cec67b443b81fe321221cc4832422132c2e584cf0f65105e061851c80bb142472e805d01110c9638e8324877f10cc21b8e73077d103e5558afd05862b0202ec05d00c23952206c4511e4910267da83630f9a3c321fdc2ab23990fd61558c6487d31c7437b43e781fe2ed21f1c98907bb0d244b543d5867a25a21e9c179089d0f3e19f869113550efe7288bc285c30b8481143b98a0e46321d3d0af13690e1e36380ff20690bae7d084d31f150b8e19f82e285cb0d2c4ac42e39ede4522132d1491ed63892070c0db01c22cda06fc0df1741065e51c8477148505c60b88ba701be30ea0b8c0d901a2305a080c10104c9017e88685bd00be2b2457982fd032e05c216cc0b71c92057485a41d185c6074214ec42b094900b60168dae84ef119423d8a4484e728542398a1884e3229452f8a6508be29b2137c14d0a7103ce07982b484cb373c5c083c11b9109864fe82d884bf00fc753425b802640fa118c00d056907d6126809b2079073e5d78c01096630220e6c4e50295071e0078021021d00be01785c0836b166c66a41b38c8e438a0d3c2291815065e7d388c5035105d61088174832334f48958c02830b0edc25241758bf61e143a74173807e46920b8c7150a2e023a0a4c483117904e666181af1a1104060808dcb07862dfa080c3bb077a2e0a07ecdd11a7a084466740eb81563642072c0e50506286a072c9cd13b1033610181fa816b367466782c318f9024e28b8093009a145c969803f012746947c2408da47a000a038c5af0b3217f202cc9d70c32472c33a405782ba4742029c4f920f100ce39c91e900650146022804d086900f6374830c8073138c297874a80671ce492491bc8063022c047851b1c5500be26d870e800b1e64002402b876e127a014c3b7073d000e0a98538800300040158e210052000401586970006101c58c8b1d19ae00c40d58db900662e1c8468d0f0362375c2c984ef1d723bc41db83e907c21c146e684f3005e00e42c883871a861f143b8803d1816083c038403d807604e2019ccd70c1a1a5c03781af1fbe3bec68785af1dbe0522018ccd7005600a40008003080e00cc5c3802f1a8600f46058031041e01c43b687891c2e06142c38dcd1bae07941f08eb8807b42346878cd70492478461b803d1bae16ac02992bb019900f634b8172806700a4000802b0066374c01e80df181500f634b824922ca0aaa019ccd70056000c2038427085637346058591005e350c10780711cb633c2017c02b229a0002015c0290002000c2038dd9007a375c2c0802b1816014404681ab00ae2e1c0198dd3086e1a142d28e7725ea4764101802f1a8500ce014800100ae2e1c8468d0f00a202340d580031bb200f46eb802b1816101c34e8f7100b230dc6a1809504d6085c88b879f0ede39ec0198fcd257102360288003000200a46ec803d1bae) (q (ReplayFast.packedGroup 6 0x134c8cf452388f6148a118c23118f518968d189728c4740741008c9d1115118e2ee8e2d0d521e9c23145978a16165a305c8d51b55181e27f85cd1f56499a300cfa90f762102228c04b08a10a0e1418299144917ee1d583af093d17e639c91a504b1175628891548ba735fc5c680dd182117265cf8b9109662d3a2e0c42719a1129e27d84a68b5b02f42638ea90092093a2c8c53d08f6386a2c5cc9f1345157e90787f08abb28bc47a897312c626ec4db8115069a3b5442087fb0f4e3df47f744fd89fa23ea291c485133d147647388fb113623da220c967138211044d544fd91ee23a476a88e689ef0a6427b44f98616179203cc07911191106061844087f7146c32e86e5256e3d941fd870e81cf0a2406180e689ef0a244e244ef9ec647a439c44dd8dce3faa26acc9919562832268c5171e9912d603a8299211d110623786570881125e81b873888e7198c32f8d9288c721043a244519d224afa225c63d212d110e1418d6e88770ddc6bb443988c63d62067c67f019d0f960d883e487c7249c1f14271a39e39a20bac1af02e90986130827084df12bc13740fb8b0203ea1ccc6d3073110de01b8e52882f00dc5354409885a41421ffc0371fb90fee2ec8f0087ef34cc26143f5a55a28b21f3c0371e410f8e1cb83fe87a700dc8cd43c9895e413a1e2c6e71f290efe2898fc287330e64262429389ea0a4a1dcc7e31f510e9e1a4897286bf11bc51e433da23a460c85542eb979a2fb48bd42e5867e0b92114cbdf0452329a149c53b249d07ee290851f20c9068619d83628257120423d8a30812b08246ac405397fe35bc1118dc2806f0cd40b480950a8e1c7c19b82810342014c19b8281012a05a401b8547025607ec28986e502aa057c0b082ab12fa0bac149891485d70a040fd871f20be144c3728fc320a625f405989851302188c1f341fb82d223ac4be80b3130a261c4c0847d0c46141c07f86c70fa612d41fc92f68257014c19b8281012a00dc0b491fd1ec204a409581fb121e245c4868911122602cc27c8477070a0baa0fdc97d016625f44bf897b130e260456984650a0a0baa029c3370502025438f81690a8e014c0d0d0290a123f54631815502c21cbc36781451ce6113c0d091fb0d3a0aaa0d0c3111991014e0fd8337012a1c7c0b4803700a60cf428986e5200e417c7e18161034223bc14083fb11ed0cf619b8281006e05a40b088ef016623e447988f70d8e188c611872f183d014e0fd83370502025401b816923fa3d84094812b11de02cc02942eb8d8e41e2029c8f911e223cc3c092f10d8e014a095d00702c204aa0fdc3370502025438f8037064e0d7c17585130dca401c82f8fc302aa05840d08e990e621b24095849f0cce38240fd82ab07a504ae82f828120c61a740bc812a85d70a3c19e82eb077e0ee44d98409131d0cf614791fd074e0ee4510833d131d0ee678289951f3e0ee408a87e512da1ee49518f74874f1c7c4cc898b089625bc8fd895d0c9a110a1afc337012a1c7c01b83270a223d848fc855b02be11741e286e520be3f0c82987310d7a0f24375833905020a3c1af87b10f6a39143ba83a72182463a1e7c0c312c10f26140828f1336266407f80cb12ba0aac0618c24878b0cdc1408327006e0a3c7b082eb016605840af83c50c46307c7318bf0878b26c407f82ab17590bae4cd84fb13421b1c07f82ea877f264c78289b086d3078438a433d80ee47f44d2836912c20cf420b43699e0a0a144b042e38ac6436a095c6951a0a113a04ac16b012a04ac0b4833702aa057c0b0828109860da41e28919149602cc07f82e306aa0f8c5d842e3850202cc04a84c3149624641e48a5105c64a2c04783be878b02540af84c3066e0a040b08169016626d41e2915106aa2ec407f88fa878b02540b4815f09860cdc14089b5016605840aa9007006e0f1404a86e9050202cc0b4845d0a2600dc2a383cf1252188c14982af21060c0448f92590e250f3e04a86e905020a3c0598513006e0f3c15790830602391c4cb871500ee0e148968b40879f02cc07f8bac878b1ba42898f612516391c4cb8901011e450c5a04369866e0a0404a816102be05540b4812b006e02cc1b483c50cee188c1e483dd06aa2ec4606872f21ce303c15b82c717e90f2614086770a2600dc2a386e905560a4e1498677016647345418e9b25e50f1605984c3078a0f741aa8bb1130203fc47543c58166130c28986e905c6391c1e28a37149224541c280ff17650f16945808f130223ac1dfc0ff13a22ce21b4c337050204ac059815f02c205a41df915106d10efe140828f0166025428980370dd20efc33b862317e2307c157872f24a50efe14080b30986401c1df83c513624a2c47f43c58a261ba4723828f01660f1447b8f0513250f16374845d0a261244945808f078a23b427b838517d22d0435280790e1e4d6c47e43c581fe24cc59c43bf85020a3c05984c31ec2420c1578bad136203fc47b43a7816649c21c5c5050f060f1a1c3d28116890da61aa8c1086cb06c45b1412b806e04ac0b488ee8257025401b832702be130c4cd89a312fa4ba407f871d0991025619a8169012a261c04a812b11d50b8e7b08984825702542a3812b066e251405982e3141605840aa815f17924824397872b183e05141088e7317bd0b8e8578980825700dc4be4095812a23e404a8037064e) (ReplayFast.packedGroup 6 0x3d1c0e0864126c23d6c98e901d0e4605f4100801f1b250706003833301260de40898f470d923d5c1a7929102ce2d0c14183390666024c0e08346850705748698fe7238203140398391060e0d2404741c182260d3c5a180071e8e1b247ab816b0666024c0bf80f11cca01cc26383070221044e0b3800702d60ccc0498359216e43fc90d89f5224e1b2436792c30226070428b811083831b9438f90611a163c0c7174113801e00840bc810f23c5044625281491b7d03062978529217e3ef2058c6cd0e463ef48ba83070d52198c24e400782d6001a039cfbd21a1001e00389b9000e03041a780b10546059c47c896700e62702058c00702ce03041a7833311f2259c4e088831102306c4de8641263a1ce429987230e42496c84b89a10b4614f42bf84410cc60ebc22d86a90892177483d4073983626f2003c00703820a7c0b380c1069e0ccc0498c5d00e6190498e87390e321af44dd88f52026141c42087fb211101ce4b18fe5136d001e27f816703820a7c060834f0666024c003864123164c7439c83390e321c8c22586bd24b6425c0bc80730db220a480986f9108a170c7968d450d5d01ce35e84ff11f6221c4d18fbd0a7a11ec4e1819d0bba42b43f881ef09a61dfc14a400789fe059c0e0829f01820d3c199809306b60a0c19c8073000e20a43148649092d01ce060834f03820a7c04989691fca1042003c6d909fe499c3f687f11e261fec3bf851d1426132c84486ff0d7a1b1436085c51836216c42b896112b61c747428f310e7a03e40ae895d0c9e1a04872812517c6200c088811300e602c4003428383820a7c199809306f107060e0833301260dbc1b88d6f0506190498e87390e46407484b8bc109de05cc1c3436f838203041a7809318ba36ea141c28313950706060834f0666024c0e0837106de10ec2218641263a1ce4391862288872594221893c86df25a4221893e838303041a780932316070421d836f12c910ee27f926708761fb468890148383059c060834f11f610444b481c1127d10fe28787931ff6469499c42899ff63f4412c40c182d603044bb80c102ce23a44b9828912f2255c21f8c1b12e90a264b9886110ca0ccc1ad90ff2436449c4ab85230c52188423140c182d6129c25a843f018226f44dc89c112ce140426640c1894e10fc0b38333051203042ae919c8513129c25a86db087e0d6c79c82890c52264c1778f5f13610a2625384b5087e0a2479c850724ce13343f8895b0ff61dfc7f78cc70d7a03e407f8e8512c10a2619989690822141c0498abf24ce0a2449f87f1053e1fec3bf8d691a8e331a266cf1524cd12d6253816711f223d427f843f11ee490427e44a782d605bc1b890ff0e76059c199921b13ea449c35e8621094e12d44de89b9110622044b385010a46499c0d9828923ee1fca25ac09308223fbc6b7883305123cb44b189c312b9129e310921b11ce212447a892311f2211c47b8463851244640d9443f81260d648c5443b8db2181a0e0ce1f0fe620843f88797090a3ac425a8279038110461ad862921fe26fa0cdc48725b105260cd814914be11dc532411f8176047a1d3c47b25b90e7e72284a6872348b41c3c38701ae03745d4436f869636ea1a6d2db04010b06160809110450d262f09288868f46748dc8c7886630dfc1be83ea810302048d540f7820603da09cc13916f50c7628b84dc860f1b9c28b8ba485fb2bc4577922e818326ec1a6896281270cc40b380c10546190498e89cf0e721c8c92d831d05fa0c1c0b587090e161c0c80e86af0d52342c0be84731dfe425c049849c863b0cc4060931d0c821ce492d87190546486c0b38391060a0be40b586d3063a26ec4dc88f510f221ec4b986d9074e118c7de431d8d7a0c741a389c1134225dc70e86e10692190a1a3c5010d7a1c641b78979134638743f687a512d20d1c85943918662030498e86410e721c8c151862286df1b6437e87e1106619347968d450d550c7647c919111dd0c6629e853b133503060b3833106de030417e830702d60e4418c84b10a1a1b3c45184c31a4a4d7c39c8b5300960e7c14c8879108e213c4368c9f10c10c6618c89bb11ea24ec4b989af074e01d4370902f10590c6618c831d082224bc4b7897100ea14f421cc0ff1d69104628083b90c0214ec49c431d91de1fd447988e90a7a13d4370843e863325e447d858b127d0a6631b8e2f1e6e4a5a060c36f02ce030418282f9053205ac2a28319137623d48548972863313fc18c871d0db20c74854897510c625bc42f848524ce3bdc5a8853d0fda1fbc3f8896d0d7a1b043628d611e261f3c3bf8e850832171439e80f90706193c33c90e51d6a10444018113022201cc8c9431d91de14f418e431992f223ec4df8f391c3e165c4cb4299866202f432490ef237a1ce425e9048818305ac1b78167018226ec4dc89b711ea24ec2e68507197e258a060c36f0722059c19880c1127e24f44718c1b125903062a0835b0bf227044d089bd11f2270c38e84790a7a164414c8501096a1fb426684d3087603047898439107a0c6439e89ab240214922fcc5f90c5320744cf45f9890a173431488ef11f614f4984439182d60cc405e864906ee43bc7e985f90a660e4232acefd24cd190e7bf8e2c889715940c4844a863b13fc47d88ef11d2242c23d831c8c57140403a8fe11c3d18a670f86070fe2))) (q (q (ReplayFast.packedGroup 6 0x16e42df90bf2456040c17f843f014600dc78f872f0d5204fc6598d8d19fe36246c581b10cf2279c4f189df08ce128c6c2413f823612a428786f3021613cc2dc80a302060bec85f872f05fe1aa419b828c8217040c17f843f0146169c1688f670e5e042c09f85af16622be45678ad71666163433e8605043a099c0d686272042065209fcb3115f22b3c56b8b2d0b02087494c814314fd042e2dd85b50d522be40858ace8207028c08d850f0952040c2df85bb033a16d421f8b031ece1cbc35491c28207028c08d86f305ea0dac7ce80a30de6046c2b782f301e23a5c395850f098212a42b6804f245642fc07a925108460cdc2548bbb19420bac44740a38de615bc2b6804f0236143c25480a3177604fc0c082f3032e48ac85f84f3111e0ecc7f985730ae2143c25490df18e2102499c84c10e52040c7a54197823612a428781811e3e151c55d91391256223c2ee85e313f2128c59441818de616fc0ce8a79037d04fe0518bbb0de6046c28784a905f60bfc09f85bf0b6a0b7453a8ac305fa2c3458f81bb125504fe17f830301462eec2878181032e06e41308a7313ca04fc1f084c084c3028c5dd82ff037e06020dccbbb037206fe89c892a837329cc4f28da10c7e17fa0c0c2ff01462eec37985730ae2013c08d850f095242fc27983b3030206e444c892b0e7e04fc74441b98302028c18182ff0952143c08d922b217e1bcc27985b9177632ac3548c710b9e24ac6748d89035a344a0c0c04f0952143c08d922b0de613cc1d98f670ae615c43948181081202747bb84c08303013c05182ff0952143c08d90bf0de613cc1d98bbb0ae615c4744813f0e7e283449540a38302028c0cbc5290e69060602784a90a1e046c91586f309e60ecc055c5730ae204247958e49098d028e28784a902361bcc0278649014610fc12682ff033a02ac1798181245642fc92a9250830314ac74e81648147028c3248641009e046c28784a9030248ac7954181847a080c2d38acf15f22b8c75e8b330c12042c2da8ad7035a27747938aa282172ccc2739047165a06ec4e440a38c92093c05180ab8c92046c28784a91d2e4ce4228922b0a521cca051c04f0e52028c295810902c9028e28784a902363c7c05586f30ae615c491584f30a7249441d980a91eed013e08d850f0952042c1cb804f1fa23fec1a381b9032e028c78f81bf21d2156c0008261030106fe051811b0952143c19986f309e616e40cb811d02160e6417d82ff0372130c02791c7055a1904353418199ca0b2464240a3832e12a4287811b0016003c00883971fa23fec08583991d2e1b2c1a381b905820ccc004857f1f7a38bc29c82570c32060405184568303003c0858e970d9600440dc850f068e38bc144811b023a0bfc17d82ad0952143c004804f076a2344006810b1d2e06e400783990d9600442bf8ffb068e3f4471782571cfa186430181970302046c08e82fb05fe0ccc1cb82030986471c72e867707ce09cc0df89d284e709cc5c98e0319c239d47024273972e09cc6258ccf057e32ea139c58720ee1e343b086271b5a0af46e8419783720d1c0858e970d960e64008800f00e612a4287811b1fa23fec1a381b9009e0e5c0058272830312a4287811b001e004408e8fd11ff6042c1cc82fb05fe3a5c3658333068e06e441384c3009e471c72e83970016065c0c0807304e73c7c24f86410ada080412b418183022e5a0cbc3470236047417d810b0986013c1cb8011001e0d741398f43032d09ce1cb804f02d205220cbc19702d225ec13983a70ba2140c65f8a4c86bb12a4287811b001e00447fd810b07320d1c261804f023a0bfc19991c705f639741ae81bf0de23d0c91782ad0e7d0d760858e97001a39f2160c2c10afe38bc30e8256837f0ccc08d811d05fe0bec287804f072e12a40b4882706ae0bdc36b83a713764994194927483730d1c08583990986013c254811b0a1e047417f8333238e3a5c36582fb1ff639741cb91d51cca0dbc4a2892b05fe0bec7ef82a70e7e0b740dc81bf06ba2d3415f8b6c86bb0d740dd8b56837f3e6c1ae8b8a837306fc1bc81b918c20afc6b14379995e0d7466c41bf837e06f462182bf19510dbe1a3850f1fa2046c08e82ff05f63fec00582a721890d1e19b810b1d2e1cbc39580370732130c02784a90236143c08e82ff0666471c36582fb072e0044007800b02aa0514160857f0c2e100424e86a704c20abc1468d848667042c74b850f1ff6003473e8aae858315b478f840485472a5c567429f840e2eac2598bd6852b087c1098c5509663482141c2250426329a08ec50f0239070610b8d26823b042c9114033848600ca089d2c31e920ada058c6e72341024e05e864921de38e426390490e721c845a98eec80bf4d2421b400781620a8c1b8816f16860a7c0b3800702d60ccc04981130dd2324c0e086c90d9a0474039805f060e0a54252814914462e5a0e0c7111dce3d1c1ba84d0822702c41b8816f000e05ac199809302261b3c96186bd1b7646ec31290d501f220ec4da41138e72090c16040b1800e0ccc049837902261ba4948816702d6070426f8d7505061b2438383470c824c7492d86af0162008c61882bb23750d1e00381c10a2e0ccc049816b02220a5605e864921de3f4c2518eaa8507001c0e085170666024c0b587390c82192408841c1800e0ccc04983790226) (ReplayFast.packedGroup 6 0x22c09480110032021c044848d0bea0cc2123c1f9011605b2117c227196507f646c8db308b61a5434e8007006200442b48e95089d07e600380110046007c00c8335227607e40fe822f048b001c19a80311ec61352117c00700621ce48a38c7083fb001c0fc92d103fa10ac46c41fd83fa0cd4893815a83fb0df4094800703f24b4471f82a883f30cd41be88a3000e00c404580110af6008c00f856918620aec74a90c506ee479a0adc2a51685022e0b3808b0252152456d83810aee0dfc00f85710032217406288d904020d4422d86eb10d219b434e869502b606a413e81e9866e00c20dfc577003e07f409341ad8a363b8c68141a98eee095401840f781ee440c69382151b15066e18c855482b715c400c81a910ba15dc00f820117aa347c67c826b185d022e045815b032f04a44638b4282b7056c04588d90252006400f80c51c860dfc81c851b222a0a7405e91bf0555056e04588d90252006400f80c51c860dfc81c851b222a0a741c0845b06fe04a481c8549002212ac00f85710ad202f40fc80311d2a31c40ad871f1ffd022e008801f017e001c90c8197011623620cbc129003e004405f8b43000e15ec2a48adb00460ae42b880190352217418585f1054207a40f7824b10d204ec1428bda811704a428d837d003e00445a18a070ae200642a48adb0352008c92180190022022c094838106fe007c062845b0d3a1a6439f8850832b10ac2ad412784ae4424018c031035a065c09381950672309a0cac031024e06fc0cd8195251e253427a853b064e493c1178ad913e108be0cb9204837f00c40cd8127251e25341938195045e3c72093c12700620c9c0df422f8676250a093cfb112a6066c0188327032e065427f8e311e3a1ecc3db894d0ff63cb47b386bd0dfa255436b854b024d066e0188327048a25140cd822f037f06544a981a11285066e0ca88e50a02091c71185530972253429e845d0336152c378889d037d066e0ca88e50a02154c29e8e23129a12e40cb8a0524ce066a123c245128a00c419381970ff21ee41b18fad048a251401883270ff21ee49aa8362834313fc0a0c33b03420ac43d787b70f563cb40a08552848b0cd4018422f806206b411788e5032e3eb40188327032e065478c8f1d177a12044a68a0525262802117c031064e06542a5871f0dca1bac82f83391e3a253425486cf0986228c28685950e6204340ac870f1dca108482985ef20e5060619d8f28824f09140ca4031848e00c4117854b032a254c09389430de20d3c4a2832903021edc79682459c46270c44e86e3129a11740df4181a20e2502093c1950062254c27f885510a608bc36d8f5f129a3d9c7a186bd12a219548cb4031824e239413082451286146c11786e50a96065419d82b106523adc78e8bbd12a225344a4929f0952318c7b39239072e00c40c08db884c325140b38247824e2392122c22f00020d3c1948944837f214c42a8949201a251a093c127037e25141a7822f832e25520dfcfb1037e0ca40ca8501032e27cc9029315249e1edc29e853b1e5a28144a684b91c3e066e44e846f141e28040cd8a08837f3ec442a81bf0ff21ee471841bf832a388c70f894d12a2214c7a141bb8d9e3f72093c1950a9a049c0dcc12302d906be08a8fec824f048c1ad8127035e065c0ca89551286254c08a86e51996251c418892b0b2218ac4a48f1112a106be0ca89431e72251c28582ef1ea243dc4a44197832e25340ca81af11ca14040dc8953037e251c0dd86bd211220cc79689c31c3e1b8c4a4895108de0e3471f894a8377065c4a68195035e23940dc8953037e251c2858c63037615340b683351d0a3cc407c89490a7a240c75a894300ea24ac17c8da2837f140403b8481113a1fc43fd87c90efe412c84441bb835e06542a6816d066a065c692894c835f065c4a6810902ce25140cb894d22f206ba0dcc197129a06542a6850d09864a3c3678c63020a057c0b69291056a36d20d7c4c312a506b619a8944833718fc0cd419f89fe32520cbc19509ea14ec2a987f90f72065c4a28941068a09fc1b3419789620d6c89241958502253a0c0c7092139041e38e8329020d0506290851f0645040e8508ec31d7503de881820704423562056c0bd24ed02ae7e580ab19d6085465340ab841a089c6ac40a382ce02ac1d584a90a1e046c91586f30ae615c42b7856d015a176c1f18f67014603c40a08f9d05e1028e05680ab0952143c08d922b0146485c07b8641054d03de29493170e6902b6254850f023602ac9158529014615b405680f70e66091c25f40f7815a02ac051872f0952143c08d922b0a5604240b2923904924102056c4a90a1e046c055922b0a52028c39a83370212485c15740ab8ade013c05680f702060aec00a80aa827f2e6c0d78d128207028c0b38103054d03de0b38103262e028a056c1670206028c28784a902363c7c37985730ae2013c09f8ea305ee149c295819f019603dc15380250302091411780ac8303040c051816702361bcc09f82f7054e067c02780aa827f059c08180a302361bcc2b985710ada158c1568357161e1aea081c0a302360bfc7e78371009e040c09f807d066e02aa09fc2ff02364c62081c0a305560bfc379811b033a3f3c2b881031d2e2c3c1ab410b959e2cb40de8a7e82071bcc2b780f105e5028e7b3811b0952143c379810b09e6)) (q (ReplayFast.packedGroup 6 0x3eca142c01126350a060088f9284ff0044656427d802245aa139c0110bd509b600885ec84d7004483f426780223ef2130c0111dfd09760088f6884af0044744425180223922125c0110c8908a60088e2e843300442bf4025802200920fec46124de084411441fb9b8233340de8b7c83f339bc09341e785ca26220e9cc23182612cc5db41c795c22bdc1048a94837f33bc1078c22836b35f44ff41a78b762ee20d0c5490942021c594415982b2335c5e4822b19d505660ac81a71bb105661138225183d04e66b28bf7041234ba094c74918b104865748a8681172b145638538810f022c043846508de2992045c47108fa1214530408794da11ec5314063806e1cca00fcd391b86085c5ff401d803e007443340218c8200c200ec021003a0484091808b003e05f40bc800f02f6005c1948063025205640d081b5006243341508313010e04e444a41b5a2da048400e812902b214043d787b70f563cb42a981fb1171068619b803102be45b43db8f2d138622744d190c711990566090801d00420ca40bc817b22f21c7419f8e7f09920d8c29087af0f563c4c19283230e8222d40f882c304da00c419b8c908253022c00f871f02fa2164123921b006204a40c74063803a0484091817902fe071c0318874804300740908123036a071c010406381fe31bc62782c5107500860bc817f25ae0c9c0be8875066e03fc583803118b60814627401d803e0084007801d02fe005c031884721d6454c19d815882eb486c01840639102022c0ba921b006215f40be856b108e068403186d51aba07c442c40638116486c018871f003e05e40bf8f6702124b5c0b0824700c5068635e86c7034105d609084ff108e221436c914910821fec3808175211106d60bc817f0d9e130c0af8db483433d9c43a4175907221d20acc2b106a236aa045c08b02b20cfc4424159832e0cdc018812982be0584031817d02f205fc0948cc080c705640be8179001e05ec0bf80170e5e2f0c65e926f089e018c1618db71852314c5a78c5b02ea32220acc17902fe478a0a0cc0524cd022e43e8121003e3d3c0458159065205ec0bf8f670d7a0504378811b05e63f6c17f8339052e213a0a0c12101160ca427f8021001e007400b814122a50566045887d0242056429d887482b3048419484ff10b20a1c647408b9102022c00f8159032f0ca4000418f83e20cac6a1415982fa0cdc018827d03f9022e3758339024222cc1948001066e00c41488293115a130c0ac808a824321e40908037224e1c7c0b4816f003e05fc4238329032e1b9480381bb23ba21d40e3887d01fe063c634829b0562317c43083010559065e0908169108e00dc1ff86bd02de2204194817d02f205fc96b832101f20ce43b2418f82f205fc8f341839c7200c20b7c01f10cd048600f812110cd056e3518126824304840ad816f110a060c0b48846830700dc13d817902fe048c7e0888125ae36d436781c682df221400f833f0696229a0adc01f1186237c0ad83451161056e00f88c311be048413d871d0652056c787836082b7007c461812104f6237c194871d06c21ebc789901311ba400442684c901f203fc26188d6825322a4438412182b6237c00f88c3025205e40bf816f0242058496b412182fa05e40bf8121066e45e401888dd1a82130c15888d711824004180884d112203fc145818282df057c0ae812082b700dc090815d006e05e40bf92d6825305e40bf8129066e04840ae91e6825305f40bc800f02fe00c410c840d2282058c3978c46824305f40bc91c121be00c205fc25118e200c200fc335017e05f40bc812106da007a090c007006205f40bc8c98817f001c018832d02fa05fc190408b8a961c7c25481bb0d9e40b49888e9b066e12fa011d0fd1cf201140d4401f800e00c46668db9041a34e200cc0110e7206d428985b080230044011801f0032022c0038335227602fc2b480110116001c74a8335006205bc1b884d4811721a4094812110f60df404591290d7a452c07c824b0022008c00f8019065245e43b2888706720cec7ba91528243092c09086bd09fe3f1c1be808b02421af4094824b02b621ac77c80f90a1615ec01182bb0af200441bf8019065206840c786e31c3e11741f68331010e079c3b281d30be60ce41768974831f092c094808b06fa1fc43fc87fb0efe1ee481a916d242203e40188ef9066e233c8f888ca82b7092c44e855f199504a6045837d0af22122090c08b06fa15e4424808b06fa131407c841910d6227403b8fb8811704a4045812109222362090c1f91685022e09081f90116220c4348877110e4c4c43d412183f20044011801f0032001c19a913b017f065c00380110aee007c2b480bf02b60484325415b800e00442b481a9037e056c0c741fd855646520fcc71f0252152425583810a7207e41be80110046007c00c81fd1c7e3f4c018913b055604a42a48381095605540018ca483fb092c33281fc8497022c44141fd83fa21ec0fc871f0022008c00f801910d221fc291829b03361fe43dc818122a647ec42e82470c9a4c547d1825c848f0ce43a686f117a907f6045926d07fd07e6045849a824304a41c0837f03f9022e04581f902da37ec0458849011604a41be80230032091c289824b240e2d0c3729161222a04841ff86eb0d7a0b7c83085c310d621bc1e5935e84ab0eec5c5424b8a26) (ReplayFast.packedGroup 6 0x476c9788dff092223c41f488e6802f04a47b0816900be00dc2a38077025a07cc12c805723b6005c1bc87350e660a3c35e805d16462e446c183e706662c0408840179ec200dc02f812900ee096402b812d03e605a429b87210272008400b832b170d005e010825b01120ccc097801700c23294143869701c104e639187210a6e14cc297803723b601dc0b485470e721af402e8b910112005400b806100b604e42ac8e4f0de608642d191c91cfa4b5a09ccdff08aa11ac23b899880bb459c36c826480af3d840b4805f006e12c42548d2500ae0bcc861801d053e1bcc2ee805d170e2e6c5a281390e5247ac5ce8edb04562e44150862d16e904e601b8b8700be151c1bc873507ce04e214fc28704ce1cd212cc129025a07cc0b4873b06b60c4426792c083e73d8402f851326c20bc44b78f0512e104b603b8505068604542fb812d051e1dec7a08378825305a47b08037065204a209ccb6b006e151c14f820d244a01145ad412994463e42076c89904b1038e57080e3040e085457a40e395d6082c58940df83520dbc86f406d80da009206ac331068e0ec202ac0df172e015406a405980b2029403580e30a660de2071c49100b202949a189d700b1035606a8b4680b312448fe855b0136136c331805881bf038c06f40898f8e194c04440e18bba411a04dd09f08b1025604d8065004901560709133172d014e1be800b064a01ac397840d012a2fc409c81c10e5e4cc42068bf11a9a0dec0bb839900a607740e2837d007e009c19b81291a462dcc67e8d8701da025c1e080550b561614253875d250e0acc2ab81f30fcd02562598223012912ce5ef820b183d014e206872f00a512ae5428ae71609073626b81cc81c344cc07044a7873206ac1be803f266210345f88b731b0233f46c380551fea16141e09286894b076c996445f88be37fa222c4452615126e1988432892f49240b9814a87ab152c30a905c865b19cc95542e5861a17c418840d581b6035459d40e381b20cb206fc74301c6037a0f3c1e705ca0f5223fcce9190e0b3c7084473994e316c1678d5c858b35f457f8acd058a2cd2237c54924650016002878488db133c1aa84699bf233741628daa88cf37e466e82cf1905118e6728e0b059e3212230c03708c226dc4c984671351118601b846308c211a44c8446388fe11b44c64461806e269a228c72f02c207f2224c30302361122225c72f03f9112628d83c582be052a196d1330e8603445f541399a3204e410b8be0864f2fe45db82c71845065e6328d67058e363a088cd4f1826083c66f40c182ce26140b48111018226fc7b989bc822303040888329148220745274111864e0cb404940c1936e146c00e8111032e440408d83031f4e1b2436680c10892106419683c488933e9c181811b2202146c0f4872f02c2057c0a592b324ae0cf21e2cb19163a1cd41e2824a832f25d44c2928f06520cec0cb8f1d14e1065e4c2810712e904464c289b7032e112400e851b2202046c1818fa70d9a030439a81e902c2057c0a592b3022212dc19e4197936e26140cb9101089325d4083897514ce0ca419d8bbc832f1cbc0cb89848123024474e91008407080c84c411f8406047a0fcc20303f1008e10180228887080c8f64031a3ea00c2008c011006111063118030856b0ad40184033806600c2049c093006110ee5158030886f16b4018442b8b8200c2003c0070061108e10184d485570aac01844219f1a00c214ec29d00610f4e1e98030836706cc0184419a1de00c220bc2031a3510461018caa881b080c8a341938406064a204c20323110fde1018ca087eb080c1fa43e784064382146c203051904be101812e87c7080c92643e184063a321e5c2031c310ed61018eee8767080c82943af84064d121d3c20326010e661018e9e872f080c82a438784064ab21c0d23700610dfe10192ce86fb080c86b4379882e00c21b7c20322090db6101880c86d7080c8ad4361939e00c21aec2031a090d3e2638030868f080c7374345840643f219bc20321b10cce10190168663080c7394325840639c2191c2031cd50c66101866a845308a401842ff8c7200c217ec6370061093612680308487090c0184187830e00c217dc2031d2908fe11f8030846f08dc0184241848200c2124c249006108f611e8030817b02f401840bb817600c211cc239006108b61168030846708cc01841f783ee00c205bc0b700610636101818c854f080c15342f98c6600c2150c2a10061096612c803084a7094c01842f78c8e00c20c4c18900610bd631e8030849f093c01842998c9200c2031d0290a1200dc26186cf1146349417980630e72012c391842720fa0a6425f407380e600c2179c03716a61b4c89442f1806e1b3c4518b5321850bbe19a800700620cb400040ad815a00c2102cae105de081c1028abc85df2bac1068ab485bb0b0415f8c5504262eb216cc2bf17550b061608be1040e2f3a160c21f0426346214fcb8716d6084c5a24295866a001c9a541cf97ba0a546b881cf0412315c2598d3a852b0a5414f8bee823f20349568730800b1e3c00240118022047a060c01101810ad600891ee80e70044039429980220a62158c01109f10abe00884728557004416c42a9802243ea14ec011256106ce00881b2852f00448ba429380221792148c01107ed0a2e0088f368513004470442878022)))) (q (q (q (ReplayFast.packedGroup 6 0x1b4c36580a30431092e28d830b0691091620c8299209100662898037069200643648072846f0ce43a98bd4837f06fc6ae42278c1a0972112d1270c1a0982046ce9b1d9602320d8cc1d179206c45e5421f99ca089460c42178dd2144c38a420f96322b341138b2e840f13c41e241c98a7610e2095c12b1469071e6748c97036e2d6a01ec70f007a1c420ddc1b507ed065619382171c2a36c41638c8882d734c462d82c71ab904b607f8fd6821f33b46ad820f1841008e0b5851300460ffc00e812d0dca00dc38f83bf0dd6417c92b86c900e60ab4058830106a103ae0e480eb154e0b2455c40eb857e0af455240e583ca0da201cd2b3164a1c52011c023006e449a011c16b07fe007409686e50a2600dc2a5889f0046156c0758039049a065424f871f00c61bac82f86c900e631d4065883f1e0602c42fd83f10076050c00184af016e00948d9830d05aa043c072829b0b8e071a087caeb15ca0af455a40eb8a261b9444f83ff003a1b241444039807200dc011810f049e0a64309854b0e3e03aa087c5130dca0ffc00e8037021e1c540dd87250e4e09cc92491ea8377043c28986e50e2a04b482e8f0316b1043e01b81bb0a26156c1ff8023003a04b401b8b250e12108482f86c90452416424f85b907e100e601185130dca227c1ff801d025a00dc25680390ab609ac103810f0842127a103c0390c1a008c01b824f0a6212a401b8169241a0802011c5130dca227c1ff801d025a00dc2a5905f0d920ecc1258195016216e41b6802304b20c041858417001200341038ab6839f02f421a412d8a26007409641c995f62af41618aa8838f2a7454d82bd15310386070901881c71a8c92b406d80da038c99881e881c7038c03684a920b214bc20c410f895201b482c8493092a121c1ed8429038e1af402685a502f212b425784d70f261b5414281c901f2043c06086710196087c0e78a92843f09d441d8a1c839f29ec0688a9e839301b499884a920b214c41a741c780da013425490590a5e138426b8b250fee0fcc213873481c74cc403640b9816e0092036c06d01c602e401f81cf2352129425540b989ae13841f8859907da0724071806d0172073c17d83e111c217cc255884b038d073e0368531039207a40b241c982f214bc25684a909c2135c0248a5707e24b1c2cc85f505f61b540af829d0e6d038e25484af01c60124087813b01c6012427084d707e2076496340e389c2135c07183f107da1a941d381d9000e0ab2071c06d0a624bf40b2406d89c2135c0368aed04824cac1f8406d817201b4071800680db3d8c02281790a5e14b425684e109ae073c1f883ed258e166413681c9072e08dc30f8f71016e01b20e7c0b909ae4acc0718179008a12bc27180b7004a01fc8d9908b06262c22071d27f02c2038a05cc179095e135c0e7821f008a4cd41cb8599236602e210fc1cf02f214b425684e109ae10d48d48345007e0fc431a826c840f2b8410f8a89040e2a0a10fc21304122baa0e7c1790a6214b405e843503d208e417f8243069e0124298834f095a12a425784e109ae10dc087826d1c4d037e003836d226102ce059836d000d02ce1228335050609640598007066e073c14a82c101be0b640038295050602cc122833504b20cdc0e7821f05b90a5606f83351a85037e19a8245000e037c48380df066a0a0c12282590166001c19b81cf05ba2f920e7c325000d037e19a80070506084c1048d768167001c1418245066a037c1228283066a001c12c83cb20b2073c4cd80b3000e008c18283b085070cd4141824500020dc45ef831718210a0e122800705061ccc3919131000e167c14a82a518fd0a0e00082ed052a0a0a176c00706e20914000837705da0c9489842ed8b360ebc7fe82132262070c1768d3521aa02cc4d143d5959a2b3c29c424587aa0ddc12243d59ec60f5419a876287ab0cd41ea81ff000e1ca40718409244a011464c44099ec62aca1eac729066a001c0a9845f08223d8c1ea84090a72113c58c445f800e057419a82a5052a000425384750036117a253c2a5052a0574006845f9cfa2fca227cae1041a2b32204c5490a56149c2a3808715222c44045820d15bd02e605c802487f72e645c1821516d101b627284e1095e01b207ec0fd07f608541138ca287f7354c1068ce287d330541098d5287cf26b4061896887ab18448db859b18fd056e0ad825887632f445f1820717f50e6626c855a86fb085460f42838506001a1b7c331070e3bac035435ba66606340068ecc868f04bc00592a086870e1c39a40238046096214fc56d053d0cae0de8acc85e30c0c149405d8e66017439c42e58da23d9a149c51b05263d6c2b2829f8aea0a7a159c71f0cba1cca071c2051ec6038a155c021054217c435442918e4e0f52017c6e7005d01e6235807881cf11c4073428f911602fa0d7c4fb035d02b60f480ac81c318bc0704281894a1022132c01d04cd02560bd809483eb01140fa4253889e094a12cd0df049d07ce0bf86b5043104e61288538825b1c7c7c0865d05024174372870f0d261ce47b2833505aa0fec172412981760aaa070c6cf052102261c2845e80bb1c8414340179ec205a400b88ed00ba263c030c33f0e3a03fc19484c880bb3d8400b805f05e2015e8bc8994802f3d840b4805f002e015c178917911f1015e0b4805f1ec2005c3c088ef006e) (ReplayFast.packedGroup 6 0x39f48f3815701d62b82059c007084a02cc0564159993202b2043c71f010d055600391308293001c3848738823f001c930834e8223001c6ea4001800e0002087c007170a2e0459e860524e503de003912681eb001c12d808f0542075c199806b024d03961db89fa816b001c6ec40b3840a000a033c0670c6a02cc17e86130c5e054c5488e9b01ca02d2075c007159a083458c40b5800e02d2072c4e10c1a07d4036923a80cf05747b18066810f054c1cc4067800e0394043860f0c1a1844033854702a603ac04640e5800e021c2a3863501660bf4309862f0aea399474d80b5a4ae0812043c6350c220bf4306862f0aca03948388397010d022e003829d0169021e0a98087000e1844309860f011603d48918e9a81eb001c56e40e59ec618d431782fd0c260524071406788ae114c0a9806681c7001c6728dd3041a3552067c00701ed027e0038e3d1889014e0038053003e027c18c8331041e000c003913e8123001c39c4053800e049c1c38037800e1cda01ac53106dd00b60038158803f001c055401b803635641158bde8037084c1be400d8a1e3f4413f4007866a07a4003801f001a006c2288007003e00340b08190801b006c0168c6d03aa168c006402d82c2006c0298d8f1aba0824611401f83d2006c69c80071b8a1cbc6e1801f042210346664007806a07a401b815f22be001c6b7820904164512003c0070036058400f4007a2be0e9c99886bd000e0d140e18b7d1a1a31e46de91591b820b1c0168d990f7a0c8c3c78294806f006c69c403583d2058435e8091058a006c01b82eb03fa0a8c0af81550e5a00d4239828301ca072c0f1847f0b0603d4067810f01c6118c08f84071d5a04440f88bc6823f006c0fe82eb0d2e001c01b83af0b3a0fbc0a440e38d2e10748c340cf82be006c17580e5039603d40f1847f08e600d40fe80cf01c6118a07ac0f518a5039600d82a705d5024635e801b02c202440ea800d801a0392048c16305124cc435e8007003602440b58323050a009c168816702e605dc0c6858f023e355c1048d88831b001c00d8b6b04122dd208fc3c10332047c3c887bf071105de00d8cf3041233fa0b9c01b1a9e08246c14167968a2edc6098c1d179606dc75f416382c60124152816a8123006c0b34035800e2d6c5a782cf173d001e0b0818d17fe05840af818d032a001c01a803f256605dc5928567064e02440a183128123024499b8d00806b06340af8bb700362f241678c23089606340af8173176e2f241678c23006a001c0ca814303261ad45b88c111792006c5ef830d26520b4416b8c1d179606c42d5900304d238a20c9c01b0325001e00d800706e612941754195803607840ed819385d607a20c6c18d03d1064600d81be831b063400d80af03fa0bac15e81e10e5e057c8b7418da5fa02bc01f81e902d746a40b5417783b6097a0b5c01b02ee362c0e08bf082cf05ac1938209032d047e44b85c901ba074a00dc01b03d102a60b38e0f1c1a19f46c4401b84760cd408f819300f6057c395835d066201ac054818d07ea14e482e801a831b29d47d28a8c803701ac00d80cd0aea0aec395835d1f4a079c207418b883e11120b9cbf917920b0c5db4091812200f20b3d2cb1b1619e43438d8c803300dc180816706ea00620b3c301042d04861a48260813b06441f4822b042a2f62006d33306d6003471e409183160274048872b0e5e146c0b9811b0606125c0b381e902c235f412981210375062e04e8335262d05ce0b392c30121059e048809d02ce168c0b9416783d20584048809d02ce0c24153825c82e706340f44167813a0cd498b833502ce146c048809d032a062c24b81730236133c1aa85d2832b057c8f1416782ce024400e865c82cf07a404e8335054e0a346b740f5992e0b3c68b4091813a02448808a8b046207a4072c18b068a0f8c0ca4091866a440494d910106aa133c236809108cd027628d830b02be02743888f890296077c8b7409d813a11240af905b022e3b44185815502ce0734125801d04c20d4414881ad0445027601b8085013a13a42a4906709461184594409d83d20a040af830b0a3602740f280e502ce3e9c3728206813b07a4140815f20de00740418251010a092c18582610e5e1cac36480f51abe45745ae821b004a082c2218ae10139081e961822281eb146c15b82bb01ea1ba420083c8835b0c2c10381ad066e07a20d6c2d9047e0e9c99581ac840f0c2c28d92b50e22077c10342d980a6001c5ea8dba85ab04f4681425584aa2e5c6ef83c11bc9095612a8b890786378212ac3bd04a90b0636586d3043108d66bc82350d0e19f46f74235846a37b213bc277147d0af619a82a6854b07541f1427b83c20a9a11ac6811be506ee19881ba8447133c1aa8cc48437086c6af4177a23a088c2598c1f02ee088461082351815088e1118dc3094a03745ce4177a23a09ec2598c1f0cfa18141108c0b00a64cc46118c130b120dec15e81ab054a0bec2b3859922c630745fc85a902ee1ac45ff875f0ac2076c36387bd005a2d12152c04905490af699983e3054b4a9c193429d853a31ac1648cba853b0afc15e8c4a8437224c10d821d17f90a561688198851307741f0428585ae07141ad42838a720f541678aac832b06540b5427592120d2c48c41b78f7a16ac0db878f1f2d09ce0a7840302890976397833c849f)) (q (ReplayFast.packedGroup 6 0x42940b64161a0b238cc75285a100a503660b3816b01b20582087c10f031909ee5b78be701a230ba13bc26b08b5001e1f7800700ad04c608c825104fe04c212dc0bd053203b2113c0f9242e015a06ac3a900ad03366a48056811f144402b405981ee18841ff86bd0f960d9c36b87b30f6a3d543fd88210c9a1bec34685cb08ba01169708056807703dc1ff859b1e46089c7fe4003800600d67b0805680070edc01a8059000612440b4808f04b603541e9403580b2000c01d80bf024e00d4150804480b301642489029000600ec093849100be0334836804707521752066c4910ab6136c9038057000600ec05f91fd019a1a6c043845284eb0bbc13d412b85de04aa137c2ef09ed08de177823683cf0bbc0f3424785de091a134c2ef07b9098617784ce84bf0bbc50b425d85de2f5212cc2ef1f49095e1778e3a84ab0bbc733422585de0c3a10bc2ef054d083617782ac83e70bbc4be41df85de25fa0ddc2ef148906e61778356832f0bbc50c418f85de261a0aac2ef130503d6177898481d70bbc4b540db85de260204dc2ef12b101c6177898880d70bbc475404582d2023a001c05f008a3d847488003007612447b0805723fa017c0b480f501990116001803b09221aba001c491200e017c2a38f61000601ac296853300e2077c0ec8055008a48941bc40718b3217f403885b308b101ae248909f08a9000e03589d70a8e017c01d859900d6197c331869b092205e410c84ad200e3d8403881dd0cc206a40ae80030d7203aa035c09b014a00ec248806b045a1aaa04dc0db1ec216642489007007606a40ec85fd114214d404d40db892200ec57686aa81373c240b2403b85de00ec8fe83568077124401d869323f2026c2c9855b09b61454813815500b6023c38687c70bba077c06d415585de12442ad851523f2015c8fe815500ee063c13a801711f5063e24891f900ae017c814921f1bc60ef46f5415585de079c5c640dba2de07cc8f1403b80be12448fe803b22e2015c814921f019b0bbc1ab81e704a900fe1778310807700fc01d82f523f200d201fc021019a00fc06d40cd82aa1a5c066819682ab124404d86ad1972055206dc20d004103361b6802080771244814805f212200d41248169092200ec814805f2122410c17791fd06ae079c2488d7f1872036c6f5403580be05a4199402d805a054c066802d0a5600d400d40cd885a18c499880cd02a900b631f802c830332c4764402da662060409380ed037600b20c0d331028301ec055406d895201b474740338042024400e86cd0d9e05040e190d3043608040d48127054200ca0a0c021003a085c0a480910e060b540e140878a66037a02bc2ef04ae015c04381751f5e0d740c7895a810f264c12b81410676015c04381811322428c11289948303095c0a0833b00ae05a401188ed132a47cc0c04141810e25b2058c6bd07fd015e02b8996810f015c4cb82ef010e06e405880878e3e3dd419c91fb0c9a03dc310825705363ca43da88210d1a11f4238898b010e2632058c8ed04ae26440588141132902c618180b0828313fc194814080c30bbc1a9405780c205a44c88057131e388c12c87ed13263c4c44d895a80af4a3c02b425982d2264402b801d09ea14ec1dc822312d901864768257067e1c7402b832900c213247cc898e80af015c12bc2ef12f5021e1fe8489222a40a404384db086102ee2998036817302ec05c425385de06e20bbc2ef24ad038600e80e082c7058c0bb423f847e06420b1c2cf02c5092e73e81cc848b0bbc498416d85de05b201ec2ef007908fe16582c9191506466778191059a313a11dc2ef04ee11ec1af4221803a0882112c2ef253504c60988164841f417c38f80f70326166c364801d04d502c600e871f0326417c28d80b10449004e00e80130016434c0ca415f84ce064a0abc2ef06a102ce1fc8a688087044402180b302ae0642059c0b32389010e0af80b31b1500b6198802d041e3acc0214101983e31040688b9c800f001c080415b800e056a107c007041d08c60039112813b001c04e422f800e0912112c007044908ae00383428447001c1784221800e0aca10ec00707f5086e003829e81fb001c07e4217800e0a4a02ec00700b9060e00381828427001c1a74093800e024a108c00708310836003841683f3001c0fc418f800e063a018c0070061044e00381128417001c2204209800e368a103c007056901ce00380728067001c0194205800e10ea0fec007085507d600382ae83e3001c7dd41e9800e32920f2c0071789078e0038d2483b7001c19041a9800e06a20e9c0071889073600392d68387001c8de40ed800e03b20e0c00723d506fe003831a8377001c54041b7800e0d820d8c007051d06b600383748333001c6da4197800e09620cac00704ad064e00387328323001c66b4127800e049a0c6c00716a902fe00380be82ef001c6404165800e05920b9c0071b9d05ae0038dd282cf001c5c34163800e37720b0c007186d057e0038d7682b3001c6e34157843a02d2075c007237502ce110822e8037001c00d8f3e815b35541098c188157001c07580b3015a02ac31f925681d7001c0ac40b3800e02b40558007015a108c0598377000e1ca43908da2816702cc06fc0070e6902ce059800701bd02ce05684250166001c2958acb07a902ce00380ad084a09bc059873306ee) (ReplayFast.packedGroup 6 0x2de28b805680e7006c03940ad8a9a05b2054c01b0421027607a83290001025e00d81b301ed021609d81948103071c09f81bd06c9018e2fa80568033007400c405f8932015a02ec49300ad0156608927d1871010e13d804301ae03745d14043967e034c5a44011a0b200440bc80e100c60212008c0850022151c02e9059009a16943c981d51a3a3a44285806d02f200b40218ec9010201541338195012e09f2021c54720b23a44285805d0036010c01f806d079a00b402685a51a3a45c47b0879302f2081c82386f324560b7c7918670802300b42d290591d220134021805d1a3a1e4c0d5809d0036093407b91711ec2151c01f850b076e01b40bc8011016e040c279814d079a49140dc81e70256017a04ec01b007e05e4379820680bb01742d28e9120b205e400d87930bc6081a04bc0a7027101762d2905902f2006c103805d005a1e4c0f7819d0b7a16ec7aa806104ba36ea042c04302d9017600d824300ba1c5c048405d8036090412181c280874164748804d02f2006c21f804300ba09040ea8d7b03290176016804d00da416474885a5008601748be86cb087e142c0bc801b012e052c6bd84eb022e009404280b90351021600d8e6103ee1c7c132826d03de16ec0424097805a013403690591d2216940218097013a027e2958164813b00b40bc804d0b4a01b482c8e91087e010c8be805d012e03dc0d486cb0a164874261809f0c32179c04e409f805a013403690591d22010c8be805d0fee03dc042409d9f7e0b0204bc43f22fa1fdc02e8179012e03dc0b4801b031a030410381a101520eac2db8146812f04dc21f81c522fa1b2c285921d02f2455c00d82b70251021635480a9018101768be86cb02f2006c11483ab087e0bf4136872904720934121850b00ba05e400d8af91a4e2fc404b8085026216fa042caf916ea06ac0f78cff028e1e6c2db8d8c80bb45f43658179003608a4285843f05fa09b41d58729049a0084121805d026e02142a586ef09e50216285921d00c209842e9405da43a052c0f78b5f0b76018413080c11be21a046fb404382124162016c02d008641647488085087d010e016813b005a050c0168041263e01fc00e8195008631d48b74043803600b4020931f003a3d9c7c186cb008615b40394043805a3d9c3658041263e007400d807f032a04d4094824f056d00b602e8041005a3a942d081f1008600dc2978529013a434c0ae809e813b0174020802d1d4a16841ce83d107be010c01b85290a5e159c0e982b700f60822016c09d0b4212ec138802c813b01740218037015a3a1404e9044815b057402e804301da02b401b8721019e078410440cf80ba010c09380ad006e14a40f884a9225e0d32056c05d0e2e070a04fc34d024d027600a809e80f70b6c905405f8036379c6f888111bd1017699383db005a33ea021cc6720b200b6814816c8037006c016804301be1c8c10180ce80870174016c02d0036010a016c01b0265007e05283908037017c00f802d02ee000400d86a30159019e2138e3280bf0e1c06f834701be007c01681770d46087c0b5401f80f6085c00f802d0222019c07e805f013a075c0b180571d220502033c111042e007c01680e300ce0ed401681d702c62e5c02b8e911c0e0f046ff4111842e007c05581d903ae04447b18057015600b404e9331028309bc000401f82c2007a097c4291d49007e00f8090813b3544701821502e5017e04e8aed01f900b60a4802d00be05da016c149025e015c2418481042e11744db863f005a10bc198814101550526097805708ee12044ce812f00ae11ac23b8177000626620a0c1d903ae00040fc821d04620ef410a8d4a825f052422e812f02220502097c14908ba059c088c12f0221059e0a4845d02ce18fc0bb4167893602aa0b1caed26620fba0a4c1771ec2085c0b381771ec208ec1978000825704ac4d48465133d04ae23e84711331044610b81d703b20fba079c48d00ad00e63bf901b209a0492019c23703cd00be0c8823f02c5001e01786cf0d9a1b2400e8221000e03cc01981b7022204ac0a486af0d5207d405e80df00e631d424e852f007104ae08880f30066001c017801d0d921b3405e821b00e6082c69f8307055607d424e411181e600cc0ae802f003a03cc01982410d92073415b822302d903ce003802f003e0176115801a803f1034115801e800f008400380f30c5e008400e8217056205b2003c02f003a18bc14b86cd05161b24143863f00421b3c7b18c7503fe044410b83af0d460ac407180071e2e015c199818a800f085c0d581cb04ea001c0c0832f025500be04880210c7618fc0f4837f1ec6017408885d9042e0ebc84a81cb005d07a6048863f0c7600840f48217075e425435081cb003a00bc02e41e981220084079c0f3008504ce7b180f3868e07a201cc6e7003a145c18e92d3002203cc099803900c2097490a427f8a32015a137cb67042a2e546fe423197320ef470041f987860eec5c7821516c907962a1805683171bd45be41818bbe0602050c0a1031505863518176825f00b40bb410f87e2015a06cc1c1006d02d624a805680a70a6c1374007800e19dc150802d01b2015c74880530016011c05a812f046102d605a854f03f207941e1810e80a73a4483e900500a5036600382a1005a03640b0818da1f2032a0b0c1610012002c064800302cf))) (q (q (ReplayFast.packedGroup 6 0x3c07184a100220014076820d01e2017204ac011000a049c04a8ea50016080204ac0830395024629780368107020c00880050b4204bc0938021001e040c30c81f7003e12847528ed32599020e00880050b4204bc09385a10402002c00f8ea48103007c38b405d827204cc081812b01ae049c8e5845b0ce6002c752844d00ba152412b81570e8e004c23782e1255d019e00880210b420662024c6770d3a33a47068b9b1cea383a013c027179630845d4827907c9009e20589251a2900860078135016a19dc0028047026604ac008812f1d4a03b4004800b004e1a7415080c901560034801878d0fd6334c01085870bae16a470940218b02175c07d85a7034a3452006cc2b16b603445e44005801e008409a84270256035c00283a300ce4614004800b018a0e4410681c102da064490e815700a9001600680050492008400781030256167404885350a6e064402a81e30372007413b400d800a09240078021026a0834119813f095204ac0008549084e04cc08180d7002235ac00681ed0122053c05e814d018a012476e86b700f60ae2006c24900ca05ec1288090800b003c09f8021026a02742a484270b3a011c09981030256035c0088083047a00342238081000a02540a68105028a014e3948f32800b07ac0298d271b122dd46598cff1b1a001483b400d847a12a404e854902a6057441b8f330e5200740a280a1001a07ac0298d2716ea30cc67f8d8d01321e6a006c4a9001a05b2041c00f0256004410283908043109c01084a0810343b46b58695017d01f66f88df70cf237d2028c535219204bc0b2400d837a3d9c00685bf09e61acc10c4047801e04cc09580110102004400780d70256040c09981ab03f6042c0208b2b065629f2020c1d123a500a6125802e801f003c03e80110052011c2b282f5036100a6007808300fa0044076815b0b3a0be4014804117820e42007c08300fa1a8c34e8051001e168407284bb008e00a40e082710012002c05d4051802203bc07e8126801f003c0284091837a05b2041c07d001e004421381fd0d3a0a840418091017b14dc12c4091817a059407280908233042c18f8aa28107004405e83810106059402580e502da06f409e81630ace0822041c537010600cc65a81431b7501f6007807c80272a5453e80d11541003e00880130b3a109c023802902ce0024005800f0082012c8da80c502b600ac08c8097831a19a404b4119838206440dc80548157307461f80d11735004e00980e50b42011c0b2814d038206cc00881270a8e24840198259015502ee06281a68157039473e9214808f011c0d4401382d2004405580ef024e004c2a391cb0402046430d81b5017504660be8673065a08040ab8565055103f60b081670016433a077c047017a0582055c01f015502ee0f381b908d102ae00885091e66012c0148567020a0aec0cc409f8b42024e00f802880af03f402b4015802a04140ca4087a4f20652041c0cb034d004600f801080fb007c0c2406d803a01ca030c05f013901760008055062a30d45fc80d116f1013600f819a80930124305404382fe05f40ed804300930c5c18a8d30808705fc0be860b03b5007e00f8177003602f40438432803f007c021805d02d9010e04981cb003602f40bb80e50385007e0e580830b46024c0268049003e010a024c27f0a1e058a00fc01d003602f404180930f2601f4024822d003d010e00e801b017a020c049879300fa05a4026806d0396168c024822d02ee02ac04f81c1032a4874098906f0296077405d81110086122c04e815704ba19cc11a404382d605d413080610196010a05dc1630daa1acc08c40ab8106024c3c9804d0396168c25e80e501dd020e00d80bd0306072c0c080e50316020c2d084bd0096035c0774083803602f40bb81c30396039405a820c80a33d9c0b6404982ee006c05580490106047c05d8051024206240b181ce824305dc055811f0176006c0e3411f815605dc00d812124921e4c08f41218156168c04180490036061c0b18093803605dc04381ce810705dc04886cf012501260248083012502a606080fd021d01260bb8091009202dc055801d0b460b8c13380a88093060405580490396168c92480ef81520074391872104ce1b5409080c10dce03ba0e5c1770121071e3c981ce81df03bc9ab418180360604109406d82ee14b40368434836f035492340038006027208cc119036d069e019825900a9045e1508b59034e3ba205cc119022e02e202bc0c100ad05260a4802d00ad07160208160810b05d419c80590139020e08888a280fb020c03e8084837b04240b240a38212143c98680a3003a06320dbc0cf09e506ce2988164800f001c04e41a9817a00a20d0c175013902360a9808c833b1c8c13940938036024a0c8c24703cd063600d8206825f011c097418b8036096a00cc01b0031060e00d822e8303006c0c14175803605d2018c01b006105e600d82fc82ef006c14c4021803600820b9c01b05ed05ae1db84a282cf0edc1cd4163876e0e820b0c3b70739015e1f9805682930fac02b414187da015a09fc39500ad04e62438056826b123c02b413387b2015a095c3db00ad04461c6805682070f3402b40fd8bc6015a07ac39300ad038e1c7805681c3177c02b40df8bd2015a06bc3d700ad01fe03f805681a7142c02b40cf875a015a060c3ab00ad) (ReplayFast.packedGroup 6 0x15c00b84c1261a482400882670d960b046df808b1cca0954004861501aa00cc0138de8802f0064037850900ee01d412280570026063c36c873b003a151c07c815d02a200941c180f50102099c01b81450c4205e401685c3002e077c72c806700d2029c0b8402d801a141c02a8f3d01061f4406e8414804b04140868141005e033c0ce802480330034009850900aa00ec5cb802d00323cba01dc0130036001401d8019a2961af407c818f024a141c3b38835008d004e006801d0036401c00288a30a26048c39d80db0a7e03fc02480f30026011413080191a2200f409686bd073e1df2024cf050019011600690070036001445180db0e3a01540ef8069008a1dec3ea8f13252a3c2a022c12d035e091400c80ea801b003402e4041809602ba01dcf2f225200fc0694007807e0014003401f807e007a01cc0390027004c06f80e102bd00e608784ed01821b34364806c802f023c0798016805f034c1608f2e803f00d400280d503c9005e06a80a4801b003400b801f005e0284022402f868200e200fc021001a0b4401d8017003e4544017816c802f00ec00b401f841e00d4065801f187900ee020802300f205a402d8049008a00ec283808480830194083800d801a01040248169002d01060208060805f4a3c0174041815a0104051805f26c60cfc0324041804201e438f86f1003a03dc7aa81930c4205e4326824f00a6098c026402fa6c6017a006c02f0082003401f803500360014451805f016e035405a805100c6043c0378098816b01d404cc1c9002d0036020802f00c2006c00c80051146017c1948051025a1dfc3d9809880070034001401f803e49ea01fc01f007e000a015c003003e00aa01ac003003e00d2059c0b3000502be00f81608157007c0b340a5803e0522016c01f005902868518002805300a4001409d81ce000a013c027000502669188002812b45dc00140919eda000a046c8db0005022600f90ca810f40440014083903e000a03ec43d000501ee2e6800280f30a6c00140698ca2000a033c01f0809019600f89a280c3007c4b7405f803e266a02ec01f03e5016e00f886c80b311e4001405588fa000a00ac0150005014e346800280a3007c49a4049803e23ba020c04504a6007c0018507053645a44d1871f03220162017c12302da007c001802f0082268c14d8051117e28a401d85070091014602280030a0e0a6c7ba804986720162022c01f1341010600f802f1342000c89e8039803e2572017c123200e05b2010c003090611740228003090a11f400bc01f1339004e0d686c901c201ca003c0d30981000e00180130652007c00380130342005c4d08d371381005e00f81a100263dcc4d181e71779000e0098007000606844dd89b926ca258a009c00300260552003c003000d004e00f800303e6026c29e847b0342001c03882d3031d000e02081690042004c017846b0006032c7258c3c8027007c00981f3002e00e2009c01f008211940108169000600bc03b9029172e004c0e28c3d01120f3a020c01f0042000c0208999008a11dc03b9029172e26940e29180808305a400188f0804300840208017000606844d64021803e010400b8021007306844d140218082005c0b48021034223ea010c02100c201dc020845d0092142401c87b30fae4024834864d0652005c1b183390ea225a2024c041002e018478281a11369008603080770082008400b81a1138225e408a8ef307161af41c18385225226d2010c041002e01840b4802311f60124010897926a21dec3ea900912d1012603081690082005c01188fb00ee000c65a80cb07ce2d2a020c01f03e6000c0ef80610082402404d40418082068403840418fba1de43eb87c90ff601841d28169008201ac075850500ee03a41e380db0706142479786bd008e008404d80790489011e844818e80831f644218fa8801b19dc006403f8cee0612015c677005500d633b84a0805f00d404e4017802e0272014c67714b1009e33b825e80434a2c04e40158cee19ba009c05b018e4c8a007c0c303bd00362d78b5880173ff438f8258801301ec7f884f30e0600fa002c009000a03dc0dc40058012003c00280f30196017c2a381030256035c008800b001a0e4410681b902ae095c38f82e1022e1d2a004c00f000a03cc065805f0a8e04cc09580d70012002c006805504ba3dd40f3400d87460574029808c801712a41d180128013027407b81e70ce201f2002c009000a003c088813f01ea12a40238133020604ac06b845d00220e0c00e816d1ece04240068137004224ec49a82251386002c3f781350f9e009c05780150051009e29e8413126d008638181471e4e0462006c109263202e4043400b803a12842a48f1f09e61bb40394009801e001400880d7025605b4084921d021207349618f66800b0014041801102ba00ba002c005001e040c0088127001a008409c8ea500a2002400580c508b6186404a4021800a020c0108529006d008600680210942106c00280830022024409381f10a72186c04a400d802200140768047001e04cc081812b01ae158c02e8677026a019c34e82a10092032c08c800d0202004c01381a505ce01040d1806905d249a202ec00f01c615940088005024e12842a4805d038206cc7fb405d80220014076820d024e003c099812b00ba0294062806502da04f40f6405d8ace)) (q (ReplayFast.packedGroup 4 0x36a001c00d002e002403880f702e605e400580150b72000c01483ff003600642ad80050056043c03781df0136003c04e8773010d006600b85090da9005e0aa800d03be270c3f687d50166026a009d0a7232e20e406d401182aa063c12289d500f61f6a004c00d0012004c134873b06b205a4010801b1bd600142bc80db0a7e00440c7819f02a9004600d800900421cec009835904d237ac00281590086004413f8039022604ec0a18dab057e31ca009c0090022009400986e90236007413f801903be152406a922926ae005c0394019801205a400c815480271ba408d801d04fe05a406080e10036029400f8013027601fc6be812903650096006800902d2008439d802480230034004816900421cec0088025831e055436c84ff0a7a079c3d440118012009408d8303002215e408e82e50125004600680090e7605a4010803f0036036c0088385004e079c6ef40278e7606e2012c00d0e7600240b48021007e006c1ac8269251e036c1c28ddf002303bc0084009801201aa00cc00d0a7a0fe403e401782e63dea009c03f019a00d2008c0ab008216742d080d88013094c00680130012036c857818e8013006c284801d003201bc03a8077001200140f182f300e602a41224009801a006403b807500de004c00e8509095201542a38123048a) (ReplayFast.packedGroup 3 0x20ca40068003000a152c011905f041e1c7c07b860d0052188404482bb000e016401a8b27124206fa003c00d032e02340dd4005801201c2001c18f001a0014001800902aa05bc03880590e3e001c035903b01b600c404b4007800a006c004807102de0554001800b01d6003c06d8f67021215e402786cb0da6093c003809f04d606da007c00d000a055400580eb00b2025400882271049002e00680590a7a15443f887fb002500160048071001a063c0028509011e036c0588090800b0034001818f02de03dc1ff855b02e61af407980970122))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26731 : (runProg 6 (evenMask 217) (s26731,get4 s26731 0) p26731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h26 h28 h29 h64 h78 h79 h80 h87 h90 h93 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s26731 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5480,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u109 Z1930 109),Z7002,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2680,Z7823,Z2680,Z2680⟩⟩,⟨⟨Z177,(R (R Z4242 u15 15) u79 79),Z177,Z177⟩,⟨Z1206,Z6044,Z1206,Z1206⟩,⟨(R u8 Z2067 8),(R (R Z7264 u64 64) u128 128),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2847⟩,⟨⟨(R u78 Z486 78),Z4951,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1448,(R (R Z6532 u64 64) u128 128),Z1448,Z1448⟩,⟨(R u43 Z2249 43),(R Z7512 u28 28),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z883,(R (R Z5271 u15 15) u79 79),Z883,Z883⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6850,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),Z7669,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1110,(R Z5573 u87 87),Z1110,Z1110⟩,⟨Z1975,(R (R Z7035 u64 64) u128 128),Z1975,Z1975⟩,Z2734⟩,⟨⟨(R u65 Z227 65),Z4350,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1240,(R (R Z6166 u64 64) u128 128),Z1240,Z1240⟩,⟨(R Z2099 u72 72),Z7415,(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2879⟩,⟨⟨(R Z559 u79 79),Z5031,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1477 29),Z6616,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2301 45),Z7571,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R Z983 u87 87),(R (R Z5289 u15 15) u79 79),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1781,Z6889,Z1781,Z1781⟩,⟨(R u113 Z2556 113),Z7703,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1133,Z5764,Z1133,Z1133⟩,⟨Z2020,(R (R Z7169 u64 64) u128 128),Z2020,Z2020⟩,(R u126 Z2775 126)⟩,⟨⟨Z300,Z4494,Z300,Z300⟩,⟨(R u26 Z1314 26),Z6318,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2203 u110 110),(R (R Z7443 u64 64) u128 128),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R u26 Z2950 26)⟩,⟨⟨Z607,(R (R (R Z5208 u15 15) u79 79) u87 87),Z607,Z607⟩,⟨Z1577,Z6724,Z1577,Z1577⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7603,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z1014 u28 28),(R (R Z5311 u15 15) u79 79),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1853,Z6937,Z1853,Z1853⟩,⟨Z2626,(R (R (R Z7762 u28 28) u64 64) u128 128),Z2626,Z2626⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4206 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1152,Z5818,Z1152,Z1152⟩,⟨Z2051,Z7233,Z2051,Z2051⟩,Z2818⟩,⟨⟨(R u8 Z369 8),Z4708,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1393,(R (R Z6446 u64 64) u128 128),Z1393,Z1393⟩,⟨(R u107 Z2232 107),Z7474,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R (R Z5229 u15 15) u79 79) u87 87),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R (R Z1647 u28 28) u64 64),Z6801,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2505 49),Z7635,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3328⟩,⟨⟨Z1032,Z5393,Z1032,Z1032⟩,⟨Z1879,Z6971,Z1879,Z1879⟩,⟨Z2663,Z7798,Z2663,Z2663⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3795,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1098,Z5493,Z1098,Z1098⟩,⟨Z1955,Z7007,Z1955,Z1955⟩,⟨(R u49 Z2694 49),(R (R Z7839 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z189 u72 72),(R Z4258 u87 87),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u8 Z1211 8),Z6066,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2077,(R (R Z7289 u64 64) u128 128),Z2077,Z2077⟩,Z2856⟩,⟨⟨(R u78 Z498 78),(R Z4969 u87 87),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1458,(R (R (R Z6566 u28 28) u64 64) u128 128),Z1458,Z1458⟩,⟨(R u107 Z2269 107),(R Z7522 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3093⟩,⟨⟨Z922,(R (R Z5276 u15 15) u79 79),Z922,Z922⟩,⟨Z1755,Z6856,Z1755,Z1755⟩,⟨(R u49 Z2527 49),(R (R Z7681 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,Z5684,Z1114,Z1114⟩,⟨Z1982,(R (R Z7052 u64 64) u128 128),Z1982,Z1982⟩,Z2757⟩,⟨⟨(R u65 Z237 65),(R Z4388 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1250 u72 72) u87 87),Z6198,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7423,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2888 u128 128)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5053,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u29 (R u26 Z1520 26) 29),(R (R Z6672 u64 64) u128 128),(R u29 (R u26 Z1520 26) 29),(R u29 (R u26 Z1520 26) 29)⟩,⟨(R u109 Z2320 109),Z7579,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u126 Z3189 126)⟩,⟨⟨(R Z988 u87 87),(R (R Z5294 u15 15) u79 79),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1815 107),(R (R Z6900 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),Z7708,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4056 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1137,Z5775,Z1137,Z1137⟩,⟨Z2028,Z7193,Z2028,Z2028⟩,(R u126 Z2780 126)⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4604,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1324 26),Z6332,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2213 43),(R Z7449 u28 28),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u126 Z2973 126)⟩,⟨⟨Z611,(R (R Z5214 u15 15) u79 79),Z611,Z611⟩,⟨(R u29 Z1585 29),Z6740,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7612,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3255⟩,⟨⟨Z1019,(R Z5333 u87 87),Z1019,Z1019⟩,⟨Z1862,(R (R Z6945 u64 64) u128 128),Z1862,Z1862⟩,⟨Z2640,Z7776,Z2640,Z2640⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4216 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1159,Z5839,Z1159,Z1159⟩,⟨Z2055,Z7239,Z2055,Z2055⟩,Z2830⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z4925 u15 15) u79 79),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1401,(R Z6456 u28 28),Z1401,Z1401⟩,⟨(R u107 Z2236 107),(R (R Z7482 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R (R Z5234 u15 15) u79 79) u87 87),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z6813,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2509 113),(R Z7643 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3357⟩,⟨⟨Z1037,Z5414,Z1037,Z1037⟩,⟨Z1883,Z6975,Z1883,Z1883⟩,⟨Z2668,Z7805,Z2668,Z2668⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3811,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1102,(R Z5527 u87 87),Z1102,Z1102⟩,⟨Z1964,(R (R Z7015 u64 64) u128 128),Z1964,Z1964⟩,⟨(R u113 Z2713 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z193 u72 72),Z4294,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1216,Z6088,Z1216,Z1216⟩,⟨Z2083,Z7402,Z2083,Z2083⟩,(R Z2866 u64 64)⟩,⟨⟨(R u43 Z516 43),Z5014,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1462 u90 90),Z6580,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u107 Z2273 107),Z7552,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z933 u90 90),(R (R Z5280 u15 15) u79 79),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1770,(R (R Z6868 u64 64) u128 128),Z1770,Z1770⟩,⟨(R u49 Z2532 49),(R Z7688 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1124,Z5753,Z1124,Z1124⟩,⟨(R Z1991 u110 110),Z7112,(R Z1991 u110 110),(R Z1991 u110 110)⟩,Z2763⟩,⟨⟨(R u8 Z251 8),(R Z4402 u87 87),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u29 (R u26 Z1255 26) 29),Z6296,(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨Z2155,Z7430,Z2155,Z2155⟩,(R u49 Z2902 49)⟩,⟨⟨(R u80 Z592 80),(R (R Z5198 u15 15) u79 79),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u78 Z1559 78),(R (R Z6700 u64 64) u128 128),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2324 109),(R (R Z7587 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩,⟨⟨Z993,(R (R Z5299 u15 15) u79 79),Z993,Z993⟩,⟨(R u107 Z1828 107),Z6909,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3615⟩⟩,⟨⟨⟨Z88,(R (R Z4192 u15 15) u79 79),Z88,Z88⟩,⟨Z1143,Z5785,Z1143,Z1143⟩,⟨Z2041,Z7204,Z2041,Z2041⟩,Z2795⟩,⟨⟨(R u8 Z354 8),Z4624,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1360,Z6356,Z1360,Z1360⟩,⟨(R u43 Z2223 43),Z7456,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2986⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z5218 u15 15) u79 79),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),Z6779,(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨(R Z2457 u16 16),Z7618,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3262 u128 128)⟩,⟨⟨Z1024,Z5373,Z1024,Z1024⟩,⟨Z1867,(R Z6961 u28 28),Z1867,Z1867⟩,⟨Z2648,Z7783,Z2648,Z2648⟩,Z3674⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z4228 u15 15) u79 79),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1163,Z5859,Z1163,Z1163⟩,⟨(R u8 Z2059 8),(R Z7248 u28 28),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R Z2837 u87 87)⟩,⟨⟨(R u65 Z440 65),(R (R Z4930 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,Z6464,Z1409,Z1409⟩,⟨(R u107 Z2240 107),Z7490,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5252 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1659 80),Z6824,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2513 113),Z7653,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3380⟩,⟨⟨(R u29 Z1044 29),(R Z5427 u87 87),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1887,(R (R Z6981 u64 64) u128 128),Z1887,Z1887⟩,⟨Z2672,(R (R Z7811 u64 64) u128 128),Z2672,Z2672⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3818,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1106,(R Z5546 u87 87),Z1106,Z1106⟩,⟨Z1969,(R (R Z7026 u64 64) u128 128),Z1969,Z1969⟩,(R u113 Z2720 113)⟩,⟨⟨(R u1 Z206 1),(R Z4314 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u8 Z1220 8),Z6110,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2092,Z7411,Z2092,Z2092⟩,Z2872⟩,⟨⟨(R u107 Z547 107),Z5020,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u29 Z1469 29),(R (R Z6598 u64 64) u128 128),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u107 Z2277 107),Z7567,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3105⟩,⟨⟨Z960,(R (R Z5285 u15 15) u79 79),Z960,Z960⟩,⟨Z1777,Z6874,Z1777,Z1777⟩,⟨(R u113 Z2552 113),(R (R (R Z7696 u28 28) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1128,Z5758,Z1128,Z1128⟩,⟨Z1996,(R (R Z7151 u64 64) u128 128),Z1996,Z1996⟩,Z2770⟩,⟨⟨(R u78 Z282 78),(R Z4418 u87 87),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1304 u90 90),Z6306,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2178,Z7436,Z2178,Z2178⟩,(R u113 Z2937 113)⟩,⟨⟨Z599,(R (R Z5202 u15 15) u79 79),Z599,Z599⟩,⟨Z1572,Z6714,Z1572,Z1572⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R (R Z7596 u28 28) u64 64) u128 128),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩,⟨⟨Z1001,(R (R Z5304 u15 15) u79 79),Z1001,Z1001⟩,⟨Z1840,Z6933,Z1840,Z1840⟩,⟨(R u113 Z2613 113),(R (R (R Z7740 u28 28) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4198 u15 15) u79 79) u87 87),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1147,Z5796,Z1147,Z1147⟩,⟨Z2047,Z7223,Z2047,Z2047⟩,Z2809⟩,⟨⟨(R u8 Z360 8),Z4680,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1389,Z6404,Z1389,Z1389⟩,⟨(R u107 Z2227 107),Z7463,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u78 Z703 78),(R (R (R Z5225 u15 15) u79 79) u87 87),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u93 93),Z6788,(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93)⟩,⟨(R u80 Z2479 80),(R (R Z7629 u64 64) u128 128),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3319⟩,⟨⟨Z1028,Z5378,Z1028,Z1028⟩,⟨Z1875,Z6965,Z1875,Z1875⟩,⟨Z2659,(R (R Z7793 u64 64) u128 128),Z2659,Z2659⟩,Z3684⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4234 u15 15) u79 79),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1167,(R Z5992 u28 28),Z1167,Z1167⟩,⟨Z2063,(R (R (R Z7256 u28 28) u64 64) u128 128),Z2063,Z2063⟩,Z2841⟩,⟨⟨Z459,(R (R Z4934 u15 15) u79 79),Z459,Z459⟩,⟨Z1444,(R (R Z6492 u64 64) u128 128),Z1444,Z1444⟩,⟨(R u43 Z2245 43),Z7504,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5257 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1673 u128 128),(R (R Z6838 u64 64) u128 128),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2517 113),Z7662,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3399⟩,⟨⟨(R (R Z1089 u87 87) u93 93),Z5474,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u45 Z1892 45),(R (R Z6991 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2676,(R (R Z7817 u64 64) u128 128),Z2676,Z2676⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3774,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1095,Z5484,Z1095,Z1095⟩,⟨(R u109 Z1936 109),Z7003,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2681,Z7833,Z2681,Z2681⟩⟩,⟨⟨Z181,(R (R Z4244 u15 15) u79 79),Z181,Z181⟩,⟨(R u8 Z1207 8),Z6054,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u8 Z2068 8),(R (R Z7271 u64 64) u128 128),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2850⟩,⟨⟨Z489,Z4957,Z489,Z489⟩,⟨Z1449,(R Z6552 u28 28),Z1449,Z1449⟩,⟨(R u43 Z2250 43),Z7513,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3082⟩,⟨⟨(R u26 Z894 26),(R (R Z5272 u15 15) u79 79),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1731,Z6851,Z1731,Z1731⟩,⟨(R u49 Z2524 49),(R (R Z7672 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1111,(R Z5576 u87 87),Z1111,Z1111⟩,⟨Z1976,(R (R Z7036 u64 64) u128 128),Z1976,Z1976⟩,Z2750⟩,⟨⟨(R u65 Z231 65),Z4354,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1242,(R (R Z6168 u64 64) u128 128),Z1242,Z1242⟩,⟨(R Z2100 u72 72),Z7417,(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2882⟩,⟨⟨Z565,Z5032,Z565,Z565⟩,⟨(R u29 Z1489 29),(R (R Z6650 u64 64) u128 128),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u45 Z2309 45),Z7574,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R Z984 u87 87),(R (R Z5291 u15 15) u79 79),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1782,Z6893,Z1782,Z1782⟩,⟨(R u113 Z2557 113),(R (R Z7704 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1134,Z5765,Z1134,Z1134⟩,⟨Z2021,Z7190,Z2021,Z2021⟩,Z2776⟩,⟨⟨(R u8 Z310 8),Z4570,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u26 Z1315 26),Z6320,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2204 u110 110),(R Z7444 u28 28),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R u26 Z2956 26)⟩,⟨⟨(R u80 Z608 80),(R (R Z5210 u15 15) u79 79),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1579,Z6725,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7604 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z1016,Z5324,Z1016,Z1016⟩,⟨Z1856,Z6938,Z1856,Z1856⟩,⟨Z2628,(R (R (R Z7765 u28 28) u64 64) u128 128),Z2628,Z2628⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4207 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1153,Z5819,Z1153,Z1153⟩,⟨Z2052,Z7234,Z2052,Z2052⟩,Z2819⟩,⟨⟨(R u8 Z372 8),(R (R Z4921 u15 15) u79 79),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1394,(R (R Z6448 u64 64) u128 128),Z1394,Z1394⟩,⟨(R u107 Z2233 107),Z7475,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u78 Z714 78),(R (R (R Z5230 u15 15) u79 79) u87 87),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z6805 u64 64) u128 128),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2506 113),Z7638,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3335⟩,⟨⟨Z1033,Z5399,Z1033,Z1033⟩,⟨Z1880,(R Z6972 u28 28),Z1880,Z1880⟩,⟨Z2664,(R (R Z7802 u64 64) u128 128),Z2664,Z2664⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1099,Z5494,Z1099,Z1099⟩,⟨Z1956,(R (R Z7008 u64 64) u128 128),Z1956,Z1956⟩,⟨(R u49 Z2700 49),(R (R Z7842 u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z190 u72 72),Z4266,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1212,Z6068,Z1212,Z1212⟩,⟨Z2078,(R (R Z7292 u64 64) u128 128),Z2078,Z2078⟩,Z2859⟩,⟨⟨Z500,Z5001,Z500,Z500⟩,⟨Z1459,(R (R (R Z6568 u28 28) u64 64) u128 128),Z1459,Z1459⟩,⟨(R u107 Z2270 107),(R Z7526 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3094⟩,⟨⟨(R Z930 u90 90),(R (R Z5277 u15 15) u79 79),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1756,Z6858,Z1756,Z1756⟩,⟨(R u49 Z2528 49),(R (R Z7684 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1115,Z5693,Z1115,Z1115⟩,⟨Z1985,(R (R Z7081 u64 64) u128 128),Z1985,Z1985⟩,(R Z2759 u62 62)⟩,⟨⟨(R u65 Z239 65),(R Z4392 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z6202,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7424 u28 28),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2890 u128 128)⟩,⟨⟨(R Z589 u28 28),(R (R Z5193 u15 15) u79 79),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u29 Z1521 29),(R (R Z6686 u64 64) u128 128),(R u29 Z1521 29),(R u29 Z1521 29)⟩,⟨(R u109 Z2321 109),Z7580,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u126 Z3191 126)⟩,⟨⟨Z989,(R (R Z5295 u15 15) u79 79),Z989,Z989⟩,⟨(R u107 Z1818 107),Z6904,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2579 49),(R (R Z7711 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4062,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1138,Z5778,Z1138,Z1138⟩,⟨Z2032,Z7196,Z2032,Z2032⟩,Z2783⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z4608,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R u26 Z1325 26),Z6336,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2214 43),(R Z7451 u28 28),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u126 Z2978 126)⟩,⟨⟨Z615,(R (R Z5215 u15 15) u79 79),Z615,Z615⟩,⟨(R u29 Z1587 29),(R (R Z6747 u64 64) u128 128),(R u29 Z1587 29),(R u29 Z1587 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7613,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3258 u128 128)⟩,⟨⟨Z1020,(R Z5335 u87 87),Z1020,Z1020⟩,⟨Z1863,(R (R Z6958 u64 64) u128 128),Z1863,Z1863⟩,⟨Z2645,Z7777,Z2645,Z2645⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4220 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1160,Z5842,Z1160,Z1160⟩,⟨(R u8 Z2056 8),Z7242,(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2834⟩,⟨⟨Z406,(R (R Z4927 u15 15) u79 79),Z406,Z406⟩,⟨Z1403,Z6458,Z1403,Z1403⟩,⟨(R u107 Z2237 107),(R (R Z7485 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z5248 u15 15) u79 79),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u80 Z1654 80),(R (R Z6817 u64 64) u128 128),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u113 Z2510 113),(R Z7647 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3372⟩,⟨⟨Z1038,(R Z5422 u87 87),Z1038,Z1038⟩,⟨Z1884,Z6976,Z1884,Z1884⟩,⟨Z2669,(R (R Z7807 u64 64) u128 128),Z2669,Z2669⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1103,(R Z5542 u87 87),Z1103,Z1103⟩,⟨Z1965,(R (R Z7021 u64 64) u128 128),Z1965,Z1965⟩,⟨(R u113 Z2714 113),(R (R Z7850 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z194,Z4296,Z194,Z194⟩,⟨(R u8 Z1217 8),Z6090,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2086,Z7405,Z2086,Z2086⟩,Z2867⟩,⟨⟨(R u43 Z521 43),Z5015,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1465 u90 90),Z6586,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u107 Z2274 107),(R (R Z7560 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z934 u90 90),(R (R Z5281 u15 15) u79 79),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1771,Z6869,Z1771,Z1771⟩,⟨(R u113 Z2549 113),(R Z7689 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1125,Z5755,Z1125,Z1125⟩,⟨(R Z1993 u110 110),(R (R Z7117 u64 64) u128 128),(R Z1993 u110 110),(R Z1993 u110 110)⟩,Z2764⟩,⟨⟨(R u8 Z263 8),(R Z4406 u87 87),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u26 Z1258 26),Z6300,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2175,(R (R Z7433 u64 64) u128 128),Z2175,Z2175⟩,(R u113 Z2921 113)⟩,⟨⟨Z593,(R (R Z5199 u15 15) u79 79),Z593,Z593⟩,⟨(R u126 Z1560 126),(R (R Z6708 u64 64) u128 128),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u109 Z2325 109),(R Z7588 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩,⟨⟨Z995,(R (R Z5300 u15 15) u79 79),Z995,Z995⟩,⟨(R u107 Z1830 107),Z6910,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2604 113),(R (R Z7731 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4194 u15 15) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1144,Z5789,Z1144,Z1144⟩,⟨Z2043,(R (R Z7214 u64 64) u128 128),Z2043,Z2043⟩,Z2796⟩,⟨⟨(R u8 Z356 8),Z4636,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1383 u28 28),(R Z6364 u28 28),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2224 43),Z7457,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u126 Z2989 126)⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R (R Z5219 u15 15) u79 79),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R (R Z1620 u87 87) u93 93),Z6781,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7619,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3263⟩,⟨⟨Z1025,Z5374,Z1025,Z1025⟩,⟨Z1870,Z6962,Z1870,Z1870⟩,⟨Z2649,(R (R Z7786 u64 64) u128 128),Z2649,Z2649⟩,Z3675⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R Z4229 u15 15) u79 79),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1164,Z5972,Z1164,Z1164⟩,⟨Z2060,(R Z7249 u28 28),Z2060,Z2060⟩,(R Z2838 u87 87)⟩,⟨⟨(R u65 Z446 65),(R (R Z4931 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,Z6476,Z1410,Z1410⟩,⟨(R u107 Z2241 107),(R (R Z7500 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5253 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1662,Z6825,Z1662,Z1662⟩,⟨(R u113 Z2514 113),Z7656,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3392⟩,⟨⟨Z1046,(R Z5430 u87 87),Z1046,Z1046⟩,⟨Z1888,Z6983,Z1888,Z1888⟩,⟨Z2673,Z7812,Z2673,Z2673⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3821,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1107,(R Z5547 u87 87),Z1107,Z1107⟩,⟨Z1970,Z7027,Z1970,Z1970⟩,(R u113 Z2725 113)⟩,⟨⟨(R u65 Z221 65),Z4322,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u8 Z1221 8),Z6126,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2096,Z7412,Z2096,Z2096⟩,Z2873⟩,⟨⟨(R u107 Z548 107),Z5022,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u29 Z1471 29),(R (R Z6599 u64 64) u128 128),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u107 Z2278 107),(R Z7568 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u45 Z3117 45)⟩,⟨⟨Z970,(R (R Z5286 u15 15) u79 79),Z970,Z970⟩,⟨Z1778,(R (R Z6877 u64 64) u128 128),Z1778,Z1778⟩,⟨(R u113 Z2553 113),Z7697,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1130,Z5760,Z1130,Z1130⟩,⟨Z2006,Z7160,Z2006,Z2006⟩,(R u126 Z2771 126)⟩,⟨⟨(R u78 Z290 78),(R Z4420 u87 87),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z6312 u28 28),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2195,Z7438,Z2195,Z2195⟩,Z2942⟩,⟨⟨(R u80 Z602 80),(R (R Z5203 u15 15) u79 79),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u29 Z1573 29),Z6719,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u45 Z2330 45),Z7598,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3211⟩,⟨⟨Z1002,(R (R Z5306 u15 15) u79 79),Z1002,Z1002⟩,⟨Z1849,Z6934,Z1849,Z1849⟩,⟨(R u113 Z2614 113),(R (R (R Z7747 u28 28) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4199 u15 15) u79 79) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1149,Z5797,Z1149,Z1149⟩,⟨Z2048,(R (R Z7226 u64 64) u128 128),Z2048,Z2048⟩,Z2810⟩,⟨⟨(R u8 Z363 8),Z4696,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1390,Z6416,Z1390,Z1390⟩,⟨(R u107 Z2228 107),Z7464,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u78 Z705 78),(R (R (R Z5226 u15 15) u79 79) u87 87),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1625,(R (R Z6792 u64 64) u128 128),Z1625,Z1625⟩,⟨(R (R Z2482 u110 110) u128 128),(R (R Z7631 u64 64) u128 128),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,Z3322⟩,⟨⟨Z1029,Z5382,Z1029,Z1029⟩,⟨Z1876,Z6967,Z1876,Z1876⟩,⟨Z2660,(R (R Z7795 u64 64) u128 128),Z2660,Z2660⟩,Z3686⟩⟩,⟨⟨⟨Z165,(R (R Z4236 u15 15) u79 79),Z165,Z165⟩,⟨Z1201,Z6018,Z1201,Z1201⟩,⟨(R u8 Z2064 8),Z7257,(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2843⟩,⟨⟨Z463,(R (R Z4936 u15 15) u79 79),Z463,Z463⟩,⟨Z1445,Z6498,Z1445,Z1445⟩,⟨(R u43 Z2246 43),Z7507,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5268 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6839 u28 28),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),Z7663,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3432⟩,⟨⟨(R (R Z1090 u87 87) u93 93),Z5476,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u45 Z1899 45),(R Z6992 u28 28),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2677,Z7818,Z2677,Z2677⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1096,Z5487,Z1096,Z1096⟩,⟨Z1939,Z7004,Z1939,Z1939⟩,⟨(R u49 Z2682 49),Z7834,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z187,(R (R Z4250 u15 15) u79 79),Z187,Z187⟩,⟨(R u8 Z1209 8),(R Z6062 u28 28),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2069 8),(R (R Z7282 u64 64) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2852⟩,⟨⟨(R u78 Z492 78),Z4960,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1456,(R Z6554 u28 28),Z1456,Z1456⟩,⟨(R u43 Z2251 43),Z7514,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3087⟩,⟨⟨Z906,(R (R Z5273 u15 15) u79 79),Z906,Z906⟩,⟨Z1742,Z6853,Z1742,Z1742⟩,⟨(R u49 Z2525 49),(R (R Z7677 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1112,(R Z5577 u87 87),Z1112,Z1112⟩,⟨Z1979,Z7041,Z1979,Z1979⟩,(R Z2755 u62 62)⟩,⟨⟨(R u65 Z232 65),Z4358,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1245,Z6174,Z1245,Z1245⟩,⟨(R Z2101 u72 72),Z7419,(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2885⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5042,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u29 Z1490 29),(R (R Z6669 u64 64) u128 128),(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u45 Z2312 45),Z7576,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z985 u87 87),(R (R Z5292 u15 15) u79 79),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u43 Z1789 43),Z6895,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2558 113),Z7705,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1135,Z5769,Z1135,Z1135⟩,⟨Z2025,Z7191,Z2025,Z2025⟩,(R u126 Z2777 126)⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z4592,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R u26 Z1316 26),Z6326,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2206 u110 110),(R Z7445 u28 28),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R u26 Z2961 26)⟩,⟨⟨(R u80 Z609 80),(R (R Z5212 u15 15) u79 79),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1581,(R (R Z6730 u64 64) u128 128),Z1581,Z1581⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7608,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3237⟩,⟨⟨Z1017,(R Z5330 u87 87),Z1017,Z1017⟩,⟨Z1858,Z6941,Z1858,Z1858⟩,⟨Z2633,(R (R (R Z7768 u28 28) u64 64) u128 128),Z2633,Z2633⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4208 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1154,Z5828,Z1154,Z1154⟩,⟨(R u8 Z2053 8),(R (R Z7237 u64 64) u128 128),(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2821⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4922 u15 15) u79 79),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1395,Z6450,Z1395,Z1395⟩,⟨(R u107 Z2234 107),(R (R Z7478 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R (R u78 Z722 78) u110 110),(R (R (R Z5231 u15 15) u79 79) u87 87),(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6811,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z7639,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3337⟩,⟨⟨Z1034,Z5402,Z1034,Z1034⟩,⟨Z1881,Z6973,Z1881,Z1881⟩,⟨Z2665,Z7803,Z2665,Z2665⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1100,Z5503,Z1100,Z1100⟩,⟨Z1959,Z7012,Z1959,Z1959⟩,⟨(R u113 Z2708 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z191,Z4276,Z191,Z191⟩,⟨(R u8 Z1213 8),Z6070,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2080,Z7399,Z2080,Z2080⟩,(R Z2864 u64 64)⟩,⟨⟨(R u78 Z503 78),Z5012,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1460 u90 90),Z6572,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2271 107),(R (R (R Z7530 u28 28) u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3098⟩,⟨⟨(R Z931 u90 90),(R (R Z5278 u15 15) u79 79),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1768,(R (R Z6862 u64 64) u128 128),Z1768,Z1768⟩,⟨(R u49 Z2529 49),(R (R Z7686 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1122,Z5697,Z1122,Z1122⟩,⟨Z1988,Z7095,Z1988,Z1988⟩,(R Z2760 u62 62)⟩,⟨⟨Z244,(R Z4398 u87 87),Z244,Z244⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z6230 u64 64) u128 128),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7425,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2891 u128 128)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (R Z5194 u15 15) u79 79) u87 87),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u29 (R u26 Z1524 26) 29),(R (R Z6688 u64 64) u128 128),(R u29 (R u26 Z1524 26) 29),(R u29 (R u26 Z1524 26) 29)⟩,⟨(R u109 Z2322 109),Z7583,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u126 Z3193 126)⟩,⟨⟨Z990,(R (R Z5297 u15 15) u79 79),Z990,Z990⟩,⟨(R u107 Z1819 107),Z6905,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2588 49),Z7719,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4102,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1140,Z5782,Z1140,Z1140⟩,⟨Z2035,Z7200,Z2035,Z2035⟩,Z2787⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z4618,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u26 Z1326 26),(R (R Z6346 u64 64) u128 128),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2218 43),(R (R (R Z7452 u28 28) u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u126 Z2983 126)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5216 u15 15) u79 79),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1590,Z6752,Z1590,Z1590⟩,⟨Z2435,Z7614,Z2435,Z2435⟩,(R Z3260 u128 128)⟩,⟨⟨Z1021,(R Z5336 u87 87),Z1021,Z1021⟩,⟨Z1864,Z6959,Z1864,Z1864⟩,⟨Z2646,(R (R Z7781 u64 64) u128 128),Z2646,Z2646⟩,Z3660⟩⟩,⟨⟨⟨Z139,(R (R Z4222 u15 15) u79 79),Z139,Z139⟩,⟨Z1161,Z5843,Z1161,Z1161⟩,⟨Z2057,Z7246,Z2057,Z2057⟩,(R Z2835 u87 87)⟩,⟨⟨(R u1 Z414 1),(R (R Z4928 u15 15) u79 79),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,Z6460,Z1407,Z1407⟩,⟨(R u107 Z2238 107),(R (R Z7487 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u79 79) 80),(R (R Z5249 u15 15) u79 79),(R u80 (R (R Z828 u72 72) u79 79) 80),(R u80 (R (R Z828 u72 72) u79 79) 80)⟩,⟨Z1656,Z6818,Z1656,Z1656⟩,⟨(R u113 Z2511 113),(R Z7648 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3375⟩,⟨⟨Z1039,(R Z5423 u87 87),Z1039,Z1039⟩,⟨Z1885,Z6978,Z1885,Z1885⟩,⟨Z2670,Z7808,Z2670,Z2670⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1104,(R Z5543 u87 87),Z1104,Z1104⟩,⟨Z1966,Z7023,Z1966,Z1966⟩,⟨(R u113 Z2718 113),(R (R Z7851 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4310,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u8 Z1218 8),(R (R Z6098 u64 64) u128 128),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2087,Z7406,Z2087,Z2087⟩,Z2869⟩,⟨⟨(R u43 Z522 43),Z5017,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u29 Z1467 29),Z6588,(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u107 Z2275 107),(R (R Z7565 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3103 u128 128)⟩,⟨⟨Z958,(R (R Z5282 u15 15) u79 79),Z958,Z958⟩,⟨Z1772,Z6870,Z1772,Z1772⟩,⟨(R u113 Z2550 113),(R Z7693 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1126,Z5756,Z1126,Z1126⟩,⟨(R Z1994 u110 110),(R (R Z7127 u64 64) u128 128),(R Z1994 u110 110),(R Z1994 u110 110)⟩,(R u126 Z2768 126)⟩,⟨⟨(R Z272 u14 14),(R Z4410 u87 87),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R Z1301 u90 90) u93 93),Z6302,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2176,(R Z7434 u28 28),Z2176,Z2176⟩,(R u113 Z2928 113)⟩,⟨⟨(R u80 Z596 80),(R (R Z5200 u15 15) u79 79),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u126 (R u78 Z1561 78) 126),(R (R Z6710 u64 64) u128 128),(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨(R u109 Z2326 109),(R Z7589 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R u126 (R Z3208 u110 110) 126) u128 128)⟩,⟨⟨Z996,(R (R Z5302 u15 15) u79 79),Z996,Z996⟩,⟨Z1833,Z6913,Z1833,Z1833⟩,⟨(R u113 Z2605 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4196 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1145,Z5791,Z1145,Z1145⟩,⟨Z2044,Z7215,Z2044,Z2044⟩,Z2797⟩,⟨⟨(R u8 Z357 8),Z4656,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1387,Z6384,Z1387,Z1387⟩,⟨(R u43 Z2225 43),Z7459,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z2996 u90 90)⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R (R Z5221 u15 15) u79 79),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R (R Z1621 u79 79) u93 93),Z6784,(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7622 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3317⟩,⟨⟨Z1026,Z5375,Z1026,Z1026⟩,⟨Z1873,Z6963,Z1873,Z1873⟩,⟨Z2650,Z7787,Z2650,Z2650⟩,Z3680⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z4230 u15 15) u79 79),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1165,Z5976,Z1165,Z1165⟩,⟨Z2061,(R Z7253 u28 28),Z2061,Z2061⟩,(R Z2839 u87 87)⟩,⟨⟨(R u65 Z449 65),(R (R Z4932 u15 15) u79 79),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1411,Z6478,Z1411,Z1411⟩,⟨(R u43 Z2243 43),Z7501,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3047⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5254 u15 15) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1663 80),(R (R Z6828 u64 64) u128 128),(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u113 Z2515 113),Z7658,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3395⟩,⟨⟨Z1065,Z5451,Z1065,Z1065⟩,⟨Z1889,Z6984,Z1889,Z1889⟩,⟨Z2674,(R (R Z7814 u64 64) u128 128),Z2674,Z2674⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3825,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,(R Z5566 u87 87),Z1108,Z1108⟩,⟨Z1972,(R (R Z7030 u64 64) u128 128),Z1972,Z1972⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z225 65),Z4334,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1223,Z6134,Z1223,Z1223⟩,⟨(R Z2097 u72 72),(R Z7413 u28 28),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2876⟩,⟨⟨(R u107 Z554 107),Z5023,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u29 Z1472 29),(R (R Z6600 u64 64) u128 128),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2299 45),Z7569,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z971,(R (R Z5287 u15 15) u79 79),Z971,Z971⟩,⟨Z1779,(R (R Z6880 u64 64) u128 128),Z1779,Z1779⟩,⟨(R u113 Z2554 113),Z7699,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1131,Z5761,Z1131,Z1131⟩,⟨Z2017,(R (R Z7162 u64 64) u128 128),Z2017,Z2017⟩,Z2773⟩,⟨⟨(R u78 Z293 78),Z4476,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u26 Z1312 26),Z6314,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2201,Z7440,Z2201,Z2201⟩,Z2946⟩,⟨⟨(R u80 Z603 80),(R (R Z5204 u15 15) u79 79),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u29 Z1574 29),Z6722,(R u29 Z1574 29),(R u29 Z1574 29)⟩,⟨(R u45 Z2331 45),Z7599,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1005,(R (R Z5307 u15 15) u79 79),Z1005,Z1005⟩,⟨Z1850,Z6935,Z1850,Z1850⟩,⟨(R u113 Z2616 113),(R (R (R Z7753 u28 28) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4200 u15 15) u79 79) u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1150,Z5798,Z1150,Z1150⟩,⟨Z2049,(R Z7228 u28 28),Z2049,Z2049⟩,Z2815⟩,⟨⟨(R u8 Z365 8),Z4698,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1391,Z6426,Z1391,Z1391⟩,⟨(R u107 Z2229 107),(R (R Z7467 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R (R Z5227 u15 15) u79 79) u87 87),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1627,Z6794,Z1627,Z1627⟩,⟨(R u49 Z2490 49),(R (R Z7632 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3325⟩,⟨⟨Z1030,Z5384,Z1030,Z1030⟩,⟨Z1877,Z6969,Z1877,Z1877⟩,⟨Z2661,(R (R Z7796 u64 64) u128 128),Z2661,Z2661⟩,Z3688⟩⟩,⟨⟨⟨Z175,(R (R Z4238 u15 15) u79 79),Z175,Z175⟩,⟨Z1203,(R (R Z6026 u64 64) u128 128),Z1203,Z1203⟩,⟨(R u8 Z2065 8),Z7259,(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2844⟩,⟨⟨(R u26 Z469 26),Z4945,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1446,Z6502,Z1446,Z1446⟩,⟨(R u43 Z2247 43),Z7508,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5269 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z6847 u28 28) u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2519 113),Z7664,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3433⟩,⟨⟨(R Z1091 u87 87),Z5477,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1918 109),(R Z6997 u28 28),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2678,Z7819,Z2678,Z2678⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1097,Z5489,Z1097,Z1097⟩,⟨Z1943,Z7005,Z1943,Z1943⟩,⟨(R u49 Z2688 49),(R (R Z7836 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z188 u72 72),(R (R Z4252 u15 15) u79 79),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1210,(R Z6064 u28 28),Z1210,Z1210⟩,⟨Z2076,(R (R Z7286 u64 64) u128 128),Z2076,Z2076⟩,Z2853⟩,⟨⟨(R u78 Z496 78),Z4961,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1457,(R Z6556 u28 28),Z1457,Z1457⟩,⟨(R u43 Z2252 43),Z7517,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3092⟩,⟨⟨Z921,(R (R Z5274 u15 15) u79 79),Z921,Z921⟩,⟨Z1754,(R (R Z6855 u64 64) u128 128),Z1754,Z1754⟩,⟨(R u49 Z2526 49),Z7678,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3489⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z1113,(R Z5580 u87 87),Z1113,Z1113⟩,⟨Z1981,Z7047,Z1981,Z1981⟩,(R Z2756 u62 62)⟩,⟨⟨(R u65 Z233 65),(R Z4382 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1248 u72 72) u87 87),Z6190,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7422 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2887 u128 128)⟩,⟨⟨(R Z587 u16 16),Z5047,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1519,(R (R Z6670 u64 64) u128 128),Z1519,Z1519⟩,⟨(R u109 Z2319 109),(R (R Z7577 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z986,(R (R Z5293 u15 15) u79 79),Z986,Z986⟩,⟨(R u43 Z1792 43),Z6898,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2575,Z7707,Z2575,Z2575⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4054 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1136,Z5770,Z1136,Z1136⟩,⟨Z2026,(R Z7192 u28 28),Z2026,Z2026⟩,(R u126 Z2778 126)⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z4596,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R u26 Z1317 26),Z6328,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2212 43),(R Z7448 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u26 Z2962 26)⟩,⟨⟨(R u80 Z610 80),(R (R Z5213 u15 15) u79 79),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u29 Z1583 29),Z6736,(R u29 Z1583 29),(R u29 Z1583 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7611 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3252⟩,⟨⟨Z1018,(R Z5332 u87 87),Z1018,Z1018⟩,⟨Z1859,Z6942,Z1859,Z1859⟩,⟨Z2639,(R (R Z7775 u64 64) u128 128),Z2639,Z2639⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4214 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1155,Z5834,Z1155,Z1155⟩,⟨Z2054,(R Z7238 u28 28),Z2054,Z2054⟩,Z2827⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R (R Z4923 u15 15) u79 79) u87 87),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1397,(R Z6454 u28 28),Z1397,Z1397⟩,⟨(R u107 Z2235 107),Z7479,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R (R Z5232 u15 15) u79 79) u87 87),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6812,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z7642 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3339⟩,⟨⟨Z1035,Z5408,Z1035,Z1035⟩,⟨Z1882,Z6974,Z1882,Z1882⟩,⟨Z2666,Z7804,Z2666,Z2666⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1101,Z5505,Z1101,Z1101⟩,⟨Z1962,Z7014,Z1962,Z1962⟩,⟨(R u113 Z2712 113),(R (R Z7847 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z192 u72 72),Z4292,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u8 Z1215 8),Z6072,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2081,(R Z7401 u28 28),Z2081,Z2081⟩,(R Z2865 u64 64)⟩,⟨⟨(R Z509 u90 90),Z5013,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1461 u90 90),Z6578,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u107 Z2272 107),(R (R Z7538 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3099 u128 128)⟩,⟨⟨Z932,(R (R Z5279 u15 15) u79 79),Z932,Z932⟩,⟨Z1769,Z6865,Z1769,Z1769⟩,⟨(R u49 Z2530 49),(R (R Z7687 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1123,Z5701,Z1123,Z1123⟩,⟨(R Z1990 u110 110),Z7110,(R Z1990 u110 110),(R Z1990 u110 110)⟩,(R u126 Z2762 126)⟩,⟨⟨Z247,(R Z4400 u87 87),Z247,Z247⟩,⟨(R Z1253 u72 72),(R (R Z6232 u64 64) u128 128),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7429,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2892 u128 128)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5196 u15 15) u79 79),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u26 Z1530 26),(R (R Z6698 u64 64) u128 128),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2323 109),Z7584,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u126 Z3202 126)⟩,⟨⟨Z992,(R (R Z5298 u15 15) u79 79),Z992,Z992⟩,⟨(R u107 Z1827 107),Z6908,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),(R (R Z7722 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3614⟩⟩,⟨⟨⟨Z87,(R (R Z4190 u15 15) u79 79),Z87,Z87⟩,⟨Z1142,Z5783,Z1142,Z1142⟩,⟨Z2038,(R (R Z7201 u64 64) u128 128),Z2038,Z2038⟩,Z2789⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4620,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u26 Z1327 26),(R (R Z6348 u64 64) u128 128),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2222 43),Z7455,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u126 Z2984 126)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5217 u15 15) u79 79),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1605,(R (R Z6763 u64 64) u128 128),Z1605,Z1605⟩,⟨(R Z2456 u64 64),(R (R Z7617 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3261 u128 128)⟩,⟨⟨Z1022,(R Z5339 u87 87),Z1022,Z1022⟩,⟨Z1866,Z6960,Z1866,Z1866⟩,⟨Z2647,Z7782,Z2647,Z2647⟩,Z3672⟩⟩,⟨⟨⟨Z141,(R (R Z4224 u15 15) u79 79),Z141,Z141⟩,⟨Z1162,Z5846,Z1162,Z1162⟩,⟨(R u8 Z2058 8),(R (R Z7247 u64 64) u128 128),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R Z2836 u87 87)⟩,⟨⟨(R u65 Z434 65),(R (R Z4929 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,Z6462,Z1408,Z1408⟩,⟨(R u107 Z2239 107),(R (R Z7488 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z830,(R (R Z5250 u15 15) u79 79),Z830,Z830⟩,⟨(R u80 Z1657 80),Z6821,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u113 Z2512 113),(R (R (R Z7651 u28 28) u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3378⟩,⟨⟨Z1040,(R Z5425 u87 87),Z1040,Z1040⟩,⟨Z1886,Z6980,Z1886,Z1886⟩,⟨Z2671,Z7809,Z2671,Z2671⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1105,(R Z5544 u87 87),Z1105,Z1105⟩,⟨Z1967,Z7024,Z1967,Z1967⟩,(R u113 Z2719 113)⟩,⟨⟨(R u1 Z200 1),Z4312,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1219,(R (R Z6100 u64 64) u128 128),Z1219,Z1219⟩,⟨Z2089,(R (R Z7410 u64 64) u128 128),Z2089,Z2089⟩,Z2870⟩,⟨⟨(R u107 Z542 107),Z5018,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u29 Z1468 29),(R (R Z6597 u64 64) u128 128),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u107 Z2276 107),(R (R Z7566 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3104 u128 128)⟩,⟨⟨Z959,(R (R Z5284 u15 15) u79 79),Z959,Z959⟩,⟨Z1775,(R (R Z6873 u64 64) u128 128),Z1775,Z1775⟩,⟨(R u113 Z2551 113),(R Z7695 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1127,Z5757,Z1127,Z1127⟩,⟨(R Z1995 u110 110),(R (R Z7144 u64 64) u128 128),(R Z1995 u110 110),(R Z1995 u110 110)⟩,(R u126 Z2769 126)⟩,⟨⟨(R u78 Z281 78),(R Z4412 u87 87),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R (R Z1302 u90 90) u93 93),Z6304,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2177,Z7435,Z2177,Z2177⟩,(R u113 Z2934 113)⟩,⟨⟨(R u80 Z597 80),(R (R Z5201 u15 15) u79 79),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u126 (R u78 Z1565 78) 126),Z6713,(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u109 Z2327 109),(R Z7593 u28 28),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u126 (R Z3209 u110 110) 126)⟩,⟨⟨Z999,(R (R Z5303 u15 15) u79 79),Z999,Z999⟩,⟨Z1837,(R (R Z6916 u64 64) u128 128),Z1837,Z1837⟩,⟨(R u113 Z2612 113),(R Z7739 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4197 u15 15) u79 79) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1146,Z5792,Z1146,Z1146⟩,⟨Z2046,Z7218,Z2046,Z2046⟩,Z2807⟩,⟨⟨(R u8 Z359 8),Z4674,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1388,(R (R Z6400 u64 64) u128 128),Z1388,Z1388⟩,⟨(R u107 Z2226 107),(R (R Z7460 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2999⟩,⟨⟨(R u78 Z702 78),(R (R (R Z5223 u15 15) u79 79) u87 87),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u93 93),Z6785,(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7626 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3318⟩,⟨⟨Z1027,Z5377,Z1027,Z1027⟩,⟨Z1874,Z6964,Z1874,Z1874⟩,⟨Z2651,(R (R Z7790 u64 64) u128 128),Z2651,Z2651⟩,Z3683⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4232 u15 15) u79 79),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1166,Z5984,Z1166,Z1166⟩,⟨(R u8 Z2062 8),(R Z7255 u28 28),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2840⟩,⟨⟨Z455,(R (R Z4933 u15 15) u79 79),Z455,Z455⟩,⟨Z1412,(R (R Z6490 u64 64) u128 128),Z1412,Z1412⟩,⟨(R u43 Z2244 43),(R Z7502 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3052⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5255 u15 15) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1668 80),Z6834,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2516 113),(R (R Z7659 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3397⟩,⟨⟨Z1078,Z5473,Z1078,Z1078⟩,⟨Z1890,Z6988,Z1890,Z1890⟩,⟨Z2675,(R (R Z7816 u64 64) u128 128),Z2675,Z2675⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3828,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1109,(R Z5567 u87 87),Z1109,Z1109⟩,⟨Z1973,(R (R Z7033 u64 64) u128 128),Z1973,Z1973⟩,Z2731⟩,⟨⟨(R u65 Z226 65),Z4338,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1238,Z6158,Z1238,Z1238⟩,⟨(R Z2098 u72 72),Z7414,(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2878⟩,⟨⟨(R u107 Z558 107),Z5028,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1473 29),Z6612,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2300 45),Z7570,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z982,(R (R Z5288 u15 15) u79 79),Z982,Z982⟩,⟨Z1780,(R (R Z6883 u64 64) u128 128),Z1780,Z1780⟩,⟨(R u113 Z2555 113),Z7700,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1132,Z5763,Z1132,Z1132⟩,⟨Z2018,(R (R Z7166 u64 64) u128 128),Z2018,Z2018⟩,(R u126 Z2774 126)⟩,⟨⟨(R Z296 u72 72),Z4482,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u26 Z1313 26),Z6316,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2202 u110 110),Z7442,(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z2949⟩,⟨⟨Z605,(R (R Z5207 u15 15) u79 79),Z605,Z605⟩,⟨(R u29 Z1576 29),Z6723,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 Z2334 45),Z7601,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1008,(R (R Z5309 u15 15) u79 79),Z1008,Z1008⟩,⟨Z1851,(R Z6936 u28 28),Z1851,Z1851⟩,⟨(R u113 Z2617 113),(R (R (R Z7758 u28 28) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4205 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1151,Z5807,Z1151,Z1151⟩,⟨Z2050,Z7229,Z2050,Z2050⟩,Z2816⟩,⟨⟨(R u8 Z366 8),Z4706,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1392,Z6428,Z1392,Z1392⟩,⟨(R u107 Z2230 107),(R (R Z7473 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u43 Z3015 43)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R (R Z5228 u15 15) u79 79) u87 87),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R (R Z1646 u16 16) u28 28),Z6795,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u49 Z2495 49),(R Z7633 u28 28),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3327⟩,⟨⟨Z1031,Z5386,Z1031,Z1031⟩,⟨Z1878,(R (R Z6970 u64 64) u128 128),Z1878,Z1878⟩,⟨Z2662,Z7797,Z2662,Z2662⟩,Z3707⟩⟩,⟨⟨⟨Z176,(R (R Z4240 u15 15) u79 79),Z176,Z176⟩,⟨(R u8 Z1204 8),(R (R Z6028 u64 64) u128 128),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2066,Z7263,Z2066,Z2066⟩,Z2846⟩,⟨⟨(R u26 Z475 26),Z4946,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1447,(R (R Z6530 u64 64) u128 128),Z1447,Z1447⟩,⟨(R u43 Z2248 43),(R (R Z7511 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5270 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6849,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z7666 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3434⟩,⟨⟨(R Z1093 u93 93),Z5478,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u109 Z1925 109),(R (R (R Z7000 u28 28) u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2679,(R (R Z7822 u64 64) u128 128),Z2679,Z2679⟩,Z3769⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26731 ok26731)
