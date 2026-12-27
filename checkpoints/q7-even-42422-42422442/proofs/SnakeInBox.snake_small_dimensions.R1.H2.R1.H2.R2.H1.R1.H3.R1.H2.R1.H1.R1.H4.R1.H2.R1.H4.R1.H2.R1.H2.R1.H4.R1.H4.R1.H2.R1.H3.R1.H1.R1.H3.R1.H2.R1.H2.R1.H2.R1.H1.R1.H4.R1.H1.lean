import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s34789 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162419) (lf 90117) (lf 90117)) (node (lf 10671546511) (lf 954875284275494988) (lf 10671546511) (lf 10671546511)) (node (lf 6912860231) (lf 810734802667208734) (lf 6912860231) (lf 6912860231)) (node (lf 7047258181) (lf 8707800029585975410702) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187370119) (lf 3195235) (lf 110511187370119) (lf 110511187370119)) (node (lf 1342104577679573002) (lf 7379508356586416799760) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 130305886822541) (lf 918833291573428276) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788191944845590604) (lf 7674674293757002055728) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13892706439) (lf 1144021517400522768) (lf 13892706439) (lf 13892706439)) (node (lf 102816485367955) (lf 918828892184739864) (lf 102816485367955) (lf 102816485367955)) (node (lf 1745107) (lf 7822347331036307374138) (lf 1745107) (lf 1745107)) (node (lf 134706416615604) (lf 9003074071839315427408) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 99516071190661) (lf 107214866432040) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622745) (lf 113261241024540) (lf 12416622745) (lf 12416622745)) (node (lf 2056413) (lf 7674476113383164837896) (lf 2056413) (lf 2056413)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 139651063988348) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485861384) (lf 8265096195010743402526) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 7674674278363839266836) (lf 16443547813) (lf 16443547813))) (node (node (lf 9597722763) (lf 3359091) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059301) (lf 7822320286348798918672) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405666967751) (lf 954875282731991116) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826438291535) (lf 1153049059767681072) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10035389090457605750792) (lf 1008889885857439768) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11363716797751741415444) (lf 7600896311467144855576) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9003002017000365523092) (lf 954873080487510088) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7852597305)) (node (node (lf 1253527) (lf 123156846370912) (lf 1253527) (lf 1253527)) (node (lf 1126002723126591642) (lf 954865381221548060) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389369933) (lf 6789194527430081380360) (lf 8389369933) (lf 8389369933)) (lf 3326221))) (node (node (node (lf 11074117765) (lf 3391821) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 900799095143366672) (lf 1368103) (lf 1368103)) (node (lf 7969930299079227113608) (lf 900818886352863272) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 6494001601647080685604) (lf 1908841) (lf 1908841))) (node (node (lf 9887797112474236461066) (lf 3473789) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8707709974640019669132) (lf 83565568294936) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223439) (lf 7600896326860307644468) (lf 6510223439) (lf 6510223439)) (node (lf 7315726417) (lf 8560172056890246201400) (lf 7315726417) (lf 7315726417))) (node (node (lf 14026940553) (lf 98966985670684) (lf 14026940553) (lf 14026940553)) (node (lf 134702591025301) (lf 9371873814539030609944) (lf 134702591025301) (lf 134702591025301)) (node (lf 1630359) (lf 1008922873085821012) (lf 1630359) (lf 1630359)) (lf 17114816755)) (node (node (lf 12416393367) (lf 954862082686738484) (lf 12416393367) (lf 12416393367)) (node (lf 17248493745) (lf 1008919572671741980) (lf 17248493745) (lf 17248493745)) (node (lf 12986944728738600517712) (lf 8707800026287440527368) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522841))) (node (node (node (lf 13356032135) (lf 3359063) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999399) (lf 9371657637358869921808) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710789) (lf 109959484866600) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960523) (lf 140750106165284) (lf 7449960523) (lf 7449960523))) (node (node (lf 1171471) (lf 107212047712272) (lf 1171471) (lf 1171471)) (node (lf 130853696225422) (lf 7526983234382605828120) (lf 130853696225422) (lf 130853696225422)) (node (lf 123709085573321) (lf 8265069185507607035956) (lf 123709085573321) (lf 123709085573321)) (node (lf 8389566579) (lf 1071971073140834384) (lf 8389566579) (lf 8389566579))) (node (node (lf 29139004465171) (lf 107212987236382) (lf 29139004465171) (lf 29139004465171)) (node (lf 12013854871) (lf 86869740339228) (lf 12013854871) (lf 12013854871)) (node (lf 14564368537) (lf 1044936275599712312) (lf 14564368537) (lf 14564368537)) (lf 14093884496544365527102)) (node (node (lf 12550660251) (lf 1008913531397734458) (lf 12550660251) (lf 12550660251)) (node (lf 117111747322053) (lf 86869740421150) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 8781587004781436207116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309861)))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 1106053) (lf 1106053)) (node (lf 1843359) (lf 954876383787122766) (lf 1843359) (lf 1843359)) (node (lf 13893165191) (lf 7822257243650597011486) (lf 13893165191) (lf 13893165191)) (node (lf 7315693605) (lf 1153055654555844622) (lf 7315693605) (lf 7315693605))) (node (node (lf 684626317392527492) (lf 3342691) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10994736881380117200906) (lf 8264952072126085890064) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8707800064226900869260) (lf 1144013272942362676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307833233580) (lf 1153022671488221232) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9346855575561) (lf 94568939978776) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482805) (lf 94568201551896) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 954865383906115642) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 1153051262549065832) (lf 2023543) (lf 2023543))) (node (node (lf 810731505810817156) (lf 123158389325864) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104751532957909018) (lf 139649520484380) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056403) (lf 7674512142180183867400) (lf 2056403) (lf 2056403)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (node (lf 10773348921001831055364) (lf 774702708455309328) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107132035271) (lf 9371954882630858309662) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 936852086518841364) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 3408249) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511141) (lf 918813497142902800) (lf 103915728511141) (lf 103915728511141)) (node (lf 8191291231262545068174) (lf 954876382243618894) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943823) (lf 1062952878098710578) (lf 16040943823) (lf 16040943823))) (node (node (lf 97316511015053) (lf 89620399226904) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702591025331) (lf 9371783742546483036184) (lf 134702591025331) (lf 134702591025331)) (node (lf 729111) (lf 8265069198701746569292) (lf 729111) (lf 729111)) (lf 13872483031964266987576)) (node (node (lf 1237127) (lf 11543740483) (lf 1237127) (lf 1237127)) (node (lf 12685058221) (lf 918844280247222300) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 1153018270757289992) (lf 15101305037) (lf 15101305037)) (lf 3457297))) (node (node (node (lf 13221798021) (lf 3359055) (lf 13221798021) (lf 13221798021)) (node (lf 10847144904496058220550) (lf 1008885487810871312) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262142083443753096) (lf 1008905279020367912) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 860201) (lf 8560081973902582349860) (lf 860201) (lf 860201))) (node (node (lf 112709673787531) (lf 3383707) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040468651) (lf 900803493189877784) (lf 16040468651) (lf 16040468651)) (node (lf 5436448841) (lf 9371783757939645825076) (lf 5436448841) (lf 5436448841)) (node (lf 1657385143260479568) (lf 1153035866164822072) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1204243) (lf 109964249595932) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 1008889887736987672) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288981) (lf 639585919447449608) (lf 6510288981) (lf 6510288981)) (lf 16846250171)) (node (node (lf 101715094446217) (lf 98966986260532) (lf 101715094446217) (lf 101715094446217)) (node (lf 1597507) (lf 116556554731548) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 1153049057083326472) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473693))) (node (node (node (lf 22541666164743) (lf 3391835) (lf 22541666164743) (lf 22541666164743)) (node (lf 57727649128485) (lf 1008885487810969616) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388872717) (lf 112158508154920) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 6789194543922755797030) (lf 16040960235) (lf 16040960235))) (node (node (lf 43432789794823) (lf 878300893047848976) (lf 43432789794823) (lf 43432789794823)) (node (lf 167129056083984) (lf 711652312329994264) (lf 167129056083984) (lf 167129056083984)) (node (lf 123709085556881) (lf 954862085371232308) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389566565) (lf 1071984267280367720) (lf 8389566565) (lf 8389566565))) (node (node (lf 29139004497941) (lf 837759151492251678) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107986675349635222) (lf 102258474024988) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1008925627771322520) (lf 129754989428819) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 141304358985967)) (node (node (lf 1279038238836817932) (lf 1144016568389681187) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111478853765) (lf 918828892587393054) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 1153055654421626892) (lf 1876163) (lf 1876163)) (lf 3227943)))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 1597573) (lf 1597573)) (node (lf 123155906756752) (lf 1008922877850550356) (lf 123155906756752) (lf 123155906756752)) (node (lf 57729796874309) (lf 7822320294045380313118) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 1153011674492731412) (lf 15906709733) (lf 15906709733))) (node (node (lf 900803498022609030) (lf 3162479) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 102815948431499) (lf 7527109330774125920272) (lf 102815948431499) (lf 102815948431499)) (node (lf 1695823) (lf 954865387127341114) (lf 1695823) (lf 1695823)) (node (lf 130307430383788) (lf 1098981674983522352) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 44531361898505) (lf 810731500307120152) (lf 44531361898505) (lf 44531361898505)) (node (lf 29140480991253) (lf 7527082313574408159256) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 1144016568390221882) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523800691)) (node (node (lf 954862087049461892) (lf 107214867365946) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916399648939) (lf 927840484519739420) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956932425629850) (lf 7674584199774221926408) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211529))) (node (node (node (lf 2483200005) (lf 3375433) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 7822104113566684741648) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035269) (lf 109962706092072) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 9002893894868871446548) (lf 16577798375) (lf 16577798375))) (node (node (lf 15944059559947) (lf 3506553) (lf 15944059559947) (lf 15944059559947)) (node (lf 103915460010125) (lf 9371873810140984098832) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 1008922876307046484) (lf 1712209) (lf 1712209)) (node (lf 17114718415) (lf 882808893406216248) (lf 17114718415) (lf 17114718415))) (node (node (lf 14026940559) (lf 1144021517937393688) (lf 14026940559) (lf 14026940559)) (node (lf 99517816152213) (lf 9371846792941266337816) (lf 99517816152213) (lf 99517816152213)) (node (lf 581655) (lf 9371900864724097204300) (lf 581655) (lf 581655)) (lf 8523849851)) (node (node (lf 31337759285257) (lf 837768490630152227) (lf 31337759285257) (lf 31337759285257)) (node (lf 174830805049402) (lf 109959484866588) (lf 174830805049402) (lf 174830805049402)) (node (lf 778319) (lf 8560117987306438590472) (lf 778319) (lf 778319)) (lf 3178773))) (node (node (node (lf 2617319431) (lf 3490127) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663461) (lf 774706006990241808) (lf 26940786663461) (lf 26940786663461)) (node (lf 7181295691) (lf 918836583665713192) (lf 7181295691) (lf 7181295691)) (node (lf 15638249700) (lf 846774597486788644) (lf 15638249700) (lf 15638249700))) (node (node (lf 112711552868493) (lf 3506559) (lf 112711552868493) (lf 112711552868493)) (node (lf 11476983951) (lf 1008889885857382424) (lf 11476983951) (lf 11476983951)) (node (lf 5436448785) (lf 900818889842688052) (lf 5436448785) (lf 5436448785)) (node (lf 7852679219) (lf 1153051259327840312) (lf 7852679219) (lf 7852679219))) (node (node (lf 10134659219) (lf 116561319460892) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 94568603435036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288969) (lf 103365099544612) (lf 6510288969) (lf 6510288969)) (lf 1711436586065756268)) (node (node (lf 1269787) (lf 900822184887869498) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 139646433460252) (lf 1630403) (lf 1630403)) (node (lf 17248821465) (lf 1153019370537369612) (lf 17248821465) (lf 17248821465)) (lf 3408159))) (node (node (node (lf 22541666230281) (lf 3375457) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339370061833) (lf 837764098355052560) (lf 31339370061833) (lf 31339370061833)) (node (lf 100344237589254090412032012) (lf 113258019799080) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 1044938478783889446) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956871) (lf 878304191582781456) (lf 9731956871) (lf 9731956871)) (node (lf 11879686289) (lf 837753097467265048) (lf 11879686289) (lf 11879686289)) (node (lf 941365585509941392) (lf 1144013269855338548) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852564533) (lf 140753327587436) (lf 7852564533) (lf 7852564533))) (node (node (lf 29139004465157) (lf 954870333990141982) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339638497305) (lf 116553870016540) (lf 31339638497305) (lf 31339638497305)) (node (lf 680011) (lf 17181696188) (lf 680011) (lf 680011)) (lf 1153061708850118878)) (node (node (lf 10478164980977407000588) (lf 927851487487967304) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670172896167502018) (lf 94568604205086) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 8560081961807954444302) (lf 1892547) (lf 1892547)) (lf 3162411)))) (node (node (node (node (lf 1204363) (lf 3162431) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 116561319788628) (lf 417827) (lf 417827)) (node (lf 99135754527527676485877828) (lf 918821193724297246) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 6789203541226405904404) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885787659) (lf 3441009) (lf 2885787659) (lf 2885787659)) (node (lf 8633913990596238000266) (lf 837748703850086416) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100948774286038799349235726) (lf 1008916279237279816) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523735143) (lf 8560226095687728234544) (lf 8523735143) (lf 8523735143))) (node (node (lf 44533509398541) (lf 900827138058944536) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325255864357) (lf 810731504132325400) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406084) (lf 7822347338732888768584) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2089207)) (node (node (lf 1677910023) (lf 113262785298510) (lf 1677910023) (lf 1677910023)) (node (lf 1126003273486450858) (lf 1144013269854748700) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 6510321693) (lf 6789149491433807593480) (lf 6510321693) (lf 6510321693)) (lf 3178765))) (node (node (node (lf 10000343173) (lf 3490121) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682631049378) (lf 79167521783824) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128107668971721) (lf 123156845821992) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 9003056024455457079316) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143932933) (lf 3375485) (lf 42333143932933) (lf 42333143932933)) (node (lf 6936768500368374268044) (lf 1008885489690476560) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523155985) (lf 1144037462198173792) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449976881) (lf 1071960077756121144) (lf 7449976881) (lf 7449976881))) (node (node (lf 114908697043081) (lf 10939072540) (lf 114908697043081) (lf 114908697043081)) (node (lf 103916265447573) (lf 9371864807339775852568) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777863) (lf 8265096221399022469198) (lf 1777863) (lf 1777863)) (lf 8523833451)) (node (node (lf 84628054252196339615170568) (lf 927840484519862324) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 17248526521) (lf 1008918473160097820) (lf 17248526521) (lf 17248526521)) (node (lf 1827023) (lf 140750105935880) (lf 1827023) (lf 1827023)) (lf 3408153))) (node (node (node (lf 13355786375) (lf 3424597) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061863) (lf 7526983229984559317008) (lf 31339370061863) (lf 31339370061863)) (node (lf 13758980235) (lf 102262903357480) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 9002839860469435924516) (lf 1925227) (lf 1925227))) (node (node (lf 7527046280383705464964) (lf 878285499884830736) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96768433111182) (lf 774706007527112728) (lf 96768433111182) (lf 96768433111182)) (node (lf 6510223377) (lf 8265060178308352278580) (lf 6510223377) (lf 6510223377)) (node (lf 16443662515) (lf 17181409342) (lf 16443662515) (lf 16443662515))) (node (node (lf 7748434236364146507923) (lf 123158389325852) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416606359) (lf 918821190502694940) (lf 12416606359) (lf 12416606359)) (node (lf 5973286937) (lf 116011094638640) (lf 5973286937) (lf 5973286937)) (lf 1711436585663037532)) (node (node (lf 3959660571) (lf 954865381221548067) (lf 3959660571) (lf 3959660571)) (node (lf 55531042054213) (lf 900806791724859422) (lf 55531042054213) (lf 55531042054213)) (node (lf 876645) (lf 936852085981970444) (lf 876645) (lf 876645)) (lf 3522847))) (node (node (node (lf 79791760533807327459983364) (lf 3490145) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826477860678582308) (lf 1008900884195442704) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 130306155323589) (lf 123153624596520) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 1062952877561839658) (lf 1941613) (lf 1941613))) (node (node (lf 13892722831) (lf 954842291477438480) (lf 13892722831) (lf 13892722831)) (node (lf 11289920812058490978322) (lf 1143997876691861528) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 696403) (lf 9371846811632964010042) (lf 696403) (lf 696403)) (node (lf 112434676543674628493180980) (lf 8707908152260916215888) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83418980840616371454885892) (lf 1144021518340046878) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1405154423310975000) (lf 98967589650460) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1007643) (lf 140751447679056) (lf 1007643) (lf 1007643)) (lf 3162371)) (node (node (lf 10551960965571011592206) (lf 109959484866627) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670172895966150788) (lf 7527082316872943042590) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 936852086116188174) (lf 1990819) (lf 1990819)) (lf 3326251))))) (node (node (node (node (node (lf 90119) (lf 3227955) (lf 90119) (lf 90119)) (node (lf 999886538786652302) (lf 1008918479804039244) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 6912794631) (lf 9371756724247253647390) (lf 6912794631) (lf 6912794631)) (node (lf 7047258149) (lf 8781587005880947834894) (lf 7047258149) (lf 7047258149))) (node (node (lf 110510650499205) (lf 3228003) (lf 110510650499205) (lf 110510650499205)) (node (lf 1342130966965346338) (lf 7527082309176361648144) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 130306960629901) (lf 954862088592457780) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307900154029) (lf 8560118009296671146032) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13892837519) (lf 107212584484888) (lf 13892837519) (lf 13892837519)) (node (lf 12550824083) (lf 927836091439497240) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 8265069188806141919290) (lf 1728707) (lf 1728707)) (node (lf 134706416484532) (lf 1153051260938453072) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 117108257235077) (lf 112163272884264) (lf 117108257235077) (lf 117108257235077)) (node (lf 1531963) (lf 116559775957020) (lf 1531963) (lf 1531963)) (node (lf 1810587) (lf 1152998479547695112) (lf 1810587) (lf 1810587)) (lf 3293443))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 684626310076760080) (lf 1351717) (lf 1351717)) (node (lf 114912455614661) (lf 954849990743326750) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 9002839851673342902292) (lf 15369543845) (lf 15369543845))) (node (node (lf 10403029131) (lf 3277173) (lf 10403029131) (lf 10403029131)) (node (lf 95119232770189) (lf 9371846788543219826704) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967695) (lf 1008918478260535372) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503584176538450182222) (lf 1153055656837546032) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10035389090457605734408) (lf 1008889885857701912) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 103916265447603) (lf 7822257240352062128152) (lf 103916265447603) (lf 103916265447603)) (node (lf 729171) (lf 1008916276016054344) (lf 729171) (lf 729171)) (lf 1693418338862825560)) (node (node (lf 10671546515) (lf 123158389948512) (lf 10671546515) (lf 10671546515)) (node (lf 12685107381) (lf 1008908577555300380) (lf 12685107381) (lf 12685107381)) (node (lf 6241755165) (lf 846773496096096264) (lf 6241755165) (lf 6241755165)) (lf 3162383))) (node (node (node (lf 13221601413) (lf 3440973) (lf 13221601413) (lf 13221601413)) (node (lf 1324080283297005574) (lf 918813493921284112) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 8560226109437932765320) (lf 918833285130780712) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 860263) (lf 6789149506826970382372) (lf 860263) (lf 860263))) (node (node (lf 9887797112474035109892) (lf 3506557) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8707709976289488437388) (lf 94568200765464) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412305) (lf 7822257255745224917044) (lf 53331750412305) (lf 53331750412305)) (node (lf 7315726385) (lf 8560226100085774745656) (lf 7315726385) (lf 7315726385))) (node (node (lf 114910844559497) (lf 107214463729692) (lf 114910844559497) (lf 114910844559497)) (node (lf 103915996881045) (lf 8265096191712208519192) (lf 103915996881045) (lf 103915996881045)) (node (lf 2023575) (lf 9371954912317672259668) (lf 2023575) (lf 2023575)) (lf 17114816747)) (node (node (lf 10268876937) (lf 954870335466537012) (lf 10268876937) (lf 10268876937)) (node (lf 2105529) (lf 113258019799068) (lf 2105529) (lf 2105529)) (node (lf 12986944728738600517712) (lf 8781587002582412951560) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375389))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 94567663992848) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 1144024264971190312) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960491) (lf 1153035864822644772) (lf 7449960491) (lf 7449960491))) (node (node (lf 17043571204103) (lf 94568939913232) (lf 17043571204103) (lf 17043571204103)) (node (lf 130853293572238) (lf 7600770210677578252312) (lf 130853293572238) (lf 130853293572238)) (node (lf 114912858284177) (lf 927840487606960180) (lf 114912858284177) (lf 114912858284177)) (node (lf 7852679253) (lf 1098992670905106512) (lf 7852679253) (lf 7852679253))) (node (node (lf 46731190509587) (lf 94568940027934) (lf 46731190509587) (lf 46731190509587)) (node (lf 101167016493206) (lf 1144001175226662940) (lf 101167016493206) (lf 101167016493206)) (node (lf 15101272265) (lf 1062950674377629752) (lf 15101272265) (lf 15101272265)) (lf 14093884494345342271550)) (node (node (lf 12550627475) (lf 102262903357475) (lf 12550627475) (lf 12550627475)) (node (lf 125907840344261) (lf 810742501530304542) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 1153049057351761932) (lf 1892581) (lf 1892581)) (lf 3326245)))) (node (node (node (node (lf 1138821) (lf 3506485) (lf 1138821) (lf 1138821)) (node (lf 1253521) (lf 1008919579315667022) (lf 1253521) (lf 1253521)) (node (lf 8486430125394151096454) (lf 8264979101420431556638) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 6567779561946705330196) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379382255801213173892) (lf 3178861) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12550774955) (lf 810727106085814288) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132620) (lf 900822191598796858) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1067481769849749676) (lf 103365904678960) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 26939175854093) (lf 107213927677976) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339638579237) (lf 1144008873553674264) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 9371900854828492554298) (lf 64327135043605) (lf 64327135043605)) (node (lf 974963) (lf 1153055660595642472) (lf 974963) (lf 974963))) (node (node (lf 954846693886673028) (lf 13087244328) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957843482) (lf 837768490630152220) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056395) (lf 9002677715489687502856) (lf 2056395) (lf 2056395)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 3260741) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414891845003001860) (lf 6641512492847125954576) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912455614601) (lf 1144001175227432990) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927751) (lf 1098981673104474132) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624500363) (lf 3424633) (lf 13624500363) (lf 13624500363)) (node (lf 97318390243469) (lf 9371864802941729341456) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125297806) (lf 1008919577772163150) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773452495) (lf 1098981675117740082) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 114908697059469) (lf 83571205759000) (lf 114908697059469) (lf 114908697059469)) (node (lf 103915996995749) (lf 7822320290746845429784) (lf 103915996995749) (lf 103915996995749)) (node (lf 680007) (lf 927853681746493516) (lf 680007) (lf 680007)) (lf 1693418338057388088)) (node (node (lf 1253401) (lf 13087637628) (lf 1253401) (lf 1253401)) (node (lf 103916332548268) (lf 927851479636181020) (lf 103916332548268) (lf 103916332548268)) (node (lf 14832804045) (lf 7674647250169005228040) (lf 14832804045) (lf 14832804045)) (lf 3522833))) (node (node (node (lf 7231862348606289805445) (lf 3408207) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1324114368157466630) (lf 79173158928400) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1663051) (lf 98964368425000) (lf 1663051) (lf 1663051)) (node (lf 7047028777) (lf 9002803831672416895012) (lf 7047028777) (lf 7047028777))) (node (node (lf 112711552835723) (lf 3408255) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879637135) (lf 918817891967795224) (lf 11879637135) (lf 11879637135)) (node (lf 44535388905489) (lf 7527172400960118521908) (lf 44535388905489) (lf 44535388905489)) (node (lf 1657385143260282928) (lf 8707908139066776682552) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1543675923) (lf 112163272884252) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 9371954879332323426328) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973385289) (lf 936823494854443016) (lf 5973385289) (lf 5973385289)) (lf 1144052310303654074)) (node (node (lf 12416393353) (lf 107214464319540) (lf 12416393353) (lf 12416393353)) (node (lf 565315) (lf 1144030862041055260) (lf 565315) (lf 565315)) (node (lf 15101305041) (lf 1153055654153191432) (lf 15101305041) (lf 15101305041)) (lf 3490077))) (node (node (node (lf 40134925950983) (lf 3440987) (lf 40134925950983) (lf 40134925950983)) (node (lf 31338833158153) (lf 79173159026704) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162573) (lf 1144026463994478632) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 8560081975002093977638) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961376916589078724614) (lf 837748699420712976) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1450157) (lf 9371657641756916432920) (lf 1450157) (lf 1450157)) (node (lf 123709085524113) (lf 9371900851529957670964) (lf 123709085524113) (lf 123709085524113)) (node (lf 8389566549) (lf 1099005865044639848) (lf 8389566549) (lf 8389566549))) (node (node (lf 46731190542357) (lf 878304192522305566) (lf 46731190542357) (lf 46731190542357)) (node (lf 135252279607446) (lf 109955994943516) (lf 135252279607446) (lf 135252279607446)) (node (lf 761931) (lf 17181409363) (lf 761931) (lf 761931)) (lf 140204578889967)) (node (node (lf 10478164980977407000588) (lf 1144016568389754938) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377247941) (lf 927836091842150430) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 1153002877996924942) (lf 1876131) (lf 1876131)) (lf 3260711)))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 1138823) (lf 1138823)) (node (lf 303139) (lf 116556554731555) (lf 303139) (lf 303139)) (node (lf 44535120437257) (lf 900806795214782494) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 846773496901402644) (lf 16443580645) (lf 16443580645))) (node (node (lf 900803498022609028) (lf 3285391) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 129205167038635) (lf 7600896307069098344464) (lf 129205167038635) (lf 129205167038635)) (node (lf 61028331806795) (lf 1008908582655885370) (lf 61028331806795) (lf 61028331806795)) (node (lf 1957999) (lf 140750106263600) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398543) (lf 878300893584719896) (lf 44533509398543) (lf 44533509398543)) (node (lf 64324987412517) (lf 7600869289869380583448) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307415701) (lf 7600977402648716738632) (lf 119311307415701) (lf 119311307415701)) (lf 17114783987)) (node (node (lf 954862087250813060) (lf 112161729380387) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103916399648923) (lf 954862082686615580) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321749) (lf 8560027915313891016712) (lf 6510321749) (lf 6510321749)) (lf 3227913))) (node (node (node (lf 4630683653) (lf 3408201) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 684626316519211024) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455598217) (lf 112161729380392) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 8560226080294565445652) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143932939) (lf 3539321) (lf 42333143932939) (lf 42333143932939)) (node (lf 130304812884133) (lf 8265096187314162008080) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523156041) (lf 116559776284756) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144045712696983758) (lf 936852088934760504) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114910844559503) (lf 89620801110044) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702322573477) (lf 7822338305145354944536) (lf 134702322573477) (lf 134702322573477)) (node (lf 974871) (lf 1008918475039309900) (lf 974871) (lf 974871)) (lf 8389615723)) (node (node (lf 10330428896601853558792) (lf 837768491234181172) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 174830805049374) (lf 1144024264971190300) (lf 174830805049374) (lf 174830805049374)) (node (lf 1040479) (lf 1153022668803866632) (lf 1040479) (lf 1040479)) (lf 3227925))) (node (node (node (lf 2617368583) (lf 3539279) (lf 2617368583) (lf 2617368583)) (node (lf 31338833174565) (lf 6641539514444890226704) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302214667) (lf 927843783054671912) (lf 5302214667) (lf 5302214667)) (node (lf 128108541542600) (lf 9002812838871671652388) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112711552835717) (lf 3539327) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040419495) (lf 83571205439512) (lf 16040419495) (lf 16040419495)) (node (lf 6510223433) (lf 9371846808334429126708) (lf 6510223433) (lf 6510223433)) (node (lf 111830139851395719213236274) (lf 1153055657374416952) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10403094675) (lf 123151745048604) (lf 10403094675) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 810734797835190300) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794713) (lf 828759094029910064) (lf 794713) (lf 794713)) (lf 1711436586065756252)) (node (node (lf 2080612379) (lf 900827140340645946) (lf 2080612379) (lf 2080612379)) (node (lf 1663171) (lf 94568603516958) (lf 1663171) (lf 1663171)) (node (lf 17248821457) (lf 846777894411108364) (lf 17248821457) (lf 17248821457)) (lf 3440927))) (node (node (node (lf 40133852274697) (lf 3408225) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728186064937) (lf 918828891647868944) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939109294114947084) (lf 1008922871206674472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 140750106181670) (lf 16040943787) (lf 16040943787))) (node (node (lf 113809185431687) (lf 900827137522073616) (lf 113809185431687) (lf 113809185431687)) (node (lf 1466419) (lf 954846689523728408) (lf 1466419) (lf 1466419)) (node (lf 1008921229322190992) (lf 7600959380553625829434) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7852433461) (lf 140753461805166) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190509573) (lf 1008913529518686238) (lf 46731190509573) (lf 46731190509573)) (node (lf 3825639465) (lf 123151745089564) (lf 3825639465) (lf 3825639465)) (node (lf 679963) (lf 1062957271447396420) (lf 679963) (lf 679963)) (lf 1148555360443678942)) (node (node (lf 1279072873654419468) (lf 954873085252239432) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 7822338331541218279556) (lf 1144008873956327454) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990891) (lf 846777894545326094) (lf 1990891) (lf 1990891)) (lf 3195179)))) (node (node (node (node (lf 1597579) (lf 3211583) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 1144030866671910996) (lf 1351843) (lf 1351843)) (node (lf 99135164195684672269221896) (lf 9371864810638310735902) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 846774596413046804) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033271307) (lf 3457393) (lf 5033271307) (lf 5033271307)) (node (lf 97318390292645) (lf 9371783738148436525072) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465358) (lf 109962706518088) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927759) (lf 1153035865627951152) (lf 7449927759) (lf 7449927759))) (node (node (lf 44533509398537) (lf 918841536568459288) (lf 44533509398537) (lf 44533509398537)) (node (lf 64325255864341) (lf 9371756720948718764056) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117540287063797563540) (lf 8265069196502723313736) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2023655)) (node (node (lf 2080563207) (lf 116559775957027) (lf 2080563207) (lf 2080563207)) (node (lf 1126003273486450842) (lf 900822184887795740) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6241820749) (lf 7674593206973476683784) (lf 6241820749) (lf 6241820749)) (lf 3195149))) (node (node (node (lf 11074084997) (lf 3539273) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284114751620) (lf 94567663894544) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035209) (lf 11543740456) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 1153049057888632852) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887580933094851559428) (lf 3391869) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8707709976289488486564) (lf 9371954874934276915216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412361) (lf 139649520484476) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449944145) (lf 1098981675520393272) (lf 7449944145) (lf 7449944145))) (node (node (lf 14026940557) (lf 4496621596) (lf 14026940557) (lf 14026940557)) (node (lf 134702859493557) (lf 7822347312344609701912) (lf 134702859493557) (lf 134702859493557)) (node (lf 2023641) (lf 954876379022393422) (lf 2023641) (lf 2023641)) (lf 8523833403)) (node (node (lf 10330573028832560988168) (lf 927848737702264884) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1548465) (lf 112158508154908) (lf 1548465) (lf 1548465)) (node (lf 2089183) (lf 7674728314962298044424) (lf 2089183) (lf 2089183)) (lf 3424537))) (node (node (node (lf 10134610055) (lf 3473749) (lf 10134610055) (lf 10134610055)) (node (lf 26940786663433) (lf 7822131135164449013776) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893197963) (lf 1144016568389681192) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 1153022670682914852) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891648401546) (lf 79169333723152) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130853696258214) (lf 6641539518842936737816) (lf 130853696258214) (lf 130853696258214)) (node (lf 114912858317001) (lf 918833288352202804) (lf 114912858317001) (lf 114912858317001)) (node (lf 16846315699) (lf 140750643232836) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 10939760668) (lf 1220629) (lf 1220629)) (node (lf 16577405107) (lf 927828389891653660) (lf 16577405107) (lf 16577405107)) (node (lf 729113) (lf 1044951123838697520) (lf 729113) (lf 729113)) (lf 2089087)) (node (node (lf 3959676955) (lf 954865386523361338) (lf 3959676955) (lf 3959676955)) (node (lf 97926681079912863791333380) (lf 918821190502776862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942181) (lf 1044938477039058956) (lf 942181) (lf 942181)) (lf 3178789))) (node (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89464347790445215167578120) (lf 94567664680976) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 114912724033677) (lf 139646433460264) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501035) (lf 1098981674580869162) (lf 8389501035) (lf 8389501035))) (node (node (lf 10671480971) (lf 1008913528579162128) (lf 10671480971) (lf 10671480971)) (node (lf 12550840499) (lf 810742501127651352) (lf 12550840499) (lf 12550840499)) (node (lf 680003) (lf 7822338323837052616762) (lf 680003) (lf 680003)) (node (lf 134706483601589) (lf 8781695128555888640080) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99516071190675) (lf 11544059944) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515701) (lf 102266124582940) (lf 1515701) (lf 1515701)) (node (lf 104576584825608356753915930) (lf 1062977062656868435) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3187075)) (node (node (lf 10551960982613777399830) (lf 109964250021960) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630279) (lf 7600869293167915466782) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 1044938477173276686) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178801))))) (node (node (node (node (node (lf 548875) (lf 3309875) (lf 548875) (lf 548875)) (node (lf 1302681) (lf 112163273277516) (lf 1302681) (lf 1302681)) (node (lf 13893181639) (lf 7379535385880762466334) (lf 13893181639) (lf 13893181639)) (node (lf 7852630117) (lf 1153051256509267982) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187370117) (lf 3260771) (lf 110511187370117) (lf 110511187370117)) (node (lf 1342130965958639626) (lf 7600869285471334072336) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8707854109071898132676) (lf 1008905284121002036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307497500845) (lf 8707691961886615994416) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7600770206283894702214) (lf 878288798956634136) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16308986035) (lf 954857689203769368) (lf 16308986035) (lf 16308986035)) (node (lf 1990867) (lf 927843786141843514) (lf 1990867) (lf 1990867)) (node (lf 1103514964915290292) (lf 1153052360450097232) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136316053) (lf 113262784528424) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638576115755) (lf 123156845821980) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056415) (lf 7674485120582419595272) (lf 2056415) (lf 2056415)) (lf 3318163))) (node (node (node (lf 872488965) (lf 3178821) (lf 872488965) (lf 872488965)) (node (lf 10773132748219717271556) (lf 5829855753602429288464) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128106595147973) (lf 9371900839435329765406) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074085041038983332) (lf 1153022669609173012) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125925) (lf 7600977371862391160848) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405532684431) (lf 112161729773644) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773485263) (lf 846777896961245234) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 79724190736521) (lf 1008913529116033048) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740197) (lf 8264979098121896673304) (lf 101716973740197) (lf 101716973740197)) (node (lf 729159) (lf 1144024264971616328) (lf 729159) (lf 729159)) (lf 1693418338862825528)) (node (node (lf 1237139) (lf 11543740451) (lf 1237139) (lf 1237139)) (node (lf 12685107373) (lf 102262903357468) (lf 12685107373) (lf 12685107373)) (node (lf 8389369885) (lf 7674638242969750470664) (lf 8389369885) (lf 8389369885)) (lf 3293455))) (node (node (node (lf 11074183301) (lf 3457357) (lf 11074183301) (lf 11074183301)) (node (lf 1324114368224616482) (lf 927820693310242832) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 8560262138234951729288) (lf 927840484519739432) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 860261) (lf 8560036937906308562980) (lf 860261) (lf 860261))) (node (node (lf 9887797112474236461060) (lf 3539325) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11879669927) (lf 810731499300290584) (lf 11879669927) (lf 11879669927)) (node (lf 5436465169) (lf 8264979113515059462196) (lf 5436465169) (lf 5436465169)) (node (lf 7315529777) (lf 8707800052675719594040) (lf 7315529777) (lf 7315529777))) (node (node (lf 14027202705) (lf 107214866432028) (lf 14027202705) (lf 14027202705)) (node (lf 134702859460773) (lf 954846692208443416) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002143725928598) (lf 1144030862041382996) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114816699)) (node (node (lf 12416393365) (lf 1008913530995081268) (lf 12416393365) (lf 12416393365)) (node (lf 2105521) (lf 1144027563506122780) (lf 2105521) (lf 2105521)) (node (lf 1585320401457348696) (lf 9002947931467330224136) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391773))) (node (node (node (lf 1122313) (lf 3490135) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 837748699420753936) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928551710733) (lf 954875276826345512) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255266859) (lf 1153049058962374692) (lf 8255266859) (lf 8255266859))) (node (node (lf 43432789811215) (lf 107213927612432) (lf 43432789811215) (lf 43432789811215)) (node (lf 1450033) (lf 7822131139562495524888) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 9371873829932193398836) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329415253) (lf 140751448539216) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46732801122323) (lf 107213927727134) (lf 46732801122323) (lf 46732801122323)) (node (lf 135252279705766) (lf 11543052316) (lf 135252279705766) (lf 135252279705766)) (node (lf 15101272217) (lf 140749837066296) (lf 15101272217) (lf 15101272217)) (lf 115457101795695841518534718)) (node (node (lf 12550627467) (lf 102262903431226) (lf 12550627467) (lf 12550627467)) (node (lf 112713432342661) (lf 837764099294576670) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 1153051256375050252) (lf 1925349) (lf 1925349)) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 1204357) (lf 1204357)) (node (lf 1843353) (lf 113262784905294) (lf 1843353) (lf 1843353)) (node (lf 1646665) (lf 837756400431480862) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 846766899831537684) (lf 7852564517) (lf 7852564517))) (node (node (lf 900799099506311300) (lf 3309933) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611234443) (lf 9371756716550672252944) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 918836590108311610) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307833036972) (lf 936852088397889584) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 44531361898509) (lf 810731499300347928) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638579221) (lf 6862999526919656341528) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632900) (lf 1008908579434659898) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1040503) (lf 1153055660864077932) (lf 1040503) (lf 1040503))) (node (node (lf 954862087250813074) (lf 139651063988264) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11585104749883086422042) (lf 900818886352863260) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1663131) (lf 6125057697579801018376) (lf 1663131) (lf 1663131)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3293509) (lf 2483134469) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 6862873421732043227152) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128106595147913) (lf 98967589650472) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 140750106034196) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577765) (lf 7822347307946563190800) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125265038) (lf 113261241401422) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718439) (lf 140750106279986) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956873) (lf 107212585271320) (lf 9731956873) (lf 9731956873)) (node (lf 103915996995733) (lf 8265042148516679974936) (lf 103915996995733) (lf 103915996995733)) (node (lf 974931) (lf 8265096220299510841420) (lf 974931) (lf 974931)) (lf 1693417238545760312)) (node (node (lf 31337759301653) (lf 139649520787582) (lf 31337759301653) (lf 31337759301653)) (node (lf 69823216705567) (lf 954873077803057180) (lf 69823216705567) (lf 69823216705567)) (node (lf 123160135106764) (lf 846777894142672904) (lf 123160135106764) (lf 123160135106764)) (lf 3391763))) (node (node (node (lf 1105927) (lf 3440975) (lf 1105927) (lf 1105927)) (node (lf 1368199) (lf 1143993478645252112) (lf 1368199) (lf 1368199)) (node (lf 5302231115) (lf 1144013269854748712) (lf 5302231115) (lf 5302231115)) (node (lf 7047028777) (lf 1153018272636338212) (lf 7047028777) (lf 7047028777))) (node (node (lf 95117487743109) (lf 3441023) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040468647) (lf 927825091356753944) (lf 16040468647) (lf 16040468647)) (node (lf 6510223437) (lf 7822320306140008218676) (lf 6510223437) (lf 6510223437)) (node (lf 1657385142991847472) (lf 9003056044246666379320) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 3422724115) (lf 113262784528412) (lf 3422724115) (lf 3422724115)) (node (lf 9002857885867424759972) (lf 1143997876692549656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 729173) (lf 950373879711924232) (lf 729173) (lf 729173)) (lf 68727732084845)) (node (node (lf 14563877001) (lf 1144021519816441908) (lf 14563877001) (lf 14563877001)) (node (lf 614467) (lf 123153624596508) (lf 614467) (lf 614467)) (node (lf 17248821469) (lf 1153002877862707212) (lf 17248821469) (lf 17248821469)) (lf 3522845))) (node (node (node (lf 13745036271621) (lf 3490139) (lf 13745036271621) (lf 13745036271621)) (node (lf 57728185999397) (lf 1143993478645350416) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551661581) (lf 954876376337989672) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 846777896155938854) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961593089371192508422) (lf 837759150552727568) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879686289) (lf 94568200863768) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229322191048) (lf 1008905280899776564) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8389566517) (lf 140753059151976) (lf 8389566517) (lf 8389566517))) (node (node (lf 46730922074117) (lf 900827138461597726) (lf 46730922074117) (lf 46730922074117)) (node (lf 135251876954262) (lf 112155286634524) (lf 135251876954262) (lf 135251876954262)) (node (lf 1007709) (lf 17181597884) (lf 1007709) (lf 1007709)) (lf 1153061709118619870)) (node (node (lf 1279072873654468628) (lf 1144021520219095098) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 117111747289221) (lf 954857689606422558) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 6789194530728616263694) (lf 1925351) (lf 1925351)) (lf 3309863)))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 116559172304980) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 7822338308443889827870) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 8560081965106489327636) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 3342703) (lf 1138699) (lf 1138699)) (node (lf 12550758539) (lf 7822257235954015617040) (lf 12550758539) (lf 12550758539)) (node (lf 61028331806735) (lf 102266125123642) (lf 61028331806735) (lf 61028331806735)) (node (lf 8523735147) (lf 936845484885524528) (lf 8523735147) (lf 8523735147))) (node (node (lf 26939175837705) (lf 837759151089598488) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987412501) (lf 7822230218754297856024) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704738771093) (lf 8265060189303468556360) (lf 134704738771093) (lf 134704738771093)) (lf 2023667)) (node (node (lf 1237015) (lf 112163273670732) (lf 1237015) (lf 1237015)) (node (lf 138001394393267) (lf 1008905279020367900) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510321741) (lf 1153011673687425032) (lf 6510321741) (lf 6510321741)) (lf 3293449))) (node (node (node (lf 4630814725) (lf 3424585) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 9371630615761105649680) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107668906181) (lf 113261241024552) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 8781587009179482718228) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944059559941) (lf 3187075) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739076749) (lf 954842294161932304) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 1144030865128407124) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449976937) (lf 1044938479991849016) (lf 7449976937) (lf 7449976937))) (node (node (lf 9731940489) (lf 107212987154460) (lf 9731940489) (lf 9731940489)) (node (lf 134702322573461) (lf 8265060162915189489688) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038938879508502) (lf 9371954907919625748556) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8389615675)) (node (node (lf 10330573011789929414664) (lf 878304193998700596) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12685090993) (lf 927853678659469340) (lf 12685090993) (lf 12685090993)) (node (lf 778271) (lf 936852085713534984) (lf 778271) (lf 778271)) (lf 3293461))) (node (node (node (lf 9597689991) (lf 3375445) (lf 9597689991) (lf 9597689991)) (node (lf 22542605918217) (lf 6862900443329807499280) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 954865381221548072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638249672) (lf 846777896021721124) (lf 15638249672) (lf 15638249672))) (node (node (lf 774698310208405636) (lf 107214866432035) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040419471) (lf 1143997876691763224) (lf 16040419471) (lf 16040419471)) (node (lf 53331750363153) (lf 7600977391653600460852) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577896691) (lf 114361826410558) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 123156241842204) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 837756396002066460) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288921) (lf 950360688256548912) (lf 6510288921) (lf 6510288921)) (lf 1711436586065690716)) (node (node (lf 1946378259) (lf 918841538850160698) (lf 1946378259) (lf 1946378259)) (node (lf 1613893) (lf 810734797835272222) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191888) (lf 8560117989505461846028) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3473695))) (node (node (node (lf 40134926016521) (lf 3440993) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128457) (lf 927836090902626320) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886871749) (lf 116556554731560) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 1153049059096592422) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671497359) (lf 918841536031588368) (lf 10671497359) (lf 10671497359)) (node (lf 11289668610479358230546) (lf 1008889885857480728) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1008921229322158224) (lf 8265042167208377647162) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 68727329300565) (lf 140753864458356) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 46732801187861) (lf 89620801880094) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639449) (lf 8321826844) (lf 3825639449) (lf 3825639449)) (node (lf 1007691) (lf 1044949469739245648) (lf 1007691) (lf 1007691)) (lf 17249067233)) (node (node (lf 1302559) (lf 1008916280780783688) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 6862999530218191224862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 7674674275065304383502) (lf 1925315) (lf 1925315)) (lf 3244331)))) (node (node (node (node (lf 1335443) (lf 3244351) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 123158389555296) (lf 1368227) (lf 1368227)) (node (lf 99135754527523827993837576) (lf 7822347315643144585246) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906676901) (lf 9002812830075578630164) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885804043) (lf 3482023) (lf 2885804043) (lf 2885804043)) (node (lf 97318390292621) (lf 7527172381168909221904) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929432590) (lf 1144024268058640456) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735119) (lf 8707908134668730171440) (lf 8523735119) (lf 8523735119))) (node (node (lf 10035389073414974177288) (lf 927848735823216664) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64324987297813) (lf 7379535382582227583000) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 927851482723237960) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986913337)) (node (node (lf 10268893331) (lf 116559775957059) (lf 10268893331) (lf 10268893331)) (node (lf 1126003273486385306) (lf 918836583665713180) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8389369941) (lf 8560036922513145774088) (lf 8389369941) (lf 8389369941)) (lf 3244301))) (node (node (node (lf 13221568645) (lf 3244363) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682161262724) (lf 810727101253779472) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107668906121) (lf 139649520484392) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 1153052356423565332) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 1143993478646038544) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465225) (lf 7379535397975390371892) (lf 5436465225) (lf 5436465225)) (node (lf 7449944113) (lf 140750106329144) (lf 7449944113) (lf 7449944113))) (node (node (lf 114910844559501) (lf 13086556188) (lf 114910844559501) (lf 114910844559501)) (node (lf 101716973625493) (lf 8265069170114444247064) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777815) (lf 1008919574550937678) (lf 1777815) (lf 1777815)) (lf 8255332411)) (node (node (lf 10330573028832560971784) (lf 954862082686615587) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2105533) (lf 1144026463994478620) (lf 2105533) (lf 2105533)) (node (lf 1826975) (lf 9002893888271801679880) (lf 1826975) (lf 1826975)) (lf 3473689))) (node (node (node (lf 11208351879) (lf 3490133) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128487) (lf 8264852992934283558928) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634004080183119200394) (lf 954873077803057192) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742795) (lf 1044938478649671716) (lf 7315742795) (lf 7315742795))) (node (node (lf 918828891447050372) (lf 107212047613968) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1071953479747289230) (lf 6862900447727854010392) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 123709085573325) (lf 9371864822732938641460) (lf 123709085573325) (lf 123709085573325)) (node (lf 9224480056519836713138) (lf 1044949475376562256) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944596496403) (lf 13087244316) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416508055) (lf 954849988058529820) (lf 12416508055) (lf 12416508055)) (node (lf 15101272277) (lf 103366441721912) (lf 15101272277) (lf 15101272277)) (lf 14093884496544902529118)) (node (node (lf 10671579283) (lf 954865381221621818) (lf 10671579283) (lf 10671579283)) (node (lf 97926681115941660810297348) (lf 954849988058611742) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 140750105968652) (lf 876647) (lf 876647)) (lf 3195173))) (node (node (node (lf 79791760605869319544422404) (lf 3539297) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 89464347826477860678582280) (lf 1144008873016803344) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 130306155323533) (lf 837768498280611892) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501029) (lf 140750106214442) (lf 8389501029) (lf 8389501029))) (node (node (lf 13892706443) (lf 89619862355984) (lf 13892706443) (lf 13892706443)) (node (lf 12148170899) (lf 837764098891923480) (lf 12148170899) (lf 12148170899)) (node (lf 942163) (lf 8265060181606887161914) (lf 942163) (lf 942163)) (node (lf 134705544077493) (lf 9003056057440805912656) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117108257235091) (lf 13087637544) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416622745) (lf 109962706092060) (lf 12416622745) (lf 12416622745)) (node (lf 1827037) (lf 1071984262045827155) (lf 1827037) (lf 1827037)) (lf 3195139)) (node (node (lf 10551960982613777399822) (lf 1144024269602144328) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302198343) (lf 7822230222052832739358) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 1098981672701820942) (lf 1876069) (lf 1876069)) (lf 3211569))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1302673) (lf 1144026468625399884) (lf 1302673) (lf 1302673)) (node (lf 13490512007) (lf 7527109338470707314718) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 9003083042754686468110) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187435657) (lf 3309923) (lf 110511187435657) (lf 110511187435657)) (node (lf 10994736881380117200906) (lf 7822230214356251344912) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8117504253868195217548) (lf 98967590240308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307833233612) (lf 9002839867066505691184) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1187857) (lf 94568200822808) (lf 1187857) (lf 1187857)) (node (lf 8929061900174174208146) (lf 1008900884732313624) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728659) (lf 8265096210403906191418) (lf 1728659) (lf 1728659)) (node (lf 134705476960436) (lf 1153055658985029712) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 117110136283269) (lf 116561319460904) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576050203) (lf 11543740444) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826971) (lf 8781289765007005958152) (lf 1826971) (lf 1826971)) (lf 3326211))) (node (node (node (lf 2483101701) (lf 3195205) (lf 2483101701) (lf 2483101701)) (node (lf 10773348927599102173218) (lf 684626310882066448) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 110514274869385) (lf 1008893186271871006) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 103364025630740) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624254603) (lf 3375481) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125901) (lf 7822338300747308433424) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125297862) (lf 1144026467081896012) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718443) (lf 9002839868166017318962) (lf 17114718443) (lf 17114718443))) (node (node (lf 9731956877) (lf 83571205496856) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740181) (lf 837753101896597528) (lf 101716973740181) (lf 101716973740181)) (node (lf 974937) (lf 7822347340931912024140) (lf 974937) (lf 974937)) (lf 1693418338862694456)) (node (node (lf 1302679) (lf 11544060028) (lf 1302679) (lf 1302679)) (node (lf 103916399665325) (lf 1144016568389681180) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101305045) (lf 8560081958509419560968) (lf 15101305045) (lf 15101305045)) (lf 3375377))) (node (node (node (lf 13221666949) (lf 3490125) (lf 13221666949) (lf 13221666949)) (node (lf 10847144904496058220550) (lf 954842291477118992) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262142083443769480) (lf 954862082686615592) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 860233) (lf 6789194542823244169252) (lf 860233) (lf 860233))) (node (node (lf 95117487743115) (lf 3359103) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879669903) (lf 837753097467166744) (lf 11879669903) (lf 11879669903)) (node (lf 53331750395977) (lf 837768495059386420) (lf 53331750395977) (lf 53331750395977)) (node (lf 7047094321) (lf 9002947957855609290808) (lf 7047094321) (lf 7047094321))) (node (node (lf 7674638247921714299016) (lf 109962102112284) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134702859460757) (lf 9371900836136794882072) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777753) (lf 1144037459111149664) (lf 1777753) (lf 1777753)) (lf 16846315707)) (node (node (lf 14563877013) (lf 98964368424995) (lf 14563877013) (lf 14563877013)) (node (lf 140750106329264) (lf 1008922871206674460) (lf 140750106329264) (lf 140750106329264)) (node (lf 1585320401457348688) (lf 1153035862943596552) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440925))) (node (node (node (lf 13745036271623) (lf 3359067) (lf 13745036271623) (lf 13745036271623)) (node (lf 26940786647049) (lf 954842291477217296) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162629) (lf 1008918473160097832) (lf 59928820162629) (lf 59928820162629)) (node (lf 7181262891) (lf 1153055656032239652) (lf 7181262891) (lf 7181262891))) (node (node (lf 43432789794827) (lf 810737552788455440) (lf 43432789794827) (lf 43432789794827)) (node (lf 3288670225) (lf 8264852997332330070040) (lf 3288670225) (lf 3288670225)) (node (lf 114912724066449) (lf 8265096207105371308084) (lf 114912724066449) (lf 114912724066449)) (node (lf 64329148440629) (lf 1062977068025610344) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 15944596496389) (lf 878300893987373086) (lf 15944596496389) (lf 15944596496389)) (node (lf 135252279705750) (lf 98959536488476) (lf 135252279705750) (lf 135252279705750)) (node (lf 14564270233) (lf 127555966140499) (lf 14564270233) (lf 14564270233)) (lf 141304358985975)) (node (node (lf 837756402512576650) (lf 107214866972730) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125908377215173) (lf 900814494077878302) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 1153052355886694412) (lf 1990885) (lf 1990885)) (lf 3211559)))) (node (node (node (node (lf 1335429) (lf 3211577) (lf 1335429) (lf 1335429)) (node (lf 1843345) (lf 1144027568137027662) (lf 1843345) (lf 1843345)) (node (lf 40136939708425) (lf 9371783745845017919518) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 9002749779680795328532) (lf 6778560549) (lf 6778560549))) (node (node (lf 900803497552822404) (lf 3342701) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15772000427) (lf 7379535378184181071888) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898083468) (lf 927843789363068986) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1067481769849749676) (lf 1044938479454978096) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 26939175854089) (lf 810737553325326360) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325255864371) (lf 7379508360984463310872) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762089264516544363790356) (lf 9371954898024021098554) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 974951)) (node (node (lf 7822230218758660702340) (lf 107214464712756) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 94905178124557991190806554) (lf 918833285130780700) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056347) (lf 6493992579054663139336) (lf 2056347) (lf 2056347)) (lf 3178761))) (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 7379382255796850196496) (lf 99517413499013) (lf 99517413499013)) (node (lf 119311039013061) (lf 102266124582952) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040927463) (lf 140747420975124) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 927820696397660176) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092016033906830) (lf 1144027566593523790) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 103366441549880) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697059465) (lf 1144003925751349272) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702859460787) (lf 900803496679899160) (lf 134702859460787) (lf 134702859460787)) (node (lf 974919) (lf 954875279510765644) (lf 974919) (lf 974919)) (lf 2056315)) (node (node (lf 31337759301641) (lf 139651064365182) (lf 31337759301641) (lf 31337759301641)) (node (lf 174826577149982) (lf 1008916274136809500) (lf 174826577149982) (lf 174826577149982)) (node (lf 794719) (lf 7674674271766769500168) (lf 794719) (lf 794719)) (lf 3424531))) (node (node (node (lf 1006706695) (lf 3457359) (lf 1006706695) (lf 1006706695)) (node (lf 1892519) (lf 711647908646338576) (lf 1892519) (lf 1892519)) (node (lf 5167996939) (lf 900822184887795752) (lf 5167996939) (lf 5167996939)) (node (lf 128108541542600) (lf 6789203550022498926628) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112709673787525) (lf 3473791) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040468623) (lf 954846689523630104) (lf 16040468623) (lf 16040468623)) (node (lf 53331750395921) (lf 8265042163909842763828) (lf 53331750395921) (lf 53331750395921)) (node (lf 1657384043480219696) (lf 1153049060304551992) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 82814444134824463330082835) (lf 116559171977244) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857885867424759956) (lf 86864103194652) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973385241) (lf 1004417075240370184) (lf 5973385241) (lf 5973385241)) (lf 14020088513050675347548)) (node (node (lf 7969822186296669536392) (lf 900822184887795747) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1614019) (lf 1144037459110920220) (lf 1614019) (lf 1614019)) (node (lf 15101272273) (lf 1153011673955860492) (lf 15101272273) (lf 15101272273)) (lf 3359007))) (node (node (node (lf 40133852209157) (lf 3318163) (lf 40133852209157) (lf 40133852209157)) (node (lf 57727112224777) (lf 810742500590780432) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947140) (lf 1008919572671741992) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 8560118003799113007142) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956875) (lf 837748700024881168) (lf 9731956875) (lf 9731956875)) (node (lf 1450129) (lf 810731499300388888) (lf 1450129) (lf 1450129)) (node (lf 8265082710607389065360) (lf 9371954894725486215220) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7852564565) (lf 1071986466303623276) (lf 7852564565) (lf 7852564565))) (node (node (lf 46732801155093) (lf 918841536971112478) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 113254932480028) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 17181409375) (lf 761883) (lf 761883)) (lf 1153061709118554334)) (node (node (lf 1279072873654468620) (lf 918844288233209928) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 125907840311429) (lf 1008900885134966814) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990887) (lf 846773496498749454) (lf 1990887) (lf 1990887)) (lf 3424553)))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 116556554731587) (lf 352291) (lf 352291)) (node (lf 57729796874249) (lf 8265060166213724373022) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 9002803822876323872788) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739467) (lf 3375473) (lf 1006739467) (lf 1006739467)) (node (lf 15772115115) (lf 8264979093723850162192) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929465414) (lf 1144016571477246010) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960527) (lf 1044931877553029168) (lf 7449960527) (lf 7449960527))) (node (node (lf 44531361882121) (lf 878304192119652376) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638464533) (lf 8264952076524132401176) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 918844283468480584) (lf 134704470204565) (lf 134704470204565)) (lf 17114783975)) (node (node (lf 2080579607) (lf 113261241720910) (lf 2080579607) (lf 2080579607)) (node (lf 846779546229620890) (lf 98964368424988) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8389402717) (lf 6494001586253917896712) (lf 8389402717) (lf 8389402717)) (lf 3326217))) (node (node (node (lf 9463472261) (lf 3457353) (lf 9463472261) (lf 9463472261)) (node (lf 810742502000967812) (lf 711647907975233552) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128106595131529) (lf 116559775957032) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 1153035863748902932) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143965709) (lf 3219847) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812884109) (lf 9371900831738748370960) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465229) (lf 123156846051424) (lf 5436465229) (lf 5436465229)) (node (lf 7449976913) (lf 1062952878501363768) (lf 7449976913) (lf 7449976913))) (node (node (lf 97316510998665) (lf 2684641308) (lf 97316510998665) (lf 97316510998665)) (node (lf 103916265447589) (lf 918817895189413912) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777875) (lf 1144026463994871884) (lf 1777875) (lf 1777875)) (lf 8523833459)) (node (node (lf 10330573028832560988180) (lf 927840484519739427) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548473) (lf 954875276826345500) (lf 1548473) (lf 1548473)) (node (lf 1843423) (lf 1044938476770623496) (lf 1843423) (lf 1843423)) (lf 3375385))) (node (node (node (lf 11208302727) (lf 3391829) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241189) (lf 7379409277394614468624) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893214411) (lf 1008908577555300392) (lf 13893214411) (lf 13893214411)) (node (lf 15638233288) (lf 8560118002699601379364) (lf 15638233288) (lf 15638233288))) (node (node (lf 918813498284261508) (lf 123158389325859) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040386703) (lf 711652306692849688) (lf 16040386703) (lf 16040386703)) (node (lf 5436416017) (lf 7822338320538517733428) (lf 5436416017) (lf 5436416017)) (node (lf 16846332147) (lf 129754989428798) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013723795) (lf 123151745310748) (lf 12013723795) (lf 12013723795)) (node (lf 12416606375) (lf 900806791724777500) (lf 12416606375) (lf 12416606375)) (node (lf 729161) (lf 103365904850992) (lf 729161) (lf 729161)) (lf 14020088513050675347548)) (node (node (lf 1946378251) (lf 927848738104918074) (lf 1946378251) (lf 1946378251)) (node (lf 46734412161093) (lf 837756396002148382) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 1153022669072302092) (lf 843877) (lf 843877)) (lf 3490079))) (node (node (node (lf 40134926082057) (lf 3473761) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999369) (lf 954857688666898448) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886871693) (lf 1144030862041055272) (lf 130305886871693) (lf 130305886871693)) (node (lf 15772246187) (lf 1153022671085568042) (lf 15772246187) (lf 15772246187))) (node (node (lf 113810124972175) (lf 954842291477176336) (lf 113810124972175) (lf 113810124972175)) (node (lf 11289920815357093109794) (lf 83571205537816) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 1008921229187940496) (lf 900822188377571386) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 68727329169461) (lf 1153049061109858372) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840614172431630340) (lf 107212987924510) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825541145) (lf 139646432772124) (lf 3825541145) (lf 3825541145)) (node (lf 614427) (lf 1062963868517163088) (lf 614427) (lf 614427)) (lf 17249059040)) (node (node (lf 34636696838159) (lf 109959484866595) (lf 34636696838159) (lf 34636696838159)) (node (lf 8412670170696942895236) (lf 7379508364282998194206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 9002839848374808018958) (lf 1990851) (lf 1990851)) (lf 3309867)))) (node (node (node (node (lf 1597587) (lf 3326271) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 1144037463741677664) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485877768) (lf 927828392979054622) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 846777894947979284) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033287691) (lf 3506545) (lf 5033287691) (lf 5033287691)) (node (lf 130304007577771) (lf 7600959357463881646096) (lf 130304007577771) (lf 130304007577771)) (node (lf 100949364644899552838074382) (lf 927853684967718988) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826438324303) (lf 9003056039848619868208) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10035389090457605750796) (lf 954870333587488792) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11363716797751741530132) (lf 7527109335172172431384) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9002984002601856041108) (lf 8265096218100487585864) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7986815033)) (node (node (lf 10268893319) (lf 116561320181844) (lf 10268893319) (lf 10268893319)) (node (lf 9224218816401005428890) (lf 927843783054671900) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241820701) (lf 7674611221371986198536) (lf 6241820701) (lf 6241820701)) (lf 3293453))) (node (node (node (lf 10000375941) (lf 3293515) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 837748699420655632) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8560262142083443769540) (lf 837768490630152232) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 1153055654958497812) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887797105876965343236) (lf 3441021) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709976289488486540) (lf 711652306021744664) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523123217) (lf 7527109350565335220276) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449747505) (lf 140749836894264) (lf 7449747505) (lf 7449747505))) (node (node (lf 11879456905) (lf 98959536447516) (lf 11879456905) (lf 11879456905)) (node (lf 134702591025317) (lf 927825094444171288) (lf 134702591025317) (lf 134702591025317)) (node (lf 2023623) (lf 1144027563506499662) (lf 2023623) (lf 2023623)) (lf 8255266875)) (node (node (lf 10268893321) (lf 954862087988478004) (lf 10268893321) (lf 10268893321)) (node (lf 1515697) (lf 954876376337989660) (lf 1515697) (lf 1515697)) (node (lf 1843297) (lf 8560226073697495678984) (lf 1843297) (lf 1843297)) (lf 3490073))) (node (node (node (lf 13355835527) (lf 3539285) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174537) (lf 711647914283483152) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679437) (lf 1008916274136809512) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 1098981674178215972) (lf 7315742763) (lf 7315742763))) (node (node (lf 918828891648401540) (lf 878288798419763216) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130853696258190) (lf 7379409281792660979736) (lf 130853696258190) (lf 130853696258190)) (node (lf 114912858316945) (lf 7822347327737772490804) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007157) (lf 1062963873886077008) (lf 2007157) (lf 2007157))) (node (node (lf 46730922074131) (lf 139651063988252) (lf 46730922074131) (lf 46730922074131)) (node (lf 16577405095) (lf 1008893184392282140) (lf 16577405095) (lf 16577405095)) (node (lf 14564368585) (lf 936849883133509688) (lf 14564368585) (lf 14564368585)) (lf 14093884496544902398014)) (node (node (lf 10671579275) (lf 954870335869190202) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115943859833552900) (lf 1008893184392364062) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876611) (lf 8707800028486463782924) (lf 876611) (lf 876611)) (lf 3227941))) (node (node (node (lf 110510650499207) (lf 3162467) (lf 110510650499207) (lf 110510650499207)) (node (lf 1400875) (lf 6862999522521609830416) (lf 1400875) (lf 1400875)) (node (lf 130306960629957) (lf 900818893063913524) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389501005) (lf 846777896827027504) (lf 8389501005) (lf 8389501005))) (node (node (lf 10671480967) (lf 107212048400400) (lf 10671480967) (lf 10671480967)) (node (lf 16308936883) (lf 900814493675225112) (lf 16308936883) (lf 16308936883)) (node (lf 679955) (lf 918836586887086138) (lf 679955) (lf 679955)) (node (lf 134706416615636) (lf 1153049061915164752) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 117110136283283) (lf 102258474024995) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515673) (lf 112161729380380) (lf 1515673) (lf 1515673)) (node (lf 1810635) (lf 140753326932051) (lf 1810635) (lf 1810635)) (lf 3227907)) (node (node (lf 10551960982613777367054) (lf 927853686511222860) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 6912811079) (lf 8264952079822667284510) (lf 6912811079) (lf 6912811079)) (node (lf 7315726437) (lf 140750105985038) (lf 7315726437) (lf 7315726437)) (lf 3309873))))))
set_option maxRecDepth 524288 in
private def p34789 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcd47b24f9b813a0a127ccc5a70a393e5e7b687da9b7b05e46c88dc50c1a1a24346861b0c22117c6dd8dbd1b7d3de6437882c89073ddc3ed447788ee120c2c843b59ef20ed46da4f958cbe1a027c6c40700413e2e04c80c29ef305e46c88da51ef209447c54f7986ae05e46c882131f1a22d43ed8db506463de41148023006236240aa81c503113de61918f789f2705e46c88023006a00c46dd8d890a2e05540c84f8d9b363e346d24f91812e042c05d4f8d8fe21f940bc8d9104263e3412185dd0c5a000c0298dc31b0a0a1416a8d9e9f1f084c1404f8d82f2364410983571b3609441224f8b86ae366a7c4c55f0a893e1e30886509f07011c28b81909f033d2c3294f7982f236442fe860d1ede37127bac6130ca13da60238f489ebb07940f1802094e7000c142479b916e1e6a451c6a90bf5222e3fa87e9048d1de63bc80069057042c17448018fca22d43fd82e88efb1df400347c18c3a1a223d8c215048a090c31680531b860b546c243f9879e12041fc478d8796182c28583de88ff11fc23a859082f305e46da47818f621dee45a88008df306ec2bfc78d0f810e462f0888b116a21fa19bc5ab0a41017e02f854485430f3c1fc424b87960f7c37c882b1126228a0bcca731b8a086c7ae83371b5e05e402082b10afd05e66c082a11ec636ec5398dc50c163d741a18d8900560f2c2858391065636ac19b8daf1ed20f7c0a6824b1b4a1e043bd87b10ff605dc0bc80b706ee0ba23c0cf5d068636241958dab029a29cc6e286d104320e443c04f69829a1b4410c88250ef61e0640082f885433d741a18d89065636ac0a68a731b8a1b4410c839105420acc6cf8dc10cbe026414287f50f02200c17c4f5d849636947ae8a731b8a3e146dd860b0796086c11c823d05420ac41598023008a367c6c08dc11b12085c04c865f08da142c14283df1ebf1fc445a88249eb722dc3fe4a738c42086c5398f7487233d7c1c88dc514e73da47c043918612086c7bc823d008a36240208d8100463d7c7c28dbb07960e443058db505420acc6cf8dc114e6026423682851eda3d6a7bcc61d1ef13d7e184821b047218747c1488f84363d7a3c4c789111d3dde45a87e48723085c6cf8f77043236ac10b83911b3d3de66e0824b1ef236927c2c21b0092188c11e4f839b820c241258da5043608e47bcc6171ef129ce6e083090496369410d865b0cbe370c6cf8f771ec608dc6dd80411b02122416a846d14e53e0612586211b8236943618f171b7e3dfe31786508fd31e043f448898bc21e2444444a587a2017c252863708153d7630b861d1eba36fa7b0cf611b3d3df632f82829ef71a1c335c66b0cda16427bcc6c31b7d3dde1508db487230c2410d8f770bca179c6da8391060e006414c4f778612086c11f800b001a3d8418385f305313dbe36c87009ed30acc6da47f381320a02154c7e7050f22dc3f9424b850e0aa47b18dbb043608e412582368aff08ec30b8f68850f15fc1548f77050e3dbc1dd834e85eb053417a4f778c420aa410d8f759b6a0d1411c4f739eda1e627b8c3cf0092188c1fa47b5842a09123c2c1770f0a1ed27b7c32b1b693db645a87f09ed716ac2424f698e4236fa2bfc57f068636d22bfc04505520a1c6d7821b047e185c3108dbf0e423712247c53d06d51226247857f09110aa61548db48f3f21bc3cf4f678f3a20a645288289ecb1b64183428784363d8c6dd8f6704963d9411c424b808a36240208d8100460f2c2fe86170c3a188411a8dbf1b823714236850b07be20943bd87e50fe2092c6cf82170cbe02641438383075636d2125c2c9058e0b146e18d851b36189c029821504953d9e10d82371ecb0cdc6da4f6384360124311823a8fbf22943ef46778c1200c411640ab8cee02ac14c4f61872236d27afc6210db20c1c006823e9ebb1b0c6e04f5b8f322094061817507bd220e3c088830bc129ce6c082e51b0a051c0858a728d230adc346c68d0bca1a42123c21700a6091a7acc8c90f9d345e30a864e954b1b641998704953f2a7c26b84c915492a7e68b8aa5096e2a7a68bc4d1098a344a665cd170dda332a552caa5097a2a72224c051089136f61e5803507be0f6c6de84110a1636226decdc5082236f27abc6170c9d3d5636c86130dfd372e6d987211b953d4e323864917b13d4644e88368caf191c5fb46558cae178c32a4d9384ba09446c94f4f8b6e137422b84a89e6b16e479a4f4d814a0a7406a4f4b886a10942a24e859d0a1b1c3628eca9d0b3a0c3608e848e931d243a385fa83bf068c10181df0041112631482488887112429c84429e930f3c28b861f07f13d1e2b381ce9e8b21cc7a1c8bd10ad3d060f58859115a1f1a79fc59903d6170c79ec7c51e7722f44394851889a11c222dc45b095d1e2e3c588509e7316e4202845709b612a279bc5b709c23cd620284ac9e6710142db84e109513cc63a2876e9e5f169c6114f2d8b6e13942d485d49e5716ec38c87450ee60b541ce46db8e8a1b6c1834f299b2e36841308da69e4f06ec792c7cf11921eda791c5b503b61cec0fe8f218ebe1f5c43d88d0873307641c443978cee16420eec3990b1e0e5a0d1c1a303ba080a78fc6130c9d3c7635d86b71dcd3c6e2d785490b26171278cc595099e11c278bcdc31b821ae46d24f158b5e13642aa85c89e2715542e04f11842608a2787c03f01ad) (ReplayFast.packedGroup 6 0x15842d5851b07d63ed219bcc390aa616bc5b285990b8a21c443988c9117a1f1461d8731208630b41bd8857185e07644638bd3202207b40f782070dbe1bac0ad8a6306aa30dc05b8f630a020cdc619485798722d9461d8731208630b41bd85530b5e16642e28873117a215c4bd897d05f607741b1904515da0a5414b824f049a412c61b901d89f205ac80e504ba0920d3c37d86fd0bf541260c3817f0041411e2de81a703c2080a822cc390aa630ec5b28731208630b417d81dd06f616bc2cc85c510e622f43e2897b12fa08140d08bd306ce074c38a871b20320d3c1a582970c4217ea821c6ed20214106039903f8c8e107a81ec1d91fdd40ee2a0853f06cd40e605b81eaa06f115c2c8435386aa0d5c1a950358aa63c6c379882ca06706040104ffd8b5e165c3988ffca063167480b502f836e0ed439345658aba159461b901b15d940b60ba859f0de63622815c5b70eea177a814c8bd11510d960ee82c506c70d8c2a18364a04f1f2c43d88c2a02f1cc438684f90a9a1bac80b50258e6a1bb43a950239fe21c8a790cf2103f5231e39d88c6a04316042c1839aa03f13e480ec6eb0a21406e2d2855b0dd63eba7dec55b0b3e05ac7de501982b607b280bc51110ae217445e887b1152232c46187230eba405635a874ea0273d0c4544daf8e1a36ba808c5af0aa6165c6c24815917a2052807c8a90e4d40363539008a0173e0445348619192218429a50098e261c5c2fd5007919e213e44e884ea00b05ac3758d9e9e333c642bb81eea00701cc0dd500182d606da7ffc5530b3217127fec75f1f2617127e8c1d918761cd43aa875303da19fc0ad86df0dd63f4228ec1850a393fee2ab8ff98c8e1caa7fbc2fb069d231e1d681db118d17062a884d30b813fd628285909fe718d43294ff18a5e107a7f7c16903d9221640885e1112622127f6c2ef078d3fae03981b49fd3185c11c469183a61cc41d681ed0d22231a7f3c55109aa170a7f2c0f91e713f8e2cc8f3a9fc30bcc1b34fdf8d260b7a7ccc5011f313f7679d819710fa07ec3ecc8230fb13f6e2cc85551e7606dc7ecc8751faf22b43dd4f0d8cfe3c327e8cfd118653ea67d487ce9fab1d0c3a085fa9fa714143a086dc9fa330dc7e7c5010b5614727e6c5010a393f2e1f085189f9318443444fc7889612327e2c0af03dd3f0e28085189f8321ec43c42458cd209127dfc1d903d93ef60db8fbb83da3c966a687b88f63074c0cb87b103f5024e79281b68123024400480929f7318bc7dbc6110ca53ed62dd877306d618ec35385fa9f671a9c35685fa9f630b4c0ee4c3583b616d40fc80e50d6230d27d7c16b1b1313e46c44fad85f607727d5c7350ea536462d98d909f53232443848c78b66231a6c8c5c510e22324463c7cf118e36427d3c8c31f4321ec3e581ec9b3f153c27c8d9e9f2721c47c0c8c9118d3d8617d83669eb704240f54dbd82ea36f27a4c24f06d93cee2aa85c49e2f10142234dc79b021d4a6e2c8bd1175370e45f88590a2137064398f1a9b7f217443d88c30ea520ce42b88bd1065216645688589b7b167c6ddc4f90a9214447a28f1a9b5f16cc39887e50ebe369645d88bd1195367e28881b71b37215c45e87b89b2307ec299875e9b13144442c88ad0f8e07b26c2c7530b8a360679d88ba8faf21ec3eb4d4f9e7a07b26a6c8bd0f8929ce0328120905b1c9c407c87910f622c23f9c1a10fe31c641b347e58e621d4a3d8c1ed0f9e1a4646487c2845300d4114468f8b560f8428d465980f61f9445a878e8c7718f431d85448bbf1d1423fc7190ed911de14785fa87270e4c6da43b591620e5643d87be87270ef46e340238c3e008a15bc6151f010916308868a844f1864344417984260e147be40df82520352011c5170e0d00160028d9b044e3e8406f87db116a1fc43f283b51b5e05e46c88fa71b4a099410987b1048a090c6cf85dd14e500167d38227044200146cf82d105a6361415b8d8100463c5a15bc2271f420ed46d781791b223e9c6d282650725008e33780a5054e0a62002c3b51b5e3e9c6d282271f4205e46c882650426037c3ed87dd0fc222d445b886f0fe2203c3fe882d06f20ba40d58107000a0b5c6c2809d021636d41428d810cb217642ef865f1b820adc06d845f090236ec011803507b60f7c06a86470a1200646df818b1eaa36f2011c2271f42037c3f0886f105a0ed46d781791b223e9c6d28265004600fc6c483df02d62d92002cda502f236441098dc31e2e198c35e82851b6a36fc0008005013218d43088d810c9e1a44206845f090236ec30783da8727042c06f822b85d23d6c3ee42279ec236d47d38da502f236441da8daf070609941098d4d1a9e0e541c9822701be1f6c3ee88b5116e1fc43fe87f31efa0ba46c08dc1020e11dc15b80da844f3e9c6d281791b220ed46d78265042635346a78309062e0c646c48dc51f26089c11487db116a1fc43f98f7d050636046e0865908ee0adc30c868e844f05e46c88d4d1a9e11fa06fcdb5076a36bc0bc8d911f4e3694132822b044d036e06d800b01bd11fe30786091b763704023847f1e91089e0bc8d910426089c112860d1f263712115c1791b22084c197832d1b8a3624306803104553e9e1e28dc69f4b18447d1c6350ca13e861da8daf02f2364418b83191b1237147b2c2211ec93e7e30f87009f3b198c7cd4f6582aa)) (q (ReplayFast.packedGroup 6 0x22dc41347dd916e1f72422c89d10891ea644e87a88a6b22b429a414f915a053a3f7c8ad0fdd21ae45688aa901322b4404483d917a20f23c3c8bd0f0d210645e8840900f22f440346d391921b4a41fc8c9107d204e46488129043208444a482f904220ba22ac86f08a91e9643787a48f2b21bc3ca4811912620422f0c8b50bc11de645a877890d322d44484819916a20623d1c8b50f451b4e45086d28bc321fc2f04867910e1782432c8810bc115ee435857a90c721b42bd483f90ce15ea41ec8690af514d643185348f5f219429a4455907e11523d6c83d08a9053e3d7814e8f0f1eb40a740078f0e001a3bfc77f000d4286386897b8e76076c4bd509f8c52092610a82488b8316bc2e041fb8b6a07ea84ec5550b8716bc2e14bd38abe16ac5e947638b661d8a3c6c0330f193e7610b8f9c954b1884552488f8666223a798c5bb1e61116e2dc845a8db7088436d423f843608fa11ec21b04790fc61e783f087ef0f3c1fb46dd8a0a1b720acc50702b108e610d82388477086c11d4237843608da2eac5b70ba9148628085208a37140428d451f8a02147a22ec3d308b90fce1e783f287eb0f3c1fa44a98b7212a2205c3d108150a6610f8298895716e425544a78b72129a256c5b9095912be2dc84ae8ee716ec3b9476f8b761dba6d5c0051b550c1e11083068edb16ec3b647718b761dc27e9c7131fa502ae10f80aa9e5b158c79641a38b7a068a101c5bd0405426e0fc857709313c4e2aa85af03763f64789509988ae122a84bc6f910f9425630986ff212717bc32848bb8b2e1cc438688ba8a33193428c50918b7210142a2508f86360c7472a508d885a1512845c3d50cf2122243cc6f710f1422617386cca10f16947df50858dee4212840c8c3108f21ec423487989f2169443c4fe390ba230a79dc1d303d9370e39885a50ea536162d78d8490f31d4c0ba8dc2906f20cc20c47bb8b5e3cec43c887510f622b445887bb20c91efe2d78fe28a33140403b855b06ee4204299852f03761ef43df889d10f620dc458841d0e5a0f5436f85188e53404c394501d8ab6169480e50658ab60ddc03b864d20c942162d28d888b8b16bc2e248bb8aa622ea841c73520213c860cb8f20a10314042ad83770c9a41fc3958531115e22c444e887b106e1efc20e81b307aa056c28d507f8ab60ddc03b864d20fb06ec1dac3b50e5541ee26e8484a0f31c3439885a50dda22ee39388a9117a22ec3a9507791521c8a83ac5b5032e07ea839c59f02d63efa838c4bb209d41be26986cc9fd3086c7f4506d82b63f3241ac8ad106941ae7ec81b2a0d321f47df87cd90461f32833c87b0f7e06ca832d0530375200e4528802a0c7203c3954d918b321cec463c1d9075a36442948527118d418638c85bb0d261dca23fc5bb08fd417e2a9873b075a364282ec5bd08fd416e0578472a0b3033c010450f89f2143a82bc1690b3e1bcc6cf50558b3e05ac6cf50538a661caa828c59f1b95413e1fe841ea073168c81c504d82ea07b26c4c1751b11411607380e9100a1e0e003886f0f053f762cc81d30b6a3f72817c197036d40a60f284590b214006324872c9fa301c40dd45df8b76177a7e5c4f902b61442794c1a10a8930f60ad80af03d5217643d885c8f57208c3d548498f6e06f64648848836706f429481b2987715e42b681ec985f0c540f64c2d89f215340ba86f30b3e14425e9c5011f952d9605b84b9023d1a3e280868e95db19342ab807507fa12fc20f489b913a226a531c2fb1871215e2a790008f9f0b441b545659cd609dc79442b7856e16dc42b820d041e08241de8b6515da298c5e9819703a630b46178c3b0b4a15947908c3d0e321f3c3b84f218e6a1c344bd4c2d856e2d941048bd303a6083457681970ab6215c1d18c3b185a0dd461b4dcb82d607b261cc37d0fe51476280851c986b40a445d4857856e16dc42b8c3d0e32083410782090eea40ac5b28aed14c62f4c3b88c3b185e07640cb85a50aca1f3e61a87cf11921f0c45c8fd0986f16940b48fef18673c940db4c3183c23cac8234857856e1c34106820916ca2bb45e9819703a6215c617897d8e7625ee1d688c690af0adc5b2820917a6083457681970e1a16cc4bd897d1876215c616837b05f607741b18295052e093c126904b186e05ac81848c78b663c8242bc37502d21bb43e2c55b205d0cde8098726856f25ec4be8c390b5e154c19b83bd076e0adc61e85bb0e32177c3b8876d187630bc2c085890e5e165c80885c50dbe1bac4398c37117a1f1445d8b651fa21d540ec853d03da0dac0ad86390a423f541f58856856f2d948228c2f0e760cdc1db83bd1872154c2d7859903b217144388873119222f446387c517a607b40f785bd040e069c102815b14c62bb405b816b186630dc2d585011876404436f8fcf0a4214ec2af836b186202441278073056e372c6e45045866e30e41d18c3b185a3ed63989042866f2d9461c8c3b0b2e154c2d785c510e622f445d8337185e4094616837b0e6a1f140ec8fd103da14dc808875502b61b7c3758355186e3d8c29085ab10af19fc6194337866e30f438c85bb0bbe1d141e1877310ae30b417d81dd05a60d8a42bcb6518761bb42dd85df07861d1461c85530b5e165c2e28873117a22ec3e2871912f625f482187590af219fc7f781ed18662bb40ad817503421fcc61b83050a02) (ReplayFast.packedGroup 6 0x46ac80d8cb68f8319bc3e04d4f82d6167c6a751b19976421c64b51afa10e46b679e87bea35705ac2cf87bf235321cc6a68f3a9a9f353c3df503586ea40d27e8c3771fa1469e1e98590a25f1bb489751a58c421bfa8d1c87d0f5604828d0c5930b8545e68bc8ac31706153c1048b51032e083c51d8b870dd6464415b519f8d621dc22a1c5430405438626c90e0a33b0934010519b86ee1924173807104f9466629e853b1ec1465e3868726a2f345e45c1519580e20ddc7895179a2f22e1a1b2c365078d46064338f7907b51aae38c86ab2301464e17d874507354646038900106ee22c41ca81baa31f1cc4386874f0e461ad43ae518d9ece0f6a8c5c2b720030ddc800513981ca44e424d51898aee11ca8c3c0e50239461607281f8a2f345ec561917923070ddc15b51819faa1db2894c1db225145e65c28f1b10ea21ac3759178a2ff19fc5bf517d84ce3a228bdd17b160a1554658517b8a9e152458351798e5a45de32482b68fc720bc3f146a58d561a942fd51758c360fd28b9c1d303f5430e205854490a3166c42890c30a19211e42388d0a02714348098722a2e31cd441f516f8e0645b637b81751c5545ae3e18f59037a45a689f81f8a2cf10240808f4e96cb2d9435c8472a2cb142c21051638dda3bd278fc6131e3e45862f78700a2bf3cf42e2515d8dae1c0206ac0a101a9456e3a28772894f101425351598c920dcc396515790e642f66a68dc5217945562d58fcf0a361b7c1ea8feea2a715d4239515190d620d47f7514f91863f042e3514d889a20fa1f9c04307e5431e863851081ff0fdc30d848a81f703ec07f80208cbb197441f502380ea19348114fa99f52170a8a5c67909190e461c88680a293127408786cca28f0c1436e51458a7215040e750d3906a21ac86951438c460a827aac34b1eaa0d528a0c84f10ed44fe2988498a27b12d47d7513b8d3a127424d8531227315dc0fc513785ce0ada89ac6690d1544ce1ea86df1f8544c629f84ae88e302dc23850e180e64382897c3750e4d44b6072887e866f0cdc288509b80e6426a895c6930eb944a61d69074a24f010c1fa5125892e401c3ae5123832e03940da8fd721c9438e1fe80e521c643926cdcd9b0a21438e41a841e8fe3069c3f8441b8ab21b7c29083d50842438c20d51218b16123288fc0af0919447638c8772a23711cc42287c8a2331cc4880c70d2201445e07288aaa22b036c886c67f2219444e0459111802a0622887c7450ed9443605b8de4a217213c3ea510982de367a7e5c6df1f95441e398875ca20b0dd40db91038a661c9a880c69d0eb943fe242804307ed11c62d18d4d108207ac2bb8470a1fb30b43798336a1f71c5417f86dca1f315d43ae50f7852a0e7287ac3750de605bc3e248b78aba22da879c8cb1b8a429a877c55b21dd43c639885a50dd636fc80e50ef86ea41e2876c84f093543ae39890e98e1a1d72873c019031142de0d290b6a1cb1f4c42688aaa1c714c439081baa137191c210841f07aa14c429781b50e46056c84d50e18aaa191c210841f0a6214bc0da850b0e45437e39d90dd8e1a1d7a836c6df20d9436e20284a8a1b30fec24e50d788b2121a7fec70d1ff943561fe8498a1a71bac868c647204522b60d488aca193432442a4f418b4a05ac7a0901ca19f065c0e981f8a19b164c3758f1b1e8a1432865c5990b8a074c43890c99eb207e2863cf4310e61712862c3d70a1e11bc861c84510b5227e43985c2906f166c1eb88370a1d1e2e24b86c90f16227a81fc3fd207d430638687310ebd42fe2c684aea17b30ec3a950bb8cfe1b2a85cc8bf0ea542de17e8158a16b187c1fa50b3a0261432383c457094d1c0e38385e70e05403e2a786eb0b3a14446cf8f430a66403a858c5930dd642be2e18f450a2120ce419841aa15b1e0c43350ab8c2a0fd2854c6b5092d414e7eb886b0ab6414c42b50a78b4a3eaa852c55b02d640746cdcd9b0369428e81d84409fdf3fbc391509d8cfe1b227edc86b1fb63f9c1ea909b8dbe148282fc0490c4608fa7ffc80f0b913fbe29784189fcf191c3964fdb906a21ac32384190a5e1caa7d7c44d092d3e6e6a688809efb166484e4f3f85f60d8a791c46f0aea1d52790c04707e936ee6dd80be81eb03d48234dbb8efe1e726c9c405087d36260ad8fce919300e401e851a917b06a402c8544916f169c2ea48b5808a147a456c1a5004122ae2d8909a914b167c6c446918b4a1a42450c5af1fb51ec62da87b0913b167c7d7424b8c16092a0efc5bd03bd22562d78f3e9127076c790489183b6417a443c5931b7522062d28fee90ff0eb4791487b8b5e3f9a114c60f045121be2d78ffe90db08547cd42f584b6364a10cc21905e9112613184489047085c7be4677842619da0fec5b503f9090e10a82428b9316bc2e442f984320be217bc21905ed0a1610b82848503085c1404283842e0a0a144c21705110f6e1e583da87bb0f2c1ee43df87960f7a116c213045912662d884988a2313e4288450d89f214322e3c5af0b8d1d7e2d9875e83f316d40fc41ff8b6a07fa3b0c5b30ec11d762d9875c8ecb16cc3b2449f8b62127a24ec5b10939125e2d88496893716c424d422584260892406c8231019218e43d88628f5f21ec3d747cb90f61f2a41cc87b10711dfe452877e8f6722943d94793914a1e4a432c8b710c91df645b877c904f))) (q (q (ReplayFast.packedGroup 6 0x166478c523981b6377291bc0450a4148d602280490a3548ce2f5800f0bf206243808fcc9fff32f47fcc55309a63ffc7fc46cb91361b2a8e6d1cd10e548c63ea884f0fa616d407283fd0a6a15c424c522f8ab606da916c575092d211e226869d08e6211c3ae522b8c321c02914c6870585489e2ae85a724473f0c9118fcca44b3f347e181552447011c0c452218b02160c1ce521f85160aea90ec73120171c9c805875ca43702dc265811ca43313d434784f2a42f1634101468f8abe1a3a90ac03f0086146a909d0090ee103be07780f1004148467ea900d8eda40343b751db89aa476a907c5550b89483629e8541088903ce20480f30951482e37b8886a18f164c86352098fc60f6a903c3b71c55481643987be986705a42cc8c332079480e25184f2a40312d4226849aa3ff1ac469d51fd8dbe1f1287ec54d21f947ee2a6902ca3f30a2c0ee51f78b161dba862c6b119bd42a6264844d215243128fac2230c4947ce2a6855716552ac62d985b115611ca62a687290a2147c61d291baa3df19fc8f551ed816e168c0f751eb8e6a1d528f4c6ed2105218e43188c2a2470ff489151e78b3a1bac6dfcdbf0a21479614c82d523c71d0c3b951e18fbe1e7245dc6ed1175477e37686eb19cd475e2a991d6a3bb065c0499074a3b701cc789512380e6448a8eccf930b85475e2a6855b1685475621c84290a8918ce31986310a89474e2c98510a3a3154c2ad85571659473e2a4854f0a962cb28e6c84108e5472e10b8228a3933bd475683131cc1471e379859b066d47167f187e4a3871bcc54551c1901e170a8dfc55b10d63f5c3958533036d46f604e8280a3770a2c1ce51b985160ae28dbc0e51bfd46ce7eb81b6a3631bcc3768b44a3570a1c3fe51a983b216940f7518b89b2171a79dc5991e7545ee2cc91a910dd45e639883ad214e36943af502187460bec8105115a03a1cc43758dbea14b07648164f459e8a30b283dc377202f01c40d94dc186ea388a0c9cd4d1b8106360c9800d03193d060b588a096071bac393497d8b3e46a478d45ef8dd61d4a1dacf1b1e8a4072033d17900ce17bc582820917da065c1078a7712fa32d4386855b056e0ddc7e88649076925f66598b0504122fb40cb81d3041e1dd42ad897d16060eec8c18a77226e3a22581d1831d7925f61b7837b186e320a2f7d17900ce167c27c8209041e25f45848ad90b6a074c7a08b0b0e62153480b870d0dd642140ad8afb0bde42942d48f2d15fe191c39188a711523e0441f8f431b8a4464225850d0e9e2c0c1ea867920f517be386820915b2083c51485d3077a0f142f78afd075a21fc76a81131d1517be1bd82fb069e0d2c31086ff0bde0adc3288f5b8c920b9c7474f4194522c242cf877520561c6457e87710d26153437590a7214a230c45f88c11e5a1f2c44d8aff03de135c32390d3022a1b324bed17900ce0824107816b1e8216cc4be903117e125f62d9816b0b3e083c2db81d3032e405c38689a7135629ec87a897d1b36321c64a86df06f60bec1d1919906c607741a6834f008a0b140c580150a0e054c0d2863b07361d2430b82b70112192417380711b4d0d961bd83649b37065c0e9854f02d6167c6cd851110aa217c7ac87cd1eb607e21b2c2fb07460d927a0cf4117e22fcc8158be52193076480d4f41a192065c0e985b50a9e05ac2cf91151e8232ec38c876d0ee21604397869322f6326c26b80730c8e06d43db87b90f7a3d646a6889b03f207ac08586cca2f7167c27c85631e5a175465284e1016e32b40f5844d107e1f0a88ad01b14f543263ba8cbb1e8229f2852ca2916121a3488a8b009e83065c0e98f41203a429408490c8a21b44345f450e182d20dd44504ca985de0842446c3db0f5b20bc003468191061eb2330c60b2159019e8bd917923561984582899b133a32cc6588bed0b4a1714103887110e621d453b88131f0235346e2886b1fae069c3408c8306f646d464881d92106421c39a81ef0eaa1b84374816702ba02dc058867b1942019c446853f0e3232d488c875d19521a4c618c457020612ba446c99d13360d9c179838d111a222432191830e5522363fc828480cf14cc38e870f0376222403380068d0305a437691048cc319845838cb7236e1bac454918a8cc3167c27c85af1e3621c4439887510ee3e046a68f4310d620d47eb889b18622c244d289a917e205ac6168207034e14442878c8714f61b8c377837b09b243848d98c9503b2225405a80b701620f6c4128f791eda206434091b10e1a1cec3ae883f0cc21a644334681911a1d6c38c836705e646e4397873f0ee6219c34086930c861b228dcc813107e0ecc1c78667050946ce82382fb074646ca618cdc51e86167c8db8ad90dd630b48c790a715f62c2c57e83a3186146de7a1901ca36b0e8c1bd904705f646ce1b182d103b917862f08824a35745ec8bc81f503a6084408391ab160a32cc65881970b4a1efc43888731eb2204c6a68dc503f222048d98c912106421c39a81ef0eaa1b840b3815d012e19fc33d80bf0f3a1e644018f6d05f20a141c651b39966074c65887bf10e635344408c83032e21d443591b302b6460c45051b385f60e8c1bd834f0dbe462a8d5c1d30b3e46ac5838b09210a1bac8418f1b15f62bf4438887310ea0e8c7c08dc510d6463c1bd8b0b0e8a0bec38c836303ba0b4c3b951ab83a6) (ReplayFast.packedGroup 6 0x4cae14582daa6530edc769482d8dda20b2993cd811f5520b6386882ca64b08bc161448f8a76123a991c3ad21bd4676170919d05bd4c862a985c510ea21ac7eb9104a63f07e407084aea607015c04644619b8a3d0c2d0854d0dd614342309302a63b1884380531b83ba0d5c16d53198d621dcc2c59317895612bc20284f6a62b18648f1d27523c61a1a989c24f1fa91186230874ea623086c1a5530f8b2a483a986d02f1fb2483a985cc350e49442e0cb897a9e2f158c2708f169dab174c76a4499889a03940fc910b0931454e3aa856d22a54c26376867f0ea14c1e74985d31d194c1677885d31dbd42ce74085d31d1141f62ad907c9daf3acc2e98ebc9d5330d43a74e799dae39e41c28ea8819b0f442818544818f031c0668020888f15348594301859a1dca031c0f1049a018a0cec30102b306740ac4369844208741b444078a163bd2031c40700c50a8622384410c2a0a82981c4f90b3620f28e3c94f12a200826c7c6471b1d1c9639285270e5942ce859872ca2e3076c8b8445b81fa116a86dc0f909c6436a3c5c67f0c8e132422683fd0f153b0e2ad816f238d12b607c86b109593a167428ec2a43b1c3490e51ef8b4247ba8f2c0a923c93f462ad8fd0a003156c8004fe78aa23f9a854c66f215134562608d14a603184c7bf525980724962857c593215d4bfe133927ea50b0c6c94250cd8a9243320a7c4ff029d1e1e27f87868da713f43694455879a115297ec62f1f0d47062d491c081bb029406e51f3807608da8ccc55b23e540c61bd91988453084c11445b38b6640c296bc55d25ad4b96179838d04fe0afc19582bca00b1694802497d8a9a4bd240bc17512f90e261c48817102a1f5c46592e4a5f71704269887711361b3a7c4c5011f114be625d83fd092d3d8638c8f60884f0164213840aa5ef0d541a586d90dfd4bd6842857910f13ac675b8dd308da3ac2975c3cf07a217c42f4855f25d526564ca89aaa5e74bcc4e186eb13954bce37986ed143136fe37b8dbea3cf15248f349958cfe2652423c4b7108d4bc62ae85a71f854bbe1e783d30b5213a424252ed879e0f442f885e90ac613ac975c651087d4b8627392e0a5d30f3c2fb85e90ac2146c7e181850e014b7e3a585909df73be474c86b91df5383e7058e230616383a6c6c64712310bd66c692df05ea39141338d9ca5cf0bac1e352e583b61d7e1d6875f03f714cc0fd52e38b76140c1e88f298e323ca24ffc9ff096a131c4f849ff93fe12ec4f752e1879e0f44043856708814b7e6c68da71c92095473552dd9efa3cf481e52db82de05a44a852d9834e0daa854c29f0d1540d63869034906f0ff42d1855907ae05ac287883710aa06f485450bb89a242ea96bc5a70a35227605b8be88eb3153c44e47518ea215b43ac50b18aa642c21fcc0430c360fe2224c21508914b5602b8088a4ab183c92a52578082495a969c61725a3010411d42838cc60a0a967c269056d4b363c987f4a0eb076c83a52cb8c2e4b2601d823aa58f1e543f052c58f4603b22c3c5870b0a46ea961c28d00414b06226873124d54afe21d808ca57b3dcc7ce52bb851a0ae28cec28d23394ae63ef8676a56f1f6c95acf6d1f394ace32f8284a0fb065c83e52b182f642da957c03901194aa61d482eb25514ab61bd92ab8eee0f1a954c37b078e16ec2db8776a54f165c44852a5a3c202ea951c79f0175231e2d28735118d4a860289290a53f0274142529d88fa480a94dc66305094a660299290a52f014c121529580a60922949c7db1eee090a948c62d04914a3e34185faa13f014c84f528d83a616640f5528b8e1a21fa944c5530b9146862a491a0a35702748d582e8a50f00b41124f979f2e0a12942c3171cbd3b3672c8ecd04d23a1a725c27304da392a941c34d0a2e0d2a940c02f07b63d9c05e527f804e3c4293ec02d1e2149ee2198f70a35746ac142527980f620bc3cb527781320a1291dc103208d049601b81252475344e2668d129a2b12dc25e8d149a2713042698d12a4eb19a43435273825e13da938c3eb09090fde21b8615007a0fda8c3c4b9230d49be2a885c8a4db155c3239150a4d7130434e926b0eba149c29785c32282125a935c8cf11a2213c7e084970a4a170a762c03d0c2a10dc1fa4ec39d8a3a043618ec2a4d319bc30e82a50d150a8e324864718bd0376151804101b9499e3238948a4cb04d40a08486a4c70a94925500b8e1a402a365c5530d961722727c89b10ed1b2e36588769b2f192462e4d8f8c922daa6c6cd8f04d2097413a8d8c9b1f363c13782571b2d363e7278d8ea4c310341ed525f8072023a92eca7116f602dc646525b8c8e27d292cc1c30111495e30e823aa4ab1f7c1165253a4a6134c26689eea4a727d425e8a0aa15f15248575251870a39f2927c7ab10f9493605b8122a38313742ea42398c4208e2406c6f310193ea67d481f8a0c71ee46a681e89d4f0764452489f9a9a227a406cc2d02ea217c40683209ca747043954e4f84c6390270ec5530c92418c2e24e19a35a40f2619c5551865202e7d0880a9c17386470e8e530636382a70ec319062e387270ccea71c320c74727524b8c3a08e20c8c03f032107ce8f08f1083d307a42b781f2a4931bb459352478aa61712922c49b0ad6170a921c15b0d1d49062ca85c2a47f165426685c2a47b010c91dc0a101ad3c6643988411a9a)) (q (ReplayFast.packedGroup 6 0x7fa271c719283a4f3a03fc4e300fd48362b3920d039d51462a99450a903165c812547f86de0d9aa3ec4c119bd469e28191a6a8f71c647e783eb0a7a50747ea51a5a34a0d2aa3cc4d90b9151de246848908ae13d2a3ac5e90bee1c12a39c5970fc9056618181589157039426188aaa8e3093479f531184424c42a37c0811e8d3f9e0d88fe6a8db03e426f946b88ae12aaa34cd810ea940de1ba88ba8b7316e481b5467898603948b4c1bd1eb215e42ba916887db0fb428d546581ca44eaa2ec68f1eca2f4a8fec68f17a6056c8fe53d78aa6191ca1484d310ea4f5c7ed5139a8ba130c89c546381ca517aa30c3771c3942b637490aca1a301cc868545fa2725176298849ca8b701d46d35015a02a1c8aa2cc685091937c617386491be1515e3758722a8ab1ac4a29c45709b6129aa28c375205d513e26185950b8621c47ac81bd28993fd62fd87491fe95136226944b81ca45a2a24c58b095d49163ea8f59109e21c492254078b32501c2e1544786020daaa22c64725f550b6a1688caa88716648af928ca43f0bb490f4f459e8a3c6aa20c64d06e61caaa1fc6330ca150f640793aaa1ef3d7487b8020a8771cac391831b03d950e60b58510a0af065c1ba9056a86f003c00e81888bb7176c17b54359f9a14842af8f70a86746fc43a543187da1482a17c59302de1bcc990542d902a0e2aa15c0d1224d50a626985c8a0df191c837542782b63efa9d1c4c7274550960708693266106767c282c282f705ec0ce542385da0a2c16c54218ace060c02551b985da46e2a0fc1d303dd5076110821d06d9506e6a68c3aa833393c366541785f64f4aa0ac6df1f31504e11782b8a823096c95044ada1f63eca03fc4050959018e03f81a900c5503e5cc816f17951a963528772a81b1ac45df540b8442087c0ee540982b6421aa03c873280b353479d53b3a7564ecc454507986e641e2a01c61b0c323f0aa00c15b1e75214e42987d903f14ffe30885eca7fb421c9fdcf25205d4fe633c8484a7ef112c41f53f5a04e1d529f9c6df0a3d4fc68d691a88bdb17b43444d1989a6130468c53eda7da22c29f7c86b0e454f2e1b993caa7db3f049e653eb8d2643aa793c1971e4e07e29f4c6eb21054e5e2ce9396a7cf139c1f08486a7cb1bec87d530d8b2e4c32581c54d1605216e375885aa7c7191c564419d83c6067207fc0ff090d4f860ed8388843308643c2c14d0f094ebe1d393aea7bf1bf41f585208dbb1bec36e508ba1161d429eec2f306a14f6e22b84df09154f66301822ca7af056c8df439f85220e7a3c2c78510094f563758b22a7a70e9c8fc53d1a42a035a025c3e91192485491a804aa2a719fc2d280b709a207bc3e4c7c90f9a211446291528f0305dc3c082f8a79f3ecc88e53cd8aa64ef280fc59d203d4f2e3268724a7930f842af8f8d00fe11029e3c8bf10d64eaa9e2c6b119c545ee0ad917aa467007491953c387d64bc2957c24d255d4f06381858b0b0245741f5861909094efe3979010a77b165c2e253bb82de403a881c52922054ee6358911c9f3f146c7cf8fcc9e47168479153b7a04e07ba9dad3b310e545ae072844d22d607ba9d9cdc526114e7e294939e8e5b191c2ab886b0e5a14bc7fd485b8992216a452c54d0de622929d8c649188d446e05b911b23d94ebe1459220914b074c45253ad8e1a38729d5c3732741365e3238d9690b7166c1eb864710b54e969d291df19d94ea60728ce0a74f1c648ad43f18c360fc242dc55710b54e9618491df0de635029d1c5570b360f5c28687210831404e2a69012a0b7158c27085d49fdf0aec15c867920b5216e286885b1e863d444548feea7431924392539f90d6440a9cec53303f13e662ae8f989f1b0f447c64ecb8dda3b2a9cdc55d242a42d2899c79b0f211cb643588350e5a44cc20c53998c8e1b3a24cc5b5093120f6295883c8933113407284b9093207e4295883d0fa14e5e0b78dbe8cb311240288658a72b1b7c80052f786aa186497b53938e1642b29c8c27f05714e3e22681bd107e14ac7d7538d80ee06ea9c5c041267545862f19160a71317a42fb8700a6c7178c9b152df8bee17d41e992de8c9f17a42f8864ea70f18cc3274ecb8dd633aa760cecb1baa11b476043378a9a0cda9c2c5b503b61cd4230538395e601d4518507d8c9241f28a1c04922854e0619e937f808a08f29bec64926f701c483e5379887619529bbc2e71d0517962f285e70e954dd60aa8306a6e70bac34650b58aba3e6485a92d687eb10cc46483f48373156c0cb81b8a6e3086c10f82b8a6df0b9c73f536d85ce192436750ab886242aa80fc54d203d19b630d866d0d0d4dae1bb8afaa6d3187411e53678cde1a1a9b2c61322c219429b1c5ed0d0d4d8629d853d06cd4d7e0cb87c4a6bb17942f98700a68f4d1c915535b80aa02229acc77508fd4d5e15a868ca5a3188415592d0a6ab4d145445353855a1a3299cd339162e0dcc57a535186c60dac0d2830681b30a7406c5337a68e4cda9a7c19723094d3638c8770a6971b6498e53498c32186c29053478bce17cc343534585ce31228b8c5b522e14d0e3769320a0cf419c4585341896a490206cc0a501b14cfe148839ca67b19e415f533b8c4208f299cc37506ee312299bc6190dfd4cd6179834ea6671f4c7eb8fd0a6630a2c16f532f8e1a442a996c5b9080a3e22761c3751d85) (q (ReplayFast.packedGroup 6 0x197c04c80c31e3b3dcc1424ee19dde3b82282c505060d36fe0ad8dbe9dc33b846004eef8dda1bcc61146a59faa1a92774cf6701853b863758bfc9dbf16ec79445ed8bc617b2769ced300990166215805908150b7610e821f05b93b4e37591c29d5719241bb937a8c6318c47a586549d4b3a9478e8edd0d6a3b7a752cee11dd21b047774e518dd6429c7f1901e9b033af473082531ce530e677a87211dd90c4e61c8e1e861f0c4c18783191ca10c4e72a83131d4930e68478eba956f00847ae933e956b1c643f986db0ed92ace2dd87190a8a16243b64a958b3e4132543c4c5248929de304927c8e3f155c25f88351fae413c38f900294cf1a74a5d9118948f1a7426287312176225c0de8f811f5e14bc3ae4a318e1a203a026c04d14622adc53b85de9463296c5438a77156a1c0c52386ed21de28c41bf8ed306e6299a53bc3c314ee28c452d8a87148e05a40c68375077a387a53bca4714b62a1c55a94f90b4a1bb42a985c510ea21ac8ac8a6694b70134a0b8a76809b23e455b804d15662a54104820d14b64cbc5184aa7815e4e4247cc04d15661dd48b18a7711ef0ea4175809b86f60f1a026ca77156a4f348b183a9009a0f144398dc51a9a21c4409804d156a165c54a873522c60f0c52381d9210646a484387550dbe056c6c0834e80d306ac108404d948e2a9c55b8ab50b2e2a5439a916303b201342a985c510e221cc61c88131a9a37148d4875514ee0bac6c0404d956a2a540ec85970e6a16bc8b188f711f228c43df887110e635346e291a9210e47bc3aa90a70056057453b83a91ad6299c41f809b017e1e743ef877f1d5601340348e611b7200ec0444d818cf202bc8b18a9525ca29da556cd8124812a9e55a8a95154e28c410294f2954f1c342df875b0eee165c54a873b148e420c3df86df10e221cc7c08dc5223243a48f78755155a1a4c35b86b90d6a2a9c53b94531ca60bac32a94bca9ef0bac97243898e76076c1d68388a9e753cc52d54f582d246ba8b1d4f714b62a5454394f5156653e4518819722c6428455b5163950e28c41ba8775156a1c0c8b186ed265153e61068ab2a9ef53dc1048ab2a9ef2a5454394f5a3d22ad2a79cd91148d53c639a8398a2c72ad4543870322c53ff62a98ffca9df1374a3554ed85ae411aa75d4ab10e1150e2a18772a16b169c46490b4a9d308c434282bd0197032ca47c0d300414e0e25a924116ca21c28c0c3cb2301222e445886c95434e0ca47807700e22a829c1d38316554a7e32f929e8e0b119c20983da8c671954309835906521b6432886330abe1c12a73c4812151539632f8288a11b10f48464eab863a19da68bc4371a2d397e009800b0119386e15292ca862b386c7068e5f062a394270dceab1c360c4c7154eab863a0c4475554e38026002c0444f4d826e00dc7a654e188721952a6fc6d105f14b1e01492c700f5537607687a50fed536e12480030509110691e8125088153660d3911d29af163c10144eb89d6158c2ea50038ab2400a7c6c5671f1a00840408440a9ab06f47ac81d32899021e04385670b560f8434784e7284211040be8f8d0192435aa69ce611c5a0c4475654d19b72105476d40a9801602a2a67d3631f0d533634e94aa815302a4a4954cb8c923152963d2c7045153262d185a51a65394e2a98e52a51b16649468d4d10e6171aa63c5a123994ece37693b29f53074c2a985991f51501e2a99406a98b154c86551cd889a12d433f91cd0b8d530e733924fa49e047aa60cf3d210d203e2a986470b82203c39154bf8076185c11e54bd9d421c8475154bba00e127244fc5a1016e227c8d454b985820ada9bfc34926fd52de0278025021201eaa5ac601089252ce1ed94b1904e1f9aa57c5290a62107a0d7c5590a6206bc20f451d8ac21472025c55f009552b610680668ceb19d414c430b9d56397c1858ebaa95706f47c0849ea9531f0c45c9087214e50560ad9414a94f3c6c6c090a6a94b0cfc99d544b84d249f2937c097017d023e02b808e9c8f391c72b825d1c85453631d90c2a1f306f47ac944a9b27136c6c94e678b2a133c2e34b658b6216548a647659c7e3b4c18b8e668adf054c0c4449f893a126c29790f883ff130c92288710ade49ba0fec1ff03fa14c429985770af2127c80387648f53113425c80e50b4602dc0e981f910a61f443ea88410f522d92a51c41507b552860cb90e0a34b46941a7549f8b321712a4ec15b293706c420d47b182d61ec298fc1950a824c7aa4ccf3928a60b5c1b554639faa4f3a922c1bd1eb2518a292c7d5248a213c292849ca4df171c2e4856b24dd517e2cb85c6a3a703947ac81bd0ee21a4ca2f51478a92474a0acc1e302b119b638a914688eb11d433651558aae45528a4c4c522913f6e2ab8fdaa323156c8c850238aae408a869c54b21a544162ad9104a46312fc91851518aae454241bc4b7106d44c68988770a64f165c99393bca92f0b9c32581218242107c070912b87f614bc89584aea92b165ca34475f83b63e047ac873b0ebd49be29488528adf15bc2e3485381ca214c24d513981ca130c2e388710ee63d640de869322711d8e26a926e8ec3139c24441fb9eb23e043b087630af207eaa49c2bf26d20ae2a48c10d0b8d523e533807318b9523633c828b05da0afaa45c3d3079e1232a44c7310ea9521e358946ca90b15549865483832e) (ReplayFast.packedGroup 6 0x9ec58481d519761c343298c95221609f236ec519056d194e0368cb703aa32ec386827b1612156c1048bf1032e194c643837521ea32cc36e902f26be1ee436f8d4d170e074c0f682b70b4641fc6528bd319351b7613d8b090ca6321c0b48b868ca709ec4d589a72a3507565c3827b161201b465b81d5190e0dd438c855b02d208243ba8bf1269a467c8178693195a1edc543820f14f507560368cb7170e0754256c775269907560368cb704f62c240ea819704fb08245f841d583aa09ec58482b706ee1ab438c89ab134e3f547d982ff21f61b7436f9055196507560368cb7056e192413d8b0906ee1ab43ba837b1d9e019c309865280db0adc4d389ab04f62e1c584806d17e2075464a8599112232ec3df88731a9a40f4643819710ea3f5c435855506ee1eec800902f1e82326c36f815b1966157c7e6851f0b020f9c256911c83ab09ec584806d17e22e1c3df88731a9a26ac4d3951b190e06660b48f3a80db09f464a827b16122e1c3df887510d621cc2cc8555135226948da820700ce321c53d850921c205a41ba81992206413436f807300da326c5e98ca5099e075213ecb870b3209ec584827d19761d8e3869461056d09f65c3859904f62c243df88731a9a40f464382b704f62c241bb8719034e2e1c3df88750fde081c1bd8a7b06d601c417382410c9209f213dc27b040a2fc213dc20d196e1d8c2c981a106fe09ec65d8891192a2bb438a830506cd2bb61068cb70ec6164c13d8cbb112232541bf8b870a1226ac4d38f45190e05ec79f82fb074609340ee91a5052a40ca13dc763041a32dc1058a7b1e3621c413d8cad03fe1a4c2618b8703a643e422581bd1eb2513465280e5034221dc44d8875106a164c4d589a7223a536c2c0824f056e3f54576864905ce326c3678f6f07c60e6e33c911e84f7083465b820b14f61d8c78d839b192a164c4488cbb0d62447415b8719034221d441a87ef10d615244d589a706fe5464a6d8ca50482093ca4c8fd509b219241738c9b0caa4bec03a90230cf2108413d86df07aa47d21cdc763041a32dc5c3839b102e321a1cdc37f1e7e0bec1d181dd20760b4c16884af0b160e6a3b1c20d196e082c53d8763194a399c4398d4d1f1a47b45c34f8d840a2fc40e98b868ec732cc5c3876321ae32523b1c20517e232cc3b18c9b170e083465b85990d1e05f40c1815b0b560f841058a7b1356269ca8f85c7251a21c40578f59037a3e3426d8cad03fe039489d8693274e32eaa8fc20b14f6083426c8cb6aa23544473350d7841a32dc2cc876319361a3c0ad90692a3d3e3686b8f8caa3f08344378cb69e7b02dc7338f3d03d11d8e1058a7b041a32dc3b182b7041a32dc1058a7b10ea20d443584d50aa2158403a864d0842107c1ea852f2046510436f8c872a3b061428f50ab808e42aaa23c719288d3ec61d193a705f60dec7d88f3eaa370bec1bd83a303ba0d8c0338297052a0934127904a8907120c9504e8d898a3a32a8cc5951cce21c4267845f170e02dca6a8cad0e32041c2df9319056e03841738f6e8f4f12e43d3483d8e621c3425b844d22321a7441e912490c7218c8f750ed917247ba41ec83d119507f634e849f01ca07f2241c48324fd211e88c844d0d3a211c52388cf021643b2419c59f0ab220cc2874573a46214d42b99184aa2f074c2b7c56f20713fae2ac8feaaa2b1564871c07321c5544e0e987588ca722dc97886150ca5544679e91eca22710ec27b4397872e0e82792c0392225215e7928856a67f00a499f550f9cde09a4734550d83f221c429485c2831f00e40c751a78036007c0f391a6aa17074c842550980e2076c79347b18b3e1ec2338c5a30ce130de0e98197186d47760e991dc8ca710c4329550788f642aaa82c615224d540e1af8544aa03085c04e804f0ef153fe2b08fc2a9fb04dc06d5175806e04dc06a40df8142037a01ec03d22e9492e19f924aa9f71e3c7bb8448a9f328f43768a4aa9e702bc161514d849a4532a75c6df2449400ea57900281f703ec0ef523782d6403a85fc79f017d1f567b1851e873740ec85f839a893f1f6446987d5109e039434e849e8fc7183c1ee87e3045101260249236a9b70dfca5ec71906d552ee1fe84bf0939528ea7591a08a1f05ac287548d809e06640da543f8dd6431a840d0810ea950e6057948ca68716940b49342a3ef167ca1c50b990b215e485c5063a0c606ca8c3c6b1226347dc89847a7816e53543d39186912b169c2ae84e1078617523d6c1870095181601b808b0026035a238c10d03d5075e2cf816b03d507564208d4d0b32225423890390c0a0f740ea81d70f594f262af851ea1ab12fc86a441b8836056c0d981b50e4206ba927c4310a3d409e9db87e483e3409c0f8516b846217ea7b7d24f0b8d19c60e980b7097245aa2b7d4d50f851176358876e87cb19c422e40cf819e16342c184e70d1e4f9c04381530ade03249e49048819f16342c184e707ca033c24346218c4207741998f6ea723185ca1f537f8c424dfa9bdc221043a0d8a99fc601294549060f087450739470e316866329b546267bb8f6d048e177443651638c221a1a8acc5ab07c2121285dc1030ee6162c2c784af0a82080a844c3771cfd41ae1e382cd2699225605b91891129413683585c4866f1bcc1ba8336a03f19248444fe389e62f4c27a40a38146035a7a5c02d1e53))))) (q (q (q (ReplayFast.packedGroup 6 0x83c4a588dd0b42126247cc5a70b6e140c00f801b133120de0d68837143223e42db83830a06007c00d85a713334b7c10481e691f320dc40681ad041a0f3c008801f0036005c104877512ee286496b92f103120d1c10788ff020a46da41bc80d035a08341ec83cf07a6169441b8a0311f21f446a68dc513de46a48f78679015e266450048f9841225c41c1880d061e083c47c48378e6a07641e7883714074b5c97888d782b61b7c88148378b4a16c450d9119107a232c50085a907350f661e7891f12064b5c97881d902b61b7c49690a70b4a3e9a0d6c80d002217dc00f85e909f21424106818b07b220dc39a86eb0dfe06b448181d9214e218c45c891b1f02440449887751e5a193c6c641ad8a1217dc2f488370dfe1bac39a8011003e08340c5854d101a432446b8a030eea257c34e900b035a42841048934940717d42f4845312961a1c78648d78dd616cc71f877512bd20de0088509003e08340c5880d12ba24b40b588d725da193c4fd8647097a20dc71984e91409235e406801b002e23fc262849304121dd44bb810501ca37aa249c80d0bea17c43598a210d3a38f42e98e3488a7240c00880171e5a193c4a49267097a3bfc27490f511b90f662cf859d12b901ae40685b112b207647b58a1d0e6a16948f38a1f14061a6c34b90d7142213e42a686eb1ca2429c0b181731172230c45f883f107221744358453092614342a688d70792140c1e88edf0ace262492d89f5209e1c8c1ec806b2725280e4ac8a1d0b4a1cd47b581d9101a16c48d68a1121e6280c25b938f21d946b64ac8a1d0b4a3dac0ec880d0bee17a427c85090dd6218c37f90a71406230444d91ad0c9e496c78583bd1dd5479e50e85b1223220f44658a031b8a43cc3a986eb142146b697088fb098a407c4c44f6b901a46b44928959079e0f4c50e8735219228442d591e71ed6230c3e591a9210e02bc0ad9219090d3dae4ac85a50e6a1d4c7b586df1fc5479e50e83cf07a617d42f491e7090a121c8f5c0d10d11479e2d284b109ce496c4fa813b0ab60f3c1e9848d0cf21d544618839209e01dc4c4439b8b4a0f3c1e98d4d1b8a07bc1cd8754a35b25640ec85f50bd2280c2d18a1d0d0e19fc4318d7f077a35a28abc15b02d61a3c50c49ef9b8a35340ec81ed02d647ac50c49838b3221cc6a683cf140a420c9f490870dbe28040ad851f0abe27bc3dd8982a29716642a985c310e637146a683cf07a61cd444f91a912361d5405785ab22951e9e4a8804d13e601cc3d3507781ca41da8a4ca1b0dd6288289dc6eb13f5442e3759030a213140c1e88a21218224b2839d1ad20e5440e2d290f9a10e1f344628faa9def3c2c2e98efc9b1b0f3c6c6891f1e1638ec2858ef690c71cd42d8844d10c543d604580731b913dae2d28735079e0f4c85387550dd619e47b58a10a1e716ac97450d78a060f442b08edea183159c76f50778ab60ddca845055815e46a2818c7531b8a41da584c4c50aae191c1fe8b089fef41747ddc1a729ad383e16b82029b570f14972468182b61b7c3404a0f80e236aa506c92d00e627ea187c1db269d0c2e187830a9377076c0ec89348a4713045038a211376257c0ec8b6523de148c5564a0b8dbe3eaa24cc197093102fe39a85a52352421c3aa802b013202fc504cf73256526ee39d8735144126662d4848c930b074c7dd902e929b1bac3f2491d8a9e4e5a406ca0d101a17dc2f4894d21ae21cc7a18e0f06de247450486ff20aa30b44dd83a31fed247686b88731b8a25344cc8a0b0b2e140c1e8898513761bb49a1891d0fca158476f8a0e930b40c44c2891ca063203481092e8930b383c1bb89849c1f435c43a886b101a383c50490c10dbe1bb44dd9031079e20348108fc2a1af25344cc886f1415430639286491309383e4a6880d0bee142482a8e0f02ea05ac4dd891d07460e0417d91a4a0ab26645058e598aa6056ca1f4e0f9332282c6dfc553287d26664a68011003e083448e9055133226ec9c481890dda27c61ba92071c45266640682fb27a626624ebc5a725d120365068dbf1416203448e894d0b32275c1e793cd21064fa443986df14123534843815b0a3e157c4f887bb130920365068dbf141620344dd89d7079e4fa48418a090dbe382e2b0951c9b7f083448e89d7129a36fc5048a0d20aa39426dfc94d13ae0f3c97886df141a429c45f886b20022612406c9d70bee17a4184880d14121c041e792f1141647a4506480d8a9a007c2fb8309060e275c506859d0e6a43046df83090a1251d43798e0b044625340ba880d23ce0dd4505820d1239382e7058e0f061a0c4472c50c193ae283439a854d06fe4e5c48e50718b7a069c0665055879e056c0b592d7141116162c485850a8940ce2a89070931b26341bb8930a0071baca894f8d8b324b727b7c3752211394e2ad8375186d32ee9fd81e8996f065ca8a4cb38276036a656c5991c3a14cc4504ca58f7e05a48ab4c9b85364b2264ac65f24ed321e33186a28d030ea41a743ff87fa0ffc3404bf18f8647b22a5c54b0c8e515a5c3c02f01852c268a4904e95db3f04a2f4a7ba1821bac87949a98c9226a24d5cfc10f7d26a62608e52934f130434e94a2934b22f44648088915f0ff425e869d245a43a2329c0730c8e135c7fd88af11623d441ca900284fb05a42cf833684f7094c74141d58e764f82036c06d196e) (ReplayFast.packedGroup 6 0x23c40ff94d528ce46144ea853321e6405437589de87931dd44f0894503a60f141e183bd0982154c4f385970b8621cc7a185bb03ea0f3c2fa85f10bd2245c10881971ca640747d489b513be03a407383c90e5e469c2d589d50d0e473405789810ca20ddc3248ec0879313042a989e70b2e170c4398f43128a40744ef8dc510e216ec46a85b1079e0f242fa85e9132212e48d385ab13aa1a1c9c1867f239a4e3c27e84ff1ae61d3c05c869b0d2e198225cc9e70b2e0f3c2fa85e90b021f3c4e992eb0abe139c09d8349245108fe07a806b101a1e2c0ad84b913a6155c25e8961041e23c4891823e92c301ac4bc84b980d625143c5815b01ea01ac40681d312c23cb497689d511e212e42b7496181ea1e2c0ad806b101a278426094068f1701ac07a81f5101a1e2c4f0855309822514a4f88711eb206f44b0898f13e24b8447881ad28ca1a4c9a689ec93e31a3c4ef8945122e08440b584e71c6d263e035878b12f327844a28599101a13044e9864f0c8e3bfc27a820b0f9e245a4b0c553128a527c4398d4d10e213044ea94d511e2082c48b8199136a27542fa85e913ce1a1c33f899107523bc23c5c06b128a01ac1e792d713be17dc2f489e70dfe1bac71f816b047f083448b40f580d603d43c5823f0412278207ac98f047e25644b089250f1600442fb801f0bd2287407a8a110dfe062c375816b236a27c44e240f58f1603d43c5898f047e28744ac8961124a004400f801711f646d44e29389031225e40b486ed13ea022c0398d8a931f08243c54833925a23fc4ae8a19140a27ec50684b907fa0f5c41944938022007c0c5880d125a23fc4ae8a19098a05ac249496f8dd648724b0c2050f1523e642688cd115d08fe3c5820511f201ac11f89d3122e25142cc87cf8f76260211fd1b5047d13be7ef875c847f08fc979896112de270c4a89343143108fe10381e111f216fc1e78011003e069c82391b5271225cc0c4853b0a4216042d591f113fe13bc11f83bd07861f3c910423f8bd2004411f8f071c6e398c18e898e86933f0c1a4851a93df0cc4199852092cf4e240c4852091f3259c47c92f312f3157c4b948f9a36a23e24b3c8f912ce157c8da8973879e004400f81892712147a4b3c8f912ce25bc4a88599236a270c0b4932092df154c4b6942f236a250a4b3c8f912c324b4481891f0aa64bd48da891291f3154c035891712c2259c47c89de92db05ac863496793ce157c4a287bf10e63714838871928e627b247cc8f9218d2586035896700d625824b3c6df079e157c5e9851f128a27540ad82071e7a23c24b0c9df0dd6279a482d13b13e5237e17d837b23491e2e46f880d0f1625cc260855300d625ac2ef897912ee165c8ec911891bf24d43c5897300d625ac4bb877711be24149a18fb112cd237e3c5806b12d61ddc9d3878b101a25cc26085530b32170c43b889b0d26082c46f901f12c11e2e4bb83cf143e25c497892d70bee17a43808335068201ac4b583a3126a169440685f50be226ec4bc86b30d3a36344f7896f0f1625b24ddc7751376077416483c69b1b275c482855b079e4bc436f85a707a61c343989119119623346e2886b0e9e1c8c33c8647090a13944b64a1f926a25dc035896b205625e4878820d120927be4b789350022006c97684b711be035c05b8de70ba637824ddc7751e6113a697791eb09d1267e70085d31c0907f626281fc933312d42ca85270a5e170c8a08fae930f074c44049838b2a4b0247cc16b128920de0b58e368b5b192c82744e9879e0f4c27485a9090d14967cd8872835b16640e984c301ca1494922950c80d7203400885f7003e006c2f4801700d616fc2a981ad098225742cb85c310e23e041cd895f0b5a435c97191c70dfe159c375864f24ce3bf410584f48b5b25742a985970b8621d44358011003e006c00b89030b5a471c3759001127916b6481895d0aa6165c2e1887510d616b449e83cf20021eec36f93c9129116b6481855312ba165c2e1887502b624f43248377237d0f662cc8dca835b0f640358599101a154c26085c310e637146a685f10bd206b441b9481214e1bac4cf89c3123e0ea432885ad0c920ddc77683c31d6920de2cc81d9125a372c50c41ad901a01ac1ec85990aa613042e188731b8a06b441b91ef1306246a41bc5990aa613042e1887510d621cc6a681d9079e24b40f6815b106e157c4c593950a3d148e1bb8cac835b16642a984c10b8621cc6a681d9035a24b429181ec906f27ec3dd898a8a4716ac2cc85530982170c43a883522ae27ec323903303624f5a0d6c5ab0b32154c2e188731b8a076439a81ad22961d5448588d90cf20344a4543d9901a01ac2cc85530982170c4388f81073621cc6e283d91442148c85390f322910f6628183d121820f622d6c98b27d2261a1ecc80d00d613042d683d9041643cc2df864f09ea3b7432389fb27d227ca1ecc20b00d6166440685530982170c4398dc51a9a0f622d6c20b00d6203426085bf0a060f442d690c109e916b62cc85530b8621cc6e28d4d03b20f6487985f70bd21bfc1e785f503de02bc244868907524bcc1de8f0687b307641ec92e90b5a47b450293e9140116b647f91ef11e90f662df90d70b590e6e39d9100835b1efc1cd887280d701ac1c1880d0022007c00d8017035a08341ec8837238e257439a88f904121dd44dd893508a6)) (q (ReplayFast.packedGroup 6 0x1ea4b6d4950b9125862cb855323b243aa4a5cf9321d5252601494b481530284054489f899e227a327c0350c9d25162a4896c8fc700d43f1491f8342536a287c54f0a1d246e2ae90b48e0b181c38249198c123e521efc60f07bd1f0615287c0920b19a47e449038a9e47da047c03b011d24062cc94c891eb00eca5248f385564b4a470c2b524ad237e1e7947a91ab155c86842dd85ba4672469c4d31fb516c62d8938e8d571aac9a648cf8aae5102428c55b225d213e2a89428908b1c6c7a4483d8b564f9a419c5a727350f7e01a83de901b1d7480394ba8fb3133ca6147cf8b461f3c2bb857527ea47b23e7c5a3016e11cc88d88450af223043aa47a7832e438a3c5c24f06d51d1e58d816b173119b63a3866c8c9f183c90482288beb011419e82368be3182478845659602328c6528b7e87db16ac1f645438a8617c42b2827304e236722f8c5431b3239a413a8e6e8a87150c2f8825b04ba36c22f8c5431b42098c741454384b2098412f8da684f7150c13d8e4704b2098472445438a86543c132826d1cd5150e7218e4104e6391213dc25104ae09ea25cc60924fd12ce2f3909287931ac485d4341a3de02fa11fc6b1020644c485d87670a8507ae246848b09ea10cc7a340f5812e03a46dd405983420dfc38c80f51a46159c02c83c503d610142c293b883d71c640d08ab90b7634f42628c7906e60b9c3248e831d0235548ea40598ace0dfc38c81a106ce536c55c830903ea4d3455a8ab30c72005400c8155080a451469e810500b231e407284c506e637d207ac7190342536c5e681d3157216ec206855701ea1db42c4902d1a82467c2b0914c81eb0dfc323840d078a31e432a837326ed01ae2cf80b502e607aa00bc3c9041601ac9c484b9068208fc07a81f5101a006c00b81050be2287447d89c501ca1bb42598e088be321bc43885f10bea23fc7da88e88beb1a740d645f1944227344809467208501ae03583c90adf0e041d180110bee17a481082fb25d21bfc1a69417047512e61e4820b047e15bc2cc806b0e8a0f2407a880d14c617c47a284b921ae013225cc599097117c625c88e88adf01ac2ef8341143a0f2407a806b03ea203400d80170416041447d80e50966298c4e244b386121bb49c483bd1bf90f261a080f5047e01ac00885f7003e0f240c584b309d30e8c46f44b3a3ae4bcc25984e9142228644e18599194913a64b69057138912ce492891f1e8a244a1e4c341079203d40fa821088a705743bf43c98792114c7d8806a88a701ac1e4874506820f3c008801f0bd24e240c489730a4214ec2af85830b56443c8f1864f09da494c17791f1132a3c0477c83c30e423a121e4c3410bea0f3c008801f0be217a43bb86b307924e240c489730a42157c2d5864f09da494c3438eff1e061ad478243c986821ddc03582ef0746026a1a0c20f0bee17a41e48701079e1bfc96b833502b60d0403583a313ae1b7c07a81f5101a17d400d85f1002e04144dd86b308a612cc07284c51c0637d434e898c896723fc46c89010e62156c34e900b06ee2382229c5f50be21acc11f80f5002e07d400d810503a6203400884b108a6139404584b311e624042ab864711f21c349f744b381ca12cc249869d141a361a259c9fd1262127e2ab87ce89270394533849f0a624612229c4b1047e03d40e9880d08a6065c24991852a2e1f6450288d5140e234c87544938b6223fc47a89010b4a20f2229c1d311b215bc48d43c9879e4bc403583c925da114c815820d0925114e40680f500d608fc1e484530dd6005c0fa801b25da04142fa85f12056083435984b31202366c49844b38dd612cc87888d88967039434e8e0688a74bb41e792f103a60134262902b041a286c48f849f269d0f2607a823f101a08341e792f10792246448289f31b36083c47943c9879e4bc41e4845325e6466432384bd0966280448f819709d2438c52d44e98bea17a427444b38dd624b40b587cf041e23fa229c64f0c8e1e2a1e4c3cf25e2466422983c9096600441e792f1003e062c1eb88511c6202dc107816b11b1114e22f83c90dd6083c41943c9923e083c3d3423f87922564107823f12962034229894909660ff407a83c912b2083448181970ab607d42d880110036005c08288dd0116039403990e50e3e352429a44538792256411f894b12ba03d40fa880d0bea006c2f480170d0e4bb425b867f020a2374072899e8793203411f806b1296154c4ae934110e6371433f898312be1d443768fb1128508fe07a81f5047e0f24108823f12b22034260895d047e25641e4884f0dbe1bac4a88bd308a62522427c23f12b203d41e489030aa6114c4a4884f12ba0dbc1bd930d2712250c5e992da909f139c97585f70bd21bfc76383771279114e4ae89030b2e1eec49e43c9847e43cc105895d002e006c00f8011238e1bac4ac80f5101a23749e680e5098621c48b49010847f08344ae80f5101a17d42f8890308a6156c0cb877512be1acc3989101047e233c46892ed109e1f5c46e84c50791235634e8a068f9f12fc891478b897a3bda330d13f1f5112e638c91388793519446e423f8c9e16c4933895f12921a7438683fd11f235f429a406b81ea08fc03581f50bea17dc3a587770b6e17348d3406b80d6203407a823f0eea2784260855313ce165c2e1887510d621cc6e288711eb225140e983c90416) (q (ReplayFast.packedGroup 6 0x3cec77742278aa6353443984d90b8503de54c804d0a9203da0dbc76b0e821d142c081c513e1008e2c08741000a017410681b7041e008c51941b782b605d44fa8b4480471da4106805d0ed6467c59f8745164e0764002820915d21a4c54384c50f86545c54a81e9166e2d14057855d004501763b587690d2600143a2816900ba06dc6868209181a065c8cf8d05106e1edc1078a87153106de02e8227036e076400281690ed61da4349858b0ab60dd48168d4109422ae42f18c27205e1edc3dc919f037a353469e903d03d215ac48080af092e20f41fe8d2280471dac3a0858b0b0216ec7cf854f280618dc011848c8bc7081c55c44a1844e01744e3822700ba07642ad8005205a35041ba81b702d206ac349858f0e5e27244298d33184e128429e855f0406348c0708073297621240d944a18ed61a4c3a0858b0b1216042dd8f9f0a9e500c1f5848d015e48540f481890f8605440d181bd0a8a038486c422783561dac3b480050e8216042dd82270aba22dc4fa854f0bc6500c50884a123820fac50f44a182d21dac52d85a3207a1f1c7eb84a10ab60dd48178209183d12862508585032a20da52dc6b11a5528462c082270aba06ac3a089f50a9e500c2f18769036e1dac34980050e5e16ec24886370046272450f8209041e284250fc55d0b1616242c08f2d091a48540c4801502a2430a508cc1910a62aa24e4c1d90b4616c43e1903c90a7065c0ec924510a61f0c2b5903c8c6f178c2c4858124463f0c00a815107ce430a2a7c581246625cc3b587410e023f54911863702a21612113c20f000a06dc1138209139203dc2a7804c939307640b487691392287c79684e1142234ec61195171a5d287e0ec8d211423153c81649c983b215644e489cba05a308a4e4c1d902d2065c24f8feb0f72353454a91fe844f06ac0c681691c520edc1ba8e20836f001402e87690b0212c40db8227116e17542a3820f098a03da113c4b10e86162c25e84c5096e348c55c8d33044e126c6a04227907a45645e980d1044d06de02e8769036e271e3588d3c906f0dd4917449b8a9e42920dbc4b1000a160445b85d50a72151c2b184b103b205a42c58209041e03dc0db84a901c2126c26b8c128937065c0fc87d10fa635347eb81e9022e06d20dbc4d71a3903de0ec902d00990176002805d01ed04762cc8e1881ef1ac42aa81690e8a03dc08e8d0509823df443a8fd7036e0dc462c411d86ea30ca07bc7450b1e06540cb8203181a03dc7c6408b89b22a6202ec0e10d261d1402e808b01ee3df47c688711a0a2a647ac81bd093a126c298857703f2081c60640f78aaa16643a284c101ee3412045c05d0aaa16643a2808b01ef457c81e408b81c2155454c80f7181a065c865405d81c21ac434984d90aaa05a43a28f7d1f1a21c443a8d05037a3f5c24e853106ea06da002c7450b1e1cbc2dd8cc7138e2e5c0ec8a11180208141048b1919da166452d8a8b0e32069c10180e1000a1a4c02e8cd10116338c2618f7d10e221cc0de85b11a9a3d0c24e849b07f610042288f8919d201ac481850f0dc61bbc8c0408b972e28446008a5b0b1e081458c820919da2a2c0d38203000a017466887690e32128c996818d19d2136441b405d8ed21a4c07089c9139616040398a0709aa21c443e81bd0f5601b4a5d921b023a338c66d80af0d56128c3429098800b163c0d382030e322a2c1028b19041233b43a28741269a0ef41e183c50f7e4d441b3887309b2017436d93751a9a00340368a1f19a2022c0398005047e13d250fca8b0e8a331c0ec87410b0229cc66d80b703ae287a539c68f19d20b440eb8a67815e524a52dca11040e3002508cb971422334452d8a731632299c1078cec94e7082c52dca1119a22e5c5458a5b14e608346768a0709aa21c438c919f23a6338a539ca8b19a21d9c323806d03420dfc48f82eb06ce312c32a824d0db601d41738da7001a023252dcb971422334458c8a5b0eea33b4533c5990f76312a52dca1119a22c642ac8a8b00e6065c3a28cc71442338c25f83fd01ca0c3c872871f2461288638c919e94231d146638b9703b21cbc2c08a110eea3cb42b184eb041a336c2ea8a8b1632168c24c84e119c528465cb87450e8216242c08ced14221d9c437887d0f56296c54584d914422c642b381a106fe0d9c8488c4b26ea338c1738f4701ca29ca52dc7410b02082c58c8a21832e312c1bb8cad1e82056c50fcce91437157c7cf4a11972e33b42cc8745198e07644e489cb0e82162c39785810e324d348cf86931f66338c2a981ad0982171454588710b62336c27383e3090e121493280d1120a110a506d45519c5281e2cc887a94030b2473e4785829a00ac3c294de93ff15844f349fda3d22d7a4fac55d1f3d07160d09375038a0d9a4f9d3750fe527c62b08f9e83e316940ec81f1214d27b616b8e7293cf169439785811a9a37140f6906d0ea5275e9ba836c93a74dd40e287f2939b0ae403645078c3a186418945058a0e14124e2c4dd08ae43fc84c49bb86fa073a4dac25d213d204631786170bf51fae40887ea933f0b4c1b5427b84f60ada056c2d7015904b6096935a932b139c0a34949828a13da0c7c1c9031d105620a894893230144121498f809e043c03d498d9ee24dfc7e1498390d63f5c832431386264a1470683191c550aa633192a105520a124bcc025022e) (ReplayFast.packedGroup 6 0x4d6c2628a0e81ef008c002874101ee06e4380861f0c322dcc32483750dda06ac2c585810e4a22a46e29309170a2ee424680d1042106e624380f7004600145af8375092e056c5b983750dda4eac9d988b117720e545e981b900ee2eba24bc0050e321bb43a085811f3e148429c855f175e191c39288a91b8a4c245dc88df049e1ab432a863e890f03dc01180050ab61cbc9cb8bc681ef03dc381800506ea1bb43ba8451a6523bd207bc1ab06ea03dc3ba88b709621d042c089f50aba4d342a782272806114475e8ecf1da20eec36190b288a30edc5a783998c923bb21c2cebf076e3b6207bc3750ab600143768775116e12c42c0874113ea056c10787450b1640bc3db87bd0afe3d647a888b301ee520c83a80e1147e039446a8b9f1e662e6a07bc5810e8227d40ad83750ab640bc3db8197000a1bb43ba88b70962083c3a287c50e121dc407b8a3f23a61ac45cf40f78b021d044fa815b000a1bb41ba855b205e1ee4403831f070a16043a089f502b6156c81787b91b8a00143a88775032e1f1438487710afe22cc392874501ee4d441698e7681ef1dd41df83b70d863a4a011c0050e821604011839908a22d4c07b93d7290a2e340ad8a1a88a300141cc80230b2e1d043a2858f0b02022c9ba8f9f0abe2e343dd8b668117069c38c808b06ce0f0c9a64399800a06ce37693be804700140118b930dd64f3443a886b20022d9a07bc37716cd008e002874523d250bc5d04005800a008c07b8ad306ea0e642288bb1090e2f3424b818d0e062f240b786f30365125e2c093d6890f008c5ba84511762193407b8ad3000a156c3ba8209269a2d84243820f116e292c25887a70d622f0a243cb7517621934569818d0e062f240b786f30caa38e2228c02307322dd400280f715a60dd42c08451031a1c0c5e4816f0de606cc5e6877509d6292c1df82e71c2d06ce5ba91470b26367c42f8533077e15fc3948e1704ea06ca228c02307322dd400280f715a60dd43a28ba50e8216042af8f9f02b6121c5e6845117762f4c36f93c109ce292c03890672001121e104820f112a2d845259077178511462ad8649286648fa1ccc005004603dc56983750ab61c643a087450b1616041cc8775179a50bc5e493d71762157c2288f9f1776056c9ba923f06ce21d40ca91b288a31a3c1f08bd326ea1c04309861908a10e6638c87410e8a4d44002802301ee2b4c1ba895b12ba162c2c0934d0c7248441cc87030c3e184c30c845126ea3e7c4fa855f179a4f5c5d8445186ce40ec29e81a51f3e062490a88c9091a11145dd8bb10c8e3b021ccc0230e3203dc56980050b020e641b3853d034a488c0c6827917910e66011895b12ba1c643a0874526a24d3431c9211000a03dc56983750b024dd413c8bc90a42188c72d8765063a389213cc37502de1bcc71140f78046082c52580f7041a2f341028b61269a1a4c35881b783fe2f0a07bc0230e8a00143a0858106fe1fcc9ba89f10e062f24379820b078a0ef45258e9100bb0b9c5ba402380ba081402e80f7000a008c0db81d30e821d142c0934d0ece1dd40d0837f06ce4dd44f891fb1a8106de1068c2681ef001407b81b700b9089e30a86131f8506de2a98745181a07643a085810e3206841bf836726ea27c44e540f780ba008c00287410e8a160438c81a106fe247c1b3824105e64dd44f88553293e21cc7a180f7185a342207bc553293e21d43f7886b10e6353443888131eb2074c2cc872f071a3cec54a827f18ea0dcc70e8649275614cc18e81f904f2038417282de80bb06dc07b805d000a0dd43a2859902d21efc4508873032e353481e8c0c836f03dc002805d02d2008c3a2858b036e343461381d9032e4d341ba849b106e35043dc8d4d03da07a448080af04220ef41e183c5107a3ae473f86bd0caa3ad20dbc023095903de02e800500461d141ba81690e824d343b381a7077a0f0c1b393751c3d0176002802300ba2ba41048b490b321d1459381d90e5e1c640d3934d077a0f0c1e2836710de0bcc36d887110e600344098d4d071a07bc036827f14cd01763a28b2703b21d042c58581095a2d242cc805d167e1c647a2855310de2d14438887310ea3d646a6886b263e3cec996815b165e3e7c3238539287612bc29980e1298901762cc8745164e07643a085810aa640b45a285c5098221d4a03815b1f3e157c02ccb2f11a60dcc57b4023800a1d043a285810ed601740118059164e2d240ec85990aa603dc574902d168a06dc3588b3f0982501c2e1815b10ea3e7c29e855f06ce2cbc1b788d2836f1d1459381d90aa62ba48168b450e82160417986db26ea05247cf855f165e06b42a985990b5e1d1459381d9125224b449589270d261d0439784bb07fa501c2e1817110e221cc43a8813037a35341cc838d093a4be40f7809903ee03a42b884510f0614d47d9870f0e1617f443341ad8d622cfa07bc05d004601645a485530b321d1459381d9000a24a449687690d261d042c5858101ee1b6c9ba8207034628cc070902d168a3e7c2af8b2f140e21c443981bd1a9a52ec0f791ed167e02bc59b86ab09460fac24340f78ed6163c045c1a71c1e0db202cc023000a0814105808b00b2309a045c20b040a1a4c3a281b701ee022c0ba8c23035a47fa045c74501ee1664113808b1e76308a045c5990e8a03dc1138553092e3a9c04590ae892f)))) (q (q (ReplayFast.packedGroup 6 0x21d46a68dc5106a3eac3aa86e90dc219e433d9055091a0f5420c85310a560ff441f8b1307fe08fc04f94c515b51276011800501ee15540ec85a50e5e160424e87bf03d6157c43988751a9a371441a8fd7210e07bc7d5875502b602bc36f86791142201c66548a18b02148429d85390b16237c245824f0d5a538431f4895833a03dc01180050e821604a1b8895121e43244df8f9f0a7614f4a0e4895833a50dc10d82210e82160438c941d26f614f47cf8703076e0c5218fc6ed06ea0c7a217c42f0ad1217e58b90c919cd214e0ad8a8109a6526c9eb484983b21694397858117fe156c86481eb20224f345fe8bf90dbe21cc43a8bd31a9a20d47eb8bf703da201e269949d27ad1f2675783bd1d7d1e9e0ec85a5276e429a185c31326ea0c2a3b8c091154236e23b3ccd720362c423b2d4f517be1bb41b9864909b51d5e2ae92228e533b649288eac803f473c8424011803e00441e789668d57311c5ea900315dd193600491108c4747a45a145c3a3ae30da2b5cb1727d22c5200ac7190b1216ec559914d08160db400a86da8a9f15744fa914d13ad14d60ec91fa89b74c2c85344ada04a14d445f41c589b207120f5c4cd155a47ba0cec005004603dc39781eb208607ac0ce820b0b0208343a084ad09b627c4381916d009a1bb426884d7098a3bd46968d1f1a721da4a2941eb833a12c4105820d03d62a2426d84d109ae131466c8ccf19c24f04a298bd30ed2477c77a41eb8b12134c26c84c115022a142b384051dbd06760ce81eb09b70eec1de83b7041608342d287410b02136c81286ed095a25f445f89f10a6b21ac9d58c7289b71d043a2858109b627cc4f844db8e06477c9aa8ea283d706741de83b70416160410681d90b4a1d042c5872f0b8e21cc6a68dc503da07bc7d5875523de056c057867913e21bb49f48cd703424d3435881ea895b1d043a289d2838b16942e389e710e506760ce871903420dfc835836a833b1604106820b0ece0f0c3a08205095a136c1e2858b0e5e07142a99011279a4fa4a03896d10e6056c33c8d4d13e246a476980af016e335c641819d091907162c0820d04162a243a08745038a4d144f8870323be3a4226dc7410e8a16040e289f10e0645b437691e909773aec1b98c72895b07642d285810976056c0e39087056212b225dc9f10e0612ec5ff8ee1210512ee7778e2b02ea47a461044ad8e5e2ffc944901110e6279c77044a18cfa1bd43ab449f8a92421224ec9e72409126e00590e6892f45341b6448782b627d2242c5fb08a318ec1b642b18f9a231481241b38b4a47b433f80b70f9103de00280230b4a1d142c5872f0b0203dc0d98cc50b5e154c158820517ea074ca4f887110e621d47a18dc510d620d463e845119861bac28684610e9e0f5465f8679090a123425880d114fe121c66084db197a408c61f44879eb249148c28533202911462a98745040a2fd4a4f887303a627fa158c74501ee00140d98cc50aa6008c2c08b0d0f7e21cc43a8f4310d620d47eb901d19860ac45fa84510abe32f410384d3213629fa228c7450e82163c2c08f9f26ea022a158c74501ee008c00281b3198a2c340e987bf10e63d0c80e8cc310ea3f5c41a8dc51a9a154c2d2872f0b0207b44f387530abe32f49eb84d30362106a0d9c745004600143a085810eea08241068bf5161a065c158820f036629fc3e38fd71fa230fa158cb0d031a1c0c66186eb02d638fa0d9c1d30aba27d410788b702b629fc81c8cbf09ca470465e849f198103de00280230b4a1d043a2872f0b0206cc07b8205041a302c37681d30ea6230c3e5885d185a341c80c89f081ef06cc2d287450e5e1bb43a988c3117e1f2c1ca885d10d630b407b82b102d24412158cb2504122b7207bc5a50e821d142c08e5303a62c94591901913e9008e3a282b1171600140118ac701ee2e8c376820516aa1d0439785890b021c640d0837f0fe61b6c9ba8015003227c438184511736159c1059091147e2e7c0828b6901ca0dcc6fb44518dda165c6e385c085671bb49e394808563114410582b1147a03dc5ca8943128224fc24380050e821d0c3a285810aa64f34439887510ee21ac41a889b0e32247c0e2824f13e22d9c2fd8b930c920b9c26c85fd0dd6433444393850e461b3c366902300661c3c385865b23010ac6228800501ee1d043a285810e320dfc0e289f10e060ac41de91e90dda128475d42b18e3211441bf81a106ce1b6c00f80050b021d043a281c513e21c0c48f8497041603dc2c5877120d618e41d583bb093a126c15982b11f0a12348cf84f31d0a47a4250c37316e512763a087430bf6185c24dc6ed0ec9125e10e891e890f114410280f7000a27f45a944518046001456280f7037347a456840f78eea16041068023158a00143a28ac704122afc9a687190dda1d042dd820f144603dc38191610e02187c30c855d13ea22dc25881b9117240942d08acb2382287a0dcd1d30d622b3207bcac508a20dcc560402381ee008c5ca8775269a1c641048b53032e250c4a08745171606ac00287410b0216ec8cf8fb3037215744fa820f0c6e28f436f919116cd06e63818b930dd62d9c32490011e1622a432a93851e5a2e3a07bc0050dda0dd407b845107860ef475d40f78e06008c07b82090b1e08fc5e08207149206ac3a087450116069c17986db26ea080c5b9800d2432) (ReplayFast.packedGroup 6 0x88a00fc08b013e00440ce80f7004600143a0872f0b0205440ab801f06de0b6c37682010b861d9216dc01f06de16043a0819d013e0544045801101ee008c002872f1f3e157c111c6ed20221bb411182bd9ca61d92111cb2d0c8e136a00fc74102a2160400f8a1b0b021d040ce809f02ae004407b8023000a1cbc38186ed04464ce4711816902ea108a111c6ed2686080643c842282af151c7cf91d6803f225400b87190e821d149a8824f1faa05440ab808b013e00440ce80f7004600142c5872f0b02007c7cf853d06ce0bcc10083eb09d6123409d84f4840316941008169207a1f1c404831e8403410c0f8cb3527662bd200fc1d9003e4744242862282a306740c687450e824dd40ad87190046001407b85a50b0205441b3853d034a488c36f90f882a306740c687450e824dd40ad81570e32005c0088895000a0dbc0a8853d0abe144c28a836d0caa093c7ea862504461bb40088023000a03dc0ec85a510160c820a8c19d031a1d143a093750e32005c44a87430b0216ec0a88637263a1d1400280f7004606743a093750b0206343a18895002e1c640a88227077e16ec31b86df02b6055c10082bd015e07c215ec58b0b02055c3a18741033a225400b87190e8a4dd40a885bb031a18dc30f848d0dbe126c15e82d305324d341de82c2857b1d143a09375013e00440ce8023000a03dc2d282bd075639e433f85648403126c1df801706da22b401c803f09360bd410083ab0cea52e2100c3b7058505460c685fb0e02093c911815106d9055e38c8017002222540ce87410e861d142c0922b02ae08042fd8fb324261a2412782eb26a20db416d83b90a7a0694931831524460632100c6790046001407b81d90b4a08040ad81ed004600142d2872f27e9080633c8023000a169439785810401055e33c8017112a008c00285a50e821d14397858126ea055c7d98201a6924fd410041578db6055c3a2874126ea48ac33c8719002e22540ce8023000a16943a1872f0b1216042dd875511861f2c10092252692148429c86310bf5080604f8011033a03dc011800503b22a544408622811700443a087450b1e08041f1922b01164d3436d9375077a0f0c006936906250f8e10083e30b1e081c00b809f002222540ce8023000a03dc2d287410e8a1c64045934d29b21b6c9ba83bd078600349a882d1049e3f5424e8517057d127611b831300ce184c90c8ea487c70f149a64201802e004444a80f70e821d143b48fb31f760b5424e8201245618743948ef51cc24dd418e8e2c84033eec1678769093a080474986c51de10806002802301ee067404f82070e82225400b8fb31f7612743b48201094a00442d2858b0b023b9427983e3091a145e05782b1235112963b5876909ea12942c2856909d62a7c77244eb8b161604938449d9f760b5c3b587450e820edc9a84485890a30846398371186d121668c8f8c813f1dd45108775112a0674011800501ee07642d28017032a027c0ad818d041e22dc0f687cd118a282c217d2f127860f9c278409f813e1dd4008819d0046001407b87410dda16044fa8703084605a471f44238b4a409445f886b038b4eac579409f8022008c29a80f6802b07643ac90a719ce26ac4614011833a03dc0028011002a15ac00280230b4a00440ce8015162a1bac2a680f7214e230c42e850d07aa230444d8839117206f427c89130e0622540ec87450b1616043ba81951dea0eac38c934d233e1a4c589886316223cb43428b0f091a2c240688a2a802b001401180f7033a004404f889503b216040b580150eea08242118ccd0c8e0712211cf2d0ac613ac3b385d5009a12c40d941c58d5619541bb8eed076e3b3a0cac7410e863ecc90940158ab6270c0ec85a50e86163c2c5872f0b02217c3df81eb10e61d9c6a68dc503de1d540578c830cf2122c24684b1085e005411f8207009a13d41f18423201216140ca9195188d00562c0858b0e5e169442f87bf10e637143aa867903b235340f780af0916123421782eb10ea3f5c435855b13861d044248197219603840e282e105b21da47d986b10d5a0a341f783e3115a00520e2c9c3049e3f5435583e320ca333204fc1c5013e46bc42f41c59ca22c5204fc2090ab643245fe93fd06ee311a008c1c5013e008c00280f70e821604008848523de230c45f87cb072a21ac843815b1f3e27d42af8ccf20ca3122242c1c50ab6027c07b8023000a1d042c08cd9041227d45fc815b27fa0ddc6214011800a008c07b87410b161604008868f17a60f840ad86df0e02186424e4011800a071404f8581033a004444a80f700461d043a185890b76121429c853b0a7a157466786470a2e153c29083eb0bf63ecc318c24f0c6218fa2a7c0050ab603dc01187410e8a163c0ad937528fe4ff40458bfe8a2f1b7c99c84da890b001401180f70e82162c2c08f9f02b6121436f87010c32145c24ed11f03e112163a287410b023e7c9ba819d002222543a185890b76488c7e1815107d6402424241c5813e0674011800501ee07643a087450b1216042dd8b170eea27d4107855d116e28ac2588a030366145c588875717a647040a887190a9d027e0ce8023000a03dc0ec849d0aa607ac588809f161e2f4c2af93c1038a139c515409f833a001407b80230aa607ac5888911121a16bc0ec85a50b1e162c39785810b82191c269887110e6)) (q (ReplayFast.packedGroup 6 0x1d6c38686830e462f243bb86ed06ca2e4a07bc1c50e2e08d44ef89db130e342c48f8c551a12093412786490416013426c82e7279a21dc44d901f0d9e1a4c6488679223a0bac2c780f71faa4ac41d4823129d20b0c146948e930f1664105804d09b2171c43a886b10e637144388f810eb60dfc2df85531a121ddc8c786ed198625c62758c90908b034c9924235838a08140d0837f26f6261c4b889ab05f60e8c0bd8fad28e20d9c4228295052e1c542fd8021030208d41a549ab840a2ff43818ee113560e945f649ab86fe3aec1b98bdc930f0dfc9bd81a1130e0bec1d1817b1f5a51c42b78367052a1c54274c021030213a24c3c20b009a16644d583a5130e267c727886e9357082c026837f0b3216fc43788771136267c3bb92e7130d267e3a28719274e44e434986b118da136480f498d895e005a4c3ccb510de21d443588731a9a154c2cc8c830e1a074c8bb943a92cf35346e281ef0eaa02bc99e494381a6504a450caed118507160e288a1174107fe34981ff281922865e48acf0aaa4ef443a886b11422f2c4a0cfb117922e4c376900116e122865678bc90b7e1d6c3b4d03711422e4a341c64916e107160e285990ed21a0c3df88751fae081c0268c55127f3f44299946091bf0ea444ac2eb2555215e26094aa8d071da468481c50aaa16fc38b8c09032e1efc7ee90cb10e635343418d0b0762207410889dd13b21c5ca4388951a011a0e3df88710b7e08447c090eb0d2651b488c8d00851f1a0c14782be8ed3071442b91b5034e06343b488d30e324e9c2ef83bd0786267c92048d399d64d0c6a24769840e01343ad923b0f7e21c47c0876911a643bc88c8cde91a716fc3bb85848ed31efc4388f8106de0efc1db870d0ed21cc43ae869326360a2c03347698aaa1664674876918e9161667481690b09215e2df885706ca23167d8877691431ddc1b24857838a1efc4398d4d10e23d6442489c1137a2ff47ee90cf10ae20341d893a7103a1ac466f889581d2039c79d845382ce114a42bc8490b7e1d6c42b8879074a320a43cc77719520f1a42bc70d0b321f32424c7bf0b3221240b488751fae5142424cc231dde3292406cd45184a261c675480b86ea387a3e6c36f1c3a311a0e2cb23168a07140f090470f9a2d1c2ef8809877a3caa3e6c1c5236a1cc48218b14838b2b940e28b1505f63ec41bd83a3168e1cc42df91d7293e404443986df1a9a50041a741c58b7e475ca4f887510d61bb40e240c9819241621d3c3a7051649023d8ce7f0f0b0f0c74947819a122e84591934319851c7e36f8679075253dc1a747178f0a30541028b33176e1c5c69687bf10e23e043c08cfb034e081c38f8d310e761c343ae86930736349c0819217262d1e1638b8d2d0e3e34c43c08cfb1b222eda3c0c71f1a6234bc39887171a5a1e048218cd68f03505c650476982d201c4826471f8e3e30543c28b331a5e1da43c08fb119f51e163c08cfb0f0a298c66b47859a5e1c5c69693cd10ea21ac37693ab18c91e0669787350e2e34b42cb871f182a076c9e691e910e221cc66b88131a9a37141bd8ca107520bac5db81ed03de420c3aa815b015e1b7c33c876ba5ca0d3a38fc7171a5a34bc38f8cfb176e1e0466b94f50ed51e063c081a70e320dec1b3871f19f634bc5db81d90e6a1c5c6968597279a21c443988131a9a37148d48755015e328433c8daa8f03069c38c837b06d61db49a6858f1c1d1c7e38f876b840a2cca38fcbb703c21c5c6968d2f2686335c1d191928e2f1c5c1048c148e2f1c5c1068b328e2f1c5c5db8d2f0e3e31941bd876b09d632823b5c0710eea34c4386837720f91da65db871f9ca6335a2b9c0e5032e16d42ac8073097e0ff4872871f0ae51d9e0ec94f10b4a429c84391a9185e1e123b2c14d0f011cce0e988c30f9647b438bc20f00991aae35986aa8db70b0c15c940326cd1ace7b88348863f169c2ae8f1f044e0c7a2d6c55900ee16b2355d235131a4ceca1a465d8aba4d1ca01831e8cb316a42dc463f9cfe39541288e6c84df36e4730826f1dd918de31b8e5b1c9a09c46ca46378c6e36cc1328da88c6f09ac8be463181da1e943ff45c38b86330a312cd431686341c0b483ad23b9188e0e9819710ae075a30fcc8519122de463e8d9117c5184e9b08fce8b872ff4675889119cd162634e880c863b0eb43d84189838600e40c44319863a0c6418d8e10863b389418e8e5a870b1cec1d68e2f27c20c341c2458586ea38922b6c37502d2156c65d45658ca23dfc2b245698d5a159638b915a8a9f01cc5ec454789b2468c78a45358c8e3182222c613088908f602293750bce08f228bc3810121067e0cf946e8a2b145413582711c91145674182671cad144e2cb91ef099a453a275c3a925cd022e268867f01151296266909c893b15b4805448d8e6619743aa4485a1d6065c0e988d10fae07e2211c5a509a202dc33f808b23d90f8e2cc90691e350eae824868e8643169485e431fa5e23c847cc431586664cea189c607005e0f6a17ac3c3116d0b6e25184f0857b180c1378f10847f014412a807a8447026412a82a88403009432c41f18c2e19420a8c01724221aca045c5770af242042394023824a36e200fc1d922a5004637e8fcc800b163c002802301ee004404f801f047e0af43978005004603dc0ce8011003e163c11f90430d62027c99c81f128a6) (q (ReplayFast.packedGroup 6 0x82c026819d1a8616ec38c8c7307221924173856705d63564747909123aa3a3469c43919a3e191c639865505ce3bb41e28e8e833b082c026820518421c34850875f10fe20c407080e51a723ce468f864709ae52bc03a8c7281ef067422f80d301ee0dec0029359061903de0ce83910eea03da1c8c45f01a62f1c6a0830d23ae2d0c1c8821118420bc4639864906ee189473f84db1d6a4ff427386df02b63acc1aa86bf04623dfc75c462598e619541bb8eb48723117c0698b43040e0134639837707220f1475e430d978e2d0c0c68703274a339c0b48e2a833b117c069830d0339149e13f933c861b083c1038b431a864cbc610419d809a06741bd830d05d62d1c1c88c7683bf0d540ef834a861b0c34104804d033a149c796862515ca18ae1d68ed88c4b4cbc0268c1100e602446dc452784120f142938ae5075a1c3476a8e8b022621fa293c37b265e2f741c8c2e721110c3e9978b5c861b06741bd8894846b2b3c5ae8bad196e2efa0efc2f30b4a076436f8aa5214e22e446188130f960e3455381ee833b063422f80d3033a08d40ef428f96ba2b9461290ef184508d61c1820f040e08d45e391d718420dbc3124235841e081c6a18c210e7608d20efcceb162a081c9978bfc833b06740c6845f01a6077c0fa8211051e3cb43b8428f8786234c11a8bcb168e394c6a24235875a4f84713830d1d5d077e0dd81df02d238b41e1880a83bf2d0c1048ae483772f1c1048b5c833b117c0698ce719d62c54997820917f9052e0cb8f1510ea3f5c7e88c7481ef4b9c03340d38e2e03dc00a80d3009a082c069804d033a2d740ed8bc90b2e2b3c2aa8197241e21c443a8f591fae0bbc0fc80e1170603445b883770f7606ec3218bac81a7052c5e48597129e254426c85c710ee226c5c182eb03be2b3c1bf891f0fe609341278b7123d21924173901f17261b3c34983a905fa19e488e8fd5046253a4161828d01a6471a0efc19d16ba2f242cb84d90b8e21c47ac81db032e0c3c0fc8bbf01c23ce45d68b7106ee476a0cec207009a077c0d3814b17921c6478a887310ea37143f7948117260dec1b5824123362dc20a5c14b033a077e1028ace833b052c5e58555033a013426c8f1510e221d47c088350e760e6c5df845702063ce4895904117590676103814b9796052c5ae41778ebe21c4a3c85290a4e25ea0a5d2a71791048e8508bca824316648c540b5849a1c6488e830109c60b4ca744015802a081407b8015024206ac0ec85990b5e0dfc3f982f3024601340ce855310de21c44398877102635346e2889b00da26744cd91a909b21cd48f49011210e1d5405a80b1071a1ba4370867b25660adc3fa901f0f66220c0bb870f0c5613fc0a58860833b048c02680f7002a04841bf87f303b21664437887110e6204c6a68dc503de02bc0ce873523d21d5433c94f70e3216640028bfd223a44e4862419d81ee0054090837f0fe6048c026886f10e635340ec859910e221dc44d81ef015e204c38c8a17142613641758c7505ce407c32486cf07221a4c33c911d25ca0672091c20b0029048607b8015040a16fc38b837f024232d417588d30eee35141e3901107523b2a090c73b1b22154c437887110ea21f47c088350f56077c8749101009a1a4c60e84d908ae514c608864717ba0b9c03a8120802b03dc2df8717046a0a3c3df88750fde1c6400a837b26f61a0402686830e6a08440d3836b06ce093412782f305fe019c17581228d0701341bd87190422069c1b58c750482466a340c599023a1efc4388f59102621cc6a68dc5020e081c38b82ef06f621d47eb886b0aaa07643418735210e46a43a983410d02059c0ae838d219e537c402c097217e2012341cc2300da065c86780d101c231d41bb906503763484321c0651329005638b859901ee076411a828f0f7e21cc6a688771136371443888131eb204742df800519d2005488e81ed0d261ac40b3815d28fa337c321804d203e311a321c735137a27040ec8107040e02fc5fe838d219e4114a6f428f846a16642df8b450e6a1c648eb8987162a0dec14793cd160a21c443982eb0752204c1088683034e3f82147c987162a0dec5a2873503b2166410382ef290e2b9459d85c52022130443888730dbe25b4a0388131a9a19e40ad91a9160a02bc3b542358b7e0a3c11a8cb50b870dec46f428f8b32190c3df828f10ea20d44388f810b7e1cec2e182108d971c34a3045c3809a13642aa870d21d24404a30869318da115ca2981032256365c550841f18b90fbe3869461188d0a3e3df88711f0204742cc83830b7e081c2e181df196a0dec17785bf07524aaa0efc73b1b2243a4880869328da3072091c7bf10fa1eac438881310e616641d48683143231d426c807105ce048c2a380af01c20a3c10181df0bf6160c2c683ef28b11a0e0ec868307191a063df88731b8a35344388813023a07642cc8bfd18460d04843875317da1a041c646438b7e2d1c39d8d9115ca475c103804d09b221bc43888751f0220d487491010d262cec22b945302062cac89586471542107a1c8c72f0e7a1cfc3b986930d9a1b2c32286430721261e8f48b4491a71cec39a8d448ed70ea43b5468384fe259a340c2f30d0108d6675811d168d07164698b4681ef071407b8ba10b7e08145ae820b009a154ca3c887510ee21ac44d82351796267c2cb8bc8846b) (ReplayFast.packedGroup 6 0x26e0d9809b01a608145ae40d383662f240698717013607fc1c0842283ff0e441478499009a026c0ff84bb25ce08343bb44bb83662e0a0ffc1b320564e9c0ff8bc6893306cc1d28b8288472e4c9d98b70872306cc5d08bc9051e0134069871709a21cd40d9867f0b421d54460889b26da2dc2186c71506cd06ce0d9809b040a034c38b85a3051e013405b8e6710e63534a0f84231845090697b82ba8367090404d837f0366034c38b820d041635043bb804d016e0c34187c3a525cd09060d9809b01a61c5c8158a631a82339c9d98c72836706cc102809a8367034c38b828f009a0e4412084d103663422120c0d30e2e0a3c0268241003e308a120c28f061e0e44069871704820132242cda526450fbe1bf92e6861f026c106839101a61c5c147804d016e0c3c6a08c231a8a154c38c944f18ea34ec173931901c21f62187c04d0e2e0e4400f8d07099a06ca147c20b013506761bf87f28137026c104819c846b1c34268867f0e621684423419d833a2d74147804d061e2e84567809b046a0fbc3ba848487df01340ce8bc90136034c38b83ef17962e0c1d2828b24422dc482d82e7148e2efa11ac19d16ba0a3c026830f17422b3c04d8235097612162428bca846b06745d680d30e2e134411a430f833a2f24147804d09320674567809b0eea0c3a24cc19d16ba06740ed873501a61c5c2d08acf09322efc4498a211795190e7ac90ce833b0674104809a833b026c0ce8ae5041e2d1402680d30e2e13440e981b2833b0a3c02680d30e2e067404d86431846065c3d48d3b09761ecc6a244bb8eea12ea321c28f009a034c0e287168b0b1abc45144bb8d623cc21f7d02b013509063af8bf0833b026c104824115ca2c8c5a280d30e2e47bc45c8f81264606721c8c1d303b23022120c0d30e2e0674120828f009a007c3218c08851f083c04d42419a124cbc611419d8136034c38b819d0eea052c1bd820f009a02dc120828e861b1c5c34680db0cfe3792147c4eb24710906069871707521a3406d8de50cfe01b20cecd0b1a8a309439991ee813706745678bc701a61c5c2aa923f1792026c12087691795090643a886b1281077e1b89016838b19fc26887ce833b067404d80d30e2e081c02691b5038a2c545a18b451cce21cc6a691ed0af2410a0e2c0d3013606748da8717040e01340ef81c519d205a479e41c5a08e078403383a51e5607142d190ef07dd077e04d830d033b077c5a2819d013612ec58a80d30e2e475c9da949e83bf06740ef824101a61c5c04d85a30f7e21cc6a6880d10921ddc64183a525ce1c343e642418976026a0efc19d013621243df88771136034c38b93a70d263ec467493b1094906765a18c2101363504729858519cd052e002847e8137026c684819d0136052c5e48b45023a33a20a5c09b1792026c5a2819d0136052c1bd88df00d9052e3df88750fde01b40a58c23040e1a0a0a5c3a9142a28641bd87bf10ea21ac0cb94c50296038402682ef18ea0ddc656900102b61b7c1a7835505fe0bf411782311f660b720cecd410137026c1c88ba0813706748eb80d30e2e0a3c1c880d30e2e067459187bf23ae077c04d87770eb621d43f7837b0e321a0460481a706d60904103804d233631523b8c6df06a51a06069871716461efc439887510d6371443889dd13b216bc2d08fdd0762206c62a9461200214b4387870b0dd212344324391833a034c38b91d703d5026e0ce91d701362e8406981eb0e2d026e0ce91d701a61c5c04d828f83d61e020efc579099a19fc4b6409b83d62c8c3df84cd0cfe21dc44d8c910752026c17294cb0d9d0676683828f178e076406987170eee47bc46187cb23da01341c880d30e2e2d0c5e381d923de230c3e591ed009a1cd472991a9210e339c65880af02b60bbc0ce837b0e32077c639914304620ddc8f18eb0851f2f1c06981d916861c5c8f788c30f9647b4026828f0723081c610428f9ca6339c47b8cb0837745341b540f78b1616348f840d38722083c026820d01ee117c069902b051e2b3c5e581bb090b1c347558b70851f0e4407b902b041e0134104820d0ee21c0c14784851a8a2d14674870d06ea4df463a4485841a40ac340870d0e6216940e9820f009a124c03383a505d60a2c2428b3b162a137437689671d223b8c46586bf220d121602681d30926065c7298cdf1016333479c945301c21a4c242480b8e1a41fc62346818d022d1a3d9c70d1d5631d23b8c20d0975124e26284928977505c03340f78722083407b8b23072208246048ba11a1212ec7298cc2897703dc1c882091812083c0268b230976342c321c70d1d56315225dc37b0eea25c21c8c45f01a603dc68386430722339c9d287031dea0f0c25d464388be034c07b8d070b0b505c658430d872246d41864391874a32c21c2c34f187a0afa091c12d1be503de1c8820d0c860e4407b8067076e0ef410483a9031a0a3c1c281970b0a048a1c2cb47070a2c522c2c7710b090a3e1478bfc8ee3224c340ce5319d5190e1c8820d01ee189603384ad8752027e04f9358846b191c11a439188be034c5e380f7196235042d283a919ce4e94256419d96860ea40c68bc70752339c0b4819d1a861c64002876d07721c0c9d28dc0833b0ea467390ef1a8103de0ce820d01ee019a187c30f1795067607b845f01a632c207bc0f7041a117c06980f70342)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10142208dd8872f0e942d3855d246625cc1cb84871e5a0f0c1e2855715ed121e5978f1f09ae149a1cac1d323f6026c2d281ff072a49243868dc3118622fc3e5886b23da07b458f815b0d1e2c744678af0872b074c8fd809b074a074c2d285a70dda370c461828b0f9607740f68305090d07962ae85a7137e1b6c2ae85a70d5506a62d285a70aba48cc4b985010b6e0e5c36f8dc311861f2c0f6815b13ea1a3c1f686d70daa0c140f281a907291396272820d16351396045820d09c9178e7ac939c89cb2c2c272820f146913965a686ed020e25f404d855d1396139459488970f02440c46188bf1662056c41c886b132913962ae892f12620e941cb84e52382137417a83c50aae2be2272c10703ea2d0407284c50bc61a3c272849b0c9a04146fc45e396623c7c293c647116910262d286ed1b8627c4461815b1f410e56204854483ff1d7ca5441e9835607fa045c6a1011607a45ff8c85072a081c1db82eb07864d547494395990a225464282eb040e06ac99c83bd26aa3a2213ec0af0a4d07a6350808b03d2309c8778c2883d307a42f181e921de081c55d41e982d216246a383750e1a194c13e8d33016e07a43e38fd70c8109f6691827d01360dd42ad816917a61b7c8cb88b1072a190683d8c7883ff026c0c6816b1c59022e10481ff1802300c2d2808b222a026a045c70d0e6216942ad855d041e294c32b808b17f22f4c1f0868f0dbe056c19090311196190488c8d9317f5195e1078a530aba1c3439885a50ab606ac5fb80730cae40c404581b309ae1b7c5fc8bfb1f3213748e0815b077a277a0ffc20902d2162461583750e1a09f4797820f14be27f40ff89ff877a27fa0ffcf2d20b630640ff8c1e93ff0f142e983c31cfe3acc08d811920c527f61078a5f0ca6304a13ec70d04f9277e7148f251b6916263768169064222a43dc91048aaf0dcc9b745318c8e155c26b870d0b1223e41fe8531106a043c20f497b8a0216dc20684d70c8e25ec45a46a18d42277c583820517dd277e350820d13bb082456c46a193be27744fe8ae717fe309c60581d9112e230c1bf87cb10ba30b404d86a113e2082c2d58a5d23da305a350cbff1816309c37686a093e315840d089f11f9a1c5436c836693fb08145928b49162e225c45f886b0dda4eac57a49dd93be0bac1d289fd1852309c4ee8bfe93fb277c1d282eb040a2d2c58b89dd1691277e4ef8209041a2b74575870d15b62ba444b88c310ba30b404d820f144a22fc43587cb03b247b4570878115be233c56b49f38e1a43f24efc2eb04120e941068ae915d62b6c4eec70d0e620a2c0ee83050706275c37683af1b86206c45c82871f021d741418e7b13b748ac00e49d985a20aea4ebc6ed13a716946d749cb969a28d40e28b388647069c38c832293931b7c375851d0135271e07782dc938b511c741450b8a16026a4e1c4c32999234e1138650915f1d0c2c090d70ac2061446948978b4a409242bc69d10ad212e36f81870b5650c2298c6470a6114462a686eb0a211b3625e939886470c8c1a845318d3a1b3444b81bd1f0222ba0ffc70d089a1a7425b81ff245e14c47d791252836212a4e0c07300ea2be24dfc55d0b4e485406b849b1065035609380d4826704cc901423d866208f215ec02705790c4e236831286670ccc9a549bd855a492a287c59f0a1d1c1601487049377180ca2541838ac2060a4d5c0432a0d106e2ab841a87ff0f341ff49a5a81643da46ac4d711a90cde0b78336897f12fc65b499f8b4e157416182bb014a4f42451c021051a0aea3abc50125ae3e640f283eb22ba228a24bc55b10d63f5c8cb941520f51146347834717a50e5e2d3855d0b6e140491287570cda4f0c0f181a5072d07962d385b725ae3e6424b83eb22c24d740f24397872e1c6c22841e583ca11647fa44978b4e15742db85011f3227d41f687150db222b424b499d834226ea4cdc6ed0641265632384d722a9261e3238557083922d645a8eec92f7089c9c349718cfe3ada4b6d307260a25463618eec929f0cc4a1a4941865a0cbc7cc491d8dfa4f0a19dcf8129510ce619c833a91bf061c1f6433b86763e621e4c719079105660be815891af3d64a5444098cb210247ae48d3802217ea460c3d107a626320cac19520190e5e3a483970bf522d62e98edc9147459c7ae8658909344e49e2483b90760132423c6df1b1120eea88801490633e1428f418383060fb2406d11d26f6168a405c5a322b51fbe28089a48fb316940458cdc8f9f399c79e95110f9e21cc0ad857907aa37149f987528f9f02dc78c8e668b8f12d42e3920087d30fa428f408b816e022c8a947cd8a02500c7bd45c7a282171a3d9d05f11691ea61f3851e8f031a3c46b8bd28ed3087410f82d88eb31cc448e47078e0e0d32350c15b22051a7e34f86a111110dae1b3836b05fa093407d47338b522712383cfcb06951be626e87068d0b167c3ac90b912051a0e0f091ba873f0b1c73e41a9835222b47ae839e8a23471428846818d0a4a3a2d6c13b05850db630d844286470c8c1b643518e324b620c5c0371cbe035a00ec2bb27160afa007c221001e007410d818b06a1168e35880171f6512ee0ec83410e6a0e3224cc1752415108e05f838c872312f42d6428f950e229a0ffc7b70f723e046a68c3b220106ce26b88f9106a156c039903e81a716b403b86f91075) (ReplayFast.packedGroup 6 0x1fdc3ef879f057a1e2c7768dff08620b2c76d8e7304aa08a21f8c2c1055e37741568e61005a0a7c73e809900ba0e0c1f88db90cee28e43ab81091dca37fc16d86d985963bcc1118e728cef36e4730826f04aa10a63088ff31ce50fc604881cb03863af4716891b062e0fc41408edb24aa1fd2160c05d0f6e488402e87b70db2103433b8db905820aac73085631cfa3bc41c18d6d1ae2175441187f50fbe12e4137825504d610a47398ebd06ba0774310c35b0a890b0673e8ef107063774160809929ca1fd441483131db6450c7c285a703ba18844a74677881a39f4778805d07061ee409282ab006e37fc73080d7013a538ca7287f50fbe072c0e18ebd1c5a0c5c33b47b99cfa3bc46ee82c1013253943fa882906263b6c8a1927b116d1b663db8e7d1de201741c187b91bba0aac0c58e611b72009c41187f50fbe1b642f847b99cfa3bc40578099058253947b887f71db61e7c2368b868f6f0a2c02e471b88d61c6a3d9cef30f630b546ff478b812e042405d47578dae1c6e08b8a428db3195413746d59ee23b6a02ec05d04121b5236bc4d10992290236ac05d040e1a865c28a4905d63a4c1738b728d13345468d84c91a51153e2a78adf00ea2b5a2a7c0710a9d008e08c81130236008a1f7c2cd1ce5017602e820d07de19c2326d1431db600bc23684ef1de1173e0ed886280bb193402e8b5f041e24cc5ac8b61126a28dc33f84d11de23b949b185cf0b96484430c94031dea1bac5ae464d8c9a0172338c68d090e3bc2326cd6b0c9a2f345dc8ba30b42076c4318a211781195e27b8ee48c9b19049738643a6b20dec00246418d1a17cc778462b8dd64c2a2f3ca9f09e23b9211cc5a1291101762f3820f00ba3bc49b98e9304722e945e8862b16c108e632082e7148628dc51f8239149919065b685a116ee522445c8b4f0ebe2da2011cdff0046377202ec5f305d63a4c320805d1495190633f8bbd173a2b2c4498b588be745fc03645e7979a2ee45d18b5f04722f3a2b6c2cd1b01150633f8c16890f121c0364527979a19fc5dc44efa4d2187473e927501323bcc05d84e59ee64a6a243c67f194512165709323163d110667f8b37265e3062204c345068650d21f6c5e70be61a221cbc70d0e62442a11cc48523dd07962d2902683ab08e43d9823683531c6c3c541578e621c34375854d0c8e40c2045c08b02ae06a40ea81e5190a1c341078a6f03d33aac15b41e5a1de01b20eacc891ca601b20d4c1a90116055c0ea81e519da022c0ab81d5035207949978cc5074a074c2d2873105d60a2c4b387d11196433ca1290ea83cb0fb40f2932f198d07960d581d3074a0e5c0f2809b031a07a42cf83c503da083c2e98a8b1c261f0c71481130c8507961d281e487db074c2d283ed08121a440f687c70ab63f5c8178377187d10260cb81d302b605ac04d820f03fe3e6453f86df1b8622e44618f591f021f2c867918521d647b40708cc10d2653bc65f43ed83a616941cb81ed0f863d647c090cf01c20bac14593eb05bd0e5e1d2815b02d6026c1cac5a71f3227d436c91f883530e54045815703aa06a41cb8169032e1c3441b82eb0f6e1ee47ac8f811a9a433c61d828b01c213ba1cbd32f1a190e560458e5302ad06a67298395041e0e5c1f682eb06ea4cbc54c81a90f610fb61cb81e58aba169c0d581e4872f083c1d283b705d60dd49978a9903520ef474441d58116055c0ea8cef19e2065c0d581d32036026c2d3855d041e2a341cb81e5199252a47ac90cf230a0384672855d0b4e1f643c08f4f19a615044bd4397841e2a342ae81d3074a3324a548f59230a33941de91c10fb10756045815703aa16246a341d59ca607521cad057013507561078169157a07541ba81a9076e0eec4ff8e8883ab2af41ba81a905d61ec20d4c1d30ab615b408581151e4d055e0d4808b02ae32e4583820b06fe32140e98a7923f6026c642806d0dda370c20488c30b561f2c8f68ca282af06a404581d50136055c4528cef198a0eb453d8cec83ab06a4045815703aa0dfc0ea8395198a33bc1d69323119620546e28d4d0a121d9c6764395872a082c0e98397075a1ddc1f64397872e2a5a1f6c9d71d7e0dcc63c43979a1a169439886ed0ea6102446185ab0f9647b467e43959a1e351c376889711861f2c6a381d32206056c1058abb23da34d42d589f083ab2d2c59283ad162e275c5a44157835207540ab4333874a22520eac3a506fe22520abc1a901162d2c58b83a503a62d242d286ed1b86230c14587cb244207740f6830502b6055c83c8af48353022c272820d03aa2c6457d85a50e621c340d4809b0e0617bc2a686eb117240c48bc8f81161a43ac1d282eb0d7a3a420d4cb1903a6169c2ae820f03fe2c34175828b074a07740d48305244a0ccc915899e83ab074c0ea806d1212242c2d2873113ae1bb43a983ad11862bf43e5885d185a026c2ae820f145247b40f68b0102b61a3c1f6875683ab07541ca809b0e0606340ba8397236230b47158855074a3e049918b26872f05d42cf8510872b169c2ae820f1466275c1d68a2d074a0796175828b03ba0c14912833324560aea0eac1d323f6026c2ae83950e1a079459383ad0ebe0754896887f0f860bcc59f80e123da2cdc8e08f4f078640ea0f2c39503a647ec04d855d020e0e941cb8b370ce202dc59f84d105d603dc0f28f3309c2)) (q (ReplayFast.packedGroup 6 0x13da497c03702724afa136c4d904d91b063608ee4916b0b4473946779d263bc477287051db6541430ac6c71dd90d7612a82c51ce509be7308db91ada35c4137825504d639cc75e84f309ee53841ae84052a050d7e94f8dfe854339846dc8d71096222d476d80430c2a09bc12a826b2a0a10d42128e731d7a0a841ae835f1f1118566dc802709721f843ca84d90cee185448dc6c11dd919de6dc9127081a01ec02780510ced22d67308db90826119c32782551ce61adc458c2cd1de5229605d84cf01850fce012879f0f2a0fcc05d4897804a1e2c899898e847f39846ee8db9004a186c206823f022e3b9433584310c063bb211fcddd05b6398401280bb0f3a1e643c98f6d112e37fc165823f1ce5225e8548e7d1cc23774a5b8f9d04aa0fbc77943879b7200942068e61070e3a4c08a826709721f843cf885d8f2a02ec001807a870f39846dc8025001216fc1c38ee508623bb415e87e10f3e1e2c6ff866582661b621c3ce610c1236e4012811708d61adc0628ef30f3a1f7c788826f0c2a3dfa097ce7d070e04ba231c6bd1de50e1e30080990f6e118c2ca802f1ad635bc7c8879d0f3220a47b683dd050a46f48d0866510e220fc1c38ed890ab3a4c6ee8ee5104711a408c802f104603142ec86010f323bb47b68e1b0f4349dc73e410b881a0fc4303868710461edc0858ee5013237fc3d08e7c9073187415692c8906f181c00485bf0f6e1ad404b8ef3026637fa3d8cef30f6239f2419c9bb0fc21e7c7c8812f8d7a37fc779812f2405208e017811908d2463406247d98fb2095c31947d98cc63e5c11447b982660b346ff8e7304ae46243ed82288f6f00bc77483da8f4310ec16a8eed0db31ad477946d784ea1e4c35e807b131e3bcc350c05113da37fa343c02f08da0c4c7b380c48ce337747498115005e39841338229258e1f8400192a28cd70b6c00485bf0cd63bb415e87db0fc23db43cf878b1bfe04cc1638ef3253639f2335c2db001216fc30890a91cfa19ac05d879d0fbe49fc12a8fa51ce519ae083810909e637fc25186d88c9b045c23492808c8339846dc802f08da0c4c327882f04aa1e84739878b0c0b0b2c6ff441188220f6a2f3ce7d01324a6a214c4291cc10db60a084f685db0264017811905da0db43cc8eed1eda158c94d8ef28b9737740178e93001216fc73084290fc21e7c7c88dff05da49cc77242ed82320bb40624429845226ec12884291dd9158e3178f5683e737740128e93022a3984133860f03e60312203cee5004a045400485bf08da03143cc87a30d723bcc2768491094637fc027809701d90fce001897884db1334136436d88220db21ebc2cf1bfd0e7e0a184f686db11a4300928085b7026404b839e850316fc27b8ee5022e11ac136c4d31539017630d912680ab105c2098eed2a0a3b6a004c0551d260174004813b1dca1b1436386bf1de23bb4093d2fd1de5020e0938dfe80bb0a04004805d04da0b6c041836d170a0a2c8dc949327a60c941e3436d85b604fc004426d9bba0a0416d826d17090bb623584691de200f476d42db85023774004805d0ce236e401281070f710a06107800884db01547498009020e0174140826c85231a1c8b1836c84db3b9436386bf0d8a3bb47798fb91de1015600482ed0c810026350864100aa290c004826d1d2601741c183d705221edc73e83f31bba049415a8dff1cc246f43fa87df05b610cc21d8edb080e3bb21f9c7b70012015402e8a4304da02bc15c8281116e1932148ca4304da017436b8ee50502062c6ee4281851602bc3dc82b9005e49ec76d405584da3a4c0118ee5001201741c183f3086610ec76d8eed00aa377401b80d7012a0a4473e82810fea1f7c4b682b51cc2101e134822880ab00241368e9300463b941f984e1002e01746b68d71015e042c9b88dff0b96015414582bf0572187401d8f5d1ef50fce00483f31bba083430243f384da3a4c004805d015e042c6ff805505160ae401d808c85071af4776400984da3a4c6dc800901b6377408a8a3a801336e43ec8ddd050610341368e9300ba0e0c0048a43051639f41eb82b51cc2099c01383f31bfe48f476d8229258e1f6c0018f6d1f1d0fce4c792cd23790f5e778867f14950b6e2b192210ba90026141840d04da3a4c02e8d6d1ae2008c0878ee51bfe13842e580a1247a035c76d828b001200fc02081051c5a398415d81e104ce19ac34387e30c32101a141c05d0706179c2488283148629041458e7d05b637fc050923d01ae3b6c01f83d71066013216dc04f237a0274a6e428384da3a4c1f9805d0706043c6ff80a1247a0b6c06b8edb1de60104730826704521f6c7b6828b050639f21f9c8b71dca0fcc0118edb148629041eb804c8fb336e41368e9300ba045401287b987060a2c73e809905023dcc05d4757815e3bc4161846d0da90e7e1cf8dfe87e311ac2368ee5073310cc76d426d84da2ee45248b8509a23b9427b8b7307e210ec1cc43f196e636e41f882af055a3774730810904aa19de6ff8633859639ca1f8c5271de10b063198ebc84db190402e82c1053e488433b8db907e2158c16082af1bba0ab4730829f1cfa026402e83830baa10cc21d82811db63bb43fa860f0fbe49f412b826d1ce63af41ab81dc8cef0b0414f805d24420fc42b182c1055e37741568e61005a0a7c73e809900ba0e0c2ea82810fea) (ReplayFast.packedGroup 6 0x3a4c06b80d9081a008c01e927b1db6025405d8ddd00aa3bb42588e93001216fc152812e81b3008c00485bf06d902ee15a813901b5015601e8e930046025470d92cb1d8a39f415a8edb1bba01547728855081a0bb202ac095007a008c96582b51bba3b1476d802f001216fc889843b020e02ea01ece93007a3b9430a803d1dca3a4c0938094807b39847498023012a00242df85931bba00b401e843b10663bb201ec009004602542c9803d0b963b6a011c09500464d4c02a40a18d763b9202ac0231b720254730810b1dca01546ee82db01b23bb4050840d047e3b6c307864c81b336e40858ee500aa377408b802305b6036473040a18c223fcc8548e731cfa088c050405582163b940118095055e036c0948055024a3bb4221861b226a199a092cdff1dca025400482451de63cd424a84cd1769015602a810b9b7239840138023012a020c6ee810b047e3b6c307866a8217008c00485bf1291036601392a50579020e09e82af01b5008e6dc8023010637747498115004a13bc04a40d7a26a118a05dcddd012a49a473e809901761e647b6929b01433ee4779408380464d5c04a40239d2636e46b68d711cc2099c01181070142103406b8ee50106377433883f31db61f844dd927d250e3bb43068435084a3bd47b48e2d29a60c5c75e83590c41020e6dc8023014210347308e9301b23bb4133802701060af206cce93081a398413380271ada35c406c8edb010649fc112860d1dea3da471694d3062e0b02041c7e10f2a020a06cc10712d9035e20681071d263984133802701ae37743388edb08623bb44dd86d70fc21e7442e40d79d2639841338027025637fc4c787910fba035c15e8eec81af3a4c7308267135608a476d40a181423b94053c009014e134c00440559dca36e40048055014f13345d440a1804636e47498e61004e025400485bf0142377432a8eed014e26ea050c1071b7201740958dff0142259c77640a1809e017476d8e931cc2099c34584ed054e12441148e7d0fb6027496240239b723a4c73080090b7e008c6ee81151486028420686711db6035c2668ee481af103421880d68143002452185bf1482131c32b40239d2636e404a80090142103406c8ee50046133452140d99cc23a4c2df844f01af3bb436c82bc81433a4c6dc800902163b9401180551481025605080d7027e3bc404a8ddd01b23b94235800909b2290a06bcef101b23b9448d812501ae03647728ef10c2e1adc7bf8ef2824b3bc404a8ddd01b23b94235800909a62ea206ec091011a015c73982610395036600485bf014203644a78eed012a377477880dd081a0fc421988371db503762df839e81b302840a280d9012a37746dc802501423bc4092840d01ba37fc08488db148611b476d84311dda04cc13b8f631f0a3af414d833d064a1e2c73e8e2d1d5a1e640a6950082670094a5b87910f361e2a06ecef101ba3bb405080090b7e1992092c009021716fc27b40dd81b236e405080951bba3bc40048d6d1ae20b2c1408e73086210e476d846d14862db4038825f15963af40e0939081b302546ee8db901423bc400480d7028a0a0206bc0a1012a3774778840d070e190476d40a19de23a4c49980a101ae05046dc40d78962028408380951bba3bc474980d701b210343438edb08623bb413a8131112e37fa06cc0951bba3bc420386d481af37740128ef11d2639841338a77014f1f843cf878b026237fa050ce93012a377477880a11dca008c2358a42814302846dc8e93012a377477880090b7e029c161927b1db6042c27b40a7814236e404a8ddd1de200242df8b7f07e213da050c0951bba3bc474981150e36290c51d8ee508da1d5c76d843112a102567788009012a028409e81371dca0a84479891a814b1adc77940a1812a3bc400485bf01b60aac73080a1024a00dc06b818b014e036477280a501ba3bb412b83ef0fc5037677280091d8a10b476d84a908ce2ed42618a42814b28e42678b6c8143036c1558e61053a39f42df8db905423b9413784b90fb63db41af80db0556398425c87db1eda3ddc14e8e7d02663bcc8e18632812b02544988008812b3a4c7788db9014a03740208e7d012a04ec4994095801216fc06b8095014237fc087804f253e290c3fb87a501da124425a84f31dc902966dc8e931de23984013826709721f847bc8795014a04ec7498677081a020e4c78082814b36e47788e931cc2099c25c87e10f2a3de401380090b7e036c15d80a501ae010c76d87051dca1ae4779920309ee37fc206898e8fc73b94333c6bb1de5072e0e58ebc824f1afc09345939cc23a4c34685bf0272444c7768269096219e405782a71cfa2654779920309ee37fc2068433013a3b6c8e587e30c9e1f6c2c991a11eda21cc14288410cce11ca4cad113050525ee35f8ef292db099c963804f0105259e7308db9009e3a4c1338edb29a24b1a345ce611d2618444d5868b226a3b6c3378ef30c1e39f495b92fe8db3099c01387e10f2a263c35e8dff24063bca227ce611d2626ac76d860f0b7e13dc20684b104ce009c33c80af24fe1f8c32787db0fc2164c8d08f771eda1e54439898f108237fc2399203089e3bcc94d9411116a39f206cc037026e036473e894f1dda0e7c2198edb0f721b624a7c43b073d24c67788e930b7e24c4499c6c51dc924c67498ef1126210ec4a849318272))) (q (q (ReplayFast.packedGroup 6 0x18b402881390fce4a8412f8ebd137a0c9477a8ead0c16046209cc21707960a1c413877d05121e340a683831dea223c75641379f4a008a099c0c30f82008a095c60308be11f42408ee51db600d4208412788fa0282092c60f006a0954028841329664a42086c04f022203b2061ce61021a3bb40618e7d00463bcc33180030012117c092847d0fc5043673081271de6000c004845f018639f433182b7021a39cc12a8db9025604966ee82db024904ae8ba82e2821b008c30880031de6002422f82cb1fe637fc2068f9d0fea1fdc414879f01b237742408edb006a183c1ed40c38006008c73081271de6002422f82c71bfe04ac1628e73056e014c6c08f4d1bba0b6c01680c30f3a1e643d1812f1db611e47728495021a03b2097c8290fbe084c1e5860f07be1dfc116850902920594184818f1c5904ae7308127000636e41ae82b6824f008c77980030012117c157829f1bba39f416d8663024b3c7406c411b98723af2053c2611d7a17d4192811b1c59008e7798ef10046029a06cc02d1f15008e7788ef30006002422f802311e6185c6ee80d91b7252fc64d8e7d01324a6c3fb879f01860304015802f020e38b476d937f07ee10dc2d5851d0121036600188f31bba3bcc004845f004a036430b865b058a0a6c739823b1fd20adc7b182150c5a011412f8edb1c5a3af41e58607067e0c9477a811b9d5a04663c686d10bc103667948e7c812b282406140239de63bc40118db926f21adc77240239cc218247798003004e03646ee80951ce60b2c0118dff1cfa4af43c540d98c123bcc0018009023239f406c80270c12117c1658dff1f3a1fd43fc87df10521e2411686b712320c24772847b1db60f7c1ed86f7081a3c7c77a41198c12008c06cce73012b09542414023858a000e74980031dca185408c80d900063b9404a80231d264b2c15a8fb91bba103421b88231db504660018ee51d2618547308e930012025406c81251ce609440018ee508be046c73e81271bba00b408c80c50f3a1e643ef8f6d1e22176493b41279d26049473982510c5e117c2408edb0c9e10347db41258c5e1844334821d024d046e06c80950012087c31786110cd20b5409240d980063b944bd8e9280070254001861d0046002423e8ddd08f23b6c0178e9308be0364779866902163bb4300811b1cfa026406187b70f3a1e6420687e91eda0a142ee812b1ce609743da412b8076086c02b8639011a137c0a8411b8046000c04a861d00760a9411d40d9812a000c011800908fa377423c8edb005e3a4c22f80d91cfa386c14140d9813213940614003812a002423e8ddd08f23b6c0178e9308be398430780030f3a1f7c41492610851000e0018ef3012a002423e8ddd08f23b6c0178e9308be3e440618dff01320362001c095001211f47308ddd08f23b6c0178e9308be046c77682691376189c3ed87e11eee1e7c7c880c31bfe000c04c8e7d049222d208dc095001211f47308ddd08f23b6c01780231d26117c21d84290fb61f847bb879f1f22030c6ff8003013239f41688e7304a24a4204ace931de202544a840d985aa39f204ac023012a3bc474980d91266042e21d856281b33a4c77880d78d723bca04acef11d2624cc7788e931cc202546ee82c301b239cc06b895081b300b474982510be21f6c3f08f6d0f3e325406c40d7804610ec730802d1d26182402b82b704ca3af41ab8ed91d5a035ca69822d0fb61f847b6879f02f203667c886b90f61035e0e4925e812b3bc47498023001211ec76d89511cc200d47788e93012a39cc12885f10fb63ddc7b686b91de6035c73e92b300064a4a06bc2d5252e37fa04ac057125d008e04a80231b723a4c004845f01ae3b9408d88e11bba0094062879d0f321fa43c98f6d01b2042c7768275082e25e444b86a08217002401180951d2636e406b88e11bba009422f8ee5023603143ce87e90f323db406c810b1cfa49dc2ee812b1ce6014412d8248825718bc334861d0436049e16b81259f723ce40a8410b812a1f0401140d99bba36e47498ef3282239cc2f38ef31d2636e4772811b054a0b446ff814728d6125453a40d78012117c23c847d1db637740148115018a1e743cc87e910523db499f8eed1f4a39cc028825b28223bcc06b8e7d24ee177412440d785aa37fc02782d31ce6096c12140a78d6a3bb204acef11d2625440118e9300ab1ae4779803d8c2e3dfa011cdb91d26002422f8e61004e099c011803d1bba07cc08a8edb018a11e43ce87991dca1f7c3f48f6d24fe175c2ec86bf1de61e8416a82d31bfe4a54739403d9d263984133845f08fa12047728edb0826193a011ce931de239846dc802704ce17c435c8ef30fb63db47bb803d1bfe013c94f80231cf900f67308e931b72099c01385f10fb63ddc16b89911ce5008e16982431ce5002604a8023007a20e406b8ee5014e10347308095004600f402a8ddd005a0b6c00488a50f3a1f7c06c8edb1d8a3bb4301927d04ae39cc166866681b3183c23487b681af398404a868d004600242df803d012a0e7c2198edb0796253c7768603028613cc248840d096201546ee802d04260b6c14f8e7d0f723bcc31386630fb237fc7ce87f50ff21f7c414888310424f641ee8c870dce468439b8711110e21c418886d280ab0abca7e403d9d260154776803d01771b1c772403d80aa3bb401e80950c3a) (ReplayFast.packedGroup 6 0x1446ff82c71cfa01ec6ee8129055e049c06d407b84c60b6c154405184c6014494c807d0fda3b943ca8111082e009a022c2cf1b72098c0288dff008a3b94088841729f6009a022c00300d2377416d8db90212098c0288003089208043f6840d29a21e9423c80ed092213b2021c0291b7239cc02880030c2201ec1638e7d059e3bcc33180831dca010c6ee82db004a088c73082ad04763d8c0228edb1c5a11a409c87e7077e4a8412f8ebc8087000c09488e1055e037c06d8e610086117c0928eda8107000c1638e7d0c2201a46ee82231cc20ab47f4823b0612011471683bf1d7a097c0d892a10fd60de203dc0030c2200a47398db91bfe01ec77980831dca029412a8e611f0e0ab49ff40a5892a0444028800325421fb43ca87a5004e03b4209809d05b63b6c73e94e71bb9020e05e807d800601a46ee810905b6014495087ed0f2a1e94a5b80ed081a12440a284f480f7000c01482eb120901a623e8082805339cc6dc8e9300fa01a4779862d28221afc3f68ee50f2a0a0c749825b00a2000c03d8107022a377423e802880d339cc03e8db91d2601a477686290176096c028800300f6041c08a929d1bb901ee4008248804f000c4bc807b1bba009c4708e6080fb36e4749825b1bfe043c03e8eed00d23bcc400941080fb3a4c6dc810f04b620044da4069a5fa000a014c4f309ee040c20684311db600a4034807c80f349e499f40578cd2086c30e815080ab344c34440039de2015c749800300aa0b4c06b405780060b1402a400380063bc402a8e7d0cbe015c0528e930d8a1b0c35c8ee51dda3bcc085856305ae36e420684311bfe013c76d809d253e0304087860700521fd43fb827110521e4c3d2831307ba01e431180ea814b015c73e8ef100aa029445840a784ee029a052c65f0d6a1adc7768ee50c6a0b2c4798f571bfe37742068431013a3b6c1428f5f0625015e7788e6100ae3a4c15d86c50d863b9477682b704ce4de46dc4057814a01544588e7d1de2398402a83bf1d7a09ac16582ef1b7237fc02b92591f3a38b43fa83172571008e0118e8f1cfe09dc6d140c381ca37ba04ac7a30f1d015604a8ef11d26254404a80551ce5030608791aa80ab3bc474980551b724de449940558caa10347788e9301820adc02a8e931de2398415d802709721f6c3f08f770f2a50444c787b28183094412d82591cc236e475e861711ea4e047168ef50caa10dc21e8edb0a3e142a04ac095014b0bac15b40959ce63bc405e8db9012a02947768261014d02969bc803d014a3b9205ec25f014f0efc75e40998b02448204ac3bf1b0100262fb83d30b46002202fc1cd037e151202dc5ab044d014e01d92d480831be429c91c08003030400080c4805b0414016805e806b009403d402d80b60412011c0231b6e09c475a402384ea09cc6d6400987a22632001c003004600d401688391b7200f4776800904c60fba004c003004600d4016803d1dda20e46dc800908be23846ee82db004a0b347398051008211e47728117082e02f4899807a8083002422f8003004600d401688391b7200f477682cd023239ca016c023000600d4730802d059a39cc12b92fd1dd900b673080350046000c004845f008236e40978e7d00a6377401680d90f3a1f7c78882290c063b6c77684371f71014e1668e731cc20abc1678dff120a3bb4314812b2962091a020ce610046000c01a800908be030c73980411dca04bc73e80531bba03643ce87e91321014e028802708be120476d860f08260f6c417879700f604441eb40419cc200d4004845f08f211f476d8ddd0c1e04bc73e80d923c249fa01acef1006a3bb43608023000602646dc8053007602540048ef1006a3bb40208ddd08be050c16782c91bfe39f404b92b30fee1e7c7c5802f0732037204ac00300463bc401a80951dd9026601a8eed018639cc004800300463bc40208ddd004a117c04c8dff012e042405e879d0fd2112204cc003059e008a029c0351dda008c0018e6100a6095c1f740538012000c0118ef1006a3bb402080531bb901062ff845f059239f410b865f0132398402082ab02664b4411b8f631dea3b6c1e582cd1ce618a40534133813239841648e7d0cbe117c0998db9059a39cc31482ab1ec63b6c9688ef5059a39cc1648e7d22ea37fc04e82470fce0a1c41382890f1a0e0c394823d1c5904ce1668e730d82117c23d8119882a3b6a04cc2cd1ce6095c04ac2cd1ce618a41648e7d0cbe222c1eb40359de2008c00180090c5e030c73980351bba04cc7ab81190006008c1648e7d0132002422f8025012904ce00480030046030c73980351bba3bc422f8e61025e3d2c73e412f80060b2401141199b72042c21b848880a7117c53b87e10f3e036450040358c5e3bc422f88f31cc20b2473e865f026615b412a8db9059e37fc029809d10da1fd408c8035025d04ce4798e61059239f431782cf1bfe46243ed84b9045236e408ccd171db5030e01182cd0005008e001800908be3bcc01180c3107236e408c8eed026639cc13181271bba0b6c012841525423b6c3f384790f363b9408b80bc8267046477680030046030c41c8db9055a002422f88e11ec6377476d94d105b6180494081090c0904660018023018620e46dc861d055a3bcc004845f11e63fa46ee823b1ec60b6c01280451db638b41e581331cfa085c33181371ce6)) (q (ReplayFast.packedGroup 6 0x16fc04583a9013e16cc0b5820d1451027e04f8095812a01ec006820f041a290c5268a3d29f2292c51185a10e1a1f9461a8850812b01ec1d4820f147501ee04a85bf00f6022a050ccdd1672394c60d407b812a0ef403d83b704120834083800d07460ea406d810d014202dc018c9410b4e00342048309077a157445b85091ba2375c6e780d50f4e37a41a386fd25ae37341fa8031043206c46c140a1820e036c0508dd701aa1e9c64640a1820e227492e8b01265e329a04ac3bd00f60edc104820d001a025405080a5017a0e942d388b70176197418f867f1e12029c76840bb89c2031405d823501ba2b3205dc5a101762e9c5e28d650b9d03764498235173d03165ad823516c502f600683bd012a0edc10685f30d1a3b44561837516f10296104820d001a02f41d28b7e814308241068b6117a202841d2806c812b0ef4104820d020e00341d183a901b60294062809481ab22dc36f872125e23e648558de2818b041c92e8ac31712224c5a840a5814a2b4a05ecacb177a2eec5ac8893173901ee10680eb00f5027e2df810d011501ee04d807b077a027c3818bd10dd6063456a940f1c7d027e1d48b8880f7026c386807b077a15342cd80bd018a1c0c04f87310dd61d4c1cb88b91f0243ac1dd86bd1d4503161d183a901422b0c4498b7a8143028456940bd80f6166c38680c5013e14441048abf02de2d4a04fcb971d862b4a04ac68d0be6379203dc07b001a1c5c04a8d3700522ce204ac07b001a1c5c04a81f50e1a00342df808b07461104375802922f22c7a04ac00d00f61c5c00685bf01160e8c1048ae1180e432460c407b801a2ef403d800d0e2e2b2c5dd8759265e2e3c1d18b9c80f700341048b58808b1bac3798b96801b0834107800c80834fdc245400d877a01ec8e0853b233e01ec1de84dd116e026c02086930b7e003404a808b15a6011456a40958e06063404d83b704f203ac5cb8b99008b1cc402290ea801b0ef48e085391e9e16a426e82090a6e22dc22b80411e5a0e8c1d48095001600340f386a90cb21d2c2f283ed0e65025606a80fe80f702f404a80dd00f6027c04a80dd075228a203dc5bf146a28cc076808b01360e8c1d4820900f62892076c59f146a0ef47968157145d025606e80bd077a3cb40768095013e005c1d4891d077a24240ca40958b7e022c1d183a9012a0824585807b15b103b631280eb017902565a68b27012a2cba06ec0dd021603b404f8017077a0ea448e88e3032903b608580dd01da027c1de8017075224744cb819481db03b408580dd017a005c04f83bd04123cb41d183a9123a043c0e981970ae6461446b8c8a821f258c0ca40ed81da0372086c3a900d9042e05e80dd013600a4076c4ad00d9037605e80dd0b7e022c10483a3075203b46578c8f11262faa076cd3f1a0a4cbc60f40dd8b520ef479685bf01ba042c086855d0412022c28c83a314da036407681ff14c903b60768a54821b037404d85bf04120444086810e82232af48018a60821f05ac2cf851114be0c7454c410b8b7e2a8c04583a3151e4cbc1048a5681bb16fc06e8573041206cc04583a917e503761de8f2d0b7e042c045820907460ea406e8c9d22323e04a548c8a81bb0374692410b877a3cb42df809b021604361d1808a8217042c82881d919f243c467b410b8f861f1c7c08859203a34941cd8cf681d716fc04580c58752019a05ec0bd14462b340628ad5013e0ea456140c5877a3cb456480c515a502f608580bd01d64d6400283a9147503ae0759359000a0ea45c040eb841215cc2568b50817b042c2ad83bd1e5a03ac05e8a451562293432383fd097a1c3434e88f90e624464892886b106a23442b88ffb035e1eba05ec209021a2d6c5e288930e1a2e7c32983a30179043632381b3097e2d8a085c55b002e0ef47968bb114822eac0868bb304122d5c085809b021e00145c6876d0ede0dd437687090d260a3c393410f877a3cb44a3891d0329042e0cb859d0dd63dbc085410d8e1a4464466886b10a2042e5c683a916f904261de934d1fee0b5c19140ed86760e6a075cbd117622b4c52581b31785037e2ad870d066e1bcc24e40dd98264cbc67b40d995324cbc52f4095812a2cfa06bcb0f163628ac58980c58e6214c2007c5eb0bf21bfc00740c189ae0e4a05ec375172102ee5cc837515a9029e9f1864706ea2e32052cbd116c202869978ba4813b18ac02140958e7614c2041c73b285901f66e2804280f707fc57e4079832e074c7de406987aa21046e28f2280af19fc11c404f898a5332022cda5008716742f740298dd61a12013c9c118c500962a683968007011401482cb008a36e40018dff00f200940228db90086029c77640259b7200a40228dff00f63bcc0138eed014201141758db9005237fc03d8ef3004e3bb400180691bba009402b4027809e000c3088ff3081a0b1473e809d00fa3b9424a8027012a043203ec40d000601a46ee94b7256a1e3a03dc045059a00a203cc11102123b940348ddc80af36e46ff804f00061a3422f84791db6534403c40459d2600a40218eed00f60112028c1970aaa432a022ce931b72010c77680291bfe118c749810f009e09d431c82d31cfa02740228e930006238402b8ddd0922014203dc2d708c50146318882a808b398411582bc808700a47d28002805339cc6dc80030052010c77680451de6) (q (ReplayFast.packedGroup 6 0x81c3df887510d61c640d3837b26f60d441e48367049a005c17e805301f629ac11785232002056c36f821282cb17ec7ea911d0ce619a415d405383b21efc4398dc510e2204c2aa80150b3216fc9f8873502ca02bc3aa80530cf236ac0014227844a03743df88731b8a35344388813040e1c647d881a706f60d9c1798a71097601b2112c0dd044e0892114c15b03cd089e1d38719040e069c1bd835111b228cc5168553036608bc0b24225840e28a206ec5bf01b901362d2804c81db165c076422386ea4eea06fc37501bd087e28491b0843b003476b4219802a022a10ac0151285084e00a83528403005494141f3802a3eb20f5c015069d079e00a8354839700541a641c9802a0d2a02ec48100b9070600a931081eb039407a41bf802a412a0d9c36906d5034e2ac80d2835f230416e4195802a1c1a0c7c01525ed062e00a8f54831316542e34151885e3f8a09ec7bf10ea3f5c41a886b10e63d0c43885550b5e134c3238ffb035e04f206ec5c302a203740bcc7bf10ea3f5c2cc816f927e0ada0a8c20701ba05bc55e8151236a2a6a0a8c7bf10e637146a688750b3200a48f790871f56026c555815b0dbe16ac3c0852115460f540a8416f8b8605ba01fc015045e0d5401f82b882df081c06e91b502dd051e0708857028d05be3df88731b8a353443888130b320054538806d03b21cec8438fab0682056c36f838d06f64cd206ec77706ca1ddc47b8afd00da03745854165802a04e4993815b0ee1055e398801503b253c43f2948907160bcc36f867904fe0e120a9c4d909a62a3a04fc567013d05462698fd7106a201c936413d89f205ac2878861081e06d2079c45709be4f6c07980c8821b156c1bb938c81ab0dec1b3407d80fa21ca014c5490279005608680d5001a00a400a83a9197103561d483a301aa0054006815319260ea40068b85075200345f783ad2646274c465810f1b8a05420a9c3a9074600540068c93001a0ea406a8015160e224c5f7415180ae328a06ac20507520e8c00a800d160e2e1438690f10136081c53c80d51946114464c91830ca505365978b371fca2cfa00ac015021905261058a5e828f040c557414595a64cbc5b041438e1a518462c413d82d604e200ac015027a050c398859707460ea407690110cfe043c64641438e62165c0a183a3075203b492390110cfe21cc43a86eb16f62bf45f28c8d1a9a20d47eb809b1e7611442d588071915050e398859707460ea40769247202219fc43a86eb15fa323404d84510b56322c053820714e104f600a813d07521cc42cb8891040a154c808810f03d62fa209ec0150752050c06ec59711222b6456180ff06f64dec0d387310aa640440f581390dbe2c040ad890b01ba04f47e74143802a165c1d48762827b14ec1b54015805200541d483a3192d005601480150752154c0f58ca7021e420a00ac3a9161615540f59327277a21cc43a8d4d106a3f5c5c48ca70272005422885ab100e327209cd4c1277904de2cb8d84802b0054099c1d907b104be039841a82570f3427d804c825314042b0818501d64532093c54d0dd6422c2864119830a02f2014c3a9005201b41058118824b056c0c28e510135046608c80d90b021cbc4e490108233067419783a9001a29e41de83bb08fe16044e491371d45045e0ad81851e76064c04d4111a90e2ee2087c9c90dd616ac04d4029875200a40368ac3001a0ea45c2855507462dec0f58b7f07520e8c5bd8735001a2e142cb90110dd6026c2288b7d02171eec15b4109830e03ae2af83e881b31c641de876c806316844314029875200c403680290752041c06c820715b103769f490831096026a06cc3a9001a2c1c2a983a315fa07ac580873503b2527c9f4908310e221cc04d86df102635346e2837b01d63cec1a0815b27ba0e32014c031075201b406c83a9001a03741d483a30052081c5f240298052026c3df88731a9a169439a908701da056c1d483bd040e25944b1867f032a02f45f440dd840e2fba06cc031032e074c1d4806d0b4a003417780d90aaa1efc865887110e603846a687691e760f640f7815b02ce057404d83bd0b6a01b408380dd002e065437e80bd018a1a342768d131e0e35e4781874d107e0f34232899301ea327a06cc3a900da00a404d83a9001a268c1d18c931342074c03685a5077a0edc06e819519560364006806d0d1a121c6518d7f10c503fe9f4809a81db51a49e640eb868a0d0c195861281bb03e48c340d98dfa16ac05e83eb065a4d847e140d5801a03543df88731b8a07148f78a7081ab29e400f8c92818b157c3d440bd8b564f7a053c4d700e621ac41a8fd7014d02ee40381b11fe2203a056d3cd210613540398875106a3f5c20d40a788362352018c00d02120842006c20f041a00c400683bd0b6e029c45b855d0b4e02b4002876d0ede14fc38989f508ba126c28084f107ca16440a9922303123e0c2228700815b0ef40188a21014e0ef401883b70752250400680db0b4e22dc27887ad002e4d349ac871926f60d9c1b1858b0b1e22b416980ac814f189401840a5971e2e5c42d8b8c813f0df40d08181010a073a04ad34d05ae3fda03dc31d0135013639a81d9107d00c610785bf012a022c03d83a914fa003404a85bf01160ea406d83a300f6027c0268339041a0824052803124ba07fc52840a581b228ca04fc09500f6) (ReplayFast.packedGroup 6 0x8946c8820b27d22af2112c133043f082c014809b27d2297a099c1330136364483993e9169904ce0ec809b005204cc6a78aea8267076404d80290266353c512413383b2166439d85af013613e478d8871107e112c43a883510d621cc7a18d4d1f0200a4099873b0e1a0e6c8748ae30d26436ca3680f915be121489593a31ff5080e8398ae880fb1cc403e41e18b321f3a0efc0151089064e325807522c905e62cc81ed032620ea097c5c109a6192ca0c41038c921bb426d40d9876e05e206bc2210bd6086c2fc86ff0395013e53f93e9151500a61028028809b071464040298052078411b804e8053013406b82070f7e21d47eb802902d2047406c81df2686316206cd343043d00a6027804d000a11fc06b82070052080c11f8247048a0bcc06c87bf10ea3f5c4398dc51a9a21c44098599025e089408142478782089a122c3c30fe1036600280d8847f1efc4398dc500da31f485391ef0dbe32045e985ab0f7e21d40538c7e805300a45454203813605ac1da85231895051e386946114c904be49f8c3e81d7344426c8f8c809f035c3df88751fae013c0b4812f01d621c4103814703be411c91d80e118f6215c6384147957a051c823404f825e03ac06b8207009a2a2c67887bf10e2411c91d80e1009e338a097c0d7268603ac097838301ae01340fa90472476038410182471899080e3df887510d621cc6e288710aaa16647fe83af10363e048758857231e1a5434c89b713721b843748864825f035c9a180d70f7e21c4103804d151a411c91d80e110ae2a12075c0d7040e0134075821f0f7e21d47eb812f02d204740ef8c58825f1efc43a8fd70b32040e49f8c4a81d7035c9a1824501ae1efc4398dc510ea155402680eb1992227c85384d919ba04bc76540eb848a035c3df887510d621cc6e288711f02155402681f50b3203ac09c89b3136208fa075c1a7009a035c1da809b0f7e21d47eb883510e23e040ad82550206068c1018583187e420c8758807056e1b7c3498c4105d603aa081cf81020630fc1cd8c4484ab095406b40eb81d606ba12ac7bf10ea3f5c2cc893e84930384123c07105ce151a122c0d7040e01349a180298f7e21d47eb883510e637142aa8a7f0272429c8f780291506026c3c085ab10a504be2d58fd7106a1b7c5e9812f19a5087e54c811d1515035e06b81e1043e08de2ef8809208d087e10f80d703c2081c82380e1046e28d45a6849910de410c376809b10e221cc2bc85750e5e0c8428081bd2a22056c59c85ab0d1e16e459890d5168108de06b904701c2081c11b8a3310de21c491d89c3167d08de7da821e80fb01f4437421f809a2c6458d886f10e23e0487588731b8a3ff4488890d01ae0e0c0fa83af2476207c58982371b850746450805681af081c06b821f0b3216fc0e88a2d164e492482181c510de13642bc8b1f10e621d42d58d4d1b8a0c840f7875102b602bc33c868f28ee2c74121c3d524d9074602681d1000a4474349820701ae091c121886f09b221dc44d901f15ed090e8f480d6843f026c0ba821f110d074612182451652035c10381a7145a166412481d10aee15e4101926b02062c82124c86f10e635342cc951103da2c7c0ad82490d1e2c72124c70d14620c6c7fc4243848a035c124824323d22d32121c0d703b254442cc91e9166e1c34437887310ea35346e2886b1f7e056c3478243119e2bda124c0d7040e091e8f48a32848b035c7a2809a822b05d41f140d7840e01345868a2b048a026c06b80051632420c9e685530dbe21cc43a88770272227c6a688351136056c58891a91f9e16ac3c0853b0a422c3c3b983d509aa1a4c8378647022a108206bc2450136013458d870d161a1cec1038599248e21c47c0875d0d2628ac2a98b19210604e444f86df02b62c447e787810a7230c406b4245809a2c349f48b1884874094597423f9ffa0ebc40e90eb231e1a6434a86e90dc2220a11ecfc5058508ee17f830c846f1ba4370869e82cb3d8c4f740dd8dbe03720abcc8f191a514c645411f899e493207dc73521ba232c6a688151b8a055a06ec2f303d5014e1bd81ea809b0dec08f804d00a60374175812110ee226c4398f4309b2005438c81a726f60d441b382fd05fe0f240d4824d002e03ec11781650456026c11b89030dbe00fc11cc2d305a2536211bcaf705ce192480f86cf0d2619e44ec94d8823f0dec08f423585ce05e208fc11f00a61364a2f88731e86013406e82eb002a1c640d3937b06a20d9c17e82ff079206a4126801701f608bc0b2822b203a026a115c6fd030e079a113c351078a0252112c1d923521cd43aa827d0719047e1bd811e82f30efc3c2411f80a61364a2f8877113621f43d5804d01ba05e400a81a706a23d8457882e70c92407c36786930cf24d34a6c83c501c2047c05782d1057d05e602984d928be21cc6e28d4d10e2204c026816f8b3207648d49087214e1cd43aa80af02b61c7a026c053009a05e48da8afc809b014c09088751fae20d44398dc51a9a21c426c81070b3201b400f87352352429c3aa80af016219e433e867b02de16fc2d789071602154c9f486e1160a1e042d58aff28ee191c1ea84190a560ffc026405381ba08941138207074e1efc43a886b10e63d0c2cc805314ca23c454c94610a46260c800901d0e12056c54786df034e0dec04d80eb0365014e06e8225044e))))) (q (q (q (ReplayFast.packedGroup 6 0x49e26c8745274e1c6434986b12272407c622411580d6035c0b585bf0eee026c2a485990b8a21cc1bf830f03ad03fe035809b0a92166400780d70b8a21dc44d802909b203fc601871922b61a4c80f8bd481ff026c2a485990b8a21d443588731b8a21c47c080d700523b848c740d782d601ac04fc015281605ec1c081a10ade51c40f9823b052a13a203ac075292d01f66c88d2480d7003c014859900d601f46638c011b2233c400287191092447203ec0ff00fa01ac0078599013e0014058c719223a44e43588cc0813f01ac07f807d022a026a03ec06b013615242cc85c510e6371401480d71dc2429a035c06b00fa02c43ad809e816305ac1c0806b0161033644a806c813f01b417592a90b32026c2a4800f0b8a21cc7a1816b0702049c00a81a1035208ec0c5819d123e1c6417e824d013e056c0c081c70662510c0668156813f093417e87192552005408385bf029a066ca318231032a063c14682d30042027c0ef826d09ee3d6c29a8efa833706ac1e885031316442402f82e70c92516c4fd418b82d60e04058c01500da4b9c2df877680d7026c007816b070201f4035801501620bac97385bf0eee068411d81a900d6074c2cc85490b8a21cc7a18127002a35346df815b029a3d6c4c094630462063c11e4157804202bc95d40b18a9216642e281d310ee226c43a883510d621c47ac86eb09b20adc1738649203e408c39186cf0d2614cc33f918502ad01ae2a485990b8a21cc6a681d300d6371443881bd10263d6427c85af294e04e439a812b113e45c48d486df0dea1b940ad8163091a02c40f582f3071a085c14287f50fee1dfc44184550336100c455407d80fa00a40b5800f09b2026c2a485990b8a21cc6a68c0d00da076403589771e860e04093801510ee226c2df81a1112a1d6c0ce891f0e320bf417581a9049a2f840bc82e70c92407c74b869307661dcc40e8fd50fbe17f4118822d1c9101f604d80ff00fa062c00784d9013615242cc85c510ee226c4398dc50052010c5eb872f20c2407a0c5c02927d2303a0b5c00f009f16fc01481070421003e0b5818b01363b4c6de809b001e062c0b58ed304362a2c9e688731b8a353447488e70e0604f40e985990cda013c5468745274e1c6448f8a6f074a0c0410f421b8052294c24c8a5e803b186400e41d7809e32220b5c20b0136075c40b809b03ae3c6c43994050436062c00787030cda026c0eb8f1b10e637146a681d30b3205ac3a38b19121e244c9d386eb15f60e94178821f83de1d4474880af0cf21b0c15f82c31dd60a4c408421b8316003c04d81d71e3621cca028f1b10e637146a681d30b3205ac58c8afb074a07bca1c948883af082c0eb42038b82304a0ebc18b031a003c04d80290e063b844a28adb15d245b41d28ad8801317a40044195802a09020c5c00f032a04f42df8a63070200540c54195832a003a0cfc01506f63cfc0f982c5078e16fc46241958b7e00ee1bd80151f621ddc7f64039807600e40f3418b9e7e07cc16292aa827b00a4099c5bf0421049e110821b0329045678d887303a604cc24f8cc9009f37142cc894c801f026c007804f024e04540e98133093e082c53f412781ae074c09381339e8a331a093c49f076a2c3206bc02917ea1264606404f8136003c027838102663c6c1058a99033a0bfc17e81a1123e1bac47880d710e6371480887510e5e29c433f80b515210456014820b14a9013e027809b001e3c6c4398f430612049c08a901d1459049e78d887513c62794593819f03ad04560e9837b01363c6c4398dc51e86353400a85991a9e07bc59393d5015e1d4433f8afd163e0bc457881270282139c32a8022809f026c007802915ba05ac6df8c0c801f026c007813d022a082c027413d801e026c08a85bf20e615ac58c411780522ba408e8c00801f04cc007813d0416045a0bcc0150caa19447c3809f0462228a08bc09b1e3621cc6a6811710e2204c6e2819d05e612ec47f82ff0342247c1c080d7002a05e4535864905d6093c0a68e8f1d6a099472e82311faa138a0a6c1f1031504f610f800f8136003c83993e91465003e04d9073026604f404d8f1b10e635341bd93e9125a003c00a8f3b02b605e41788af70c9207ec84a802302823b7426084cd09a605320fdc1e703d608c411782fd05fe03bc0fbc5a3035d05e604d93e900d904f604d802927d2080a099c09b026608940bc813d1e8a332209ecf450e1a26c44d98a7f027a082c586413d9e8a04f40eb4179844a04cc04d830902f227a44f58a9b046e10340fb81d79e3621d47eb88731e8635344388f5903a615240b58945032e433c0eb850f0a4607ea11bc09b1e3621d467c819f03ef082c594419f8c8e251409e871d20a505e604d8133044a1c342a48f1b10ea21ac11b823f041605e4391864914c905e604d81d30702082c0d0823b035205e436f809f1e3621c447588ef11da23c40ad817302c6067c0f381eb03ee0bf45498021080a116c35485fb046229c211fc09b1e361c3443a886b04162a3c2a58a98846f04cc2cc8237028f051c51641fb8dc606d4a468097047e52da0fbc6ef0dc61c347c0854909f216bc34e89a72202039c0fd81f701d21ce400388610802222211fc02f0f1e1dec3bc82f70f0d08de17780150b7e4ab2112c1330052303c52a820b0e1a00a42cc8add28c22f5a099c09b0266) (ReplayFast.packedGroup 6 0x124c090855312c23304438887310ea21f434986990d2a115c7c08dc510d620d43d59453017e405465e8fff0dd21b8403a80fe81d7074c2cc873128e6079409b88b9118614a47ac8fc1292207e2027c07d01d6013c0078561000a16ec2d5850106fe068438c819d123e44744f88f6517a60326358914c809f01f4075804f015a0104002800f0b32032408e8719223a44e40d640c98b562c640cb80c9298a33440728a0c81d7013c056807d0082003c2d58d9119e203ac26c8b4d02a6501a027c00f027a013a056c07d001e16ac01480ad181a2fd443793430dda21cc56e8153064102b603e8029015a30040078599022e1584437887310ea35344358fbf02b61a3c7e78c130dbe4f2c5f040ad815a04f400740ad80fa010400785ab00521e048f48bf7015a2b6a064c121014e21d203ec0c90082003c2d5804f0ac214740c2851b0dbe1a3c1ea807d02ea33da03ec0410192003c02785ab0a3a1b7c0c2868f0ac2146c1ea8381038205ac2cc8029023201f40b3887a8233304c0b382028193003c2d58501009e158408c851d030a43cc36f86fb0d1e03240c585bb0702070438c8edf123e267445e863d0d4a102a0c5c5bf0eee0e0400a859925ce325c5188c8a82eb21bc0b3c4d90c8e454443a404f809e0102087cadd181e1b2c5eb40418082059c087820b1531043e2a98175293e21d44398d4d02ce010400785ab0416043c0c0cf3b02a7056c1bf89f0821f15842d5810f030a1a3c28d8a8f02a6090a0bac167008200a452a8c0d0052003c4b48087180a15842cc85c10c8e134c439887510d620d48aa815b030a266c5fa4167801e01042b085530b32059c6c8949f02ea21cc6a6820b0b562af447e837f02d6509c4f8416b83420dfc87981190301059e0078041005216640b38a5f12ea021c60985610b56080c32384d310ea1cb4435883522aa0614600837317c1059e0078041027b1584064c55302e902fe4378197268621d43868c3f06ee260c8fe8cbc80b31a3c031817f0756032422c883c8083016405f804115322c9c0cb90e1198e21bc43a8fd70aa6003c2cc837b02f602ee67b87bb18b1010605f8059001e04f402081d310de21d47eb883510e635342d585990176064c0b540bba6861a3c0ad8523187d010605f813d00b221bc43a8fd7106a21cc6a68041001e16ac2cc80bb02ce064c5474167801e1a3c0ad852314c902ee1bd819710de21d47eb8553001e02ec0bd8166817721bc43a8fd7106a21cc6a68f3b001e16ac2cc80ba82cf21bc4388f591fba21cc6a685991e76074c0f789d1139e433c3ad80970762521c40e8cf301d2114a09ec0bf03a6016443788731b8a353443881bd0082003c2d58599145a04f40028b0d2492410c0f681ef0ea215d40ad80af0cf2447434793db0d2605ac97c8b20827b003c1bd813d032a2c7209ec37b10de21d441a886b10e6353400784d32802191c48a8917031502fe014805915ba00a400780bf0d1e056c2918bd6817f00a42cc8c050f762f5a02cc553001e04f4a4f887310ea353441a8fd7017e016408e816703363344a00868e833716ac2cc819282cf04f402c80bf008200a42df821106f6065c2a9949f10ea3f5c007816702f7157c34783e117a6139c0ad817a82cf154ca4f88711eb2433c43a8fd7106a21cc6a6800f0b5616640b3819381763cea0b3c1d9290e347426089f913ee117c2cc940703de059c0ae80f480b302fc09e8553293e21d44398d4d0082003c2d585991466064c58c8fbf02b61a3c02c4193801e0dec0c981958abe1a3c1f08bd309ce1bf419a903b06c63e8c21f4193965e191c2698553293e0dec494892d10ea20d4435800f280e056c0c5d155017a14f40c0c23b028706a4a3140bf827a154ca4f88711eb221cc6e28d4d1026076422f800f0a121cd48d491e9210604e401586e10286433c0ae80bf071a051e40282f8828700ac39a88731b8a3534438881303b202fc3b2838c827b00a409e8ae90052003c2d581430d1e056c2918be0828721bc43a8fd7106a21cc6a6802903b2003c2cc8c1303da02ee269864727ae154c05d413d8aa6003c2d58029027a21bc8f487810302420a09ec0150aa6003c22f80290f02420c09c86df02b604f417981eb0caa3d4c1e18eec827b076443788731a9a371443888130e6a108a020c599008204f459381431a2104f62cc8041027a051c54d413d8b7e1ddc0c5886f10e23e0409e934319921c34398875d22021a4ca368cc0827b2ca47da8b0c808316fc3bb8553027a3644a4f887500822af45a6811d19e2062e00a837b1fd901067eb88350b7e154c00785ab00521cd48f490110f0204e40c580410421062e58d880719a504f60148599027a062c5748c2b0d962f820c5c7350aa6003c2d58029008221bc8f490110f02060609c887515b62fdc41a8fd7100d010639a81d90b7e1ddc00785ab0b3216bc00a80031ad621bc07688710cf2050409a804082f706d419a8065214505d69938847027105ae65e8b1d19ee055e29287be824f0b0c15f823108ed04562a484d50326408a07fc88506f1035ea0c85c4801f026c014800f061205d440b8ee1110d01ae33681a106fe06a4340400f81ae01ac007809b0a9200a42cc85c510ee226c07f8c01024e01ac07f816b0b7e0dfc3bb830f00d903fe03580d701fe045404d85490b32003c2e288771136)) (q (ReplayFast.packedGroup 6 0x43846788005223a1a4c3588ce313325184625405399b6047459b404f805216fc10880750056154c00a837b10de21cc6a6803500da0bc404b804f099a24b49bd81d90082003c0508af70c9202b432a80bb00a602e205dc0150d6203e488e85810b161acc255813b0db502e626685bf09da2cfc6ba9382815b24b49bd886f10e63534036887510d621c40de81d90b3201fc0318b3f089a1984070805326f6154c9c185b10a5a1a4c39182df0dbe0a3482481fa809f21bc4388f59219e03841bd937b005600d403682f10082003c00480a126f621bc4398d4d00da21c47ac90cf01c20024029887510d607642668069009d02861bd937b05e2005429e9361297a08ec17e824d0286031c118822b25862732027d37b001202849548015009e31c4358911d0b02162c2c786b309561f342d640a1a6f6157c03f804f18e1025e2df92aa80eb21bc43a886b06f600d42cc88910056010459b8a051a6e0bbc634806982a601b202bd4492239014e3978c3b27ca056c9e786fd03f5013e2268f7d10e23d6486780e1002a16642d7883f0b620484349911d05c216043a18741049e45ac36d4035805600a46068035198e5284593804119fe074c1059511153100d6015886f10fa1eac01a8381001e06142b08015008233fc2df808d133a082c3bb8065017100d60158b270056166405d837b005621bc43a886b008233fc2668015001e157c62c83772002148c3248eb30dbe056c9278eb48057013c01a87350056010401491e901da19fc5fc404f806a4f344398d4d235202bc4388813002a154c09c815b0e6a03b433c90830dbe0764020800f06f6079c02785611c1626747628f7107ce046c96483c50ed5013e01a802b0082013c289873501da4f344398d4d23520764438881321061b7c2a9813902b60dec05788751fae19e4014859917d21dac1788bdb127e296201ac02b008200a4603803500522fd49da93cc806b0dec015802917ca005400785bf006a023444a40358b7e00a41088599005200ac9e6810f15ba0dec5f2887510d60bc4014896b02a62f5a015c02b006a014c020800f0ac2231c0e9850106fe06842a993cd210647a409c88730dbe056c4f3851f1f9a073c2be820b00ae3374a888a8c80af068448f8edf223a18ec3588426805700d4463805303a6010401485bf0aa64f3484191e9027221c443986e11eb2204c6a68dc500ae2c44050802b219e1c64083934f01c24c6466a40578a2600d2015d1a900562c440ae90cf028e12ea01ac00f006a158402980410a024f3443881bd00ae01a40028edf223a0fec349913d04161ac405f40698082014c01a8057279a21d443588731b8a35344388f810aa6003c2b081d30b32082c03a87311f6a1c348758a7f202a133433f8069207101d60f08a9a80af4f3443a886b197e1bb49d58c50806b010402981d3015a21bc4398dc526122c347ee89b31362003c284859900ae1d6c00287190762447440e88190d621fec66091390069015e02b8cc880a7014c1c08041001e082c0468097002a16fc463877700ea420c26c86df1dca382c08d843109ed025e0078053012e02361058381123e068411d8185038215842dd85010c7622bc88e899d0e3222f486b81430d621bf406281290119025e04b8053001e06142b0899d00ca082c1c080150b7e1ddc9e6887d0f5602e697383c714e20b9408f409780a6003c0c281a10702070400a80410b7e275464692e7035208ec3bb9463123e1bf4118821280a702e428980410172014c1bd93cd10e221cc4098d4d1b8a05bc58040538e6a074c2cc85af0aaa4fc40cb87bf02724c9c865887110e6056c36f8097102604ac6a68dc500a61d54179838d042e4acc3fa845301c60d0205cc1570232003c014859910de21cc43b8dc5113602e457e867f122e0dec9bd87190b7e0bac1088af10c92129434987730e5e1d3c36f81fb030e05fc4e340b990de21dc44d815710e621044388f5910ea046405c90ce806b1e4c33f88711eb2433c0cb855510ea3f5c2cc94c701ce03a40a7845305d206d4a228034817300a42df82110eb63f741d888190ff620747eb886b06f6003c2848599020e0bbc0b380b9191e01fc0858c8a81733f5c43580b882cf4dec0708009020e1d6c7ee83b110321fec40e85990cfe02e40a98c5305d201fca228c4e82a74dec0a940b98cfe13343c98829032e15542cc844d298e039c074846f01720f2c0b3897f05d2114c36694b70369059e3dd90010dd20f720a7c829100619fc26688711eb2433c0cb8875106a21cc42081d30b321134a63839101ce03a423780b908a61dfc1ee85db029d055e08c8041163e00a42df8211279a21d4435837b05de32344ea937b18a2054e8008523027b1b7c0ad81fa824302bc09d8135251a357c0d88d4a82330dec00a80290b7e21e207fc4cd094a393ca2f40698dbe056c034851e817f078454940b1899a0742056ccbf02ae2c7a03ed511157901d62898aaa809f00a42898ae08083013c05f8075009e02b40e9807d008202c40ab807d00ea001402780ad0082003c2d585990e3244e43b980ff06fe45ec4f840ff8d622c82058c0050b3202c203ac075009e02fe056886f00fa331c4398d4d001e16ac0cc8181164d01d602780751f6a21bc376887510d64eac62d4075809e02b40e9807d0082003c2cc8cc9136226cc386873109b2) (q (ReplayFast.packedGroup 6 0x2e8c00c8ba517162da41b786ed023b4fb49d0404986f604a4024811f0c8604a2024c129009200645b4811d0c862ddc5ba889304122d3a094c049003204e41bd81290056312462b8c7903b21694158888082730dec00c804902572d9c5b48b7523d22dca094c11d06fe00ac57a411d86fe2b02077ca23265e28da024c0ef009204741bd811e806b08bc005800d0aba169c46f803482431534a85411f8b7e022a08ec643009103be17580ee823744a40cb933281df0dec077411985ce288a077c019009200341e1820906fe052c08580ef022f05145e840ef81de3a4c76c83ad021f0b9c51b40ef81e203ba085cac7147e2e9c5aa81038e1a3aaa078c2e7149903be5cc86ed0c92025e74893651d1d012617580190092025c1bd808b06f6052c1dc80ef046a2ae2077c36f046a03b654b81031511025e0248bcd14920dec5ca86ed012e038e5e68b950dda1ddc17386491d464d94750409786f61c640a5800507721dcc17386490d5a3a447ba8e8e80930064015837f01be01245258ad300e21ddc17384d90c923a6c6d49379012d01261bf837b003200ac1b780e30b2e01248f486cb173101260248ad481c72b1c5d390371715037e1bd80d78786052a016c5970aa60b9c01640cd8c92035a034cf151fb224fa02ecba5174e22ec5c5402d8c92006e26c80d680330064107837b06fe01a402e83a505160774175801906de082498d835b06ae1a4c16c80a9005a026c00d80bf96ea2f8457b90571895017600c820f06f60dfc05f8069074a0a2c0ee82eb00320dbc104931b06b60d5c34982d9015200b404d80cd00ba1c3406f8a8b1d56300202ec05d17a103365698b4d13e62c6205fc019041201a41d2828b03ba0bac00c836f06fe0dec98d835b06ae1a4c16c80a9005a006e04d80bf018e2c6c00d8ad4818f026c05f9237281e403a05fc54d12dd00b62db85010aba0bd4251802c8127022c56a4069a056006202eccf120ae30aa00dc09b031a45ba00cc0bf0032024c00d91b50115006e0498019040a02fc1d28bcd179e0a2c0ee82eb05162b441d2836f0ab6006c175828b074a0dbc02e832501360aec2ce867900d1024e00c80bf012600a40638207149608145698b750492411a063c3a505160bac102837b00520dbc98d8693009215544a593bc8127081c014820515aa2f445bb8a4d279a21d44358fd71fa214cc42891b51731014638688508093165c5628553105a491a00cc3a5017e0a2c1758019009207741b780510126022c02e832501360aec15c859f0cf202bc0348c270c462d22034c70d0e6201a2049c36f1a8e30a45a58e53032e33bc802805d1a8501461d280bf05160bac00c80490702022a024c37f15a22f3c5e6836f0ab60dec00dd31b172a1a4c0244019817e0064007837f00ba16641d2828b03ba4884175836f26360d5c34982d901c2006c049805117c22ba460087bb02d2304c990855f29d501462cc8051275a2bda049cc2b169a33c42aa8197219e05a4049401b8036252c437401b8036014458d886f298a1bb49cf8874803302fc00c8b7716ea0dec1bf8b67206e2b0200cc37f074a0a2c0ee82eb017e0dbc00c8bd116c22b4c386819720fe2ec41bd931b06ae0d641ad8b970d260b6481a80e101364cb48fe8bc303122eea00cc37b003101a63758ea9160500661bf83a50516077417580bf06de4c6c1818357060a1a4c16c801916c601a45a940198b2e0e94a058019018e252c90740c7958a01a62a980498dda487200cc59712be2b54a42801902b6503c05687010091006e6158aeb0b12300a00ccad500d22932009c01b0026002c00c8074817f0f0c2ef40bb949219241738e9e8173130426c8a44808b026c0078f1b10ea21ac022872481671d141e1905c815b03c407780a3818e08cc8dc406980e201a2050cc4915ea2dcc2c48c78812f0f0c1df8ea080bb0bac02e4035a7a21b6a00ec02b001e007401a82eb008f0e94a058587051648840ee830513b60a2c1058561074a53fc7e683cf1f0a011c15c82bb00d6028c3e6404985164884024401d805216fc108802b012e00d400e800e80a73a1c7258e9e809314847c28052803b0e9414581dd281600242b482f1060a518c00e874523e2078c1d2828b03ba4884a058009244a14f4a5e824d1eba031c02491b8812f00ac2df833280fb0e040c2856105f640844ce81c900224b22020c1e7008207aa02ec01505164f4c9d78329064e0c947e6852105760ae42af805c80eb502c55b40698aaa065c84b920e80a714847e691b9243e186c2af942a809f0c540204009802e03e4004404186621f5201ac19f005700d40ec802b008200a40278c1900a6045ca88814880a7003c01585bf002a0dec02980290b7e08442df8029002a00ac02785530082306491f837b00da2254574887510d60bc4014897700d22f82027c00f0a0200ac01a85991122013c2b0807504160764020886f10e221dc0de889b00fa001476f911d07f61a4c04b913d2a221ac455740979552136480f8c6880fb076403e8d3680eb013c1bf802b001e16fc00a8053811a0332027c04f006a1664448802b0082014c03a8b4d163224ac4938005223a1a4c0d6859910de21cc6a681d903de02cc7df816102e2133443a886b10e206f42a9844d0cc203a42d8913d13321e0c39e873f0802219c37886450e4501d62cc8891032e) (ReplayFast.packedGroup 6 0x163485b40bb8c920b9c386815b02fe02e40d786930d5e1d7446988cb1be23a646a68470817303f40809048816b026c9ea84f90a9a404c39183d5114e22a441f8dc508c2112c3a793f9163d02be59482e7003e19247478b390caa1e0404d90950dd63a42054c037041208342df802d0032026405480af016a298452f8a550e620ddc38690c91d7a087404d83c5295239fc7c086bf0eb902d600c802d006e16fc1068209013202a40578197016a074c05c80bb00f707fc03d40bb8e62065c1bb855b0e1a1924395907f114e2a3c7ac8f8103f21d7488c80e10d263cdc54940b98b4a2a6c1bb855b219219244c284db282a026a05aca9921422af2057ca35144a28cc51686910ebe056c45c808b0712037485340a9812e00da04cc037005a40ac035c5bf00d5025e00c8166802f0bac00c8016812702641a84037803200dc44a404b812204b492c804a806f00b401b8029040a16f400c82eb01262ae45a4807106ee0b9c32480b51aaa3a0c04881a70e324232049c2eb006e006400b82eb006e00b401482050032001499c80930d060b9c0764093a67239fa01bc01925ce00dc3bb4089875a051a035d4170115017e34080538196049a01bc211123e09340ce801926f606840d482eb011200b401b805305fa01ac55c8a1d00bd01ae016821100320224175891f006e014c046809b0b3e068411d824d033a4dec0d486eb00d6024c39a81250f4e3eac0a680af1172008c40981cd25c6518c11881d925ca18640f3409385fa0c243ad89e102f2518c173864904623a7c74b8e49066a18641d88e151d3a4ae440e406b811a026c37581a1003208ec9bd81a905d623ec54b9463024a1e9c1188055831e53ca029c005223a1ac416b815300a6155c5ff405385ce39fc6f783732751011e04d8703274a47ec9aa8e90806f247c1268719033a00649bd82eb14c61d141458047274e0c14181880b23e21c0c9d286b10bd23d7411982bb05724bf403583f9006e06440298ecd09e6483413980551df90226108802d007300ac00782eb282e011a019ca630bbe0f14023402d8066082410685b7005a006417592e70ba2174c04994170216025c054803906ee046c0878e7e807301c45b180f1032e3aac1bb91910e12355405a86df117a00e404440a981de293204bca2315aa2afc08c83ad0c921c3474a81fd1d2e21fc2688acd02c21952049c03300320bac104820d0b7e00b405c80bb012605bc0198019041a0bac05c8377005a16fc10480bb012602a4085811b012e2d4a054c2eb019a02a407b802d006616fc106820900324b9c05c80bb012601c42e980c70d264cac1268105094e02446c78168819b00b401985bf041a082400c82eb017202ec04993310d26031e87580c7092e2332049c09317a102ee51b8a4b149a28f40cb870d01de0ddca7c82230f8a28fc04d815b072902e65698119158a192437683731d0e4d9474140b59b420f146d9409381262d8c5cc819701ad02965248a23206e28f201fc019112900ce00c8895005b00640b38019006608440d3822706a21fc404c80a5002e001488e82d703460c1c2598005007e00b404b8b94807f2b4c1bb82e70c92271200bc35104720f2400b87f1034e4dec38c82ff0366050c1178215007e08ac99b82ba814b0f2400b8351049e1fc40d3937b0e32292c5248a2302d629142cb93cd01720ddc32482ff036626a443a91bf028608bc299815b04563c4c0a68514805b0014830802c813353b49d34033840a01d404c891f049e093400c82eb033a4dec052808d05fe0bf404d803312ba017e0bc8f5a806706849bd87190b7600cc5af8935021e4f340a181790c92136443a82311ab614548698e991b4e2d5c215805e80670b9c37581a126f6006c4ac814302f2192411880bb0c323a7416180cb0a4d006e00d911d0d261ac4066401ba79a21d44358dbf106a04544398dc5219a00cc375859d0a9a1d6c397874f0c0e4f3443a886b10e206f47ac864909b2006c33d867f0e460f6c299852f0e1e209488b88690d450296002911d0d261ac416b82e7014a2d840db8bcc814b03345af80e51745026648f824d0342067400c937b147e28dc46e8a4b149205ac39a81db0b6a165c9e6808d05fe0bf4439809b1b8a118437590cd0e9e290c1ea8679016a032c04c4075923e0934175819d00324dec38c8a6301be1d149d3830506060a2c02386a70d62202c04d801700ea08cc15c82bb01963c3c01b8507014a13cc14841719cca3b3c1358dc882d729242a9816a819b165c2a980b9019905be0818b60827304e45c5416b9496292451e93bd29f250f20b4c6551b61059e3ba92e682c3038479c8aca82a7054c55c415d96e62dd45b48b77254e2d3a0abc02b0431017602e8ba282a703b41b98a88829f05dc5e841498b2e47a44488b9881cb19240a482e700362e545e0837301ca37b200dc5530b2e006a0a4ca49056628f202ecb8b06e6017207dc5a501f6022a0a3c5a501f5016e02d856481bf0e943a28012812f192417386ed012d035e3769190809334346058e5316490066024820f01be006406b837b028b00ac04541298dbe19547bf80c582b6031206bc37b01ad045e74980031ce6094412e8e61297e3bb206bc049040e0dfc09480d7022e2f345ca8bcf02772b445af80510ebe229a08bc1170b2e47a409ccb9911222d4a094c37b0032)))) (q (q (ReplayFast.packedGroup 6 0x65c0ed81f901c200f46c78b6b09a6011c04d8049046208bc02586df03f60cc40bf8fd303ed012e26987350b2e1d3c407926d0cf219fc29683d516da45c406885ab1f8d01269bd800900921d3c36486df0d2607ec00b8187035d012633c867f058603445b6404789a64f3443a886b1b7e1bac7f390d2807b065c9e688711eb207e4008801905e221d4019893b126e3f5c4398dc50b2e154c206807f16de039c074803d16da05ec04d8dbf219a12840af816d111900f626093cd10e6371442088710b2e19fc5b2844d298e16c43a784fd09fe11bc017869b0d2e42b2019d37b001221ac1bb90010c9204f48df4027802200649bd85530b2e4f340128009000221d441a886b05e22afc5608ac70c92009c32a8ac909a600cc03285150a8608c412794631faa447487d86930dbe04bc13893a0806740cc20f8acd07f61ac407c8056804f076c39a801100324dec0048ac10c924f34438871925520bc403f8acd098200cc118822f004e026c28080590abe2b2c8f1867f16ca03fc6bd8d770d264e4409881a5035d009e39a93cd10e637142cb90cd0dd6009c1ea874f159619e406887608067130400880630e6a4f344398dc51082165c178801900660164565867f089a1d3c7f786df051a005c0848020806700441788019013600cc01382c301a22b2a019c09b1cb2063a012cfb1000300441788019078e0004009c20f0021000600880190eee4dec00487770002004c00880190416001488e8033005600945ff8ced162e00f442f40458cfe35a4018403d8ab6169405093390c92261426d81291d6900ce002911d0d262e5c5a98b95158a2e2c2cb8735279a076c43886b1172213042d88b8f16ce2e5c2cb83770c921eeca42804524862e32000c7770026004400c820b000a4474000802b01424ce43248eb5260212cc01e830a8003004c00882f10032082c002911d020e02240238ba3179a2b440ed83750066357473f91610d622f040188bb901a2374c000879f0ffe0ba43248f751d69011e2a980110032082c002911d008e2b4c5ba942f06ea065c324809b0d622f0c26080d30b922ec443a855f10d646fc800815b211e1b7c4184047a3d21bb45638b6906ea0472009c005002600649bd801123e247e40f18305101a02b4a11824d0146008201cc20b002100de0ad80359eea07c40f340338dda0dd475d40278aa648fc9c28872804b0124662401d974e47a45cc401783ce05540e540118022005c012820d04122f8457b800d05d6025c63d932f18b2505c14591f9017e0c14181801c804b004400b8b7518f200a41088b75007231e200bc033002e0824106800d002201c40358037004a2b5c5eb801f21922f6c04d878101223d4c32a854f1b6d00960088017041a0824019807100d600dc006801925ce174c17585bf008e009403d801f219231ac04d87810122009c0608c62804b006400880170b7e0834019807105d60824035804703a600dc00692e70ba617342e8937b0b6e260462d849321de43c46298c3f013600d401286930d5e43ac46988cd11a2029c3eb8c4f219e3c5c20280e129c61fbc21f84a91e9e4f4438a8475024d011e5788af9075a03ea01bca2714da293c9978a648067005c1048011169e0834560800d00e22ddc44982eb16d2505c14591f916ce0c141818223003b276c913809a802f00740258029040a004400c80a1002a225400e82050022012c01480a1002a005a00ec04b003200743bb92e7006e055a00ec019003a13ac0a5401d8022012c00e80190422068438c8369123e1fcc1e283bd03520934019802b18ae262400f8c67008e08ec17e805e808f0764015891f0e3216ec0d080050a0a011c88e85610f020322019ca630066026c007897d1891007600c801d14d1012e0088053040a2b045b98a3909b2517c43a886b00962ddc3bb805111ee2d9a025c01114721364a2f88731b8a165c00c804b01260ef45b49025002e2d9a029c01100a605743bb803680a701d4175805280eb004400a83a50255014e108891f00321fcc00881a1169e2dcc51c84d928be21cc49e893900ea2da4095808d04760bf404d81430352093485893850462056c5b6818f00a501c60068096809702541a8403780320c3a008c011002a0e941de80370296051201bc011001a00dc0d583bd0776005400c83771d1201c41738a4b014a293201bc011074a00540068037009601c40a28089040a2b1456381b915a502265af8b6116a647a45aa4071802201761de80150295012e008800d002a0e941dd83bd02960514071805d0292053a01bc3bd074a0054006816b002a00ac0a58218802302a4008801906ee0bac9b7402d80e208341bb90c91cfe08746d6809b022623240914025a6f6012c0bf80b9035d004604c80a9006e0824106801905d64b9c04b85d300222ba45938b4d0e1a0eb4896887f05ce192474a8b3f01c23a5c26886551e722cda008c037012e0bac04c80a90412083401685a5015e004456e801f05ce19245708e8f004a19543c0809a802300b401b820d015202641758097003202bc2df808b011200b401b85bf041a02a404c82eb012e0064973808b0c92074c05784930e1a16d439885a526f6174c2e685d1122e2c8405a803501763e6400886fb0b0a012e96b937b018e03f4080804b115a00840d482fd11a6080481d8f170df21aaa063c1af0956) (ReplayFast.packedGroup 6 0x3af41e2802c801f005c03681ff001e24244858afd023e00462ae85a706f60bec0f9801128e2072414a9048802f2e24386820d03d22b0a001c003000201b2007c103056d000e00780030002082c033400f80060004007820500cd003e001800f0b2e000400c8003001e000451d8b51002e2e2404d82b705ce006a00bc00301363c6c4398dc5001e165c000889116f6027c5bc86f728e5004e008816526c1000e001859700020adc0148001040e081400940098166024a001c009000216fc001837b003a165c15b803b00562d4456193cd06ee1eec43a948516fa21ac0ad855f27421b7c02040119ec60d22001c0090002000c5bc8ac3279a1bb41ba887510d64e8415b40038012165c00085bf056e005c1db83bf0786052c008811701b2000c1ab91f3239239848b08f75259e3bb200bc00100120adc01880170abe19548bb8ecf077a3ad200bc02b26f6000400482b7006200744b981d5004e00bc002814b077a0f140128971002d00969d3937b0a0200042d5805b04f60b4c0ee839d06060d8406780f3004900be00082b7006216fc3bb8ed1005e3a2431b81410d8a3b22018c37326d5009e34685ab004d00be09f83bb0005009e4b983ed0bda48aca019225244617ec3a481e30cde0e82012c7190b7606ea00ec0090265006600982b6802f2fa46408e531601004e51d80691585004657d86cb191100261058597000200240468719000a052c88e801116a228ec89c86b11701004688e891f005600441698159123e14042b08edf00c2435c1de89a524425082008d11d123e14042b087190b76068406440098b2e0004008807d00562dec0048b50802300040088b791f6a2e22008c561000207541bf802b26f6000400985bf0eee0adc00883bb000605640408085038627c42c09221134a0b2416388c0802300042df87770c6e070c34793cd10ea21ac0088319009a29ba008d3ab0021004e2df877700250046644801117c5004e2b0837f000219540ea82b722ee3994767817104a6099473a8ea1255e4c0c71d88c9058a0eec18b92210c3d004639880b101d604dc6408a6f0aa2021c63f400991222e22000c001001a002400b8013002e00240008015001a004410c8b948023005c0048001043200e400b8011001200041d2800d179e04ec5d140178022002400083a5002a0064015801717a22d845d28b97075a00e456987c906e22dd200bc00100120e940158011002a165c00b81388023081c00840178002003400a83a5001200e400b8597005600744488088802f00ac5d39037158d004e10c8bcc80130174000c011040e00441078001007d001e3a093e4800300047d88013000e005c00882f100320c24012855b0012309c63c85b503a6065c3248377006601e404d80270caa348c086807720fe1ef42bf8db10a5e1c2c7a888b3026a261c20f93a11baa00bc264824a804f21343e38a1d26f601fc02c8d3d120234cc22680270af61cbc88e93e5101a30ec75a93010189009e25b852b1ac2354c7d780270d72358a004c02500023ec40098007002e00640048c0b17be192486483770136136c75a86df0caa009c5e985411d6d00267d8801700260044178801926f61c6408381d3001200f4864809b008600c462f82a30caa3a3c17487fd0f360114633867f23de3b9c46193150f9650240fd4045820e117c06894871bb631bc25e8edd028204c46db8dfb00de49ba018c7350b4a01fc3c08c6718de19fc8f784b7006222e42d88d571ad21af4a678d6680874dec004855b06ee4ff473f815b03f61b7c37e86fb09b6518c12e824f1cd900f60cb85a50ab600649bd80130eb60044178810718ae19241bb8033246e1f4c4218899013645cc86783b101c2207440d88290f3600f432a8cf5021a01dc83f87bd1b6214bc7a88135083a107c6ea802f099249ba01ec009081a01fc02c8d0319fa19fc25b844d0d9211bc2398693005e0f7488e82e10bfa4c4a013c6551f4a533ca2e8362804b00040098007002e0044178820b00322b9c57a8649004a19540118eb51d1e09641328e71011e3972012c0130022082c00b8fb1164a2d2432481d91242248c492801926f61c6403f8b3d004a08c40138059166a478c02240278b4a1cd40ec809b23ae13e43758e51008600c43d3903102c605cc45c80f50bc500965a481d90c920094492801105e2009c02c8b350062355c1328d50804f0044178801901361bac72887a702b60152012c735124a004400c8d5d013a00c404d80591669005e7d8802a800f00e40008011004a2d7c5e68ad1032e156c7d88ba30e6a076c5b98649000e2ebc83f810d00ee14bc3de8f510722107c5e084c90221001e0cb801900220bc44ac895516e600cc3e981f901c219241bb87190b6a2f344ab8953081a01fc5e080e701d2009c0038017013608c402c91e31772149c6b1844d0af5009e4aa89590b3a168404d80591771005e20688bf11322f344ab895312aa256400882f10032001c04d80591772149c25b874f0d921b7c3498017021206ba003c8bf09f21bac80784a102be111c2bd816d000e113441783da804b00e4000801105e20064012895b12ba2b4c5ba803310ea3c6c427930f01362ec402c8bba804b00e40088019279a0094000887505e2009c0198b69169e1cd400c801105e24f3443a803326f6002443b889b10e637144388f590b2e)) (q (ReplayFast.packedGroup 5 0x60c2d589f102b605f488180212052324a004c003000e00340458003000e0014005800926b22fba004c06d0006003410480090dda324c85388bf10d64eac15b400b990a08245f14007800e52b4284800e800f000c009800717de081c0084007801a000c0098b07000e002c0fa821100da16942ad837b002a0bbc15b82d90c920ddc1278985006e3ad2009c00d002e000c649837b002a0684102820b17de29e40098cb9123e01b409281a920d60adc01a83c51eb5004e00683ad26461d7c46587c31172205400981ab0ece01b2009c00d075a29ec036400781c2005c006800319260dec00a801317de001c0d0820b035229e49458cb9123e023403682cb056e049432482e7029a3a3a003c00d00062fbc4d089a306f62c1c99790cf19721f446a68f431b8a01b4843901d214e47bc0ad809b0dbe328c0038fcf017a14f40a1400b8016004e103820500230044033400b802e00340018bef002600340018bef04fe324c0ec80191972247c38c91e50016084200cc3ad0106437a005c2ef001619cc170400b856e0dec00a8299091e0d8c105800b160e019c1bb804f0c7d004e055827f192626844d1837b002a0b4416980191972447403685810e8219d4162824f056e518c00d8cab003a29e41058b0700ce156c1bb80130dfa08a49fe401d85ce030a00dc4af0956101432a80230282397a00cc1d9075a1cec86f870d265e232c583881503420e3c1798019195612bc29f80d4803344b41058a78802f07cc00a837b1e7e0bec169940b28e20a5c14a824f05a223040df809f00cd0036006820f002d003651d8017041a003403340118022005e0018b84802300a41028b07002232142c4806c802300a453c8011236a324c00c8017194500663c0806c802f007c0364011802200a41028b0714f232640398015236a324c00b83c30a2e36e200bc06d0b5600a464c8205160e29e405387c7117e421c853815b0dbe004c0f3401180da00a453c8c991946036c05b84cb0cfe13dc3468dde801f082404d800d001e083c528400f813600342ae85a700da083c10688e3145228ec7298a6f002229c40ff8a7d0eea001c2ea800f26990046006820f00da28ec7298a6f11ca238c008400d841a005c006806d0aba169c1048ad917ce2d4400c85d3003a2fa433f801a803b01b42c48be312c625943c0801117c9006e5a881070d1a2fa406d889d09a2377a00ccb5100da1754796868d1966443200bc00d13ba15742d386dc801b041c2ae85a7001a1dd49ac814b0c8617549a6937b0e82003e51085a30dfa0542006c20d001e01b400b8b0b1ca632241bd89ad135e15742d38011192e01b400682b706ee) (q (ReplayFast.packedGroup 1 0x3403680090006321400581210135002e001800900da00340038c851ca62c1c37689a1134600142dd85010ac20dfc48f820b1dbe29e403081c51946) (ReplayFast.packedGroup 0 0x2003400380030116001c0029359000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34789 : (runProg 6 (evenMask 217) (s34789,get4 s34789 0) p34789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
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
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h56 h60 h64 h78 h80 h84 h87 h91 h96 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u95 := (R u96 (R u91 (R u87 Z1603 87) 91) 96)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34789 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3553,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z755 80),Z4628,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u43 Z1801 43),(R Z5245 u126 126),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2525 49),Z7159,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z176,Z3767,Z176,Z176⟩,⟨(R (R Z1063 u22 22) u23 23),Z4829,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1988,(R Z5435 u22 22),Z1988,Z1988⟩,⟨(R Z2759 u22 22),Z7646,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u87 Z345 87),Z4048,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1286,(R Z4958 u22 22),Z1286,Z1286⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5732,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7838,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z499,(R Z4272 u84 84),Z499,Z499⟩,⟨(R u96 Z1451 96),(R (R Z5095 u22 22) u78 78),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u109 Z2316 109),Z6725,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4732 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1863,Z5298,Z1863,Z1863⟩,⟨(R u113 Z2557 113),Z7251,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3833,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1126,Z4870,Z1126,Z1126⟩,⟨Z2028,(R Z5482 u22 22),Z2028,Z2028⟩,⟨Z2804,(R Z7681 u64 64),Z2804,Z2804⟩⟩,⟨⟨(R Z378 u16 16),Z4101,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1333 u30 30),Z5005,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2206,(R Z5805 u126 126),Z2206,Z2206⟩,(R u60 Z3067 60)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z4350 u22 22),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R Z1518 u95 95),(R Z5142 u78 78),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u45 Z2337 45),Z6819,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,(R Z4759 u78 78),Z936,Z936⟩,⟨Z1885,(R Z5343 u84 84),Z1885,Z1885⟩,⟨Z2628,Z7399,Z2628,Z2628⟩⟩,⟨⟨(R Z271 u22 22),Z3877,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1146,(R (R Z4905 u78 78) u84 84),Z1146,Z1146⟩,⟨(R u56 Z2057 56),Z5601,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2852 56),Z7749,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u80 Z397 80),(R Z4138 u78 78),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1349,Z5041,Z1349,Z1349⟩,⟨(R u107 Z2239 107),(R Z5855 u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u80 Z597 80),Z4447,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u96 Z1669 96),(R Z5173 u78 78),(R u96 Z1669 96),(R u96 Z1669 96)⟩,⟨(R Z2456 u64 64),Z6870,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z998,Z4783,Z998,Z998⟩,⟨Z1949,(R (R Z5388 u84 84) u126 126),Z1949,Z1949⟩,⟨(R u49 Z2693 49),(R (R Z7460 u30 30) u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z300,(R Z3988 u84 84),Z300,Z300⟩,⟨(R (R u87 Z1199 87) u95 95),Z4929,(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨Z2080,Z5633,Z2080,Z2080⟩,⟨(R u60 Z2947 60),(R Z7784 u30 30),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z465,(R Z4192 u84 84),Z465,Z465⟩,⟨(R u91 Z1400 91),(R (R Z5071 u78 78) u126 126),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u107 Z2272 107),Z6549,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u109 Z660 109),Z4536,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1768,(R (R Z5206 u84 84) u126 126),Z1768,Z1768⟩,⟨(R u49 Z2505 49),Z7024,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 (R u80 Z813 80) 96),Z4652,(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨(R u107 Z1828 107),Z5262,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2529 49),(R Z7172 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3774,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1068 u23 23),Z4833,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1992,(R Z5442 u22 22),Z1992,Z1992⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7651 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z354,(R Z4062 u22 22),Z354,Z354⟩,⟨Z1307,(R (R Z4964 u22 22) u126 126),Z1307,Z1307⟩,⟨Z2155,(R Z5741 u126 126),Z2155,Z2155⟩,⟨Z2999,(R Z7845 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z506 u78 78),(R Z4296 u84 84),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1489 u30 30),(R (R Z5101 u22 22) u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2323 109),Z6758,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z906 u22 22),(R Z4736 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1869,Z5306,Z1869,Z1869⟩,⟨(R u49 Z2579 49),(R Z7259 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3859,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1132,(R Z4881 u126 126),Z1132,Z1132⟩,⟨Z2044,(R Z5488 u22 22),Z2044,Z2044⟩,⟨(R u87 Z2829 87),(R Z7701 u30 30),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z382,(R Z4114 u126 126),Z382,Z382⟩,⟨Z1337,Z5011,Z1337,Z1337⟩,⟨(R u43 Z2214 43),Z5818,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u60 Z3076 60)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z4363 u22 22) u126 126),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u96 Z1556 96),(R Z5157 u78 78),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u109 Z2357 109),(R Z6828 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z960 u27 27),(R Z4763 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1889,(R Z5347 u84 84),Z1889,Z1889⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7429,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z277,Z3881,Z277,Z277⟩,⟨(R u87 Z1178 87),(R Z4912 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u56 Z2061 56),Z5607,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7758 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z406,(R Z4156 u78 78),Z406,Z406⟩,⟨Z1353,(R Z5049 u126 126),Z1353,Z1353⟩,⟨(R u43 Z2243 43),Z5957,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3151 109)⟩,⟨⟨Z605,(R Z4462 u126 126),Z605,Z605⟩,⟨Z1678,(R (R Z5181 u78 78) u126 126),Z1678,Z1678⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6877 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3455⟩⟩,⟨⟨⟨Z149,Z3735,Z149,Z149⟩,⟨Z1002,(R Z4794 u84 84),Z1002,Z1002⟩,⟨Z1956,(R (R Z5395 u84 84) u126 126),Z1956,Z1956⟩,⟨(R u113 Z2708 113),Z7502,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z318,Z4000,Z318,Z318⟩,⟨(R (R (R Z1222 u22 22) u23 23) u32 32),(R Z4935 u126 126),(R (R (R Z1222 u22 22) u23 23) u32 32),(R (R (R Z1222 u22 22) u23 23) u32 32)⟩,⟨Z2090,(R Z5641 u126 126),Z2090,Z2090⟩,⟨(R u60 Z2957 60),(R Z7788 u30 30),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z471,Z4210,Z471,Z471⟩,⟨(R u91 Z1410 91),(R (R Z5077 u78 78) u84 84),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R Z2294 u124 124),(R Z6585 u30 30),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3239⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4549,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1772,(R Z5214 u22 22),Z1772,Z1772⟩,⟨(R u113 Z2509 113),(R Z7036 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u80 (R Z825 u78 78) 80),Z4676,(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨Z1849,Z5279,Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R Z7201 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3818,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1076,Z4851,Z1076,Z1076⟩,⟨Z1996,(R Z5458 u22 22),Z1996,Z1996⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7658 u30 30),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z360,Z4071,Z360,Z360⟩,⟨Z1315,Z4983,Z1315,Z1315⟩,⟨Z2178,(R Z5752 u126 126),Z2178,Z2178⟩,(R u43 Z3011 43)⟩,⟨⟨(R Z510 u78 78),(R Z4328 u22 22),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1497,(R Z5120 u78 78),Z1497,Z1497⟩,⟨(R u109 Z2328 109),Z6787,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3652,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,Z4745,Z927,Z927⟩,⟨Z1875,(R (R Z5318 u22 22) u84 84),Z1875,Z1875⟩,⟨(R u113 Z2603 113),Z7276,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z249,Z3863,Z249,Z249⟩,⟨Z1138,Z4888,Z1138,Z1138⟩,⟨Z2049,(R Z5494 u22 22),Z2049,Z2049⟩,⟨(R u87 Z2833 87),(R Z7734 u30 30),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u80 Z388 80),Z4120,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1341,Z5028,Z1341,Z1341⟩,⟨(R u43 Z2223 43),Z5827,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u45 Z3108 45)⟩,⟨⟨Z579,Z4425,Z579,Z579⟩,⟨(R (R (R Z1594 u23 23) u27 27) u32 32),(R (R Z5163 u78 78) u126 126),(R (R (R Z1594 u23 23) u27 27) u32 32),(R (R (R Z1594 u23 23) u27 27) u32 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6843,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z990,(R Z4769 u22 22),Z990,Z990⟩,⟨(R u45 Z1904 45),(R Z5365 u84 84),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7435 u30 30),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z289,Z3885,Z289,Z289⟩,⟨(R u87 Z1186 87),(R Z4916 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u56 Z2065 56),(R Z5623 u126 126),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u49 Z2902 49),(R Z7765 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4168 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1357,(R (R Z5058 u22 22) u78 78),Z1357,Z1357⟩,⟨(R u43 Z2247 43),(R Z6313 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z618,Z4519,Z618,Z618⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5192 u78 78) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u80 Z2480 80),(R Z6991 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3462⟩⟩,⟨⟨⟨Z158,Z3758,Z158,Z158⟩,⟨Z1006,(R Z4802 u22 22),Z1006,Z1006⟩,⟨Z1965,(R (R Z5401 u84 84) u126 126),Z1965,Z1965⟩,⟨(R u113 Z2719 113),(R Z7534 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z332 87),Z4008,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u96 Z1241 96),(R Z4941 u84 84),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2098 u120 120),(R Z5652 u126 126),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u60 Z2961 60),(R (R Z7793 u30 30) u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z476,Z4232,Z476,Z476⟩,⟨Z1427,(R (R Z5082 u78 78) u84 84),Z1427,Z1427⟩,⟨(R u45 Z2306 45),(R (R Z6600 u30 30) u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3262 u95 95)⟩,⟨⟨(R Z696 u30 30),Z4596,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1778,(R (R Z5220 u22 22) u126 126),Z1778,Z1778⟩,⟨(R u113 Z2513 113),Z7113,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3606,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4688 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1858,(R Z5290 u126 126),Z1858,Z1858⟩,⟨(R u113 Z2553 113),Z7238,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3828,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1093,(R Z4857 u126 126),Z1093,Z1093⟩,⟨Z2018,(R Z5476 u22 22),Z2018,Z2018⟩,⟨(R u56 Z2792 56),Z7673,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z369,Z4088,Z369,Z369⟩,⟨Z1322,(R Z4989 u126 126),Z1322,Z1322⟩,⟨Z2202,Z5796,Z2202,Z2202⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨(R u43 Z521 43),(R Z4344 u22 22),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1514 u95 95),(R Z5126 u78 78),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u45 Z2333 45),Z6796,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3658,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z931 u84 84),(R (R Z4752 u78 78) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1880,(R (R Z5322 u22 22) u84 84),Z1880,Z1880⟩,⟨(R u113 Z2614 113),Z7285,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z265,Z3873,Z265,Z265⟩,⟨Z1142,(R Z4896 u126 126),Z1142,Z1142⟩,⟨Z2053,(R Z5502 u22 22),Z2053,Z2053⟩,⟨(R u56 Z2844 56),(R Z7738 u30 30),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z392,(R (R Z4126 u78 78) u84 84),Z392,Z392⟩,⟨Z1345,Z5035,Z1345,Z1345⟩,⟨(R u107 Z2228 107),Z5838,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u45 Z3119 45)⟩,⟨⟨Z589,Z4443,Z589,Z589⟩,⟨(R u96 Z1664 96),(R Z5167 u78 78),(R u96 Z1664 96),(R u96 Z1664 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6855 u30 30) u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z994,Z4776,Z994,Z994⟩,⟨(R u109 Z1925 109),(R (R Z5371 u84 84) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2681,Z7451,Z2681,Z2681⟩⟩,⟨⟨Z296,Z3976,Z296,Z296⟩,⟨(R (R u87 Z1195 87) u95 95),(R Z4922 u22 22),(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨(R u56 Z2069 56),Z5627,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u113 Z2928 113),(R (R (R Z7775 u30 30) u64 64) u95 95),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z455,(R Z4172 u78 78),Z455,Z455⟩,⟨(R u91 Z1389 91),(R Z5065 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u43 Z2251 43),(R Z6458 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u45 Z628 45),Z4529,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1745,(R Z5199 u84 84),Z1745,Z1745⟩,⟨(R u49 Z2491 49),(R Z7003 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3467⟩⟩,⟨⟨⟨Z163,Z3762,Z163,Z163⟩,⟨Z1011,(R Z4808 u22 22),Z1011,Z1011⟩,⟨Z1981,(R (R Z5410 u84 84) u126 126),Z1981,Z1981⟩,⟨Z2734,(R Z7601 u30 30),Z2734,Z2734⟩⟩,⟨⟨(R u87 Z336 87),Z4027,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1278 u27 27),(R Z4951 u84 84),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5724,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2971,Z7833,Z2971,Z2971⟩⟩,⟨⟨Z484,Z4252,Z484,Z484⟩,⟨(R (R Z1434 u27 27) u32 32),(R (R Z5089 u22 22) u78 78),(R (R Z1434 u27 27) u32 32),(R (R Z1434 u27 27) u32 32)⟩,⟨(R u45 Z2311 45),(R Z6669 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3317⟩,⟨⟨(R Z746 u16 16),(R Z4615 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1782,Z5239,Z1782,Z1782⟩,⟨(R u113 Z2519 113),(R Z7139 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3557,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z776 u95 95),Z4632,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u43 Z1804 43),Z5246,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2526 49),Z7160,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z180,Z3769,Z180,Z180⟩,⟨(R (R Z1064 u22 22) u23 23),Z4830,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1989,(R Z5437 u22 22),Z1989,Z1989⟩,⟨Z2770,Z7647,Z2770,Z2770⟩⟩,⟨⟨(R u87 Z346 87),(R Z4052 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u91 Z1292 91),(R Z4959 u22 22),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5733,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7839 u64 64),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z500,(R Z4284 u84 84),Z500,Z500⟩,⟨Z1466,(R (R Z5096 u22 22) u78 78),Z1466,Z1466⟩,⟨(R u109 Z2317 109),(R Z6730 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3325⟩⟩,⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨Z883,(R Z4733 u78 78),Z883,Z883⟩,⟨Z1864,(R Z5301 u126 126),Z1864,Z1864⟩,⟨(R u113 Z2558 113),Z7255,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3847,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1127,Z4875,Z1127,Z1127⟩,⟨Z2032,(R Z5483 u22 22),Z2032,Z2032⟩,⟨(R Z2813 u23 23),(R Z7687 u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R Z379 u16 16),Z4103,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1334,Z5006,Z1334,Z1334⟩,⟨(R u43 Z2210 43),(R Z5809 u126 126),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u107 Z551 107),(R Z4352 u22 22),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u96 Z1546 96),(R Z5143 u78 78),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u45 Z2338 45),(R Z6820 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3674,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R Z4760 u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1886,(R Z5344 u84 84),Z1886,Z1886⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7401,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z272 u22 22),Z3878,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1147,(R (R Z4906 u22 22) u78 78),Z1147,Z1147⟩,⟨Z2058,Z5602,Z2058,Z2058⟩,⟨(R u56 Z2853 56),Z7754,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z398,(R Z4140 u78 78),Z398,Z398⟩,⟨Z1350,Z5042,Z1350,Z1350⟩,⟨(R u107 Z2240 107),Z5856,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u80 Z602 80),Z4448,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u96 (R u80 Z1670 80) 96),(R (R Z5176 u78 78) u126 126),(R u96 (R u80 Z1670 80) 96),(R u96 (R u80 Z1670 80) 96)⟩,⟨(R Z2457 u16 16),Z6871,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3451⟩⟩,⟨⟨⟨Z139,Z3719,Z139,Z139⟩,⟨Z999,(R (R Z4784 u22 22) u84 84),Z999,Z999⟩,⟨Z1950,(R Z5389 u84 84),Z1950,Z1950⟩,⟨(R u49 Z2694 49),(R Z7478 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z305,(R Z3990 u22 22),Z305,Z305⟩,⟨(R (R u87 Z1200 87) u95 95),Z4930,(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨Z2082,(R Z5636 u126 126),Z2082,Z2082⟩,⟨(R u60 Z2949 60),(R Z7785 u30 30),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z466,(R Z4194 u22 22),Z466,Z466⟩,⟨(R (R u91 Z1407 91) u95 95),(R Z5072 u78 78),(R (R u91 Z1407 91) u95 95),(R (R u91 Z1407 91) u95 95)⟩,⟨(R u107 Z2273 107),Z6553,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u109 Z663 109),(R Z4545 u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1769,(R Z5209 u22 22),Z1769,Z1769⟩,⟨(R u113 Z2506 113),(R Z7030 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3569,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 (R u80 Z820 80) 96),Z4656,(R u96 (R u80 Z820 80) 96),(R u96 (R u80 Z820 80) 96)⟩,⟨Z1833,Z5263,Z1833,Z1833⟩,⟨(R u49 Z2530 49),Z7191,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z189,Z3810,Z189,Z189⟩,⟨(R u87 Z1070 87),(R Z4836 u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1993,(R Z5455 u22 22),Z1993,Z1993⟩,⟨(R Z2783 u120 120),(R (R Z7652 u30 30) u95 95),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z356,(R Z4064 u22 22),Z356,Z356⟩,⟨Z1309,(R Z4965 u22 22),Z1309,Z1309⟩,⟨Z2175,Z5742,Z2175,Z2175⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7848 u64 64),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4308 u84 84) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1490 u30 30),(R Z5116 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2325 109),Z6762,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z907,Z4738,Z907,Z907⟩,⟨Z1870,(R Z5312 u126 126),Z1870,Z1870⟩,⟨(R u49 Z2587 49),(R Z7263 u30 30),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1133,Z4882,Z1133,Z1133⟩,⟨Z2046,(R Z5489 u22 22),Z2046,Z2046⟩,⟨Z2830,(R Z7703 u30 30),Z2830,Z2830⟩⟩,⟨⟨Z383,(R Z4115 u126 126),Z383,Z383⟩,⟨Z1338,Z5023,Z1338,Z1338⟩,⟨(R u43 Z2216 43),(R Z5821 u126 126),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z565,(R (R Z4364 u22 22) u126 126),Z565,Z565⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z5158 u78 78),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u109 Z2360 109),Z6833,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3399⟩⟩,⟨⟨⟨Z87,Z3682,Z87,Z87⟩,⟨(R (R Z962 u23 23) u27 27),(R (R Z4766 u78 78) u126 126),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1890,(R (R Z5350 u84 84) u126 126),Z1890,Z1890⟩,⟨(R u56 Z2647 56),Z7432,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z283,Z3882,Z283,Z283⟩,⟨(R u87 Z1180 87),(R Z4913 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2062,Z5617,Z2062,Z2062⟩,⟨(R (R u56 Z2864 56) u64 64),Z7759,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4160 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,Z5050,Z1354,Z1354⟩,⟨(R u43 Z2244 43),Z6005,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u80 Z608 80),(R Z4464 u126 126),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5182 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u80 Z2476 80),(R Z6883 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3456⟩⟩,⟨⟨⟨Z151,Z3737,Z151,Z151⟩,⟨Z1003,(R (R Z4797 u84 84) u126 126),Z1003,Z1003⟩,⟨Z1959,(R Z5396 u84 84),Z1959,Z1959⟩,⟨(R u113 Z2712 113),Z7507,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z321 u23 23),Z4005,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u96 (R u87 Z1229 87) 96),Z4936,(R u96 (R u87 Z1229 87) 96),(R u96 (R u87 Z1229 87) 96)⟩,⟨Z2093,Z5642,Z2093,Z2093⟩,⟨(R u60 Z2958 60),(R Z7789 u30 30),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z472,Z4212,Z472,Z472⟩,⟨(R (R u91 Z1411 91) u95 95),(R (R Z5079 u78 78) u84 84),(R (R u91 Z1411 91) u95 95),(R (R u91 Z1411 91) u95 95)⟩,⟨(R u45 Z2299 45),(R (R Z6597 u30 30) u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3248⟩,⟨⟨(R Z693 u16 16),Z4551,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1774,(R Z5215 u22 22),Z1774,Z1774⟩,⟨(R u113 Z2510 113),(R Z7052 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4685 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1850,(R Z5283 u126 126),Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R Z7229 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3823,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1077,Z4852,Z1077,Z1077⟩,⟨Z1999,(R Z5459 u22 22),Z1999,Z1999⟩,⟨Z2787,(R (R Z7659 u30 30) u64 64),Z2787,Z2787⟩⟩,⟨⟨Z363,Z4072,Z363,Z363⟩,⟨Z1316,Z4984,Z1316,Z1316⟩,⟨Z2196,Z5789,Z2196,Z2196⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z511 u78 78),(R Z4337 u22 22),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1498,(R Z5121 u78 78),Z1498,Z1498⟩,⟨(R u45 Z2330 45),Z6788,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3653,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z928,(R Z4749 u126 126),Z928,Z928⟩,⟨Z1876,(R (R Z5319 u22 22) u84 84),Z1876,Z1876⟩,⟨(R u113 Z2604 113),Z7278,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z256,Z3864,Z256,Z256⟩,⟨Z1139,Z4889,Z1139,Z1139⟩,⟨Z2050,(R (R Z5497 u22 22) u126 126),Z2050,Z2050⟩,⟨(R Z2834 u120 120),(R Z7735 u30 30),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z389,(R Z4122 u78 78),Z389,Z389⟩,⟨Z1342,Z5030,Z1342,Z1342⟩,⟨(R u43 Z2224 43),(R Z5830 u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u45 Z3113 45)⟩,⟨⟨(R Z586 u16 16),Z4427,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1597 u23 23) u27 27) u32 32),(R Z5164 u78 78),(R (R (R Z1597 u23 23) u27 27) u32 32),(R (R (R Z1597 u23 23) u27 27) u32 32)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6847 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3688,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z991,Z4771,Z991,Z991⟩,⟨(R u45 Z1905 45),(R Z5366 u84 84),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7442,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z292,Z3886,Z292,Z292⟩,⟨(R u87 Z1187 87),(R (R Z4919 u78 78) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u56 Z2066 56),Z5624,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2916,(R Z7768 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R u65 Z437 65),(R Z4169 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1358,(R Z5060 u78 78),Z1358,Z1358⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6453,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u45 Z622 45),Z4520,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5193 u22 22) u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u80 Z2481 80),(R Z6992 u30 30),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3463⟩⟩,⟨⟨⟨Z159,Z3759,Z159,Z159⟩,⟨Z1007,(R Z4805 u22 22),Z1007,Z1007⟩,⟨Z1967,(R Z5403 u84 84),Z1967,Z1967⟩,⟨(R u113 Z2720 113),(R (R Z7538 u30 30) u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z333,Z4016,Z333,Z333⟩,⟨Z1254,(R Z4946 u84 84),Z1254,Z1254⟩,⟨(R Z2099 u120 120),Z5718,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u60 Z2962 60),(R (R Z7795 u30 30) u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z477,Z4236,Z477,Z477⟩,⟨(R u60 Z1428 60),(R (R Z5083 u78 78) u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2308 45),Z6637,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3263 u95 95)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4600,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1779,(R Z5221 u22 22),Z1779,Z1779⟩,⟨(R u113 Z2515 113),(R Z7128 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3608,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4692,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1859,Z5291,Z1859,Z1859⟩,⟨(R u113 Z2554 113),(R Z7239 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3829,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1122,Z4858,Z1122,Z1122⟩,⟨Z2020,(R (R Z5479 u22 22) u126 126),Z2020,Z2020⟩,⟨(R u56 Z2793 56),(R Z7677 u64 64),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z372,Z4092,Z372,Z372⟩,⟨Z1323,Z4990,Z1323,Z1323⟩,⟨Z2203,Z5797,Z2203,Z2203⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨(R u43 Z530 43),(R Z4345 u22 22),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1515 u95 95),(R Z5139 u78 78),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u45 Z2334 45),Z6800,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3660,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z932 u84 84),(R (R Z4753 u22 22) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1882,(R (R (R Z5325 u22 22) u84 84) u126 126),Z1882,Z1882⟩,⟨(R u113 Z2616 113),(R Z7286 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3874,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1143,Z4897,Z1143,Z1143⟩,⟨Z2054,(R (R Z5508 u22 22) u126 126),Z2054,Z2054⟩,⟨(R u56 Z2846 56),(R Z7739 u30 30),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4127 u78 78) u84 84),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1346,Z5036,Z1346,Z1346⟩,⟨(R u107 Z2229 107),(R Z5841 u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z590 u16 16),Z4444,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u96 (R u80 Z1665 80) 96),(R (R Z5170 u78 78) u126 126),(R u96 (R u80 Z1665 80) 96),(R u96 (R u80 Z1665 80) 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6863,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3712,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z995,Z4778,Z995,Z995⟩,⟨(R u109 Z1931 109),(R Z5372 u84 84),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),(R Z7452 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z297 u78 78),(R Z3979 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R u87 Z1196 87) u95 95),Z4924,(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨Z2076,(R Z5630 u126 126),Z2076,Z2076⟩,⟨(R u113 Z2937 113),(R (R Z7781 u30 30) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z459,(R (R Z4182 u78 78) u126 126),Z459,Z459⟩,⟨(R u91 Z1390 91),(R Z5066 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6474,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3211⟩,⟨⟨(R u45 Z634 45),Z4530,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1754,(R Z5200 u84 84),Z1754,Z1754⟩,⟨(R u49 Z2492 49),(R Z7004 u30 30),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3488⟩⟩,⟨⟨⟨Z164,Z3763,Z164,Z164⟩,⟨Z1012,(R (R Z4811 u22 22) u126 126),Z1012,Z1012⟩,⟨Z1982,(R (R Z5417 u84 84) u126 126),Z1982,Z1982⟩,⟨(R u56 Z2736 56),(R Z7603 u30 30),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u87 Z340 87),Z4032,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u91 Z1281 91),(R Z4953 u22 22),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5726,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2982,Z7834,Z2982,Z2982⟩⟩,⟨⟨Z488,(R (R Z4254 u22 22) u84 84),Z488,Z488⟩,⟨(R u96 (R u91 Z1440 91) 96),(R (R Z5091 u22 22) u78 78),(R u96 (R u91 Z1440 91) 96),(R u96 (R u91 Z1440 91) 96)⟩,⟨(R u45 Z2312 45),Z6673,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3318⟩,⟨⟨(R Z747 u16 16),(R Z4616 u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1784,Z5240,Z1784,Z1784⟩,⟨(R u113 Z2521 113),(R Z7140 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3560,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 (R u80 Z809 80) 96),(R Z4644 u126 126),(R u96 (R u80 Z809 80) 96),(R u96 (R u80 Z809 80) 96)⟩,⟨(R u107 Z1815 107),Z5259,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2527 49),(R Z7169 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z182,Z3771,Z182,Z182⟩,⟨(R (R Z1065 u22 22) u23 23),Z4831,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1990,(R Z5438 u22 22),Z1990,Z1990⟩,⟨Z2779,Z7648,Z2779,Z2779⟩⟩,⟨⟨Z348,Z4056,Z348,Z348⟩,⟨(R u91 Z1293 91),(R Z4960 u22 22),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5736 u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2996 u124 124),(R Z7841 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z501,(R Z4288 u84 84),Z501,Z501⟩,⟨Z1477,(R (R Z5097 u22 22) u78 78),Z1477,Z1477⟩,⟨(R u109 Z2320 109),Z6742,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z904 u22 22),Z4734,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1866,Z5302,Z1866,Z1866⟩,⟨Z2574,(R Z7256 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1128,Z4876,Z1128,Z1128⟩,⟨Z2041,(R (R Z5486 u22 22) u126 126),Z2041,Z2041⟩,⟨Z2827,(R Z7688 u30 30),Z2827,Z2827⟩⟩,⟨⟨Z380,Z4104,Z380,Z380⟩,⟨Z1335,Z5007,Z1335,Z1335⟩,⟨(R u43 Z2212 43),(R Z5816 u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z4361 u22 22) u126 126),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u96 Z1547 96),(R (R Z5146 u78 78) u126 126),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u45 Z2339 45),Z6823,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R Z4761 u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1887,(R Z5345 u84 84),Z1887,Z1887⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7406,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R Z273 u22 22),Z3879,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u87 Z1175 87),(R Z4908 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u56 Z2059 56),Z5603,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u56 Z2856 56),Z7755,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u80 Z399 80),(R Z4148 u78 78),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1351,(R Z5045 u126 126),Z1351,Z1351⟩,⟨(R u107 Z2241 107),(R Z5862 u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u80 Z603 80),Z4452,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u96 (R u80 Z1671 80) 96),(R Z5177 u78 78),(R u96 (R u80 Z1671 80) 96),(R u96 (R u80 Z1671 80) 96)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6872,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3452⟩⟩,⟨⟨⟨Z141,Z3722,Z141,Z141⟩,⟨Z1000,(R Z4788 u84 84),Z1000,Z1000⟩,⟨Z1953,(R Z5391 u84 84),Z1953,Z1953⟩,⟨(R u49 Z2699 49),(R Z7482 u64 64),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z309,(R Z3992 u22 22),Z309,Z309⟩,⟨Z1201,Z4931,Z1201,Z1201⟩,⟨Z2086,Z5637,Z2086,Z2086⟩,⟨Z2952,(R (R Z7786 u30 30) u64 64),Z2952,Z2952⟩⟩,⟨⟨Z469,(R Z4196 u22 22),Z469,Z469⟩,⟨(R (R u91 Z1408 91) u95 95),(R (R (R Z5073 u22 22) u78 78) u84 84),(R (R u91 Z1408 91) u95 95),(R (R u91 Z1408 91) u95 95)⟩,⟨(R u107 Z2275 107),(R Z6565 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3237⟩,⟨⟨(R u109 Z664 109),(R Z4547 u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1770,(R Z5211 u22 22),Z1770,Z1770⟩,⟨(R u113 Z2507 113),(R Z7033 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 (R u80 Z822 80) 96),(R Z4668 u126 126),(R u96 (R u80 Z822 80) 96),(R u96 (R u80 Z822 80) 96)⟩,⟨Z1837,(R Z5266 u126 126),Z1837,Z1837⟩,⟨(R u49 Z2531 49),(R Z7193 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3816,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u87 Z1071 87),Z4837,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1994,(R Z5456 u22 22),Z1994,Z1994⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7654 u30 30),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z357,Z4069,Z357,Z357⟩,⟨Z1310,Z4980,Z1310,Z1310⟩,⟨Z2176,(R Z5745 u126 126),Z2176,Z2176⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7851 u64 64),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4312 u84 84),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1491 u30 30),(R Z5118 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2326 109),Z6779,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z908 u22 22),Z4740,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1873,(R (R Z5314 u22 22) u84 84),Z1873,Z1873⟩,⟨(R u49 Z2588 49),(R (R Z7264 u30 30) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,Z3861,Z244,Z244⟩,⟨Z1134,Z4883,Z1134,Z1134⟩,⟨Z2047,(R (R Z5492 u22 22) u126 126),Z2047,Z2047⟩,⟨(R u87 Z2831 87),(R (R Z7704 u30 30) u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u80 Z384 80),(R Z4116 u126 126),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1339,Z5024,Z1339,Z1339⟩,⟨(R u43 Z2217 43),Z5823,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z568,(R Z4366 u22 22),Z568,Z568⟩,⟨Z1588,(R Z5159 u78 78),Z1588,Z1588⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z6839 u30 30),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3403⟩⟩,⟨⟨⟨Z88,Z3683,Z88,Z88⟩,⟨(R u91 (R u87 Z979 87) 91),(R Z4767 u78 78),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨(R u45 Z1892 45),(R Z5351 u84 84),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u60 Z2648 60),(R Z7433 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z285,Z3883,Z285,Z285⟩,⟨(R u87 Z1181 87),(R Z4914 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u56 Z2063 56),Z5619,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R (R u56 Z2865 56) u64 64),Z7761,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4164 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1355,(R Z5056 u126 126),Z1355,Z1355⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6006,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3163⟩,⟨⟨(R u80 Z609 80),Z4468,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5185 u78 78) u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u80 Z2477 80),(R Z6916 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3458⟩⟩,⟨⟨⟨Z152,Z3739,Z152,Z152⟩,⟨Z1004,(R Z4798 u84 84),Z1004,Z1004⟩,⟨Z1962,(R Z5397 u84 84),Z1962,Z1962⟩,⟨(R u113 Z2713 113),(R Z7522 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z323 u23 23),Z4006,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1230 87),(R (R Z4937 u22 22) u84 84),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R Z2096 u120 120),(R Z5645 u126 126),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u60 Z2959 60),(R (R Z7790 u30 30) u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z474,Z4220,Z474,Z474⟩,⟨(R (R u91 Z1412 91) u95 95),(R (R Z5080 u78 78) u84 84),(R (R u91 Z1412 91) u95 95),(R (R u91 Z1412 91) u95 95)⟩,⟨(R u45 Z2300 45),(R (R Z6598 u30 30) u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3260 u95 95)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4552,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1775,(R Z5216 u22 22),Z1775,Z1775⟩,⟨(R u113 Z2511 113),Z7108,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4686 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1853,Z5286,Z1853,Z1853⟩,⟨(R u113 Z2551 113),Z7233,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z194,Z3825,Z194,Z194⟩,⟨(R u87 Z1082 87),Z4853,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2006,(R (R Z5462 u22 22) u126 126),Z2006,Z2006⟩,⟨(R u56 Z2789 56),(R Z7661 u95 95),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z365,Z4078,Z365,Z365⟩,⟨Z1317,Z4985,Z1317,Z1317⟩,⟨Z2197,Z5791,Z2197,Z2197⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨Z512,(R Z4340 u22 22),Z512,Z512⟩,⟨Z1499,(R Z5122 u78 78),Z1499,Z1499⟩,⟨(R u45 Z2331 45),(R Z6792 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3654,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z929,Z4750,Z929,Z929⟩,⟨Z1877,(R (R Z5320 u22 22) u84 84),Z1877,Z1877⟩,⟨(R u113 Z2605 113),Z7280,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z258,Z3866,Z258,Z258⟩,⟨Z1140,(R Z4892 u126 126),Z1140,Z1140⟩,⟨Z2051,(R Z5498 u22 22),Z2051,Z2051⟩,⟨(R u56 Z2841 56),(R Z7736 u30 30),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u80 Z390 80),(R Z4124 u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1343,Z5031,Z1343,Z1343⟩,⟨(R u43 Z2225 43),Z5831,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z587 u16 16),Z4428,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u96 Z1662 96),(R Z5165 u78 78),(R u96 Z1662 96),(R u96 Z1662 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6850 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z992,Z4773,Z992,Z992⟩,⟨Z1913,(R Z5367 u84 84),Z1913,Z1913⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7444 u30 30),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z294 u78 78),Z3930,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1190 87),(R Z4920 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2067,Z5625,Z2067,Z2067⟩,⟨(R u113 Z2921 113),(R (R Z7770 u30 30) u95 95),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4170 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1359,(R Z5062 u78 78),Z1359,Z1359⟩,⟨(R u43 Z2249 43),Z6454,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u45 Z625 45),Z4524,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1731,(R Z5195 u84 84),Z1731,Z1731⟩,⟨Z2482,Z6996,Z2482,Z2482⟩,Z3464⟩⟩,⟨⟨⟨Z160,Z3760,Z160,Z160⟩,⟨Z1008,(R Z4806 u22 22),Z1008,Z1008⟩,⟨Z1975,(R (R Z5406 u84 84) u126 126),Z1975,Z1975⟩,⟨(R u113 Z2725 113),(R Z7560 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z334 87),Z4020,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1275 u27 27),(R Z4947 u84 84),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R Z2100 u120 120),Z5720,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2963,(R (R Z7796 u30 30) u64 64),Z2963,Z2963⟩⟩,⟨⟨Z478,(R Z4246 u126 126),Z478,Z478⟩,⟨(R u60 Z1429 60),(R (R (R Z5086 u78 78) u84 84) u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2309 45),Z6653,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u96 Z3300 96)⟩,⟨⟨Z724,Z4604,Z724,Z724⟩,⟨Z1780,Z5236,Z1780,Z1780⟩,⟨(R u113 Z2516 113),Z7131,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3609,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4704 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1861,Z5292,Z1861,Z1861⟩,⟨(R u113 Z2555 113),Z7246,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3830,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1124,Z4868,Z1124,Z1124⟩,⟨Z2021,(R Z5480 u22 22),Z2021,Z2021⟩,⟨(R u56 Z2795 56),Z7678,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z375 u16 16),Z4096,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1327,Z5003,Z1327,Z1327⟩,⟨Z2204,(R Z5800 u126 126),Z2204,Z2204⟩,(R u60 Z3056 60)⟩,⟨⟨(R u107 Z542 107),(R Z4347 u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1516 u95 95),(R Z5140 u78 78),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u45 Z2335 45),Z6801,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z933 u84 84),(R Z4755 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1883,(R (R Z5326 u22 22) u84 84),Z1883,Z1883⟩,⟨(R u113 Z2617 113),(R Z7291 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z269,Z3875,Z269,Z269⟩,⟨Z1144,(R Z4903 u126 126),Z1144,Z1144⟩,⟨(R u56 Z2055 56),Z5599,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2847 56),(R (R Z7740 u30 30) u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z395,(R (R Z4128 u78 78) u84 84),Z395,Z395⟩,⟨Z1347,Z5037,Z1347,Z1347⟩,⟨(R u107 Z2230 107),(R Z5845 u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3124 45)⟩,⟨⟨(R Z591 u16 16),Z4445,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u96 (R u80 Z1667 80) 96),(R Z5171 u78 78),(R u96 (R u80 Z1667 80) 96),(R u96 (R u80 Z1667 80) 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6867,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z996,Z4779,Z996,Z996⟩,⟨Z1939,(R Z5384 u84 84),Z1939,Z1939⟩,⟨(R u49 Z2687 49),(R Z7456 u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z298 u78 78),(R Z3980 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1197 87),Z4926,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2077,Z5631,Z2077,Z2077⟩,⟨Z2942,(R Z7782 u30 30),Z2942,Z2942⟩⟩,⟨⟨Z460,(R (R Z4184 u78 78) u126 126),Z460,Z460⟩,⟨(R u91 Z1394 91),(R Z5067 u78 78),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u107 Z2269 107),(R Z6533 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u109 Z657 109),Z4531,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1755,(R Z5202 u84 84),Z1755,Z1755⟩,⟨(R u49 Z2495 49),(R (R Z7008 u30 30) u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3489⟩⟩,⟨⟨⟨Z165,Z3764,Z165,Z165⟩,⟨Z1014,(R Z4812 u22 22),Z1014,Z1014⟩,⟨Z1985,(R Z5432 u22 22),Z1985,Z1985⟩,⟨(R u56 Z2745 56),(R (R Z7604 u30 30) u64 64),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4042 u126 126),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u91 Z1283 91),(R Z4955 u22 22),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5727,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2992,Z7835,Z2992,Z2992⟩⟩,⟨⟨Z489,(R (R Z4256 u22 22) u84 84),Z489,Z489⟩,⟨(R u91 Z1442 91),(R (R Z5093 u22 22) u78 78),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2313 109),Z6677,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3319⟩,⟨⟨(R Z748 u16 16),Z4620,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1789 43),Z5241,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,(R Z7143 u30 30),Z2522,Z2522⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3564,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 (R u80 Z811 80) 96),Z4648,(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,⟨(R u107 Z1819 107),Z5260,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2528 49),Z7170,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z185,Z3773,Z185,Z185⟩,⟨(R Z1067 u22 22),Z4832,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1991,(R (R Z5441 u22 22) u126 126),Z1991,Z1991⟩,⟨(R (R Z2781 u120 120) u126 126),Z7650,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z353,(R Z4061 u22 22),Z353,Z353⟩,⟨Z1305,(R Z4961 u22 22),Z1305,Z1305⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5738,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7842 u64 64),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z505,(R Z4292 u84 84),Z505,Z505⟩,⟨Z1480,(R (R (R Z5100 u22 22) u78 78) u126 126),Z1480,Z1480⟩,⟨(R u109 Z2321 109),Z6745,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z905 u22 22),(R Z4735 u84 84),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1867,(R Z5305 u126 126),Z1867,Z1867⟩,⟨(R u49 Z2576 49),(R (R Z7257 u30 30) u95 95),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3858,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1131,Z4877,Z1131,Z1131⟩,⟨Z2043,(R Z5487 u22 22),Z2043,Z2043⟩,⟨(R u87 Z2828 87),Z7695,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u80 Z381 80),(R Z4113 u126 126),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1336,(R Z5010 u126 126),Z1336,Z1336⟩,⟨(R u43 Z2213 43),Z5817,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R Z4362 u22 22) u126 126),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1550,(R Z5147 u78 78),Z1550,Z1550⟩,⟨(R u109 Z2356 109),Z6824,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3677,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z959 u23 23),(R Z4762 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1888,(R Z5346 u84 84),Z1888,Z1888⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7424,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z276,Z3880,Z276,Z276⟩,⟨(R u87 Z1177 87),(R Z4910 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2060,(R Z5606 u126 126),Z2060,Z2060⟩,⟨(R u56 Z2859 56),Z7757,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z402,(R Z4154 u78 78),Z402,Z402⟩,⟨Z1352,Z5046,Z1352,Z1352⟩,⟨Z2242,(R Z5868 u126 126),Z2242,Z2242⟩,(R u109 Z3150 109)⟩,⟨⟨(R u80 Z604 80),(R Z4461 u126 126),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u96 (R Z1673 u95 95) 96),(R Z5178 u78 78),(R u96 (R Z1673 u95 95) 96),(R u96 (R Z1673 u95 95) 96)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6873 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3454⟩⟩,⟨⟨⟨Z146,Z3733,Z146,Z146⟩,⟨Z1001,(R Z4793 u84 84),Z1001,Z1001⟩,⟨Z1955,(R Z5392 u84 84),Z1955,Z1955⟩,⟨(R u49 Z2700 49),(R Z7488 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z315,Z3998,Z315,Z315⟩,⟨(R u56 Z1220 56),Z4932,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2088,Z5638,Z2088,Z2088⟩,⟨Z2956,(R Z7787 u30 30),Z2956,Z2956⟩⟩,⟨⟨Z470,Z4204,Z470,Z470⟩,⟨(R (R u91 Z1409 91) u95 95),(R (R Z5075 u78 78) u84 84),(R (R u91 Z1409 91) u95 95),(R (R u91 Z1409 91) u95 95)⟩,⟨(R u107 Z2277 107),(R Z6581 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3238⟩,⟨⟨(R Z665 u78 78),(R Z4548 u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1771,(R Z5213 u22 22),Z1771,Z1771⟩,⟨(R u113 Z2508 113),(R Z7035 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3582,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 (R u80 Z823 80) 96),Z4672,(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,⟨Z1841,Z5267,Z1841,Z1841⟩,⟨(R u49 Z2532 49),Z7200,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3817,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u87 Z1072 87),Z4850,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1995,(R Z5457 u22 22),Z1995,Z1995⟩,⟨(R Z2785 u126 126),(R Z7655 u30 30),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z359,Z4070,Z359,Z359⟩,⟨Z1311,Z4982,Z1311,Z1311⟩,⟨Z2177,Z5746,Z2177,Z2177⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z509,(R Z4320 u22 22),Z509,Z509⟩,⟨Z1492,(R Z5119 u78 78),Z1492,Z1492⟩,⟨(R u109 Z2327 109),Z6781,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,Z4742,Z926,Z926⟩,⟨Z1874,(R (R Z5316 u22 22) u84 84),Z1874,Z1874⟩,⟨(R u113 Z2602 113),(R (R Z7271 u64 64) u95 95),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z247,Z3862,Z247,Z247⟩,⟨Z1137,(R Z4887 u126 126),Z1137,Z1137⟩,⟨Z2048,(R Z5493 u22 22),Z2048,Z2048⟩,⟨(R u87 Z2832 87),(R (R Z7733 u30 30) u95 95),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z386,Z4118,Z386,Z386⟩,⟨Z1340,(R Z5027 u126 126),Z1340,Z1340⟩,⟨(R u43 Z2222 43),(R Z5826 u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3105⟩,⟨⟨Z573,(R Z4368 u22 22),Z573,Z573⟩,⟨(R (R (R Z1593 u23 23) u27 27) u32 32),(R Z5160 u78 78),(R (R (R Z1593 u23 23) u27 27) u32 32),(R (R (R Z1593 u23 23) u27 27) u32 32)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6842,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3405⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z4768 u84 84),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨(R u45 Z1899 45),(R Z5364 u84 84),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7434,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z286,Z3884,Z286,Z286⟩,⟨(R u87 Z1184 87),(R Z4915 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2064,Z5620,Z2064,Z2064⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7762 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z429,(R Z4166 u78 78),Z429,Z429⟩,⟨Z1356,(R (R Z5057 u78 78) u84 84),Z1356,Z1356⟩,⟨(R u43 Z2246 43),Z6008,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3179 u64 64)⟩,⟨⟨Z615,Z4517,Z615,Z615⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5186 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u80 Z2479 80),(R Z6945 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3460⟩⟩,⟨⟨⟨Z156,Z3756,Z156,Z156⟩,⟨Z1005,(R Z4800 u22 22),Z1005,Z1005⟩,⟨Z1964,(R Z5398 u84 84),Z1964,Z1964⟩,⟨(R u113 Z2714 113),Z7526,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z329 87),Z4007,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u96 (R u87 Z1235 87) 96),(R Z4939 u84 84),(R u96 (R u87 Z1235 87) 96),(R u96 (R u87 Z1235 87) 96)⟩,⟨Z2097,Z5646,Z2097,Z2097⟩,⟨(R u60 Z2960 60),(R Z7791 u30 30),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z475,Z4224,Z475,Z475⟩,⟨Z1413,(R (R Z5081 u78 78) u84 84),Z1413,Z1413⟩,⟨(R u45 Z2301 45),(R (R Z6599 u30 30) u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3261 u95 95)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4592,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1776,(R Z5217 u22 22),Z1776,Z1776⟩,⟨(R u113 Z2512 113),(R Z7109 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4687 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1856,Z5287,Z1856,Z1856⟩,⟨(R u113 Z2552 113),Z7236,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3826,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1083 87),Z4854,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2017,(R Z5463 u22 22),Z2017,Z2017⟩,⟨(R u56 Z2790 56),(R Z7662 u95 95),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z366,Z4080,Z366,Z366⟩,⟨Z1321,Z4986,Z1321,Z1321⟩,⟨Z2201,(R Z5794 u126 126),Z2201,Z2201⟩,(R u107 Z3042 107)⟩,⟨⟨(R u43 Z519 43),(R Z4342 u22 22),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1513 u95 95),(R (R Z5125 u78 78) u126 126),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u45 Z2332 45),Z6794,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z930 u84 84),(R Z4751 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1879,(R (R Z5321 u22 22) u84 84),Z1879,Z1879⟩,⟨(R u113 Z2613 113),(R Z7282 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z262,Z3868,Z262,Z262⟩,⟨Z1141,Z4893,Z1141,Z1141⟩,⟨(R u56 Z2052 56),(R (R Z5501 u22 22) u126 126),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2843 56),(R Z7737 u30 30),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z391,(R (R Z4125 u78 78) u84 84),Z391,Z391⟩,⟨Z1344,(R Z5034 u126 126),Z1344,Z1344⟩,⟨(R u107 Z2226 107),(R Z5837 u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z588 u16 16),Z4441,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u96 (R u80 Z1663 80) 96),(R Z5166 u78 78),(R u96 (R u80 Z1663 80) 96),(R u96 (R u80 Z1663 80) 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6851 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z993,Z4775,Z993,Z993⟩,⟨(R u109 Z1918 109),(R Z5368 u84 84),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7448,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z295 u78 78),Z3954,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1193 87),(R Z4921 u84 84),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u56 Z2068 56),Z5626,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u113 Z2924 113),(R (R Z7772 u30 30) u95 95),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4171 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u91 Z1388 91),(R Z5064 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6457 u30 30),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u45 Z627 45),Z4528,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1742,(R Z5197 u84 84),Z1742,Z1742⟩,⟨(R u49 Z2490 49),(R Z7000 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3465⟩⟩,⟨⟨⟨Z161,Z3761,Z161,Z161⟩,⟨Z1009,(R Z4807 u22 22),Z1009,Z1009⟩,⟨Z1979,(R Z5407 u84 84),Z1979,Z1979⟩,⟨(R u113 Z2726 113),(R Z7596 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z335,Z4025,Z335,Z335⟩,⟨(R Z1276 u27 27),(R (R Z4950 u84 84) u126 126),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R Z2101 u120 120),(R Z5723 u126 126),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2965,(R Z7826 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z483,(R Z4248 u126 126),Z483,Z483⟩,⟨(R u60 Z1433 60),(R (R Z5087 u78 78) u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2310 45),Z6657,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨⟨Z741,(R Z4613 u126 126),Z741,Z741⟩,⟨Z1781,Z5238,Z1781,Z1781⟩,⟨(R u113 Z2518 113),Z7135,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3612,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4708,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1862,(R Z5296 u126 126),Z1862,Z1862⟩,⟨(R u113 Z2556 113),(R Z7248 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3831,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1125,Z4869,Z1125,Z1125⟩,⟨Z2022,(R Z5481 u22 22),Z2022,Z2022⟩,⟨Z2801,Z7680,Z2801,Z2801⟩⟩,⟨⟨(R Z377 u16 16),Z4100,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1330 u30 30),Z5004,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2205,Z5802,Z2205,Z2205⟩,(R u60 Z3061 60)⟩,⟨⟨(R u107 Z547 107),(R Z4348 u22 22),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1517,(R Z5141 u78 78),Z1517,Z1517⟩,⟨(R u45 Z2336 45),Z6812,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3668,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z934,(R Z4757 u78 78),Z934,Z934⟩,⟨Z1884,(R Z5341 u84 84),Z1884,Z1884⟩,⟨Z2626,(R Z7292 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R Z270 u22 22),Z3876,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1145,(R Z4904 u78 78),Z1145,Z1145⟩,⟨Z2056,Z5600,Z2056,Z2056⟩,⟨(R u56 Z2850 56),(R (R Z7747 u64 64) u95 95),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u80 Z396 80),(R Z4137 u78 78),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1348,(R Z5040 u126 126),Z1348,Z1348⟩,⟨(R u107 Z2238 107),(R Z5852 u126 126),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u45 Z3125 45)⟩,⟨⟨(R u80 Z596 80),Z4446,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u96 (R u80 Z1668 80) 96),(R Z5172 u78 78),(R u96 (R u80 Z1668 80) 96),(R u96 (R u80 Z1668 80) 96)⟩,⟨Z2435,Z6869,Z2435,Z2435⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3715,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z997,(R Z4782 u126 126),Z997,Z997⟩,⟨Z1943,(R Z5385 u84 84),Z1943,Z1943⟩,⟨(R u49 Z2688 49),(R Z7459 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3984,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R u87 Z1198 87) u95 95),Z4928,(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨Z2079,Z5632,Z2079,Z2079⟩,⟨Z2946,(R Z7783 u30 30),Z2946,Z2946⟩⟩,⟨⟨Z463,(R Z4188 u78 78),Z463,Z463⟩,⟨(R u91 Z1395 91),(R Z5068 u78 78),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u107 Z2270 107),Z6545,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u109 Z659 109),Z4532,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1756,(R Z5203 u84 84),Z1756,Z1756⟩,⟨(R u49 Z2500 49),Z7023,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3491⟩⟩,⟨⟨⟨Z174,Z3765,Z174,Z174⟩,⟨Z1042,Z4827,Z1042,Z1042⟩,⟨Z1986,(R Z5434 u22 22),Z1986,Z1986⟩,⟨(R u56 Z2748 56),(R Z7643 u30 30),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4044 u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u91 Z1284 91),(R Z4957 u22 22),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5730 u126 126),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7836 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z495,(R Z4269 u84 84),Z495,Z495⟩,⟨(R u96 (R u91 Z1445 91) 96),(R (R Z5094 u22 22) u78 78),(R u96 (R u91 Z1445 91) 96),(R u96 (R u91 Z1445 91) 96)⟩,⟨(R u109 Z2315 109),(R Z6697 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3321⟩,⟨⟨(R Z749 u16 16),Z4624,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1792 43),Z5242,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2523 49),(R (R Z7144 u30 30) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34789 ok34789)
