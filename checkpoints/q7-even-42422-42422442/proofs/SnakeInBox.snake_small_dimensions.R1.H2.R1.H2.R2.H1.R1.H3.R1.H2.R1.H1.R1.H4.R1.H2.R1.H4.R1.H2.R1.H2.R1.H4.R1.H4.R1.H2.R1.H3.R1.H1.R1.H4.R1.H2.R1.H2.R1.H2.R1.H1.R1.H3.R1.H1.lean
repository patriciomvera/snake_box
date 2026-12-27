import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s33983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10939531331) (lf 8707908141265799938108) (lf 57349)) (node (lf 33538124849165) (lf 9372026945722454507560) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306960662733) (lf 14966620196) (lf 130306960662733) (lf 130306960662733)) (node (lf 1080994218402152652) (lf 6936777493816350752788) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 2885804043) (lf 1144014371850010678) (lf 2885804043) (lf 2885804043)) (node (lf 7852040213) (lf 7379562420672666271798) (lf 7852040213) (lf 7852040213)) (node (lf 1744981) (lf 936836692550746120) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 855787294031331388) (lf 16443547861) (lf 16443547861))) (node (node (lf 3959676955) (lf 1144030864524427348) (lf 3959676955) (lf 3959676955)) (node (lf 35738356244535) (lf 131949717749818) (lf 35738356244535) (lf 35738356244535)) (node (lf 1728715) (lf 93469226123276) (lf 1728715) (lf 1728715)) (node (lf 3195149) (lf 127554355527716) (lf 3195149) (lf 3195149))) (node (node (lf 15503646887) (lf 927828391100006430) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172895966150788) (lf 954876377143345230) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 15570108428) (lf 15369543845) (lf 15369543845)) (node (lf 3244363) (lf 936849882931986480) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1089541) (lf 89620801880094) (lf 8707908152260916215888) (lf 1089541)) (node (lf 12819193999) (lf 954857684640153644) (lf 12819193999) (lf 12819193999)) (node (lf 131405666967751) (lf 1062965522482430002) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114734831) (lf 114359142055956) (lf 17114734831) (lf 17114734831))) (node (node (lf 13892837519) (lf 6442999866) (lf 13892837519) (lf 13892837519)) (node (lf 105015777091751) (lf 918834387863830582) (lf 105015777091751) (lf 105015777091751)) (node (lf 729111) (lf 93467615510536) (lf 729111) (lf 729111)) (node (lf 16577896681) (lf 13959954512) (lf 16577896681) (lf 16577896681))) (node (node (lf 120958896832666) (lf 756691605259616286) (lf 120958896832666) (lf 120958896832666)) (node (lf 12819292319) (lf 7822347334334842257472) (lf 12819292319) (lf 12819292319)) (node (lf 1810637) (lf 1098968476816801804) (lf 1810637) (lf 1810637)) (node (lf 3473695) (lf 103365233573926) (lf 3473695) (lf 3473695))) (node (node (lf 31338833158153) (lf 7527046293573482151976) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485877828) (lf 131949717749856) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282160193960349040712) (lf 7674692289463813898254) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3318163) (lf 13153894448) (lf 3318163) (lf 3318163)))) (node (node (node (lf 882795696851320965) (lf 107213659013160) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 7583703085) (lf 900814489917128748) (lf 7583703085) (lf 7583703085)) (node (lf 5436465229) (lf 1098994320709419076) (lf 5436465229) (lf 5436465229)) (node (lf 62129722695761) (lf 1062939682751217700) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3422724115) (lf 1080969474624847936) (lf 3422724115) (lf 3422724115)) (node (lf 4362543159) (lf 900825483422728250) (lf 4362543159) (lf 4362543159)) (node (lf 2023647) (lf 7674692286165279014920) (lf 2023647) (lf 2023647)) (node (lf 8523833403) (lf 8707628904894762926116) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140627843072142) (lf 7379517371482252951582) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691421881) (lf 7822338331533634011208) (lf 106115691421881) (lf 106115691421881)) (node (lf 106994141370981130044981282) (lf 101158828245004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178801) (lf 1098971775351783466) (lf 3178801) (lf 3178801))) (node (node (lf 128105521160329) (lf 954855485616898088) (lf 128105521160329) (lf 128105521160329)) (node (lf 119311039013001) (lf 122607894986764) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638012073) (lf 6272631656766815633428) (lf 15638012073) (lf 15638012073)) (node (lf 3342697) (lf 8707691962986127622194) (lf 3342697) (lf 3342697)))) (node (node (node (lf 73733) (lf 1144008871808172067) (lf 73733) (lf 73733)) (node (lf 7852204083) (lf 9371900847131911159852) (lf 7852204083) (lf 7852204083)) (node (lf 7584096337) (lf 882780298318807048) (lf 7584096337) (lf 7584096337)) (node (lf 132507124957392) (lf 129753110380592) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12282159251) (lf 954875284275494988) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665770) (lf 112156629106746) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 761931) (lf 846754799297871884) (lf 761931) (lf 761931)) (node (lf 140204578889919) (lf 9002812838871671652388) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 125905692598437) (lf 7527136360068471586846) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412161093) (lf 1080973870054113352) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 1062950674377408524) (lf 7047258149) (lf 7047258149)) (node (lf 3506491) (lf 107763548586026) (lf 3506491) (lf 3506491))) (node (node (lf 26941055131685) (lf 900812292772921384) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772246155) (lf 1728672) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930667) (lf 7231889370199221420052) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375485) (lf 107764488110136) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138821) (lf 878301993499017246) (lf 9003074060844199149628) (lf 1138821)) (node (lf 103915460059301) (lf 7379517379178834346028) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062970472298815690) (lf 122607492284464) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1080994217999302828) (lf 9002812830075578630164) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 13624500363) (lf 105557613084730) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 864791190456238134) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 6125057697579801018376) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800679) (lf 1062952876890751036) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671579283) (lf 10939760736) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956087) (lf 7600959383852160712768) (lf 69823350956087) (lf 69823350956087)) (node (lf 1663131) (lf 104464342564876) (lf 1663131) (lf 1663131)) (node (lf 3375377) (lf 134151425392676) (lf 3375377) (lf 3375377))) (node (node (lf 26940786663461) (lf 954849990743326750) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893181639) (lf 1080977167783559246) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 16375513100) (lf 16040927463) (lf 16040927463)) (node (lf 3359055) (lf 12348489776) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630585349) (lf 774711505823563816) (lf 129756331606096) (lf 4630585349)) (node (lf 16040583335) (lf 1144008871808286764) (lf 16040583335) (lf 16040583335)) (node (lf 113813078204559) (lf 14161428530) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773452495) (lf 129752305074196) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5435940877) (lf 10939760698) (lf 5435940877) (lf 5435940877)) (node (lf 105015642841239) (lf 8855364996966898057270) (lf 105015642841239) (lf 105015642841239)) (node (lf 581655) (lf 882780298319101960) (lf 581655) (lf 581655)) (node (lf 16443580601) (lf 1071986464424575084) (lf 16443580601) (lf 16443580601))) (node (node (lf 10551960965571011592206) (lf 774706001218994206) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1144019871287656606) (lf 9371873836529263165504) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 778271) (lf 11140382732) (lf 778271) (lf 778271)) (node (lf 3195173) (lf 127554489745446) (lf 3195173) (lf 3195173))) (node (node (lf 57728186064937) (lf 8855211866882985787432) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912455614661) (lf 1004384089891045384) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282160193960214593576) (lf 8707800029585975410702) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3473761) (lf 1098992666072973360) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9597689991) (lf 107213926907948) (lf 9597689991) (lf 9597689991)) (node (lf 7583834161) (lf 7822338316140471222316) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192783) (lf 15571083368) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992464) (lf 11141382182) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013756563) (lf 1144019869408149568) (lf 12013756563) (lf 12013756563)) (node (lf 466985) (lf 105559559241786) (lf 466985) (lf 466985)) (node (lf 2023575) (lf 104462731952136) (lf 2023575) (lf 2023575)) (node (lf 14020088513050675347548) (lf 828752495148138532) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1335331) (lf 8855256897381701435422) (lf 1335331) (lf 1335331)) (node (lf 869299194305118368) (lf 7822347338732888768584) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876163) (lf 127550328537100) (lf 1876163) (lf 1876163)) (node (lf 3227955) (lf 9002812842170206535722) (lf 3227955) (lf 3227955))) (node (node (lf 8560118005452542083208) (lf 1144006672785031208) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560226109437932765320) (lf 122606285078542) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960491) (lf 6936714443421567451156) (lf 7449960491) (lf 7449960491)) (node (lf 3342701) (lf 103366038880306) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4899282953) (lf 878307492667850806) (lf 4899282953) (lf 4899282953)) (node (lf 3422855189) (lf 1080958476891324460) (lf 3422855189) (lf 3422855189)) (node (lf 132505178579145) (lf 639585917098639368) (lf 132505178579145) (lf 132505178579145)) (node (lf 16577896691) (lf 828760198708920370) (lf 16577896691) (lf 16577896691))) (node (node (lf 819742003734659206) (lf 1144026468625399884) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575931) (lf 954876376337989690) (lf 4362575931) (lf 4362575931)) (node (lf 1007691) (lf 765693303332175884) (lf 1007691) (lf 1007691)) (node (lf 1148555360443547838) (lf 8560118002699601379364) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1026913085091496068) (lf 8855301933377975222302) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681115943859833552900) (lf 8855365009061525962828) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 936852081955274764) (lf 7852564549) (lf 7852564549)) (node (lf 3440961) (lf 129753781469226) (lf 3440961) (lf 3440961))) (node (node (lf 33538124898341) (lf 8855355982071061905448) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928820162629) (lf 122606552743972) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930605) (lf 93468420816916) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473789) (lf 129754720993336) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1138823) (lf 878307491057238046) (lf 114361960628286) (lf 1138823)) (node (lf 103365704237220) (lf 819749696624312364) (lf 103365704237220) (lf 103365704237220)) (node (lf 61028197556295) (lf 122609505796144) (lf 61028197556295) (lf 61028197556295)) (node (lf 13503584177088541573222) (lf 8707691946493453205524) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1171471) (lf 109955995164730) (lf 1171471) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 7527172402059630149686) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470204565) (lf 8560027915313891016712) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089207) (lf 12751994942) (lf 2089207) (lf 2089207))) (node (node (lf 12684845205) (lf 131954482577520) (lf 12684845205) (lf 12684845205)) (node (lf 69823216705567) (lf 900825486912454720) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321749) (lf 765702099425329164) (lf 6510321749) (lf 6510321749)) (node (lf 3375385) (lf 93469628776486) (lf 3375385) (lf 3375385))) (node (node (lf 31339370061863) (lf 1144001175227203614) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893165191) (lf 9372026966613175435342) (lf 13893165191) (lf 13893165191)) (node (lf 16577847527) (lf 936836692953399310) (lf 16577847527) (lf 16577847527)) (node (lf 3375445) (lf 1062952873400696880) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630683653) (lf 864783498371137576) (lf 129757942218856) (lf 4630683653)) (node (lf 130854635782310) (lf 7822284272944942678060) (lf 130854635782310) (lf 130854635782310)) (node (lf 8191291231262545068174) (lf 1062972119954849848) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762366017742) (lf 90170691289124) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3288440841) (lf 900825489529700416) (lf 3288440841) (lf 3288440841)) (node (lf 9076653869361651925142) (lf 8855392018564662329398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827033) (lf 7231925392399170682888) (lf 1827033) (lf 1827033)) (node (lf 135256306679992) (lf 747687701318516772) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 86441664369572064459407374) (lf 7600833264370896437278) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356228145) (lf 9371900858127027437632) (lf 35738356228145) (lf 35738356228145)) (node (lf 12986944728738600517712) (lf 846770192460890124) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162407) (lf 801734195516145706) (lf 3162407) (lf 3162407))) (node (node (lf 92919941079177) (lf 7084369471799921393704) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614601) (lf 122605478772748) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257833) (lf 134149948997646) (lf 15638257833) (lf 15638257833)) (node (lf 3195235) (lf 15570108464) (lf 3195235) (lf 3195235)))) (node (node (node (lf 10134610055) (lf 878307491996762156) (lf 10134610055) (lf 10134610055)) (node (lf 92487031319406406267060242) (lf 7822347323339725979692) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 62127843418185) (lf 16376389748) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107241) (lf 1062942981286101034) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295408787) (lf 954873085252239432) (lf 14295408787) (lf 14295408787)) (node (lf 12416639145) (lf 927851479636181050) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 8707908112678497615880) (lf 5973385289) (lf 5973385289)) (node (lf 114852565098911132447113276) (lf 1062939679261065252) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 417827) (lf 900806791725006878) (lf 417827) (lf 417827)) (node (lf 106115490054304) (lf 9371873840927309676616) (lf 106115490054304) (lf 106115490054304)) (node (lf 1990891) (lf 393228) (lf 1990891) (lf 1990891)) (node (lf 3506485) (lf 101166478721066) (lf 3506485) (lf 3506485))) (node (node (lf 10994520700901422022666) (lf 7822284270745919422504) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1663051) (lf 1004410478975811604) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 8707601874500905631764) (lf 15906726059) (lf 15906726059)) (node (lf 3457393) (lf 9003074055346641010738) (lf 3457393) (lf 3457393)))) (node (node (node (lf 109960357789828) (lf 927848737836482614) (lf 109960357789828) (lf 109960357789828)) (node (lf 4094107669) (lf 900819985864540214) (lf 4094107669) (lf 4094107669)) (node (lf 131955422773448) (lf 666607514862911496) (lf 131955422773448) (lf 131955422773448)) (node (lf 16577880243) (lf 1098976176351641650) (lf 16577880243) (lf 16577880243))) (node (node (lf 1261056275651919880) (lf 1080977173353726030) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 68723570860077) (lf 1144027563506122810) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827037) (lf 846758097832804364) (lf 1827037) (lf 1827037)) (node (lf 3187075) (lf 7674692301558441803812) (lf 3187075) (lf 3187075))) (node (node (lf 10847144912192706764834) (lf 900806793335734302) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 125908377215173) (lf 8855392030659290234956) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 1098981670956531724) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 855781789896425520) (lf 3547567) (lf 3547567))) (node (node (lf 59927477723179) (lf 8855364989270316662824) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551661581) (lf 1004407181514620964) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 855765297221992468) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3383707) (lf 104466221613116) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204363) (lf 89620801650718) (lf 134153170223166) (lf 1204363)) (node (lf 129754989961380) (lf 864785690750566444) (lf 129754989961380) (lf 129754989961380)) (node (lf 100949364644900102929432590) (lf 950360688390766642) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194347) (lf 103364025614356) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706443) (lf 113262784528442) (lf 13892706443) (lf 13892706443)) (node (lf 105015777091763) (lf 9371846809433940754486) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002017000365523092) (lf 91268592222216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880247) (lf 1044949473497514064) (lf 16577880247) (lf 16577880247))) (node (node (lf 14832607381) (lf 6346436652957855711262) (lf 14832607381) (lf 14832607381)) (node (lf 140200686117047) (lf 918839883542921280) (lf 140200686117047) (lf 140200686117047)) (node (lf 8389369941) (lf 846766893925957644) (lf 8389369941) (lf 8389369941)) (node (lf 3522841) (lf 97867675353126) (lf 3522841) (lf 3522841))) (node (node (lf 57727112241161) (lf 6715389554328785485864) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 1144030862041153620) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 846754799298150414) (lf 15503777959) (lf 15503777959)) (node (lf 3424599) (lf 12751192112) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221568645) (lf 927848736896958504) (lf 134156257230956) (lf 13221568645)) (node (lf 35737416605737) (lf 9371810775139363586092) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712209) (lf 12617146428) (lf 1712209) (lf 1712209)) (node (lf 62129856946225) (lf 855774099891798052) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1225023080049508360) (lf 954868685058244672) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1515577) (lf 1144014369366736950) (lf 1515577) (lf 1515577)) (node (lf 1728711) (lf 97865662087176) (lf 1728711) (lf 1728711)) (node (lf 134155989614776) (lf 765702099828031524) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 105014166282383) (lf 774706005648179230) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441187619047702584) (lf 1080969472007602240) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457315920) (lf 1071950177184858124) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162411) (lf 936842186350526506) (lf 3162411) (lf 3162411))) (node (node (lf 128104447402121) (lf 864783491727310888) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906181) (lf 14160363532) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241449) (lf 846764700808478740) (lf 15638241449) (lf 15638241449)) (node (lf 3178857) (lf 15972810800) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13356032135) (lf 94568939520044) (lf 13356032135) (lf 13356032135)) (node (lf 133052920774802) (lf 9371873825534146887724) (lf 133052920774802) (lf 133052920774802)) (node (lf 7583965261) (lf 765686706262343688) (lf 7583965261) (lf 7583965261)) (node (lf 1085498367919587536) (lf 103364830920752) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 253975) (lf 109964250021960) (lf 253975) (lf 253975)) (node (lf 34638710399019) (lf 109959484866618) (lf 34638710399019) (lf 34638710399019)) (node (lf 729161) (lf 130851011411976) (lf 729161) (lf 729161)) (node (lf 14093884496544902398014) (lf 6936777502612443775012) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1466531) (lf 1080950779504181278) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 9371900862525073948744) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1062947375842476044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506487) (lf 9002857878166480322602) (lf 3506487) (lf 3506487))) (node (node (lf 15772000427) (lf 9371810772940340330536) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 90170691575844) (lf 15772262603) (lf 15772262603)) (node (lf 16846250155) (lf 765693303735009300) (lf 16846250155) (lf 16846250155)) (node (lf 3252619) (lf 8707709980683172020280) (lf 3252619) (lf 3252619)))) (node (node (node (lf 109962438189188) (lf 1080963977066709046) (lf 109962438189188) (lf 109962438189188)) (node (lf 7852204053) (lf 100062001053750) (lf 7852204053) (lf 7852204053)) (node (lf 1745107) (lf 87970057420808) (lf 1745107) (lf 1745107)) (node (lf 8389566579) (lf 936849888300892216) (lf 8389566579) (lf 8389566579))) (node (node (lf 1261056277933621256) (lf 116559172075604) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 8389107757) (lf 1144030862041055290) (lf 8389107757) (lf 8389107757)) (node (lf 1810587) (lf 1062930883167813644) (lf 1810587) (lf 1810587)) (node (lf 3326211) (lf 103365099356196) (lf 3326211) (lf 3326211))) (node (node (lf 11342766215) (lf 7822338308443889827870) (lf 11342766215) (lf 11342766215)) (node (lf 8412670172896167502018) (lf 112158508318796) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 13153894412) (lf 15906676933) (lf 15906676933)) (node (lf 3293509) (lf 1062947375842476080) (lf 3293509) (lf 3293509))) (node (node (lf 59926672416805) (lf 1080956277062631464) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114897932) (lf 1062972118612672548) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823949) (lf 1062930883168043028) (lf 132507057823949) (lf 132507057823949)) (node (lf 3506559) (lf 8560226102284798001212) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 90119) (lf 756694358199435294) (lf 8781695117560772362300) (lf 90119)) (node (lf 59927477723173) (lf 1144006672785571880) (lf 59927477723173) (lf 59927477723173)) (node (lf 8707854109071898132676) (lf 122606955397162) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994218402152620) (lf 7010564470111323176980) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11476787339) (lf 1144021519950659638) (lf 11476787339) (lf 11476787339)) (node (lf 11363464596172407341076) (lf 7527136373262611120182) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 64327135043605) (lf 1044923083607834632) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416615636) (lf 882808891795603516) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1302683) (lf 1144030866671910996) (lf 1302683) (lf 1302683)) (node (lf 35738356244511) (lf 1144046255204073530) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056403) (lf 10737811468) (lf 2056403) (lf 2056403)) (node (lf 3244301) (lf 9003074047650059616292) (lf 3244301) (lf 3244301))) (node (node (lf 127005875298439) (lf 8855364983772758523934) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630279) (lf 8855392031758801862734) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 1099008059235991564) (lf 7449944167) (lf 7449944167)) (node (lf 3375437) (lf 1044936275599491120) (lf 3375437) (lf 3375437)))) (node (node (node (lf 872488965) (lf 107212987924510) (lf 8781695128555888640080) (lf 872488965)) (node (lf 16040583339) (lf 94564442914860) (lf 16040583339) (lf 16040583339)) (node (lf 114912858267791) (lf 1062972119552196658) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194319) (lf 8707908119275567382548) (lf 16175194319) (lf 16175194319))) (node (node (lf 927828394254614662) (lf 13087014970) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015777091735) (lf 9371864823832450269238) (lf 105015777091735) (lf 105015777091735)) (node (lf 680007) (lf 801715503818473480) (lf 680007) (lf 680007)) (node (lf 16577896633) (lf 1062977066146562152) (lf 16577896633) (lf 16577896633))) (node (node (lf 120958896783508) (lf 756691607138664478) (lf 120958896783508) (lf 120958896783508)) (node (lf 17114325175) (lf 927847082797678656) (lf 17114325175) (lf 17114325175)) (node (lf 794719) (lf 11006148620) (lf 794719) (lf 794719)) (node (lf 3490079) (lf 104464745218086) (lf 3490079) (lf 3490079))) (node (node (lf 57728185999397) (lf 7600833269868454576168) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135164195684672269221896) (lf 1144046255204073568) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282160193960349040680) (lf 8707709957593427836942) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3375457) (lf 1044949469739221040) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1006706695) (lf 1144021519011135528) (lf 1006706695) (lf 1006706695)) (node (lf 4362477609) (lf 8855337969871575646252) (lf 4362477609) (lf 4362477609)) (node (lf 53331750412361) (lf 14966882372) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695729) (lf 1098968479770247204) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10134659219) (lf 1080971125838446656) (lf 10134659219) (lf 10134659219)) (node (lf 3825655849) (lf 918839882200645690) (lf 3825655849) (lf 3825655849)) (node (lf 1826967) (lf 8560136001704948105224) (lf 1826967) (lf 1826967)) (node (lf 17114816755) (lf 9002776810074652622884) (lf 17114816755) (lf 17114816755))) (node (node (lf 8191210140077751713934) (lf 7527091324072197799966) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691421857) (lf 918844281589432392) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892581) (lf 103358119936012) (lf 1892581) (lf 1892581)) (node (lf 3211569) (lf 11408900138) (lf 3211569) (lf 3211569))) (node (node (lf 828755251310133384) (lf 92365419659304) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107132035209) (lf 134154579509260) (lf 128107132035209) (lf 128107132035209)) (node (lf 8855486620552901755048) (lf 738671705970737172) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178861) (lf 9002839868166017318962) (lf 3178861) (lf 3178861)))) (node (node (node (lf 335881) (lf 100066497347638) (lf 335881) (lf 335881)) (node (lf 4094058533) (lf 1080958476085887020) (lf 4094058533) (lf 4094058533)) (node (lf 114912858317001) (lf 1062924286097981448) (lf 114912858317001) (lf 114912858317001)) (node (lf 132506990739664) (lf 130852622024752) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 10671546503) (lf 112163273048140) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558541550665754) (lf 1080976068271767610) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007709) (lf 936826793187459084) (lf 1007709) (lf 1007709)) (node (lf 140204578824383) (lf 97867541135396) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 774711505958748292) (lf 7600923336363444011038) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926681115943860034904130) (lf 9372026963314640552008) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852630117) (lf 1098979471933243404) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 114360618450986) (lf 3350935) (lf 3350935))) (node (node (lf 33538393350187) (lf 9371846801737359360040) (lf 33538393350187) (lf 33538393350187)) (node (lf 8634004080183119200394) (lf 1826976) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68726792478797) (lf 8560054943508725055508) (lf 68726792478797) (lf 68726792478797)) (node (lf 3391869) (lf 114361557975096) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204357) (lf 89620801339422) (lf 129754989428796) (lf 1204357)) (node (lf 130303739125925) (lf 7527091331768779194412) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097464516) (lf 116010825220144) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1957999) (lf 97866467393556) (lf 1957999) (lf 1957999))) (node (node (lf 909820593553129611) (lf 107215269134394) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 34638441930803) (lf 8855301946572114755638) (lf 34638441930803) (lf 34638441930803)) (node (lf 134704738771141) (lf 738665108900970504) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800631) (lf 1098981673909780540) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579275) (lf 13087244384) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956063) (lf 7822320312737077985344) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056347) (lf 114359947362316) (lf 2056347) (lf 2056347)) (node (lf 3457297) (lf 765703199339659302) (lf 3457297) (lf 3457297))) (node (node (lf 31338833174565) (lf 9371900839435329765406) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503794375) (lf 113258019946574) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 87970460073998) (lf 16577798375) (lf 16577798375)) (node (lf 3440975) (lf 882808885621522480) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1409392645) (lf 878296496611885096) (lf 130855843250256) (lf 1409392645)) (node (lf 16040386703) (lf 7379562415175108132908) (lf 16040386703) (lf 16040386703)) (node (lf 131405532717199) (lf 14966734898) (lf 131405532717199) (lf 131405532717199)) (node (lf 17114718439) (lf 130851816718356) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288457225) (lf 13087244346) (lf 3288457225) (lf 3288457225)) (node (lf 135802505322675) (lf 927841587118587958) (lf 135802505322675) (lf 135802505322675)) (node (lf 974871) (lf 936823494652854280) (lf 974871) (lf 974871)) (node (lf 16443449529) (lf 15839002732) (lf 16443449529) (lf 16443449529))) (node (node (lf 10551960982613777399830) (lf 7084324430306089467934) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 954868680561950784) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 93461709930508) (lf 1827023) (lf 1827023)) (node (lf 3227941) (lf 129753513033766) (lf 3227941) (lf 3227941))) (node (node (lf 57727649128457) (lf 774711503206318120) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595147973) (lf 1004400582565707784) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145191) (lf 114358739402766) (lf 16175145191) (lf 16175145191)) (node (lf 3490145) (lf 13959299120) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10134560903) (lf 864785690750451747) (lf 10134560903) (lf 10134560903)) (node (lf 11216124835161333661736) (lf 918828888426643500) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6510223439) (lf 1099008065611399276) (lf 6510223439) (lf 6510223439)) (node (lf 13577312605488510795824) (lf 93469226172458) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7748434236364146507923) (lf 918844288233209928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543145) (lf 1080969471201902650) (lf 4362543145) (lf 4362543145)) (node (lf 9076798002143725928598) (lf 107761266884616) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 14020088513050675347516) (lf 846766893926055972) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 303139) (lf 819742001921966110) (lf 303139) (lf 303139)) (node (lf 106115624304824) (lf 927851480844189768) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 129749620228108) (lf 1925351) (lf 1925351)) (node (lf 3375413) (lf 97867943788586) (lf 3375413) (lf 3375413))) (node (node (lf 1044936279962468488) (lf 7379562412976084877352) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8560262138234951729288) (lf 14161133582) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 7010501419716539875348) (lf 16040960235) (lf 16040960235)) (node (lf 3162479) (lf 104465550524466) (lf 3162479) (lf 3162479)))) (node (node (node (lf 110512261111943) (lf 900827140072210486) (lf 110512261111943) (lf 110512261111943)) (node (lf 7852154917) (lf 9372026947921477763116) (lf 7852154917) (lf 7852154917)) (node (lf 1080978823360118984) (lf 6936615357632695353352) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16846332147) (lf 846774597218435122) (lf 16846332147) (lf 16846332147))) (node (node (lf 3825393673) (lf 954876383787122766) (lf 3825393673) (lf 3825393673)) (node (lf 68723839311931) (lf 113256140750906) (lf 68723839311931) (lf 68723839311931)) (node (lf 614427) (lf 81367081844748) (lf 614427) (lf 614427)) (node (lf 1148555359906676926) (lf 8707691955289546227748) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1026915284114751620) (lf 864777998195752990) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747322053) (lf 927853681746493516) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 1044938474622779404) (lf 7852564517) (lf 7852564517)) (node (lf 3473729) (lf 130853293113386) (lf 3473729) (lf 3473729))) (node (node (lf 24741897609229) (lf 918826691282436136) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 950357388916310052) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 801722100888240148) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506557) (lf 134152767569976) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204359) (lf 900827138461597726) (lf 127556100358206) (lf 1204359)) (node (lf 129753983303844) (lf 8855256905078282829868) (lf 129753983303844) (lf 129753983303844)) (node (lf 100949364644900102929465414) (lf 134154579509296) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503521126143666995278) (lf 9002839851673342902292) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 5301854223) (lf 109964249595962) (lf 5301854223) (lf 5301854223)) (node (lf 93696104730989123407855654) (lf 900819987475267638) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406084) (lf 90169080578056) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023655) (lf 1044942876427747396) (lf 2023655) (lf 2023655))) (node (node (lf 12684894357) (lf 1144046257687216240) (lf 12684894357) (lf 12684894357)) (node (lf 69823216672799) (lf 9371846814931498893376) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321741) (lf 90163174998028) (lf 6510321741) (lf 6510321741)) (node (lf 3408153) (lf 828753594659766310) (lf 3408153) (lf 3408153))) (node (node (lf 26940786663433) (lf 1080950780309930014) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503777927) (lf 1144027563506499662) (lf 15503777927) (lf 15503777927)) (node (lf 16040911047) (lf 10738581518) (lf 16040911047) (lf 16040911047)) (node (lf 3391829) (lf 1071960072789655600) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630814725) (lf 878307491728326696) (lf 130857453863016) (lf 4630814725)) (node (lf 130853293572238) (lf 864785692898099244) (lf 130853293572238) (lf 130853293572238)) (node (lf 8781650092566125297806) (lf 1098994319904112696) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 801730904363253796) (lf 1974385) (lf 1974385))) (node (node (lf 5435924489) (lf 900827140743299136) (lf 5435924489) (lf 5435924489)) (node (lf 9076626847213796245654) (lf 954863184882860086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777863) (lf 8560090965708674318344) (lf 1777863) (lf 1777863)) (node (lf 135256306548920) (lf 6789149506826970382372) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 88521357615247) (lf 7822194193255813709854) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222010417) (lf 1080969471202164800) (lf 35738222010417) (lf 35738222010417)) (node (lf 12986944728738600517712) (lf 882798990016725004) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211559) (lf 828755793683021866) (lf 3211559) (lf 3211559))) (node (node (lf 128104447402149) (lf 7527091329569755938856) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 116009482878988) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145189) (lf 738678309751390228) (lf 16175145189) (lf 16175145189)) (node (lf 3228003) (lf 1071986461069115440) (lf 3228003) (lf 3228003)))) (node (node (node (lf 11208351879) (lf 927848737165393964) (lf 11208351879) (lf 11208351879)) (node (lf 100067571941522) (lf 927836087681400876) (lf 100067571941522) (lf 100067571941522)) (node (lf 5436448841) (lf 639585914816921608) (lf 5436448841) (lf 5436448841)) (node (lf 132507192107217) (lf 11409817642) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14295408773) (lf 109962102308936) (lf 14295408773) (lf 14295408773)) (node (lf 12953526441) (lf 954873077803057210) (lf 12953526441) (lf 12953526441)) (node (lf 729173) (lf 8781695088973470040072) (lf 729173) (lf 729173)) (node (lf 14020088509751603462204) (lf 1098968476816900132) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1351843) (lf 918821190502924318) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 954873078608461896) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 828760191729549324) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 7231970447087142141994) (lf 3359031) (lf 3359031))) (node (node (lf 10994736881380184383522) (lf 864783493874843688) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 5302231115) (lf 1044957719029415956) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 9002749779680795328532) (lf 16846282987) (lf 16846282987)) (node (lf 3482023) (lf 129754318340146) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900812293645844612) (lf 954870335600754742) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7852236857) (lf 918834384642457654) (lf 7852236857) (lf 7852236857)) (node (lf 131955422757064) (lf 8707529810309797806088) (lf 131955422757064) (lf 131955422757064)) (node (lf 16846315699) (lf 11946688562) (lf 16846315699) (lf 16846315699))) (node (node (lf 1261056277933637652) (lf 113260637421646) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4362575917) (lf 116554675683386) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 882786895388639244) (lf 1810643) (lf 1810643)) (node (lf 3227907) (lf 8560136017098110894116) (lf 3227907) (lf 3227907))) (node (node (lf 10847144904496058220550) (lf 8855337962174994251806) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 117111478853765) (lf 954875279510765644) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 12616957964) (lf 15638241477) (lf 15638241477)) (node (lf 3178821) (lf 882803388063301680) (lf 3178821) (lf 3178821))) (node (node (lf 59926403964941) (lf 8855392010868080934952) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947140) (lf 950373881590972452) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873101) (lf 882786895388868628) (lf 132507057873101) (lf 132507057873101)) (node (lf 3408255) (lf 7674728343549600366652) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597579) (lf 107212987695134) (lf 114362363281476) (lf 1597579)) (node (lf 12819194023) (lf 900814488306401324) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644899552838074382) (lf 1004407182454145074) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203907735783) (lf 104463537258516) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671480967) (lf 116561319460922) (lf 10671480967) (lf 10671480967)) (node (lf 101717107957927) (lf 7822338321638029361206) (lf 101717107957927) (lf 101717107957927)) (node (lf 729171) (lf 6567806576947399835656) (lf 729171) (lf 729171)) (node (lf 17114783975) (lf 1062963872007028816) (lf 17114783975) (lf 17114783975))) (node (node (lf 103364831690900) (lf 756691602709479454) (lf 103364831690900) (lf 103364831690900)) (node (lf 12953575583) (lf 8855355995265201438784) (lf 12953575583) (lf 12953575583)) (node (lf 8389369933) (lf 882795691481792524) (lf 8389369933) (lf 8389369933)) (node (lf 3359007) (lf 8560118003799113007142) (lf 3359007) (lf 3359007))) (node (node (lf 31339370061861) (lf 774711498777133096) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535120437257) (lf 1080980467123880020) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 936826793187737614) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490135) (lf 936856480001851440) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074183301) (lf 92369916264488) (lf 11074183301) (lf 11074183301)) (node (lf 3288703017) (lf 7527172396562072010796) (lf 3288703017) (lf 3288703017)) (node (lf 44535523156041) (lf 14161510460) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856913489) (lf 882795697656070180) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1225023082331226124) (lf 954870336271843392) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 4362543159) (lf 1080963974449463350) (lf 4362543159) (lf 4362543159)) (node (lf 2023635) (lf 101164197019656) (lf 2023635) (lf 2023635)) (node (lf 2056315) (lf 6567806592340562624548) (lf 2056315) (lf 2056315))) (node (node (lf 8191075032088930599054) (lf 9371720695450234617886) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1441187619047702576) (lf 9372026958916594040896) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843877) (lf 1098971775351734284) (lf 843877) (lf 843877)) (node (lf 3195179) (lf 1044928579018031146) (lf 3195179) (lf 3195179))) (node (node (lf 101716168319113) (lf 900812289283145768) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502109321) (lf 14965669900) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175145161) (lf 855771900063236116) (lf 16175145161) (lf 16175145161)) (node (lf 3211625) (lf 16375513136) (lf 3211625) (lf 3211625)))) (node (node (node (lf 7305658333200028598407) (lf 107213927219244) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4094107699) (lf 954857685445673004) (lf 4094107699) (lf 4094107699)) (node (lf 62128917192777) (lf 74770012012552) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507124990184) (lf 104464342564912) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 450583) (lf 1144024269602144328) (lf 450583) (lf 450583)) (node (lf 33539064487979) (lf 1144024264971190330) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564368585) (lf 134149546344456) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544365527102) (lf 7010564478907416199204) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1351717) (lf 86869740568606) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 1080973869248675912) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1098976173398310924) (lf 7315726437) (lf 7315726437)) (node (lf 3522871) (lf 103365502009386) (lf 3522871) (lf 3522871))) (node (node (lf 15771984011) (lf 7527172394363048755240) (lf 15771984011) (lf 15771984011)) (node (lf 13758980235) (lf 122606553661476) (lf 13758980235) (lf 13758980235)) (node (lf 15772246187) (lf 6567806583544469602324) (lf 15772246187) (lf 15772246187)) (node (lf 3449251) (lf 9002857885863061717048) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006739467) (lf 1080971125167358006) (lf 1006739467) (lf 1006739467)) (node (lf 4093943829) (lf 1080963973643714614) (lf 4093943829) (lf 4093943829)) (node (lf 1728707) (lf 828750301493657608) (lf 1728707) (lf 1728707)) (node (lf 8389566565) (lf 1062950677867495480) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269787) (lf 116561319559252) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 131948912312378) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 1098959680723648524) (lf 1827019) (lf 1827019)) (node (lf 3350935) (lf 104464611000356) (lf 3350935) (lf 3350935))) (node (node (lf 15503532199) (lf 918821191845249054) (lf 15503532199) (lf 15503532199)) (node (lf 7822338331541218279556) (lf 1144026463994642508) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 1098992666072973324) (lf 15906676901) (lf 15906676901)) (node (lf 3342661) (lf 1098976173398310960) (lf 3342661) (lf 3342661))) (node (node (lf 33538393350157) (lf 92367299018792) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724082885) (lf 1098994318561935396) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057823917) (lf 1098959680723877908) (lf 132507057823917) (lf 132507057823917)) (node (lf 3539327) (lf 8707800054874742849596) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878294296917508126) (lf 127555966140476) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 819749694074175532) (lf 59926403915789) (lf 59926403915789)) (node (lf 990906280989769924) (lf 14161362986) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1080994218401956012) (lf 7674647256766074994708) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 13624270987) (lf 105557411708963) (lf 13624270987) (lf 13624270987)) (node (lf 11363716799950966112276) (lf 7600923349557583544374) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 102762974726248130400632900) (lf 1062937482117349384) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 936852087324147772) (lf 2023543) (lf 2023543))) (node (node (lf 1269907) (lf 131952334995552) (lf 1269907) (lf 1269907)) (node (lf 69823350956091) (lf 139646433460282) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728667) (lf 101165807632396) (lf 1728667) (lf 1728667)) (node (lf 3293453) (lf 129753378816036) (lf 3293453) (lf 3293453))) (node (node (lf 8486322021408760414342) (lf 954849988864278558) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302198343) (lf 954876379022393422) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 15838576652) (lf 7047274535) (lf 7047274535)) (node (lf 3391821) (lf 1062950674377408560) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409359877) (lf 1144003926154002462) (lf 127557308317776) (lf 1409359877)) (node (lf 16040419471) (lf 1080958476085575724) (lf 16040419471) (lf 16040419471)) (node (lf 131405666967695) (lf 1098994319501459506) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773485263) (lf 127553281785876) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1006739465) (lf 131952334995514) (lf 1006739465) (lf 1006739465)) (node (lf 135802505339063) (lf 7822347328837284118582) (lf 135802505339063) (lf 135802505339063)) (node (lf 778263) (lf 828737101985349640) (lf 778263) (lf 778263)) (node (lf 16577798329) (lf 1071984265401319528) (lf 16577798329) (lf 16577798329))) (node (node (lf 120958896832660) (lf 9371702681051725103134) (lf 120958896832660) (lf 120958896832660)) (node (lf 140200551833759) (lf 8855365002464456196160) (lf 140200551833759) (lf 140200551833759)) (node (lf 778319) (lf 765703198936973324) (lf 778319) (lf 778319)) (node (lf 3522847) (lf 107763280150566) (lf 3522847) (lf 3522847))) (node (node (lf 57727112224777) (lf 7822194198753371848744) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 139646433460320) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807456308923179341512744) (lf 103363622961166) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408225) (lf 1062963868517138480) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2617319431) (lf 819749701120606252) (lf 2617319431) (lf 2617319431)) (node (lf 62126769446953) (lf 900814491796176940) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843434569) (lf 1098994321514725456) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722499121) (lf 11007164452) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013707411) (lf 105564056027200) (lf 12013707411) (lf 12013707411)) (node (lf 4362543145) (lf 927847081589604410) (lf 4362543145) (lf 4362543145)) (node (lf 2023623) (lf 8707709954294892953608) (lf 2023623) (lf 2023623)) (node (lf 17114816747) (lf 93469494558756) (lf 17114816747) (lf 17114816747))) (node (node (lf 12953329823) (lf 7822239229252087496734) (lf 12953329823) (lf 12953329823)) (node (lf 106115691389089) (lf 8855355999663247949896) (lf 106115691389089) (lf 106115691389089)) (node (lf 1925349) (lf 107756703318028) (lf 1925349) (lf 1925349)) (node (lf 3244337) (lf 6789203553321033809962) (lf 3244337) (lf 3244337))) (node (node (lf 1044936279962468516) (lf 1080956277062320168) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8560262142083443769540) (lf 1728524) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976939) (lf 6567779561946705330196) (lf 7449976939) (lf 7449976939)) (node (lf 3244397) (lf 101167015591986) (lf 3244397) (lf 3244397)))) (node (node (node (lf 598025) (lf 107214597996598) (lf 598025) (lf 598025)) (node (lf 4094058517) (lf 94566322274348) (lf 4094058517) (lf 4094058517)) (node (lf 132505178595533) (lf 9126903816) (lf 132505178595533) (lf 132505178595533)) (node (lf 1990771) (lf 134151156957232) (lf 1990771) (lf 1990771))) (node (node (lf 12282224791) (lf 1080976073842098252) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124558541550600218) (lf 112158508154938) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761883) (lf 9529573388) (lf 761883) (lf 761883)) (node (lf 140204310388927) (lf 6936804524210208047140) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1026915284316102818) (lf 7822284265248361283614) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 97926681079912863791333380) (lf 1144024264971616328) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 12348489740) (lf 7315693637) (lf 7315693637)) (node (lf 3375425) (lf 8707908131370195288106) (lf 3375425) (lf 3375425))) (node (node (lf 26941055131661) (lf 7822338313941447966760) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 1004396186398179364) (lf 1679437) (lf 1679437)) (node (lf 68727060930661) (lf 8707628896098669903892) (lf 68727060930661) (lf 68727060930661)) (node (lf 3416479) (lf 127555697705016) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 107212987383838) (lf 130854501072956) (lf 1335429)) (node (lf 130304812884139) (lf 7600878308063751618604) (lf 130304812884139) (lf 130304812884139)) (node (lf 1062970472298815684) (lf 122607894986800) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 69826572574799) (lf 6936804515414115024916) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5167751181) (lf 109955995090979) (lf 5167751181) (lf 5167751181)) (node (lf 34638441930791) (lf 864791192335286326) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307415701) (lf 6936714436824497684488) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798647) (lf 12617777212) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805797013) (lf 139648916504672) (lf 10805797013) (lf 10805797013)) (node (lf 34638576148511) (lf 900825485033406528) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224371956932425629850) (lf 129753110380556) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490065) (lf 6567806593440074252326) (lf 3490065) (lf 3490065))) (node (node (lf 22542605918217) (lf 1080950779504492574) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 1144027563506270286) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 801728704132038670) (lf 15638257863) (lf 15638257863)) (node (lf 3457359) (lf 936852081955274800) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483134469) (lf 92369915953192) (lf 134154378182736) (lf 2483134469)) (node (lf 16040583311) (lf 7527136367765052981292) (lf 16040583311) (lf 16040583311)) (node (lf 131405532684431) (lf 1004407182856798264) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 134150351650836) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435940873) (lf 139648916504634) (lf 5435940873) (lf 5435940873)) (node (lf 7010591510958326464662) (lf 9371873831031705026614) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038938879508502) (lf 1044909887320358920) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 15638143161) (lf 15973220462) (lf 15638143161) (lf 15638143161))) (node (node (lf 10551960982613777399822) (lf 7379472335485979164702) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356260921) (lf 8855392024062220468288) (lf 35738356260921) (lf 35738356260921)) (node (lf 2089183) (lf 801734195516096524) (lf 2089183) (lf 2089183)) (node (lf 3309861) (lf 130853024677926) (lf 3309861) (lf 3309861))) (node (node (lf 57728185999369) (lf 9371720700947792756776) (lf 57728185999369) (lf 57728185999369)) (node (lf 110514274869385) (lf 14966390792) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404873) (lf 127552879132686) (lf 132506789404873) (lf 132506789404873)) (node (lf 3514795) (lf 1062977062656868400) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 864785697394393132) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 918828890305691692) (lf 1466419) (lf 1466419)) (node (lf 7583965263) (lf 15839518828) (lf 7583965263) (lf 7583965263)) (node (lf 13577312605488242360368) (lf 846770199171924010) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1220629) (lf 927851485340483656) (lf 1220629) (lf 1220629)) (node (lf 106115288719529) (lf 105561438289978) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777753) (lf 9002947931467330224136) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675216444) (lf 936838887815643172) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 319523) (lf 9371765731446508404766) (lf 319523) (lf 319523)) (node (lf 106115624304800) (lf 8855365006862502707272) (lf 106115624304800) (lf 106115624304800)) (node (lf 1990887) (lf 130849266073612) (lf 1990887) (lf 1990887)) (node (lf 3391797) (lf 8707691958588081111082) (lf 3391797) (lf 3391797))) (node (node (lf 1044936279962452104) (lf 7527136365566029725736) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8560262142083443769480) (lf 116008409235476) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846266603) (lf 7674584206371291693076) (lf 16846266603) (lf 16846266603)) (node (lf 3342703) (lf 114361155321906) (lf 3342703) (lf 3342703)))) (node (node (node (lf 110512261111941) (lf 918841538581725238) (lf 110512261111941) (lf 110512261111941)) (node (lf 7852154901) (lf 1144008871808827436) (lf 7852154901) (lf 7852154901)) (node (lf 114912791199944) (lf 78074452492296) (lf 114912791199944) (lf 114912791199944)) (node (lf 16443662515) (lf 855781796473192498) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825377289) (lf 113262784675918) (lf 3825377289) (lf 3825377289)) (node (lf 4094124077) (lf 1080977167783411770) (lf 4094124077) (lf 4094124077)) (node (lf 1007643) (lf 801722100888010764) (lf 1007643) (lf 1007643)) (node (lf 1148553160883421374) (lf 9002839860469435924516) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1368103) (lf 9371810767442782191646) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 9371873843126332932172) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 1062952873400696844) (lf 6778560549) (lf 6778560549)) (node (lf 3506497) (lf 134151828045866) (lf 3506497) (lf 3506497))) (node (node (lf 59926403964965) (lf 9371864816135868874792) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162573) (lf 1004400584444756004) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792429645) (lf 828743699055116308) (lf 68726792429645) (lf 68726792429645)) (node (lf 3539325) (lf 7231979464182001549372) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335431) (lf 927848736225869854) (lf 129755123646526) (lf 1335431)) (node (lf 129754989961386) (lf 819749698503360556) (lf 129754989961386) (lf 129754989961386)) (node (lf 100948774286038799349235726) (lf 1728560) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735787) (lf 101165002326036) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671480971) (lf 112163272884282) (lf 10671480971) (lf 10671480971)) (node (lf 93696104730989123407855638) (lf 8855337975369133785142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8117540287063797563540) (lf 747672308155727880) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023607) (lf 1062957274937262148) (lf 2023607) (lf 2023607))) (node (node (lf 14832378005) (lf 139648916504700) (lf 14832378005) (lf 14832378005)) (node (lf 12953575607) (lf 7600977398250670227520) (lf 12953575607) (lf 12953575607)) (node (lf 8389402717) (lf 801730896981164044) (lf 8389402717) (lf 8389402717)) (node (lf 3424537) (lf 1044926379994775590) (lf 3424537) (lf 3424537))) (node (node (lf 57727649128487) (lf 9372026940224896368670) (lf 57727649128487) (lf 57727649128487)) (node (lf 8486430125394151096454) (lf 1080980466318442580) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 90169483231246) (lf 16040911015) (lf 16040911015)) (node (lf 3424597) (lf 1098981670956531760) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000343173) (lf 900827139132686376) (lf 134155988795496) (lf 10000343173)) (node (lf 130854635782286) (lf 8855301941074556616748) (lf 130854635782286) (lf 130854635782286)) (node (lf 8781650092566125265038) (lf 14966784056) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946281) (lf 828752502127525924) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5436219405) (lf 918841539252813888) (lf 5436219405) (lf 5436219405)) (node (lf 9076653869361651826838) (lf 1080963973644025910) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023641) (lf 8707664918298619166728) (lf 2023641) (lf 2023641)) (node (lf 1108019664322756792) (lf 8560036937906308562980) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 88521357582479) (lf 774706003769131038) (lf 88521357582479) (lf 88521357582479)) (node (lf 11806208975238779568176) (lf 105561438552128) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585320401457348696) (lf 1044928579017981964) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227943) (lf 846770192460939306) (lf 3227943) (lf 3227943))) (node (node (lf 101716168335497) (lf 819747497601056808) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035269) (lf 122606552645644) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388457) (lf 801728704534691860) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309923) (lf 1099008059235991600) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13355835527) (lf 954857689941966892) (lf 13355835527) (lf 13355835527)) (node (lf 133053122240674) (lf 8855364991469339918380) (lf 133053122240674) (lf 133053122240674)) (node (lf 62128917192781) (lf 666607512983797768) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074449) (lf 97867272699952) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 116558232961156) (lf 109964249792584) (lf 116558232961156) (lf 116558232961156)) (node (lf 105565532897448) (lf 109957605818426) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510288969) (lf 127552476479496) (lf 6510288969) (lf 6510288969)) (node (lf 2089087) (lf 11006246948) (lf 2089087) (lf 2089087))) (node (node (lf 1368227) (lf 954849988058759198) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 8855392028460266979400) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 882803388063301644) (lf 1990851) (lf 1990851)) (node (lf 3408183) (lf 8560136020396645777450) (lf 3408183) (lf 3408183))) (node (node (lf 10994736873683535806474) (lf 8855301938875533361192) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 99740291179273090748661770) (lf 1062965520469164052) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 90169885884436) (lf 16040943819) (lf 16040943819)) (node (lf 3506545) (lf 130853829984306) (lf 3506545) (lf 3506545)))) (node (node (node (lf 900812293645844612) (lf 100066497658934) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3825508373) (lf 927841584031416374) (lf 3825508373) (lf 3825508373)) (node (lf 696403) (lf 81372987424776) (lf 696403) (lf 696403)) (node (lf 9224480056519836713138) (lf 846777895753318456) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573028832359645192) (lf 113262784905294) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 8389140541) (lf 1080980466318344250) (lf 8389140541) (lf 8389140541)) (node (lf 1810635) (lf 936830091722391564) (lf 1810635) (lf 1810635)) (node (lf 3252619) (lf 8707709969688055742500) (lf 3252619) (lf 3252619))) (node (node (lf 88859811120682653817520134) (lf 900806795214782494) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377247941) (lf 9371900864724097204300) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 12751192076) (lf 15638241445) (lf 15638241445)) (node (lf 3195205) (lf 936846584397054000) (lf 3195205) (lf 3195205))) (node (node (lf 33538393350181) (lf 954855488301465640) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344237589254090412032012) (lf 1004417077119418404) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057873069) (lf 936830091722620948) (lf 132507057873069) (lf 132507057873069)) (node (lf 3441023) (lf 8560172059089269456956) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597587) (lf 1080953531370700830) (lf 127556503011396) (lf 1597587)) (node (lf 11476983951) (lf 918828887084318764) (lf 11476983951) (lf 11476983951)) (node (lf 114912858300615) (lf 950367285460631602) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194343) (lf 8707745989688981749780) (lf 16175194343) (lf 16175194343))) (node (node (lf 113810124955783) (lf 6442926115) (lf 113810124955783) (lf 113810124955783)) (node (lf 101717107957911) (lf 918834385984782390) (lf 101717107957911) (lf 101717107957911)) (node (lf 729159) (lf 6936741458422261956616) (lf 729159) (lf 729159)) (node (lf 17114783927) (lf 1071971071261786192) (lf 17114783927) (lf 17114783927))) (node (node (lf 120957017735316) (lf 7084306415907579953182) (lf 120957017735316) (lf 120957017735316)) (node (lf 17114341567) (lf 918839885421969472) (lf 17114341567) (lf 17114341567)) (node (lf 14832804045) (lf 936838887815544844) (lf 14832804045) (lf 14832804045)) (node (lf 3408159) (lf 101166210285606) (lf 3408159) (lf 3408159))) (node (node (lf 26940786647049) (lf 7084324435803647606824) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259970569) (lf 9372026969911710318676) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 9529851918) (lf 1908841) (lf 1908841)) (node (lf 3359067) (lf 1044942872669356080) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221666949) (lf 107213658783784) (lf 13221666949) (lf 13221666949)) (node (lf 4362477613) (lf 7600959372857044434988) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412365) (lf 14161526846) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913457) (lf 936838893184614436) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1225023082331226120) (lf 105564055797824) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 466999) (lf 9372026953419035902006) (lf 466999) (lf 466999)) (node (lf 1728663) (lf 7010609499510527197192) (lf 1728663) (lf 1728663)) (node (lf 8523849851) (lf 6789167521225479897124) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140627843104918) (lf 819741997492781086) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1441187619047669808) (lf 1144019866925105216) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876645) (lf 11408850956) (lf 876645) (lf 876645)) (node (lf 3244331) (lf 1062942977795948586) (lf 3244331) (lf 3244331))) (node (node (lf 128105521160357) (lf 918826688061063208) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595131529) (lf 116010422517772) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145129) (lf 1098966279941685268) (lf 16175145129) (lf 16175145129)) (node (lf 3228009) (lf 6936804531906789441586) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1122313) (lf 94568939749420) (lf 1122313) (lf 1122313)) (node (lf 3825623077) (lf 8855392013067104190508) (lf 3825623077) (lf 3825623077)) (node (lf 6510223433) (lf 801715503818178568) (lf 6510223433) (lf 6510223433)) (node (lf 1085498367919587536) (lf 114359947362352) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3691241495) (lf 927853686511222860) (lf 3691241495) (lf 3691241495)) (node (lf 34638576115755) (lf 927853678659469370) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777877) (lf 87970459795468) (lf 1777877) (lf 1777877)) (node (lf 14093884494345342271550) (lf 7674647265562168016932) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88255274378863047984037892) (lf 1144001175226892318) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 109959485063240) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 11945787404) (lf 7852597349) (lf 7852597349)) (node (lf 3359035) (lf 104465013653546) (lf 3359035) (lf 3359035))) (node (node (lf 1053936882281627786) (lf 900812290893873192) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772278987) (lf 116012436684880) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 6789167512429386874900) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3187075) (lf 103366441533496) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2885787659) (lf 100066497888310) (lf 2885787659) (lf 2885787659)) (node (lf 7852236837) (lf 100063880101942) (lf 7852236837) (lf 7852236837)) (node (lf 1990867) (lf 855771899257929736) (lf 1990867) (lf 1990867)) (node (lf 8389566549) (lf 1098979474886524984) (lf 8389566549) (lf 8389566549))) (node (node (lf 2080595987) (lf 1080980471888609364) (lf 2080595987) (lf 2080595987)) (node (lf 12886450348) (lf 8322285626) (lf 12886450348) (lf 12886450348)) (node (lf 2056415) (lf 9932275724) (lf 2056415) (lf 2056415)) (node (lf 3547567) (lf 107763145932836) (lf 3547567) (lf 3547567))) (node (node (lf 100616656707719) (lf 8855355976573503766558) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412634141899923931268) (lf 9372026965513663807564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 13959299084) (lf 16443547845) (lf 16443547845)) (node (lf 3424585) (lf 11945787440) (lf 3424585) (lf 3424585))) (node (node (lf 59927477755949) (lf 1144006672785342504) (lf 59927477755949) (lf 59927477755949)) (node (lf 130306155323595) (lf 1099000915631702052) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057627309) (lf 9932505108) (lf 132507057627309) (lf 132507057627309)) (node (lf 107212987195422) (lf 8781587031169715273788) (lf 107212987195422) (lf 107212987195422)))))) (node (node (node (node (node (lf 1106053) (lf 819744752982736926) (lf 8781713131959281877052) (lf 1106053)) (node (lf 59927477723149) (lf 7084369473998944649260) (lf 59927477723149) (lf 59927477723149)) (node (lf 1062963875027697860) (lf 14966669354) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1067481769849749676) (lf 8707664924895688933396) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11476885643) (lf 105564055535674) (lf 11476885643) (lf 11476885643)) (node (lf 11363716799950965997588) (lf 7822284278442500816950) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 102762089264516544363790356) (lf 10738532360) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523800691) (lf 1044938478381236284) (lf 8523800691) (lf 8523800691))) (node (node (lf 1269899) (lf 131954482479200) (lf 1269899) (lf 1269899)) (node (lf 35738356211743) (lf 7527172407557188288576) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056395) (lf 103364830920716) (lf 2056395) (lf 2056395)) (node (lf 3326221) (lf 130852890460196) (lf 3326221) (lf 3326221))) (node (node (lf 1384489) (lf 8855392005370522796062) (lf 1384489) (lf 1384489)) (node (lf 6912811079) (lf 9371900865823608832078) (lf 6912811079) (lf 6912811079)) (node (lf 7449927719) (lf 15972810764) (lf 7449927719) (lf 7449927719)) (node (lf 3490125) (lf 1098979471933243440) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483101701) (lf 1144021518340046878) (lf 8781713142954398154832) (lf 2483101701)) (node (lf 12819161231) (lf 94566321963052) (lf 12819161231) (lf 12819161231)) (node (lf 131405532717255) (lf 1099000916571226162) (lf 131405532717255) (lf 131405532717255)) (node (lf 17114718443) (lf 9003074038853966594068) (lf 17114718443) (lf 17114718443))) (node (node (lf 3288457229) (lf 131954482479162) (lf 3288457229) (lf 3288457229)) (node (lf 101717107859607) (lf 927841585239539766) (lf 101717107859607) (lf 101717107859607)) (node (lf 974919) (lf 846751500763267080) (lf 974919) (lf 974919)) (node (lf 16443580633) (lf 15570567272) (lf 16443580633) (lf 16443580633))) (node (node (lf 1302559) (lf 6715389548831227346974) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 927847084676726848) (lf 17114325151) (lf 17114325151)) (node (lf 1040479) (lf 1062940778772611084) (lf 1040479) (lf 1040479)) (node (lf 3178789) (lf 114360350015526) (lf 3178789) (lf 3178789))) (node (node (lf 31339370061833) (lf 774711501327269928) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135754527527676485861384) (lf 1144046255204171888) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282160193960348811304) (lf 104463134605326) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3440993) (lf 1071971067906097200) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2617368583) (lf 94568939208748) (lf 2617368583) (lf 2617368583)) (node (lf 7583703081) (lf 9371846803936382615596) (lf 7583703081) (lf 7583703081)) (node (lf 5436465225) (lf 14966980688) (lf 5436465225) (lf 5436465225)) (node (lf 62129454063665) (lf 936839992696242214) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 107215269625920) (lf 12013723795) (lf 12013723795)) (node (lf 532537) (lf 954868679756480570) (lf 532537) (lf 532537)) (node (lf 1630359) (lf 103363220307976) (lf 1630359) (lf 1630359)) (node (lf 139654823035114) (lf 801730896981262372) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 12886220958) (lf 819742000042917918) (lf 12886220958) (lf 12886220958)) (node (lf 106115557171361) (lf 9371864833728054919240) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990885) (lf 114354578391052) (lf 1990885) (lf 1990885)) (node (lf 3326257) (lf 8707664936990316838954) (lf 3326257) (lf 3326257))) (node (node (lf 1044928033423917192) (lf 92367298707496) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7969930299079227113608) (lf 1826828) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742763) (lf 6789140490831622602772) (lf 7315742763) (lf 7315742763)) (node (lf 3309933) (lf 9002857882564526833714) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4899282953) (lf 864791194952532022) (lf 4899282953) (lf 4899282953)) (node (lf 7852236851) (lf 1144008871808598060) (lf 7852236851) (lf 7852236851)) (node (lf 132505178595529) (lf 720654014831771656) (lf 132505178595529) (lf 132505178595529)) (node (lf 111830139851395719213236274) (lf 1310768) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12282159239) (lf 112163273277516) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 1144026463994478650) (lf 1548349) (lf 1548349)) (node (lf 680011) (lf 738671705165299724) (lf 680011) (lf 680011)) (node (lf 1148555360443678942) (lf 7674674287159932289060) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8412490009117514285188) (lf 864777996316704798) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 927853679867445324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 882808885621522444) (lf 7315693605) (lf 7315693605)) (node (lf 3408193) (lf 9003074050948594499626) (lf 3408193) (lf 3408193))) (node (node (lf 59926672416811) (lf 918826689403387944) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535388921925) (lf 116009482977316) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930637) (lf 9002776801278559600660) (lf 68727060930637) (lf 68727060930637)) (node (lf 3441021) (lf 9003074058645175894072) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597573) (lf 864780749256523806) (lf 134153036005436) (lf 1597573)) (node (lf 130304812884133) (lf 7822239236948668891180) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 116012436029488) (lf 1695823) (lf 1695823)) (node (lf 69826438324303) (lf 7674674278363839266836) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9887797121270128132100) (lf 109962102112314) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34638307680295) (lf 9371810780636921724982) (lf 34638307680295) (lf 34638307680295)) (node (lf 134705007206549) (lf 7231862342004387381256) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023667) (lf 936853186835775550) (lf 2023667) (lf 2023667))) (node (node (lf 12684894363) (lf 139651063988320) (lf 12684894363) (lf 12684894363)) (node (lf 69823216705591) (lf 8855337980866691924032) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810525) (lf 1310732) (lf 1810525) (lf 1810525)) (node (lf 3522833) (lf 8707628905994274553894) (lf 3522833) (lf 3522833))) (node (node (lf 57727112241189) (lf 86869740879902) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503843527) (lf 1080977168588996686) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 846764700405825550) (lf 15638257831) (lf 15638257831)) (node (lf 3539279) (lf 1044938474622779440) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4630618117) (lf 107213658472488) (lf 8781713156148537688168) (lf 4630618117)) (node (lf 104465014505614) (lf 7600923344060025405484) (lf 104465014505614) (lf 104465014505614)) (node (lf 8781650092566125297862) (lf 1062965522885083192) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718415) (lf 765702107344224292) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436219407) (lf 139651063988282) (lf 5436219407) (lf 5436219407)) (node (lf 9076653869361651925158) (lf 954863183003811894) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777875) (lf 9127198728) (lf 1777875) (lf 1777875)) (node (lf 135256306680024) (lf 16375873652) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 10551960982613777367054) (lf 7527046288075924013086) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356260913) (lf 954868682440998976) (lf 35738356260913) (lf 35738356260913)) (node (lf 1826975) (lf 828755793682972684) (lf 1826975) (lf 1826975)) (node (lf 3326245) (lf 134151559610406) (lf 3326245) (lf 3326245))) (node (node (lf 101716168335525) (lf 819747495050919976) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035271) (lf 116008409006092) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 129751902421006) (lf 15638257865) (lf 15638257865)) (node (lf 3539297) (lf 1071984262045827120) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355786375) (lf 864785690951942188) (lf 13355786375) (lf 13355786375)) (node (lf 3959873587) (lf 9371864818334892130348) (lf 3959873587) (lf 3959873587)) (node (lf 53331750395977) (lf 16376291444) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312604388730732592) (lf 936842191719497770) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 696341) (lf 927851487487967304) (lf 696341) (lf 696341)) (node (lf 12953526455) (lf 1144019866924613690) (lf 12953526455) (lf 12953526455)) (node (lf 6510288981) (lf 114358336749576) (lf 6510288981) (lf 6510288981)) (node (lf 14020088513050138345532) (lf 1044925280483147812) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 352291) (lf 864777994169171998) (lf 352291) (lf 352291)) (node (lf 106115624272032) (lf 927851482723237960) (lf 106115624272032) (lf 106115624272032)) (node (lf 1892547) (lf 134148203610124) (lf 1892547) (lf 1892547)) (node (lf 3424565) (lf 9002839863767970807850) (lf 3424565) (lf 3424565))) (node (node (lf 1400875) (lf 7600923341861002149928) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 950367283447365652) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726091) (lf 8560027921910960783380) (lf 15906726091) (lf 15906726091)) (node (lf 3375473) (lf 127555295051826) (lf 3375473) (lf 3375473)))) (node (node (node (lf 92368171745412) (lf 927841589735833654) (lf 92368171745412) (lf 92368171745412)) (node (lf 4094107685) (lf 864791188308705334) (lf 4094107685) (lf 4094107685)) (node (lf 131955422773452) (lf 6272559592575707807752) (lf 131955422773452) (lf 131955422773452)) (node (lf 16846348531) (lf 936846589766008882) (lf 16846348531) (lf 16846348531))) (node (node (lf 1261038683465875464) (lf 1080977171206242382) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8389107771) (lf 113258019799098) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608356753915930) (lf 828743699054886924) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9408965512754617893054) (lf 101166076067876) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10846928731713944436742) (lf 7600959365160463040542) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 112713432342661) (lf 954875277631717452) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 1071960072789655564) (lf 15906709733) (lf 15906709733)) (node (lf 3522881) (lf 828760191729549360) (lf 3522881) (lf 3522881))) (node (node (lf 33538124898317) (lf 927833888658145320) (lf 33538124898317) (lf 33538124898317)) (node (lf 59929625468997) (lf 950360687451242532) (lf 59929625468997) (lf 59929625468997)) (node (lf 68726792233005) (lf 846758097833033748) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359103) (lf 8707718990081450033212) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597575) (lf 954870333990141982) (lf 130854635290686) (lf 1597575)) (node (lf 1062952877763674276) (lf 9371765739143089799212) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929465358) (lf 1826864) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192090831) (lf 8560136008302017871892) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 113810124955787) (lf 113260637044794) (lf 113810124955787) (lf 113810124955787)) (node (lf 93696104730989123407757334) (lf 900819989354315830) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406036) (lf 8560036922513145774088) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783987) (lf 13154648132) (lf 17114783987) (lf 17114783987))) (node (node (lf 14832607393) (lf 139651063988348) (lf 14832607393) (lf 14832607393)) (node (lf 106115691372703) (lf 7822338327135587500096) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 828752495148040204) (lf 6241820749) (lf 6241820749)) (node (lf 3490073) (lf 11140464678) (lf 3490073) (lf 3490073))) (node (node (lf 57728185999399) (lf 1144001175227432990) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 116556554829908) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 93468018163726) (lf 16577781927) (lf 16577781927)) (node (lf 3490133) (lf 12616958000) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074084997) (lf 918841537642201128) (lf 130857722298476) (lf 11074084997)) (node (lf 130854635749518) (lf 864785694777147436) (lf 130854635749518) (lf 130854635749518)) (node (lf 8781650092016033906830) (lf 950373883201585212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946257) (lf 846766900637040676) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5436219401) (lf 927848738507571264) (lf 5436219401) (lf 5436219401)) (node (lf 9076653868811560468630) (lf 100063880413238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777815) (lf 8781451894593591590920) (lf 1777815) (lf 1777815)) (node (lf 135255501242552) (lf 91270471270436) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 105014166282391) (lf 8855211861385427648542) (lf 105014166282391) (lf 105014166282391)) (node (lf 11806208975238779568176) (lf 1144019866924875840) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1585320401457348688) (lf 1062942977795899404) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326247) (lf 882798990016774186) (lf 3326247) (lf 3326247))) (node (node (lf 128105521160359) (lf 819747499480105000) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455598217) (lf 122606955347980) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241481) (lf 828750302298963988) (lf 15638241481) (lf 15638241481)) (node (lf 3342691) (lf 15838576688) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11208417415) (lf 954870334929666092) (lf 11208417415) (lf 11208417415)) (node (lf 1089971177395601554) (lf 927836089560449068) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510223437) (lf 87970057125896) (lf 6510223437) (lf 6510223437)) (node (lf 132507057856721) (lf 101165807632432) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237015) (lf 1080973874818842696) (lf 1237015) (lf 1237015)) (node (lf 34638710399027) (lf 1080973869248479290) (lf 34638710399027) (lf 34638710399027)) (node (lf 794713) (lf 129751499767816) (lf 794713) (lf 794713)) (node (lf 14093884496544902529118) (lf 6789203550022498926628) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1400995) (lf 86867861520414) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 954873080487510088) (lf 614467) (lf 614467)) (node (lf 1597603) (lf 1044932977064558604) (lf 1597603) (lf 1597603)) (node (lf 3424567) (lf 8707709972986590625834) (lf 3424567) (lf 3424567))) (node (node (lf 11611234443) (lf 864783495753891880) (lf 11611234443) (lf 11611234443)) (node (lf 13893214411) (lf 14966489108) (lf 13893214411) (lf 13893214411)) (node (lf 16040943787) (lf 91269397528596) (lf 16040943787) (lf 16040943787)) (node (lf 3424627) (lf 134152364916786) (lf 3424627) (lf 3424627)))) (node (node (node (lf 109962438189190) (lf 107214598307894) (lf 109962438189190) (lf 109962438189190)) (node (lf 7852204069) (lf 954863182198292534) (lf 7852204069) (lf 7852204069)) (node (lf 942163) (lf 738678308946083848) (lf 942163) (lf 942163)) (node (lf 2007157) (lf 855785095008075832) (lf 2007157) (lf 2007157))) (node (node (lf 1261056277933637640) (lf 1144027568137027662) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 68723839311917) (lf 116556554731578) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056413) (lf 1044916484389896204) (lf 2056413) (lf 2056413)) (node (lf 3293443) (lf 9002857874867945439268) (lf 3293443) (lf 3293443))) (node (node (lf 12282306727) (lf 9371846796239801221150) (lf 12282306727) (lf 12282306727)) (node (lf 117111747289221) (lf 1080976068271931468) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 1062957271447273484) (lf 16443613413) (lf 16443613413)) (node (lf 3227973) (lf 1044932977064558640) (lf 3227973) (lf 3227973))) (node (node (lf 26941055082509) (lf 9371900844932887904296) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 1062965521542905892) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 1044916484390125588) (lf 130307900154029) (lf 130307900154029)) (node (lf 3473791) (lf 107764756545596) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 7158066364012550996100) (lf 1080971123556745246) (lf 129755526299716) (lf 7158066364012550996100)) (node (lf 16040419495) (lf 927836086473277484) (lf 16040419495) (lf 16040419495)) (node (lf 131405666967755) (lf 950373882530496562) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735759) (lf 9002893894868871446548) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13892706439) (lf 10939531322) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669491) (lf 8855355989767643299894) (lf 135802102669491) (lf 135802102669491)) (node (lf 974937) (lf 8707628889501600137224) (lf 974937) (lf 974937)) (node (lf 16577781943) (lf 1098992669026058320) (lf 16577781943) (lf 16577781943))) (node (node (lf 990895282853200020) (lf 7822176178857304195102) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 140200686117023) (lf 9371864829330008408128) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810645) (lf 1062939679260966924) (lf 1810645) (lf 1810645)) (node (lf 3440927) (lf 8707709970787567370278) (lf 3440927) (lf 3440927))) (node (node (lf 57727649128485) (lf 7379472340983537303592) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874249) (lf 1144030862041382996) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 97866064740366) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391835) (lf 1062957271447273520) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221798021) (lf 1080971124227833896) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446957) (lf 7822320301741961707564) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434573) (lf 14966833214) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856716849) (lf 1044925284241702948) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1225023082331209736) (lf 107215269396544) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 35737953558569) (lf 1144014369366966326) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827015) (lf 7231970428395444469768) (lf 1827015) (lf 1827015)) (node (lf 8389615675) (lf 6936741473815424745508) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140627843104910) (lf 7084369466302363254814) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1441187618913452080) (lf 7600977402648716738632) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 876647) (lf 97859890708492) (lf 876647) (lf 876647)) (node (lf 3326251) (lf 1071950177184907306) (lf 3326251) (lf 3326251))) (node (node (lf 128104447385737) (lf 927833887450021928) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668971721) (lf 116010825220108) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789159081) (lf 10738630676) (lf 132506789159081) (lf 132506789159081)) (node (lf 3309929) (lf 7674674294856513683506) (lf 3309929) (lf 3309929)))) (node (node (node (lf 73735) (lf 107213927448620) (lf 73735) (lf 73735)) (node (lf 3825623061) (lf 954857687324721196) (lf 3825623061) (lf 3825623061)) (node (lf 7583965257) (lf 846751500762972168) (lf 7583965257) (lf 7583965257)) (node (lf 132507124990160) (lf 127554087092272) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10671546515) (lf 954875282128011340) (lf 10671546515) (lf 10671546515)) (node (lf 94902964506261946789871642) (lf 954875276826345530) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1777865) (lf 78068546912268) (lf 1777865) (lf 1777865)) (node (lf 115457101795695841518534718) (lf 8707664933691781955620) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 95119098552453) (lf 7379562407478526738462) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 1144024264971386952) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 846777889042399244) (lf 7047258181) (lf 7047258181)) (node (lf 3391803) (lf 8707746001783609655338) (lf 3391803) (lf 3391803))) (node (node (lf 1417261) (lf 8855337967672552390696) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 122609506451536) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 6936741465019331723284) (lf 1941613) (lf 1941613)) (node (lf 3219847) (lf 104465953177656) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033271307) (lf 107214598537270) (lf 5033271307) (lf 5033271307)) (node (lf 7852236821) (lf 1144014369366425654) (lf 7852236821) (lf 7852236821)) (node (lf 1728659) (lf 882793497022201864) (lf 1728659) (lf 1728659)) (node (lf 16443662549) (lf 12349341752) (lf 16443662549) (lf 16443662549))) (node (node (lf 2080595979) (lf 116561319788628) (lf 2080595979) (lf 2080595979)) (node (lf 1564735) (lf 139646433230906) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 90170691190796) (lf 1826971) (lf 1826971)) (node (lf 3178765) (lf 114360215797796) (lf 3178765) (lf 3178765))) (node (node (lf 12282290311) (lf 918821193724297246) (lf 12282290311) (lf 12282290311)) (node (lf 8412670170696942895236) (lf 1144026463994871884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 1062977062656868364) (lf 16443547813) (lf 16443547813)) (node (lf 3539273) (lf 846777889042399280) (lf 3539273) (lf 3539273))) (node (node (lf 59926672416781) (lf 1080956277868068904) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323589) (lf 14161313828) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 6789203541226405904404) (lf 130307497500845) (lf 130307497500845)) (node (lf 107214597963811) (lf 114361826410556) (lf 107214597963811) (lf 107214597963811)))))))
set_option maxRecDepth 524288 in
private def p33983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x268a8acc0e322af0e34265515589be01e64cf8065195e01de03b800700f1454e26e84df134a269c4cf85230a22454622e8530a29b14b48a683270dd9438e348852d01b2266c4d582eb0606440438d87f10eca0cec8a686ed0646438c4cc50e98b6643a28a7c2c1067942be2c4856f215d453612486211351452e2508534a2930ae435b5147849e3f228a2c67f0d02450e313862b0ab11ae64d386b90a2a26aa35cc4d70a4614d43d287e50fc61ae44d5510788ea441a35cc6770d72267489f899aa22f188437346b9a22e26b4348852d105220ac4cd86b90dda1b9c17f831f063219ac48c8999135614a408090410e361fc44d387a30a2a135c81f8533135210e4330857121d11ae635c9143028a24628a1d117135a266c29489a701b244f438d87f10f4640fc4d4861f134626ac22585150a6144f608085290252024c31789a28f27144423a80d909ae14a43c951138d6e15c434146b98d720bfc889913d069a26728a0ce750662396289fc6bf05d61b3235cc9ab222e26b489e899d2226266c41482ef1d020c644cc824f0d7239aa89ed11313560bd4746513b8c2a186c2ac50f985ea43e288bd117135544e615e8294a267149c89951378fe21e8a875c52721d50c5e297831701ca04f289ac2ef0d9944ce29a87a30fe243ae38d87ef21d543ce29390f2a22f266c17786c10a4e19dc88b89a6a1df134c23a90ee8eb71dc43ad5131a08a44be19c912d8f5644ae3d6876ca2530bd486b512789be16ec35b51258d7a411488c91238f4644863f887eea23f16ec331511d8a4e1a2c18486d8a23703dc13880f0a233149c34583130db1445e28a86cd0fc61f943d29110a227444c4d3511589ca1b32889c4d71356145429182e70cee14d43d287e50fc61b3435f899aa223135c29a510f8db244363f787f10eca0ce2879c51521ae43cc3f1849f0fca1e9429a510b82021afc29480dd049e0c34171875f0fca1c74095510986560bf2883c0cf0911441682c86cca2071f943f150f589a611d428890f4a20314a4181810102551e4e24487930fca1c7438987a5025203c40568532a1eb033c87a50fd934e133c35f851908ea033c87e50ff849e0a1287ec48921f71e5c3d687eb0d9943e6366905920891e563ed8794a1ef11d426790f58912417482250f38a4e1af486b86d921e31f8c3f287f2a1df122407990ed8f261f9438950eb825612ac36c5059a0b21f8a874c6910a5a16ac2ac86c50c2a1b9a873c0930179439623c868120c21562871c2bb067143863d68722a1bf017405e50dd8672436e38d90d98fe21d9286bc6bd0d99435626e86b282bb00cc0ae50d389b6147c24a50d18a3a0dac24a45978b32165c26550cf8d3a1ba202cc1550b32016238bc7ad0e2d43362bb8606a197021c28650c98aa2180a83ec15920f9020604081d4a18f1a54862c4df0b821ad2861c0d52183147c09047798f421de285fc7310e4d42f60ac854704ad42ee1c6801ea17301f404750b786aa120c1b350b58c661802859c4db099542c61dc85c2a15f19442e1405980b20612832c03d20c91ae633682548d631ac425a86b88f7b1f643de50ad8b96180a855c39707ca423a380c7df0e0141ce39e86f520e542a62bd8602a14f160c81dc63d0b4515a61aa856909060da238cc15320751bf607b86fd0e311d263a487d90e7905a60a9857502d142962bd90a382a605a2850c05509950e061ac8380a0f3016426546f18b8e053c37847c98afe05960a981648de301f41f886f08e73054c83c460982a61822378c5f10f861bc439c81d48df71bec3e447318fba1cc284ac153007e16040b44735a12a1cc237ac6f50e691ede2a086fb0f6d10b61ad8055085a164c1ca509f8c0242762e685cf0a19426e08c850ca1331cc43ee8740a12f039c15a50958de21ee42d150938e661cee3ef873a82d7054c0b55091a1121bfa847c359007e16041be508d86b200fc2c0837e82e305340b8508b82a615d40b250898fba1ce2206c4b70569101e20684f5080d421e82f81228e0b1e84382508589b6420e28f84968eef1c0c3ec8776a10301f40f9808e82c7054c0b147c58f8a1cae3ec872aa0ff176c04481dca0fb031483dc66d04b141e62bf866d04b2002c0b550778dfe023a3d9c6f50f66150283ac7390fba1f0a304c25304aa002c2a3816a8c0b18142a28608a0e7053c02381729c2f1fc438d4b3f9c2e2cfc5a2844116992cfe22c844d167d3bce0ac810504b1385e22f8453088e2da26e7ce171b9e09fc7794e1784fa0a0470b5071808a16140b9506f896212bc836c10701121432648c19503123242835c103027541a6295905487730ee41d584caa0cf418431843cfa092050c085c10b003d0f261e784b3079141961ac84910afa0e02831c1530b0205aa830c5d50ba6143282fc105020e007a82ec7a50b531f943c945a78b5214ec2d3505b8216022a82cc7e50f490fd61e983f48dc314b426586e10a19129625584a50db1415e295838907ae118c2185055871210d2829c3d7080541463398258a09f1c6c3f88710a09b1b6439187ad0ff1412e04381dca093037c0848142a08f093c1748284a08b148c26785110a69410e081813ca0830374095503f8a46118426b8538a07b144c29184570a63135c298503b807605aa68dc0c504ad323e0a5815c98c3323c016802718c1323e68d8023191d) (ReplayFast.packedGroup 6 0x479415c807900c603bc07b80cd01ae036486890d3125628b41b9852f22b2115c265806f0752333a8f9c12909d610528f8c03500ea47be00980d4a3db281c8f5c0db0a63135c29180f7134214c28f4c4d723c641128f3c3d70811479626e8a3100f20ae48f051e38dfa1eba8f0d045019e1e9c3ed871523bf018c07751dd8302166a8edc52b0712132a8ecc6770d69475e2ce83a6a3ab0b0c06d90eea3a7036c50351d1848e19323c3c7eb0f5a1e1a8e7c7710fd5473633b86b0a39715d42e151c98a4614d28e3c52901b204aa8e2c443235d470e06680eea38320ac07b449389260cf28dfc765067546f63ed877ca377268407751b98e2a1f6c3b48338a36f188c82a47ef8fe2149c3f786d8a22f14b488b51b5905603ba8d9c6c10a4e0c3c34586d8a26744cc250849f2099433e2978325219d415629780a120a9121e23a8486a31b14a48c651b18a02132a8d7c38507490afe15f8245067946b634886b28f43415c51746f7800a1e8437b51118a5244428d5c0d901e545f603180f6a08314a41899040835b06b464950fd8872112c22b8a2f21fa28b23cbc38922f91dc63d687968e1f1dc438747898fe21e228d4c03500dd03e603c807700c63292077c0f9094203ba8d3c6af22ea43a28d2c0f3234720ac3b451a1889629428b5c47922d5467e23c90d0a33b1ebc8cdc76f067d1f463e987d0a33312dc26486b2a32f1a4c2d586aea32b132c35785bb0729437629490dca1b70c0c06c833921b644028c9d1030ecd4646188904d8a4e4132887c527221d26b61eb850c855f148c28a86bd13590ab615684c9055d4136826812aa31f0bac19c518d8256436c19e518b89260cea3aac1010ea9421623c90848eab0a5417187550ebf1f943af518988ea0d8424247538fe21d4a8c3c627230b1a5c34d8558a30744b419e508388f2420a8c0c4ed223143661318e348edf1dc43b747ab8f560bac86c517f8fee1e363e9878ca2a7019407b50fd8c3e0e241eb842e935b1b648918534935702c473349a780ca269606780f0933f09e4078499d8a42048218bc103062d2666163833892331174391c065199d1ae60328c78892f025400f4079892e1ae4358859d133a269c39181451232135c06c807913321a5435984dd09be454c4d2899f00ee1e9c032845d0fb6336c3be8715074e120c0784079933a1c8c0a280788e47125c35c8eaf0e46266434a86b309ba269433e89aa8e4743f403cc919134e01e439189aca1fb267424b8103062e266415e8e7e933b269c4ce89ab21fa266435c84970d2a1acc26f899f00ee01941638cbaa2f31a54359514b8d7a446289ec06501e11c6e3b2876d0fe21eb438d87ab229604aa888d11101b21ebc09587258ee21c923f1ce751d1609dc71b44978fc6269c167899900f226b424b814512321c8e1898722892f1f8c4d384d7059e266406d82b90d723abc5f089ab0a2a19f48b489a50f4e137428f84970fb6033438a80f2a25709f4771510d852a1d5e3ed8756a1d703cc4d0c7a710571f6c38a48298d261a3c2ac472380f226b429389a122321fbc3fc87f10f5a1e8c391916909ca41023f1c99d00f226b43f1891906160ae44d586bd05ea0ce43b2876d0fe21eb487587ab09ca45a44d347e3933a0ae44d3910d133203944d58079135a040c29786b9105220ac35e851505ea45a43d287ab0fca1eb43f1876d0d9a0ce433e82ff134a050c23c84dd0a3e125c06980950136034400f510d935643f603c89ad0d7a145488e912322d1437686e812aa1b344ac19c49a98fca1f8c36749a38eca1db43f887ad0e361eac09584e50a69268603c89ad0a4e13b42719041226e45a24cdc309221a4472249d0d90fdd01e635c852d0d2201e44ce899b0926268487e86b3096612dc26e84df134a269c4cf85110a46268c4d485310f461fc438d81451232040406c812b227a0bfc37649a98a46456c8bc89190202036409591370a61268e296843908b6110c4d489a307ae45f630f842ea2f30bfc1a7515b8a5a0c7c09e850b0dd143f603c899d13361a4429686b910520ae41678999049e43f435784b709ba26944d380cf22e6246418f86e90a161b0c09e89ab04aa0d1c177915aa2e7036c8b9515b8cfa3f1a87ec6b90926268403c899d0d5a456c167899901b60ae44cd90fd134e24648b9c30d22f1456e06680cf22e543f603c899d13361a4435c882910560c7c8ad89a513560bbc33e90fca2f714b418f9042a26f44dc38d517989ae148c080904f0255124e03c899d134e144c348852d0d7220a4415831d09261ba4376899f0c56137c8bb85b70d5d45de36286c30ab145d623e86c30ce9124e03c899d0d2214b435c831d0dd21bb427b85030c16188431789ab1352268c2f384510a4a0f4c1c284130f121fc43c183f306be0d844d284dd092545ce4d2917188f2147424b516f8cfa43d28b6c479092d45ae1b58492a2d3148c888516787ae101229bc5150a461d943d187e1067614dc32286cea2cb39dc1998e5aa2c7179c369516188f2124a8afc7ad0f5545760628252a2b711e429686e90dda13dc36286c30b12124c2b98558a09f413c07950e381b2440203cd0e312321a4403c91558a5a0c9c8a6c6210dd901e634890e31232453429686b91352399c60a91550d5e4574265915b00f1457609b80e51f322664180899aa2b70ebc1c48fab089a)) (q (ReplayFast.packedGroup 6 0x1e9c415852101f221344289201249328ac0328ccf24ae49228f6c0f905720b448f65257946e495628a90478a661e8c8909046a4031374290836b240243de8cf806d00d643da928ca3324a228da929c3850829494690a80f90b7a145426b85330f4a16a488386b08f33168c3cc87baa3b3137c87c83cd06be13148ec84848fa728cc51b8a3508c21f4c51686050bce40a2927c4cb23b60e0c926d21b145d492e28f8a33146e145426b8a3508c214cc3d3882b0f46448451580652496333a1bdc03906f51fc635f8a188fa728cc51b851509ae28d423085330f4e20ac3d19121028e14843e98a2b00ca333c3f88a312497411c924ca2b00ca040c26e9245028601243f28070a48b035c07280f7240f0af450347f18fa628ac0328a33146e145426b8a3508c214cc3d7870f0f4e46f43d18789028e1fc404880a1017a28bc1c284190c7a0e923f8c147146628dc51a851509ae118429987a32242411c08187f1096e050a823c327064228e450391b314311fc65198a3508c248543e98a2b00ca28dc28a84d70a661e9c8de87a32242051c081904714721af43f883a50b3a1adc2648685240e050a823c691146628d423092150a4228dc28a84d70a661e942d480f9208e101420383d90c0616e42bb86b48fa749143e98a30a48f15dc3015245946628dc28a84d7146a118429987a50b5203e42e084df242a1adc35884c5248719dc1e2835f0909441e33b91068faf039c3eb52418ff24384097523f8c4610ca91ed045247741742425239a246472291bc5a90f4a472291ac16d038d48ce24385a90f4a14ca918c0df003d48be3eb82b4a45b1af436c522b8bce192a914c4d70a71489e26f85c124120f2a912c0d701b241ac4955223861a04aa910c57d06f9487e048838508314876360830d2099486e1e98414a43313ac20a52178a66417424440cb81be032a90ac4d70a22033c29989a123a51bde17f81428a831bdc2a05213a1da03c284bc177056905f60be9096a42305dc0e5520fa41e03da831c03f20c5483e41587a70a71483670b87a30a71482e1e98412a413131435a520785fe0aba1d0c6b506be16741d051d381f20ae416891d2a40b00f41be520382d60732900c36b21f147ce0bb82aca2a30ff428650f98b820f22823c35f208d43de20280d107b6007a872c6f30e0541c634a86b4a08f033c2434c9187120f124d1c2c323d51fc61c184a7070a1b5c517860b08691f9601a803909291f7e07387dd809e132a3edc37522c11f662bb85790d5e13141e247d781c2007a3e9c51d06d645ac20384050aee0f643014783887e179c1f984130f121e0a3e6c67f21c9149629291f28f97145487c45238a46268a38dc5230e350f3e29783ce8f83144487b46f183e61bc23dac2bb208d1e5e23387968f63148c8a8415d8ada0572040c14d01011eb60c98c908f3f0664838412d8a5204b20b7c14d02dd14e6291853884a305441284173829a05ca0eac14f03a907460a781d083a7053c0e9436586aa0d921b3c35506cd0d8e1aa836286d30d541b444158a4a1052244c4750911121623a84848db3149c36c41318a5204c2094c529025104be294812e8db7149c36d46d78a4e1b5a36fc5270dbd106e292841a8833149420c44138a4a104a20bc525082d1be63d686f88e1b1eb438646f38fb21bca3ccc7df0f311dd63ef87748e531f7c394470b8fa61c2a333c7db0ccd12b63ed84ac8e9f1f6c3a747818fca1e023c2c7e50f091d363f2874c89df1fc4277475d8fe21d723b1c7630f991e763b187c08ef71d8c3bd479b8fba1f2a333c7d70ccd15063da85408f331ec42a044ef8f3a13ba3c0c79f09dd12b63cc84ac8df31e6c25643d58f020f52002c6f900091bce3798004a3231b040809190a3ff16140bac14d02e947f606e812b8a5204aa8fdc4d70a67148c29951f9803209628fbc66d018e0a7412b516b89b614748b546dd8a4e1b728dbc467236d45ee0a2917aa2bb05648ae50d388f2434a2b4c0310ad1431e16890c6a0d714bc835507b82b241ea828c15920a10de61ac837886ff0d641bf467588fa19d2825c1572095032e23f80ca82cf054c0b3418582aa061224cc4790931125623c849487c70d741f1437b86b20dea1bec35906f910c62958430872b0d6c1ca41dd82ae0772219c52b086510be295842e886b14ac21a44378a5610da377c52d0ddd1b9e29686e68dd714b4375425982b2096212bc15904ad094e0ac825284ab056412a4d1b82b2346a0a0c52f0281410e2979042827714bc09d413d8a5e04f209fc52f027d1ba629686e88ddb14b43764317828a0c5a8bac69722e941fe0ab907ea09314bc82451f586de10128f2d1e50d6d1df601c840481f31df403c82c901f13296081871581ca14d619081438a5e050a07cc07900c628cc26b852301f232ec03b84df0b761adc34a8a0701b614d407b40f980f2018c26b8a35207e091c23087a7181a03e47c08ca518161f6c26f83b10e2a03dc06b80db0996479634a8a068a6b1c543ed87a70a6a145451b514d8a5a0bfc8a651d3a3a603ca8f0c0d9019e03ca87ec52d21f945661c584caa1a30d841d1477d9466479451b85150572135c29180790a6a1e9c3ed877d0e2a0b5434a91e1146211e428f90d1145601a407780f7019a12a424a835f08ba0e8a868c4791466135c51b85150a4614d43d387db0e2a) (ReplayFast.packedGroup 6 0x475628c80cf23a947a650a8a6501b6018c8f4528580c6268a941c77b0e5d4a0652f8a0f14b649fe0318515134549f67d084831bf918a62de86b08c4b18a43128558a4f715e41be5279872a132a90ec0dd243949de3f086c8a4eb024c92944ef8d7e13ba516ca2d025149ce1ed840aa4e3457c8e4526f97c6132a92cc389085d495e2f3925907e5492e8af91fa8ceb1a3c33a5237812604b2912c3852415480e28884cf089e0d8491951eda46e12228f2c37f0af210228ebc14323a7025404d801ea2c70244829c46507ae48fa292c3850a493a4e23290529d131a4435b405b82f2016a51bc6910dcd28d6345922c946716e42ac4a3187ae10da517c581070128b6254841494570c3408091fc940f1834495c419082e12a4427c4eb0251212e1c4846e8fe30d7c243478b809a071237cc2ff02f91bce26284368bcb0c9409e45278c161b5a1fac311238d018629380db0d161be43fc86d6800b00140308a35146610e422e8457089628ac5168a2f07120f5c311842e80c311845194005800a135c519405f882645fc36b4005946e495c518800500be018451940f98fca0732030c5150a661e9c41591e480bf28dc92b8a3100ca28ac0028a330a2a14cc3d3882b01f216fc02e851f24ba018402f4005946e001428a8a3286c7036404980f1017720ac3c5405f8a3e0fd417e8124800b017c00292571462147c51b83f5146614cc3d3882b208e281c26e80bb14560d8c1af8495019a03c406c92251256492c1fcc0a108e10d8e29987a7105646f43d29103074612a488d87f10d9902ee519851f01f249742e091ed02ee07140e5803702d5017e00292571462147c33b8e89145613748b0835f146614cc8f687a70d6246f48eb4005946e28cc28a806514563a2492b8a37146614cc3d7870f0f4e20ac3d291030f0a1e8c70b8a3500ca28ac02e8a3101f21704002892b020603e42e0851f24ba28d41fa805f00c3033406991d32405017e26d851f233e047c51682e722c5001651880651456136c030805f07ea213c42580d907f204a427680fd01fe1b2437980050bca179c381877b145a023c1b1836b0176190c7494e89a4ae28c426d8a350a3e28dc1fa867722da45848b580d306e228b4302816b0bce390413e82fd1d1149b6264813ca4d7040c934c0e5064204f2909d2130911499e072906aa4cb0364931c0cf24261e8292dd1bd0745496627486c8a4af28cc51b851924b149263d285a90f43146492b43f980ba024c3d080a5145e28b41c485e707960d7c1fc43f5946e0fd4519520786be033424a43f5a4b628c428a83f48a6b12a407b43f5a40e28ac26c83f5087214cc3d3882b00ca14d48f2c0f90b7a13748f252458a0e102a903c53507ea481c28f92451461481e29a83f51466135c21c8469145a144c29987a71056051c08180f90b7e137c931805d24ca474c92486b10d6e419434a92071c29499606682fd0245498e26f853507ea28cc26b843908d228b428985330f4e20ac07c85bf23cb411c8f691e4a4c31a5435b52459466135c21c8469145a144c29987a701f216fc0679244a4bf00e4038525d89b61a041b89160a4b70fd451985110872135c92cc5390f4a16a492bc0cf0cfa122292ac69d064a1bba927c091028549362e085b906f94916269882b0f2a474c8e68488a43b040490e5157809201c251cc0d90a4b024c2924a198f1a1c823e9c05122ad1bde06790ee8a6b051c51a83f5146e14d42378a2d0c0a11cc2f387d30142335c1e183c1146614540a3810309ae0fd421c91ed0d6e132437b8a388fa70e2451984d707ea10e428a85330f4a440c3c280f90b82137c2f3805d07960d7c1f984e90d9e0bbc50c453587ea28dc3e9847107ea10e40a38a3309ae14542998a2b00ca02843d3882b0206411c9228535140d485635e86d68fa728cc26b83f5087228dc28a85330f4e20ac07c92151462136c8cf836b019a17048e992490d6e017434a87d2a49303e42e091d324860f2a90aca3309ae0fd421c8a370a2a14cc3d285a901f2033c2448677242a17043585243898a1ada876d0ed01dd425e1909096a48313a436b520189da1b628c0ce17224241068c09040a3b31a7419186e88f43024404987a08c2f15641ee8617085d43f601a8070a1f303dc07882710d991e2e38f878b0a4943de18992412231214625483a2909b024429a442ba0c210ac1f147d3a08e281a1faca33146e145426b884d145a115c29987a710561f4c0a3810310a228c423c851f09ba492407c85bd0a2a135c22b85330f4e20ac3d287850f461e2429783f5248a49540a18091208e281c34a924ea08f036c15e80f694731a143488a3887eb03e402e90f9079a0d7c1c18389145e0f4c1fa80a50829214607c85bd0a2a135c51684570a661e942d4921510a228ac1b091cd090921465168457242a120407c85bd0a2a135c29987a50b521e8c3c484df23b201b442890470286024487b83c507060e2492650f78b7a0e042bc85810cba08ac0e250478a2a135c8234a39855e28e2428c4df098e13241e286b50afa0e02426c7d3146628dc28a84d701f22134428920108ba112c5158a2f0b7e43dc87e83d7071228c451c842f0d7a182c8e487a30f4a44842d486d70d16281c26f9243218d43de29085bf06d6136c87b83c8a4a30f6c2025201828e1f4c9288a31146628dc28a84d70a66))) (q (q (ReplayFast.packedGroup 6 0x132a2c5c58d0b16132a969c463080944ae96992d922563f2296cc26704d63be2969cf0925a6403a96ad2d525b14b5e34592c3a58614ca96ad2d504ce4b5a972c2631c894b8e875903ca5c3036c07952d99d164b6473852df818a0352243c361090d473e8e790d6a5bb1e5496dc7e70da14a2e28c928aa5b3098c72152d784fa38ca96ace6b04d638da969c2631fad1d6e3ad87faa5a31dc43a850ff85de43fa967c71701e54436345910d0fe94b3666e8c670162362a965c46123f54b2618380dd0a460ce21b9c37301a6434a963c6fb0be141d62f8907503a94b161678695224d4b0e3f787a2a583028482b52bf90561e9c82252bd89be16ec1e2528b81b619f494552bb801201c28bcc2cf22f14ae603180bc8f67020c00f43d58f660f52955c60b07ae4aa60508436a153174485452a78d3a4102951ca1908314a3631086eaa5170af4877528181e2446c07b825f05c549960679249857a03ca91ed1810f4547a62328432a343115c22e8a3a9a37346c091512586ba1432889c2cd0695410631086ec8fe3019c05e40b9800a051494080b90fe224d44998939125a144492487b09263119433047f192621fc452f8a5b14a7298428a913314411fc606c9281126202e43f8928a94870b3c94447f181b214443f88a4324ca1ec2521d13314351fc606c8a6d2556291a256c7af08eb1c3c05e4411a266281205cc931000a05143f880b9059e1a548938a5d14c624dc34a82cf0a22449c5359133144902e60028145250202e449a893323d224e205cc931250202e452f8a5b141e29843458313055d02e606c852909be24c400292810fe211d405c8a6314ca284453385bb0a321af434583132342288c89386b107ea040426286770e3a1c7c87085a90f0212b43fc84850dbe0d7c20883c508ce294a05cc4df0fe200142888a430b7602e421c91a1224e1ac42628677078a0d7c91e40b98b76001428880d909be4a3495b91270d621e8c3d287af098a19dc2d491030e1e12141af83cb078a017423384692082285450b8a0d14161af404986c907e202e2521ca6b14d244945094931800a051494087f10d2224c418c86ed2226290c310893694871a443768a430c422972521c0d90d221bb494592a308ba112c52152a3a5524ada945ca6525562902932c7a5254e1e9a521ca430c3e28f2889c69106321ba436184df222524c6002814525021fc44989265126624e4945892d01b64aaa932d2a314be296c51f8a0f144214549328a2aa54703649518a1514124aae0329262a5470364002869125464ae495552a381b24a8c95cca2b0e3a1c7c953c5a910564a9a95bc5110a654ace30f842ea557286c22e8a22a547286c51190450f46385c3c492b6a4cb385c3d187b0a3430364169926500f24aac50a49318d22051494091a1254624d449b8511224e4a341a2844b0dda187c49851a18d22297c52d8a5d0a2a449c94683452342187c37652a381b21a449518a13142a449c16980792557018c93152a381b2137c3489265224e1adc51285c1145601e438f806305864702932c0d905720b4c03c806301ee1c4470b8a2b24c6289a883d13720891fc688380052502296c53287f1148201940a292651269444e167869d222646b2911c2e70d99484e33e9134a20f00140a287f1220e12d49409223254624cc51f8461207e03643d18e170f121494528921306324aca951c2cf028a12dc25a8633208a1e9c3d491bd0fa21184955892d00ca0c5415a817700f201dc2cf8247199e0e9c327847308e20d7c2ef852107ae102a911c005028a488c4998a0f207e1e8c70b92a2a44700140a29281208a1e942d4922325021fc495552b781b2149495b8a05141a04048e382ff25654ade5158a1f256b0c74959c62f0dd94ac62c49176a20f1fc49409106a55f0b3c956c6e90dda46b435b86c50d8616242b88558a20f00140a29107255a297c4998a3f14c21454230903f01b201943d287a70a62440c41580f104f2446c86b52ad800a051482287a50b52488c955d04525531e942d487a710560364953c0cf0f4203c4952c0651489488e3d08938a083448470b9041145204049115107800a441c18c869d059e1adc35986e90ae21b0c3415107800a0514230903f0f461e9470b85a9220e24cc50792a394562882883c6910a224a3488386b2a54345dc373528d85720b4c94680788fe3137c3f8529f8fea410294ec17700f144ce08083110d8244ca94cc17703894a5e2bb91d58b9615623f8c005250247543f88a5b207e1e8c70b929725314a6e0318078a533297c28a903f0f4a440c89a8a20a52f05144998677235a484e53083f514411fc6002928123aa484c5328511208a05143d287a7127216a441580d9019e122407980f10cee0b243f88078a427001494091d524254a562908122a45f05f40bb922ea26b1afc89a52138a3200148f481450cfa033c49a80d921de484c16482bd00ba01e450885c124214a4e072814304560ad2427c093109e105a948c5c10d6d4a3e09480fb02454a36031853113460364945c145124d489e04981288fe3017407687f1244d0fd608083f4a5130c541a55287833a3e22940c4d309ae296a8f4d2492089475616782d300f247542308a1114b6299433e806301b6033c28c9212a3ab0b4c03c82cf05724a048f4867d0a320ae40a291d5124e284403180d90a61) (ReplayFast.packedGroup 6 0x507e290840aa8170c741a750238d8e1432810c35906ba102a64bd0211f4618e48114c89a6d6384c12e8dd28f5b3224a0587ad1d6a067464b541d8202506e18894198db2505e255812aa82b16f40e5541380c614c2a08c15b1d7e080c0f45237862248daa07c1030a1950366a08d6103ce34ba959c35d06b64acaa05cc89195a3b3c0c68f14a57b0d641ad92bca8131374a03c51f0929501626e84949b1b024c6c6540381ca0ad2a00cdb504d636ca9ffc8b506c222ea9fec8e911b60d8448153fba73218042e686e6a45711649154c9188ce3242170c49106fd0b7e17084ed05bd28ce2d88a32a7f316242e985588da709049fb46cb8d96138c36953f78bd2192a9fac21f03894fce27184ed22214fc62298b0ca7df187430c8558a7db17742ac479f829a1e7a9f5c15703ba154c00f53e9828e2f8a9f3d19d20894f9660681ff18614cd61cb9334a7c7305c5e381e5180d4f8608091c6a7bf15d40df803702cd4f4e0dc93d2a7bb0c2c1828952a7b708bc2ca8630a7b316540c253d7878601ca9e3c04d009208ca5e4c09317914efe296852f278e4f5c9e1896da77e25b29ebd3c70a5a14bc49f8a8f27ab0c4453746f18aca1bc29e9c58f009a06129e8c5c703a94f3e2e285f0a43b1a2c90e53cd8c7a092a9e5c51522654f1e29793c727930c2c184830512794f1e296852f278e29fc181894ca78f14b42978301060e25729e2c52d0a5e0ca24ecc31113b124961828924a7870c4c187894ea78301149d553bf861a2b3a9dec5c71c1d4eee1468170a77301140ba53b78b9207529dac63d0b0616929d9c04727554ec618589c8a75f1624295852d0b96194431853ad8dea05ca9d5c58702e54ea62fb8558a74f011c2c28172a74b112c23089f0a74747ec29c84e1093a105295bc4cf256d4e862258538852716943ce873685230a4c255829099a7137c03a4cd1995a334c31c8cd0a73f009c647539d8af6082c30347c58ace3efc3e285f0a66b160c2b093351f7f00b46474ee7876e423a29fc53b0a7e17c2707c07d03a937fe7078dff04f63b5a707c26504c6371a6e6cdcd1c1e3b9c1348fbe9dbb09d412f8ec69b9b373470282751db9373612e825f1b994e6e9cd827504be3b7a9cdceeb04d23f029ccc5cb0c014e5e7108eff04ea3f8a9cac04b27054e4e04b905aa72315bc2bb86aea71f13542218532a71b135429c538b893a12a4299913702554e263fb87f90f1a457c209849d0a654e1e28f811ca25f44bc8e44ecb9a863b2c1028f909d5316e435a4ea59d52398c3218ea4992b082c9b24c8b8fa21ea2644cc8b033e06540d58c889917322c0d2818f19294db69c393891f2d322e9b68c8aa7133b541008d50a70f4e1c77c81f71ae54e1e0fa81fb1a454e1630f846d0cc54e0e01a80749d7f4e0c75f8d3103da346275fc1f31d7d4e0e6b68ef503d63d5a0f4c1e903de080476041e99a6e07a468f538185b63d7290bc4cf242d4dfe38787aea6fb34040f48cfe9de33bc46b481f71f193afe1028ebea6f707946a953799efa3e24130825f04ba3eec6fe92f11da93c0e7618f0303ce3b4a9bbcd211e0607fc769537584d638b29b9ced51a4607fc782537185ba394a9b7c25d1c894db60cc8eb09cef39dc12e8e389d773aec9b68f7903c23b7a9b6c1e703da3b1a75dcf471e6207e475d536ba6d6382477082791b89382613b82751c114dae7e18dff05023b5a9b4d3691a2a078469f536983d6079476353679a5a3cc40fb8ebaa6cb15ec0b25345828a4d129b1c41726c31384299535f8dd61bb434d9176a6bb144c299535b8156364a9acc663084a196a9abc03b09314d5601d803f09294d4e28f9160a47b48f48e4411f8a3e047a9a8c2550ce619c43744497a64e4d048218103027e034c0718496a69f05ec2cd534d868a399a9a5c471233e11ba9a4c4350866131c2848142a33f136c8cf53478b9e0f8a092c51f01a604929a2c1030241430682f90c082174c9c0a0813f01c6042a9a1d1850dd94d0628f81030239046e08d84f902494cfe35f86cca67b45dc8c3c6e9230e1baa99dc46f1d414b9e22e92e6a6733eac0588d7ca66f151c12a53358b4a4cce3ce872ea66312dc26383caa20f441c8fe532fa26e47ea996c68b055d442e177910aa3db14448f6532b84ce0a52994d28306c9032e08480caa64f037c821532583ee08146fc5323884a11ba990c43d07a6105a877c0cf21dd4c7e28386eaa463038c918531d80ca03ba8adc4b5096e456a98dc4f909ee0c7c9369319863e1ba298bc6210cb54c562f386bf0d9d4c4e050813ea62301741e3528b819e4a2a987c10507c61432986c10504a54a8e415904682634a8c098530b8c164c2618e86eca60f041408f50ef8a3243ba1b1c38506c543ee87d8488a60b077411293038d8a1bba980cd4f03d63d0297fd02d1f9a09ac77f52fd89a6146433e87a10f2b1e543f39134a5f717bc36752d1a5a243fa97cd2f925fa4bec79a82011a554bf60f081f703ea34c297dc1e903d6350a97cd2f91d96344c0f78eb8a5f34be468881fb1d7d4be60f281e31a314bde0f081f71a754bd606180e8a5e73e546a781ef1e8147be00391eea5e300ec977c57f02d54bb6004801901a94afe95f80f2a09f036482791c6a5d700f41c052e988ce1982973c0650a610d8e0328362a5b3138c8e443bf8a2e12221d7c3bf075e)) (q (ReplayFast.packedGroup 6 0x55ae0bb81c2aad3110c59255679c8a0624724556580ba072a170c03d05c1558e1028e60aac31c6c19d555f88b614e2aaed04f23561394a3047638ec61cda9d8c3032761488624a922122d9556e84a8218aab349c43b655578076058aaaacc871c8a06347245553a25a4112aa8c15902aa0adaa2ec30b28b9553e645864caa9b5134842554b865a3a02aa4c03b291d551e14d8236aa8b0e1421d83a2aa8708c411a954180a60612a9fc5790aee45823c7c78f0e4a04a2a9ec405081254ee2bc860297070c348884b5596aa116c2218aec96ab2b442248ad696932d2422d844317052d265aa8449169154e62e8904a8efb1484284877d20bd54de2848120aa6b177ca0681f303fe3ccaa99c4b72a41549e17c9526aa630bc436747958a321e52a97c36b0809444628a9110a8c71454a3152578a36495a8f2d1e50809515618380dd231908e6a2a89ff047229a2a96c45d017d53d6a7a87a4a95b179ca56552b8ede0ceaa94c249067554961bb9524aa4f17a436555258fca4d54020522588764892a91d143288954860bb869d06460ad2a8fd1ef21f954761748afcaa3744b4a8a551983823a6292dd25b0f4d545e2fe8408aa2b14548e455138f12213aa88c4210995543e317944489d3146c36784e907e554367338c87033a3912a85c245067d542621e921aa7ab0c4c9ea55079aa232bc0528d9ca9f7024c1e994faaa0b090c4fc5223a206488a1bcc57906f1540e28d913eaa030ca4a7fcfcb1c3609a477d54fd82ee071aa7dc12f143253da2edc5db07c553e6124833ea1bf024486f54f78882105293ac45307a649d285dc35b217553d688186ca847f08fc179833e8e131c2405e54f3870a28e2a78c5790ade0f12a77c24916c153b612489fea8af1da419e54458d3a0c8c37747818d3a0c8c82043f788b202342f583f68a5305dca2244a38a520f4c049844128ae04a425187810e391e560678794a9d71a7419186eca9d31af435f8acea9c313dca7049a9867243743b384ed1351539e2848122a9cb0e4c2cd52cf820e14323a8d2cf0ea1538ea718ac906162bfaa71c30306222cdaa70c50b024538362fd857f042537fe6ff8ee51f7a09a470654df8a0210daa59c5432965408e2aa855306ba408aa6ec2b5055a1a6412c54db98022f5c1348c2a945f00fc51754d98ca61b9aa6bc065190d535601d90a2a9a70e4400f54d182fa01c2a67c03b292153360628258a9970edc3f2837ca99317ac120808d1a95531e1c690b2a98b41fc28654c38ba20772a60c15302ae0842a5fc2631dd952f617d8604a97752ec188830d157152ee57f831314f152e61328fc4a96f06bc11854b58ba21802a59c54b0c0152c601d80d4a6b74d6c73354af8d7e1e52a56c5ef14d552ae25a84b7056152a633586c6a94f024c20a54a5809201baa51c17729430ab415a80e104b1527e06c9226a7371afc35e8b0285574e6c7088dd104ba381a154c2ab0552132aa4ec69d0dd949de35f84ef24ed526e35f86bd15fd5266258850ca92f15dc2bc8498a92b151c2a8860089df14a42775493887a4d72a48c57b02d5523e2bf90a2a91b147ca34d08528d14a7e38f929ea9170e4421b5489868a3a32a43c51f0a1952160418236a907027c00f54818a1210c23c5c78b039951fe5b283f515b151f60328a70a8f7416489a542b88ce50aaa3cc38b0b351a6e34d9040a5f71afc97d54778bea1562a3ac4b508191e2e3c58070a70b4e1432d5473863a4102a38c31506914bee17892faa54f0c64953542f88ce50baa37c0db25c5212e1e5884b079151b6094946b812210da975c57925d548ee2278361247614ca981d39926061802a34d08f0931519e22b935ca8cb0b34908528f81b203349475463a35651864d09168a8bf03648c8545d860e0c0c53f53c9a79250544ae545b85d6436aa2cc243047a01e2a2bc3d3012604a450c8414a8ab091411f8078a8a70ba486d545185e608f419f544f82020c0c8c6544d81a2034c00f544b8bce1b2aa24c5eb0bde2c02a23c3f11f3551163108323046d510e0838120a88307742a2816aa87f0d6c23d84caa61f006423f930ea87b36241358d5ca8773f847f483f11ac93c0e781943b03f207847b3543b9f6a07b47a054399a9e120c6754f9f9f3e07fc0f28f5e9f3f3e7c0f98f36a86f0e3402d4f9589ee142c08e43df820e0f7c0454f8b99f2339c0fc8cea9bdf3e2c7ca84831bdd50561819414a86b3d8c7e682db1ffd50ce082815904ae155482f54318fe61d7c171542f8c464962277c10109dd20264038809003d50b64108823003d50ae31190688d2f1a7434b8256a853179c2f78936890f145c243541586020c144a647c5840a1f12877c67d21dd4c5628d9314a60b020c982526389a6498a87bc0dd21ed1f662b787d88f9719f43e553c385a650529cec3092785383e0f28e0ea42f144490b4e098ba24e72333c25d1c1111de23b866685c315f417054278d7a44729c9c04b25e949461ef93928f43148492845e581ca17923cbc4d30f41057629687968297052c0ae5233899e1444919541d85c61d843af90e10fe6507234dc69b0d2e45dc89d86eaa16711e4859542588f2147c215c50d010a10aa3c1c3d30a361e0a8b2c2eb26290cb68b2832d065e395a87dc4d709a623ea3cac67d21f5122628884cf0cfa1e54244542389ba4d4aa10c5212041) (q (ReplayFast.packedGroup 6 0x1be4843488f943648a43d19181024e051c29080d922c6223c91f4a1b88c2117456b488f8d2a0b3c1eb84d701b21e9c41591bd09ba14848bc86b70cee16744478065074e03c41af80cd2809223e3d2910315b20c54ad382e70f4a440c2908ad7111e224c56c85150d7a574450d93a10bbe102c10c821506ee42540eb922ea743145426b87a710561e9488186c90d9e577413f91aaa47f135c3d3882b0f4a440ca3e899f2236569c53e516381b213742388b55155a0b3c34a852515a2246418a80770fca5342292c7891c2e281c2928ad6955b1e2470b8a7b140e29d2427c127028e213c3d18aad22c648fc96284d7208a5454559921d2b65458e556884f0f464e348228711024e051c8b184d72a2a2d5a8b1d38d09ba585c90e91330a2a2a5c06c84d7059e1a5435b85bd13c243e6164917c955b213c3d19045024e051c556923f258a2be48268a76955b4e3426b951515b1213e09381471c2e43e4427941b22c64b1406c8aaca2c7458c822938d16b1458e08087a7105603648b1810101b2135c094809316a2269c5c3484fa1f25864a17884f208a2ba426b93a0909f11a409381470b761e2470b80d92ad24604578844b2c06213aab4c4d70f4e20ac3d285a92ad20ae416982cf01ee018c4d7556989be16ec89386b1098a1a5433b83c52ad229dab0cd0f92c3241149c68ad2ac331e942d490f92c3211941eb85212c0e10148f2845d00ca00e466752438966490ab0cd11324521e942d487891c2e0364b03852500ca2bbc9318ae8ac0f2b4c3cb8ad8a1f3385c0938147247e43e4080941b2c2e581c829809101b204a2b0bd38d2b8a2d92b03ce17283653ce3d3882b0f4a440c08080d909ae04a40498b5117260194a53c515133e44d291fc4dd08d216ec1b5919f07920f14262804f0d6e0b4c8d450f9824e051c29090f907ae1194a7994a708ba48fc9c654a795b64604a5354f388ca0f5c23c85210226043cae789ad081217cca54523f9ffe1e9c41580d909ae48fc56d8065223548fe8c094a700ca48faa53ca4314e143e688992292226529c09381470a421e9487c910305ce044cae786772b4e2bbc06c87891c2e024c292812928fe139486b54a78f12385c56d94f315e143e687c91138896117456850f9a3021e9c41587a52206036426b911315de2b4428a86bd00ca267c87c511381b21e2470b960b0a4a572c17f8a71222626eaa0dc1012242385c360941aa47f48fc9474a198126112cb03853909ca138424e812d1432529a3c7c4a10f1d585627291fa8f1f024c3c78416ac270d7c2ef95aaab17024c225960723f60bfc3d186ef1c2e1e24305958aac230bd419d51ed899e09c413991ecaa5754ac3d7560f870a4d82b06c5fd08151296096812f09da12929c6c45d2719582e2259218ac130b1419f5607889647ec90c87a2a9a70d6ca695605858e0af454656038c161982b00c4dd099557fe3108a36abfb0cac0a347ef8fde1d92afdce1722421b6c36e84ed282d57e633695f78afe1a0aafac30b0eca1db4291912122be4b6425255f38d7a0bd44cdc2bb133557c616886b4abdf08548528210aba30be4ae84d1983fe3462af6d15f259557ae00e800f01a957a6875903eabcf15d438c55e5934203c2af1c0cf173d57862bb8682abbf1704a3255dd8d9209cc3674d9b8d7a1b3a4cfc99f01ed338e67180b11b35576e23f847d04ad576601b92eeabaf1a448d686af2bab16f416a559da2be5452908c5bd242155be26b82c12591471e388882b1c2e1e9c8e3556986be5672a45c3d729152c3eab79569161d55be22d956e8587018c16155d388c24a1291ed15f21c2471e8b484e5238d413626b80d906261a2c91e93f309ca4132ae8c5e90d9d573e26e9170ab9b135ca31524ba4961fe2161c2c301ed4a3e06c87a710561e8c70b928eab97024cae4c4d701b21e9c41587a31c2e018c94752198f12385c049812f025a12a490c55c781b204baae2c4d72a29570e34e83232aa2548a896d12d0a71570612d8fccab7f12dc15b55bd85720ac2addc3db011556e629085ff0812102c1b68470a24b11ec89255b783de3d0aadac5150d9d56cea8a9045173d56c62308538ab5f112c58455ad88ba118458755ab8816101c1eb8470ab530bb456655a78a2a435aad2c57d0815568e1eb8432ab431afcacfc5152a2a416682c86ceab3b144424255318d7e17a4a98559b88c2112c5545599830208c2a6ec0d101a61f5ca6e51e987ae47a24d6c52b1359458e8b18128a85f0f5ca174aad820228ac09480910126414c5565597aafe2712518c60b070628c2a97c3d708c654ba907c45d00ca483a503c093140d56568cf907d22d5520e04c9482ab1f1484ac7559393820fd44fb558f8a12102aac5d58b2b1d56463ba87baab1f112c427492b812624aaac6c7d70569562e2548418a51f4a3c07855898bd20904327477d8efa048aac3c62f2b09019e03383a4ab0b0f5c2319258ab074c141185581820228aca4f8aa8aaff0c54889557d80ca02f29b0c7211c2e1e343d193610829485e0679216aaf7112c28985330f46385c3c48a2caaf31a7418c86ec945b0f4c0498a2caaef141c21b523f812248faa97c5212a5d55d6049957382524d8e3908e170f1a1e8c9b15571819e2bdaa73c3d702b94e3ea738404a4b7110c92d938eaad3116cab4556f88922c22ab6c03d078d) (ReplayFast.packedGroup 6 0x2662252c30b0949459606b84c728d9458e34892b4866b0aec19a45b78b6e16bc8bb44a5a242385c2525113959e1834565492b8f12385c49550c184861fc23c7d1fb0a7213843c750778a2a47ea68dc30b173b112c50cd2190f462862201c377024e051c34892b508052d8e02892f48fb71a0426e87da955b48349f048f380d650da477c2c728a52336a2e93c88fb3137c3ec4897863a4a32243c4d1090d21be8cb91948df33bcc68d46d3805e41da092c1252181174e28d916488070ddc093814709ae14845ce86d31c2e1e8c2e986f909be1a44296831d0dda1ba431585070a161b0c437843908c223c4477914306da4e44201486f8a664adc28a8b8511e623d43e6916a8df31a4437c45d38da6385c3d1871f10562e741bb8691024e051c26b80d90ba61be455685330a2a2d3c0329047063a11c446646f98126112c98593628da72e741bb8691024e051c06c911309be1b4c0808a2b27c204a417f80930dda1ba436188970df21184acd88f111de21ba44bc4df0d2223cc47a8aab10df450c16785b70d6d1be6093814706ee1a445ce911309be1b4c9f082ff0dda0364080812901261ba436185070a2a47ec3d291030df20b3c8bc86b70b6e0d2c089919f0d051be628a8a2b06ee049c0a3832b0a4221c4ac0886f228654c492e95b901711b4e34886f916c62bbc28a91fb0f521f4418e8aed1132225c37c869109ae1bb4374860b0a0e142c36186d3143e0becadc929527f2033435b82b928c5444e5ce83770d22049c0a380d908e2444c0808a2b27c204a417f8093119b1bb437485070d8a458c4668aad88c211745a6440d881a1ada466c4710c5623345a78aab00ca2ab2466c51523f61e9488188cd25ce0ae41a551638a420beca9e4a3daa761012466c5150a0e2d3446688cf2a6245dcadc8a3ca2271be45b1831d15de2bb444b88990dda1ba428a860b0c56141c8fd91770f5256e43e886d3143d42ee03292808ba7385c3d191130a66145457785d315b12e76093814706ee2e4e348947296c703640498129025e139417f91fb0dda1e8c305951296b3090405e46f38de61bb2578c2c928252ba61c78436955b55fc50dc077199d26fe18881010126112c91b938b26c1213e1b58373233e136c3d080cd01a242ec98880f08ba71174049960e874f0f642ee4377909e0ddc1d385d3020203644df8a1b207e1e8c70b81290122024c82b8b93109e0ddc1d385d3020203644df8a1b207e1e8c70b81290126024482b8b870a221e94881921294372e7482287a31c2e04a4048809320ae2e424dfc4d701b20404a97916b0cee26fc81f87a30f4a385c88181290126286c5c949bf974e269e28a947b2a29174e89986c10622506c28a87a3143248f481f87f90db6182cac28b8e874f213c1bb83a7134e174c06c84d70a721e8c70b87a710561e942d489bf01e2578c4278377074e269c06c84d70a721e9c41587a52206529a4dfc06528fe1e5c5ac49a788c211745b145d38a42269c1eb852b0202036426b85390f46385c094809127c20bfc3d3882b0f4a440c23c89bf0226043cae7850d2952174c2ec8234937f4f8417f8a2b09ae03644df80f701e20ae406695cf0cfe2ab455f869529420b240bb8a02955b19dc50dc515226926fe08080d90252019405580a528fe0bbc6a149a789ae14e43d18e1729e50e9ea0d87a3271a44cc28a903f16c10dde4278377074e2c0c81f84610f4a16a44d38af90f2e2c124d3c7a710561e8c3c48e1709ae036426f85212a5e0dac8cf8af1019a044c51c95cb01e20e0c4e4805d111f17041e545278cda1a0a1d3c527024e051c290904d074e10e423086f9114e229453d8af507ae415cac282cf0d2a411430587a32bf60bfc04c822b056a47d43eb43a7a09a135c06c8527024e051c19585390f46385c89083a720ae561423180910c1604a427686d70d0a223c17d80b9044a26966be8fab03ca3d8a447c7a31c2e036482b8091025e0bfc23183892b0a135c26f8521251e572402e83c7079a0d641b785c1135e20b41678099045656321d3c4d70a721e9488187a30f12385c82684df155a0e9c17391790cee569c5808a0715dd0e9e82684d70a721e8c55687a710561e2470b80d90a42223c5038ae9134a017403183a6911f135c57680932b964a3c4e2805d2bbd149e09381472a5e467c06681130a4e1be6230844b15d9149e82684d701b214e43d187a71c2e1e24556882b01e201740319597140e0e9eaef89be86ef213c50d92290f4e20ac1bb83a715f22b6c06c84d7134d149603189ba874f135c06c8377109e286c91487a710561e942d4960700ca03c4ab88377109e286c91487a50b52581c03284d701b21e9c41591030a2a0e9c173899f21ad0e9e35e80d909ae213c50d92290f4e20ac1bb87a50b52581c0328521024e051c3d19181111e1a541678e170a4a1be41eb87a90fa246f4890928f0122149c1d2859d22c6036426b806501e2286c06783a6a2c70c5494c946502fa00dc03845278706129c2938436874f01942908af52b26091c2cf83a72c26193a447c0d914ee51f49318a7c8df3135c06c8a1b24521e9c4158ae9134e2b421bbc84f143648a43d3882b0f4a440c09381470a42223c45788ad16062b6c06c84d700ca483c0789047133e446c15c82c9160a033453f952713921454a02869514521b341bb82fb27e6))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc72556539ca2079473056519a0634340f38d00ac9f1afc175964d89a61e52afdc30b2bf5105e39287fb0e421e34049860d082d592e26f869505a24a42b24c56d06ce4a0e941814aac8f127c07b559ba1fa0472243d59b090d4d5e01f9356ac8b48c42654419870a111c20c50f18d9e43c436d56438d821b6a8d3c691234d58fe348950b0d5d546e175951b0675566e3c8878924491e1e3c386ceaaa71abc3598a3305a94c7e1af83a28de74c7c379554580e2333aa96c2430179515e30586da957712ac9164a2d888228b255ac58b0b852ac627984ca95530d84aa24a8b80ca54b253dd55312930ba4aef487b819e413a3e5cabb0f9629ea2eac5d507c521e641594568f972aa454582eb0d7e21e443d959b1292040c55a85150f962ac428f84dd2c7e58f489a867722c2420c26b803d019a0344a8a87a70f5e20ac3b780f30672590606b82ff23ad58fe55482c7151558f63f5915f2b8958ee386876cab372aa44778a8aaae744d43f087eb1c2e457c88084a12a292aa655a8abb15520bfc50989492222040453d4abd82024442554d573157a1a44376862f155155ce55a8a1312922aec28a913314f54bee26f86b69553284c4a48aa9012603642ee8ab514f6182c26b959b020255ca54fc5430b122a5634186ae94272aec5098a95156245bc55a4a958a3e4d12509cab51576145453d86bf05f6284c17381450636410c06b84d723921e943d385a9220620ac3cb86cd25f62ac433b899f153e45ac54a563989be476a54ac065152954f6290953cac6f137c1e656358a4254dc205557f82b20554156525d8abe49722e4c5870b9255fa39ac73502e531860148c60ac6715bc3004659aa161962377c32701421bbc283850b086e131c0a15583a3a60884993452982ee14a43109582a37746ec8e45631a0fe174486581dcac5f09747e8562d85d20bd44ad562b8b8e01f4047909103a958a623e82588bcb040c2f24e659cca39541358e30ac4f340c0528c788eef1ddc0475625ac4a38c275cc1f31d71589672581eb1a05588e26596218762013c1ca561f85de451ab0ec27d1dad586e1338ee09dcb3b9413082771db13b96772826b1f791e2e01a878a82630e1422380930261586632a950aa457009c9dc90bf191d1f3e306844d0d7a48ac3e7920b8f12448490584a70dad0ac616786950561585e2f785e714b9585626b82aeac2756743f5560f86360d32b03c7870da1580e18d814506915076360810106225072afac6c1061e50c612794312365578e05083e2abb305dc94c95d9039549c624f9270abbf0c1419c55d185a25482ae5c2c7067d542e87486c3146d463e28a84d72ab2463a162c2c52a1557261168660866b0bd419a55bd828e3a42900c7652bea1c6c890849f2401545e1909516a25b0b1c26b912d0671552e06180d4a4b717e42ac514189aa0e1492d50738ade1ac2196d54b065a4502040d0730101177634886ec87c30f842ee850b01154fb623d847d0a02140c9f655b9ab7236e474582791ce956e6adc8db704e636f2adcc27104fe39f2ad9c4b7054e015aacbc26904da390a02cd47f1c89015e02c818500ae132aac9c0a91a05364e7338d93014e343a75fc011001201ba0f4cebf03d2081c0f88d10ab1b18e49e755818e6e1cfcabfc17300060752abec50b028555a6193862f01424d228c7c2c1231d4b8616092e0a2a713648a9553d85f64d12989c31b262552be28c94aeaa770c1436d4109821204eaa8bc0e50142544e0818142a1db43b424354f3819e43b43cb54d182da08da9b8ce9126e239caa5fc29904a5529ea53827504d23f12a53ce1504ba382aa42c18d033a3c5aa3fcdbf04d239caa3dd465109611ca131d47b04c637541328ee284c709ec1318e0aa8f73be470c82691f9151ce663839d1fed51b61c583caa8cb137c23943dd87ba10daa31c63d0c8640da849c60d26c507460e8909302e15176852821502c54ade3f5915f256d514e7cc8f23032a064c0c4901319924a3c77d5441a8823ec431d8faaa88318fc31e9024a86f19b412a542f8a420f5c2329516a777157c3cf83650eea1cca7edcfdb044208427edc03b214a088410a4d19889641da101c2031a3112a625084a907493f1ea4281dc81d7136425480eb07493f0e0c893ba9def17640ee4ee19dee3b847e3826f1f853bdea178ef704ba3f6aa17c25b297d4496297810322494f263d187af0eba1dbc1718339049a56f29c5c4ab0fdd4d8e3c49121082d4d8616390eea55f0c6434e84dd255d4c46a028682a5eb0824946825900325102947c03702d13bd60cf8fbe80eb01340d880749dd33b2477481951d65371e6e3826d1dd93b2e081813e8407080c76581f503ee35b2765c2031a9608047654203840608140fc8d429a333bd468c8d13040e3b2a68cc1fd1a313bd67688d1f03f63bd23eac59724f10a5e345829689c34fbc32d44138f9e1f543c4915f23f614e4270849d082549067168feb04ea3c228bfc47908fa1a0a495c45d2af91e3e34e86ee882f106420b84a72481106e225892b0f4658543c7412d825e04b425484ab09d613b420d917f0dbd4a360058009041207742a882588da70fc4369525d873a0d9291fc20b292148de0288055099613748f7522f85a60d42906d5ad161a117c599518b8612462ca13518f8602463a8fac249233a4b2a8cac2f50616) (ReplayFast.packedGroup 6 0x1e2426f850b293a23440a1860b0886487a3a5c52d0d221374a1f80d728ee2054066835906560d7423d81032846147c28686770d761d2cb02890b10fe1ed426b87508e971d2c43b84d7058e43aca8a474b85d60b0418090ff049e1d2c3a7875d0fce20e688a82e2902b0d64a03479589a60bd43ca4285907223dc47a8285116e23b426b95150f464484a1388710f5e1dbc3d285a90f2e4654475881509ba214a44cc2c714f520e647688990d220a1445b84d71072205447a86bf05d6463c438947709ba1e544754839850a23bc45b4667a6d6322412f82691dd90a1614295eb0ccd1e4e0df928e8ccf4afc43885490aaa0a1434188ed11d623d433e82cf06b2003c0678e131c3e0b2441c90c7119e0d8446e86671ba605ac18b82fb252a205407d87928ccf4afc43882cf050a23ac47a867d0a92155434180cf1c26007412c8666a57f0a14475928b11e923c606780db057a4afa142c89911da23d426e828511ee4f2c40a8a1510e2214e34a9476850b00742aa825911ea0bbc1428853228e21c2429c2cf06320d2a142c8ed11ea137414288710d2a51dc40a8899279623dca2792a711e10a1644c824f06b223d435f801d0aaa0a2412b82e711da145400785530036152417d851f2846214c0ee816b280a19dc15e80cd050a3aec3a785df25b551de29780e5287d513e476851522d21e9417d910310a654c444c44fd8a0613f426551c589aa47129b8c30316054cde9aa8168a56f130425d8117021e4272952c5fb28ed00c62ae839d00614a06110834aa49306eca474e0f8b8e383a8d1c0a71b4945f628a92b72425453606690ed81b649221eac385070e0f5262bc0a718ad3e0ea4786ae9e37350468b81e11a5d29b68af907694d3545424f922c94cb4574a1b908294bf0bfc9964a4d829a161c3db4a45a66e428a513c60d241528568d987f50eae2526187868b2271217e06d885e83a316140e84939867a21e68d1915290bf019426c82c110bb21e407b484f8fbe1f94037475b80ca43b20c5c18b1f0511d634a85bd05a21ada11cca65109e001442e80790596453411c847512720364a278a2688eb21744278005229a08e4534875b142a01e4165894909ae03940818461064a14e40a187af00c6024423a485d944e213c002875b142a0b4484b88ef1271213e513875b142a217c42e884f14da29345228a5786321a741678f1b0dd129363ad8a15109e29b434e83171272040406c84d7254e29a4aaf87a31c2e489c95a8a56909f1d6c50a83171272040406c84d710ba44cca0d83f50d820c4428985110e221e8c38e8a4d14be14e43af8439109e4a94940475ba6e229943ad8939057a45f29b8c75b12720c34513475b94ca0a243ad93712cea29b29b8c1032c1200140a2875b05fe04f42648ecb05124d44513930526e11d6eb048005028a1d6c345969314d91d6eb048005028a135cb498a6d0eb614e43d187532272289ab49c31f1d211d6e15e80db09ae483c22b844b148a293452b95850c16289c36e875b22715826b048301144d58268a68a69144e0ba4896c4612259557602e884aa273036c1279138a46b090cb04514d94ca0b1c91a8691229a45f48aa8938a46b29b453282c712922854826893906121a2c91a844b14ae46dc31180a1148a47a42278a4ca46b036c26b8539225a1e8c3d3875310560a5413292e0929329b453284d7246a24e4a8b8a57089614e43d7876f1292289a91aca65061645f28a7c3092302453a8dfd41b237d453e3b2914ea2fb135caae80cf14be147c06c91c701ee0174b4984dd2d1e48d48be807922a6291494dc5c1039945f626b80d9238e45f291ac4d72aba03648e380f700ba48f43ac85230d524a6c16982d1000a285419c8265246a0a42b49c0cd019e297c73bc4dd2105105e73b8e6c825b183420b80930259425e0728695212d43b616390eca3c30b1c8f0513d89b244f2b48c325293953de04894f68177024c223838501b202ec8a9568fa6aa4bba83cc15502a6071230bc4c50d1e185a3ead0790fa95a3618a834ead171a4c2d586b6ad131a4c34792978cc64a5c330568789ba4982b42c0cd0235436673490d91ce94976014925cad07005c00e80e9287d4b4633e80cf0f2e0af4968568189ba1ada78dc69109be16dc35b4f139e36067c78954f3858e53ca958c6910bba4ac4374567f8a0a0482b3ec323063a0b52b3dc03501a959e606d9152a1db033c876567789ae0b0e06d82c2aceb28541878a26ace7051418d8496a4db0c7c44b91550a1649b2b38d0e1145559be0a0813f0992142c98c528588ae4a123aac24f0ea959b606692e0890f033c243566b93424b822d0c55f073218ec2d08364acb7160c2d2965b0f71184e3cd86128b431de42d050b780260962149c1990b0a0e74014856527761e7c2f582928f7f077c0b145a18f7e1682018c031216d59a60ef906282eb01142c2819902e9599e2ef8e4aaccb077c01b8162acc7012c0375651aca216829e0c4831d2d42fe85f93c0acc3161439a565fa99a3bcc08e4e4d898a1aba717d65f1c5e0804726565f83de07ac71b565d83be533c08d565b8e621e7ab2cc57f03be13740b5851f26a9595e2bd871929193406b2b8d0103c233fab2bc1f703ca38baac8d5910b4d59562a8860689171c6497786832622122c9aa5653872e01c2b28c7bd0e79392eb28965303fe)) (q (ReplayFast.packedGroup 6 0xd8c2978103028a49b4811436381d20a1400d801701462034049840318cd0a2e1458849107a224c11e8833109a1e8c3c48e17070a112c51c836302062032426cd1911550d8e26a844b06c620343d387af10561c3c89e92e11256035c426886490670d64419483d88d24af241ac2b90d611ffe305860d0ffe22ba419c0cd102a033c44d481f8b3e46ba40ac51d28092016031952c8e430514b074649828a0d3a2a7c753227114a6124850f85d20cfa20cc09120d5104e191869d0a510d4e0f28d0e851714841ac835d2c1904c619290cf01ca55f2074c3530a1e04c407488c70a2a0a2c142844b23f61e8c70b841310d228ac40887b5050a0d4c28780e90262231c28a844b23f61e8c70b828b0826003c00b841909be01c443888b2883314548fd87a71056135c20c835906b60174032888f11651066823886888270b44a90909701ae2044080922685170a1422591fb0f5e1c3c007801700de20cc03189a310d2333c3c088c308e2091c26f80bd10a6024c40840e98826003c00b80e900e2143c14281310896155400e841905a62e4c18e95210e4211c412b806510d640447f1828b1f991066007801700e20a1422588050e41104e074850f0d22153c2a484b708321adc2098648900b019403188348827143c09880e90d22106425b86b7233219dc007801700e20a1422585bd08e2104c667831d207e1d441a587a50d7e145491146499726170a20cc0d701d20a14098844b0a1e0ae41698419001e005c0388285089614543a887208833504c9738834882711c439188d681d3143c348852d09be50fc209801d002e55e4376831f01d1104e28786910a5a137ca1f88b706b60d6400b800f051e01bc1e3846f0796167414281310c160c7437484f701ae112c20c8649103e201412384130c99192626b844b020255d220cc44b06b20d744298419122220fc93f87ca8833104c32485df08150a3e26f883c8263143c3488353050a003c2aa801d002e22fc098831f26321774285841904ae205426f828f00de20f61699290851f137c43b835906b6153c00b83cb0b8220f40c28063193233241478cb8916f137c1ac800f06b6449c2dd82d32cc60f2a40ac50f06a622fc142800f002e01c446a844700ca1c865c9881488330b3c94941318d2214b4985881b01b2040404981290e421f443c68131059e106446a84df258a592c35b8907107a167422691d08263206c06c810110ee5a0c18684df02622352413c3171425208e267923a8ea3019446c450f850a0d4c41385530aaa143c36387511045220e26c90ba90470d4c45f8823062e285443b482386a622fc142801b002e028c40d83110126442c43b83151b4d1d461ac844b0a2a44cc8fd86870f4a440c3a8917d226a205c33b94228ea3449428f81030a5e45f441183171175143e485801d0aaa09641428353104e0d642a9801b002e231c36384d71106143c27285130a22449447388ff0146183c1bb94050622024c5e48d8d019a1d44827825b1b1d220e26b844b001e007400d801723f626fc3d1942d0ea60c5c4a4887e904f243c48b844b0aa6155428a86c723f61e8c3d28e170b521e5c481851f224a209c439c101293d199e333936b04c209ac6e3486d8f46524a421c51b1215208e36a847b10fe408c28a92130a3e21ca404c31d06951ffe348930883d350440f447fd9dc21ff4b0e8ee48ffb3b841398ee48ea30d7423d874b8222426a343d24b2365183e007801d0036005ca1644a38cee49da20ac0d909450d4e3a58285104610543ff830506a6040488888b686a7210c16582b90d7e0bac404830506a61ff440d880509ae545415790f30f461e9c25586890d0e19dc89091bd1056431c36d87511026183c40f88f502ee16f4ab24843860a0bac35f945b0672443c40d876d093e56723ffc8ef104d10562aa874b0aa6208c36382eb050a4494287851f0a4243ec20a890f120623a48c79515087a220c3d788530e1e137c42188db27fa44c490180ed22811056142874b0aaa154c41186c7224a147c29082eb0d7e0d64182841511f6238c4cd887710a6137c46a8361064249ac08b8fec882b0c142aa85530d8e449428f90fb0a420bac35f83532a2a463c15787a30f4e1ebc34284ab094e1a243438789224246f4415876f0db61d4419c833b0c1e0ae447587ff11da21b4893843d07a621ac20a80ab11e923ae3d7876f06720b2c07287af0ede0ce415c87a30f12040c19090972792050c41b84eb29ed208e142874b0aa6155447788eb0d820c1441186c702064494287851f0a4243ec48588ff11ce411421e83d30f464b5c961878910fe129c190841501ca493a47bc2d1242123d61c28443238a03dc1d1855f05961e62476d1b30ea21f2a475c74b122d210e08182ff0602220c07288530286137c04888db2182210c46ec2d1212d1d46360860d0db51d2e477874b0ea2206c35f835909ae1454a8a87a5220644fc33b94230f2a205a404c00f003a006c00b88dd1012463c40d48dd85d60c0c08090db22220b0443b48cf8202441a45bc8ef10351d463a588ef10451d2e3488285001e005c3a8874b121621fca3b84df00e21ed446c844b10e3019440ac471199d1d2e142964f0e951ed634891548ea30a143a5964f06020b04142874b12160ba4898474b8e9623fc47d90fb0d22463ca8a88730f460394a3b90cf064a) (q (ReplayFast.packedGroup 6 0x36d67518e9507323a6a6d9c69125f512b623084ad207d1f8e230864e84cf099c6da87e320fa36ca6dad2bf04cf099c6db8e6b1b6a09bc1398e332a9239c26dbc25d04c2096c12f8e8b1c6e55246dc42679cea39a486c826504ce36dcaa48e7c9b6b39a473582711b692806aa487930d6127b64f68a010bce280a6d9c27b1cea38dc13a8db884f736cc71a827b1b6d36ce13782711b651f8e3f192c504fa09cc71a52c59cfa09bc72152c388c2115c4f44e6f9c7a39e412e8e6ea57f4af4adc907b0016523a95ec03b299a151c85152b38d221ba2949c68b0e3e1d5c89c52918a0e1b8c21b4f3d8a3a13748b04ed1861e4cb26a5cd1f1da23cf40f58d4a94d30cec3b2876d2242457c534528f84ba0984784504ba0965312942c113208549fe2158142a4ef49dc93f8f7b04ba3b4a93fc27704c23b1a93ecd3f04c2353a93bcf871d9209ac7b7471b82020c0c38d8338a4eb039419091d6a4e312ec83088288a6b13648de882b0a6a0e8a936c635279d493e2b2802f06c9492e72e8c810162342a924c561034a323a91dd17f0d5d479e28e91e6a45b03a499e8630a44715ec1078718a43f1b0c3629143268548069008e909cab3fc472a8fc8a2771b0c362913b2685395616e8f5a8de7395c3798e54a4273bbc12f8ee28e6b16142b08734a31355248c45211a2161f2a907c4dd23aa1a043575059a0b214ca7dec2bd1f79482e16694a2a4033f7c1a38ff0970704045c151ff859e47448bc51d58ae615c48b04edb84ea3b6a8e8c5710d6d471612f8e18a35f4514a4e5189a12a15fc9885141807605a288fc17705a25282888c24329d928f651e8604a20f1d743b250ff88fe58a287dca350ff61dbcb0850f38faa0ad2875d41724593ef61278fbca1831b041828339221e49c43b6437b876e0dea2f8c6390b8a0fc42f843b58a0211e42798a2f211a0ed4204503b832a4e9a2aec5830aba06a481d50a98b0e05c284dc1a9279942663bb8568a12f11f423c95f6a09f00dc0dd806ea04706f40b44fed88f211fc06a4f85872e01da23dc58908f53cd623c847f2cf5384e1ce8e1288f711f423d856f23a93cce25794989e5f14842044f1b83c635b278ac1df03ce1c6467441f19e2a3c6c69581f11a853c6e10381f31e693c566a58f3d03de3e42789d535281a07947a64ec1aa6a3e1268fcd1f03ee07fc0f28ec09a3f344468f81e11a6d34460f381f91a212fde0fb81ff17ed3bd6847954922c11c0613b962e80031ee43dd87310e0247fc000808e9ddb15dc8bf4b4588ba11845a24ee988f2521a770cf2f206a066466d4ecf89a24622252c4a50f453af622c846116851b9626286e5085d0fa61f48d7920360fb480f44298a5612e4214850c87d73f8c7ff827320590fa61f4902907d636121f4c3e907e235f23fec7fd1dca3b823fed61b0ff93ad62c3922a9a8b50e46a24eb39e363acc76481e51d793ace0fb81eb1e65340668096249d630b4412a4ea58122544a730c30b2401387e26495b29c2700a49dd48f589b2483a019c03311e9374e28992849b8f0c7cb374da9806659226c7c1f71de9208e289882286d315b41b44d8d841642a2421c5131085346614c825498c301746304075806e01d267dc0372491176e1069538811302242ed47db8a3a1f6a677d2b301d121be074886e940f11345034ced89ae4b8a644c4d728dd319e28c92129793135c8d54b9d86164f521b4c03306d12aa62a1854d0d2616c453dd6810d052866234911e9427040428a82eb2ac126fe1249455067a1394af6876c9347060415a49499bb207ac67549038a42147c1c048f58ada4ca40a548ed8ace323a064c0c920f523ae0fc81ff19fd23a6134826d1e1122de28e9524915f49f47dd41919dd607fc68b418b915e062c7748191032e3b3a457c8af1e26066c0d18f14915f3acc75881a91d69062e0c4818f0315229e2e890cc91374dd46ea48958aa21514341487182ae002400d80830215058e0b281630a8a00240ee486d99de33ec1308cec90d33a9443486390c7a3a8a434ce610c6a397a406c24b213205c2379c25d1c611bbe31786ee8c930774b334363864e18bc05086f2850b4c9c1298e6c825b113409640e9850a03a4451428b89aa48943c4886c850b0a2c074828506c619244558869101a2e74438888b060e21943c088ae90e32e4c457486990d2112c35e880d143241dc87b830b0f461e2444a927511262194962888a90d3024c406484d8a260f4c9c4920b0dae1e8c24f85329067194c6be80a71f55192623780170036028c142844b01d215242a98601112a22ac40688a70126179c6d4436385160d8c07488aa86c703a41ac800f06b6005c324846f06c6224c26f83c7078a170403746498c920a140748832907b137c1e54833912a222c42687a30f4e44848de882b1066226c267883d10ca214c26f889300ca2aa241ed4270f6a22ba419c35909ba147c429940510ca135cb36464981d2225428a80e9028a0c5c9368865115e1a2c9429615105e0bfc16986488fff0b1c077428b81d20a1400d801708960a2c4538363112620cc3d3882b107a028c406809308361ffc44581470492362a41ec4d709be0d641ad885310ca59dc41785c1079601748234833a0ee22aa1b1c285072e11c41cb844b001e005c0329544851703a4142800f08f6005c41e88930a420a2c445807100ca) (ReplayFast.packedGroup 6 0xd6c1ae8a9aa30f487c8c347df8fbe01c2a03c2c7179126fe1608307137d500e16391f4a4a7137434085b30d5d010e06c80428a3b10ec92943a78a3a0e9c965968ea20f441cb0b823889270c2424953fd8ede54a2427c479109d4fd612189faa7df018c16580f6a7ab0924a8253cf8c3e28da9e6d15315a94f2e34a82d121a943ce34a84dd08f20b4486390f2a34b443c19c84ab093e46929e4c4792a7e427a9ddc03f07914ea62649199036e1aba9d3c43101d14e2684e8602a6f308847f751bf861646fa9bad2a509c14dae349868f25494da6184830514f14d9e78d835d255203a29b1c5bb19214d0e25b933d89921aba996c5bb09be3242995c2d10c51419e2c9906688d70b04235532991ba256a985c0a12b454b2e2ff93a8a4b73fc41988fdca44b15e41e451ff80da071a8cec2c72339477e34e8325280505061938141264e03a40854141864e1bbc05084c90281470637686eb099255f28a1c327046916862c185a0a20b4414a8a4b418c5e03a48a14ab585762d021dcc57307722ad28dcd13d08be03aa5aacb5515f62d5456a8b55088a2baa89dc4df0d5d207e0bd91768eff0b048dc92e08dfb1f846cd4069903e01a437e877ea23b354467280af1af944662f58238a20f585c2f58b9a96af2e149128b56a19f1a4482cd39127f5403e16491de9f1f1ac4347868296b3117c5ac4e4b8b121ada70cc63b1f1d2dd67ee8e19238a09e483d900e96e7145435f82ef20b12d0618082e9049e2d0419b4b71a8361e8cad884a1093e46425b7c30516930bac4cc4b41a20e0b8a58bcb7125952b7e192913b219d17ce2f9925a953710dc0744a6dad121ac2524ca6d0fd52796224936292f317f432d48e1814208d2235c30909ae0ce4235899a81ff135c88e82c10926036c3fa87f91056457c07b80b70a7103f68e080fd16ea2b7c4708979062e2a6c187868b01fe2dba470cadf01fa2dd45b793cb16e5237e18881010d8244621f5c3eb1ffe3f8c13782711dfe5524710446b89c6556207fd61516e503f656f80fd12f203fc58b869116e62dbc47088df22162a6c18c8a57059e55e43748b410d8652842ca917723fe52ac828801300164a9c90592b513ca334c5a4846b00d2333a07ec0fd162e0c7c34886e90d86142c27b85dd11c2237c8bd8145096e371c0908a9f044a0bec8bb8a492722392a8e0cb1701fb03f45b9511985de50c25b8c2492a5503f617a80fd16e51506124919c81fb2dbc07e8b7501fe25e428a87b516e247d416082cb23822a6a07fcb6f09ae03fc70b87a32a2a2dca07fd0e315bd03f688c8b7280870b1c86e402581b20c2c35e91950cf219ec16387650ece1da488790dd1c2e57ec881882b093e1a2407e80ff2b8e366c4cf91ab0b8a010c0128540a5070bd44cc511995be0c1488c51c191ba279288cc2eb16de266626b95150f5e1dbc4cc4493a23a0b0424944e784860b2c031833b221e1da4255849f238103e69aa80f880c31af434580dd062644643f987f522061d5c36486cf2bba4caa02fc05f09ce018240fc4d900d2207a77ad3551dea523ca344369a5060da2947c2c7057a26c26f6cded1f0e09b47b751bb89ae46ea380d28f1d8e07e4380528f84ba09849bb4edfa51e3f1477182771fad3b1e68a8ec703fe3b7a8e2d30b04b64712985cfc904e2382a984ce451ce650dc8ae92fb9d5e0a046df528fa51e3bbc1358feaa5e74da49b352879b0609b46ac4ed79dae3e5cadb8d509e773cec6a481ef1f1d3d560f281fb1ea93b5e76b8f5b03f634f27accf1b04613d5e7ab8eef1daa069c6494f579eae32ec0cd8cae9eaf06849434f4f86b60d7421780e89e9352ec4a38957061e2642726c4b31c993b3e9fa865a8a2f145c7674f1b8c4603a49f74d3ba5e634ec6b881e51eb134ee0fd81e31a753b5e0f28d3183c635ca0f8c1f11a623b5c0f28f1a9daf34c47ab81fb1a6d34c60fe81ff03ce34c2611cc231b85394603c8e671c9239040ca908b1d4d3906ab38e669a3f3dbc76b81f91f81042e8e9810a9a1b599c72848eb9a3e23ac72081f71a19347e71895631a0507b668f81ec9e8b00dc9ef92ef0d61379e0f28deb1bf609846f64ddd83fe3cc26edcddb1bba3d3c1368f449bb7376c6f3825f1e91376e13c82611bb54b8e6ec81ff19d13d067a08d3b03fe3d9a909c2791ac9436686c81e503e637e286ccceb03ce33e238cc7190a8e5332789d4911d813b7676d928d02d53b067898ec085635a3c8b042ad8562436415687391d850ac634a86b10d6e1ce425b82b09d871a548cc82b49d7310949164d4b83c207dc69e4d2ba5c63b520f6cd4b03da081475c41ed9a2607b46954c319a4207947614c239cd6079c6e84c099dba30245da4c0da94e484c6ea4c09981207e4611825d18613026606825d18113b769f28edd17f32fe40ff8be89dbb09741028c229d933b2476e8ded04d23dba76ec27504ba37aa764cec91dba370a971cf4303d6354296dcfb7040a35425f5c26117d54b5e6918ed503ca3b12605c1ff18154b1613a8bb4832306447644eeb83fe3baa920d24123f347e413b82791ba947e670a82811ddd3b6e2a2854723f20772701c24f1f95372e6e58edb1c05372e12e825f1b954afe9bc8f5103ca359286cc1b321153a8e99c8cce9d1707b46fc4e6b9bca37640fc8dc09b7302dc0558ce29b6f4dcc0fc81f71b09)))) (q (q (ReplayFast.packedGroup 6 0x564492e4b459f2e496c1a58004947719548e547c79e3651e22b6c457168913562c285a50f3a5602039c56d1fee01cc6b991c1076e13522b6c0731ae647042b680371f2e103c80585f100e647041cb856d1ae63e5c207900b0ef60f0c802855f0f8e3d6c03e80a71b4a1ddc806863d0b0659449db47c7806e48fa3bdcf970ef335cc05a8ffe881f0e5c9ea85651b1e07fc3bc80b50e0e029c3e38fff00fa36942078f5a8c2740348f08f5a8adb47046b98073072e3be42b6861320163e5c05a8fff0786401430d819f0e5e1e7405393b51b4a40343bbc65326451c1e017877706c9184e77c802f072e4f546c782050ef21dec3e38707011e01f403d8f5b1b4a103c26ad3fd1ffd103e1e18225200a49b480640739ae63e5c8e080731fee00e42074073a3823e5c6b984d500e517c60ef949089ab00dc207c0a7070f455c6d24073a8d218cc0398d7323823e5c77c936d0ada03e4397879d016a3ffc32b8653200a40340cf85830b4503e677c814b0c36066c0c490051fba3c849e9829b0d5244aa039cd73238250e47ff946901f23e5c23691a3006e01249ac81bf00e503e6a3494391ae6470402e80f90432402c1f88f9703fe28ec26a86331ffe159423680a7271a103c6d287a7084a4d648de900d0b3a17142f883a50f860e1c3095469a87211cc7ff51cb8b12472aa1ccd7327fb02d47cb51cb837e472a302c1df0c094896300963324494f561f683f11ffe4d9e1db8ff680af1a9402b51e1844a36928e0ccc71f2e02c46b9518b89a6478261dc02521ae464c8ca49fd806e529243cd3d51666091c4e9480d864e18848e046fd8abe50e207cc0f90dfa30ec43c83211fe21c84a8b80e50206050c04d880d1f2e090c46e89fd060a270a406c2890c662c6459184411ffe11b47cb918b030e05dc2df8f21200a16149b3880ca317274c0318cc7078601bc8028037294521e661d80f910f241647f8918b27f736947cb80a71ae54da635e86c115f921e6746814510f14ad603192b4a6cf02346b9518b82723a3261dc0f90f6a1bf261cc2250cb51e46a3990048dfb1e4407c86fd06c630e45998afb17460c147f8832115f62e8c3608b3313361f2a61cc6fd18723ffca7b8459163130e61b186fd187611cca8b8c3928ca3a3482c8ff1026e476c9b38aff14f209248c58afca6cf1a149b386c10db24ff43fd53678d0a2ae4a94854f0ec941669b48aff06022ae261cd51710f32b245448a15166d1e462378fff0f222ddc2208b888f2311bc7ff84592a591bf60a28e8c81f303e4a6e43e781b60b0443c8338834f2b24544910b166903e69fd83e70dfa290c7cb94bb28de51a40d385bd0c5219dca8290591872506c90e87110f222a74549851709b2019406c8aaf01e2147c26e80f926cd5416893868520b2517c61c41a7834e449c2dd8685200a06a44e1945f13f9528e0cf8ef88dfb255c4c894a306960c5437e54a3859e51a41878946a7f72e4c1f341a780ee331c0d392b580ca27721dfc0cf09a60efa82cc2bd14f130e615e8ab88dfb28544a343e787ce1bf44c7898d12f6528c61c43e7a9ba1bf41f38ba116f211647ff8691256a11ba1f3c3e716ee2bec28d81010d7e105434892b517110f9e1f38ae10bce30e622c900b1ffe1a44a32905887cf30e4a82851b0bce4c5480587e109de1a449fd93910af251947fb83e71ffd5416a959504aa5b11bc5b3844d1ffd54ae348828f13ce54961238f96aa0b11cc5a1845f1ffd53de1248f96a9db146c6cd537192c2179c4b55119a9ee53b49b88b3a963f446458f830315cd53de4b48995060a2562a76c30b06222b2a940c31106162b3288cc30b06222b0a37ed1190bbe3e5c37e8d73016a029c0588fff1b4a331c23993230786403431e90048dfb2e8c5bb8afb131a2e8428d941b0df94466a6e900b25024462a51c98d0bce25ea940cd73042a08647cb80a7016236946639281209f01248275119a9462e8488c8b78a9bb051c74654c584423fc2848d091276d52ae32194a78ab65982a51d4a314c6179c52550c992b646cc4a54e8b8a8e4322735c5d90d8d308e6118e6b03c23a2a428c06509b246f441588509c6f07dc71b54a38bd217bc5bb549f891e4272a4cc6bd2c99524e0ff8d04a913064c75b4eeb83ee3baa4d1c5472ca91a7e34f89a2a90f521c2f485eb1639521e59c85ef1635056e0ad8282a8ef442c57f546f9fba51a6a448ff09397019403189caa227444c562485190a244f202fc44509b21a2c306838500bd109e21384caa8ab18c4212822ea4ff14bc93f54539efa09a476a4763994e02946cc41738b0e05cc3b18610a89f49ec10c543f9c8a09ac73949e58c1a2792509c3031425213621e884ca7530bd411c522b831a48aa982c4b7275149b62ad926c9a2307fc688524f89e659fa70fc4bd1c3d49261109304a43f0d6c90f4027804e49226c7c3f1249d229e10688a68c3715846c746158c36185430f80e90ab10f56abf94dc86af0d5c1ea4755861a1d52956c691255950e60cc965a8c2f1a4c30b46599e9e196243dc4d310f550c60c39452891715fc24552cd82ae560a62bd2cd2c4e02ac62b542d8b2e3d62636c0a718d947ce19191f2a82f0c9c8c3541189b203caa06c2c729f11bbe34e86ee9b4f3e640538da6a6cf0334910451da6aa084a1e9c3d30a391e662c18798a43f15242aa93669537) (ReplayFast.packedGroup 6 0xe9e2a583a6804b0bd401252bf83be4afa034c4d900d10ab616782aca35f0c8c8d752718d425a2291dc4af24753c5626092709a233c54688520b862a482a956c31d255930c697b8c309d6b063475a51d3814203a48e95567a5f2530c1014b7d9ba62df2ab2c5350f4d39861858e60a47348e48d953738896201296dc44b16294b5e0ef8d01298623aa6a5cdb725b64dca695cd2b1a964b5aa0cc1f719d139863b28e611c2e448427284e32831128617184a104c24cfa882c51522094cfe28a933eaac713743575535aa6a557c074533fac264cfa1d0c4dd07423cf21abc45d08ae2c1a03fc07f06ad55866b28f8903fe3fa2aafc62f29d555664ac964f130d4f066a893c11f6d121628d8484aa8b146cb0383f298db31b4632553f999631941f88cd6a7830fc47d051cf8d0a443a268c6c1234912161b084d10cfa473c2424dbf9b7e4f04757553989b2019422990d0aa6b0c8c8c3552d91de2b5a6d8cdb1014e3eeaa95c0a7016a36aa49fc8cd127d51e66ba9011016a3e62931c06524c5146628c9478aa5317a42f7897c8dbb1b6c36e86bd0d821a2c53e55278d820b921efc1d707bd4f6e9ed8234aa0b18b49a74f139e263acaa7bc10329ee005cacd54f78206566c95d8007002a012489b50e7889a439a859c3ad216535ee01a92de999b35ec66680b11f514e769408b3c9cb7086c10e8eca9a13565c73882811c6531f608893c898f331e472f81a51c61276672d8d09016231f248ec91d13b226e2030c51b00c14a065668a15151925b650a8a86927f24fc4b68a8e9a0b4a0459e4c7b98f6395c0588d04a5034a044b54b9da9d2593249fcb9d127d042e993810a927f4e7449f5193858e59e2274c785220613a211fc23f2326549aa76c30b187553762f394eca98b02847654c3b9876139402154a7889a4862a51c1df05f952464f088dd152d106606b8418a8f3146c07e4c53815e02d46294cdf8166337a660c06513c532fe65f8cc0887b150c21e526da0e620a4893443b88762c6221ec54b0c0d10ee21d844f087a2c2289dc4b3098a4e427f9c62f01d2055c9364da18d2244ea6ccc0c704a533067fc8cc1073a3fca670cce11b423662851c03721454e3e290938ea8e7137433f86ae8213037c08453a782060ca26b4c35b06ba4e9a670cd6919c151a611085dc9b3336640548f8c8e6b011c39a4d699a8602bc6b452bb80224aeaa1cc00b04a54a862de8c949b4302d40538da08efb14843be4d7180c6329a3b1c0370ec51de63bc811a9acf33c46b384831ae11dee3bd8ca71a8602cc7c646e5885e1b941c792a088772c3421d8b228f3746143cd46118c22166a839c57720e54ff67178d068f8700d43e14f8388b22dea3bcc1230206051a3b1ccd31f0517163bc876282e717140b94d8f873a363a9eac39708e54f4e02587dca76b00dca4753ab808a529a9b3c4dd09be4232922c4f724894cce238948b08e53fd626f80769d7b14844d64cc388be3af265fccc31fea0e7c65f4fbf80fa1c1a661c3990736330a76cc45308ae27726e4ce011db2097c6e44e0184ba09d470045a38b0a15842d193331f7d4d667748682a58f11e4b00526d8446461a883d10701f949862c285a28ec71d8c6a150a98cfe43523bdd0a90ef52a7e2a68591153d49762a68a9ea4b72aa435851e1966a472e544928b1655468e26f91a3007e137ca368037234547062979644a347523c8cb5137a46241aa85cd231028542a605b80b11ad1428615b86991e35095e3398256a1230b449304c6b8fae0aca5a2c69505a929ee04180a300a2428251dcb2d25162ce23aac0dd0ea923b68f78cd28f8747bc037479b8b364a823bdcc5f016a333a3bcc77918be029c6354779815602c4670472d820a0352382c6b1146e1a443618a7a80a30144051461189661aba2e4c139028d103e89b903c870f42242e440578b1e1ab402b419b857a1f2a0b3c39706f901d60f580748103171c0f9808080eb00b485c4073878601da001c77b2382000c0cd80370be2066c00191c1006e01cc6b983ff1fee00bc7cb83e502ce403447690050abe103c7ad807d011e1c1c38183970dea01d4790903b070d103e0b3900d1ae61e6c7cb41678336000c2bd91c1006e01cc6b983ff1fee00bc7cb83e501f23d6c105816703762d1411091a281f301f4848808e8007066c0398d7307fe3fdc8e08f9726da000c381872b01f1000e001900d033601cc9b68d7307fe3fdc0178f9707ca029c0478da500fa103a001c19b00e64db477c8d7307fe3fdc01791c11f2e0f9407c87270e5a1cc438280a7011e3694001807d1eb6087479081892755066e7cb819b0ef1103e1128f5a8337402c51d90050ab63e5c321819b238201cc1f28d7303fe103c308900d00ea3c840ca85850f8a3d6c3cdc2252345184680580732382066c51d8d73081e3e5c0ff90050c860f942e2858324da1f0c37d873121121e6c3a380751e42065481d85c9215218441258da51eb60c24a62440fa3823e5c20793669477066c3c991c091db0f0c51d47c58b8e184e963958083373e5c3bc900b1f2e3be403983e51ae608643098f2103364014321819f0f8a17142e3900d043e3d6a309c02d1f2e07e42b3807307ca062447687270e5e422437d8e0f0c25066e8e083c31df23e5c0fc804d27a606e403c819b1fba0a6c9c182628c27029cac686129b1f)) (q (ReplayFast.packedGroup 6 0x36ca2f918121ee228c44f871101260af48a98aeb14da2b52030c30d069a1b7c3ab80610e2d1d5e186834d07e91b7e186834d1e92584c1fa8a350fea1fdc3fc882b0f1a438436f8717942a255a36fc68b01b64644503960515d60af4a9793cc87eb51dc4c84061ac26237c0308ae0861b1fc41fa830d069a02ec17d887b06960bfc4cb868b12b61b0489c87590eae457c38b87f5207a59dc36f897f1246182c2de897890f7265c4c9903f0f46448486443f585f6135c43d80bb07e921ee186834d05f602ec3f8895d25160bbc4c58fbd09ba2992416c2ef29b90fd652f834a861b20b41a680bb024e4134af2824f061a0af47e283f510f520b61a682fb0176145426b904d22d22e0c3d382bd251620acae68af9019a147c26e916d286e20b243dcb05119e2e7a1a6c2fb069920be22b845d152120b606d82bd1fba52e40794809aa0e02ae63680ab016233923f8c2fb0176580a3e7c255286e19c43594721a97238522a7cf8f0d6d14ce1388e2c8833387c340937487eb387c12a437189be45621a6c0bb101106867808fe5034233521a2c45f0fe10c7e50a8a9286273df416d8f42852f144c28880fc825f033c8dd40bb85f61c8405d411f95fa2adc50a8ba481ef4bf455740bb86e2047c17d82b9059e02ec097829701ee263c4a589970a9e59da07bc0f7156e2e94a5d929281ef036403184d701ee1c4470b83f514562afa14bc18715fa29f44879431063d04be5c9811e8177047c1898b9301760bec16795b712ae268449e40bb859e0bec15c80bb2b7252eca1c40bb868a0b3c15c806301b202ecadc8aff29762b8453c834d15d6188c097871122a62b542dd92e8825f385c3a9812f052e0244a68434d81b2110490c94fb0e22127407b40bb857250bc2fe840314322bac05d8ad48627047c167818705f60ae418f834d05fe0c4ca1c8957127a374c4a94313869a0bfc16782b9172656e4031946f05de2bfc53c8313253e09948da431f8bfa556cb1a411f85f60ae416782d3063e10640a2953d023e26dc4e38a152636280a08fc1450206047c29987cb136a26cc26b92c30bce2dca299c1450f9e145426b92c30a664c6c3d19121236627b45b9411f935e270c4de80db191243bc066811f1381106618f837185f60b4c16782b906e227ec4db89c71246036c080830d22e628ac43d80cd0e3e385c4fa882b0f46454c81e89e1233e27aa1b8c2d3059e0dc44da89212216270a1b8c2cf05a60ae4adb8515135e246c41795ef105a036c945904d019a4b9c4e089c9281226ec18e8371230d0c7e9a6831f028a0b3c17d841915fa2adc50a931b174910669a6831f2a7a051416782b9144e2a8420c9412944f0bec167934d028a54f418f890f142a4c6c5bf490f944e29f218fd34d05f62df418f82cf0f9e21d443b92fd2ce62aba3e7d601142a4b44487890d2ce62e6218fcb7d269a54f457d8ae108b2179c1238145063e2bfc3e7831b298a2baa18fc31f22b6371c2ee90cf264640a25bed34d2a7a051416782fb05722df43e58ed105de5492768ca7328e6106620c910c96fb4d34a9e82cf05f6574c26b96092c023b445be5601863e4d44b0f55d38a2a54f4ae99610a637040c98d8120a863256c57e8dd308062b929a6c2cf05724d341a2960128621f2c55b9607129550c615c961501b65834a1895fb131d50c615c8a2b061a1c7ca18875702da093c148560dabf62bf2b00c345059e0bec15c96010f9656dc49e960714f15806adb960115f625642019610ac035804b068957048e52ec7cc560181b61a4495984f72bf6228c44f9605241e461aaf2c95b15fa413458255b785de000a9a6c2cf05f60ae49a687cb2c2a580418e96132bca145429095b7260e587aadbd5b712b158564c98ba116020c348e39676ac27263457d88df174557963e585152c222e0c50a95e4ac23374c571560f931e2bf490e8ba4ac1b036cafd534dac020bfc123934cac131454ae9560781b257eab02d28b15e5580617d834cabf7135c03191e3207d57be4e195cd123550e6177946ea4af19dc92b5307a2ba4c1c129497d88ae25f2522d43914891d56360868b0ea94a4e9498a2aa7034e047e55489830e399c7248e4103264ed4643534da69a3e622a7c711061e1a2c2a749a189ae59dc4d09514990709947be4c7998f2320c63b81ab1c7d5216afd95ef290a5222664cf99199202c46ba4ccb99b6332c2418c74abf757bc6498189193157be65794851da957b61ff8218a8c34a54af7803b0421504ea3987ca96ff2afc6e98b7ea21b144c886514ba8c22f22886c45728250c4e06e8313221a452aaf2c9952ba62532641cc79033e067464155b98a2a56de03195b280c3179c03055b389ae03648f19168ab5f135c06c95e522d1292652494dcab3b172c318559789ae44124bec46112f9553eaa791c88fe3091c3f84a6d88ce449c2dd8a6cab231174ad7558da0220b647b1558388962c929b7d36f1ce5042e18d810a9f4f18d47d351598d264562abecc872aeb399ca65c0b11a1d41268248258a8e7018c12384aca89f017425652f788ba214292dd08f289d292622a8a48944f374c57245a3887e289a0c7c18f0b45015e0db8056a47716c492d40f983ca03e207fc30901fd487e25d923a9a2307fc688437ba9960dea700c26f1c0142a634794729c3f1a3c85444c38986387a2a5c557243d) (q (ReplayFast.packedGroup 6 0x1c448b684118cee104411c437784721c44157837709ae20b419d851f2a2a1e9c41584dd05621fdc42d867722da4584066811306be403c3fe92f700f224b486390c50d1e1be23fbc2af06ee1c4426b95150f4e20ac0a382cf05a61fdc493485b8e220abc1bb84d70823269c49443778472216c00283770cee1c4428a86bd09ae413488282e7148610421bbc7110daa0ddc416833b0a3e13748b680cd284600f435e871104e2573403182b900f24934358486580ca09c242dc2af2bf9213ea8a8238908b145411c42af855e0c5c416833b10b61fc60a28103262603a4b3942af855e08e4002871109ae1454a8a87a52206213c38884d72a2a1ebc387876f105a0cec26e80050a3e508c8b68359007a0334068884527961fc2422c71109ae54543d19121284e1e9c4158103108a0b1c17a89992c8203ca157c0050e22135c416833b0d820c1426e823927521454157910521821a1433b82b90d65216e4238a1510891fc603c80e5000a1c441659459067a0bfca8b9513143e024422587f090b30b1c067931c90af4ea419f4855899e14448e487a71056462a416c711208a1e942d487970471104620887108fef0b0c03c4711905a1c440028a2306021fdc508482d8e22001451182e90fee0b1c508833901b6093c3b287690ea620ac89c9153093e29043bf80cd019e0cec84282fd286e3f223fbc711000a20b43fb89348e23288c42a8145126a215c533921d0e22284242bc239144621540a28935065602e442c885b22164abc508485590aa284411c8a23049e4b4419d851f09ba0ac498448558472216442d8317126a03643888a6714ae4abc52092630675213e33b91288fef0c5c0028a23058e08e417586bf06560bf44278a67060a443c19c84ab0ece1da4881882b18ce0cec26e91a5019a420c33b950322a61fdc525484f8d2a0bac42c885b25fa0cec28f884f241e2b7a427c4dd0a3e1a5429788551efe0b4403c884f1ae121561248a62905b23bc51147f7a33e2902388c71106761fdca4c82388fef1c4419580b9059e0b9ca3847118e2208e41778a228e23137406c8711000a0c2c16390dd067213942768767234a440c06690830cee44a411c4711944608e4167869501b25074a0d945f049a1c443f0849f0fee19dc33f90d70a36292c4168815019a03cc164920b00f120b626e851f0562124460647f789ba45e238dc51505d61c6a171c4e509c60b8a3fad195047114a6032938d08ba559219dc33b14b5106e22585390f5e1c3c46e87f08677288420d89330676001418b8a0f0a5228545304529883624cc19d8005062e283c26b82392a2a1e9c41582c300f20b4c20d893322f612dc42b885525590cee26b841b12660cec17f8301060a283c53080e52a2e544c528809108961e3429c87af0e1e1fc420982c70a5229723f8c07928b24ae219dc4d706761d943b6912122be40f481f938d0a72472407e8a5d147e112c2718a5129ce5614a2b8a6086770ba420d893306720cec160945911ba283a3c6c7650eda1e248af93a2883708e4529878d000a1fc450795790c16106c8b18a508fe31e345108289049e02e4739860926111e365108303157a08e2392c7250ead065e0cb92608acf159c75a4183830653923acd4411f7240cc323902a8c6f1d647d18fad0c6e3eba3acc7590c8218ec7d947599f4e3e923abcc970c7e191481747258c7a191c813443bab2210ea390c1e319d2120c699471f83f607bc6ec84831e6d0d4e1a98e528e3b09ac71a4717840e3eda36fcd031a0e07d467f46dd84ee3aba2b6c1f31e850ac683182b08a2f38bc9be93fc84e3135c28a95af2b6609c413c910488eb13d4a9b441595fe2ae49688b98881f1e5c07e43f5a36210da1d2cdff1c0209c412d8dc487471a4c725435196ea4714390430d8ada0c321a6c4dd08e90d260c3806314350c366618b5b08a62dda17dd2b5143504b65ca92fd15f502ee57592fd1701018605d82fb25120182049c0851dd101863f88061069a0bec05d8093156e252c0968aa106960bfc81e87a31c2e4f8453e412d85f602ec1bb8350812701841a682fb0176024c55c8875128e21dc35e80d9025a0d2c17f8a7902024f8438e871f0ebe20ac1868a9d0a3610545538a6d11062a4a186ca7901760bec1a582ff0bfa08540e782ef05c904b60308093069a2ae435e89470f9604b454e8a7928361f84416412d928e036455c8f4914f204b4080945f27c2506c553849f0e3a1c94388875f0ff61b74305958521762a4a049c06105f602ec28a830d0d7a135ca8a87a30f4a1e9c89085a9237a20ac049834b06a20bfc15786db0d0a12ac253860b224e0d244a0845d00ca0e9489e83a30b3a03341af86b112f2502433b89430a2e25121a4c4d7226651f453884032b5e117453980cd07460d7c1b0940914ed024e26b95150f4a440c3d385150f961184049893d25fa0bbc89a894529ba19dc28f84dd128645ac8b0917112820d7c066885081271f2c26b95150f461e2470b86bd16e2281c53a886510c61f2c3d285a905f602ec3cb93a114ee177c2f3851f14e6100c8f3811b042a0d24a218463289a088c049430d80c20d3417d80bb129a0d2c1a882ff06ee29fc551840f27c101863f8830d069a583c3f88060812708849994061861a0bec05d834b05fe01844ab82bd287101861a6830d00c20fd435e80bb0d16) (ReplayFast.packedGroup 6 0xd6440a80cd042e231c3a887fe842f145410b435b80360d6c45a88e706bb145416382f523e90d6e26b95b10f4e20ac00e801b06b20d6c46388ff28120b1c0668bc91912183c429887e86b7210c26b95b10f521f443d7870f0f4a440c230801d00360d642f38217117609243f1864b0b3a182c54d8091017a557419d421786b2508c33b86c90d961afc10b888a869b03a41ac835d0a424b4a00ec4df09ba006c00e88bf117622cc28887b10f4a16a4076c797118d007626f801d11ae137447e89070a221ec43d285a90f2e244200ec4df09ba006c074835b049203b40a3833b069a235423090450f521f4400e94210bbe4aac325401d801e00742ab946523a635a21a6c4df003603b40a3800f002e01c425b806508be0d34a328cce869b155c007801d0a4244948e980e906ba154c2aa835b086e544c37186c6867703a41ae835b11a223ec032845f207e12b43d480910fa210dc6b4860b08e6192c2ef942081db0924007801709be01c426e80ed0d722342076c00f002e137c038833b0cee1aaca6b8c871cfe235407687c086771374af583591b7d0c6635e8492862f0b9c81f87af0ede5032171c22503e109eea8b814680ff006c00785530a92180c0b582fd0405006e030800f003a006c00b807f27d60184002800f0a9205ac0f6407f80c2154c2a4860700fe180a11cc02f01f1085e17482f51155080e101800483e307c410ac215000907a6194893f1d2102e614b91fa80ff03a423286231e9d01e610b81e90009015e180824f06721d943b6875d22be0b8c8e440058632001438880b90472145413d84d72a2a1e8c3d287a70b52440c8de87970676147c26e82b100ae218451483770d7e44d415c82c9057a577433b86790cf609dc03c8a172106508c1a68695062e431c0898a6b295a3aa449d8a47240a2f6467f85e109de116c03f83a080af02e411c87112a2a1e8c70b82e70d22015c33b933f220a211c42484ed0d764abc3749319140a0bfc8fe892880af1a4429684dd08f202e48d686af22f20d1c16980571ca10dde11c871109ae54543d285a90f2e0cec3d3882b2206145413d8a29226a19dc84180cd2b9a03cc49d80db062e285a18cd10901710abe28a9572817308e438884d72a2a1e942d482af01720ddc00284130a3e4a9c34e831909ba0b3c2ee9163241e0e8cabf86272459104e13d80b906ee0014514823904f60c5c49d80d902021c4426b95150f46385c094809110e6296435f841310ca291a209c71104f6415c5278457285652b45b9437788260ddc38884d704720b1c20dc7ab2a29104e37c80d906ee1c4426b8523238e104c05c43778172106c18183770f4e1ebc415876f082709ec514871109ae03649f780790826289416393a929f1106e37c871109ae106c28789372b621ebc3b7823905d65032287c27b12761e0405c441b85fe1c4405c80e52a26024426b827b0a1e545c20d8a588a1f1c4405c84d70a1e08e4a8a82eb0f5e1dbc3c6882d067d1e3620994588a1f02e43fa850f11ba5162287c2ff0e220394a898091108a545c52a844b0f1a143a422c71109ae56c43d7876f0a1d1fd641680b88df302e413d8a2912521fd437c882d85720b2c94e91de8feb09ec51494590492104c51246f986ee1ebc3b7885686ef1c4426b884e81731c4405c8377028e001437c84d7047254543d3882b2d0a4b823efc51f0f9a420a1bbc71109ae0ddc3b6915f109d0dde1bb80b9000a1be43888239231e0b049d494f90f6a289237cca0506ee02e4002871109ae08e428a951505d61e8c70b90e3124e1c443da94030f950dde05c827b142e09ec00282c10e22036c37c8a4f19da03343bc851f06ed1be613d800505821c4406d88f5148e135c11c95150f4e20ac97080cd233e4a2c19d43778e22135c478833a85871e9c415828f81b6499205cc82d0676147c05c84dd1d1a4c1c15892e51ce502e638884d704f60a3c05c8a17140a04042018a0b2af6458c50640b9865602e438884d704f6100c1bb91a10a721e8c3d38e17105628ac1618a291092211c03c84dd0df10dde388827b09b60ddc81e8dd30f4601e470b8a2b1452212442386f985a64ab21bbc711143a2e0c11c428f828a0cac05c827b0e2224a449d892701b61a4415e88f5125a0a3c03c910d125e5654b0f8238855f1e5c19d427b84f60abc1bb871084f720b419d851f09ba09ec33b916d019a1be415882af0e220b3c11c85152b9a56bc164805d2ad601e213dc2af0e2209ec1bbc37700f20b2403188452b650dde11c86f905a60abc388904d105a0cec28f84dd05621af4138805d00ca4a6c504427b8e22135c37c882d0676147c26e82b1055e0ddc16782390d7a545488287a704f620ac06691ab04de391237cc2af0e22001473087f4882339841858338855f0abc416833b0e22135c208892d00ca4e343d287a7220620ac82389270df208e406685150d7a03bc80787df2bba01e41a694288df31c4426b882d0676137437c47df855e24bc38884d7082224b4032938d0f4e20ac823892708ba0ddc416833b0a3e11e4428900f06be0da479e940509ba1a5497880d318ee2f6c3ef44118e22135c157882d0676216c497841122d5216e157882d0676136c38884d70a2640f43d287a7220620ac37c80cd201e01e43fb8927218e19dc11c913512511fde15e8c888df30abc416833b0a3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36487788b909ba420c33b84d70743269c443414989ae23140a9815905720af41d0866710ce0b9c33b957f05fe4fcc882401b80360e9400684130292148c5b7880a8293003420984d100360e9417381490a461454412850f0a91104e093801b019a0e942688149001a044c088854b082649a41638b6f0836143c440454b803603341d2800d231e104a157c18f1e31006e1d284d105ce0034157854b0d7a1454173815702a6135c8e491050f4a19dc8818d9b0bbe006c109c2130009152e28a84d723921e942d4879712020e8c99f88ac8a93135c163912e8837135c20d42af801a05241d282af0a1e134417389988a1f143c3da880a8a1f0c043da8781100d0abe0ac8153001a0e94157850f05fe0c2c45681490a831a44820450f801a1344249c2e709250e96454800d11de0e9441044d18a8222a426888ef104113462a088a90a1e0334174854910fa1a5425280e52aa2245416382ff09a115261748159228d1506006850f019a104c17a815302b2135c99f867706b24b52209c2f5058e135ca8a87a70f5e20ac3b780f325c20ce406b886305fe104a291c0cd058e5732287c15302b2098a249c2c7092513be19082b68507044c748414985060bd400685150292500c45244ad8a2a47d2249c339247a1db2141c8a9029300341418149074b0ba426b82c700ae21f425280e506422454aa886c1060a473a0a4c283001a0bac28a84d7231e0b1ca8a90c10f5e05243b784a52b9609243e5428391de0a0a157c71b05720bac157867704c209dc7728667022638ca141c00d104258b440e82c709ae463ca8a841b100e1ebc17f957f0ede0b441628802831b3914739826b1d5d052648982e909ae015c44080e50d2a554417f912c81eb1504ad8400d801a124c256881901ea09243da890481eb00341a68493095a206444f8909094a21d4180824f0d7e0e94163880102922ad419b84e50eca1d9c3b487530eba1d34881882b05220b7c633913f0d9e23e433b86790cf6171c28f84dd22da575c06680db22722414141849f0d1a54c407a87b7031a1cbc9cf44ad91de227a252c69d02aa056419280e5056d0e860a981590741124e1a688bc87430e846ff446585d246fa209c6952aa10e9617a8908874719dc73b435b91d2226a00dc15702a6056400d435982260d62006c90d12120d3445e95f306b621d40a9800d02aa0054168883b00de52121d0c15302b20dde1d28dc886b70d3445e890905ea0d6c43a82c72afe227c86d832110310d6e1a68159117a0aec44f824f1f890d660ab815329824be4002434d80c2001419dc15702a634aa10bc091100903b600781570f6503a69b281f080f736c46c4401da78222bc07e401b98463aec1368f02802f01846a58004801f003c00d801d069a0cec46a400f803a152c00e834d003601ec459845d00ca03b428a800f002e01c40748359028e204463f8c812b5e1194066940927fd01ee10b801b001e005c00e834d00e201ec2a5814729ae204a10bc01b042e00741a688db0677003c00b807106ee535a10bc0ed0a2a003c00b801d069a01c400d85550aae1524677861508722a6c2ee809105fe17248fd87a31c2e571c10b94d71026224c2f2918f10d503b6076800f002e00741a68071003615542ab8549122e236430a94d7153617242ee40ed801e005c00e834d00e203a4076846511b21d4422e8cce81db03b41ac833b09ba183c4738853281221fc06687f686770cec26b829723921e9c415801d069a0d6c465885901f90d6e076801d06b6152c40b435b801e005c00e834d00e2006c1ac835b00ca0d8463f83778a96051a1adc01d11b20d36074835926590cee076801d0036085e2a5881081db006c463807b89ae0c2c91e93f30ff21b6c3058f4f153610e404884a50a71007600d8359003a01ec4618907067603b4121883f042e239481e87a710560d342e0884b00ba0d6c47e80cf0ffd0d6e1ac9409019a1ffa1a6c907001e005c03884731232235a10bc07b0036230c483833b069a508446b85df1222019483b87a52206085ca7988fc8677115c22e88e5069a235a076c07b120e006c461891120ee01fe3d782c705ea466a03dc33b09a60d6c23095b10f4a1ea42d487d101da177c03f807b0c960d343058a9b012212b43cb875080ff0d6c19d84d32b621e942d4801b00fd03b61ad833b09a656c43d285a90036508403d807f849203b203dc35b0676134cad887af0e1e1444230807f03be0ddc1d0860b2a9e156c1d180bf017a024403d8d6908e60e5c24987070825124e1f88413819e48ca1d1c35b08c20cec26985110742182caa7859d06ee00741ac805d00ca212c46585e711b10e861bb835b003a0d647a78a9b08e60244256947300ba212c2e088370bce21021bbc35b0676134cad887a90fa211841ac87e30c9616743058f4f153651ec048944e86b7006c1ac88bf04920d6c1d0942106ee238c3f587e908b21c343e8864f0c9616743058f4f1536437ca3d43a1803622fc12483a110ee228c2a985490602217c46a834d0c010e8600d88bf003a214c40d88ef11450dde00d88bf2842238c48585d311450d6e2ef942111c6179c485433b80360d6419d88bf11f6242ca11851f0cee0b1c17a94f90ece440c365944b0bbe4084471433b8036135cad887a50f4e440c415835b28420d342ef83771176092419d43778036) (ReplayFast.packedGroup 6 0x26340308afb062a0b9c0968ba3062250747489201049a0ab40898dca825b0a143f887cb174204b4482882c8fe30a1457d8ba1120a4b445ca87f1117120e618e88588eff134c067877e850b22b45d18b3317420bd445a87cb057622cc57d86bf049e22ec45e898d064e04b4142833909ba044c3b2876721061d748818677107122f645a87cb15f6442c5d048bb916a1f2c57d8ba1117222d43e588ad174622cc5998ba105ea0c9c7f848b9a216263245acafb115a2e8c5d08905064622d44c680e52a2604b404a809b103a215e26e8857210522d64778b3291672ccc1808afa915f474c43b48ad97422ccc45682f5000522b65998afb11de28544c687cb06422bec50a87cb16660c14163936905ce3f7c16884e713f122ae17682f9160122a67d48df505023b32452c8290d69228e39082651bb207bc675489f84ca33a2390c7211a7e078c696472183f607bc798471f9a761c7c6f78d6703ca377c2418f528e3f1c7c3908d44913701844758004870f1cc41c3488b80c2222c00248938bae068a445c67b1ba91f7e10f865e801f003c3ef4419801e1062441c00f2905042e007810a8f37003c3cd4881801e49b2372c00f0dc91df6007877c903f003c40f487f801e4d7a43ec00f18d521ee00791c090ef003c89b4875801e42e2439c00f282d21ae007936a90cb003c96545f3801e17ca414c00f1051218e007927490c3003c78a485b801e475a34dc00f0d352166007918690af003c8d74853801e49c2428c00f2549185e0078616909f003c9584849801e4a5a423c00f2289211600792309087003c9664841801e553241fc00f2c7d20ee00791a6906f003ca854831801e5862270c00f09c120b600792ae8b6f003c2db4825801e548a410c00f2b850f5600783d4903b003ca2647d7801e1f5a40dc00f27f120660078a32824b003c0924497801e125a312c00f0c491f3600787cc902f003c8744813801e46122acc00f22ed150e0079086879f003c82f41ad801e0f3a0d1c00f0ab1007e007801e834306840d681a3034a32ea0d6c1ad1ddd08161029376830b003c34d85430a8a18847e381dd00220612408c16301d1080e10c8202901f1f2c54685e71505202e164928e8fa7003c28f847924421f4c82f4807961e2c3459184451665200e0a3811c900330d4600827517ad1ffe2bb85268f6f1edc61a47f98ff22fbc619826b18311fe63fc8beb17f51fe612e827718491fd6776949f2bc1123e76f95e10d4e123c9e487e9986a300412e8c2a8f6f300413b8c508f1b3bfc13b902c8dbb39fc36e8e448ec350646ec45cd8ec22ed220dcddb083618221d3c3a71ac609ac6a943a784ba09dc6ad4343801e01847458017000a00341a192472bc213742e585cd0ba20e9c69545cf8a1a26b429686308687173c1a1834f022649023b6cc01178e07dc60b4343802e018429085cf1d1600141a18d2b0bb61db408e45cf80c2005c6c6857b0c0617342e7878c8f673db46f484831ec11e3603080050f1a4f8c290850d021e0d4e1a98e668f1b301460a81e517891db6a668ede8ec307945f44649a58a2ec2166d2f31d923acc12e825f0599106e13c826d083518266f3886c8bd714ac23783a5188d1786007968b25490bf600282fd25f1148e0078551001a5784a2687aa86372edc5f281f718050b366e081e519cd021e043899c802f1db418d8017059a5a3200bc6490f1a018400b9063297a0014aab8163291a1edc883431b8f1a0184002876d2cce0c6c030801705a6058a18dc061000a1e342f085eb049e005c30486490eda52f4173834f05fe1ecc0e782df06361d84b3885228f6701840028ec10f66079c0f9927c8a4754a429147e3a926395a3dbc7b71e820d3424192e28f6f079c0f98d448f631ec43d9825f1a2237623d9cddd1a591ec686c81e703e6097c69f46498eda005c3c6806125e24bbc831857f0012018400287ab0c911e363b694bd1d551c46760878d04be1c423d5c55128121a0a386c70d0f563f041368fe68f571c3413c825f1fa11e367bc8d5903ca3d1a380c7011c511db600b94bd0eda0d1c7f48061022638a413c825f20721ce47e9476d868e0d0c00b8061000a1db415e82ad0bd51db66b281ff1f111d4612f8d588e2343646f2470d9c4e381c1308e108e03097c7e946f99d8e3de40fb8d588bd71f2c2f585e915411ae6239830d1b991a3626e94092166488233dd3251f15143e9f28bc0840b143c1028fb503ee143a33cc4f109fe0472307c74b17f22ed200bd4bd002d1786a248ae30bd22b922e9cbf317ea14322abcdd103fe3e2a2aac50d1e6612ec8e8917e8aa72f9c5fb8bb28a970d1c4754523932617ac4bf450f9b0607e46a744d1a4ee1c0468f8eeb1ac609ac68b441ba6f63dba1d2c413074a11042258b768827113422c846116cd0e965c4845716d10e8678581ff1a490d367cf8d328567003494281c98196474a0aacc3126023b4a0a4c0352ad9006e0079553001b0d3400d8149101e003426b88c50392055406788b909ba420c33b83a08393006c1a68149101e003446280cd02ab135ca8a87a30f4e4484415815521da219a0aac15502b21a5425280e511920accaa882b905fe2aec079414980360d3400688c50a2a054c0aa8149019a45a4ae695af0f4e0ae4164805d237a20ac41881c90b3a16f42e088c1237222c20a4c8c50292)) (q (ReplayFast.packedGroup 6 0x2c649b4951713362a723c1c061087204ec0d3862305ce18b430585df001a0f5c4328521080a1e0c59a8b37159253a4403896729c6237c36d8a890fe6440c3658c670cee2cac854916b279642ba403d2c124191e0e1eb878325820284218839124be20223c1c0430c16177c173898f12ae2644a4d83050db61fcc88186cf0d96319c2728677130a57d470f90a922d6251c16890ae8d8b04ec311833788ae1164096413b834e182c2ef806102760cdc22b92db08960b9c22b8b6b16da2b7428a86bd0f050cde0d3813b0d8a182c2ef82e700c204b4328833708822c8c5c58aeb171a146ca4d8783860a43c219bc43905ce2dec5708b1926d20c1436d94790ff657243b7911d058e02d419b46c58b9618cca5986308277069c2fe80610c16177c173813b025a1c4c9cd85150d9e1f84890844b164a2bb4a9d8b908277069c2e585fd0c62018418a820d0f0608b42c985910a9a00343aa86c50642095408195bb100e497434184b70276044c12489068f07069c2e585fd0c62018410693db0d8a025403086c50b2616440068783100f11e426e88b710f51f8e490804313a51e0e230844d017702ec5c5475588c21134591471388962e3a22dd5591325069e310862f034e0c542bb856f1b422cfa0d3c6210c5e0034030953510e6116c38981a71596484459c41a7834e11245938ac522162a12389c96712c611244b4445b80c218bc310800d10e6010c22d86c588c2185622684e888b704b422589828887201c021845b025a25cc221898288b7116c274844512e1116e22d844912dd13a64c080431645124e4bd804316310e8e3f18e7a808723bc021432b85ce52ba18bc51f128104a6173923481bb1d943b38e172242440c88a90ea808704a4021831709d2037400682e7058e10441958b0514fa2b94289914b019a215a195c493058e135c19580dd024e003417395cd019a0e8c30a91190f961374a0490830cee15f433f91050d76209230ac0dd065600342f38b1f10ae29ca1d1d5c50f4a440c16395cd019a0b9c1d186ca89d30c5c021832b02520b9c408829728050c5e021832b0252049c24982ff062e446430a8810893b135c07a404382520b9c57e812d01b20b1c9b08af3093a010c19c84e509da1d9c3b489a9220620ac2f386cd15c219dcae7916b019a504456a449d86562bf406c936115e6147c23c82c7025a037453c800d05ce0bfca71852d09ba1b143c7860b0c5e211c575942322da0d7c01e80cd0e961274570916b07b62b545aa87d700d243cc4e1449d8bce10fc3c184e9093a1c4c07946c58d3a0b9c35d86c30c2a2b8428d85e70d9e1fb43b782c5223e270a30ac00d0fb62162094c615065604a4a7186c4825318543aa832b2946049c00682e709260c2c4668b0509ae036416388552b8a573457c87a3019a137470b9409210619dc2be867f220a3c6c2768129012208dc11a818103b2068a3aac2ff09261b161738aff113a228461d8afc8c2b0caca51878101ba0cac53c861510aa29da30ac00d0d22445c36188170d8a13dc26e920f1d12156430a82d502f61e6c471838b071e11b433040dd928623bc49b8afd057603748778af30eaa0c1c144812706560b9c4a5812d049224e4a7c804315aa1d9427294a713522bac2f3958715c1252e0a384dd0d220034aeb911724a619fc36285590c2a205cb4584e105aa0834107817b1f2a071c119879b01a60e2c8ab483f8c4220fa3aac2bb05ce252c3aa84112be62bf24a5c94315fe442c5d2494385ce55ba4a0c4dd0f9a420a49dd2f302aa09b41358dc2926f0caca514935865208da0aec15d0a0e4f3a499c00d041a5664428492f89ae2ab2496c7ab03b924a6301840a924f034c23c881d10ee015443d491789ba420c48ac11324d5244e08980d123a641aa45bc0d3116d24461c2931e921f156c2c281990b4902966dc8ce3014a351a47ec5d703b91d5e2bd88fc8c9f193c64585388e4b3d047da81f31a9d18de31b87250c861d5a486c829258d242e11188749213357467e826d1b11241e6fe8f7d04da3eea482c10313392406822867d29e92046565885515e9077e0ef881091ff077c76e418583be061247ec1df215917860ef89a2800b178400240e983be03a217ec1df05f90f7e1ef800491f7077cab342b183be0ac220cc419000923e6a30800491e357b4002406180c20012474d25b000910f60ef843c91cf077c78948e583be3a2a471c9790009147628e800490d721ac002486590ca001246dc1df271123660ef8eda91af077caf3471983be1c6246ac1df1e8923460ef904a919f077cb1848cb83be28f2464c1df2985058e0ef816290a3214400248c783be555a462c1df2115122e0ef848a9187077cb2b48c183be43323e4c1df0f9122fe0ef95d8917b077c77b48bba85e001245ccfdb000922d60ef92ee9167077c92348ad9c1a0012416c1df299d209e0ef93de8fe3077c9b2473983be4922303c1df25e1180e0ef907e8bff077c39c45f78bee0012107c20f0009057e0af800482d7077c0b5420d841a0012105c20b00090826104800483b3076400241d783ae00120b2c1df02c917d62fa80048bfb17f400245fb83be181a0eec1df03b9086610c8004862b17fc002416182c20012188c5fb000908461088004850b077c301412d850a04b45d082ad80c2001417c8002825b0a143f887cb104e) (q (ReplayFast.packedGroup 6 0x188c470416dabb60ae4126852f05ce50dc129915d04aa366408b800b0aa252543398671261e1ed4b1c8623014249eca89823309320bfc0b6829723f61e8c3d787530ede0a4419c8a83151e2a3454384851501027e107809f286e0bee8ae9240813f0c84072869f0a5e0264107800d21fe040c08b81132a264274a8b809507c6143433982590d8e068c428800b2a4215dc23794a5199e0f4404f415d846208bc099927e82833bfc81682811c4104ee1408e0a8177397468580a71b21027e7668fa904ee3e02007c00f013e177c09d8327064202ea09dc141013e003c09d8103014211b404a852f0132083c0ae90ff05f60d5c0729269250a045c84e83e30a1a19cc12c800b22ae333c1e8cccd016234741408cf486af177c9a880ba85f7050404f813b014211b404c820f1d9a3ea41408df505f623748ae415d8282018404f800f0276040c050846d0132083c2ef800d02ba49ac09e80bb096e3a7c41d812d23c20924766826b1ee905760a0809f027602842368099041e044c77f902d04d60a0470241498a1a174c60f826b1889050604f800f0276040c04a809b01420de429785df2bc23bb42bb8523292a19ac1f187b50a1a02ec08b92688277040c38a8103001e027c04c820d041e177c05d832706c605748a18143045e3b2c23680e31b324f6408986b9036a029466740bb80c202ec59a8b5d16f21d6c5cb40bb8a3204ea007c4dd041a003428f809f0176003c19384790a5e040c84e93c90282044c09b9083244252a40048ee907c6188c11985970cfe21420a0d4f718ad003e081852f001a125c11a8143045e044c25b8595001d02ee23c852f00c2040c28f909d001a0834050809b012a20741f1811d292e3ba42e481350c02137423c90830cd60c44a168850813f027c2978099041e018408180bb077e0d5c28d84df0a5e040c1df8357292a57840a0832101ca545c942846f11ba21e445441418a5e040c1df94950bbe095409d832706c611bc0a08dcd05aa1a44981854529e24894263806d0566544a0a0c327001a044c9428141098e05221dfc51f09b64f221abcafd166a52540968b9706ae2adc12a824f06020efc193811e877f09247b84357966a04b419080e5250a545c124846f019e37d205dc09f01760d5c5cb87b515fa018459a8ba5060a047c19080e5250a033c6f888dd27e90d5e2ef80610a360d5c3da813a86af01842ef832106ae1884a2286c312650d5ea4d83bf06ae2caa1dfd49b0a360b9c163835717321b3c3f6876f2bbe2bca1abc51b05ce19f496e83be82770b9c20a91cb1b361f84890942701ef03dc53c40bba36e17d4081809f01320834006806109b60dcc05d813b00220064045886307a205741f38b3515120af41ab43e7841a057404c82c7023e0d5ea4d851b06e6136c24083970bbe0b9c1ab86772a8a1b441af87e721a61d3c0668113050e36a40c3806f18ad0d5e28d851f0bbe0b9c8b0835f0f0e0fca0aec6212285027e29785df001a018458c8b7902062b8435f809f08f2147c26d8373213a4f2405d91b7027600644318a9d2be61ed45bd413b8a3e040c297800d10ee0f8c43a81131dd20c9ca54916c817714bc081851f09b64f2423c909d0142026c04a83e30935027e17380fd0a3219f436887eb0ee2103a04cc20d00c204ec04f809902ba02ec2498b7915c21afc1ab8b67074a111c2fa8b4307ce026c04a83e309361e5407e449b8a5e040c006847906e6210477488450cd60dc442843e7846a450c1908b7b142a2a721abc49308720b9c82a956901422d0c5bd8235060a0c841f38a9c8177057404f8043027610e403085fd025a117c22680bb0c2a56144b840bba6162d2c05d800d09b622dc1b5919f0f42044c18fc0d1115d057604c831f0bbe0b9c230844b06ae17f4389815d15d90d5e22585df05ce2dac0ae8adc863f026404f813b08720834173831f20aa55a405082352b460c8422e882f08d62d1a18fc09f008604ec18f88032b0a25f218fc099013e010c2ef82e70bfa25fc4a9815d89ae568204cc45700c21164096831f088202640ae87b509d102660308459025a110404f85df05ce02645c584e9171a146c6cd87e10fda44843b79427154e237409489ee81330c7c04f8043027610e42ef800d05ce41a492c8389236e0264280898f1322146c6cd87e1224221ac26f85bb26c658e4b1b942700721f5c4a3431f813e010c09d8439041a115c229844112e22d2cab480a115aa2d7c11a8321063d027e030809f06ae115c9f84357813e018409d86c50872003422b8b350b761104591906924b20e248db80990a02259c564886b09be05749b196392c6e2cdc01c87d711be2a2204fc06102761b142fe84390bbe00341738b1d163214541ab844b162a41a492c91b7013e02641e8896112022b0c07e95a11082126c25146c5866e483436287552b0a118458d47558eaa560a362c12d163256143aa43df9592069e97e8b2a827704ec3118061034e18b421c800d0d8a0f5c4328521080a1e0cad680430fb20f7c08e81031007118422e897287bf14841eb803d23ca034444183df29a610c23ecc13b001a18b4432852108fa043c08989ad0ce619ac48480b5120d1e0e23e8521001a415c1b7809f11060f3c4d6866f0f064b044014783818658e2362c623273210e43ec830c834f1b1403081a702760b9c3c1849316f6) (ReplayFast.packedGroup 6 0x4c42029c3fd08020ffc0294041800a003c1fe840107fe0c54107804100a704eca6d8eed262219ac286810f00b10106002800f07fa10041ff820d041e01840a4854d08fa19cc33686710dce4904099815d046208d405c80532a8206d4020816d286614320b6c061277d0576194852f281d0526002800f08020ffc18a820d041e4c44920813304a9003e00285f7062a0264106820f001a4e5c77f8c471c420a04134902d1f9a149c8fb866d121a219468c85930b3208c2002c099041e00340ae83110292001478d86530cda05040ae80050ca60ce2002c00502920834099915d001d04ce14d82990461003e0a481330ce6057400780612bfe0ca41078149026619b40ae80610ce657fc007816c826700140a4815d06220834006806110a234647ac8933026500160a4815d0132083c1598657000a0f9e3c68fe2800b0c4400685270cda137400242b382920574188800d10d61adc35884dd0a4d05261078149056601621b9d4531bf90a9649f95008293044c152815d0292195c3298633041a083c1b98035278e46a40c380711cbe340c71893351cc50dce08982a50292083c379815d0cae194c18885f5041e00341b988130dce0f9c40f81c686e7044c0ae86570c66003c1078373082e0a847d88ed51aa2063c78b4417841e057432b94fd0ca6003c04c8061126642a463c842a86e70184194893f13b10a96030820f041a003c0ae85f506220524152811306e50f9e006967d0d350a9608986570ca64f1c8d48035001a0f9c79a81b5046208cc8ab83c107621e6c19482a3054a49ba1f3c00d038a4a641f3893f0652105a1f3c813103e1b9a1b9d4cb190d052604c820f1dfe02640a483398132044c750415d8132083c19c837302ba0f9c35492fe87cf0dcc19c8099041e4bfc6be8fab204a3bfc2bb819f0c3615849cc872f20561e7485343bf8d56433a0aec37306720264107815d1cdd0dcea4a8339041e0dcc1df8c0d0222123a1dfc3730d52018419c800f041e051c0c6437386e60f9c19c800f041e018424d83bf0946044426e851f0bd64f22251c4e902763e543558a3705a2128a274c51f08f2044c087949729b6427a251c329127e147ca7f8c3f18f9126e1078339292a5784249c13b090b044c0c644478a22452a20ac41512d50dce1f38339041a083c0308373046a08cc1df82a105a90efe3f48c0d0d6241cc08c81111dda427a1b9c339001e083c03083bf06e510ae3f1842b0086275c4e8917d137110ae491891f22fa246a1b9c473028e303409d86ab0d4652540068679027657849c383730fa50efe1df8472882b253c97e8964881f261497e8956877f0444237852b077e4bac3e1947a87e71a7415b435b841e01841e8413b86b604ea1f3c2b3273215dc19c820f07e60d6c2e594b3292a0f9c31886c70a56107c5f0874a87e74e642bb85cb2966525409d83e70c621b1c6158c29083e1d2a1f3c62f08dd04ee771813b1fad0f4649f832920323bec1358fca86730acc1079495299a3bcc9c387ff00d90ace007829180c2051a0b6c93f0173406477d82811c3501b697d8e44801f003c03680b9292a49ac12a40b980da003c107806102da195c87f926b286e094c8ae825500324c9c0848671044e028405c82d5248105b600780991d4104ce0bd82d4813f303476f94a90e9501b60068061041e0264007806d02660c442fa80a1012a4d1c435809f09be11b4750409fa4d6027c935800d10e614bc16a85bd243e1abca54874b00b104ce050933a8173071c006846d23fe137c1d8887a80db003c297820d041e0184933810320d63b2c036813300c20b542de8099041a083c0b68653017208ca0b6c6330cc208a40b64133801e0184107820d0a5e499c081906b00da132425b8099013f1adc32b85bd10163f8a036c4bd00da3b7c60685770232427a036d495099212f425b82d52722427c9cc851f04665784982400f8a5e0264106820f001a018404f800f292a04cc08787150522044c239846f01960efc92895e10cce0b542e094650d5e132495b882911e615e400f806d10950a460898eff029338841348fcc8267028404a9347041e026404f800f08de04cc297811705220524776850c85230284237852f0a06427c2bb92fe82bb044c6e6400f801e027c10781131819003e0ae800f0272018416a85bd0c660264106820f01720acc11940b980c20b54042c1b51011003e0ae83110bea14bc106800d00c20a44081811705aa003c05c817b036a214423e850d07c6021440440b9846208bc7ac847d0855003e0ae8061041a027c18882d50b7a003443585f50c66003c04c820f017208c4159c65302db40946be8eff031e3c9a05cc7b529520b5415c81b502f202e411593052a2502e63da86c70a9a52a435d8113052214bc2ef800d05ce08d40488135056601040b684b307060e541d49083199e02e43d187a50f5e1e24881876f2b6a0ce41e8833e82db243427e84df06f1057610683210522039418885f5013e14bc0068103022e544c04d809507c60574499854d08fa1a642868559295221bc0b6835789be11b219ccb2724362c720b6c6610d5a21ba0aec22b2141027e106800d013e05b419080e5053608c419c83111e3611f4339811702b90ce60b68321041a027c14d8231045e1ddc04c820f292a4e642bb94cd028105b604f800f01320834030816c8523)))) (q (q (ReplayFast.packedGroup 6 0x45fc2cb88b5006e57e4afb8cb51756317433581e51936001e2ed80070a1905262c482b90f92061c45a8037004259a4303857f09ea052424585cf093617842de83e507fa072c308825f0c2a333c6518cb3196231742d081e5196e087c64d461584be0f9431986151eee363c7b946158c660f940588d571b1e3552308c7c9116a00dc2c482b90c0e59a42e7849b0b7a072c27a848b0bc20ff41f28633030e198410f85d30baa17ac6c78de103ca33ca2f5cc6f03ca31522eacde303ca33da2e9cdf718e2363c6f945cf89ea15fc30396690292165c38085888b331d4467c45978946177c2c486070afe17fc3d845959aba097c67e45898742528a2afd4092bed148e3cf87370f3a16142af839d1c2653242d24503852634a227ccd3d03ce3612247c4b52b7d0e862478347074213a66878eab03fe399a251c8b5001259a4303857f1259123e1d0956087472efc6058c2e800f59a445a8009000e15fc24743a19dda0e841d18117091619ac2f088b52cd200dc3e48607093615fc0a486690946528a270c2251011130e6dc8c52894716f41a393c30d6e12c40208661043e4afa1d1d669116a0024003857f091e0e8a24dc6050933239440a95e0891f148429185fa87470e84303811c874359a43e484f90a1203241d185db0916178447284050ca6043ca5183a1296e0d3a1d0c341257d0d360f383a1069a34d41498c5887471f241d182d329450e8e08783a288f7162444944218376599202bc2e900ad107e20f85d4882f105c13b825d184d105e5fe826117d90ace1d382b288031ff43338113082e100420b87fd0cce044c72144178ffa199c089827704ba39c2200c2611c650fe63fe8667022600ba1f3ce851a16080471e43879cda38e41348dba86e32fc460d825d18590da634084e086b74dbc73f4339867218fc3229036867340a431c902a84733bec11c901286570b5435840f781ee2ada161c9b913ae12244e842b39a2a098469042af9f420e647d542a7a7064e543ee42399e46063c6ba420f819e0caa106c20d19fa38940c78dd6841b09a46ae82af1f9d02b605780a918b5029605680a4836f338c05b8cde833b3c047128281206904f68fb866d0192346409e414b9daa37f41408fba81f33424a008dbc813f3b547dd826b1ef9026687f8c2917fe09ac6274075ab36013c02592c680a743fc3fc402f9cfa1c74734402d858647ea007c02f21310016002809f07fe003c03a803500a603542408f35005a0ff42fb831507ca0834107800d1e7a19fc43280f929521d2c60b8c011892026462140f99e6a00d4006852d029653ac43993c72726007c1b892ba80a7003c068805300ea3cd40168005013e0ff42fb8315041e003403080f91026052c37394eb0d86156416a95e1036a184207cc0c50226124ca548be30e9502660cf836880eb00b40078099041e018407c807502260674a7e81b6833b003c0888113005a027c0298005041e003403082d522ba071c0bd8865033a45d41e8930520d6089c942419d88fa19ac5f1804080eb00b4002809f07fe014c107800d00c201d416a81c71e7a05ec33f886480eb01d40168005013e0ffc2fb83150bfa00344148f3d09ba19fc43281810b3651b41c7847081f3003c107802d022631e203ac02d013e014c00285f7062a17f4107800d00c201d416a819d0f5a08a42ca829b054e48b443280f90d56124a0cec075000a17f404f83ff005a06743168593107a11c20f4c113036f49ac215419d80a6018400782d5000a17f418a85f7013e052c0168099001a219431890a92a2e10aa0aec52b2a21052e1fe800d0a5a2d04315855908fa1d2a07cc47d0a56108434784ca80eb00b410794fd038e08a41158005062a01d4006885880eb018400781131d9607a2016c005013e0ffc029800f0bee0c542fe820d041e0034030815d10521aa43568f3d033a00b492e847b0c624ebc1598421045e132c151915d090900b6006820f000a014c04f80610bfa0c542fb800f02ba20a40ce86a9041a08cc01682d10b8245741fc835a805b027c007820d005a4f1c1e19382805b0034107800500a6027c18a85f7105206741ff83e5041a00b47628ed51a463c1c11c8efc805b521403a8cd9195e3284632802d01f101d663081b700ea35e46c38d2902960e1c39341b79ec23dac78890bf029501d603e80750e061bfc3959089191e14f40ea419d87fe0c542fe83e50b1e06dc43285c3098611f41cb83c3075e305c5d68c0118860674019416d985630041358c5082bb0034a9a915d10261aa435691750035027e19c800e80a7003c0028099041e044c04f8e6f20fa014a04fc005001e17dc04c820f07fa05b40ae8eed20fa027a0b6c00507fa05b40078521062a083c088800d2a6a21648ae8edf0a5a1c14371855482db003c00281110bee0c54106820f001a05b4776907d0d420f9c1fe809f0a5a54d443980410d86156440d95e10b1a163c9638b630465027e3f4809e87cf0264007811302da41f41078e6e82db00140078099041e057676f8053822243fca6686730f6e0f9c020c40122a1003e00285f7062a17f4106820f001a003c1ff840107fa01040298149248205742a6847d0ce605b498685ce856708b475c416d853654d414c945482bb0014007840107fe0c5410785fd0082014c0a48499001a2194316859124ba137c23841498cda) (ReplayFast.packedGroup 6 0x34041128083014624c404646e580c2004496b46e3843a315a36fc1130d52528c00286df0afe33eca6a81af029b399c7558ea71c92053464346df8226528c354800503da364c112821d1a1e3a9c7228869031e3922368c57711b51b161868ea08b5f1f5c15b41eba44600140f585ae80d32c840348b0a8c5b003433f8681121a0e4c0d1462b82a6055c03c461f8b421432304c2011a8d17fe17784d7267e545433b87a71cee20ac8a645e1ad16068a2e6c2d120e116bea5180048b5b051c6434597806e4eea2b2c0631981149608188628977277422b89da896b12d425991dc8527402c8028ff71e420a4c66342f385e60aca21ecda5200a1cd4790441b8876105e03b89cb199d04be288812e87f33c0475b819919250f1e26e83b58d5e2d1435843a39fa609b4714437d9e9637a41368f6c86ef033c807431b8f3a065a167c1530afe2162166cac7159a4a2c53742b385f256a2135c3771bfd07863c98cfb0d6d06160aa8b1105de2b020aac2f505d22b620a8c0650a49053e28293d3079d01a61648068829b01140ca40ab815611e40a69669000a0ed42c0847d097612bc54a414d815600fc23c8a2f0a0a11fc06a929481f303e41218247165903e64e8824913e502ae0a680ab006e03e445a85f108420e8c0c28155175e09e45e140f9829a0e5c23e847f03c2425c0028209180a096407c8151029e15941f88fbe83c313cc282814d024502ae25784b9079602ac2e088c4830b0e8c5ea8279189505562ef81ff07462f3413c8c1282a32ebc5e1826d1779053e5ea8c4b04da308207ccc41179e09b460e40ab82a612bc25c83cb078e15d42798505029a048c0028209029e03e42d793ed264602ac60a414f8caa16b49f6414d88fe11e4a5840f981f2140425c84f3095e102c2f887f1006e223a07cc5050a0213cc2058005252a00ec2828fed2529023604685d100c2053400b88a70bc217ec464857b0af223640a783470682054473580f90012006408c906f26a603520a8c15700c21e041698184829f02340a680610ba217ec46c857b0c06178445383f90ff2199c20b874b0226502c735414d829a4db4030414d811a17443168060811b05542c4808d00c2181c0a781510e42053444f806102a202340aa85890c0e053c0fd88a282a305340aa8f5a829b0554030814d1a6205340aa8589011a0184303814f1146350a0a7c5ff00c105360aa806103de07947cb40e9829a053c0a88f0c811b01840aa81b702aa018469d8589118628bc38f80fd011a018407482d30c5609cc13c8cf082ab01842f081550af6488c00387f102d6002c16982590836376c30481e103ca3dec12f8f8683c3106c30f8d6282ab0184159815503c20b3413582810ec109ae030826b1b810b3603081131a010ace03082cf0bc2165c16681110fe9078603082b303ca07842f0815506364bcca6682591b86002c13c81eb11cd0c6e03082b303ca093449d81131cc90ace0f08061059e17845d9831b02320444a66909d0b2e07ac159431b9a2601841668ce7186209ae13c8eb303d70d1c68041e180c217840f581e104d60b344a482811a9d09ae5dc82cf02320444a66909d25e6165c1358d4e859f0c6c2e681eb03c22eea166c0610bc2578428f85970b9615dc21e801726220b3c1a392b7059a449c12c800b06f90b3e28f80612cbe0b341698341059e550a30fc41b10da097c6ad43a7874e34e2200cd350c3e35aa1d3cd4d03c635ba159c2b3074e345a100cf8d04023b32017c401005d1ae635684cb053a3662142c5d105091a7e9e9806e8d3300ec08d4671917a1432334c11b133a00d41e746598ba218b62bd85fa8c5734bc6a081e31abd187e0f18d4882cb1efc0b2800b217918567cb87171aa103a60748588888b135cb3595c4885f4f3c283861f0cb210bc89d844489db0364185833d231a1d943b484ed224220acb2386d8832b0654a554611801a22922a2c5450f5517ae2d791a28bab51742c444d382ae54d2147c4d3051d174e21088d48b9f01849e245a18ce639aa23dc15708f5166647f820883db07b41094597918200122c4d2f9042115be1e7812089ab056433681a28987079c3e244a3832a1352222c6e510fd01a6222806884330bd4a7641b783e220b497c40dd8bfa101a05dc04901d902be05d80af19ba02d46c540af815e564a012c2f5004a03748ca40ad82be0862052c0a5199e02b42618c68814b02940db449b89361b7c0fd8e3689371b7c72c82011c61122e2b785fa8293232410540078c0e15fc45a87c92cd200dc2cb917f02925964afb866b0916126c2518c731752001c2f5449b830e37e424d85e10c6616f41f285d28947181c2cb96592bf257dc2a885890572166445984a30e211666b2c95f72bf2165c2c486070b320f9430845998f9216f4319848b0b2e061cb3486070b3238746c78e228b331f242de863309165964afb866b029215fc8bf81872cd2181c2cc8d8f17a233cc0f280071bc1166624596592bee19ac0a4857f22fe181c2ea8bd3000d122eb2c95f70aa257e42cb85890f9259a4303825f091616842e788b30b31173e30387c92cd2165cb2c95f92bee162412f848b0b42173c308c5e10b3302c42cc45cf8f9216242de96692cb257e412f848b030e18522d0c1871ef23dcc24d85e10c6616f41f28d8f1eed122eb2c95f9116a00dc65181490afe)) (q (ReplayFast.packedGroup 6 0x1cbc398879d02ea169c79586351e59063e29782fd0282272c2b281510d820c148878efb1e46404c3448561245505066328cd91932324c66a8cd70c6a063a02ac0e50d2a040c29786af122e1214a5180050f3e0c840a1858f21fe1ae42c58055072a101c1d985c3061a15d40a043b3800a101c1f480fd0766476c66583a52671163e08180e502861a54297800d056e04ec115821d0b1e42542ba93ed120e170c1d78879084e101c1f4833916351e7e19086950d5e16cc8cb94a3000a0394081852f001a050c3cf82b7045605fc10e80a127da21ba3cfc0e50d2a1abc2dd81030286465ca5180050a5e43fc35c82fd00aa197a3c3c29902751216072928505321a54357878709091e360d781bb02991e1e01d90228f0738a471586351c491dde3ef81ec8ee73e3470c8f928ee321749c5833c8ec328ec3e5475b83ba52a430190ca8eab19b413147518b7a153c2bf86288e5b046c3968120850b15dc142474f8cda5284a1b461582d618523a5c1fb1b011ce67d081fb1af11cd67f5827f1c291cae2a3854d0b850ee623c84dd078e0ee4a11472589ba23b2335c4f70cd6462233cc6771d563a9c74b94891cce321c0148e4882bb19e408e938709e62a7c0ae96228e43044c1ad471f9b0a190c6c0471da03e190c80e4717964e2c7459a828b162116de2db8da08e274acc27b8691241e213cab142fd85fa132a388c96b151a2cd48268b3c8ce3180c33845999f22400431e9006880310047aa8f3a83cf05e40f341078a420484083814883cf4f1c0e54165800e079c2cc81648e1b19fc73b470580861c144c2895516de463c4c5894505a254cc8384705a5fa19f487a89568e03033c58546f9806e17c233dc67b0a4d1bde26e95f08de7075c40e46e785ce1f8c3628901123e010c4e846e587ca1b46011962a8d8b248c02189d68cf703249c34673924619f448f461fa1fe187a223c0cf0086111c0d34667a7a6199a22dc4f90086116a333c1191af64e0c85991608c63280c4fb92fd139104a6094963b1009183e0688e768aaf155c55f4199838e066443d45ff85ce2e722b9cb37167a17fc567455780ae2c122a9d4e90d822b32295c6db2c8653a45664523800a084a281c4d72bd113e65658b3925fa2cb2216c4d721ea441459744278842109c46e91108843135ca8a905d0841109e1248423858e2c0402b87ca88430b1c3cb80f9049223743e58af500af135c02b43ef9596285459d43bf958e25b459843a3923a010c1b8c92512350a06112890a845f41f41ad42058a5a14bc9df832906e100be3338113005d064687f820503225334339874b045e09dc28741918502064413c85571b850e562b990b080ab01541d784230729069e56481a716690b3e167909485030a0433d4365864a0d921d0d06d0425003e03e800e86cf0e94925434d8c6214ac213850c859f170484641e78e1a0b3c0ff81e71bd905960038ec102ca0d32018c0311d910b3e167886c86cb03941f942fd885a544a007c3f1001d0aae01d90232ac60352014c55b0c861614014839d121e1ee43dd87310eea4ee41b2836701b60fbc37b416b9b6e0e8427c8d8503fa35cc00396691b120bf41558d7902d6151c2ba92f51b0235741308d65084206bc2818c64874307fc0fd81e520163da40039039074200ec94683a2874307fc0fd900b000e40e40f28f6902d6151c97a8fd304c23fa421080b119ad0aae01d82aa85fb1efc46382aba51a24220fcc2990651066621183b108d900b628884cf005900c601882ab03223b1c0ff825f1f1500c60fb81f91ac2097437c4017802e06646a540178332528c00b803105f9079e0f3827904be3dea0f3cdfb04c237aa018c3472cd2001c08981e71d8200c41a6c72504f243646ec42fd83320bf427c8d5085fb528c00b96690332079a167c2cf1ab6097c6b142cf84f209b46a941e7822e24a20b2d669000e00c416790d903ce4a1c6bb8d8304f23b042108c6302ca349c0c985231afe06f44624165853606bc0b242cf800e00c4b348d371e8233a413682791a5a3b0421082cf118a059414d834c859f06f40d7834c806307940ff80308333528c1a3834280633d9c0188de502263432018d6691ebe09e41368f4d1e8e108464f82cf118a05947b28289053600c478787730b0a066439893b8859f061c0de81af1eca148c78741db800e07c2082d23724f1006602686a3020a0b3c30382fd11f6080c39c80090032076c459880d028e430a167c553020a01341d08589035e0b3c1df95ff0c4213dc11985c902410efe2a983a1020a013430783be87431aa4026800d074207640eb866b0da2080c2bb95e110b23fcc2ac881d04361b12368c3a10cd61aa4006857f035e57dc7f98559103a1b161c9879a8c1f013400685890afe21cc0a34105809a00342858105146e0e8442394b10b110efe090899d09ee0efc1d081f08aa75524026800d05aa54d42bb820287434acc1118a36845f154c30741ebab5611cc362410990860422026c6df06820b4c0f5803500c201bca528ebf009a08bc47e823683d71b7c15c806107420d1c0f5801700c20464372876d0da11b96280917f1dda5692368c11102320184368889a83d71b7c35482b900c20e841a38c5703d61b9437341eb8dbe1aa415c806107420d1c297809511363bb404681eb0bb622f411280410cc11b9e0308c571136) (q (ReplayFast.packedGroup 6 0x24fc11c411180a600bc1048005009a044432d93170cc6088c112816302ba50dc0bf80d51d9505fe017820900c224fc0a3838682bb1aac3518439043e088c01780612122057415b80e502cb10ac0a3802f041239020aec6ab21221a8c21c821f044a0134017820900c203248fb871508561eb40a3815c82c700bc0028111262e066a088c6a900a700bc0ec816300a616cc0888527005e0824390830c80a7058c029802f04120014006865b0cc6089410f861d0872062c0e28419005e0824030842b02063b2c0a18715022612dc01e416380a600bc0eb8209000a01840b1865b0cc6087c21c818b038a042492083d503d1058e029802f03b208240028061001a16f42dd85b310521acc8cc90d502c651d410e877702fe544c21c842b061a4e0c7ab4163805e08240844053805e0014111865b0cbe08842de8073101100c6026835a805f528c0298031005e176c0468521068e047402688c9001248fc301876d0c3e0632029c031119200bc2ed808d0a420d1c08e804d0682003442c88d9001248fc0c6402f8062023400683430bf220e402980311192002491f85d10b4252a40174053806202341a188c9001248fc29085d1112e014c776876d0eb5014e01888c9001248fc04685210ba2014c3b688d08223003470f84dd0bc100c6301803102221ac40b2819109a104461a382d302c623aa018c0070a96001c0c78031023204420c7c0070c0641f4a1b88d90cda032444584d31cd64d64287827517f21922088c0070c0600c46048113022215541a785d9063a52a20b2c8d702c904f678d8829269e068a084c2fb1dbd03560878c0d02761aac0028061028e0354168813d06ca04a206ac061028e303409d86a9001a03540a0868110e50356030814706e603540538c0d02761aa400281090cb6063c3b0842702590426002821306e6089410f80051b2a36b46d78643041903566ae8d2304d233f201ec7cf181900ce0308113007a0d348a0803322ba0b541ad4033807a044c1a6914102121aa401983bd284635ec0c64033822600f4084834d0d5245041cb800501aa3aac6878e45031a3a5c14d83f12aaa00ca084c695007a044c1a6914109be042206ac695007a044c1a6914109be0354084c22f0d650356089803d069a0eac34a914109be018435481b9013203549f486b881ab00f4089834d22821aa40c6403d8b82044c18782a51c9a042406a967b007a20f2084c5c102260a943588da12c964574002878d00160014030810904250a9608c8111054a0c3c44a84df00c200341b4434d861e137c030800d076a22541a6836986d21b7c35b4369898a20a42be883c869b1f0c187c061028236cc36f8da0861b3034293924083730b542f2812880eb01dc0dc81c10b721e4c00280610222046401a951f03da53dc8ab8e1f00ea11ec34a869112690a9608e806117c60a94a8f81410d2201d2152c061023a137c15286b70dbe1aba152c06117c60a94b25915d006a0014348814101aa0c340dd86a303da042608483d0861b018434881410d1e1ac4afb835a854b00d4030806f00ee1f0c02594c70d2205020f5c0d5007a07aa0a6c51f03361a4490782a5035e0014030800d10e6051c0a642a58d2200140f681c7043e086c376419b80c205020c7c78302ea3f3c1348f008283003485484dd0a3e063c0cd825506524e9c297830d05aa0504104821b03ae07640e387e5108a0a9473b80cb0c5a007a0a0c51f09ba001428e81410dbe4cf415241418a3e1374002851d001a39dc06591d326821a8c297851f000a003409b8213258e06bc0a08232861b063c0cd83290a5e4e9c85482550a3e1374002800d0d6e1ac492184c90d261a0448687cd03b214740f6918903ce0a949a080cb02720f8400f42a5801a244a0cdc51f09ba42a40cd418f8a3e1374854818f03371a5484886b70d5e4624094804d028e3914b2f947e831f001415290152026063c3218f98831f0b9c0c7812d03361f2c1f7846b00ae2c0a152c283031e0782141c2e705060a9482c830d157e1454a01430d85ce0c14124846114fa467483b42a58506003449f82e7151e2a345378a8909ae29244d38497150619dc08995ce8507003449f82e7050615cc18782bd01b64a0456488f5092e2b045248113233e2b0a141c2e720b20aec18484ad0aad07863e583ef06120c0458141a5a86e0a9449f8282831f42a4002800d06d2001432d86630a3e13748548479001a1abc1e38e770982044483088610d8e05843ed8ee90742107a0a0c4bf028104a600b80552946001435480e50d2a040c297800d0cb604a428f92c70283164c3e641298d52001432d8695020649ac38a80e5027208ac11282b7115a149a00bc0550d520ae40728695002e528c002814103c219ac84a948f0afe55242af854522fe15340949043054219e2094c6950a5e039426590952812040c08b834d1012024409c8429056e1f542cb8439031e04b409484f9084e37f20c7c17519a236040588fb082eb518c0ba8fb6825313e4067812913e505d631a86431f71050600280e5020613bc09ec0e50542050c10e81ec804f040c48a811c802f0ae407282890cda0a6487f9049053604f483d800b291e002ca5281170a5e132c08182e7002e00140c7839723b6419c0a080271e5240c481985671e01009e0138f071d6e3c141fc86352755009e0d280270e4e) (ReplayFast.packedGroup 6 0x5c00d867700d3010c17380692566135c99f91050d7a2572034c51505ce1aecb1e86cc80b3009c01e80170086006c017800d12ae016497e898500d2211ca4e406980860b1c030814113221aa41828fde80b3005c021895700a604b4013803d003601641828991001a1c4c2074059805e08240308f991df6406412282770fc60b447ef4027802e010c00d8027128e255c180824f1f964d44a1b8068804f00bc030801b002e00f4013820900b250540d28069805e082403080b922ba0f4202cc02f004e08249a892b309ee142c08e8113287e1454b1e913e804f010c006893d088a57cc94580cd12ba25540138e76807b00f400b801b00b2047c55b8afd26a20c047014059802e0b1c029803d00b20b9c24e4059884604b201ec0170086006c02982e700b200f4096899316020394a898225058e52748608ba6807b006c03480e52a26089401e4069802e010c4c7895b00ea26240348899132d01a634e801b0dd21b0ca4e8017008601d44c48069131e00bc03082e7043e0fcc15a82b927ce091475886c480eb005c021895b00b203cc1828075132d03ce00b8043131e03861738b1680eb147c00d800d0d3a483c42c4069802e010c4ad898f00b20b9c06b80e109ae0b1c8e490c10f4e265c8ec882b20a213dc28580f3019a047202cc017008600bc0068059096e03944c785130a2225fc4c488b703ae1f5a02cc0170086006c029802f000a003402c898f12b6264c289851112fe262403489970d3a1ba492283752a6901a627184e5005e00140e782e7060a3e6480a82e50c721d7c3f9964280b3006c0299513044a527401e812d0a2203dc5cd403d80365274017800500e60592018c0e52085005e0b680310036014c0178061001a0b9c01e805909f2005c95985dd0d760894098841501b210b4aaf86770b6e087c761844305720b44215844700d1005e017806100a600f427c803100b205b400d800500ea04a40b28225043e050c15c869505ce058c00b86af082a19dc223842d158e1b04598416385ce12dc2479513049a10542238ac7283a2cc20a1c695081904a6017820905a24a6203ac02f00c200c401e8059041201d416885b9061a044c1ad907d0db901d60178061007a05b41048075019a044c01991ef05864e0ca864075807a00bc1048075248215c41864075805e0184018803d00b201cc20a816d0036082435480b9027634141d1829b29d2521402e827080e71a5400d802f00c2040c0728143043a237415a86ad025100f60b680310036014c017820900c20b9c0ba8141007a03dc3e58a6f151a118414184d71d224cfc8088cc9022647e40e08072807b01d428f84dd23aa00bc104800d03b2087441481631cee1c3435494a10079058e23c802f00c2003406980d11106058a0bac51f00361a442ee920f1fe505b6018801b005e01840068a89034e147c34a920f10b200bc03081a700622a245648053025a006c00281cf05ce2cdc07b89670202538ca938f99202a1d7c31c87f30a5503de017806102821a5428f801b0206039448a81431cee047410e86a90e9d00c607b802f00c200c40d340f78512006c017806101ee05d49408acd167a4d440b6417585ce59342ff86bb256505b60178061006203dc02984f9000a093c7be8fd30c8a00b207bc0310512006c0178061158e2cbc1df910b25664d442ee841509ee142c1128ecb02260472018c01b001a00c415e82890036014c017806102820fbc1418fdf05aa070466440318e26009e42385dc803700bc030801b004e00c48f082ff01ee2b1c59783bf157a0c9c20a40f7803600bc03080270062016415e8447082a4a2c9408327167901668f08a8714de2a34267820e80630bfc00d8027006203dc17382c70a9244c428a8ab28063010c00d803100b22bcc4c28a15064e2e6202cc2ff05ce1dfa018c2ff00360aec17380570a9244c428a8af6804f006c029802f04120014030802700620164186857104460c840b2845a80b300bc10480270532035402c4027803600bc1048113023200cc8f7816d05420b449c19485004e006c029802f00c2116c21586e70c8a399a0b6c02f022608241ad802f0066006c029820920fa53346bd86b12ad61caa018c7872481006e0b6822329d600bc0ec806109ba1a4451b850b0d86095400d802f0a3e082408e811300610476017820901aa04720b6c02f03ae147c104816d02060c840ba811d1cee50dc06a4175801a044c069831e82db003401781d90a3e01840a084dd23aa20a4029821b044608840eb8479041224d40b690d51c3e068c2c6817520fa20041544175805e0824006887d01a630320b6c02f0412018435481f905a20a8c0b683b882cb05d481990310c723ec2088c11301a901b634b94bf0dd10156036907b00b1014e0178061001a075c029811100aa11e473b860f2846137408980d3107e22bc0a086a50b7616cc902802f1176018403a8163a7d229ea03ac02f00c2051c6c940558222014c017800500c2058c99580750206015438a86ad187101d603a811102c6014c01782090536124a03ac11102c64cac017800500c201d40b2865e80eb05fc01785bb02220824112818b18ae2f8c03a806c831700bc148417f8222058c995802f000a018432d8663043e059621c816482c704440298633005e082400280612baa196c98b8223044a087c9a1951302bb))))) (q (q (q (ReplayFast.packedGroup 6 0x42543548d790052360202cc00f0086528c01e8069000a005c0d7909505aa157c144829b0542199402c8d3d1b0a33f46ba8d5d0b8e0b7406082510e92074a02cc043007a06bc00794a300d2523c010909500da001400080171942016466b406d801e010ca51803d00d206bca478021212a001400b806d01623d0a036c06d00e702c47db406dac5602c49e04059aa7e58aa021d4a3008501360f28fba808700f4021804d001e010c02c80690d4215d40028001002e149c33d943720f60324a0486a70a3e4cdc00580c7155206cc92682b50b9201b46038bc7175a1b94626406d8a3e005c0068941046501a6000806880b3000402c806999b63eec0588d8880b30134afc9687286d01362ca80590002013463a4059816237f412f8f7c8087000465d80431ac9015600e8dfd03ca00ca00ec0171ea209e413b82611bd23b1438c8f4a801f003c000801d197609e463a8113190d00760079575022600cc00e8279008702c47c4401d816237f2007c0012afa19dc089801d001e0a6c02c400f8226528c01e80050cee000400b800f194231d46328cd7005658ac1f2953f291a28ba007c113294600f4002801700aa061c84a800f03263d0c6a880431f6d015600e81170226528c01e8677002e015481181bd00164d5c01f800f00d20df43d9829920a201b44e089d113ee0c147ae4069808a0074144810f022e044ca5180050cee05bc39987370e761dd40348bc5121233f46c28d79053a0a64828806d04b2158c2e383550ad235d41d18665149a0f9493f8d8680d301f405893d11f6d003e00280171e223cac6eb8d29001e3c9202ac289002e01540348045000a01cc399873b00ea02c46c281951b0101d66a893bd1f6d01ce022816e803b528c01e800105aa061c0de81af029a007202cc909120e02c40008c7504da32e200ec113000a000400b801d194231d46328cd700560164b158a2f2a7d007600b801d00d33d0c0588d3c803b01540228005003a36146c08d510e3e158cb30401d822601540228005004601f400e83e500b2023c81887030b0a4eb200ec0050cee28bc058801c80b30f94b15405580023c5c64c80b11a51014e911801a809b000465d825f1971010e9e086d08003010c00080171a7a359402680370f26354402c8d81000a361438f80531a5206c4a4786b080a7156c2e381a90b0a0c6cac0404d8002010c6b28d2304ee09d412e8d8919fa41f46ae4043809a00040218053007a00dc3c9802f19f6151c48483b5216e334a01ec0170079014e00b8052809b005c026805380c20b4cb328d2a809b00045e3804d00860b5434a8053287a348c3c9876300260aaa029c6951e6a00d414e92df09ba199a021c017037600f669585228003000400b8d2b0002005c2914001800200dca47805900c21e4c7fa83b48003005c0dd803d00023d0c0538d970092394c0898de904f2097c7b68f4b00a6010c05a8f6280a719b4089855e80870edc92f4001837600f40d88187006e016400287930002010c7d88f171f6e16142e380530ab6015430940598be2006a021c6330362000478b87931f62161403e8187000a3edc0b2855b010219046ce8fab084a4c8c23883e5072e0edc3838fa080031e4c0f28005000218cc0b280430c86191c8148005037600f40538eab1b5e044c2128e29269609e412f90392bf23f4a021c63303ca001403e90311c1e19148449025014e36b421284710da60edc38e400180b20794002807d037600f40c3879300d240c405385851b5e01d40ea93b70a7a40dc00083e500e60fa4212846d072e16943dc879d0e621d1c02140758e7a422437a8741008705c415d824a8003000412580430e89000615d8001032d01ce002879307ca3b9c3318337205101a602c81e5037600f40d881870f26014c707873d0e7e422437a86fb0e82092c15d81710a76015429f405983ca001403e81bb007a06c43c98f291e56190c2ad85c700a641d402ac5c703e60f941f6908f1dce0e5c8128f2709463eaa029c79303621bc47d0901d1e4a156c707873d00871ef40cb403d802e3e247a881e5000a084c7f487931fca190c01e90950de23f8201ecfe90ab6190c2e3818703623c742c284a309860e5c1f2908f287500ce9098cfc805f06ec851402784f23e2200dc01702d63edc2b68d50802f00bc00d8017007a50dc013804301be016402a8033096e003443884c9124e0464029800503d50156017820900a9016601782090221010e017820920864a1406a403d802e19dc00d8027007a014c017800505ce0394a898225293a01cc0b2812d2736565a00bc0590036009c017806101ca544c112949d05ce014c0218017025a00f4ae287af0ede572c07b842080b30b9c029801b004e010c00b812d007a57143d7876f2b9614542a4802f00c200340f08713084d010e00b8043049200bc104814b22ba027a021c02f0412026400d80270a5e014c00280e5122a544c09d92410296089414f81650672545c1d78470804f00f400b801b00a600bc1048061004e016403a806900860384079814b0226399a079c24507460b440bb8ec281c314540704043808625645b7899480d301d402c803d002e010c00d805301e601a4006867d0e26261a079c0270d3a006c37486c3293a175c03a803d00b2005c17380692b8a1ebc3b782c500860034389867310321c1203ac03d00b2) (ReplayFast.packedGroup 6 0xbd41748af70006061417a82e904d62b92016caab15420a2c54b40238006478200bc00309ba137c01182b3099a011c2ef8227166a2cbc00b802d01e6035454686532d22051a113c00307be000cad08901158d014e001870116162b0458884891619011e00184df0c66011c01993670ba605b406f89cb030e16f4074820d1b1e17bc58840238046089c2fe8052844f000c0068023085e137c21d82a48047003441884df09661a4498b83110bfa536432985f50d3615643cd8507044e008a152c4dd054a0aa435587ff01e657047f142a980060a9426f84dd06f203cc80d902d030a0a8c1b0867d16390a9626f93850b7a1ab40d442a380062b1c1778b2e8543147c091429f8006202a14ec9b7000626c416382f505270b54070429185d62c5a142c00305a90a0e17a807284f30bd4174957084ef09dc17482f5138d09de00189d705de26e20eec1dd00f20a1400741dd8c0e59a440a86072cd209dc45a8009112a077213bc499009909d6006801100124bb40b742718a12048a136c4f70a160482135c82304fe480a0f7c1ef1e7d09a61fe860300990006000877284cf000465f426380024e3a083c001020d0986000875484bf0004396425d80020a4a12ac001074d09460008400849b0004315420180020802122c001087908be000856e842b0004334421380020f9a108c001093502b600080ac836f00040db420f80021a62106c0010f2108260009442840700043bc41f380020d420f8c00108e907ae00088f883d3000447841e1800223a20efc0010ef507560008ce083a700042e241bd80021df20dcc001042906ce0008b74835300041f541a78002099a0d2c0010ba9066e0008e54832f00049274195800258d20c9c00104c5064600088b8831f0004a70418b80024a520c4c001065905fe000943482eb00044ce4125800204920b9c001218505c60008dce82df00042a1416d80023fda0b5c0011d05058e0008ffc829b00048014145800240320a1c0011df105060008c8c8277000461b412980023a02090c0010241048e00081228237000408d411f8002084208ec001197904660008ff8822f00047c641138002317a088c0011ce9043e0008ca68217000464e40f7800235ca079c0011ffd03a6000900481c300047ee40df8002331a06ac0011d1903260008f9680c3320c6fe400380c2000c039809f85f20bb457e408d80023b5a001c001055a000400180d5013e02340308403010f032400080871191027e06a800f0002018417680d909ae00340ef82d3245e0d2c17f840315ca144c81e87a30f4a1e9c70b960b0f0a20ac0958aef223613ac03283f715b2027c45540d58002003406a80df028a1a6408540df80c2256c176807281ab003c000808d0a4203549a2895a81ab000403082ed00050326000965d0a2d031e000826b00521ff2060c00127f5027e89385bb09be324423386170afa1ac204cc3db259d023e48e93b106e102060008e8480f300042c44075871e5412039c001000501b6000890480d30004ac7929480b3000497c85d109160156000936d0bf9011e00086330066188403c805528d2000436a8f971df23c840c4804680ab000403c821b0a81011e000900d1b4a3c84023817280a7188432f40458d7a567a019c0010066401c17180010089013600081f0806700047c880331ff602d46b6403380023e440198cc5016235b2019c00103e200047c8800f1ada014c78f8033209e0132029c0011ada3e44053821d1b4500ce0008d6d1f2200cc026c0a71b4500ce000800f009a014c39887411f223f6401b80330c1601241108fef0662092c2cc81bf27ad014e0008f910b0e3f640198fc327663fbc1108da2809b000400780371f22209c8008583009a06ec0d88fd91e3e014c6d18055201215743dc87311f864de202ac00f006e22d2029c001001e40ec39b879d0aba22d4804404dacca003a019c001006601166d18f91014e35b2019c001008a33147c8803303e10116007818713f9010e1cb82e0807b15c426a40338002064c10e8f1e804f00040138ef0805700049b640298002181c9b64027800218240fa81fb1a39008e3298ae908d9008676c84bb08ba279a00ec0011d0d006e000912a802f2cd422e8b10801f0004101400780021852002c0350e49000601e800100c2003c0008061000e00140008061002e006c416801d009a3db200ec0050002018400e805503ca009a002c03d00020184002800f80360b4c3f84005800a362401e800100c2014c0194005807a00040038060800300140898d0f000a044c0008c87000a044c4d540058002528c0028029001e01cc66b400f805201640078043294600f4034800500464254a47855f0056008433680b1002e03a47a18dfd27823e8478b8f7d00fa42041aa804501824392011c005002e01d4015802301623d0c9e0806d210100ae0028001002e328463a953f005658aa03ac1bd02be01a42bf8001002e01d46508c75195e326466a85c70056156c321962b09460f940b3407582be01a42bf81bd0002005c01180b11e8601f4036808f07ca05341c0406d802e3d0c00286ff211201d2014c059294600f400280430572003c000801718ca34f46c28d511a52171c0c9806d037a1c7c6c0855b0b0a00a425184c3215635e2036d4a3007a35440008c6500b234a40c980051b0a003c02180690572)) (q (ReplayFast.packedGroup 6 0x34014802d0bfa21ac010956306561ac4188863300e2006c64a818f0cea0a6c099860b0c46194c0ef8047054600f438b867d1dc1006e0ce801b0286052c14c819f017218c401e832f00a501c6a6a801b05320a6ca428631007a08e40238053860a054406f4021805a0c442fe800d0b7616ac428802109ba19fc841920526a50086001802d0cae00342d588510ca216ec2fe80290046008435482d500a64a848a081330195014e00d829b290a00f402380c901ee02d4079403d8006274c4eb89cd13a226e4029844f22f900860118029005a17f42dd8657007a01c4105802080e3069403c800b228206cc39a82730a6500f6006802d0b56214432b85bb0bfa00a4011803d2a9200860d48f57004100f63ff826101fa4292016c023005a06e40ec80710b561aa401e800f02d2450407ec00b03e5021684a800e80e300a40dc84e10cb500b6042865b0c4601c401180fd005a000c0079095028e065207ec6b10206041411281eb005b0d5c016408580e2003401185bb0b6616ac32a81b903b2068c04280fd02060284236818b2282003a07ec0230392042400740858046005c07e8003020a0b540a38085031a04261078168820b000c081871505a903f606381030e2a042452291410197063c33a40c78006051c0d34085800607e4aa340718cbe06e411280a50053008c01480770b76137c01693b5001d00b600183b4805317d4006886b004600b432b80710d6e13740144071800600b432986570622003443585fd004601c4428807b2bc21aac28f837b262246a40c182d480f7000c8cb84b5065501c601680230cae42a4188802f001a21ac03b84df018e1aba016c3110bea003443580230c6600b403886511e3642a4014802f01961abc26f8005010a0a6c03c822500f605c40a1814b033e09f412240cba152031e3ff87c3032502168f8819280531ac43ff93b5005101c633085bb004601da016c0030bea00344358023005a19842dd85ab0f26214423e82d502121a9c01e8261040a0a9a016c003062217d400680230ca23c6c19590a90ffe4ed416a8029801a22048f88c0c804701c42de800d010a187400b802905a2031c42890a9004606ec0da800d00f2089411181d7005a040c43a9513006a36640c9402d800618cc0ae40238046032c0e34023818e17f432986230c1628bc1e4802d01fa008c17a81de81fb000c28c84d723921e8c3d28789224216a43cb80fd014a02449908b87154a509c590402d851600b414b84d723921e8c3d3878910560a3c5ab80fc818f194c30c802b0af659a441682630bf501c60078003005206bc0dd85bd00e259a4179825c80e301340568085005200341688017044a075c1118199020621d2014c0850b7a00a403881c5043e07b2038c0850c3a003431485bd005201c420c875109be4d9c02686630c46087c0e5846d2a3e01a2038c6290b7a01c40ed85d3043e072a038cecf03d900a600680850c3a186431485bd002e194c839888110a6212426a86b70cfe01c401485fb018e4d9c1314071896e0034082815f023e072ca8f8071002607ca08fc15f045208ac0bc8177035a0662082c1c50197087c03c4085810a00342de865b248618a4839923b0196147c26e90a908320ac409e85d100f1032e2de865b010a18a4839921f0a9e225425881050b7a238c314865b0ffe032c3308017023e057c105846d03ce01c447b8199014220220ccc0030549041608285fa823f07343c58c0c819741cc26f854e810b16f432d866105a2032c04286ab001a12cc9a784af0962137426f811f10a2066427b867509ea238c8ae811b03924aa423641c98006051a0ccc5bd0cb6198416880cb010a137c26e8017095e12c435584b3269e047c471800d10a211b40cc81c882873c240a1827f1ba907260018079035e057c118823304be04e419441998006082c101951f22ba071c33a821d2aed047e04981058a420acc13a81b7117a233a065c00d0d1e1a4c43585f30127023432c802a810b0b442de86610cb6005c00686af27220aac2978103055a238c2fa921f286e52a404995e10a9a021408f850d024204140508437098e0e4483581150196007c0af8192820b1984471865b0bea047c090800d0cb6198447181990a5e18cc03c81bb035e057c51782330392211409c8105072e321c7248ead1d2e1bf475341998416086c0e3962110f647fc2364121812a075c82d411f89ea047c13a83e2823f13d4081852f083a132c09b8120810b16f4357865b27220aac15685f5002e0034a5482d1286e487c4718661023e075c10581990142021411b4047808e09aa0ccc1030a5e11b4044850d055247fc0cc823685530aa472d411f846206bc08f42ad80520ab4159c0030a42080a156c5bd0cb617ec2e8808c8557000c1688017054b24fc19480032b7905ee0a38120812716f432d85f511c64e44006851f2152068c09e8075072605ec26384bf07164c3c00c81c721fa1f9434640198a3e00349aa923f079e007c0498232802f000c3488017054a16f435786b72bfe00640c742a9822a064a152c003054a1e0416a42a5801a005c7448621106d0a4e329804c844f000c4058292802f089c00b826b0d2245540c2428b96f22d745cb8487171509ae17a951c844f1ed4001801709be1374aff850b044e051c0ba418580060612113c003008e06160a380d4808f) (q (ReplayFast.packedGroup 6 0x15e160805684bb1e8c914424f844a01e2122c17b246606b211cc00f047242548a080688473013411288e28153447411c80a9016a367211cc8331b5508de32e82250099000e00184f88463000c2a9422980060bca113c0030e2103e600180f8843f000c166421b80065752102c003101d080e001893e811f000c04741f980064dc20f9c0030b9107b6001948683d7000c88941e7800653a20f0c00313a5076e0018a8c83af000c43341cf80062c620e6c003164907160018b288373000c4e741b580062b120d9c003150906be0018b22835b000c56341ab80062a1a0d4c003164d069e0018b388343000c59a419f80062c720cec00313a9066600189d68327000c4dc418f800622220c6c0031109060e0018a6e8303000c561417b80062b220b8c003110d05a60018b3c82bf000c4b3415d800625a20adc00312c90556001894e82a3000c4b5414b80062cb20a3c0031675050e0018b36827b000c567413380062b32094c0031595047e0018a88823b59a401541099b3a02a47d540ab88f202ac84640fd80064e72067c1d70099032e00184f10a5e05ea03dc3c9004901de8cf802480c30f5c92c802480a7013403c802d8af61802012c02d00a601dc065897315ae009403083010f960d8c46e807b08e20d244ef406180ee01840298ad716922d82065c05300ee54b4016c017004b0184012802d00ee23bc56d402d804a25dc03b802509ae040c56d8b65231e545454c87af0e1e1c54a8b88dd012200b49b989e2810b08f403f405380c2032c03b805301b60b0404289510206140c06682a10196033c56940cb80c201dc029830101960ba458b40cb80ee18cc06594ef00a613942718ab4819701dc02983010a2a0a42033c2e92b95014e0298067152d021603b805300c2118406589bf14e1014e029802516ca019e030835d00ed014e07e806700ee014c04240fd810a01dc03080fd02120bfc030808500ee57143d7876f0f4e20ac3d285a90d3a0bd43cb9407058a2b4c06689bb0e1a447a084c07700c2021417a80850a2a2c5c03b40fd8606040417586bf0e3614dc70b875d09424402065c303125d0216033897500ee23bc56c406780ee18cc03d86ef08e2040c1248117010a0ba403b4045a24648a2012c07701960184012815508d603f40228a970486019a022c07702aa018423582c70d7a14543ca90c114e2011456940fd80ee25445b78974819701dc16381550822018205cc2cb00c613b203fc07f2b89021603095170e2a2374016809102a2112c05e937f245101ee030844b2a2e00b2012c077004a018403d80850d820c14534846b09ce5242042c07b00ee00940308ad908d6571453887af0ede237419f82cb137501ee0aa8076804b01dc0128951060a018426b807a804b021403b8891111a2b6406c830b058e0094272918c810b119403b407baa3625d203bc0031622000c03080770a3e45bc58540778006018426b95150f4e20ac03b8a8121da033410140778006080c001806100ee135ca8a87a50b521e5c58588b101a2034c29240778006257c0308ac100ee2c4c8998515162101de00b800300c22c4428a895f15820404ad690770f46385c3c48a2b15021a7403b802d2b1628b42858b07080605d203bd50f0c5e141c28591652ba2000c0a3841702ea11ca033c8dd13c1011626b86bd05ea441402286770bbe508c9e5808480c32b545ae800300c225c458682eb060601dc5af814728b604a4160832315250186001807716be2c3400b812d0492000c03b8b5f161a2d740308a93002e04b4127830105760bac35f8335156a1d943b384e50eba1d3488191350d9e0b7c63393150cee177c0e78b531686573c066815b03d901860018b0d16ba0bac03b8b5f0a5a234c07283250d3a0b1c97e8b5308f2005c26e92c7025a0bf4a7c878f0ece440c98a8b430fb615641c7802d00ce018203bc003161a0c1403d8971142a01dc549407b800623bc586407780062c3446e832100ee4ad4174811c804b1af4185802480e309f4766406788961134096406188e203ca029c003028e254417580d4805b00b45a54047819a048a016cb4f15a2000c58482eb005a25bc26b82c716de03d45a887b5169900b65688b4f00061454584913314262d4400b8249169900a6081852f24aa509409840238b3e117c033402181b2112c99792268037008c00d80210fe2001a010c02b0037000c011800d005200b42fe886b0bea0c44010801b09be220435782d5008e014c0c99065266201e403082b7043a2022030c003064206440a3935b0b59014e33684d505361f1a023c023005a17d4006801b10d6008426f86af062200a42f5954909aa014c030804701d23f3c1328e2480c332e463a826501bd011e0d5804680a70184064404784ee00f606480b101ed006e010802d06220034014802300363c6c85485fd0ca6188c00181df008e106a00dc01b004600a401685fd0042198402990a9007a01c4236403d80060b5411381a1007901c6001827b01aa31e401ec0470079006e011802d0bfa008400d866100a619b48529549001611b4001811b04f60b540f94053805a0c44006801b004221ac2fe802310a21a0c28f84dd1dea1adc02982e103c2002c83d819280a7000c006940905aa06042cd8393103a075c03c401b804200b4188800d0046006c78d807b10a1006e00180170046) (ReplayFast.packedGroup 6 0x13cc28281228063011c17a809d012a025c0184047813a025400b80b9013a11ac0c281030a3e2c14023844481730aec04e80b901aa2bdc26792c912b5035605c8af7013a133c89880f50612000c3da8b048173027428a80b923ea000c945846b0f6a2be205cc289013a02e489882ff0406150404a40b9813a55bc4aa409d8172005c001817b01c229e415d80d501b6027457e826b21de53e457987670ed21d344159193057a5024a1180cd0cee0a1c11f8da902d9038606a89c305a205ec163826b022223740e440d581c207240bd826b01a9038608180b90d2205ec1658063048614b40708a7901ca005c09880030122052c3b4876b025a20ac3858aeb01de0d1413280cd052a2ac409140e1820605ec1658063048602e43da809d0a4204ec3b4882b008e03ba05cc17b15fe03e44e1824315fa02e453c905921f502e657f936902f603e44e1824300c60b2c05c89570206039409382ff2a2602440ae80e1025a2baa0aec0f91386052e0bd82cb048604ee135833e825b1da43b5882b0e1603bc05e80cd0882062c57041278ee20cf424f87ee81ff0b1413282d28173090c05c40f995fe2274450817b01f2255c10c8afc81f305ec57f8afd2be6237453c40e18616545c4ab409d8daa0254570809515fe0254001809d12ae1164124836308de09ac08b409d84920b040938307229e217c19e87651c2e529cae3809103922bfc575862f04ca07c421b405b908a007c14b805a812b036c00182c10a06033404a81c90235025600182c101b6140c066810309ae03d40a5812280430a5413280248007000c1418b0100060b1c0108ba7012a1f2c17486c1060a139c07082d113fd02560108003025a02545d3809786121a2c15d84d708d603fc12f92d8812b0a0c001405781421c52010c0950006025c0108243025a015c04e88dd274902761b18020812f04b404a844b08ae008402b8131094a03e404b836316d1025e09680210206000c0c582c700fe0ba45c793e7013a025c40e8b9a81f304b40c48002812b05740108057094a04c4001812d24521e942d4813b01221ebc387880501ca025404d881d2ba227fc3cb80f882bb000c096815d031301fc580415d800604b491487af0ede019a09dc0210206062c001802100ae04c4048812d24521ebc38788050f461e2434e80e50a5e05741b1846f031227fc4f489f105d60f4ca84813b07060a54265418991ba00820aec0030042015c0988091025a48a43d7870f100a271401088dd00af04b4010810300061f2c02b8b01088a0a14066805d03160d8c237812303be052e28f827880af000c3e58057025904a62b58eb48007000c0a581a7025a135c28f81292a2a269c3d386771056137473b9161019a0d7c80790ed25ee06743e5822f05bd000e240800282430f6c0904147a29a1252080c265086100860c481a7025a0574094802117061f2a010c147031204a401081cd0c5e0574080812d034e1454a87850709ae03648b487a30f4e385c41591652ba243e40ce402182ba04040968189034e1454010418983120a3c580418982ba04b411c82ff060e0c0c3e581c909ae0364ae287a710564fbc4e282d1031108e6941812c83ff17f411c401d83fe00720a7c4ff029d0a060ab828085c30c4c06440998a42026216fc6950ded08c636a823085bb0e5c23842d5872e0dfa012c3cd00490b4e1e28024859b118c01242c588ce0092161c3b700490af61b5802485730dbc01242b78762009215ac3ad00490ac61d48024855b16fc01242ab8b760092154c36d00490a9e1de8024854b0f0c012429f8782009214dc3bb00490a6626d8024852f0e34012429589be0092149c10302e50a3e477815c850b571426b80db0582478a0a3c15d028e069c4778b00828f057409685150506051c899812882bb0574141899284f712e4a6f422f8b820092110c6f302dd032e1e48025044208bc0658caa845f0e641cf8ca884430f241108024841b00cc39c839d041908867d18cad07363e72107cfb10e9603a2106ccaf03f631920fac1f51c7507fe71f81f51cbd07de149823283cb20ac29a920701dd06960158659000d050e0a1819782f6285408f40b199723df40588d5c83230af48f541418206046c01a8172822705bc067881c821f054c290820f045d042e6c6808c81973e6c1ce8fa2811f049c0e4408387960092019c03d03be043c089808303ee07940198141021619646c683ff0cae023a063c4690049023e234820d0049020e08781ff022500c600b8b04800b0694002811b006200d40068a01001e1744839882917c6065c13d40518c4a10da002c031023600d414281970d2a001434f84ff019500c60638285034a014462b8221006101460638c57051e014462b826d001a046c0d280830dc62764142950f0d2a023c0c885af041e52120c8d2bd2909014662b811b00a20a44463819080a30a540638c57034a0a14041821d0d2a014415b4295818e315c136811b22ba4af40d2829b044a1baca42808f1d210a461108078818f031c62b828f84420692063cc7b053e00c406341a5834a083c03c428b801a315c441846f06cd07660ec882882d702040b583990039099e1e48267004909ee002869e84ef003ca5a807880d701ac0124273a30648a2132c3890049098608e85fc84bf036c3d187a70ea620ac14a826521d9097622489e504b9)))) (q (q (ReplayFast.packedGroup 6 0x66201cc2db002d00c60c38004805318dc32e800280471fec3b782be802f027400b802900c600c401140178052005c011809d006304444e340178046090c165801709da02740788111025e1a544ad8af70a5e00c401c80e5258e112c1328aee802f027401180470006005c0888b04808f135c01182cb08c203d4afd803901b258b201cc4d704860b2c91482730f4e1ebc17f882b0e1e4fbc40280d71d4900c612182cb08ba4e3447a82730f5e035c17f870f042e544a011c023008e06b2011c0390046060404e84d728ce1e9c41584570a2600a40c980630062060c34a851f09ba2bc480782c901ae036406681e502aa502429782b1258d011e0118181013a135ca3387a7105600a41bb81928073008c0c0809d08ae00a40c98063199e008c0c0809d08ae00c40c1869500523e1414a803917ba2f7c9e9806f006a046a01cc0291f0a0a540118181013a135ca3387a30f12064c01881830d2a0724297810301ca011c0da871501225294a3995090072000c1c182ab05a5011e7c2807f04ca00d402384ca80ff3e1413294a500de10c428093d280470274014819300c6008c11d807f1f0a32ba03fc4d7004604cca8a87a90fa200a401881830d2a0a5403f80910106000c23095890b3a077400286b5020a0722041c07f01220a5426b8023026654543d7870f0052064c11d80630556031c08e905305a601ec0da8297089601bc05f8037040101fe14a84d7004604cca8a87af0e1e00a40c9823b00c651cc05e800308960aac08e80ff0369008e014819300460244a3981ff0005008e03f80291f0a24649c687a90fa21e9c8de845d09ae064c03180310306020c0118003117617f40da8911283d008e31982470b3e008c16e8a310c9901fe014819300c600c40c1869500fe000c1239473207e118404887af0f521c3c3e88083010a0b340da90e7194a0552042c0290326000c12382950a42018c0188183199e102420285df05720ad4325806f0862039c0f540838a1207c438a81c880ff0a5415585fd018e08dc06e8f2f014a0ae428084fb0d3d00a605688dd005201fc0c0852102e20214001809d207e1e9c41587a31c2e118405682d10d2a07240aa820902ea046c06c80fb019a44f4095822f01060bfc0be881c80ff0214001809d207e1e9c4158461015a092407581c90236033403f80d9227a04c203fc07f12b503ae46e80ac81ab13d413840ad810a000c04e8031024e060a042c03101d6021401480d50bfa027426b80ad049a1a54096951502221e942d48797035a237447b84dd0392053c0ba412d810a00a406a8017013a22ec0998147160903560c0809d02222b92042c029010a04b404e8017027a06045738ae5047a0bdc53488dd01a904f609680850b7a0b4409e8295117e41c209ec12d023a1484042809d08ba4e343d187a51c2e1e24881814b02ba04f40b68e93036a0e1451c88dd02a905b604e85150bbe08a46cd415d822202720a5c085025a02749c687af0e1e11740998b05047a24ac048813b106647a40a3caef1a364ca209dc11d0a42102c1348406825b02140018241013a40fc3d7870f025a051c848813b045d051e0968003013a40fc3d7870f04820a5409dca8b040e01ca096c029025a2b94001809d207e1ea43e887af0e1e118426b8241010a0b44327864b0b3a182c09d8b052122490c306829515de01945ac83d728d504ee0018241013a40fc3d487d108c2192c30584d70c9e167404282d1027641c446e91f3288a072483e8f94827702141689532825b000c04e903f0f521f443d2910308c2135c120808505a217a428a93f72b12182c2ce8147025a04f409d82292b3d051e00185e905ee4734365413b813a1aec3c7925505fe4fcc0aa412d846247343644085813a00c40c1808514f903ae0788182805300a4075809d08ae04b4098c2d1052a08bc8388677013a23740bb81c9039641e403581250222485c57b412d81e200a2093c24900fe29f2078c09d0062044453e40eb813a03ac088802881d700a4229806509b20274a3387a701d60d8457b851f09ba0b1c0f240eb80520b1c2944029813a03ac2de80030b3a08bc09985e708a6019426c94670f4a1e9c88191bd105612a44cf802881d704cc078845300ca13640c6818f030e027481e87a30f4a1e9c89085a9220646f441581270cee208c01481ad0bce178c2f6851f09ba07940018017027a079cad3825b223612ac075921508ee1e62093c03103060b7c3cb81ac8053146c1f286c90d961aec01481e681e300c40c182d10d2a0a5435b402989ae00c40c19217223606b406c802902a900c614480f10062049c081809d09ae04cca8a87a30f4e44844159677032616f4096813d03ce1a2c36b860b02620174032813b03021fdc10f80cd054104ee063865d04c201ea098c031013a135c099951525461e9a096c0f10f6a049e07880170062055409e904d013903c60188003013a049c0994083852a06b491487a71056135c12280f10f820d7c02e86772412020a093c51508c248a43d3882b0f4a440c3c284d70512087c0c890ed0a3e13740a38065019a0d7c15e8e7724ae0602073c2a90d3a14b4073829709fa132c23e88208223038403f410187ae040207cc05701425202077c11b02060722070c24901b7006c00140d5a7ba2b9a05cc6230005025e2fe8002812b0e0c8688264808f) (ReplayFast.packedGroup 6 0x2e015801b0bfa01a4007803b002e00340ca941f07b213ec29092730082211409c8327006e074c066800b103a18b479e40378bfa003c01d800d1f0a594c041804f007d00ae0038037021600aa01bc3ff018e195c015808d041e083401b96530022232200fc5fd003d016e0f78254804f009c6c689a480ab0324074864701e5007e00f840680970abc7d8403f921a47ba01ed3d32ca500be0e48ea08033198400c40218dc60082012c5cb07b900860e38004803700240f4800f0af2006c13b401f8012003a000c03d0002191c31f814c80331d640014009807e002484a924d004200247048153007e16044818a2f02ce42540558019005e007c02d828b00d6049200fd399046608d40bc8177079e173c84f4019804200247048153007e16044818a2f005e059c84a8055011200941e7816f003e01f4045850700323b9c0254019853202940d880a9003101f605e81c8804b05e401281f700b7474c0e44055824a01acabe404b8392010e04d8808804b0a5c0358179004900be00980d102dd008601080090b0200fc0b38903212a054c017801100260154abe81c90136016a017c04d001228bc2c0803f1206054c1104021801228bc2c0803f02ce240c84a815300d6044a004c009056500762fb8828801300842c0803f23de1234017800907fe004c0b9957d02a6053c026815303b10026010802f23de0af4004800308be0072017c10d004247bc15e848d001200442c0803f120602ac0a98089039221140438139005e0fec16e850d0722522c02184ca805f00848f7848d0922160484a80ab02a600bc1ec882900fd00be79785f7014a06fc0178610808719bc03e400980420acc8f782bd0b0200fc16a80210026010c004804b0103026c0e4404b8bfa013405d957c801312342fe9095009a0084009803f0b02054c004817318ae07640a74009891a01340088581007e240c0558153021a0024027804b011207242658085008e0f644144047899614343708046801300fc0a981c903a621140048327002e4f2c04040218b0200fc481815302de008416a881d013217f40674099807e008404c96530006117c391409b826a026a04cc153007e1604481816f00420b5440e83ff019d0086087803f0b02240c0a9816f057a552c01082c30392026c4044021807e160448182bd013209d401f85811206054c0b7810f057a552c052809b01460b3c010409b8272002204cc2bd212a16040df829b005e153a044c52f039101f6830859103450156077812280733ce408b80391ee9011e3378e6a8083005c02080a1001203948ae80c1008e0b5c02a404180fa00240728089026a457402080c0811301e401d800901860a4a03ec0850012038c07280c300fa04d4076814100761b8c00780050ba2071c0e1821b2c6501f604280890012039406184bd020614bc09f81150a1a095c03e40858012039406184bd0a5e02140ac806d026a026442280351011026612b8098810b0024036813500fb01cc02380ad00ab369c6ba40479b3e3df40538d5c808301f400b403d8002046431e816280170bbc17482a3034203f48f687c1025e19dc032806305560a542e680468013040ca899043022a0214004800b006a0104297803d00e6015404d850d04b21544af1403da0a2026c01e80de813702fc00b407d81ba4e02020c085006a00ec00595130206010403c4055802e43fc069404181ae14bc007802b00aa0c5400180730142089410e8859002e02fc83e85a104a643fc144804100fa113423080b3049206ba042c0852a26005c06b80b101ce08940628145013600f406480af01be0274b2982a5018e03ac07440e781ae03140cd40b181ae02c40738f5d05b603147e540e7844a405c04d8cc928f23e64b2982a5018e03ac80940b181ae0b5c0738225018a35747ea809b01623df4b2980b5013a0a940638fcf01d718f400140e785ae0b6406b8f4b018b03148e940d782b2055c00b819b01ae037616c82d71e95035e0ac8157002e4e040cd4085aa26028404240d398520b5c61e408580360212059cd51016632ba05fccc905ae02c205ec35923a5027604e9478815f03dc05a80c8813b02bc079408588de0e940799011010a027406280af9f9a02b616b8016810b05640ab8084813b474ca89408782060344069800d10b502160bf801681070584007408185d20bbc07e407fa7a6029203ed02d1e4e333c81581291dfd01ee0e291b3036501be05081008067059432d8002804b009403d81c7053228ba018cea10053399c05a8d0e803b397400e8005006200a472780810066342c057924b00fa08b411581bf03763a3c7238e991cf20b6414681d080673a7472e801d000a00a472780811a16492c03e81bf03764edc74c8e7921120ccc3a0909a805300cc72e80af2496001400e8225005100ce1098e3d1a1602040188e5d015e492c1488005049e087474780331d3a391c19787270e52161c39887431f86092c73c863d2a3100ce040861b1d3209bc0e08e788053082c0df8028803b084400e800509d20d4c6c682ad023a1be403d401d800a00cc037807f1a0223ac2e886050bf616d400e407f89d200cc704835280df020410981fd03c63a6c7048e4e806700cc04081fb1a1500ce10880872cd201bc0fe816b104e00ca037cdb51d2a209c1cd8c84803b15e400e816b073207d2023c2e905de)) (q (ReplayFast.packedGroup 6 0x1407081c91ccd0036009802301e6003400b401f9f5201c408b40078012001c6a3401dabf209fc7d44015800a004c01180e1007100361748005800a142c00e4005800a005400284f7003e048c00683270391007e136801d800a00569598a370c4e088c019400d8026008c002800d002e21642ee85470c5e533401d803501e50016002803f02d1001e00994471f49001600281c9000e007403280130002008c66788dd1f09001e009801d0002019426c80050112072401180170d82009c00f81970a264d7491c87a7237a246405080070c1609ec21a84330966131404a84f5007a1f940d54007802600140e4801d09b2005c3608027003e065c28992390142008c9ae87a7237a1e8c89081d700ca0004003829d0206022436d86d705fe129c02093492a72005418b81aa804f004c021884d008e047a00fc013035e06cc2899238800f004c0118187000d00760098023006e01240258513003a00c414e401d8026008c02584d726ba1ea43e887a322420124002808903921b546e98045009e024414a80170d82013403d8265004e010406a801d003e10da013c2ff026e009a025c1970093004c01b80050392040c0118ca500ae024402481e1035e0114031804b0e1101260278053037100de009822f052a00fc01181a12122144c0ed80318d0e005a013c6d90db61a1430583f4802b1a4c2d88074800b005493580050daa005c0a18013006e008c26b8b72800b004c01181a109ae4d7401387a303b644840024027a4d6005200cc03b0061005600c81510d7a004c0a8851b0092057c01384d726ba1e9488186c9002619dc0af81510a3600c400a801b1d2e508c0ad8361090655f402e82a5106a46ea00cc6d501b200640188439052a55f402e82a5007e004c0d082270a2614c434a9148802b014400a8eaa8033004c01480011d41004e01f8019007e004a02acfbb04fa3b52008c10d022a004201fc07305de005a01ad01105ae3f32017c5770069007e305801e802700bc26b80130a721ebc3b780e100ce005a000c001007e036a01dc0db000200ea029c25d01b500ce000803301b500b606d8001005901460008092803b036c000801c809f51cc06d404d8b46036a025d09301b5012600081f901b5005606d80010029011e02f80da8023036c00080108017002c06d4045848e036a021c60d01b500de2f380da806b000485a80da805f00045bc402b887e036a014c45101b5009e22a80da8047116406d402188c2036a00fc64b01b50066000819e8027036c00080130052104c1b181c88027036c000802908c211647c18b7901b6000422c8461039e092422f8295002608bc84883191539004e00080db08b211840e789e700262a74a1383090045004e00080db08b2118422f841304ca10e404780f912f5001e7c28cce800b46cc00b40038002069404640018006000400285210392004c0f884050012093c6c94003800200840218009002e007c00280070002000c02a801908be012c6be958d045a00aa00fc005000e0004010801902a60024203831510e6000c037801f0a9a00040108043000a002400b803704c64474a66802b05c1008600080370242040c1598809006a004c14080788027001c002801880030cec000811d000e001400982f904cd004e0138005023a1e8401080490146040c0098027000a04743d080210092028c081852f0a42474c23f8671036e098a010c005000207541788016802700d40c540018026008411e81a10896117400081a88043148408e80050042101413181f10392026c04f81d4804f001408e852122cd00060028001004d0086002800100261174010802781720182010c01308ba112c002811d000e032c02e81a9058e51440978769170a20ac8e18076802700840098027000a351c002811d000e032c10086f9080d009e11e81a1064e005c190816903b601148d94021800a00ba009c041023a001413140018482001c002813b004e004c03c8251004218ec02d80008027001409d85210ba2180c0094037820601b404d818a800f00dc0038005001a011c0268ea30092085404081bc809b09241238461016e02d431f81e118ca361c0df824e808f00147d5845f01660a9c018808104c500de002911d021200ae002952a800f001c00280370056025c3d081490119001e0028007000500ae015809680870014004820b080d007e319959c8007007c00140278c66009a01fc63327a900ee319846e806f098400140338c66014a016c633005900ae02c8002804318cc3ab401d8c66081200ac63303d9004e31988ca802318cc84f400b8c663632002c00b001a004400280152af9004615981c9008207cc009802b0016003400882b303920224020813703e6202414f82b70996013418a801c80230034005802b003600440ca8107000a00541178020802b01ac10a40118566002c29081c901120434020813703e6088c0088809054a00ca008c3fd10120a7c15b8013008d002e01d81c90206062c02081390016005c17780c080171484015801b00160b741eb840b062a00ec0e481030316010409c8037006a594c00a8391007e0044a454013978a2f2c0538c148023004c0088003002e0a0402b825305c2092407e403f87ae4a44028847d1d7900ee01b811b006a594c0248d92806f55f40e481030086062a005c00b0056006c2fe81c90329) (q (ReplayFast.packedGroup 2 0x1401d8c11022e303c0058079002a00242bd80111bea502400e400b801a004c2e8800b005e007a003c00d0026000c002803b000e003a009c0210026005a006c003001900160708004802700ac009401b8052004a00bc03f171500360028013002e0284006801b01c209949e080c9004a00bc0168054802f) (ReplayFast.packedGroup 0 0x30002001400d8faa8007000c00680188007001c00680130006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33983 : (runProg 6 (evenMask 217) (s33983,get4 s33983 0) p33983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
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
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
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
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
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
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h64 h70 h76 h78 h87 h88 h90 h93 h112 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3955 u112 112),Z7787,(R u1 Z3 1)⟩,⟨Z1112,Z5414,Z1112,Z1112⟩,⟨Z1983,(R (R Z6348 u64 64) u128 128),Z1983,Z1983⟩,⟨(R Z2781 u126 126),Z7239,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u1 Z206 1),Z4510,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1327 26),Z5663,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2155,(R Z6773 u16 16),Z2155,Z2155⟩,⟨(R u124 Z2986 124),(R Z7362 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u45 Z634 45),Z4690,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1573,(R (R Z5748 u93 93) u126 126),Z1573,Z1573⟩,⟨(R u109 Z2322 109),(R (R Z6919 u16 16) u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3373,(R (R Z7482 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u87 Z980 87),(R Z5293 u112 112),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1782,(R Z5838 u112 112),Z1782,Z1782⟩,⟨(R u113 Z2558 113),(R (R (R Z7030 u64 64) u70 70) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3665,(R Z7646 u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z35,(R Z4246 u126 126),Z7833,Z35⟩,⟨(R u87 Z1188 87),(R Z5458 u93 93),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2028,Z6518,Z2028,Z2028⟩,⟨(R u87 Z2822 87),(R (R Z7282 u64 64) u128 128),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4535 u93 93) u112 112),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1391,(R Z5685 u126 126),Z1391,Z1391⟩,⟨(R u43 Z2214 43),(R (R Z6817 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z3080 124),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R Z5203 u112 112),(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨(R u87 Z1615 87),Z5768,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6944 u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3464,(R (R Z7538 u64 64) u128 128),Z3464,Z3464⟩⟩,⟨⟨Z1003,Z5319,Z1003,Z1003⟩,⟨Z1858,(R (R Z5864 u112 112) u126 126),Z1858,Z1858⟩,⟨(R Z2649 u60 60),Z7139,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3756,(R (R (R Z7672 u64 64) u88 88) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4308 u126 126),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u8 Z1217 8),(R Z5476 u112 112),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u8 Z2053 8),Z6646,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2852,(R Z7303 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z414 1),Z4574,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u12 Z1419 12),(R Z5708 u93 93),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u107 Z2236 107),Z6850,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 Z3121 45),Z7419,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z775,Z5249,Z775,Z775⟩,⟨Z1652,Z5790,Z1652,Z1652⟩,⟨(R u49 Z2505 49),(R (R Z6972 u70 70) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3545,(R Z7576 u88 88),Z3545,Z3545⟩⟩,⟨⟨Z1035,(R Z5367 u93 93),Z1035,Z1035⟩,⟨Z1881,(R Z6064 u70 70),Z1881,Z1881⟩,⟨(R u124 Z2674 124),Z7189,(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3800,Z7693,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4365,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u26 Z1311 26),Z5498,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u8 Z2069 8),(R Z6724 u70 70),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7339 u16 16) u88 88),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u107 Z554 107),Z4628,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1488,(R (R Z5727 u93 93) u112 112),Z1488,Z1488⟩,⟨(R u45 Z2299 45),(R Z6892 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3250,Z7442,Z3250,Z3250⟩⟩,⟨⟨Z922,Z5269,Z922,Z922⟩,⟨Z1742,(R Z5812 u126 126),Z1742,Z1742⟩,⟨(R u49 Z2526 49),(R Z6997 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3595,(R (R Z7617 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨Z1096,(R Z5388 u126 126),Z1096,Z1096⟩,⟨(R u109 Z1936 109),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2736,Z7220,Z2736,Z2736⟩,⟨Z3873,(R (R Z7753 u64 64) u128 128),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4208,Z7792,(R u65 Z20 65)⟩,⟨Z1126,Z5445,Z1126,Z1126⟩,⟨(R Z1993 u70 70),(R Z6452 u88 88),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2786 u126 126),Z7246,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4515 u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1360,(R Z5667 u112 112),Z1360,Z1360⟩,⟨Z2178,Z6779,Z2178,Z2178⟩,⟨(R u43 Z3016 43),(R Z7366 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4702 u112 112) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1579,Z5754,Z1579,Z1579⟩,⟨(R u109 Z2326 109),(R (R Z6924 u16 16) u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3392,(R (R Z7488 u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨Z990,(R Z5301 u126 126),Z990,Z990⟩,⟨(R u107 Z1815 107),(R Z5843 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),(R (R (R Z7036 u64 64) u70 70) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3680,(R (R (R Z7651 u64 64) u88 88) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4254,(R (R Z7839 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R u87 Z1192 87),(R Z5463 u93 93),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2035,(R (R Z6530 u64 64) u128 128),Z2035,Z2035⟩,⟨Z2830,(R (R Z7289 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4546 u93 93) u126 126),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1398,Z5689,Z1398,Z1398⟩,⟨(R u43 Z2223 43),(R Z6822 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3093 124),(R Z7392 u16 16),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z5211 u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1621 u93 93),Z5773,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z6958 u64 64) u70 70) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3489,(R (R Z7560 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z1007,Z5323,Z1007,Z1007⟩,⟨Z1864,Z5964,Z1864,Z1864⟩,⟨(R Z2654 u60 60),Z7159,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3761,(R Z7676 u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4328 u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u8 Z1221 8),Z5482,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2057,(R (R Z6688 u64 64) u128 128),Z2057,Z2057⟩,⟨(R Z2861 u64 64),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z449 65),Z4586,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 (R u12 Z1427 12) 26),(R (R Z5712 u93 93) u112 112),(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨(R u107 Z2240 107),(R (R Z6862 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3179 u64 64),(R Z7424 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z830,Z5254,Z830,Z830⟩,⟨(R Z1672 u88 88),Z5796,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2509 113),(R (R Z6977 u70 70) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3557,Z7586,Z3557,Z3557⟩⟩,⟨⟨Z1039,(R Z5372 u93 93),Z1039,Z1039⟩,⟨Z1886,(R Z6108 u16 16),Z1886,Z1886⟩,⟨(R u49 Z2694 49),Z7193,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3817,(R (R Z7704 u64 64) u128 128),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4476,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u26 Z1315 26),(R Z5504 u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2087,(R Z6736 u88 88),Z2087,Z2087⟩,⟨(R u113 Z2921 113),(R Z7343 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z559 u76 76),Z4648,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u26 Z1520 26),(R Z5732 u93 93),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2309 45),(R Z6904 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3260 u128 128),Z7448,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z933 u90 90),Z5273,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1756,Z5819,Z1756,Z1756⟩,⟨(R u49 Z2530 49),(R Z7003 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3616,(R (R Z7629 u64 64) u128 128),Z3616,Z3616⟩⟩,⟨⟨Z1100,Z5393,Z1100,Z1100⟩,⟨Z1955,(R Z6304 u88 88),Z1955,Z1955⟩,⟨Z2749,(R (R Z7226 u64 64) u128 128),Z2749,Z2749⟩,⟨Z3877,(R (R Z7765 u64 64) u128 128),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4216,(R (R Z7807 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z5449 u112 112),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2008,(R Z6472 u88 88),Z2008,Z2008⟩,⟨(R Z2809 u23 23),Z7253,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z300,(R Z4519 u93 93),Z300,Z300⟩,⟨Z1381,Z5672,Z1381,Z1381⟩,⟨Z2201,Z6788,Z2201,Z2201⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4716 u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1588,(R Z5759 u126 126),Z1588,Z1588⟩,⟨(R u45 Z2330 45),(R Z6933 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3432,(R (R Z7500 u64 64) u128 128),Z3432,Z3432⟩⟩,⟨⟨Z994,(R Z5306 u112 112),Z994,Z994⟩,⟨(R u107 Z1828 107),Z5849,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2612 113),(R Z7062 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3707,(R Z7656 u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4274,(R (R Z7845 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5467,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2044,Z6556,Z2044,Z2044⟩,⟨Z2834,(R (R Z7295 u16 16) u88 88),Z2834,Z2834⟩⟩,⟨⟨(R u8 Z365 8),Z4554,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1409,Z5694,Z1409,Z1409⟩,⟨(R u107 Z2227 107),Z6832,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7399 u88 88),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z750,Z5215,Z750,Z750⟩,⟨Z1630,Z5778,Z1630,Z1630⟩,⟨(R Z2456 u64 64),(R Z6962 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3498,(R Z7567 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z1018,Z5353,Z1018,Z1018⟩,⟨Z1870,(R Z6036 u70 70),Z1870,Z1870⟩,⟨(R u124 Z2663 124),(R (R Z7172 u64 64) u128 128),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3767,(R (R (R Z7681 u64 64) u88 88) u128 128),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4332,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1280,Z5488,Z1280,Z1280⟩,⟨Z2061,(R (R Z6712 u64 64) u128 128),Z2061,Z2061⟩,⟨Z2867,(R Z7328 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u78 Z492 78),Z4600,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u124 Z1448 124),(R Z5718 u93 93),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u43 Z2244 43),Z6874,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3183,(R Z7430 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5259 u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1677 u88 88) u128 128),Z5801,(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u113 Z2515 113),(R (R (R (R Z6981 u64 64) u70 70) u88 88) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3569,(R (R Z7596 u64 64) u128 128),Z3569,Z3569⟩⟩,⟨⟨(R Z1063 u23 23),Z5376,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1890,Z6208,Z1890,Z1890⟩,⟨(R u113 Z2714 113),Z7198,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3829,Z7728,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4488,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u26 Z1319 26),(R Z5654 u93 93),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z6752 u88 88),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨(R u113 Z2934 113),(R Z7351 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4660,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1528,(R Z5737 u93 93),Z1528,Z1528⟩,⟨(R u109 Z2313 109),(R Z6908 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3318,Z7455,Z3318,Z3318⟩⟩,⟨⟨(R Z958 u23 23),(R Z5280 u112 112),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1771,Z5824,Z1771,Z1771⟩,⟨(R u113 Z2550 113),(R Z7007 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3620,(R Z7635 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z1104,Z5399,Z1104,Z1104⟩,⟨Z1962,Z6320,Z1962,Z1962⟩,⟨Z2757,(R Z7230 u88 88),Z2757,Z2757⟩,⟨Z3881,(R (R Z7775 u64 64) u128 128),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4234 u112 112),(R (R Z7817 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z5454 u93 93),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2021,Z6494,Z2021,Z2021⟩,⟨(R u87 Z2817 87),(R (R Z7264 u64 64) u128 128),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4528 u93 93),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1387,Z5679,Z1387,Z1387⟩,⟨Z2206,(R (R Z6805 u64 64) u128 128),Z2206,Z2206⟩,⟨(R u107 Z3041 107),(R Z7383 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z716 78),Z5193,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1605,(R Z5763 u112 112),Z1605,Z1605⟩,⟨(R u45 Z2335 45),(R Z6937 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3439,(R (R Z7521 u64 64) u128 128),Z3439,Z3439⟩⟩,⟨⟨Z999,Z5315,Z999,Z999⟩,⟨Z1849,(R Z5856 u112 112),Z1849,Z1849⟩,⟨(R u113 Z2617 113),(R Z7109 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3719,(R (R (R Z7666 u64 64) u88 88) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4288,(R (R Z7851 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1212,Z5472,Z1212,Z1212⟩,⟨Z2049,(R (R Z6597 u64 64) u128 128),Z2049,Z2049⟩,⟨Z2844,(R Z7299 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4566,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1413,(R Z5701 u112 112),Z1413,Z1413⟩,⟨(R u107 Z2232 107),(R (R Z6838 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z7411 u88 88),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z758,(R Z5220 u126 126),Z758,Z758⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5784 u126 126),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6968 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3517,(R Z7572 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z1025,(R Z5363 u93 93),Z1025,Z1025⟩,⟨Z1877,(R (R Z6054 u70 70) u88 88),Z1877,Z1877⟩,⟨(R u124 Z2669 124),(R Z7179 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3793,(R (R (R Z7686 u64 64) u88 88) u128 128),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4350 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1305 u90 90) u93 93),Z5493,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u8 Z2065 8),(R Z6718 u70 70),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2887 u128 128),(R (R Z7334 u16 16) u88 88),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z4616 u126 126),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1468,(R (R Z5723 u93 93) u126 126),Z1468,Z1468⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R Z6882 u64 64) u128 128),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R Z3234 u64 64),Z7435,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5264 u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5806,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6988 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3578,Z7603,Z3578,Z3578⟩⟩,⟨⟨(R u87 Z1072 87),Z5381,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 Z1924 109),(R Z6233 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2725 113),(R Z7215 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3854,Z7737,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z4498,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u26 Z1323 26),(R (R Z5658 u93 93) u112 112),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6767 u16 16) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u26 Z2953 26),(R Z7356 u16 16),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4674 u112 112),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u26 Z1537 26),(R Z5742 u93 93),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2317 109),(R Z6913 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3327,(R (R Z7460 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R u87 Z968 87),Z5286,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1778,(R (R Z5830 u112 112) u126 126),Z1778,Z1778⟩,⟨(R u113 Z2554 113),(R (R (R Z7021 u64 64) u70 70) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3639,(R Z7639 u88 88),Z3639,Z3639⟩⟩,⟨⟨Z1108,(R Z5408 u112 112),Z1108,Z1108⟩,⟨Z1969,Z6336,Z1969,Z1969⟩,⟨Z2772,(R Z7234 u88 88),Z2772,Z2772⟩,⟨Z3885,Z7782,Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4190,Z7788,(R u1 Z8 1)⟩,⟨Z1113,(R Z5417 u126 126),Z1113,Z1113⟩,⟨Z1990,(R Z6404 u88 88),Z1990,Z1990⟩,⟨(R Z2782 u126 126),Z7240,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z4512,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1328 26),Z5664,(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2175,(R Z6774 u16 16),Z2175,Z2175⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7363 u16 16),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4692,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1575,(R Z5749 u93 93),Z1575,Z1575⟩,⟨(R u109 Z2323 109),(R (R (R Z6920 u16 16) u70 70) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3375,Z7484,Z3375,Z3375⟩⟩,⟨⟨Z982,Z5294,Z982,Z982⟩,⟨Z1784,Z5839,Z1784,Z1784⟩,⟨(R u49 Z2576 49),(R Z7032 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3671,(R Z7647 u88 88),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4248 u126 126),Z7834,(R u1 Z36 1)⟩,⟨(R u87 Z1189 87),(R (R Z5459 u93 93) u112 112),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2029,Z6520,Z2029,Z2029⟩,⟨(R u87 Z2823 87),Z7283,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4536 u93 93) u112 112),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1392,Z5686,Z1392,Z1392⟩,⟨(R u43 Z2216 43),(R Z6818 u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 Z3082 124),(R Z7388 u16 16),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z5206 u126 126),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u87 Z1616 87),(R Z5769 u112 112),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z6945 u64 64) u70 70) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3465,(R (R Z7545 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨Z1004,Z5320,Z1004,Z1004⟩,⟨Z1859,(R Z5865 u112 112),Z1859,Z1859⟩,⟨(R Z2650 u60 60),Z7141,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3758,(R Z7673 u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4312,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u8 Z1218 8),Z5477,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2054,(R (R Z6652 u64 64) u128 128),Z2054,Z2054⟩,⟨Z2853,(R Z7305 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z434 65),Z4576,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u12 Z1421 12),(R Z5709 u93 93),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u107 Z2237 107),Z6851,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3143 109),Z7421,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z776,Z5250,Z776,Z776⟩,⟨Z1654,(R Z5791 u112 112),Z1654,Z1654⟩,⟨(R u113 Z2506 113),(R (R Z6973 u70 70) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3546,(R (R (R Z7577 u64 64) u88 88) u128 128),Z3546,Z3546⟩⟩,⟨⟨(R Z1036 u88 88),(R (R Z5368 u93 93) u112 112),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1882,(R Z6094 u70 70),Z1882,Z1882⟩,⟨Z2677,(R Z7190 u88 88),Z2677,Z2677⟩,⟨Z3810,Z7695,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z4470 u93 93),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u26 Z1312 26),(R Z5499 u112 112),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2076,(R Z6727 u70 70),Z2076,Z2076⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z7340 u16 16) u88 88),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4632 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1489,(R Z5728 u93 93),Z1489,Z1489⟩,⟨(R u45 Z2300 45),(R Z6895 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3252,(R (R Z7443 u64 64) u128 128),Z3252,Z3252⟩⟩,⟨⟨(R Z930 u90 90),Z5270,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1752,Z5813,Z1752,Z1752⟩,⟨(R u49 Z2527 49),(R Z6999 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3613,(R (R Z7622 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z1097,Z5389,Z1097,Z1097⟩,⟨Z1939,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1939,Z1939⟩,⟨Z2742,Z7222,Z2742,Z2742⟩,⟨Z3874,(R (R Z7758 u64 64) u128 128),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4210 u93 93),(R (R Z7793 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1128,Z5446,Z1128,Z1128⟩,⟨(R Z1994 u70 70),(R Z6454 u88 88),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2787,(R (R Z7247 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R Z244 u70 70),(R Z4516 u93 93),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1361,Z5668,Z1361,Z1361⟩,⟨Z2195,(R Z6781 u88 88),Z2195,Z2195⟩,⟨(R u43 Z3018 43),(R Z7368 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4704 u112 112) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1582,Z5755,Z1582,Z1582⟩,⟨(R u109 Z2327 109),(R (R Z6926 u16 16) u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3395,(R Z7489 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z991,Z5302,Z991,Z991⟩,⟨(R u107 Z1818 107),(R (R Z5845 u112 112) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3683,(R Z7653 u88 88),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4256,(R (R Z7841 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R u87 Z1193 87),Z5464,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2038,(R (R Z6532 u64 64) u128 128),Z2038,Z2038⟩,⟨(R u87 Z2831 87),(R (R Z7291 u64 64) u128 128),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4548 u93 93) u126 126),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1399,(R Z5691 u126 126),Z1399,Z1399⟩,⟨(R u43 Z2224 43),(R Z6823 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3094 124),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z747 u16 16),Z5212,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1625,(R Z5774 u112 112),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6959 u70 70) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3491,(R (R Z7563 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z1008,(R Z5325 u126 126),Z1008,Z1008⟩,⟨Z1866,Z5988,Z1866,Z1866⟩,⟨(R u124 Z2659 124),(R (R Z7162 u64 64) u128 128),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3762,(R (R (R Z7677 u64 64) u88 88) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4329,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1223 u23 23),(R Z5483 u112 112),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u8 Z2058 8),Z6694,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2864 u64 64),(R (R Z7320 u16 16) u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z455,Z4592,Z455,Z455⟩,⟨(R u12 Z1430 12),(R Z5713 u93 93),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u107 Z2241 107),(R (R Z6868 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3180 u64 64),(R Z7425 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5256 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1673 u88 88) u128 128),(R Z5797 u112 112),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2511 113),(R (R Z6978 u70 70) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3563,(R (R Z7587 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R Z1040 u88 88),Z5373,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1887,(R (R Z6166 u64 64) u128 128),Z1887,Z1887⟩,⟨(R u113 Z2708 113),Z7194,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3818,(R (R Z7711 u64 64) u128 128),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z177,Z4480,Z177,Z177⟩,⟨(R u26 Z1316 26),Z5505,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2096 u112 112),Z6739,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u113 Z2924 113),(R Z7344 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u12 Z573 12),Z4652,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1523,(R (R Z5733 u93 93) u112 112),Z1523,Z1523⟩,⟨(R u45 Z2310 45),(R (R Z6905 u70 70) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3261 u128 128),Z7449,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z934 u90 90),(R Z5275 u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1768,(R Z5821 u126 126),Z1768,Z1768⟩,⟨(R u49 Z2531 49),(R Z7004 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3617,(R (R Z7631 u64 64) u128 128),Z3617,Z3617⟩⟩,⟨⟨Z1101,(R Z5395 u126 126),Z1101,Z1101⟩,⟨Z1956,Z6306,Z1956,Z1956⟩,⟨Z2750,(R Z7227 u88 88),Z2750,Z2750⟩,⟨Z3878,(R (R Z7768 u64 64) u128 128),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4220,(R (R Z7811 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R (R Z1144 u70 70) u88 88),Z5450,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2017,(R Z6486 u88 88),Z2017,Z2017⟩,⟨(R Z2810 u23 23),Z7255,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4520 u93 93),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1382,(R Z5675 u112 112),Z1382,Z1382⟩,⟨Z2202,(R (R Z6792 u64 64) u128 128),Z2202,Z2202⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7378 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u78 Z709 78),Z4718,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1591,Z5760,Z1591,Z1591⟩,⟨(R u45 Z2331 45),(R (R Z6934 u70 70) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3433,(R Z7502 u88 88),Z3433,Z3433⟩⟩,⟨⟨Z995,(R Z5308 u126 126),Z995,Z995⟩,⟨(R u107 Z1830 107),(R Z5852 u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2613 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3708,(R Z7657 u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4276,(R (R Z7847 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5468 u112 112),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2046,Z6562,Z2046,Z2046⟩,⟨Z2840,(R Z7296 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z366 8),Z4556,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1410,(R Z5696 u126 126),Z1410,Z1410⟩,⟨(R u107 Z2228 107),Z6834,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u124 Z3101 124) u128 128),Z7401,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z752,Z5216,Z752,Z752⟩,⟨Z1636,(R Z5779 u112 112),Z1636,Z1636⟩,⟨(R Z2457 u16 16),(R Z6964 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3500,(R Z7568 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z1019,Z5355,Z1019,Z1019⟩,⟨Z1873,(R Z6042 u70 70),Z1873,Z1873⟩,⟨(R u124 Z2665 124),(R Z7173 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3769,(R Z7682 u88 88),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4344,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5489 u112 112),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u8 Z2062 8),(R Z6713 u70 70),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2869,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z503 78),(R Z4602 u112 112),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u124 Z1457 124),(R Z5719 u93 93),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6875,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R Z3184 u64 64),(R Z7432 u88 88),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5260 u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1678,(R Z5802 u112 112),Z1678,Z1678⟩,⟨(R u113 Z2516 113),(R Z6982 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3572,Z7598,Z3572,Z3572⟩⟩,⟨⟨(R Z1064 u23 23),(R Z5377 u112 112),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u45 Z1892 45),Z6216,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2718 113),Z7200,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3830,(R (R Z7729 u64 64) u128 128),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4492,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u26 Z1320 26),(R Z5655 u93 93),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R (R Z2101 u72 72) u112 112),Z6760,(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨(R u113 Z2937 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4666 u126 126),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u26 Z1530 26),(R (R Z5738 u93 93) u112 112),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2314 109),(R Z6910 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3321,Z7456,Z3321,Z3321⟩⟩,⟨⟨(R Z959 u23 23),Z5281,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1772,(R Z5826 u126 126),Z1772,Z1772⟩,⟨(R u113 Z2551 113),(R (R (R Z7008 u64 64) u70 70) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3632,(R Z7636 u88 88),Z3632,Z3632⟩⟩,⟨⟨Z1105,Z5404,Z1105,Z1105⟩,⟨Z1964,Z6326,Z1964,Z1964⟩,⟨Z2763,(R Z7231 u88 88),Z2763,Z2763⟩,⟨Z3882,Z7776,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4236 u112 112),(R (R Z7822 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u87 Z1185 87),(R Z5455 u93 93),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2022,Z6504,Z2022,Z2022⟩,⟨Z2818,(R (R Z7271 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u87 Z343 87),(R Z4532 u93 93),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1388,Z5681,Z1388,Z1388⟩,⟨(R u43 Z2210 43),Z6807,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u107 Z3042 107),(R Z7384 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),(R Z5197 u93 93),(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨(R u87 Z1606 87),Z5764,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2337 45),(R Z6939 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3460,Z7526,Z3460,Z3460⟩⟩,⟨⟨Z1000,(R Z5316 u93 93),Z1000,Z1000⟩,⟨Z1850,(R Z5858 u126 126),Z1850,Z1850⟩,⟨Z2626,(R Z7112 u88 88),Z2626,Z2626⟩,⟨Z3722,(R Z7667 u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4294 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u8 Z1213 8),Z5473,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2050,(R (R Z6598 u64 64) u128 128),Z2050,Z2050⟩,⟨Z2846,(R Z7300 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4568,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u26 Z1414 26),(R Z5703 u126 126),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2233 107),(R (R Z6847 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3105,Z7412,Z3105,Z3105⟩⟩,⟨⟨Z772,Z5221,Z772,Z772⟩,⟨(R (R Z1649 u16 16) u64 64),Z5785,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),(R Z6969 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3519,(R Z7573 u88 88),Z3519,Z3519⟩⟩,⟨⟨Z1029,(R Z5364 u93 93),Z1029,Z1029⟩,⟨Z1878,(R (R Z6056 u70 70) u88 88),Z1878,Z1878⟩,⟨(R u124 Z2671 124),(R Z7180 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3794,(R (R (R Z7687 u64 64) u88 88) u128 128),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z139,(R Z4352 u112 112),Z139,Z139⟩,⟨(R u26 Z1308 26),(R Z5494 u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2066,(R (R Z6719 u70 70) u88 88),Z2066,Z2066⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7335 u16 16) u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4620,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1471,(R Z5724 u93 93),Z1471,Z1471⟩,⟨(R u107 Z2270 107),(R (R Z6883 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3235 u64 64),Z7436,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z883,(R (R Z5266 u93 93) u126 126),Z883,Z883⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5807 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6990 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3579,(R (R Z7604 u64 64) u128 128),Z3579,Z3579⟩⟩,⟨⟨(R u87 Z1084 87),Z5382,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u109 Z1925 109),(R Z6236 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2726 113),Z7216,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3861,Z7739,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4500,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1324 26),(R Z5659 u93 93),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6769 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u26 Z2964 26),(R Z7358 u16 16),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨Z618,(R Z4676 u112 112),Z618,Z618⟩,⟨(R u78 Z1559 78),(R (R Z5743 u93 93) u112 112),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2319 109),(R Z6915 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3328,(R (R Z7467 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R u87 Z969 87),(R Z5287 u112 112),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1779,(R Z5831 u112 112),Z1779,Z1779⟩,⟨(R u113 Z2555 113),(R Z7025 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3641,(R Z7641 u88 88),Z3641,Z3641⟩⟩,⟨⟨Z1109,(R (R Z5410 u112 112) u126 126),Z1109,Z1109⟩,⟨Z1970,Z6342,Z1970,Z1970⟩,⟨Z2773,(R Z7236 u88 88),Z2773,Z2773⟩,⟨Z3886,Z7783,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4192,(R (R Z7790 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1114,(R Z5443 u93 93),Z1114,Z1114⟩,⟨(R Z1991 u70 70),(R (R Z6446 u64 64) u128 128),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2784 u126 126),Z7242,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4513 u93 93),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1330 26),Z5665,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2176,(R Z6775 u16 16),Z2176,Z2176⟩,⟨Z2999,(R Z7364 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4694 u112 112),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1576,(R (R Z5752 u93 93) u126 126),Z1576,Z1576⟩,⟨(R u109 Z2324 109),(R (R Z6922 u16 16) u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3378,(R (R Z7485 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z986,(R Z5298 u112 112),Z986,Z986⟩,⟨(R u43 Z1789 43),(R Z5841 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),(R (R (R Z7033 u64 64) u70 70) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3672,(R Z7648 u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4250,(R (R Z7836 u64 64) u128 128),(R u1 Z37 1)⟩,⟨(R u87 Z1190 87),(R Z5460 u93 93),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2032,Z6526,Z2032,Z2032⟩,⟨Z2827,(R (R Z7286 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u8 Z354 8),(R Z4538 u93 93),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1393,Z5687,Z1393,Z1393⟩,⟨(R u43 Z2221 43),(R Z6819 u88 88),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 Z3087 124),(R Z7389 u16 16),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),Z5207,(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨Z1617,Z5770,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6946 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3467,(R (R Z7551 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z1005,Z5321,Z1005,Z1005⟩,⟨Z1862,(R (R Z5868 u112 112) u126 126),Z1862,Z1862⟩,⟨Z2651,(R (R Z7144 u64 64) u128 128),Z2651,Z2651⟩,⟨Z3759,(R Z7674 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4322,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1219,(R Z5479 u126 126),Z1219,Z1219⟩,⟨Z2055,Z6666,Z2055,Z2055⟩,⟨Z2856,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z440 65),(R Z4582 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1424 26),(R Z5710 u93 93),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2238 107),Z6852,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3145 109),(R (R Z7422 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u78 Z806 78),Z5252,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1657,Z5792,Z1657,Z1657⟩,⟨(R u113 Z2507 113),(R (R Z6975 u70 70) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3547,Z7578,Z3547,Z3547⟩⟩,⟨⟨(R Z1037 u88 88),(R Z5369 u93 93),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1884,(R (R (R Z6098 u64 64) u70 70) u128 128),Z1884,Z1884⟩,⟨(R u49 Z2682 49),Z7191,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3813,(R (R Z7696 u64 64) u128 128),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z4472 u93 93),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u26 Z1313 26),(R (R Z5501 u112 112) u126 126),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2078,(R (R (R Z6730 u64 64) u70 70) u128 128),Z2078,Z2078⟩,⟨Z2893,(R (R Z7341 u16 16) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u107 Z557 107),Z4636,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1490,(R (R Z5730 u93 93) u126 126),Z1490,Z1490⟩,⟨(R u45 Z2301 45),(R (R (R Z6900 u64 64) u70 70) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3255,Z7444,Z3255,Z3255⟩⟩,⟨⟨(R Z931 u90 90),Z5271,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1754,(R Z5816 u126 126),Z1754,Z1754⟩,⟨(R u49 Z2528 49),(R (R (R Z7000 u64 64) u70 70) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3614,Z7623,Z3614,Z3614⟩⟩,⟨⟨Z1098,Z5391,Z1098,Z1098⟩,⟨Z1943,Z6300,Z1943,Z1943⟩,⟨Z2745,Z7223,Z2745,Z2745⟩,⟨Z3875,(R (R Z7762 u64 64) u128 128),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4212 u93 93),(R (R Z7795 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1130,Z5447,Z1130,Z1130⟩,⟨(R Z1995 u70 70),(R Z6456 u88 88),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2795,Z7248,Z2795,Z2795⟩⟩,⟨⟨(R u8 Z263 8),(R Z4517 u93 93),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1365,(R Z5670 u126 126),Z1365,Z1365⟩,⟨Z2196,Z6784,Z2196,Z2196⟩,⟨(R u43 Z3019 43),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4706 u112 112),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1584,(R Z5756 u112 112),Z1584,Z1584⟩,⟨(R u109 Z2328 109),(R (R Z6928 u16 16) u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3397,Z7490,Z3397,Z3397⟩⟩,⟨⟨Z992,(R Z5303 u112 112),Z992,Z992⟩,⟨(R u107 Z1819 107),(R Z5846 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2604 113),(R Z7057 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3684,(R Z7654 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4270 u93 93),(R (R Z7842 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u87 Z1194 87),Z5465,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2041,Z6540,Z2041,Z2041⟩,⟨(R u87 Z2832 87),(R (R Z7292 u64 64) u128 128),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4550 u93 93),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1407,Z5692,Z1407,Z1407⟩,⟨(R u43 Z2225 43),(R Z6824 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z3098 124),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z748 u16 16),Z5213,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1626,Z5775,Z1626,Z1626⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6960 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3495,(R (R Z7565 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z1009,Z5326,Z1009,Z1009⟩,⟨Z1867,(R (R Z6028 u64 64) u128 128),Z1867,Z1867⟩,⟨Z2660,(R (R Z7166 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3763,(R Z7678 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4330,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,(R Z5486 u126 126),Z1254,Z1254⟩,⟨(R u8 Z2059 8),(R (R Z6700 u64 64) u128 128),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2865 u64 64),(R Z7323 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z459,Z4594,Z459,Z459⟩,⟨Z1444,(R (R Z5715 u93 93) u126 126),Z1444,Z1444⟩,⟨Z2242,Z6872,Z2242,Z2242⟩,⟨(R Z3181 u64 64),(R Z7428 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5257,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1675 u88 88) u128 128),Z5798,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2512 113),(R (R Z6979 u70 70) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3564,Z7593,Z3564,Z3564⟩⟩,⟨⟨(R Z1041 u88 88),Z5374,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1888,(R Z6186 u88 88),Z1888,Z1888⟩,⟨(R u113 Z2712 113),Z7196,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3825,(R (R Z7722 u64 64) u128 128),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z183,Z4484,Z183,Z183⟩,⟨(R u26 Z1317 26),(R Z5508 u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R (R Z2097 u72 72) u112 112),(R (R Z6747 u64 64) u128 128),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨(R u113 Z2928 113),(R Z7345 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4656 u112 112),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u26 Z1524 26),(R Z5734 u93 93),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2311 45),(R Z6906 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3262 u128 128),Z7451,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z936,Z5276,Z936,Z936⟩,⟨Z1769,Z5822,Z1769,Z1769⟩,⟨(R u49 Z2532 49),(R Z7005 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3618,(R (R Z7632 u64 64) u128 128),Z3618,Z3618⟩⟩,⟨⟨Z1102,Z5396,Z1102,Z1102⟩,⟨Z1959,Z6308,Z1959,Z1959⟩,⟨Z2751,(R Z7228 u88 88),Z2751,Z2751⟩,⟨Z3879,Z7769,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4228,(R (R Z7814 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z5452 u126 126),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2018,(R (R (R Z6490 u64 64) u88 88) u128 128),Z2018,Z2018⟩,⟨Z2815,(R (R Z7256 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u87 Z340 87),(R Z4524 u93 93),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1383,Z5676,Z1383,Z1383⟩,⟨Z2203,(R Z6794 u88 88),Z2203,Z2203⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7379 u16 16),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u78 Z710 78),(R Z4730 u126 126),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u87 Z1603 87),Z5761,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2332 45),(R Z6935 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3434,(R Z7507 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z996,Z5309,Z996,Z996⟩,⟨Z1833,(R Z5853 u112 112),Z1833,Z1833⟩,⟨(R u113 Z2614 113),(R (R Z7081 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3710,(R Z7658 u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4280,(R (R Z7848 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5469,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2047,(R (R Z6568 u64 64) u128 128),Z2047,Z2047⟩,⟨Z2841,(R Z7297 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z369 8),Z4560,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1411,(R Z5698 u112 112),Z1411,Z1411⟩,⟨(R u107 Z2229 107),Z6835,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 Z3102 124),Z7406,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z755,(R Z5217 u112 112),Z755,Z755⟩,⟨(R Z1646 u16 16),(R (R Z5781 u112 112) u126 126),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6966 u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3501,(R Z7569 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z1023,(R Z5358 u112 112),Z1023,Z1023⟩,⟨Z1875,(R Z6044 u70 70),Z1875,Z1875⟩,⟨Z2667,(R Z7177 u16 16),Z2667,Z2667⟩,⟨Z3773,(R Z7683 u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4346,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1302 u90 90) u93 93),Z5490,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2063,(R Z6714 u70 70),Z2063,Z2063⟩,⟨Z2872,(R (R Z7332 u16 16) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4604 u112 112),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1460 u76 76) u90 90),(R (R Z5720 u93 93) u112 112),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u43 Z2247 43),(R (R Z6877 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3211,(R (R (R Z7433 u64 64) u88 88) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5262 u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5803,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6985 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3574,Z7600,Z3574,Z3574⟩⟩,⟨⟨(R Z1065 u23 23),Z5378,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1913,Z6218,Z1913,Z1913⟩,⟨(R u113 Z2719 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3831,(R (R Z7731 u64 64) u128 128),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z4494 u112 112),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u26 Z1321 26),(R Z5656 u93 93),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6763 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2942,(R Z7353 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z589 12),(R Z4668 u126 126),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u26 Z1532 26),(R Z5739 u93 93),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 Z2315 109),(R Z6911 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3322,Z7457,Z3322,Z3322⟩⟩,⟨⟨Z960,(R Z5283 u126 126),Z960,Z960⟩,⟨Z1774,Z5827,Z1774,Z1774⟩,⟨(R u113 Z2552 113),(R (R (R Z7015 u64 64) u70 70) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3633,(R Z7637 u88 88),Z3633,Z3633⟩⟩,⟨⟨Z1106,(R Z5406 u126 126),Z1106,Z1106⟩,⟨Z1965,Z6328,Z1965,Z1965⟩,⟨Z2764,(R Z7232 u88 88),Z2764,Z2764⟩,⟨Z3883,Z7777,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4238,(R (R Z7826 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u87 Z1186 87),(R Z5456 u93 93),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2023,Z6506,Z2023,Z2023⟩,⟨(R u87 Z2820 87),Z7274,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z344,(R (R Z4533 u93 93) u112 112),Z344,Z344⟩,⟨Z1389,(R Z5682 u112 112),Z1389,Z1389⟩,⟨(R u43 Z2212 43),Z6809,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3044 107),(R Z7385 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z5198,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨(R u87 Z1607 87),(R Z5766 u126 126),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2360 109),(R Z6940 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3462,(R (R Z7530 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨Z1001,Z5317,Z1001,Z1001⟩,⟨Z1853,Z5859,Z1853,Z1853⟩,⟨Z2628,(R (R (R Z7117 u64 64) u88 88) u128 128),Z2628,Z2628⟩,⟨Z3733,(R Z7668 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4296 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u8 Z1215 8),Z5474,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2051,(R (R Z6626 u64 64) u128 128),Z2051,Z2051⟩,⟨Z2847,(R Z7301 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4570 u112 112),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u26 (R u12 Z1416 12) 26),Z5704,(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨(R u107 Z2234 107),Z6848,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3108 45),Z7413,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z773,(R Z5247 u93 93),Z773,Z773⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5788 u126 126),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2491 49),(R (R (R Z6970 u64 64) u70 70) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3521,(R Z7574 u88 88),Z3521,Z3521⟩⟩,⟨⟨Z1030,(R Z5365 u93 93),Z1030,Z1030⟩,⟨Z1879,(R Z6058 u70 70),Z1879,Z1879⟩,⟨(R u124 Z2672 124),(R Z7186 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3795,Z7688,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z141,(R Z4362 u126 126),Z141,Z141⟩,⟨(R u26 Z1309 26),Z5495,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u8 Z2067 8),(R Z6720 u70 70),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2889 u88 88),(R (R Z7337 u16 16) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u43 Z531 43),Z4624,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1477,(R Z5725 u93 93),Z1477,Z1477⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6885 u16 16) u70 70),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R Z3236 u64 64),Z7438,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z906,(R Z5267 u93 93),Z906,Z906⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5809 u112 112) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),(R (R (R Z6991 u64 64) u70 70) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3589,(R (R Z7611 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R Z1093 u93 93),(R Z5385 u112 112),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u109 Z1930 109),(R Z6270 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2731,Z7217,Z2731,Z2731⟩,⟨Z3866,(R (R Z7740 u64 64) u128 128),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4506 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1325 26),(R (R Z5661 u93 93) u126 126),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6771 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u26 Z2965 26),(R Z7360 u16 16),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u45 Z631 45),Z4680,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z5745 u93 93) u112 112) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u109 Z2320 109),(R (R (R Z6916 u64 64) u70 70) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3339,(R (R Z7473 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z970,Z5288,Z970,Z970⟩,⟨Z1780,Z5834,Z1780,Z1780⟩,⟨(R u113 Z2556 113),(R (R (R Z7026 u64 64) u70 70) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3654,(R (R (R Z7642 u64 64) u88 88) u128 128),Z3654,Z3654⟩⟩,⟨⟨Z1110,(R Z5411 u112 112),Z1110,Z1110⟩,⟨Z1972,Z6344,Z1972,Z1972⟩,⟨Z2776,(R (R (R Z7237 u64 64) u88 88) u128 128),Z2776,Z2776⟩,⟨Z3906,Z7784,Z3906,Z3906⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4206,Z7791,(R u65 Z19 65)⟩,⟨Z1115,Z5444,Z1115,Z1115⟩,⟨(R Z1992 u70 70),(R (R Z6448 u64 64) u128 128),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2785 u126 126),Z7244,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4514 u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1333 26),Z5666,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2177,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2177,Z2177⟩,⟨(R u43 Z3011 43),(R Z7365 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4696 u112 112),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1578,Z5753,Z1578,Z1578⟩,⟨(R u109 Z2325 109),(R (R Z6923 u16 16) u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3380,(R (R Z7487 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨Z989,Z5299,Z989,Z989⟩,⟨(R u43 Z1792 43),Z5842,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2588 49),(R (R (R Z7035 u64 64) u70 70) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3677,(R Z7650 u88 88),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4252,Z7837,(R u1 Z38 1)⟩,⟨(R u87 Z1191 87),(R (R Z5462 u93 93) u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2034,Z6528,Z2034,Z2034⟩,⟨(R u87 Z2828 87),Z7288,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4540 u93 93),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1394,(R Z5688 u112 112),Z1394,Z1394⟩,⟨(R u43 Z2222 43),(R Z6820 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3092 124),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z724,Z5210,Z724,Z724⟩,⟨(R u87 Z1618 87),(R Z5772 u126 126),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6955 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3488,(R (R Z7556 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨Z1006,(R Z5322 u112 112),Z1006,Z1006⟩,⟨Z1863,(R Z5871 u126 126),Z1863,Z1863⟩,⟨(R Z2653 u60 60),(R (R Z7151 u64 64) u128 128),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3760,(R Z7675 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4326 u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u8 Z1220 8),Z5480,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2056 8),(R (R Z6672 u64 64) u128 128),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2859,(R Z7314 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z446 65),(R Z4584 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 (R u12 Z1425 12) 26),(R Z5711 u93 93),(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨(R u107 Z2239 107),(R (R Z6855 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z7423 u88 88),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R (R (R Z828 u72 72) u76 76) u112 112),(R Z5253 u112 112),(R (R (R Z828 u72 72) u76 76) u112 112),(R (R (R Z828 u72 72) u76 76) u112 112)⟩,⟨Z1663,Z5795,Z1663,Z1663⟩,⟨(R u113 Z2508 113),(R (R Z6976 u70 70) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3551,Z7584,Z3551,Z3551⟩⟩,⟨⟨(R Z1038 u88 88),(R (R Z5371 u93 93) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1885,(R (R (R Z6100 u64 64) u70 70) u128 128),Z1885,Z1885⟩,⟨(R u49 Z2688 49),Z7192,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3816,Z7703,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4474,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u26 Z1314 26),(R Z5502 u112 112),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2081,(R Z6732 u16 16),Z2081,Z2081⟩,⟨Z2916,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z2916,Z2916⟩⟩,⟨⟨(R u107 Z558 107),(R Z4644 u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1519,(R Z5731 u93 93),Z1519,Z1519⟩,⟨(R u45 Z2306 45),(R Z6902 u70 70),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3258 u128 128),Z7447,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z932,(R Z5272 u112 112),Z932,Z932⟩,⟨Z1755,(R Z5818 u112 112),Z1755,Z1755⟩,⟨(R u49 Z2529 49),(R Z7002 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3615,Z7628,Z3615,Z3615⟩⟩,⟨⟨Z1099,(R Z5392 u112 112),Z1099,Z1099⟩,⟨Z1944,(R Z6302 u88 88),Z1944,Z1944⟩,⟨Z2748,Z7225,Z2748,Z2748⟩,⟨Z3876,Z7764,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4214,(R (R Z7796 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1139,Z5448,Z1139,Z1139⟩,⟨Z1996,(R Z6470 u88 88),Z1996,Z1996⟩,⟨Z2801,Z7251,Z2801,Z2801⟩⟩,⟨⟨(R Z272 u14 14),(R Z4518 u93 93),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1371,Z5671,Z1371,Z1371⟩,⟨Z2200,Z6786,Z2200,Z2200⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7371 u16 16),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4708 u112 112),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1585,Z5757,Z1585,Z1585⟩,⟨Z2329,(R (R (R (R Z6931 u16 16) u64 64) u70 70) u128 128),Z2329,Z2329⟩,⟨Z3399,Z7497,Z3399,Z3399⟩⟩,⟨⟨Z993,(R (R Z5305 u112 112) u126 126),Z993,Z993⟩,⟨(R u107 Z1827 107),(R Z5848 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2605 113),(R Z7059 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3688,(R Z7655 u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4272 u93 93),Z7843,(R u1 Z42 1)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5466,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2043,Z6554,Z2043,Z2043⟩,⟨(R u87 Z2833 87),(R Z7294 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u8 Z363 8),(R Z4552 u93 93),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1408,(R Z5693 u112 112),Z1408,Z1408⟩,⟨(R u107 Z2226 107),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R (R Z7397 u16 16) u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z5214,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1627,(R Z5777 u126 126),Z1627,Z1627⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6961 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3496,(R (R Z7566 u64 64) u128 128),Z3496,Z3496⟩⟩,⟨⟨Z1017,(R Z5352 u93 93),Z1017,Z1017⟩,⟨Z1869,(R Z6034 u70 70),Z1869,Z1869⟩,⟨(R u124 Z2662 124),(R (R Z7169 u64 64) u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3764,(R Z7679 u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4331,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1255 26),Z5487,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2060,(R (R Z6710 u64 64) u128 128),Z2060,Z2060⟩,⟨(R Z2866 u64 64),(R Z7326 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z4596,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R u124 Z1446 124),(R Z5716 u93 93),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u43 Z2243 43),(R (R Z6873 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3182 u64 64),(R Z7429 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5258 u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1676 u88 88) u128 128),(R Z5800 u126 126),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u113 Z2513 113),(R (R Z6980 u70 70) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3566,Z7595,Z3566,Z3566⟩⟩,⟨⟨Z1042,Z5375,Z1042,Z1042⟩,⟨Z1889,Z6206,Z1889,Z1889⟩,⟨(R u113 Z2713 113),Z7197,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3826,(R (R Z7726 u64 64) u128 128),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4486,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u26 Z1318 26),(R Z5653 u93 93),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R (R Z2099 u72 72) u112 112),Z6751,(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨(R u113 Z2930 113),(R Z7347 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4658,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u26 Z1526 26),(R (R Z5736 u93 93) u126 126),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u45 Z2312 45),(R Z6907 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3263,(R (R Z7452 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R Z957 u23 23),Z5278,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1770,(R Z5823 u112 112),Z1770,Z1770⟩,⟨(R u113 Z2549 113),(R Z7006 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3619,(R Z7633 u88 88),Z3619,Z3619⟩⟩,⟨⟨Z1103,(R Z5398 u112 112),Z1103,Z1103⟩,⟨Z1960,Z6310,Z1960,Z1960⟩,⟨Z2754,(R Z7229 u88 88),Z2754,Z2754⟩,⟨Z3880,Z7772,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4232,(R (R Z7816 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z1146 u70 70),Z5453,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2020,(R (R (R Z6492 u64 64) u88 88) u128 128),Z2020,Z2020⟩,⟨Z2816,Z7260,Z2816,Z2816⟩⟩,⟨⟨Z341,(R Z4526 u93 93),Z341,Z341⟩,⟨Z1385,(R Z5678 u126 126),Z1385,Z1385⟩,⟨Z2204,Z6801,Z2204,Z2204⟩,⟨(R u107 Z3037 107),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u78 Z713 78),(R Z4732 u126 126),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1604,Z5762,Z1604,Z1604⟩,⟨(R u45 Z2334 45),(R Z6936 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3437,(R (R (R Z7511 u64 64) u88 88) u128 128),Z3437,Z3437⟩⟩,⟨⟨Z998,(R Z5312 u126 126),Z998,Z998⟩,⟨Z1837,(R (R Z5855 u112 112) u126 126),Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3713,(R (R (R Z7659 u64 64) u88 88) u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4284,(R (R Z7850 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5471 u126 126),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2048,Z6578,Z2048,Z2048⟩,⟨Z2843,(R Z7298 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u8 Z372 8),Z4564,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1412,(R (R Z5700 u112 112) u126 126),Z1412,Z1412⟩,⟨(R u107 Z2230 107),Z6836,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7410 u64 64) u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z756,Z5218,Z756,Z756⟩,⟨(R Z1647 u64 64),(R Z5782 u112 112),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6967 u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3506,(R Z7571 u88 88),Z3506,Z3506⟩⟩,⟨⟨Z1024,(R Z5361 u126 126),Z1024,Z1024⟩,⟨Z1876,(R Z6052 u70 70),Z1876,Z1876⟩,⟨(R u124 Z2668 124),(R Z7178 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3774,(R (R (R Z7684 u64 64) u88 88) u128 128),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4348,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1304 u90 90),(R Z5492 u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u8 Z2064 8),(R (R Z6715 u16 16) u70 70),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2878,(R (R Z7333 u16 16) u88 88),Z2878,Z2878⟩⟩,⟨⟨Z512,Z4608,Z512,Z512⟩,⟨Z1467,(R Z5721 u93 93),Z1467,Z1467⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z6880 u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R Z3232 u64 64),Z7434,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5263 u93 93) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5805 u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2520 113),(R Z6987 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3575,Z7601,Z3575,Z3575⟩⟩,⟨⟨(R u87 Z1071 87),(R Z5380 u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 Z1918 109),(R (R Z6232 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2720 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3837,(R (R Z7732 u64 64) u128 128),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R Z4496 u112 112),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u26 Z1322 26),(R Z5657 u93 93),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6764 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2946,(R Z7354 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4672,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1534,(R (R Z5741 u93 93) u126 126),Z1534,Z1534⟩,⟨(R u109 Z2316 109),(R Z6912 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3325,Z7459,Z3325,Z3325⟩⟩,⟨⟨(R u87 Z967 87),Z5284,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1775,(R Z5828 u112 112),Z1775,Z1775⟩,⟨(R u113 Z2553 113),(R Z7018 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3635,(R Z7638 u88 88),Z3635,Z3635⟩⟩,⟨⟨Z1107,Z5407,Z1107,Z1107⟩,⟨Z1967,Z6334,Z1967,Z1967⟩,⟨Z2770,(R Z7233 u88 88),Z2770,Z2770⟩,⟨Z3884,(R (R Z7781 u64 64) u128 128),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4240,(R (R Z7829 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u87 Z1187 87),(R Z5457 u93 93),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2025,Z6510,Z2025,Z2025⟩,⟨Z2821,Z7276,Z2821,Z2821⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4534 u93 93) u112 112),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1390,Z5683,Z1390,Z1390⟩,⟨(R u43 Z2213 43),Z6814,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3045 107),(R Z7386 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 Z720 78),Z5202,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1608,Z5767,Z1608,Z1608⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6942 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3463,Z7535,Z3463,Z3463⟩⟩,⟨⟨Z1002,Z5318,Z1002,Z1002⟩,⟨Z1856,(R Z5862 u126 126),Z1856,Z1856⟩,⟨Z2647,(R (R Z7127 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3735,(R Z7669 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4300,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1216,Z5475,Z1216,Z1216⟩,⟨Z2052,(R (R Z6628 u64 64) u128 128),Z2052,Z2052⟩,⟨Z2850,(R Z7302 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4572 u112 112),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1418,(R Z5707 u126 126),Z1418,Z1418⟩,⟨(R u107 Z2235 107),Z6849,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3115 45),Z7414,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z774,Z5248,Z774,Z774⟩,⟨(R (R Z1651 u16 16) u64 64),Z5789,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2495 49),(R (R Z6971 u70 70) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3525,(R Z7575 u88 88),Z3525,Z3525⟩⟩,⟨⟨Z1031,(R Z5366 u93 93),Z1031,Z1031⟩,⟨Z1880,(R Z6062 u70 70),Z1880,Z1880⟩,⟨Z2673,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2673,Z2673⟩,⟨Z3799,Z7691,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R Z4364 u126 126),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u26 Z1310 26),(R Z5497 u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u8 Z2068 8),(R Z6722 u70 70),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z7338 u16 16) u88 88),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4626,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1487,(R Z5726 u93 93),Z1487,Z1487⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6889 u70 70) u88 88),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3237,Z7440,Z3237,Z3237⟩⟩,⟨⟨Z921,Z5268,Z921,Z921⟩,⟨Z1731,(R Z5810 u112 112),Z1731,Z1731⟩,⟨(R u49 Z2525 49),(R Z6992 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3591,Z7614,Z3591,Z3591⟩⟩,⟨⟨Z1095,Z5386,Z1095,Z1095⟩,⟨(R u109 Z1931 109),(R Z6272 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2734,Z7218,Z2734,Z2734⟩,⟨Z3868,(R (R Z7747 u64 64) u128 128),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4508 u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1326 26),(R Z5662 u93 93),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6772 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z2975 124),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4688 u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1572,(R (R Z5746 u93 93) u112 112),Z1572,Z1572⟩,⟨(R u109 Z2321 109),(R (R Z6917 u16 16) u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3372,(R (R Z7478 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R u87 Z979 87),(R Z5290 u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1781,(R Z5837 u126 126),Z1781,Z1781⟩,⟨(R u113 Z2557 113),(R Z7027 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3660,(R Z7643 u88 88),Z3660,Z3660⟩⟩,⟨⟨Z1111,(R Z5413 u126 126),Z1111,Z1111⟩,⟨Z1981,(R (R Z6346 u64 64) u128 128),Z1981,Z1981⟩,⟨Z2779,Z7238,Z2779,Z2779⟩,⟨Z3926,(R (R Z7786 u64 64) u128 128),Z3926,Z3926⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33983 ok33983)
